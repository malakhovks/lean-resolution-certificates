"""Lossless transport for the small experimental domain (no proof rules)."""
import copy
import hashlib
import json
from pathlib import Path


CASES = ("scrooge", "john", "dependent", "bad-binding")
FIXTURES = Path(__file__).parent / "fixtures"


def dump(obj):
    return json.dumps(obj, ensure_ascii=True, separators=(",", ":"), sort_keys=True)


def save(path, obj):
    path.write_text(dump(obj) + "\n", encoding="utf-8")


def load(path):
    def unique(items):
        if len(items) != len(dict(items)):
            raise ValueError(f"repeated field in {path}")
        return dict(items)
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def from_wire(cnf, trace):
    """Used to freeze and check the existing CLI data, never to play a step."""
    predicates, functions = set(), set()

    def term(t):
        if type(t) is int:
            return ["V", t]
        f, args = (t, []) if isinstance(t, str) else (t["fn"], t["args"])
        functions.add((f, len(args)))
        return ["F", f, [term(u) for u in args]]

    def clause(c):
        out = []
        for i, lit in enumerate(c):
            args = [term(t) for t in lit["args"]]
            predicates.add((lit["pred"], len(args)))
            out.append([i, "+" if lit["pos"] else "-", lit["pred"], args])
        return out

    rows = [[i, clause(c)] for i, c in enumerate(cnf["clauses"])]
    signature = {"predicate": sorted(map(list, predicates)),
                 "function": sorted(map(list, functions))}
    steps = [{"id": s["id"], "center": [s["left"], s["leftIdx"]],
              "side": [s["right"], s["rightIdx"]],
              "sigma": [[v, term(t)] for v, t in s["bindings"]],
              "out": clause(s["result"])} for s in trace["steps"]]
    require(signature == {"predicate": sorted(map(list, predicates)),
                          "function": sorted(map(list, functions))},
            "new symbol in trace")
    return {"signature": signature, "clauses": rows,
            "trace": {"steps": steps, "end": trace["finalId"]}}


def to_wire(case):
    """Send every supplied witness and conclusion, including an invalid one."""
    def term(t):
        if t[0] == "V":
            return t[1]
        return {"fn": t[1], "args": list(map(term, t[2]))} if t[2] else t[1]

    def clause(c):
        require([a[0] for a in c] == list(range(len(c))), "occurrence order")
        return [{"pos": sign == "+", "pred": name, "args": list(map(term, args))}
                for _, sign, name, args in c]

    require([a[0] for a in case["clauses"]] == list(range(len(case["clauses"]))),
            "input IDs")
    cnf = {"clauses": [clause(c) for _, c in case["clauses"]]}
    steps = [{"id": s["id"], "left": s["center"][0], "leftIdx": s["center"][1],
              "right": s["side"][0], "rightIdx": s["side"][1],
              "bindings": [[v, term(t)] for v, t in s["sigma"]],
              "result": clause(s["out"])} for s in case["trace"]["steps"]]
    return cnf, {"steps": steps, "finalId": case["trace"]["end"]}


def cases():
    cases = {name: load(FIXTURES / (name + ".json")) for name in CASES[:3]}
    m = load(FIXTURES / "mutation.json")
    bad = copy.deepcopy(cases[m["source"]])
    step, = [s for s in bad["trace"]["steps"] if s["id"] == m["step"]]
    binding, = [pair for pair in step["sigma"] if pair[0] == m["key"]]
    require(binding[1] == m["before"] != m["after"], "mutation precondition")
    binding[1] = m["after"]
    cases[m["target"]] = bad
    require(tuple(cases) == CASES, "case labels")
    return cases


def reference(name, examples):
    trace = "scrooge-linear" if name == "scrooge" else name
    return (load(examples / "data" / (name + ".cnf.json")),
            load(examples / "data" / (trace + ".trace.json")))


def compact(case):
    """Generate the project object language consumed by the NFK rules."""
    def term(t):
        if t[0] == "V":
            return "$" + str(t[1])
        return t[1] + ("(" + args(t[2]) + ")" if t[2] else "")

    def args(ts):
        return ",".join(term(t) for t in ts)

    def clause(c):
        return "[" + " ".join(f"{sign}{p}({args(ts)})"
                              for _, sign, p, ts in c) + "]"

    def parent(pair):
        return f"{pair[0]}@{pair[1]}"

    rows = [f"{i}: {clause(c)};" for i, c in case["clauses"]]
    steps = []
    for s in case["trace"]["steps"]:
        bs = " ".join(f"${v}={term(t)};" for v, t in s["sigma"])
        steps.append(f"{s['id']}: {parent(s['center'])} {parent(s['side'])} "
                     f"{{{bs}}} {clause(s['out'])};")
    steps.append(f"end {case['trace']['end']};")
    return "\n".join(rows) + "\n", "\n".join(steps) + "\n"
