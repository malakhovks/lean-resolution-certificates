"""Independent data checks and handoff from the reconstruction to the CLI."""
import csv
import sys
from pathlib import Path

from neutral import (CASES, FIXTURES, cases, compact, dump, from_wire, load,
                     reference, require, save, sha, to_wire)


def prepare(examples, data):
    print("Freeze check")
    for line in (FIXTURES / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        require(sha(FIXTURES / name) == digest, f"fixture: {name}")
        print(digest, name)
    for name, case in cases().items():
        if name != "bad-binding":
            original = reference(name, examples)
            require(dump(from_wire(*original)) == dump(case), name + " baseline")
            require(dump(original) == dump(to_wire(case)), name + " wire roundtrip")
        a, b = compact(case)
        (data / (name + ".cnf.seq")).write_text(a)
        (data / (name + ".trace.seq")).write_text(b)
        save(data / (name + ".sig.json"), case["signature"])
        print(name, "frozen -> surface", len(case["clauses"]), len(case["trace"]["steps"]))
    for suffix in (".cnf.seq", ".sig.json"):
        require(sha(data / ("scrooge" + suffix)) == sha(data / ("bad-binding" + suffix)),
                "control input changed")


def audit(name, decoded, record, expected, writer):
    require(dump(expected) == dump(record["outcome"]), f"{name}: outcome")
    steps = decoded["trace"]["steps"]
    events = record["events"]
    success = expected["status"] == "replayed"
    require(len(events) == (len(steps) if success else 0), f"{name}: length")
    if not success:
        events = [record["failed"]]
    else:
        require(record["program"] == [
            "Read Parents Apart Instantiate Select Complement Join Compare Append".split()
        ] * len(events), f"{name}: grammar execution")

    # Track literal identity back to the input, even if substitution makes
    # terms coincide. This diagnostic is outside the evaluator and Lean.
    origins = {i: [(i, j) for j in range(len(c))] for i, c in decoded["clauses"]}

    def show(items):
        return " ".join(f"{i}@{j}" for i, j in items) or "[]"

    for s, event in zip(steps, events):
        i = s["id"]
        require(dump(s) == dump({k: event[k] for k in s}), f"{name}: event {i}")
        l, a = s["center"]
        r, b = s["side"]
        left, right = event["instances"]
        require(a == len(left)-1 and len(left) == len(origins[l]) and
                len(right) == len(origins[r]), f"{name}: positions {i}")
        x, y = event["selected"]
        require(x == left[a][1:] and y == right[b][1:], f"{name}: selected {i}")
        require((x[0] != y[0] and x[1:] == y[1:]) == success, f"{name}: opposite {i}")
        deleted = [origins[l][a], origins[r][b]]
        if success:
            residue = left[:a] + right[:b] + right[b+1:]
            ordered = [[j, *lit[1:]] for j, lit in enumerate(residue)]
            require(event["calculated"] == ordered == s["out"], f"{name}: result {i}")
            origins[i] = origins[l][:a] + origins[r][:b] + origins[r][b+1:]
        else:
            require(event["calculated"] is None and x[0] != y[0] and
                    x[1] == y[1] and x[2] != y[2], "expected argument mismatch")
        if name == "scrooge":
            if i == 11:
                target = ["-", "REINDEER", [["V", 9]]]
                require([j for j, *v in s["out"] if v == target] == [1, 3] and
                        [origins[i][j] for j in (1, 3)] == [(3, 1), (5, 0)],
                        "two distinct REINDEER origins")
            if i in (12, 14):
                require(deleted == [(5, 0) if i == 12 else (3, 1), (1, 0)],
                        "separate eliminations")
        writer.writerow([name, i, f"{l}@{a}", f"{r}@{b}", dump(s["sigma"]),
                         dump(x), dump(y), show(deleted) if success else "",
                         show(origins[i]) if success else "", dump(event["calculated"]),
                         "matched" if success else expected["reason"]])
    if success:
        require(origins[expected["end"]] == [], f"{name}: final lineage")


def transfer(observed, wire):
    expected = load(FIXTURES / "expected.json")
    require(set(expected) == set(CASES), "expected labels")
    with (wire / "lineage.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["case", "id", "center", "side", "bindings", "left_instance_pivot",
                         "right_instance_pivot", "deleted_input_occurrences",
                         "surviving_input_occurrences", "calculated_resolvent", "check"])
        for name, frozen in cases().items():
            record = load(observed / (name + ".json"))
            require("decoded" in record, f"{name}: parser or unsupported construct")
            candidate = record["decoded"]
            require(dump(candidate) == dump(frozen), f"{name}: data mismatch")
            audit(name, candidate, record, expected[name], writer)
            # Convert the actual decoded proposal, never the expected result.
            cnf, trace = to_wire(candidate)
            save(wire / (name + ".cnf.json"), cnf)
            save(wire / (name + ".trace.json"), trace)
            restored = from_wire(load(wire / (name + ".cnf.json")),
                                 load(wire / (name + ".trace.json")))
            require(dump(restored) == dump(candidate), f"{name}: CLI translation")
            print("PASS", name, "parsed candidate = frozen data = decoded CLI data",
                  "events", len(record["events"]), expected[name]["status"])


if __name__ == "__main__":
    action, *argv = sys.argv[1:]
    {"prepare": prepare, "transfer": transfer}[action](*map(Path, argv))
