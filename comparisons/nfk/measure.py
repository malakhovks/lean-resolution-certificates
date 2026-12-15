"""Check both outcomes and measure only task data, never implementation text."""
import csv
import re
import sys
from pathlib import Path

from neutral import CASES, FIXTURES, cases, dump, load, require, sha


# Same scanner on all data representations, including delimiters and quotes.
LEXEME = re.compile(r"[A-Za-z][A-Za-z0-9]*|[0-9]+|[^\s]")
QUOTED = re.compile(r'"[A-Za-z][A-Za-z0-9]*"|[A-Za-z][A-Za-z0-9]*|[0-9]+|[^\s]')


def size(s):
    return [len(LEXEME.findall(s)), len(QUOTED.findall(s)), len(s.encode())]


def data_source(examples, name):
    """Include task-local aliases, omit other certificates, comments and proofs."""
    text = (examples / (name.capitalize() + ".lean")).read_text()
    text = re.sub(r"--[^\n]*", "", text)
    start = text.index("\ndef ") + 1
    end = text.index("\n]", text.index("def input : CNF")) + 2
    marker = "def linear :" if name == "scrooge" else "def trace :"
    trace_start = text.index(marker)
    trace_end = text.index("⟩", text.index("\n],", trace_start)) + 1

    def clean(x):
        return "".join(l.rstrip() + "\n" for l in x.splitlines() if l.strip())

    return clean(text[start:end]), clean(text[trace_start:trace_end])


def verdicts(root):
    with (root / "lean/verdicts.tsv").open() as stream:
        rows = list(csv.reader(stream, delimiter="\t"))
    require([r[0] for r in rows] == list(CASES), "CLI row order")
    expected = load(FIXTURES / "expected.json")
    results = []
    for name, code, message in rows:
        rec = load(root / "observed" / (name + ".json"))
        exp = expected[name]
        require(exp == rec["outcome"], "engine mismatch")
        if exp["status"] == "replayed":
            prefix = "ACCEPT mode=linear-input-last"
            wanted = (f"{prefix} clauses={exp['clauses']} steps={exp['steps']} "
                      f"final={exp['end']}")
            rc, last = "0", exp["end"]
        else:
            wanted = (f"REJECT mode=linear-input-last id={exp['id']} "
                      f"reason={exp['reason']}")
            rc, last = "1", exp["id"]
        require((rc, wanted) == (code, message), f"{name}: CLI {code} {message}")
        results.append([name, "replay", "ok", rec["outcome"]["status"], "unsupported",
                        exp["status"], code, len(rec["events"]), last, message])
        print("PASS", name, "exact CLI verdict and reconstruction outcome", exp["status"])
    return results


def write_csv(path, header, rows):
    with path.open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main(examples, root, report):
    write_csv(report / "outcomes.csv",
              ["case", "operation", "reconstruction_parse", "reconstruction",
               "native_nfk", "lean_cli", "exit", "matched_steps", "final_or_failed_id",
               "lean_diagnostic"], verdicts(root))
    size_cols = [part + "_" + unit for part in ("input", "trace")
                 for unit in ("tokens", "quoted_tokens", "utf8_bytes")]
    rows = []
    for name, problem in cases().items():
        steps = problem["trace"]["steps"]
        sig = problem["signature"]
        clauses = problem["clauses"]
        n = len(steps)
        sigfile = root / "data" / (name + ".sig.json")
        sig_tokens = size(sigfile.read_text())[0]
        require(dump(load(sigfile)) == dump(sig), "signature")
        common = [len(sig["predicate"]), len(sig["function"]), len(clauses),
                  sum(len(c) for _, c in clauses), n, n * 2, n * 2,
                  sum(bool(s["sigma"]) for s in steps), sum(len(s["sigma"]) for s in steps),
                  sum(len(s["out"]) for s in steps), 1]
        control = name == "bad-binding"
        seq = [(root / "data" / (name + "." + p + ".seq")).read_text()
               for p in ("cnf", "trace")]
        wire = [(root / "wire" / (name + "." + p + ".json")).read_text()
                for p in ("cnf", "trace")]
        variants = [
            ("project-seq", "NFK recognition + FOL terminals", "generated", seq,
             "lexicon, surface, replay, Python library", "explicit", sig_tokens, 0, 0),
            ("cli-json", "Lean CLI over converted data", "generated", wire,
             "JSON decoder + checkLinear", "implicit", 0, 0, 0),
            ("shared-seq", "Lean via same decoded seq", "generated", seq,
             "same grammar, exporter, converter, JSON decoder + checkLinear",
             "explicit", sig_tokens, 0, 0)]
        if not control:
            raw = data_source(examples, name)
            variants.append(("lean-defs", "typed Lean data (size only)", "existing-source",
                             raw, "Examples.Common + Lean elaboration + checkLinear",
                             "implicit", 0, len(re.findall(r"^def ", raw[0], re.M)), 1))
        for label, route, origin, view, fixed, ids, extra, indecl, tdecl in variants:
            counts = size(view[0]) + size(view[1])
            rows.append([name, label, route, fixed, "one ordered CNF + one trace",
                         origin, 0 if origin == "generated" else "n/a", int(control),
                         "unknown", ids, indecl, tdecl, extra, *common, *counts,
                         counts[0] + counts[3], counts[0] + counts[3] + extra])
            print(name, label, "tokens", counts[0], counts[3], "sig-sidecar", extra)
        require(sha(root / "data" / (name + ".trace.seq")) !=
                sha(root / "wire" / (name + ".trace.json")), "expected different surfaces")
    write_csv(report / "metrics.csv",
              ["case", "surface", "route", "shared_setup", "per_problem", "origin",
               "manual_edits_to_generated_data", "generated_replacements", "historical_human_actions",
               "input_row_ids", "lean_input_defs", "lean_trace_defs", "sidecar_tokens",
               "predicate_symbols", "function_symbols_including_constants", "clauses",
               "input_literals", "proposed_steps", "parent_ids", "pivot_indices",
               "nonempty_substitutions", "binding_pairs", "proposed_result_literals",
               "final_references", *size_cols, "total_tokens", "tokens_with_sidecar"], rows)
    print("PASS all paired replay checks. Native NFK FOL unsupported. Search not run.")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
