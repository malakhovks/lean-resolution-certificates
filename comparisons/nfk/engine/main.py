"""Runs with only the grammar, terminal library, signature and candidate files."""
import json
import os
import sys
from pathlib import Path

from metalanguage import NoMatch, Unsupported, compile_rules
from replay import run
from surface import decode, export, parse
from test_meta import test


def main(grammar, data, out):
    if os.getuid() == 0 or os.access(data, os.W_OK) or os.access(grammar, os.W_OK):
        raise RuntimeError("expected unprivileged user and read-only input")
    print("engine", sys.version.split()[0], "uid", os.getuid(),
          "interfaces", os.listdir("/sys/class/net"))
    rules = {name: compile_rules((grammar / (name + ".nfk")).read_text())
             for name in ("lexicon", "surface", "replay")}
    test(rules["lexicon"])
    for src in sorted(data.glob("*.cnf.seq")):
        name = src.name.removesuffix(".cnf.seq")
        try:
            sign = json.loads((data / (name + ".sig.json")).read_text())
            def read(root, text):
                return parse(rules["surface"], rules["lexicon"], root, text)

            problem = decode(read("Input", src.read_text()),
                             read("Trace", (data / (name + ".trace.seq")).read_text()),
                             sign)
            observed = export(problem, sign)
            record = {"decoded": observed, **run(rules["replay"], problem)}
            print(name, "parse=ok", json.dumps(record["outcome"], sort_keys=True))
        except Unsupported as err:
            record = {"outcome": {"status": "unsupported", "detail": str(err)}}
            print(name, "UNSUPPORTED", err)
        except NoMatch as err:
            record = {"error": "parse-or-program-error", "detail": str(err)}
            print(name, "ERROR", err)
        (out / (name + ".json")).write_text(json.dumps(record, indent=1) + "\n")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
