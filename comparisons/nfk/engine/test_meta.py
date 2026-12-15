"""Small syntax checks; no resolution data and no proof checker here."""
from itertools import product

from metalanguage import NoMatch, Unsupported, compile_rules, recognize


def expect_error(error, thunk):
    try:
        thunk()
    except error:
        return
    raise AssertionError(f"expected {error.__name__}")


def test(lexicon):
    def accept(spec, root, s, library):
        try:
            recognize(spec, root, 0, library, lambda i: i == len(s),
                      lambda c, i: i + 1 if s[i:i+1] == c else None)
        except NoMatch:
            return False
        return True

    # Minimal state machines for the Natural and Identifier diagram shapes.
    # States 0, 1, 2 mean start, accepted prefix, dead. Bounded comparison only.
    def diagram(s, transitions):
        state = 0
        for c in s:
            col = 0 if c.isalpha() else 1 if c.isdigit() else 2
            state = transitions[state][col]
        return state == 1

    graphs = {"Natural": ((2, 1, 2), (2, 1, 2), (2, 2, 2)),
              "Identifier": ((1, 2, 2), (1, 1, 2), (2, 2, 2))}
    for name, graph in graphs.items():
        total = count = 0
        for length in range(4):
            for row in product("Az09.", repeat=length):
                s = "".join(row)

                def letter(i):
                    if i < len(s) and s[i] in "Az":
                        return i+1, s[i]
                    return None

                ok = accept(lexicon, name, s, {"Letter": letter})
                if ok != diagram(s, graph):
                    raise AssertionError((name, s))
                total += 1
                count += int(ok)
        print(f"PASS bounded graph/text {name} words={total} recognized={count}")
    spec = compile_rules("A = Choice ('b') 'c'; Choice = 'a' 'b' 'x' / 'a';")
    for s, expected in (("ac", True), ("abbc", True), ("abxc", True),
                        ("acb", False), ("", False)):
        if accept(spec, "A", s, {}) != expected:
            raise AssertionError(s)
    for src in ("A = ^B;", "A = B!;", "A = B#;", "A = B?;", "A = B;",
                "A =; A =;", "A = '';", "A = ( ;"):
        expect_error(Unsupported, lambda: compile_rules(src))
    for src in ("A = A;", "A = (('a'));"):
        expect_error(Unsupported, lambda: accept(compile_rules(src), "A", "", {}))
    print("PASS grammar alternatives, rollback, iteration, full consumption and subset guards")
