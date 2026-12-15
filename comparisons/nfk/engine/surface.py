"""Project data language. It has no claimed status as a native NFK FOL syntax."""
import re
from dataclasses import dataclass
from functools import lru_cache

from metalanguage import NoMatch, Unsupported, recognize


@dataclass(frozen=True)
class App:
    name: str
    args: tuple


@dataclass(frozen=True)
class Lit:
    sign: str
    pred: str
    args: tuple


@dataclass(frozen=True)
class Move:
    number: int
    center: tuple
    side: tuple
    sigma: tuple
    proposed: tuple


@dataclass(frozen=True)
class Problem:
    clauses: tuple
    steps: tuple
    end: int


TOKEN = re.compile(r"[ \t\r\n]+|[A-Za-z][A-Za-z0-9]*|[0-9]+|[][():;,{}@$=+-]")


def tokens(text):
    i = 0
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise NoMatch(f"unknown object character at {i}")
        i = m.end()
        if not m[0].isspace():
            yield m[0]


def parse(rules, lexicon, start, text):
    seq = tuple(tokens(text))

    @lru_cache(maxsize=None)
    def word_match(kind, token):
        def letter(p):
            if p < len(token) and token[p].isascii() and token[p].isalpha():
                return p + 1, token[p]
            return None

        def char(s, p):
            return p + 1 if token[p:p + 1] == s else None

        try:
            recognize(lexicon, kind, 0, {"Letter": letter},
                      lambda p: p == len(token), char)
        except NoMatch:
            return False
        return True

    def terminal(kind):
        def run(p):
            if p >= len(seq) or not word_match(kind, seq[p]):
                return None
            if kind == "Natural":
                if len(seq[p]) > 1 and seq[p][0] == "0":
                    raise NoMatch("noncanonical numeral")
                return p + 1, int(seq[p])
            return p + 1, seq[p]
        return run

    def literal(s, p):
        return p + 1 if p < len(seq) and s == seq[p] else None

    library = {"Word": terminal("Identifier"), "Nat": terminal("Natural")}
    _, tree = recognize(rules, start, 0, library, lambda p: p == len(seq), literal)
    return tree


def decode(input_tree, trace_tree, signature):
    """Project the recognized trees with no rule checks on the certificate."""
    def check(kind, name, args):
        if [name, len(args)] not in signature[kind]:
            raise Unsupported(f"{kind} {name}/{len(args)} outside signature")
        return name

    def term(node):
        child, = node.children
        if child.name == "Variable":
            return child.one("Nat").value
        if child.name == "Word":
            return App(check("function", child.value, ()), ())
        if child.name == "Function":
            args = terms(child)
            return App(check("function", child.one("Word").value, args), args)
        raise Unsupported(child.name)

    def terms(node):
        return tuple(term(n) for n in node.one("Terms").all("Term"))

    def literal(node):
        args = terms(node)
        p = check("predicate", node.one("Word").value, args)
        return Lit(node.one("Sign").one("'").value, p, args)

    def clause(node):
        return tuple(literal(n) for n in node.one("Clause").all("Literal"))

    def step(node):
        center, side = [tuple(n.value for n in p.all("Nat")) for p in node.all("Parent")]
        bindings = tuple((b.one("Variable").one("Nat").value, term(b.one("Term")))
                         for b in node.one("Substitution").all("Binding"))
        return Move(node.one("Nat").value, center, side, bindings, clause(node))

    rows = input_tree.all("Row")
    if any(row.one("Nat").value != i for i, row in enumerate(rows)):
        raise NoMatch("nonsequential input labels")
    return Problem(tuple(clause(row) for row in rows),
                   tuple(step(s) for s in trace_tree.all("Step")),
                   trace_tree.one("Nat").value)


def out_term(t):
    if type(t) is int:
        return ["V", t]
    return ["F", t.name, [out_term(a) for a in t.args]]


def out_lit(lit):
    return [lit.sign, lit.pred, [out_term(t) for t in lit.args]]


def out_clause(c):
    return [[i, *out_lit(lit)] for i, lit in enumerate(c)]


def out_move(s):
    return {"id": s.number, "center": list(s.center), "side": list(s.side),
            "sigma": [[v, out_term(t)] for v, t in s.sigma],
            "out": out_clause(s.proposed)}


def export(problem, signature):
    return {"signature": signature,
            "clauses": [[i, out_clause(c)] for i, c in enumerate(problem.clauses)],
            "trace": {"steps": [out_move(s) for s in problem.steps], "end": problem.end}}
