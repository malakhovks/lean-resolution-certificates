"""Original FOL terminal library for a restricted trace experiment.

This library is separate from the metalanguage. Each terminal is a partial
state transformation. It receives no reference results other than the
claims in the candidate certificate. No prover, checker or codec is called.
"""
from dataclasses import dataclass, replace

from metalanguage import recognize
from surface import App, Lit, out_clause, out_lit, out_move


class Violation(Exception):
    def __init__(self, number, reason, state):
        super().__init__(number, reason)
        self.number = number
        self.reason = reason
        self.state = state


@dataclass(frozen=True)
class State:
    db: tuple = ()
    events: tuple = ()
    step: object = None
    parents: tuple = ()
    apart: tuple = ()
    instances: tuple = ()
    pivots: tuple = ()
    residual: tuple = ()
    joined: tuple | None = None
    matched: bool = False
    closed: bool = False


def transform(c, image):
    # Simultaneous substitution: do not revisit the image at a variable.
    def term(t):
        if type(t) is int:
            return image(t)
        return App(t.name, tuple(term(a) for a in t.args))

    return tuple(Lit(l.sign, l.pred, tuple(term(t) for t in l.args)) for l in c)


def evidence(s):
    data = out_move(s.step)
    data["renamed"] = list(map(out_clause, s.apart))
    data["instances"] = list(map(out_clause, s.instances))
    data["selected"] = list(map(out_lit, s.pivots))
    data["calculated"] = out_clause(s.joined) if s.joined is not None else None
    return data


def run(rules, problem):
    inputs = problem.clauses

    def begin(s):
        return replace(s, db=inputs)

    def read(s):
        if len(s.events) == len(problem.steps):
            return None  # The only normal end of the repeated unit.
        m = problem.steps[len(s.events)]
        if m.number != len(s.db):
            raise Violation(m.number, "bad-id", replace(s, step=m))
        return replace(s, step=m)

    def parents(s):
        m = s.step
        l, r = m.center[0], m.side[0]
        if l >= len(s.db) or r >= len(s.db):
            raise Violation(m.number, "bad-parent", s)
        if s.events and l != len(s.db) - 1:
            raise Violation(m.number, "wrong-center", s)
        if r >= len(inputs):
            raise Violation(m.number, "non-input-side", s)
        return replace(s, parents=(s.db[l], inputs[r]))

    def apart(s):
        a, b = s.parents
        return replace(s, apart=(transform(a, lambda x: 2 * x),
                                 transform(b, lambda x: 2 * x + 1)))

    def instantiate(s):
        d = dict(s.step.sigma)
        if len(d) != len(s.step.sigma):
            raise Violation(s.step.number, "repeated-binding", s)
        return replace(s, instances=tuple(transform(c, lambda x: d.get(x, x))
                                          for c in s.apart))

    def select(s):
        m = s.step
        a, b = s.instances
        i, j = m.center[1], m.side[1]
        if i >= len(a) or j >= len(b):
            raise Violation(m.number, "bad-index", s)
        if i + 1 != len(a):
            raise Violation(m.number, "not-last", s)
        return replace(s, pivots=(a[i], b[j]), residual=(a[:i], b[:j], b[j + 1:]))

    def complement(s):
        x, y = s.pivots
        if x.sign == y.sign or x.pred != y.pred or x.args != y.args:
            raise Violation(s.step.number, "not-complementary", s)
        return s

    def join(s):
        xs, ys, zs = s.residual
        return replace(s, joined=xs + ys + zs)

    def compare(s):
        if s.joined != s.step.proposed:
            raise Violation(s.step.number, "wrong-result", s)
        return replace(s, matched=True)

    def append(s):
        if not s.matched:
            raise RuntimeError("comparison missing")
        return State(db=s.db + (s.joined,), events=s.events + (evidence(s),))

    def finish(s):
        if len(s.events) != len(problem.steps):
            return None
        index = problem.end
        if s.events and index != len(s.db) - 1:
            raise Violation(index, "bad-final-id", s)
        if index >= len(s.db) or s.db[index]:
            raise Violation(index, "not-empty", s)
        return replace(s, closed=True)

    def terminal(operation):
        def apply(s):
            new = operation(s)
            return None if new is None else (new, None)
        return apply

    ops = (begin, read, parents, apart, instantiate, select, complement, join,
           compare, append, finish)
    library = {op.__name__.capitalize(): terminal(op) for op in ops}
    try:
        state, tree = recognize(rules, "Replay", State(), library, lambda s: s.closed)
    except Violation as err:
        return {"outcome": {"status": "rejected", "id": err.number, "reason": err.reason},
                "events": list(err.state.events),
                "failed": evidence(err.state) if err.state.step is not None else None}
    return {"outcome": {"status": "replayed", "clauses": len(inputs),
                        "steps": len(state.events), "end": problem.end,
                        "clause": out_clause(state.db[problem.end])},
            "events": list(state.events),
            "program": [[node.name for node in step.children]
                        for step in tree.all("Inference")]}
