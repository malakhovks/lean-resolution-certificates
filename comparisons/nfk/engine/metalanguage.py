"""A small recognition-only reconstruction of the 2015 NFK metalanguage.

A successful derivation returns a new state plus a tree of named matches.
The state can be a token cursor or a replay record. Matchers must be pure.
A terminal returning None means a local mismatch. Unsupported syntax or a
violated rule raises a separate exception and is never an empty match.
"""
import re
from dataclasses import dataclass
from typing import Any


class Unsupported(Exception):
    pass


class NoMatch(Exception):
    pass


NAME = re.compile(r"[A-Za-z][A-Za-z0-9]*")
LEX = re.compile(r"[ \t\r\n]+|[A-Za-z][A-Za-z0-9]*|'[^'\r\n]+'|[=();/]")


@dataclass(frozen=True)
class Node:
    name: str
    children: tuple = ()
    value: Any = None

    def all(self, name):
        return [t for t in self.children if t.name == name]

    def one(self, name):
        t, = self.all(name)
        return t


def lex(source):
    pos = 0
    while pos < len(source):
        m = LEX.match(source, pos)
        if not m:
            raise Unsupported(f"metalanguage character at {pos}")
        if not m[0].isspace():
            yield m[0]
        pos = m.end()


def compile_rules(source):
    """Compile names, terminals, strings, concatenation, choice and star."""
    words = iter(lex(source))
    token = next(words, None)
    rules, refs = {}, set()

    def take():
        nonlocal token
        item = token
        token = next(words, None)
        return item

    def expect(item):
        if take() != item:
            raise Unsupported(f"expected {item}")

    def expression():
        options = []
        while True:
            parts = []
            while token not in (None, ")", ";", "/"):
                term = take()
                if term == "(":
                    parts.append(("star", expression()))
                    expect(")")
                elif term.startswith("'"):
                    parts.append(("text", term[1:-1]))
                elif NAME.fullmatch(term):
                    parts.append(("name", term))
                    refs.add(term)
                else:
                    raise Unsupported(f"element {term!r}")
            if not parts:
                raise Unsupported("empty expression")
            options.append(tuple(parts))
            if token != "/":
                return tuple(options)
            take()

    while token is not None:
        name = take()
        if not NAME.fullmatch(name) or name in rules:
            raise Unsupported(f"invalid or repeated name {name!r}")
        expect("=")
        rules[name] = None if token == ";" else expression()
        expect(";")
    if not rules or refs - rules.keys():
        raise Unsupported(f"missing definitions {sorted(refs - rules.keys())}")
    return rules


def recognize(rules, start, state, terminals, complete, literal=None):
    """Explore alternative splits, keeping only a full recognition.

    Terminal callbacks return (next state, value) or None. A quoted literal
    consumes one exact object token. Unproductive recursion is unsupported.
    """
    required = {k for k, body in rules.items() if body is None}
    if set(terminals) != required or start not in rules:
        raise Unsupported("terminal library or start name mismatch")

    def named(name, at, active):
        body = rules[name]
        if body is None:
            result = terminals[name](at)
            if result is not None:
                after, value = result
                yield after, (Node(name, value=value),)
            return
        if (name, at) in active:
            raise Unsupported("left or non-consuming recursion")
        for after, children in choice(body, at, active + ((name, at),)):
            yield after, (Node(name, children),)

    def atom(item, at, active):
        op, arg = item
        if op == "name":
            yield from named(arg, at, active)
        elif op == "text":
            if literal is None:
                raise Unsupported("no literal library")
            after = literal(arg, at)
            if after is not None:
                yield after, (Node("'", value=arg),)
        elif op == "star":
            for mid, prefix in choice(arg, at, active):
                if mid == at:
                    raise Unsupported("nullable iteration")
                for after, suffix in atom(item, mid, active):
                    yield after, prefix + suffix
            yield at, ()
        else:
            raise Unsupported(op)

    def sequence(parts, at, active):
        if not parts:
            yield at, ()
            return
        for mid, first in atom(parts[0], at, active):
            for after, rest in sequence(parts[1:], mid, active):
                yield after, first + rest

    def choice(options, at, active):
        for parts in options:
            yield from sequence(parts, at, active)

    for after, (tree,) in named(start, state, ()):
        if complete(after):
            return after, tree
    raise NoMatch(start)
