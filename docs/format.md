# Certificate format

Each invocation reads two UTF-8 JSON files. The first fixes the problem independently of the certificate. Objects have exactly the specified keys. Arrays preserve order. IDs and indices are zero-based natural numbers.

## Terms and clauses

| Value | Meaning |
|---|---|
| `0` | Local variable 0 |
| `"John"` | Nullary function symbol, a constant |
| `{"fn":"f","args":[0,"a"]}` | Application of the binary function f |
| `{"pos":false,"pred":"P","args":[0]}` | Negative unary literal |
| `[]` in a clause position | The empty disjunction |

Names are nonempty and case-sensitive. A function object must have at least one argument. Function nesting is limited to 128 applications by the decoder. A predicate may have zero arguments. The interpreted signature separates symbol kind, name and arity. A one-argument P and a two-argument P are different predicate symbols. There is no unique-names assumption for constants.

Each clause denotes the universal closure of its disjunction, with an independent variable environment. The input is the conjunction of the clauses. An empty conjunction has no empty clause.

```json
{"clauses":[
  [{"pos":true,"pred":"P","args":[0]}],
  [{"pos":false,"pred":"P","args":["a"]}]
]}
```

## Steps

```json
{"steps":[
  {"id":2,"left":0,"right":1,"leftIdx":0,"rightIdx":0,
   "bindings":[[0,"a"]],"result":[]}
],"finalId":2}
```

1. Inputs have IDs 0 through n−1. Step k must have ID n+k. Its parent IDs must already exist. Reuse of a parent is allowed. No step supplies new premises.
2. On each use, first rename every variable i in the left parent to 2i and in the right parent to 2i+1. These images are disjoint even when the same clause is used twice.
3. Read each binding as a pair of renamed variable and term. Domain keys are unique. The substitution acts simultaneously on both renamed parents, including all unselected occurrences. Untouched variables map to themselves. Terms in the range are inserted once, without chasing bindings. There is no recursive variable assignment or implicit unification.
4. Select the occurrences `leftIdx` and `rightIdx` in the instantiated clauses. They must have opposite signs and exactly equal predicate symbols and argument lists. Remove exactly those occurrences. Append the remaining right literals after the remaining left literals. Compare the entire sequence with `result`, including variable numbers and duplicates. No sorting, factoring or renaming is implicit in this comparison.
5. The final ID must be the last step ID and its clause must be empty. With zero steps the final ID must directly name an empty input clause.

The ordinary checker allows any earlier parent. The additional linear guard checks the center chain, last left pivot and input-only right parent. The CLI runs ordinary checks first. A linear rejection can therefore be separated from an invalid inference.

## Worked data

The two [Scrooge](../Examples/data/scrooge.cnf.json) traces share the input and start with left parent 0. The [ordinary trace](../Examples/data/scrooge.trace.json) selects its first literal. The [linear trace](../Examples/data/scrooge-linear.trace.json) selects its last literal. At step 11 of the latter, two identical negative literals survive. They are removed at steps 12 and 14 by independent uses of input 1. This is intentional.

The [ancestor control](../Tests/data/ancestor.trace.json) uses the already derived clause 4 as the right parent at step 7. It is an ordinary refutation. Its rejection in linear mode isolates the input-only restriction.

## Trust boundary

`Resolution.verify` and `Resolution.verifyLinear` return diagnostic verdicts. The corresponding `check` functions test whether the same verdict is successful. Their soundness theorems quantify over every typed input, certificate, nonempty domain and interpretation in the specified universe. The JSON parser, file system, compiler, runtime, original problem formulation and supply of the intended input are separate trust concerns. The kernel-checked examples do not rely on compiled evaluation. No format compatibility with TPTP, TSTP or another proof system is implied.
