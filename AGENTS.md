# Working agreement

- Keep the theorem boundary at typed, equality-free, universally closed first-order clauses with nonempty domains. Preserve explicit pivots, fresh parent variables, simultaneous substitution, sequence equality and a final empty clause.
- Distinguish ordinary resolution from the restricted linear-input-last guard. Do not claim a full OL calculus, clausification correctness, MGU verification, a decision procedure, completeness or novelty.
- Define linear inference independently of the checker. Preserve the correspondence for every aligned trace and every plan of apart parent names. Check the original trace before any canonicalization.
- Keep proof terms kernel-checkable. No proof holes, additional axioms, unsafe shortcuts or native evaluation in the proof chain. Extend Tests/Axioms.lean and exercise both success and diagnostic rejection when rules change.
- Use scripts/prepare for pinned dependencies, scripts/proof lake build Resolution.Renaming for a focused check, scripts/accept NEW_DIR for clean acceptance, and scripts/paper INPUT EMPTY_OUTPUT for independent technical typesetting. Honor the agreed run budget. Report PASS, FAIL or NOT RUN only with evidence.
- Git holds code, test data and reproducibility instructions. Keep the manuscript, source documents, styles, PDFs, full prompts, audit logs, hashes of private files and private URLs in the private author area. Never put secrets, the home directory or the Docker socket into a container.
- Record model identification, substantive prompts without secrets, changes, human verification tasks and the tested Git SHA in the private log. Do not generate manuscript text or declarations. Publication decisions belong to both authors.
- For the experimental NFK subset, use `comparisons/nfk/run CHECK_CERT NEW_DIRECTORY`. Freeze ordered data before replay. Keep the recognizer isolated from Lean and reference outputs. Identify local FOL terminals separately from the source notation. Count task data only. Keep the unchanged proof suite out of comparison runs.
- Review staged content and destination privacy before pushing. Use no force push and grant no new access.
