# Working agreement

- Keep soundness at typed, equality-free, universally closed first-order clauses on nonempty carriers. Preserve explicit occurrence indices, apart parent names, simultaneous substitution, exact list equality and empty-clause closure.
- Keep the inductive linear rules independent of the Boolean checker. Preserve per-certificate correspondence and transport for arbitrary apart embeddings. Check the original trace before canonicalizing. Treat search, completeness, full ordered linear resolution and general clausification as separate questions.
- Keep proofs kernel-checkable. If a rule changes, check its success and rejection paths and update the transitive axiom audit as needed. Use the pinned Docker build and focused checks in `docs/reproduce.md`. Record which results were executed and which were checked against existing evidence.
- Preserve the frozen ordered fixtures and isolate the experimental NFK recognizer from Lean and reference outputs. Distinguish the NFK grammar sources from the local replay operations. Count the supplied task data and required metadata.
- For AnTT list proofs, run step 7 of `docs/reproduce.md` from an empty proof cache. Check the named statements with both kernels and keep the negative test separate. Limit conclusions to the list properties those statements establish.
- Keep private inputs, prompts and audit logs outside the repository. Keep credentials, home directories and the Docker socket out of project containers.
- Before pushing, inspect the staged changes and confirm the authorized sender and private destination. Use an ordinary fast-forward push to the working branch. Changes to access or the default branch require separate authorization.
