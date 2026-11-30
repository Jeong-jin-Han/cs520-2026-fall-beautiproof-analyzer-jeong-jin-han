# Control run for the AI repair loop

The same five hiding proofs as `../ailoop/` (`../ailoop/Original.lean`), repaired by a new agent
that saw only the line-shape rule's verdict (`feedback.txt`: flagged when a proof uses `<;>` twice
or more, `first` or `sorry`), never BeautiProof. Stop condition: compiles, the rule flags nothing,
statements and definitions unchanged.

Result, measured afterwards with BeautiProof: all 5 hiding proofs are block proofs, `--sigs`
identical, 12/12 theorems block proofs. The rule's false positive (`ai_even_double`, a clean proof)
was rewritten too. So this small run does not show that per-case explanations are needed for
repair; see design doc §7.
