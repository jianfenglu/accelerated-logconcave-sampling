# Conditional KL chain rule reuse

`ColdStartV13/Reuse/TauCeti/ConditionalKL.lean` extracts the kernel
chain rule (and the conditional term's measurability / Radon–Nikodym
preliminaries) from [TauCeti v4.37.0,
`ChainRule.lean`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/InformationTheory/KullbackLeibler/ChainRule.lean#L84-L170).
The pinned upstream source (LF bytes) has SHA-256
`b1cc62ff2b9755eb120ec58195c5c097ab7452f0d57128351fc6f5d96c0f3a14`.
We use plain Lean 4.34.1 imports, restrict the import scope to Mathlib,
and place the project exports in `ColdStartV13.TauCetiPort`. The
proofs of retained theorems are unchanged. The source copyright and
the [scoped Apache-2.0 license](tauceti/LICENSE) apply.
