# TauCeti entropy and event-TV reuse

## Source and license

[**TauCeti v4.37.0**](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8),
commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`, was built upstream on
Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
This project uses scoped source ports, not the upstream binaries or
a dependency on the entire library.

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Both source headers are preserved. The [Apache 2.0 license](tauceti/LICENSE)
and a [downstream attribution notice](tauceti/NOTICE) cover the excerpts;
no separate upstream NOTICE accompanied these sources. This attribution
does not change the license of the manuscript or other project files.

- [Variational.lean](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/InformationTheory/KullbackLeibler/Variational.lean#L77-L218),
  upstream SHA-256 `2e10c1ae5a34def906929139422fffb8670dcd2ea294ccc77a2dabcf6913d68f`.
- [Pinsker.lean](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/InformationTheory/KullbackLeibler/Pinsker.lean#L46-L72),
  upstream SHA-256 `e97a9c1379fa7cb6535be984a1d9ee379f13ef687a2e99b78d35f5ba45dbf384`.

## Changes and scope

1. [EntropyDual.lean](../../ColdStartV13/Reuse/TauCeti/EntropyDual.lean)
   keeps lines 77–88, 104–156, and 204–219 of Variational.lean. Proof
   bodies are unchanged. We use the local `ColdStartV13.TauCetiPort`
   namespace, simplified imports, and ordinary Lean file syntax. This gives
   the variational lower bounds, including the support-truncated version,
   not the equality/supremum and semicontinuity theorems.
2. [EventPinsker.lean](../../ColdStartV13/EventPinsker.lean) adapts the
   event theorem from Pinsker.lean. It uses the same variational argument
   and optimal test coefficient `4 * (μ.real s - ν.real s)`. Instead of
   invoking general sub-Gaussian machinery on a centered indicator, it
   computes the uncentered indicator MGF explicitly and uses the downstream
   [BernoulliMGF.lean](../../ColdStartV13/BernoulliMGF.lean) estimate.
   The latter follows from the nonnegative second derivative of the
   quadratic upper bound minus the Bernoulli log-MGF. The new corollary
   `ColdStartV13.TVTransfer.eventTV_le_sqrt_of_klDiv_le` imports the existing
   [TVTransfer.lean](../../ColdStartV13/TVTransfer.lean). It bounds v13's
   *supremum of event differences* by `√(r/2)` for KL at most `r ≥ 0`;
   there is no signed-measure factor of two.
3. [HalfEntropy.lean](../../ColdStartV13/HalfEntropy.lean) is a downstream
   application to v13's `eq:reverse-heat`. Given a first marginal and the
   square-root-weighted exponential test bound, it derives the lower bound
   with half the marginal entropy. The indicator in the variational inequality
   handles zero density exactly, without identifying Lean's `Real.log 0` with
   negative infinity. This is only the entropy-duality step. The analytic
   heat-flow estimate, the cost duality argument and the specific sampler's
   KL estimates remain distinct obligations.

## Replay

On the project's Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, build
`lake build ColdStartV13.EventPinsker ColdStartV13.HalfEntropy`.
The two imports expose the ten declarations below. Check individually
with `#print axioms`; only `propext`, `Classical.choice` and `Quot.sound`
are expected.

```lean
import ColdStartV13.EventPinsker
import ColdStartV13.HalfEntropy

#print axioms ColdStartV13.TauCetiPort.mul_sub_exp_sub_one_le_klFun
#print axioms ColdStartV13.TauCetiPort.integral_sub_integral_indicator_exp_sub_one_eq
#print axioms ColdStartV13.TauCetiPort.ae_mul_sub_indicator_exp_sub_one_le_klFun
#print axioms ColdStartV13.TauCetiPort.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
#print axioms ColdStartV13.TauCetiPort.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
#print axioms ColdStartV13.TauCetiPort.ofReal_integral_sub_log_integral_exp_le_klDiv
#print axioms ColdStartV13.bernoulli_log_mgf_le
#print axioms ColdStartV13.TauCetiPort.two_mul_sq_measureReal_sub_le_klDiv
#print axioms ColdStartV13.TVTransfer.eventTV_le_sqrt_of_klDiv_le
#print axioms ColdStartV13.half_entropy_test
```
