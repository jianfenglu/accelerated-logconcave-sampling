# TauCeti weak lower semicontinuity of relative entropy

[Upstream source: Variational.lean, TauCeti v4.37.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/InformationTheory/KullbackLeibler/Variational.lean#L281-L571),
commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`,
source SHA-256 `2e10c1ae5a34def906929139422fffb8670dcd2ea294ccc77a2dabcf6913d68f`.

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
The [scoped Apache 2.0 license](tauceti/LICENSE) and
[downstream attribution notice](tauceti/NOTICE) cover this source port.

[EntropyLowerSemicontinuous.lean](../../ColdStartV13/Reuse/TauCeti/EntropyLowerSemicontinuous.lean)
retains the bounded-test-function sequence (lines 281–403), its
bounded-continuous approximation and variational supremum (436–521),
and the joint weak lower semicontinuity on finite and probability measure
pairs (539–571). The retained proof bodies are unchanged except that the
pinned Mathlib calls the weak integral continuity lemma
`FiniteMeasure.continuous_integral_boundedContinuousFunction`. Imports are
narrowed, the namespace is localized, and the shared inequality is imported
from [EntropyDual.lean](../../ColdStartV13/Reuse/TauCeti/EntropyDual.lean).

The downstream [HeatEndpoint.lean](../../ColdStartV13/HeatEndpoint.lean)
applies this reusable weak lower semicontinuity to the actual Gaussian
add-noise laws. Bounded dominated convergence proves continuity in the weak
topology, and common-kernel KL data processing gives the matching upper
bound. There is no density, smoothness, moment, or finiteness assumption for
this extended-valued endpoint. The integrated real-valued de Bruijn formula
uses finite initial KL and the finite second moments required by
[HeatTail.lean](../../ColdStartV13/HeatTail.lean); its Fisher integrability
in time follows from the nonnegative derivative of minus relative entropy.

## Replay

Build `lake build ColdStartV13.HeatEndpoint` with Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The key reusable declarations
are audited with:

```lean
import ColdStartV13.HeatEndpoint

#print axioms ColdStartV13.TauCetiPort.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one
#print axioms ColdStartV13.TauCetiPort.lowerSemicontinuous_klDiv_probabilityMeasure
#print axioms ColdStartV13.HeatEndpoint.tendsto_heatLaw_klDiv_right_zero
#print axioms ColdStartV13.HeatEndpoint.gaussian_relative_deBruijn_integrated_zero
```
