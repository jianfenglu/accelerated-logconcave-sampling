# TauCeti finite conditional transport lift

[Compact.lean, stable TauCeti v4.37.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/MeasureTheory/OptimalTransport/Duality/Compact.lean#L174-L234),
commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`,
source SHA-256 `5c90fd078049a6dfc30286d722f2ef397161c9babfd77b17e9e8bb38d78bfae7`.

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
The [scoped Apache-2.0 license](tauceti/LICENSE) and
[downstream attribution notice](tauceti/NOTICE) apply.

[QuadraticFiniteLift.lean](../../ColdStartV13/QuadraticFiniteLift.lean) adapts
the original private row/column nonzero-fiber lemmas and conditional gluing
proof. It uses the same checked conditional-probability and finite-sum map
identities on the pinned Mathlib, but replaces the donor's Fin/PMF/
TransportMatrix structure with explicit rows and columns on finite
measurable spaces. The added code-recovery theorem proves that the
complete matrix is exactly the pushforward of the lift. The added cost
theorem accounts for separate averaged errors against the two original
marginals. No transport-matrix optimality, Kantorovich duality, or finite
quantizer construction is asserted by this imported slice.

Replay with `lake build ColdStartV13.QuadraticFiniteLift` on Lean 4.34.1,
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
