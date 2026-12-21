# TauCeti finite transport minimax

[Finite/Duality.lean, stable TauCeti v4.37.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/MeasureTheory/OptimalTransport/Finite/Duality.lean#L141-L597),
commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`;
retrieved source (LF line endings) SHA-256 `25659ec7cf24523955fa7f29680cf879f82e5edee1254cb1774683ac65dd52c4`.

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
The [scoped Apache-2.0 license](tauceti/LICENSE) and
[downstream attribution notice](tauceti/NOTICE) apply.

`ColdStartV13.FiniteTransportDuality` adapts the finite sum algebra, simplex
Lagrangian, and Sion minimax proof. The local interface takes arbitrary real
nonnegative weights of total one, uses the pinned Mathlib Sion theorem directly,
and constructs epsilon-optimal feasible potentials without the upstream PMF
matrix dependency or its theorem on dual attainment. The real primal minimizer
is attained; the dual supremum is proved exactly equal to its value.
