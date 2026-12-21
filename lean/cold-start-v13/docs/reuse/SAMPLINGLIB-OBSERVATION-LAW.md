# Samplinglib Gaussian joint law

This additional reuse is from the same [Samplinglib revision
9af99ffa3ff281d016cd5ecac34ba4512ec144dd](https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib/tree/9af99ffa3ff281d016cd5ecac34ba4512ec144dd)
as the Gaussian convolution extract. Existing
[LICENSE](samplinglib/LICENSE), [NOTICE](samplinglib/NOTICE), and
[LICENSE_SCOPE](samplinglib/LICENSE_SCOPE.md) apply to the copied donor
code only. The original module names and source hashes are:

| Original source | Exact upstream SHA-256 |
| --- | --- |
| AutoSamplingTheory/TechnicalLemmas/Measure/RadonNikodym.lean | 12146654d4036bf8601a48786572d11fe46b69a4d84ab5a61c1aa25cc0848317 |
| AutoSamplingTheory/TechnicalLemmas/Measure/IsotropicGaussianDensity.lean | 08eaba5759c1f514e80c58123f6a7c4c9f1ffc18c4d20df3a93b6e718fae25d7 |
| AutoSamplingTheory/ExampleCases/ProximalBPS/GaussianAugmentation.lean | e3075df55a8ac80ccb3e1df44f11a47661d6b517464cf69069afc2734fd175ee |

The downstream files at `ColdStartV13/Reuse/Samplinglib/` preserve the
proofs and put the module imports and namespace in the repository's scoped
reuse package. Modified-file notices identify that change. Original v13
consumers `PosteriorCore` and `ObservationLaw` supply a Markov kernel,
prove exact disintegration relative to the actual observation marginal
and recover the prior by mixing. No input moment or absolute-continuity
assumption is imposed on the prior. The result concerns the exact add-noise
observation, not every later shifted posterior observation in §3.
