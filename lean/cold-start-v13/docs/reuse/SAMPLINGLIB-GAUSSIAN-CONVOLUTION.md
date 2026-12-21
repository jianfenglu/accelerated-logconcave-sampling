# Samplinglib Gaussian convolution reuse

The only copied Lean source is the scoped extract
[`ColdStartV13/Reuse/Samplinglib/GaussianConvolutionRegularity.lean`](../../ColdStartV13/Reuse/Samplinglib/GaussianConvolutionRegularity.lean).
Its upstream is Samplinglib / ASTIS (DakeBU, Automization-Sampling-Optimisation-Geometry-Lib),
commit `9af99ffa3ff281d016cd5ecac34ba4512ec144dd`:

- [Original GaussianConvolutionRegularity.lean](https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib/blob/9af99ffa3ff281d016cd5ecac34ba4512ec144dd/AutoSamplingTheory/TechnicalLemmas/Measure/GaussianConvolutionRegularity.lean)
- Upstream file SHA-256: `37fac669ee54535870e2b7e46cb5a848966a2e02100b90cb168db5a11bf9f043`
- Downstream extract SHA-256: `dd05bd73b6bb5a102424723a189e35aa237f2f3bfc1c0b03e55c1a315fe89780`

## Scope and notices

Samplinglib's pinned [license scope](https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib/blob/9af99ffa3ff281d016cd5ecac34ba4512ec144dd/LICENSE_SCOPE.md)
covers project-original Lean code under Apache-2.0 unless a file or identified
component specifies otherwise. The selected source has no separate file notice
or identified third-party code exclusion. The copyright attribution, Apache
[LICENSE](samplinglib/LICENSE), [NOTICE](samplinglib/NOTICE), and
[license scope](samplinglib/LICENSE_SCOPE.md) are preserved for this extract.
The imported Mathlib dependency retains its own license. Cited papers and
textbooks, restricted reference data, unrelated upstream components, the
v13 manuscript, and the rest of this Lean project are not sublicensed by
this reuse. No upstream endorsement is implied.

## Changes

- Added the downstream provenance/copyright notice and scoped namespace to
  avoid colliding with the original library module.
- Replaced the umbrella `Mathlib.Tactic` import with Linarith, Ring, Positivity,
  NormNum, and FieldSimp.
- Removed the GaussianAugmentation import, private `gaussianDensity` proof,
  and public `gaussian_convolution_potential_c2` theorem combining actual
  marginal density identification with regularity. The two more upstream
  source modules IsotropicGaussianDensity and RadonNikodym are not copied.
- Kept the upstream analytic `gaussianNormalizerRegularity` proof, added a
  public C²-only wrapper `gaussian_convolution_integral_potential_c2`, and
  retained the statement and mathematical proof of
  `gaussian_convolution_derivatives`.
- Made Lean 4.34.1 linter-only adjustments: two redundant sequence focuses
  replaced with ordinary sequencing, unused typeclass scopes explicitly omitted
  in two private helpers, and two `haveI` binders replaced with proof-local
  `have`. No probability, moment, or smoothness hypotheses were added.
- [`ColdStartV13/GaussianConvolution.lean`](../../ColdStartV13/GaussianConvolution.lean)
  is downstream consumer code: set variance `η = r²` and use the exact positive
  prefactor. The Hessian formula is the first equality of v13 §3
  `eq:hessian` for the explicit Gaussian convolution potential, with the
  posterior represented by the explicit Gaussian tilt. The second equality via
  expected Hessians and score covariance, posterior disintegration, actual
  marginal-density identification, and quantitative curvature estimates remain
  separate.

## Recheck

These modules are under the existing `ColdStartV13` Lean library. Build the
consumer using `lake build ColdStartV13.GaussianConvolution`; it imports the
donor extract. For the default library build, import
`ColdStartV13.GaussianConvolution` in the aggregate entry point.
