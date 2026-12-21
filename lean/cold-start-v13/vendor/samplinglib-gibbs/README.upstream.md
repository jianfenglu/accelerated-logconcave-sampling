# Samplinglib Gibbs inequalities (scoped vendored subset)

Upstream: [DakeBU/Automization-Sampling-Optimisation-Geometry-Lib](https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib)
at revision [9af99ffa3ff281d016cd5ecac34ba4512ec144dd](https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib/tree/9af99ffa3ff281d016cd5ecac34ba4512ec144dd).
The pinned subset contains the 42 upstream Lean sources in
`closure-manifest.json`, in dependency order. `SamplinglibGibbs.lean` and
`SamplinglibGibbsAudit.lean` are downstream import/audit glue. The upstream
package is not otherwise redistributed here.

## License and attributions

The Apache-2.0 grant and notices in this directory concern **only this
vendored subset**, not any other ColdStartV13 source, manuscript, or repository
content. The upstream LICENSE, NOTICE, NOTICE.md, LICENSE_SCOPE.md and
CITATION.bib are copied verbatim. Their references to other upstream components
do not imply those components are included here. The upstream source headers
are retained; each adapted source is marked in the file. In particular,
`AutoSamplingTheory/TechnicalLemmas/Analysis/Calculus/Cutoff.lean`
carries Yuanhe Zhang's Apache-2.0 copyright and attributes Yuanhe Zhang,
Jason D. Lee and Fanghui Liu. It preserves the reference to
`SLT.GaussianSobolevDense.Defs` in
[YuanheZ/lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory/tree/d0f506f0a695018265dccb33bcb05e2f5ca1c876).
No third-party articles, reference datasets, or external repositories are
included. Mathlib retains its separate license.

## Build and audit

With downstream Lean **4.34.1** and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, add the library stanza in
`lake-library.toml.example` to the downstream `lakefile.toml`. Then
`lake build SamplinglibGibbs` and
`lake env lean vendor/samplinglib-gibbs/SamplinglibGibbsAudit.lean`.
These are separate compilation targets; applications only need
`import SamplinglibGibbs`. The upstream public declaration names under
`AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities` are preserved.
Current narrow Gaussian pieces in the downstream
`ColdStartV13.Reuse.Samplinglib` namespace are not removed or imported here;
their declaration names do not collide with these.
Do not also import a second package providing the same `AutoSamplingTheory`
modules into the downstream project.

The source replay keeps `warningAsError` and exempts two newer Lean style
checks for this vendor only: unused automatically included section variables
and `letI` style on proofs. The file `mathlib-4.34.1.patch` records all eight
modified files:

- GradientAlgebra / LaplacianProduct: narrow umbrella tactic imports.
- CarreDuChamp: replace the deprecated Mathlib real-number import alias by
  the exact successor it re-exports.
- WeakGenerator: replace the unrelated `AutoSamplingTheory.Probability` import
  by a direct proof of the same measure-map derivative transport using
  `Mathlib.integral_map`. This removes two unrelated Samplinglib modules
  from the closure.
- OrdinaryWeakResolvent / LocalizedWeakResolvent: remove tactic steps after
  conversions that now close definitionally.
- CompactPoissonSmoothGraph: pass the existing measurability witness explicitly
  to `eLpNorm_exponent_top` after the Mathlib seminorm API change.
- CompactWeightedPoissonCoercivity: use existing AE measurability hypotheses and
  `MemLp.eLpNorm_lt_top` accessors required by the newer Mathlib API.

`SHA256SUMS.upstream` records the original bytes at the pin. Running
`sha256sum -c SHA256SUMS.vendored` from this directory checks the staged bytes.
The checksums cover only the listed 42 upstream modules, not downstream glue.

## Mathematical scope

`GibbsC1Poincare.gibbs_c1_variance_poincare` supplies the scalar C¹ test
variance bound on a concrete normalized Gibbs law, given (C^2) potential,
both global Hessian bounds, positive finite normalizer, and test/gradient
(L^2) hypotheses. `GibbsLinearCovarianceUpper.gibbs_linear_covariance_upper`
gives the isotropic covariance upper bound with the additional position
(L^2) hypothesis. They do not supply anisotropic Brascamp–Lieb,
log-Sobolev, Talagrand, or a C¹,¹-to-smooth transfer. Those are separate
downstream obligations.
