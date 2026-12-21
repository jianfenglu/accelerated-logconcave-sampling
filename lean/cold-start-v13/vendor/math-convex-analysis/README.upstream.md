# Scoped Moreau-envelope dependency

The eight files in `ConvexAnalysis/` are imported from Harald Schilly's
[math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis/tree/f6cda8ffd25dc0609c51f63e16c7d57d350d0a7c),
at exact revision `f6cda8ffd25dc0609c51f63e16c7d57d350d0a7c`.
Their upstream copyright and attribution headers are preserved. The copy
of the upstream Apache-2.0 license here applies to those files only; no
license is assigned to the surrounding manuscript or project by this
vendor import. The upstream tree at this commit has no NOTICE file.
`SHA256SUMS.upstream` records the original bytes.

Only one upstream proof line changes: `FiniteDimensional.completeSpace`
is `FiniteDimensional.complete` in the pinned Mathlib. The file also
carries a local change notice. The complete diff is
`mathlib-4.34.1.patch`. The small module root `ConvexAnalysis.lean` and
`UnitMoreauAudit.lean` are local, not upstream copied files.

The needed declaration closure is MoreauEnvelope → Prox → FenchelMoreau.
FenchelMoreau imports Conjugate and SubgradientExistence, which need
Subgradient, Continuity, and Basic. The upstream Lean version is
`v4.37.0-rc1` with Mathlib
`d747d5237e0ed5c590edf2e8a9bf17702373c0a4`. The scoped port is verified
against Lean `v4.34.1` and this project's unchanged Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Integration and replay

Add a local library to the project's `lakefile.toml`:

```toml
[[lean_lib]]
name = "ConvexAnalysis"
srcDir = "vendor/math-convex-analysis"
```

No network dependency, extra package, imported manuscript, or toolchain
change is needed for the vendor itself. Add a root project import of
`ColdStartV13.MoreauFallback` if desired. With the local library configured:

```sh
lake build ConvexAnalysis ColdStartV13.MoreauFallback
lake env lean -DautoImplicit=false -DwarningAsError=true \
  vendor/math-convex-analysis/UnitMoreauAudit.lean
```

The native `MoreauCurvature` module assumes exact proximal minimizers
and proves the modulus s/(1+s). `MoreauFallback` uses the imported
proper convex lower-semicontinuous Hilbert-space theorems to supply
minimizers, specialize the envelope gradient to γ = 1, and obtain the
real-valued fallback curvature 1/(1+1/s). This does not constitute a
proof of the full finite-κ fallback (rounding, approximate-minimizer
algorithm, and LMC/TV/query analysis remain separate).
