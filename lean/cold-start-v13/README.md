# Cold-start sampling v13 (Lean 4)

This project formalizes Theorem 1 of the [pinned v13 PDF](../../manuscripts/cold-start.pdf).
The certificate is [`ColdStartV13.V0808GainChronologicalClosed.actual`](ColdStartV13/V0808GainChronologicalClosed.lean), whose exact output-law and cost claims are stated in [`V0107Main.NativeMain`](ColdStartV13/V0107Main.lean).

With Elan and Git installed, run from this directory:

```sh
lake exe cache get
lake build
lake env lean scripts/Verify.lean
```

The project pins Lean 4.34.1 and Mathlib in the build files. The upstream verification record reports a successful strict incremental native build and standard-only axiom checks on the identical production sources. The scope is an exact-real oracle guarantee, not an extracted floating-point sampler.

See the [theorem correspondence](docs/verification/SOURCE-ENDPOINTS.md) and [third-party notices](docs/THIRD_PARTY_NOTICES.md). Original release material is distributed with the repository's [Apache 2.0 license](../../LICENSE); third-party components retain their accompanying notices and terms.
