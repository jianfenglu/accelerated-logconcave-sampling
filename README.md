# Accelerated Logconcave Sampling

Research drafts on accelerated log-concave sampling, with a Lean formalization of the warm-start results.

**The manuscript content is AI-generated.** These initial drafts combine OpenAI’s released work with our existing ongoing research and ideas; improved understanding and exposition are in preparation.

**Preliminary status.** These are initial drafts. Our understanding of the arguments and their presentation is still developing, and improved explanations and exposition are forthcoming. Corrections, questions, and suggestions are welcome.

## Manuscripts

### 1. Cold-start sampling with square-root condition-number dependence

[Read the PDF](manuscripts/cold-start.pdf)

The revised 82-page manuscript proposes an every-execution bound of $C_{\nu,\varepsilon}\sqrt{\kappa}\,d^\nu$ original-gradient queries for forward KL error at most $\varepsilon$. It applies to $C^2$ strongly convex potentials with supplied positive lower and upper Hessian bounds and a known minimizer. For each fixed $0<\nu<1$ and $0<\varepsilon\le 1/4$, the bound is uniform in dimension $d$ and condition number $\kappa$, with no relation required between them.

The algorithm starts from an isotropic Gaussian centered at the minimizer and uses only gradients in the exact-real oracle model; it does not call a proximal or Hessian oracle. Section 15 gives the additional cost when only an initial point is supplied. The constants may depend on accuracy and the fixed exponent. The proposed proof is under review, and its Lean formalization is in progress.

### 2. Warm-start sampling with square-root condition-number dependence

[Read the PDF](manuscripts/warm-start.pdf)

For each fixed $\eta>0$, fixed total variation accuracy, and a supplied polynomial squared-$L^2$ warmness bound, this draft gives an every-execution bound of $C\sqrt{\kappa}\,d^\eta$ original-gradient queries. The result assumes sufficiently large dimension and $1\le\kappa\le d^{100}$; the constants and dimension threshold depend on the fixed accuracy, exponent, and warmness bound.

The warm input is supplied, and its preparation is not counted. This warm-start result does not cover cold initialization. The precise input spaces, curvature normalization, and initialization options are stated in the main theorem and its corollary.

The revised manuscript has 46 pages. It uses a Gaussian conditional probability flow with retained momentum, a kinetic heat cycle, recursive conditional-mean evaluation and simultaneous affine iteration.

### Lean formalization

The accompanying [Lean source](lean/warm-start/README.md) formalizes Theorem 1.1 and Corollary 1.2 of the revised warm-start manuscript. See the [theorem correspondence](lean/warm-start/CORRESPONDENCE.md) for exact scope and [build instructions](lean/warm-start/README.md#toolchain-and-build) for the pinned Lean 4.34.1 and mathlib versions. Theorem 1.3 is not included in the formalization. This is a probability/oracle-model formalization, not an extracted numerical sampler.

## Files

- The manuscripts above contain the precise statements, assumptions, and proofs.
- [Manuscripts and sources](SOURCES.md) records the PDF checksums and the sources of inherited material.
- [SHA-256 checksums](SHA256SUMS) identify the manuscript, documentation and Lean source files.

Both query bounds use exact-real computation conventions. They are not arithmetic-runtime or finite-bit complexity bounds. Fixed approximation orders and their constants should be read as stated in each manuscript; no uniform polylogarithmic inverse-accuracy guarantee is asserted.

## Attribution

These results were obtained by combining OpenAI’s released work with our existing ongoing research and ideas.

The manuscripts retain their citations and attribution for earlier work. In particular, adapted analytic material from OpenAI's *Subpolynomial query complexity for well-conditioned log-concave sampling* is accompanied by its [Apache License 2.0](LICENSE).

## Contributors

- Fan Chen, Department of Electrical Engineering and Computer Science, MIT. Email: [fanchen@mit.edu](mailto:fanchen@mit.edu).
- Sinho Chewi, Department of Statistics and Data Science, Yale University. Email: [sinho.chewi@yale.edu](mailto:sinho.chewi@yale.edu).
- Yunbum Kook, University of Michigan. Email: [ybkook@umich.edu](mailto:ybkook@umich.edu).
- Jianfeng Lu, Department of Mathematics, Duke University. Email: [jianfeng@math.duke.edu](mailto:jianfeng@math.duke.edu).
- Yinchen Luo, Department of Mathematics, Duke University. Email: [yinchen.luo@duke.edu](mailto:yinchen.luo@duke.edu).
- Matthew S. Zhang, Department of Mathematics, MIT. Email: [shuns436@mit.edu](mailto:shuns436@mit.edu).

## Feedback

Feedback on the theorem statements, proof details, oracle accounting, and exposition is welcome. Please identify the manuscript and the relevant section or equation when reporting a correction.

