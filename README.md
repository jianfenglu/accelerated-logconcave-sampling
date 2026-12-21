# Accelerated Logconcave Sampling

A research draft on accelerated cold-start log-concave sampling, with a Lean formalization of its main result.

**The manuscript content is AI-generated.** This initial draft combines OpenAI’s released work with our existing ongoing research and ideas; improved understanding and exposition are in preparation.

**Preliminary status.** This is an initial draft. Our understanding of the arguments and their presentation is still developing, and improved explanations and exposition are forthcoming. Corrections, questions, and suggestions are welcome.

## Cold-start sampling

*Accelerated cold-start sampling by Gaussian observations, Version 13*

### Manuscript

[Read the PDF](manuscripts/cold-start.pdf)

For a differentiable strongly convex target with Lipschitz gradient, supplied curvature bounds, and a known minimizer, Version 13 attains total variation error at most $\varepsilon$ for $d\ge 1$ and $0<\varepsilon\le 1/4$. Every execution uses at most $C\sqrt{\kappa}\exp(C\sqrt{\log u\,\log\log u})$ gradient queries, with $u=\max\{d,\varepsilon^{-1},16\}$, and $O(d)$ times that many additional exact-real operations. There is no restriction relating $\kappa$ and $d$.

### Lean formalization

[Lean source and build instructions](lean/cold-start-v13/README.md)

The Lean certificate is [`ColdStartV13.V0808GainChronologicalClosed.actual`](lean/cold-start-v13/ColdStartV13/V0808GainChronologicalClosed.lean). This formalizes Theorem 1 in the exact-real oracle model. The older forward-KL draft remains in the [v0.2.0 release](https://github.com/jianfenglu/accelerated-logconcave-sampling/releases/tag/v0.2.0) and is not the theorem certified here.

## Files

- The linked manuscript contains the precise statements, assumptions, and proofs.
- [Manuscripts and sources](SOURCES.md) records the PDF checksums and the sources of inherited material.
- [SHA-256 checksums](SHA256SUMS) identify the manuscript, documentation and Lean source files.

The cold-start theorem bounds gradient queries and modeled exact-real operations. It does not claim finite-bit complexity or floating-point runtime. Fixed approximation orders and their constants should be read as stated in each manuscript; no uniform polylogarithmic inverse-accuracy guarantee is asserted.

## Attribution

These results were obtained by combining OpenAI’s released work with our existing ongoing research and ideas.

The manuscript retains their citations and attribution for earlier work. In particular, adapted analytic material from OpenAI's *Subpolynomial query complexity for well-conditioned log-concave sampling* is accompanied by its [Apache License 2.0](LICENSE).

## Contributors

- Fan Chen, Department of Electrical Engineering and Computer Science, MIT. Email: [fanchen@mit.edu](mailto:fanchen@mit.edu).
- Sinho Chewi, Department of Statistics and Data Science, Yale University. Email: [sinho.chewi@yale.edu](mailto:sinho.chewi@yale.edu).
- Yunbum Kook, Computer Science and Engineering, University of Michigan. Email: [ybkook@umich.edu](mailto:ybkook@umich.edu).
- Jianfeng Lu, Department of Mathematics, Duke University. Email: [jianfeng@math.duke.edu](mailto:jianfeng@math.duke.edu).
- Yinchen Luo, Department of Mathematics, Duke University. Email: [yinchen.luo@duke.edu](mailto:yinchen.luo@duke.edu).
- Matthew S. Zhang, Department of Mathematics, MIT. Email: [shuns436@mit.edu](mailto:shuns436@mit.edu).

## Feedback

Feedback on the theorem statements, proof details, oracle accounting, and exposition is welcome. Please identify the manuscript and the relevant section or equation when reporting a correction.

