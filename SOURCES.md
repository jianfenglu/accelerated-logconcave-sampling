# Manuscripts and sources

This repository contains the cold-start manuscript and its accompanying Lean formalization. The PDF gives the precise theorem statement, assumptions, and source attributions.

## Cold-start sampling

- Title: *Accelerated cold-start sampling by Gaussian observations*, Version 13
- File: `manuscripts/cold-start.pdf` (26 pages)
- Scope: Theorem 1, the supplied-mode gradient-only TV guarantee and every-run query and operation caps.
- PDF SHA-256: `973fb5fbe5ff057d5e4225517ddd72ec61b6e6551fa51d85e8db5ff014890fba`
- Lean: `lean/cold-start-v13/`, supplied by Yunbum Kook; source snapshot `0159ed7c8712a13ba1a37133debe523bcf1acf86`.

## Attribution

The manuscript identifies adapted analytic results and proofs from OpenAI's *Subpolynomial query complexity for well-conditioned log-concave sampling*, September 26, 2026. The source is pinned to [the manuscript and its sources at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026).

The cold-start PDF identifies its analytic and algorithmic sources in the text and references; the Lean project preserves component notices and licenses. The inherited sampling Gaussian reserve, conditional-mean machinery, recursive evaluation, Gaussian absorption, and conditional-descent construction are credited separately from the manuscript-specific developments. Earlier numerical, accelerated-sampling, and hypocoercivity references are retained and identified in the bibliography.

OpenAI is the immediate source of the adapted statements and proofs, not necessarily the original source of every standard ingredient. Adapted material is reused under the [Apache License 2.0](LICENSE). No endorsement by OpenAI is implied.

This is a preliminary research draft. Source attribution and editorial checks do not constitute a complete independent verification of the proofs.

## Contributor contact details

The README credits name the contributors to this research release. The affiliations and email addresses were checked against the first-page author listings of the following recent preprints:

- [arXiv:2610.06308v1, October 5, 2026](https://arxiv.org/pdf/2610.06308v1): Fan Chen, Sinho Chewi, Jianfeng Lu, and Matthew S. Zhang.
- [arXiv:2609.15884v1, September 14, 2026](https://arxiv.org/pdf/2609.15884v1): Yunbum Kook.

The README contributor credits are separate from the manuscript.

