# Unconditional counterexamples to Bertolin's numerical semi-elliptic conjecture and conditional Schanuel bounds for modular values, exponentials and complex 1-motives

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485) · December 13, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact finite checks](verify_modexp_schanuel.py)

## Unconditional counterexamples

Section 9 can be read on its own. Propositions 14 and 15 disprove the numerical bound in [Bertolin, Conjecture 0.2, pp. 3–4, equations (0.1)–(0.3)](https://arxiv.org/pdf/2509.08700v3#page=3). Both examples have $s=0$, distinct nontorsion points and no Cartier-dual pairs.

| Example | Relation test | Proposed minimum | Proved upper bound |
| --- | --- | ---: | ---: |
| Proposition 14, non-CM, $m\ge 4$ | Project the full kernel to the extra block | $m+4$ | 7 |
| Proposition 15, CM | Require relations supported on the extra block | 10 | 8 |

The shifts $2p(\zeta(jq)-j\zeta(q))$ cancel the exponential factors introduced by multiplying the elliptic argument. The deficit in the first family is at least $m-3$. The CM example uses rational antisymmetric relations. Imposing a separate exclusion of those relations together with the support restriction would change the question.

This obstructs the use of Bertolin's Theorem 0.4 to derive the printed estimate. The examples leave the generalized period conjecture intact.

## Conditional period bounds

Section 2 states **Hypothesis H-P11** in full. Corollary 17 identifies it with the elementary-enlargement case of [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, Theorem 7.6(i)–(ii), pp. 33–34](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf#page=33). We have not independently verified its arithmetic proof.

- **Theorem P** gives a Lie algebra inclusion on the ordinary algebraic locus of a comparison point and retains the dimension of the local graph intersection.
- **Theorem A, Proposition 8 and Corollary 16** treat modular values with their first two derivatives and exponential pairs over the field of all classical periods. The lower bound is three per isogeny class with transcendental invariant plus the rational rank of the logarithms modulo logarithms of algebraic numbers. Section 6 also gives absolute bounds with the CM and Tate contributions. For the one-point absolute specialization over $\overline{\mathbb{Q}}$ see [Goel](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel), and for the exponential-only specialization over classical periods see [Long and Le Blanc](https://hexagonmath.org/2612.01535v1).
- **Theorem B and Corollaries 12–13** give the total period bound for complex 1-motives, a relative bound for fixed semi-abelian varieties and the independent-input semi-elliptic inequality, including its period exception.

## Reproduce the paper and checks

From the repository root, build with [Tectonic](https://tectonic-typesetting.github.io/). The first run may download TeX packages.

```sh
tectonic -X compile main.tex
```

The verifier uses Python 3.8 or later and only the standard library. Run both algorithms together, either separately, or both under optimization.

```sh
python3 verify_modexp_schanuel.py
python3 verify_modexp_schanuel.py --mode primary
python3 verify_modexp_schanuel.py --mode independent
python3 -O verify_modexp_schanuel.py
```

All four invocations should end in `PASS` and report the same certificate.

```text
canonical_bytes 25101
canonical_sha256 e40b3aacaa37a6e22f0f43d7b2f5ff6829fa8f1aadf08e96ea15a6c62b5f9851
negative_controls 73
```

The default run compares the two canonical JSON byte strings before hashing. The algorithms share inputs, exact scalar arithmetic, serialization and rejection tests. They use different calculations for ranks, formal series, Jacobians, commutators and relation spaces. Each named negative control accepts a reference case and rejects a specified mutation.

The finite cases include 140 rank configurations, 35 coefficients per series, 96 elliptic charts, 162 Kummer matrices, 13 radical configurations, 10 period deletion counts, 40 jet counts and 12 numerical margins. The seven non-CM arrays cover $2\le m\le8$, including the two small cases outside the strict contradiction range. The CM array checks the supported kernel.

The script checks identities and finite models of the counterexamples. The general families, existence of admissible complex inputs and monodromy arguments are proved in the paper. The program cannot certify H-P11, decide transcendence or replace a formal proof.

## Citation and license

Use [CITATION.cff](CITATION.cff) for citation metadata. The repository is distributed under the [MIT license](LICENSE).
