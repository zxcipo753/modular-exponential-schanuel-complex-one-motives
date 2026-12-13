# Unconditional counterexamples to Bertolin's numerical semi-elliptic conjecture and conditional Schanuel bounds for modular values, exponentials and complex 1-motives

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485) · December 13, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact finite checks](verify_modexp_schanuel.py) · [Zenodo Concept DOI 10.5281/zenodo.25143293](https://doi.org/10.5281/zenodo.25143293) (latest published version)

## Unconditional counterexamples

Section 9.3 can be read independently using the notation in §9.1 and the unconditional zeta identity in §9.2. Propositions 14 and 15 disprove the numerical bound in [Bertolin, Conjecture 0.2, pp. 3–4, equations (0.1)–(0.3)](https://arxiv.org/pdf/2509.08700v3#page=3). Both examples have $s=0$, distinct nontorsion points and no Cartier-dual pairs.

| Example | Relation test | Proposed minimum | Proved upper bound |
| --- | --- | ---: | ---: |
| Proposition 14, non-CM, $m\ge 4$ | Project the full kernel to the extra block | $m+4$ | 7 |
| Proposition 15, CM | Require relations supported on the extra block | 10 | 8 |

The shifts $2p(\zeta(jq)-j\zeta(q))$ use the exponential correction in [Waldschmidt, Proposition 6.8](https://hrj.episciences.org/15601/pdf#page=15). Choosing the shifts simultaneously and descending the normalized elliptic factors gives a deficit of at least $m-3$ in the first family. The CM example uses rational antisymmetry. With nontorsion points on both sides, full rank under the supported test forces rational antisymmetry on every extra pair. Excluding it would rule out any nonempty supported rectangle.

The obstruction to deriving the printed estimate occurs in [the proof of Theorem 0.4, pp. 32–34, equations (6.6)–(6.11)](https://arxiv.org/pdf/2509.08700v3#page=32). The quotient torus measures the actual lifts. Independence of the shifts alone cannot guarantee that dimension. The examples leave the generalized period conjecture intact.

## Conditional period bounds

Section 2 states **Hypothesis H-P11** in full. Corollary 17 identifies it with the elementary-enlargement case of [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, Theorem 7.6(i)–(ii), pp. 33–34](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf#page=33). We have not independently verified its arithmetic proof.

- **Theorem P** gives a Lie algebra inclusion on the ordinary algebraic locus of a comparison point and retains the dimension of the local graph intersection.
- **Theorem A, Proposition 8 and Corollary 16** treat modular values with their first two derivatives and exponential pairs over the field of all classical periods. The lower bound is three per isogeny class with transcendental invariant plus the rational rank of the logarithms modulo logarithms of algebraic numbers. The differential equality projects to the reduced moving blocks. Section 6 also gives absolute bounds with the CM and Tate contributions.
- **Theorem B and Corollaries 12–13** give the total period bound for complex 1-motives and the independent-input semi-elliptic inequality with its period exception. The relative semi-abelian bound in Corollaries 12 and 17 uses the [BPSS period convention](https://arxiv.org/abs/2010.15170). Fix the model, coordinates, invariant differentials and complementary de Rham classes over $k=\overline{\mathbb Q}$ and rational Betti cycles. The period matrix and path rows use those same classes, with auxiliary lifts algebraic over $k(R_1,\ldots,R_n)$. Transcendental changes of basis are excluded.

[Aslanyan, Eterović and Kirby, §6.3](https://arxiv.org/pdf/2010.00102#page=25) give the period and nome formulation, the field conversion for $j'\ne0$ and the prediction $3m_1+m_2$ for independent orbits ([journal article](https://doi.org/10.1007/s11856-022-2362-y)). Theorem A also treats visibility at $j=1728$, arbitrary simultaneous logarithms and the relative field of classical periods. [Goel, Theorem 1.1 and Corollary 5.1](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/tree/e18259e916157e632fb8fbe503496689e19b6c49) gives a lower bound of five for a non-CM point with its nome and $\pi$. Algebraic $\tau$ leaves only five generators and forces equality.

Lemma 6 applies the line-bundle suspension of [Long and Le Blanc, §8.1](https://hexagonmath.org/2612.01535v1) in families and reduces to top affine cohomology. Lemma 11 uses the labelled comparison of [Huber and Wüstholz, Appendix C](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=220), then checks the Hodge filtration, the division tower and compatibility over a smooth open.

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
canonical_bytes 38840
canonical_sha256 4863e6917b03eb40385a33fb18e28cec702c14296ad3aac7c2632dcd707e19e7
negative_controls 81
```

The default and optimized runs compare both canonical JSON byte strings. Every invocation checks the length (38,840 bytes), SHA-256 and number of controls against the constants in the script. The two algorithms share fixtures, arithmetic, validation predicates and serialization. Each of the 81 negative controls evaluates a mathematical predicate on the original input and on a mutation. For example, assigning relative rank two to a fixed non-CM curve with no logarithms fails the quotient-rank equations in either mode, before hashing.

**Recomputed identities**

- Rational elimination and Gram traces check ranks. Commutators and symmetric tensors check bracket dimensions. Divisor sums and differentiation are compared with Ramanujan recursion and the Euler product for seven series with 35 coefficients each. The grid contains 96 unramified elliptic charts and 162 Kummer matrices.
- For $2\le j\le8$, the script constructs the divisors of $U_j$ directly and by telescoping. For $D=[-Q]-[0]$, it computes $[2]^*D-2D$ for $V$ by enumerating both fibers and by evaluating orders under doubling. It checks every multiplicity, degree zero and the vanishing group sum, including both components of $E[2]$.
- Formal sigma quotients and integrated logarithmic derivatives agree through six places past the leading term. They give $U_j\sim z^{j-1}$ and $V\sim z/2$. The convention $\zeta=\sigma'/\sigma$ gives $\zeta(z)=z^{-1}-g_2z^3/60-g_3z^5/140+O(z^7)$. The linear coefficients of the normalized $U_j$ and the telescoping exponential factors yield the same corrections.

**Finite models and supplied data**

- The 140 dimension cases use prescribed orbit labels and logarithm vectors. The 13 radical cases include supplied residual vectors. The 10 period costs use sample gradients. The 40 jet counts and 12 numerical margins test the counting argument with specified parameters.
- Seven non-CM arrays cover $2\le m\le8$. The residue model uses primitive-order divisibility and the local factor $1/j$. Only $m\ge4$ gives a strict deficit. For the prescribed CM maps the script checks the real and Hermitian forms, supported kernel and Gaussian divisibility. The seven- and eight-generator lists are supplied.

The script does not prove field descent, existence of the complex inputs, the general families, monodromy, H-P11 or any transcendence-degree bound. Section 10.3 describes the scope of the checks.

## Citation and license

Use [CITATION.cff](CITATION.cff) for citation metadata. The repository is distributed under the [MIT license](LICENSE).
