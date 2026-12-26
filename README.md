# Clifford Minor Inequalities, Eriksson's Conjectures, and the Marcus--de Oliveira Conjecture

**Shiwei Chen** | Nanjing Tech University, Nanjing 211816, China

[ORCID 0009-0001-2523-700X](https://orcid.org/0009-0001-2523-700X) | [zabc@njtech.edu.cn](mailto:zabc@njtech.edu.cn) | December 22, 2026 (revised December 26, 2026)

[Read the paper](main.pdf) | [LaTeX source](main.tex) | [Exact verifier](verify_certificates.py) | [Citation](CITATION.cff) | [Lean 4 certificate](lean/LEAN_SCOPE.md) | [Zenodo DOI 10.5281/zenodo.25518146](https://doi.org/10.5281/zenodo.25518146)

Five squared second minors have sum at most one on every real orthogonal
matrix, yet attain **27/25** on a unitary of order five. This disproves
[Eriksson's Conjecture 6.1](https://airr.science/papers/ARR-2026-5B9HFZVHVM8NDS5N/ARR-2026-5B9HFZVHVM8NDS5N-v1.pdf)
and answers [Petkov's Remark 6.1(ii)](https://hexagonmath.org/pdf/2612.01995v1).
In order six the same Clifford argument proves Eriksson's Conjecture 6.2:
the orthogonal minimum over Tao's 45 zero positions is exactly one.

**Prior work attribution.** [Peiwei Wu and Qian Peng (December 11, 2026, doi:10.5281/zenodo.25078398)](https://doi.org/10.5281/zenodo.25078398) previously obtained the five-minor separation in every order at least five (including the same unitary witness of value 27/25), the circulant maximum, the strict upper bound below 5/4, and the sharp orthogonal minimum over Tao's 45 zero positions (their $Z+D=5$ corresponds to $F+4T_6=5$ under relabeling), as well as one-sided $(r,s,1)$ and interior-point Marcus--de Oliveira results. The additional results in this repository are the explicit numerical gap $\max_{U(5)} W \le 5/4 - 1/648$, the complete 11-orbit classification of all 17,200 maximal parity families in order five, the open spectral-neighborhood inclusion around (E) valid for every relative unitary, and the 142-theorem Lean 4.34.1 formalization (see [lean/LEAN_SCOPE.md](lean/LEAN_SCOPE.md) for the exact formalized statements).

## Reading guide

- **Sections 2-4.** Odd intersections give the real inequality. A ten-term
  sum of squared third minors has unitary maximum 5/4. In order five,
  exactly one of eleven orbits of maximal families separates the real and
  complex groups. The exact maximum of the five-term sum is open.
- **Sections 5-6 and Appendix A.** Two unitary inequalities prove the
  Marcus--de Oliveira inclusion for every unitary of order five on the open
  spectral set (5.2) containing (E). The appendix gives an integer identity
  for its right edge at (E). A signed table separates that edge from what
  minor nonnegativity, two-row Laplace tests and quadratic spin sums of
  squares can certify.
- **Sections 7-9.** One-sided weights, real normal frame examples and
  two-variable polynomial weights distinguish common representations from
  pointwise inclusion.
- **Section 10.** A uniform radius permits independent conjugate splittings
  of double real centers in every order. The unrestricted conjecture for
  orders at least five and the general real normal case of order five
  remain open.

## Reproduce the finite certificates

Use Python 3.10 or newer from this directory. Only the standard library is
needed. No network connection, input files or solver is required.

```sh
python -B verify_certificates.py
```

The verifier checks all 720 order-six assignments, enumerates all 17,200
maximal families, and solves the six rational polygon bases. It also
checks the signed table and padding patterns, harmonic rank, 162 strict
quadratic forms, four real-frame certificates, the fixed-spectrum
separator and the two positive 25-column systems. The proofs for arbitrary
dimensions, the projection arguments and the continuity estimates are
in the paper.

Permutations run from rows to columns. Labels start at zero; permutations
and subsets of a fixed size are ordered lexicographically. In `BASES`,
integers name pair or entry events and tuples name five-event slacks.
In `FRAMES`, each record contains three reflection vectors, the values
on all permutations, and a seed in increasing zero-value order.

| Command | Expected exit | Meaning |
| --- | ---: | --- |
| `python -B verify_certificates.py` | 0 | All checks pass before any summary is printed. |
| `python -O verify_certificates.py` | 1 | Assertions disabled. |
| `python -B verify_certificates.py --mutate` | 1 | A single column complement breaks the parity assertion. |
| `python -B verify_certificates.py --bad-option` | 2 | Unknown option. |

## Lean 4.34.1 formalization

The subdirectory [`lean/`](lean/LEAN_SCOPE.md) contains a self-contained Lean 4.34.1 formalization (19 Lean modules, 142 kernel-checked public theorems, zero `sorry`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, checked by `lake env lean CheckAxioms.lean` and `lake env leanchecker --fresh CliffordMarcusOliveira`). It formalizes the all-dimension real Clifford odd-intersection minor lemma, the all-$n\ge 5$ disproof of Eriksson's Conjecture 6.1 and Petkov's Remark 6.1(ii), the exact $S_6$ census and signed-transfer identity $F+4T_6=5$ proving Eriksson's Conjecture 6.2 ($\min_{O(6)} F=1$, $\max_{U(6)} T_6=5/4$), and the sharp unitary interval $27/25 \le \max_{U(5)} W \le 5/4 - 1/648$.

## Build the paper

Run `tectonic main.tex`, or use a standard TeX Live 2025 installation:

```sh
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The bibliography is embedded. [SHA256SUMS.txt](SHA256SUMS.txt) records
the distributed files before rebuilding; PDF bytes can vary by engine and
build date. Check the original files with `sha256sum -c SHA256SUMS.txt`.

[MIT license](LICENSE)
