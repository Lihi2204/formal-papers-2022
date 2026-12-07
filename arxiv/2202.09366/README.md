# $k^{\text{th}}$ Order Slant Hankel Operators on the Polydisk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. P. Singh and Oinam Nilbir Singh, *"$k^{\text{th}}$ order Slant Hankel Operators on the Polydisk"* (`arXiv:2202.09366v1`, submitted 2022-02-18; DOI `10.1063/5.0137024`).

## Formalization Notes

The notes below record two discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2202.09366v1`, submitted 2022-02-18) and the underlying mathematics, together with compiling Lean counterexamples and verified proofs of the amended statements.

---

### 1. Row-Index Step in Displayed Slant Hankel Matrices (Section 2)

- **Source location**: `main.tex`, Section 2 (Preliminaries), lines 128–153 ($\mathcal{S}_{m_2,\dots,m_n}^{k,1}$, $\mathcal{S}_{m_3,\dots,m_n}^{k,2}$, and $\mathcal{S}^{k,n}$).
- **Note**: In the three displayed block matrices of Section 2, consecutive rows step by $-2k, -4k, \dots$ ($a_{(-2k, m_2, \dots, m_n)}$, $a_{(-4k, m_2, \dots, m_n)}$, and similarly for levels $2$ and $n$, where level $2$ also prints $\mathcal{S}^{1,k}$ in place of $\mathcal{S}^{k,1}$). However, in Theorem 2.3, Lemma 2.4, and equation (2) of Theorem 2.4, the row-index shift is $-k$ ($\langle \mathcal{S}_\phi^{k,n} e_{m - k\varepsilon_j}, e_{m' + \varepsilon_j} \rangle = \langle \mathcal{S}_\phi^{k,n} e_m, e_{m'} \rangle$), so that the $(m', m)$ entry depends on $-k m' - m$ rather than $-2k m' - m$. For $k \ge 3$, the literal $-2k$ row step disagrees with the matrix of $\mathcal{S}_\phi^{k,n}$: for $k = 3$, $n = 1$, and $\phi(z) = z^{-3}$, the $(1, 0)$ matrix entry is $\langle e_1, \mathcal{S}_{z^{-3}}^{3,1} e_0 \rangle = \langle e_{-3}, e_{-3} \rangle = 1$, whereas the $(0, 6)$ entry is $\langle e_0, \mathcal{S}_{z^{-3}}^{3,1} e_6 \rangle = \langle e_0, e_{-3} \rangle = 0$, even though $-2 \cdot 3 \cdot 1 - 0 = -6 = -2 \cdot 3 \cdot 0 - 6$.
- **Lean witness**: In `Papers/arxiv_2202_09366/MatrixCharacterization.lean`, `IsLiteralDisplaySlantHankelMatrix` formalizes the literal $-2k$ block-matrix condition and `counterexample_literalDisplayMatrix_three_one` proves:
  ```lean
  ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 1))),
    IsSlantHankel 3 1 (by omega) (slantHankel 3 1 (by omega) φ) ∧
      ¬ IsLiteralDisplaySlantHankelMatrix 3
        (operatorMatrix 1 (slantHankel 3 1 (by omega) φ))
  ```
- **Amended formalization**: `IsSlantHankelMatrix` in `Papers/arxiv_2202_09366/MatrixCharacterization.lean` uses the $-k$ recurrence `B (Fin.snoc u' p') (Fin.snoc u p) = C (-(k : ℤ) * p' - p) u' u`, and `isSlantHankel_iff_isSlantHankelMatrix` proves Theorem 2.4 for all $k \ge 2$ and $n \ge 0$.

---

### 2. Intermediate Norm Inequality in Case 2 of Theorem 3.5 (Section 3)

- **Source location**: `main.tex`, Section 3 (Properties), proof of Theorem 3.5, Case 2 ($k \nmid m$), equation (10) (lines 352–357).
- **Note**: Theorem 3.5 states that $\mathcal{S}_\phi^{k,n}$ is hyponormal if and only if $\phi = 0$. In Case 2 of the proof ($k \nmid m$), equation (10) writes $0 \ge \|\sum_{r \in \mathbb{Z}^n} \overline{a}_r z^{-(r + km)}\|^2 \Rightarrow \sum_{r \in \mathbb{Z}^n} |a_{r - km}|^2 \le 0$, which treats $\mathcal{S}_\phi^{k,n} e_m$ as vanishing whenever $k \nmid m$. In fact, $\mathcal{S}_\phi^{k,n} e_m = \mathcal{V}_k^n(\phi e_m) = \sum_{r \in \mathbb{Z}^n} a_{-kr - m} z^r$ extracts the Fourier coefficients of $\phi$ along the coset $-m + k\mathbb{Z}^n$, which is nonzero in general even when $k \nmid m$. For $k = 2$, $n = 1$, symbol $\phi(z) = z$, and basis vector $e_1$ ($2 \nmid 1$), $\mathcal{S}_z^{2,1} e_1 = \mathcal{V}_2^1(z^2) = z^{-1}$ has $L^2$ norm $1 \ne 0$.
- **Lean witness**: In `Papers/arxiv_2202_09366/Properties.lean`, `counterexample_thm6_case2_norm_ne_zero` proves:
  ```lean
  ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 1))),
    ‖slantHankel 2 1 (by omega) φ (torusFourierBasis 1 (fun _ ↦ 1))‖ = 1
  ```
- **Amended formalization**: Theorem 3.5 (`isHyponormal_slantHankel_iff` in `Papers/arxiv_2202_09366/Properties.lean`) holds as stated and is proved by summing the hyponormality inequality $\|(\mathcal{S}_\phi^{k,n})^* e_m\|_2^2 \le \|\mathcal{S}_\phi^{k,n} e_m\|_2^2$ over all $k^n$ residue representatives $m \in \{0, \dots, k-1\}^n$. Because $\|(\mathcal{S}_\phi^{k,n})^* e_m\|_2^2 = \|\phi\|_2^2$ for every $m$ while $\sum_{m \in \{0,\dots,k-1\}^n} \|\mathcal{S}_\phi^{k,n} e_m\|_2^2 = \|\phi\|_2^2$ (`sum_norm_slantHankel_basis_sq`), we obtain $k^n \|\phi\|_2^2 \le \|\phi\|_2^2$, which forces $\phi = 0$ since $k \ge 2$ and $n \ge 1$.

## Source & Attribution

- **Title**: *$k^{\text{th}}$ order Slant Hankel Operators on the Polydisk*
- **Author(s)**: M. P. Singh, Oinam Nilbir Singh
- **Copyright**: Copyright © 2022 M. P. Singh, Oinam Nilbir Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09366v1 (`arXiv:2202.09366v1`, submitted 2022-02-18); DOI: https://doi.org/10.1063/5.0137024; Published (math.FA, DOI 10.1063/5.0137024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, theorems, and corollaries in Sections 1–3 of `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms. Two statement/proof discrepancies present in the source preprint are documented with compiling Lean witnesses and repaired proofs in `## Formalization Notes`.

## Canonical Mathematical Carriers

Every definition and theorem operates directly on canonical operator-theoretic and harmonic-analytic objects on the $n$-torus $\mathbb{T}^n$:

- **Domain & Haar Measure**: `UnitAddTorus (Fin n)` equipped with normalized Haar volume (`volume : Measure (UnitAddTorus (Fin n))`).
- **Function & Hilbert Spaces**: `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))` for $L^2(\mathbb{T}^n)$ with its orthonormal Fourier basis `torusFourierBasis n : HilbertBasis (Fin n → ℤ) ℂ (Lp ℂ 2 volume)`, and `Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))` for $L^\infty(\mathbb{T}^n)$ with trigonometric monomials `torusMonomialLInf n m`.
- **Operators & Predicates**:
  - Laurent multiplication operators `MeasureTheory.Lp.multiplicationOperator φ` ($M_\phi$).
  - Koopman precomposition operators `koopmanTorusL2` and `koopmanTorusLInf` constructed via `MeasureTheory.Lp.compOfMapLeSmul` from measure-preserving coordinatewise scaling `zsmulTorus`.
  - The $k^{\text{th}}$ order slant Hankel flip operator `slantFlipOp k n hk` ($\mathcal{V}_k^n$), defined as the Hilbert adjoint `(koopmanTorusL2 (-k : ℤ) _ n).adjoint`, and $k^{\text{th}}$ order slant Hankel operators `slantHankel k n hk φ` ($\mathcal{S}_\phi^{k,n} = \mathcal{V}_k^n M_\phi$).
  - Standard operator-theoretic properties: `ContinuousLinearMap.IsHyponormal`, `IsCompactOperator`, and `Isometry`.

## Module Overview & Source Correspondence

All declarations live in `namespace Papers.arxiv_2202_09366` and are re-exported by [Papers/arxiv_2202_09366.lean](Papers/arxiv_2202_09366/).

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [TorusFoundations.lean](Papers/arxiv_2202_09366/TorusFoundations.lean) | Section 1 (Fourier basis, $L^\infty$ multipliers, Koopman dynamics, Haar measure) | `torusFourierBasis`, `torusMonomialLInf`, `eLpNorm_top_le_of_forall_mem_span_mFourier`, `zsmulTorus`, `measurePreserving_zsmulTorus`, `koopmanTorusL2`, `koopmanTorusLInf`, `intDivModEquiv`, `piIntDivModEquiv`, `eq_zero_of_isCompactOperator_multiplicationOperator`, `eq_zero_of_fourierInner_shift_periodic`, `mem_range_algebraMap_of_koopman_eq` |
| [Definitions.lean](Papers/arxiv_2202_09366/Definitions.lean) | Section 2 (Definitions 2.1–2.2, Lemmas 2.1–2.3, Theorems 2.1–2.2) | `slantToeplitzFlip`, `slantToeplitz`, `slantFlipOp`, `slantFlipOp_comp_adjoint`, `slantFlipOpSubspace`, `adjoint_comp_slantFlipOp_eq_proj`, `norm_slantFlipOp`, `slantHankel`, `slantHankelLinearMap`, `slantHankel_injective`, `IsSlantHankel`, `forall_coordShift_iff_monomialShift`, `isSlantHankel_iff_coordShift`, `isSlantHankel_iff_monomialShift`, `multiplicationOperator_comp_slantHankel`, `commute_slantHankel_multiplicationOperator_iff`, `isUnit_commute_slantHankel_multiplicationOperator_iff` |
| [MatrixCharacterization.lean](Papers/arxiv_2202_09366/MatrixCharacterization.lean) | Section 2 (Block matrices, Theorem 2.3, Lemma 2.4, Theorem 2.4) | `isSlantHankel_iff_inner_basis`, `inner_slantHankel_basis`, `operatorMatrix`, `operatorMatrix_injective`, `operatorMatrix_slantHankel`, `IsSlantHankelMatrix`, `isSlantHankelMatrix_iff_shift`, `isSlantHankel_iff_isSlantHankelMatrix`, `IsLiteralDisplaySlantHankelMatrix`, `counterexample_literalDisplayMatrix_three_one` |
| [Properties.lean](Papers/arxiv_2202_09366/Properties.lean) | Section 3 (Theorems 3.1–3.11 and Corollary 3.1: products, adjoints, hyponormality, compactness, commutation, essential commutation, non-isometry) | `slantFlipOp_comp_mul_adjoint_eq`, `slantFlipOp_comp_mul_adjoint_eq_zero`, `isSlantHankel_slantFlipOp_comp_slantHankel_iff`, `slantHankel_comp_tfae`, `slantHankel_sq_eq_self_iff`, `isSlantHankel_adjoint_slantHankel_iff`, `isHyponormal_slantHankel_iff`, `counterexample_thm6_case2_norm_ne_zero`, `isCompactOperator_slantHankel_iff`, `eq_zero_of_isSlantHankel_of_isCompactOperator`, `slantHankel_comm_iff`, `isCompactOperator_slantHankel_comp_iff`, `slantHankel_one_comp_eq_zero_iff`, `isCompactOperator_slantHankel_one_comp_iff`, `slantHankel_comm_tfae`, `not_isometry_slantHankel`, `witness_nontrivial_slantHankel` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2202_09366
lake exe axioms --module Papers.arxiv_2202_09366
```
