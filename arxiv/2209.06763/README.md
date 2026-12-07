# p-adic Welch Bounds and p-adic Zauner Conjecture (`arXiv:2209.06763v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: K. Mahesh Krishna, *"p-adic Welch Bounds and p-adic Zauner Conjecture"*,
`arXiv:2209.06763v1` (`P-ADIC_WELCH.tex`).

### 1. Conjecture 3.3 and Conjecture 3.4: Unbound `|n|` and `d = 2` Refutation

- **Source location**: `P-ADIC_WELCH.tex`, Section 3,
  Conjecture 3.3 (lines 263–276) and Conjecture 3.4 (lines 278–293) in
  `arXiv:2209.06763v1`.
- **Note**:
  1. Both Conjecture 3.3 (line 273) and Conjecture 3.4 (line 289) state condition (iii) as
     `|\langle \tau_j, \tau_k\rangle|^2 = |n|` for all `1 ≤ j, k ≤ d^2`, `j ≠ k`, where `n` is not
     bound in the statement (compare Question 3.1 with `n = d^2`, which yields the Welch-equality
     target `|d^2|_p^2 / |d|_p = |d|_p^3`, or the literal substitution `|d^2|_p`).
  2. Regardless of which target value `γ : ℝ` is placed on the right-hand side of (iii)
     (including `γ = 0`, `γ = |d^2|_p`, `γ = |d^2|_p^2 / |d|_p`, or any `|n|_p`), both the weak
     and strong forms fail at `d = 2` (`d^2 = 4`) for every prime `p`. Any four vectors
     `τ₁, τ₂, τ₃, τ₄ ∈ ℚ_p^2` satisfying (i) `⟨τ_j, τ_j⟩ = 1` (`∀ j`) and (ii)
     `∑_{j=1}^4 ⟨x, τ_j⟩ τ_j = b • x` (`∀ x ∈ ℚ_p^2`) necessarily admit at least one orthogonal
     pair `⟨τ_j, τ_k⟩ = 0` (`j ≠ k`): doubling coordinates via
     `c_j = x_j^2 - y_j^2`, `s_j = 2 x_j y_j` produces four points on `c_j^2 + s_j^2 = 1` with
     `∑ c_j = ∑ s_j = 0`, whose 3×3 Gram determinant factorizes as
     `16 * ⟨τ₀, τ₁⟩^2 * ⟨τ₀, τ₂⟩^2 * ⟨τ₁, τ₂⟩^2 = 0` over any characteristic-zero field, ruling
     out every `γ ≠ 0`; while `γ = 0` forces four pairwise orthogonal unit-pairing vectors in a
     `2`-dimensional vector space (`4 ≤ 2`), which is impossible.
- **Lean counterexample & formal treatment** (`Papers/arxiv_2209_06763/PadicZauner.lean`):
  - `Papers.arxiv_2209_06763.exists_padicInner_eq_zero_of_tight_fin_four`: proves over any
    characteristic-zero field `K` (and in particular `ℚ_[p]`) that any `τ : Fin 4 → Fin 2 → K`
    satisfying `(i)` and `(ii)` satisfies `∃ j k, j ≠ k ∧ padicInner (τ j) (τ k) = 0`.
  - `Papers.arxiv_2209_06763.not_padicZaunerConjectureFor_two` and
    `Papers.arxiv_2209_06763.not_padicZaunerConjectureStrongFor_two`: disprove both weak and
    strong `d = 2` Zauner properties for every prime `p` and every real value `γ : ℝ`.
  - `Papers.arxiv_2209_06763.not_forall_padicZaunerConjectureFor`,
    `Papers.arxiv_2209_06763.not_forall_padicZaunerConjectureStrongFor`,
    `Papers.arxiv_2209_06763.not_forall_exists_padicZaunerConjectureFor`,
    `Papers.arxiv_2209_06763.not_forall_exists_padicZaunerConjectureStrongFor`,
    `Papers.arxiv_2209_06763.not_forall_padicZaunerConjectureFor_norm_sq`,
    `Papers.arxiv_2209_06763.not_forall_padicZaunerConjectureFor_welch`, and strong analogs:
    prove the universal `∀ d > 0` negations for arbitrary families `γ : ℕ → ℝ`, existential
    targets `∃ γ : ℝ`, `γ = ‖(d^2 : ℚ_[p])‖`, and `γ = ‖(d^2 : ℚ_[p])‖^2 / ‖(d : ℚ_[p])‖`.
  - Positive `d = 1` witness (`Papers.arxiv_2209_06763.padicZaunerConjectureStrongFor_one`):
    shows `(1) ∈ ℚ_[p]^1` satisfies all four conditions vacuously at `d = 1` for every prime
    `p` and every `γ`.

### 2. Theorem 2.3: Bilinear Symmetric-Tensor Frame Condition for `2 ≤ d, 2 ≤ m`

- **Source location**: `P-ADIC_WELCH.tex`, Abstract Eq. (1) (lines 81–85) and Section 2,
  Theorem 2.3 (lines 180–219) in `arXiv:2209.06763v1`.
- **Observation**:
  1. The Abstract (`P-ADIC_WELCH.tex:81-85`) states the first-order frame hypothesis
     `∑_{j=1}^n ⟨x, τ_j⟩ τ_j = b x` (`x ∈ ℚ_p^d`) while concluding the higher-order Eq. (1)
     bound with `2m` and `C(d + m - 1, m)` (which fails e.g. at `p = 3, d = 2, m = 2, n = 4`
     for `![ ![1, 0], ![0, 1], ![1, 0], ![0, 1] ]`, where LHS is `1 < 3 = RHS`). The
     formalization follows the full body statement of Theorem 2.3 (`P-ADIC_WELCH.tex:180-195`).
  2. Theorem 2.3 assumes `∑_{j=1}^n ⟨x, τ_j^{⊗ m}⟩ τ_j^{⊗ m} = b x` for all
     `x ∈ Sym^m(ℚ_p^d)`, where `⟨a, b⟩ = ∑_{i=1}^d a_i b_i` is the symmetric bilinear coordinate
     pairing on `ℚ_p^d` induced onto `Sym^m(ℚ_p^d)`.
  3. Over any commutative ring `K` (in particular `ℚ_[p]`), whenever `2 ≤ d` and `2 ≤ m`,
     testing coordinate functionals `(e_0)^{⊗ m}` and `(e_1)^{⊗ 2} ⊗ (e_0)^{⊗ (m-2)}` against
     symmetric tensors `e_0^{⊗ m}` and `∑_r e_0 ⊗ ... ⊗ e_1 ⊗ ... ⊗ e_0` forces `b = 0`. When
     combined with the specialization `⟨τ_j, τ_j⟩ = 1` (`∀ j`) over any characteristic-zero field
     `K`, taking the trace of the frame operator yields `0 = b * C(d + m - 1, m) = n`, forcing
     `n = 0`.
  4. Thus, in the regime `2 ≤ d` and `2 ≤ m`, `padic_welch_higher_bound_unit` is only
     non-vacuously inhabited for `n = 0` (whereas non-degenerate `n > 0`, `⟨τ_j, τ_j⟩ = 1`
     witnesses exist for `d = 1` with arbitrary `m`, and for `m = 1` in any dimension `d`, e.g.
     `d = 2, n = 4`), and the general `padic_welch_higher_bound` only has `b = 0` witnesses
     (where `0 ≤ maxDiagOffDiag ...` still holds).
- **Lean characterization & witnesses** (`Papers/arxiv_2209_06763/PadicWelchBounds.lean`):
  - `Papers.arxiv_2209_06763.eq_zero_of_symTensor_frame_eq_smul`: proves `b = 0` for any
    `2 ≤ d`, `2 ≤ m` over any commutative ring `K`.
  - `Papers.arxiv_2209_06763.card_eq_zero_of_symTensor_frame_eq_smul_unit`: proves `n = 0` under
    the additional hypothesis `∀ j, padicInner (τ j) (τ j) = 1` over any characteristic-zero
    field `K`.
  - `Papers.arxiv_2209_06763.symTensor_frame_witness_dim_one`,
    `Papers.arxiv_2209_06763.symTensor_frame_witness_order_one`, and
    `Papers.arxiv_2209_06763.symTensor_frame_witness_five`: non-vacuity witnesses for `d = 1`
    (any `n > 0, m`), `m = 1` (`d = 2, n = 4`), and `b = 0` (`p = 5, d = 2, m = 3, n = 2` with
    `‖τ j‖ = 1`). Both `padic_welch_higher_bound` and `padic_welch_higher_bound_unit` are
    formalized faithfully with `0 < d`.

### 3. Domain Well-Definedness Guards (Remark 2.5 and Theorem 3.6(iv))

- **Remark 2.5** (`P-ADIC_WELCH.tex:223-225`): Over a general ultrametric normed field `K`
  (including positive characteristic), dividing by `|d|_K` or `|C(d + m - 1, m)|_K` requires
  `(d : K) ≠ 0` in `nonarchimedean_welch_first_bound` and `(Nat.choose (d + m - 1) m : K) ≠ 0`
  in `nonarchimedean_welch_higher_bound` (automatically satisfied in characteristic zero for
  `0 < d`).
- **Theorem 3.6(iv)** (`P-ADIC_WELCH.tex:320-323`): The exponential bound
  `1 - 2 * n ^ (-1 / (d - 1))` assumes `1 < d` (so `d - 1 ≠ 0`) and `1 < n` (so the
  off-diagonal maximum over `j ≠ k` is nonempty) in `exponential_bound` and the fourth
  conjunct of `classical_companion_bounds`.

## Source & Attribution

- **Title**: *p-adic Welch Bounds and p-adic Zauner Conjecture*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2022 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06763 (`arXiv:2209.06763v1`); DOI: https://doi.org/10.1134/S207004662403004X; p adic Numbers, Ultrametric Analysis and Applications, 16, 264-274 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 (`v4.36.0`, under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) of the compiled mathematical content of
`P-ADIC_WELCH.tex` (`arXiv:2209.06763v1`).

Every formalizable theorem, definition, remark, question predicate, and conjecture predicate from
Sections 1–3 is covered without `sorry` or external axioms:

- **Section 1**: First-order and higher-order complex Welch bounds (both sum and max-coherence forms)
  on `EuclideanSpace ℂ (Fin d)`.
- **Section 2**: The standard coordinate bilinear pairing `padicInner` on `Fin d → ℚ_[p]`,
  symmetric `m`-tensor dimension formulas `finrank_symmetricPower_eq_choose` and
  `finrank_symmetricTensors_eq_choose`, first- and higher-order `p`-adic Welch bounds on `ℚ_[p]^d`
  and `TensorPower.symmetricTensors ℚ_[p] (Fin d → ℚ_[p]) m`, the generalization to arbitrary
  ultrametric normed fields `K` with `(d : K) ≠ 0` and `(C(d + m - 1, m) : K) ≠ 0`, and a full
  structural characterization of the higher-order bilinear symmetric-tensor frame hypothesis
  (`eq_zero_of_symTensor_frame_eq_smul` and `card_eq_zero_of_symTensor_frame_eq_smul_unit`
  showing `b = 0` and `n = 0` under `⟨τ_j, τ_j⟩ = 1` for `2 ≤ d`, `2 ≤ m`, together with
  positive witnesses for `d = 1`, `m = 1`, and `b = 0` in `ℚ_[5]^2` via `## Formalization Notes`).
- **Section 3**:
  - Formal predicates for `p`-adic Welch equality sets (Questions 3.1–3.2), `p`-adic Zauner
    families (Conjectures 3.3–3.4), and `p`-adic equiangular line configurations (Question 3.8),
    together with non-degenerate positive witnesses (`d = 1`, general `n = d > 0`, `n = 4 > d = 2`
    for `p ≠ 2`, and `(d, n) = (3, 3)`).
  - Unconditional `d = 2` refutations of both weak and strong forms of Conjectures 3.3–3.4 for
    every prime `p` and every real target value `γ : ℝ` (see `## Formalization Notes`).
  - An explicit Hensel-lifted unboundedness construction in `ℚ_[5]^3` showing arbitrarily large
    `p`-adic equiangular families of pairwise non-collinear unit-norm vectors exist (`a = 1, γ = 1`),
    giving a negative answer to the general `p`-adic Gerzon bound question in Question 3.8.
  - Full proofs of Gerzon's bound (Definition 3.5) and all four classical companion bounds in
    Theorem 3.6 over `ℝ` and `ℂ`: Bukh–Cox bound, Orthoplex/Rankin bound, Levenstein bound, and
    Exponential bound (with routine guards `1 < d` and `1 < n` on the exponential bound).

## Module Map

| Module | Compiled source coverage | Main declarations |
|:--- |:--- |:--- |
| [`WelchBounds.lean`](Papers/arxiv_2209_06763/WelchBounds.lean) | Section 1, Theorem 1.1 | `maxOffDiag`, `sum_norm_inner_pow_two_mul_ge`, `sum_norm_inner_sq_ge`, `maxOffDiag_norm_inner_pow_two_mul_ge`, `maxOffDiag_norm_inner_sq_ge`, `welch_bounds` |
| [`PadicWelchBounds.lean`](Papers/arxiv_2209_06763/PadicWelchBounds.lean) | Section 2, Theorems 2.1–2.3 & Remarks 2.4–2.5 | `padicInner`, `maxDiagOffDiag`, `nonarchimedean_welch_first_bound`, `padic_welch_first_bound`, `padic_welch_first_bound_unit`, `finrank_symmetricPower_eq_choose`, `finrank_symmetricTensors_eq_choose`, `pureSymTensor`, `symTensorInner`, `nonarchimedean_welch_higher_bound`, `padic_welch_higher_bound`, `padic_welch_higher_bound_unit`, `eq_zero_of_symTensor_frame_eq_smul`, `card_eq_zero_of_symTensor_frame_eq_smul_unit`, `symTensor_frame_witness_dim_one`, `symTensor_frame_witness_order_one`, `symTensor_frame_witness_five` |
| [`PadicZauner.lean`](Papers/arxiv_2209_06763/PadicZauner.lean) | Section 3, Questions 3.1–3.2, Conjectures 3.3–3.4, Questions 3.7–3.8 | `IsPadicWelchEqualitySet`, `IsStrongPadicWelchEqualitySet`, `IsPadicZaunerFamily`, `IsStrongPadicZaunerFamily`, `PadicZaunerConjectureFor`, `PadicZaunerConjectureStrongFor`, `IsPadicEquiangularWith`, `isStrongPadicWelchEqualitySet_basis`, `isStrongPadicWelchEqualitySet_double_fin_two`, `padicZaunerConjectureStrongFor_one`, `exists_padicInner_eq_zero_of_tight_fin_four`, `not_padicZaunerConjectureFor_two`, `not_padicZaunerConjectureStrongFor_two`, `not_forall_padicZaunerConjectureFor`, `not_forall_exists_padicZaunerConjectureFor`, `isPadicEquiangularWith_three_in_three`, `exists_isPadicEquiangularWith_five` |
| [`BukhCoxBound.lean`](Papers/arxiv_2209_06763/BukhCoxBound.lean) | Section 3, Definition 3.5; Theorem 3.6(i) | `gerzonBound`, `gerzonMultiplier`, `bukh_cox_bound` |
| [`OrthoplexBound.lean`](Papers/arxiv_2209_06763/OrthoplexBound.lean) | Section 3, Theorem 3.6(ii) | `orthoplex_bound` |
| [`LevensteinBound.lean`](Papers/arxiv_2209_06763/LevensteinBound.lean) | Section 3, Theorem 3.6(iii) | `levenstein_bound` |
| [`ClassicalCompanionBounds.lean`](Papers/arxiv_2209_06763/ClassicalCompanionBounds.lean) | Section 3, Theorem 3.6(iv) & unified statement | `exponential_bound`, `classical_companion_bounds` |
