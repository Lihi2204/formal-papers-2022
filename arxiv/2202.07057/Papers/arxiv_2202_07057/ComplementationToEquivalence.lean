module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, "Bases equivalent to the
   unit vector basis of $c_0$ or $\ell_p$", arXiv:2202.07057v1, https://arxiv.org/abs/2202.07057.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07057.Defs

/-!
# Disjoint-Block Complementation to Uniform Equivalence

This module formalizes P. G. Casazza's disjoint-block complementation-to-equivalence argument
for Theorem 2.3 `(3) ==> (2)` in *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*
(`arXiv:2202.07057v1`, `main.tex:211-228`), proved under standard Lean axioms:
1. **Disjoint-block complemented setup (`main.tex:212-218`)**: given unit vectors
   `v₀ = ∑ r ∈ range m₁, β r • b r` and `w₀ = ∑ r ∈ range m₂, γ r • b (m₁ + r)` on disjoint
   supports, the combined block basis `finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ)` has
   `1 ≤ uncondBound b * ‖u₀‖`, normalized generators `uNormCoeff`, biorthogonal coordinate
   functionals `uCoord i : StrongDual 𝕜 X`, and diagonal projection coefficients `betaDiag i` and
   `gammaDiag i` satisfying `betaDiag i + gammaDiag i = 1` for every `i : ℕ`.
2. **Rademacher diagonal projection bound (`main.tex:219`)**: using Rademacher sign averages over
   `Fin N → Bool`, block sign operators `J_ε` (`‖J_ε‖ ≤ 2 * uncondBound b + 1`), and block
   coordinate projections (`‖P_W‖, ‖P_V‖ ≤ uncondBound b`), we prove
   `rademacher_diagonal_domination` bounding diagonal-weighted block sums by
   `(2 * uncondBound b + 1) ^ 2 * uncondBound b * K`.
3. **Uniform equivalence under non-degenerate diagonal bounds (`main.tex:220-228`)**: when
   `‖betaDiag i‖ ≥ c > 0` and `‖gammaDiag i‖ ≥ c > 0`, `disjointBlocks_equiv_of_diag_lower` proves
   two-sided uniform finite-sum norm equivalence between `{disjointLeftBlock b m₁ m₂ β i}` and
   `{disjointRightBlock b m₁ m₂ γ i}`, and `finBlockBasis_equiv_of_shift_diag_lower` specializes
   to `v₀ = ‖b 0‖⁻¹ • b 0` and shifted `w₀` (`main.tex:225`) as well as the dual basic sequence
   `b.dualBasis` (`main.tex:227`).

## Main declarations

- `Papers.arxiv_2202_07057.uncondBound`, `Papers.arxiv_2202_07057.disjointLeftBlock`,
  `Papers.arxiv_2202_07057.disjointRightBlock`, `Papers.arxiv_2202_07057.disjointSumCoeff`
- `Papers.arxiv_2202_07057.norm_disjointSum_pos`, `Papers.arxiv_2202_07057.uNormCoeff`
- `Papers.arxiv_2202_07057.uCoord`, `Papers.arxiv_2202_07057.betaDiag`,
  `Papers.arxiv_2202_07057.gammaDiag`, `Papers.arxiv_2202_07057.β_diag_add_γ_diag`
- `Papers.arxiv_2202_07057.radSign`, `Papers.arxiv_2202_07057.rademacher_diagonal_domination`
- `Papers.arxiv_2202_07057.disjointRightBlock_norm_le_of_diag_lower`,
  `Papers.arxiv_2202_07057.disjointLeftBlock_norm_le_of_diag_lower`,
  `Papers.arxiv_2202_07057.disjointBlocks_equiv_of_diag_lower`
- `Papers.arxiv_2202_07057.shiftLeftCoeff`,
  `Papers.arxiv_2202_07057.finBlockBasis_equiv_of_shift_diag_lower`,
  `Papers.arxiv_2202_07057.dual_disjointBlocks_equiv_of_diag_lower`

## Source correspondence

Corresponds to `main.tex`:
- Disjoint-block setup and `b_{ii} + c_{ii} = 1` at `main.tex:212-218`:
  `disjointLeftBlock`, `disjointRightBlock`, `disjointSumCoeff`, `norm_disjointSum_pos`,
  `uNormCoeff`, `uCoord`, `betaDiag`, `gammaDiag`, `β_diag_add_γ_diag`.
- Diagonal projection bound at `main.tex:219`: `radSign`, `rademacher_diagonal_domination`.
- Two-sided block equivalence and shift/dual specialization at `main.tex:220-228`:
  `disjointRightBlock_norm_le_of_diag_lower`, `disjointLeftBlock_norm_le_of_diag_lower`,
  `disjointBlocks_equiv_of_diag_lower`, `finBlockBasis_equiv_of_shift_diag_lower`,
  `dual_disjointBlocks_equiv_of_diag_lower`.
-/

namespace Papers.arxiv_2202_07057

public section

section DisjointCoeff

variable {𝕜 : Type*}

/-- Concatenated block coefficient sequence for `u₀ = v₀ + w₀` (`main.tex:212`). -/
@[expose] def disjointSumCoeff (m₁ : ℕ) (β γ : ℕ → 𝕜) (r : ℕ) : 𝕜 :=
  if r < m₁ then β r else γ (r - m₁)

theorem disjointSumCoeff_def (m₁ : ℕ) (β γ : ℕ → 𝕜) (r : ℕ) :
    disjointSumCoeff m₁ β γ r = if r < m₁ then β r else γ (r - m₁) :=
  rfl

@[simp]
theorem disjointSumCoeff_apply (m₁ : ℕ) (β γ : ℕ → 𝕜) (r : ℕ) :
    disjointSumCoeff m₁ β γ r = if r < m₁ then β r else γ (r - m₁) :=
  rfl

theorem disjointSumCoeff_of_lt {m₁ r : ℕ} (hr : r < m₁) (β γ : ℕ → 𝕜) :
    disjointSumCoeff m₁ β γ r = β r := by
  simp [disjointSumCoeff, hr]

theorem disjointSumCoeff_add_left (m₁ r : ℕ) (β γ : ℕ → 𝕜) :
    disjointSumCoeff m₁ β γ (m₁ + r) = γ r := by
  simp [disjointSumCoeff]

end DisjointCoeff

section DisjointBlockSetup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Unconditionality projection constant `C_u := max (b.nnnormProjBound : ℝ) 1 ≥ 1`. -/
@[expose] noncomputable def uncondBound (b : UnconditionalSchauderBasis ℕ 𝕜 X) : ℝ :=
  max (b.nnNormProjBound : ℝ) 1

theorem uncondBound_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    uncondBound b = max (b.nnNormProjBound : ℝ) 1 :=
  rfl

theorem one_le_uncondBound (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    1 ≤ uncondBound b :=
  le_max_right _ _

theorem uncondBound_pos (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    0 < uncondBound b :=
  lt_of_lt_of_le zero_lt_one (one_le_uncondBound b)

theorem norm_proj_le_uncondBound [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (S : Finset ℕ) :
    ‖b.proj S‖ ≤ uncondBound b :=
  le_trans (b.norm_proj_le_nnNormProjBound S) (le_max_left _ _)

/-- Left block vector `v_i = ∑ r ∈ range m₁, β r • b (i * (m₁ + m₂) + r)` (`main.tex:214`). -/
@[expose] def disjointLeftBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β : ℕ → 𝕜) (i : ℕ) : X :=
  ∑ r ∈ Finset.range m₁, β r • b (i * (m₁ + m₂) + r)

theorem disjointLeftBlock_def (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β : ℕ → 𝕜) (i : ℕ) :
    disjointLeftBlock b m₁ m₂ β i = ∑ r ∈ Finset.range m₁, β r • b (i * (m₁ + m₂) + r) :=
  rfl

@[simp]
theorem disjointLeftBlock_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β : ℕ → 𝕜) (i : ℕ) :
    disjointLeftBlock b m₁ m₂ β i = ∑ r ∈ Finset.range m₁, β r • b (i * (m₁ + m₂) + r) :=
  rfl

/-- Right block vector `w_i = ∑ r ∈ range m₂, γ r • b (i * (m₁ + m₂) + m₁ + r)`
(`main.tex:214`). -/
@[expose] def disjointRightBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (γ : ℕ → 𝕜) (i : ℕ) : X :=
  ∑ r ∈ Finset.range m₂, γ r • b (i * (m₁ + m₂) + m₁ + r)

theorem disjointRightBlock_def (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (γ : ℕ → 𝕜) (i : ℕ) :
    disjointRightBlock b m₁ m₂ γ i = ∑ r ∈ Finset.range m₂, γ r • b (i * (m₁ + m₂) + m₁ + r) :=
  rfl

@[simp]
theorem disjointRightBlock_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (γ : ℕ → 𝕜) (i : ℕ) :
    disjointRightBlock b m₁ m₂ γ i = ∑ r ∈ Finset.range m₂, γ r • b (i * (m₁ + m₂) + m₁ + r) :=
  rfl

/-- Each combined block vector `u_i` equals `disjointLeftBlock ... i + disjointRightBlock ... i`
(`main.tex:213`). -/
theorem finBlockBasis_disjointSumCoeff_eq (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) (i : ℕ) :
    finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) i =
      disjointLeftBlock b m₁ m₂ β i + disjointRightBlock b m₁ m₂ γ i := by
  rw [finBlockBasis_apply, Finset.sum_range_add, disjointLeftBlock_apply,
    disjointRightBlock_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    rw [disjointSumCoeff_of_lt (Finset.mem_range.mp hr)]
  · apply Finset.sum_congr rfl
    intro r _
    rw [disjointSumCoeff_add_left, add_assoc]

private lemma proj_range_finBlockBasis_disjointSumCoeff_zero
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) :
    b.proj (Finset.range m₁) (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0) =
      disjointLeftBlock b m₁ m₂ β 0 := by
  rw [finBlockBasis_disjointSumCoeff_eq, map_add, disjointLeftBlock_apply,
    disjointRightBlock_apply, map_sum, map_sum]
  have hleft :
      ∑ r ∈ Finset.range m₁, b.proj (Finset.range m₁) (β r • b (0 * (m₁ + m₂) + r)) =
        ∑ r ∈ Finset.range m₁, β r • b (0 * (m₁ + m₂) + r) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [map_smul, zero_mul, zero_add, b.proj_apply_basis_mem]
    simp [hr]
  have hright :
      ∑ r ∈ Finset.range m₂, b.proj (Finset.range m₁) (γ r • b (0 * (m₁ + m₂) + m₁ + r)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    rw [map_smul, zero_mul, zero_add, b.proj_apply_basis_mem]
    have hnmem : m₁ + r ∉ Finset.range m₁ := by simp
    simp [hnmem]
  rw [hleft, hright, add_zero]

/-- Lower norm bound `1 ≤ uncondBound b * ‖u₀‖` when `‖v₀‖ = 1` (`main.tex:212`). -/
theorem norm_disjointSum_pos [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) :
    1 ≤ uncondBound b * ‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ := by
  calc (1 : ℝ) = ‖disjointLeftBlock b m₁ m₂ β 0‖ := hv₀.symm
    _ = ‖b.proj (Finset.range m₁) (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0)‖ := by
      rw [proj_range_finBlockBasis_disjointSumCoeff_zero]
    _ ≤ ‖b.proj (Finset.range m₁)‖ * ‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ uncondBound b * ‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ :=
      mul_le_mul_of_nonneg_right (norm_proj_le_uncondBound b _) (norm_nonneg _)

theorem finBlockBasis_disjointSumCoeff_zero_ne_zero [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜}
    (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) :
    finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0 ≠ 0 := by
  intro h0
  have hpos := norm_disjointSum_pos (γ := γ) b hv₀
  rw [h0, norm_zero, mul_zero] at hpos
  linarith

/-- Normalized coefficient sequence generating unit-norm combined blocks `u₀ / ‖u₀‖`. -/
@[expose] noncomputable def uNormCoeff (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) (r : ℕ) : 𝕜 :=
  ((‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ : ℝ) : 𝕜)⁻¹ *
    disjointSumCoeff m₁ β γ r

theorem uNormCoeff_def (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) (r : ℕ) :
    uNormCoeff b m₁ m₂ β γ r =
      ((‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ : ℝ) : 𝕜)⁻¹ *
        disjointSumCoeff m₁ β γ r :=
  rfl

@[simp]
theorem uNormCoeff_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) (r : ℕ) :
    uNormCoeff b m₁ m₂ β γ r =
      ((‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ : ℝ) : 𝕜)⁻¹ *
        disjointSumCoeff m₁ β γ r :=
  rfl

theorem finBlockBasis_uNormCoeff_eq (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) (i : ℕ) :
    finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ) i =
      ((‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ : ℝ) : 𝕜)⁻¹ •
        finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) i := by
  simp only [finBlockBasis_apply, uNormCoeff_apply, mul_smul, ← Finset.smul_sum]

theorem norm_finBlockBasis_uNormCoeff_zero [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜}
    (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) :
    ‖finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ) 0‖ = 1 := by
  have hu₀ : finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0 ≠ 0 :=
    finBlockBasis_disjointSumCoeff_zero_ne_zero b hv₀
  have hnorm : ‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hu₀
  rw [finBlockBasis_uNormCoeff_eq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ hnorm]

private lemma exists_left_coeff_ne_zero {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) :
    ∃ r, r < m₁ ∧ β r ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : disjointLeftBlock b m₁ m₂ β 0 = 0 := by
    rw [disjointLeftBlock_apply]
    exact Finset.sum_eq_zero fun r hr ↦ by simp [hall r (Finset.mem_range.mp hr)]
  rw [hzero, norm_zero] at hv₀
  linarith

private noncomputable def leftPivotIdx {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) : ℕ :=
  Nat.find (exists_left_coeff_ne_zero hv₀)

private lemma leftPivotIdx_lt {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) :
    leftPivotIdx hv₀ < m₁ :=
  (Nat.find_spec (exists_left_coeff_ne_zero hv₀)).1

private lemma leftPivotCoeff_ne_zero {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) :
    β (leftPivotIdx hv₀) ≠ 0 :=
  (Nat.find_spec (exists_left_coeff_ne_zero hv₀)).2

/-- Biorthogonal coordinate functional on `[u_i]` extended to `StrongDual 𝕜 X` via a nonzero
coordinate of `v₀` (`main.tex:216-218`). -/
noncomputable def uCoord (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β : ℕ → 𝕜) (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) (i : ℕ) :
    StrongDual 𝕜 X :=
  (β (leftPivotIdx hv₀))⁻¹ • b.coord (i * (m₁ + m₂) + leftPivotIdx hv₀)

private lemma block_index_eq_iff {n i j r s : ℕ} (hr : r < n) (hs : s < n) :
    i * n + r = j * n + s ↔ i = j ∧ r = s := by
  constructor
  · intro h
    have hij : i = j := by nlinarith
    subst hij
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem uCoord_apply_disjointLeftBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) (i j : ℕ) :
    uCoord b m₁ m₂ β hv₀ i (disjointLeftBlock b m₁ m₂ β j) = if i = j then 1 else 0 := by
  set r₀ := leftPivotIdx hv₀
  have hr₀_lt : r₀ < m₁ + m₂ := Nat.lt_of_lt_of_le (leftPivotIdx_lt hv₀) (Nat.le_add_right _ _)
  have hβ_r₀ : β r₀ ≠ 0 := leftPivotCoeff_ne_zero hv₀
  rw [uCoord, smul_apply, disjointLeftBlock_apply, map_sum, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single r₀]
    · simp only [r₀, map_smul, b.ortho, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hβ_r₀
    · intro r hr hne
      have hr_lt : r < m₁ + m₂ :=
        Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.le_add_right _ _)
      have hidx : i * (m₁ + m₂) + r ≠ i * (m₁ + m₂) + r₀ := by
        rw [ne_eq, block_index_eq_iff hr_lt hr₀_lt]
        tauto
      simp only [map_smul, b.ortho, Pi.single_apply, smul_eq_mul]
      split_ifs with h
      · exact absurd h.symm hidx
      · simp
    · intro hr₀'
      exact absurd (Finset.mem_range.mpr (leftPivotIdx_lt hv₀)) hr₀'
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    have hsum0 :
        ∑ r ∈ Finset.range m₁, b.coord (i * (m₁ + m₂) + r₀) (β r • b (j * (m₁ + m₂) + r)) =
          0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hr_lt : r < m₁ + m₂ :=
        Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.le_add_right _ _)
      have hidx : j * (m₁ + m₂) + r ≠ i * (m₁ + m₂) + r₀ := by
        rw [ne_eq, block_index_eq_iff hr_lt hr₀_lt]
        tauto
      simp only [map_smul, b.ortho, Pi.single_apply, smul_eq_mul]
      split_ifs with h
      · exact absurd h.symm hidx
      · simp
    rw [hsum0, mul_zero]

theorem uCoord_apply_disjointRightBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) (γ : ℕ → 𝕜) (i j : ℕ) :
    uCoord b m₁ m₂ β hv₀ i (disjointRightBlock b m₁ m₂ γ j) = 0 := by
  set r₀ := leftPivotIdx hv₀
  have hr₀_m₁ : r₀ < m₁ := leftPivotIdx_lt hv₀
  have hr₀_lt : r₀ < m₁ + m₂ := Nat.lt_of_lt_of_le hr₀_m₁ (Nat.le_add_right _ _)
  rw [uCoord, smul_apply, disjointRightBlock_apply, map_sum, smul_eq_mul]
  have hsum0 :
      ∑ r ∈ Finset.range m₂, b.coord (i * (m₁ + m₂) + r₀) (γ r • b (j * (m₁ + m₂) + m₁ + r)) =
        0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hr_lt : m₁ + r < m₁ + m₂ := Nat.add_lt_add_left (Finset.mem_range.mp hr) m₁
    have hidx : j * (m₁ + m₂) + m₁ + r ≠ i * (m₁ + m₂) + r₀ := by
      rw [add_assoc, ne_eq, block_index_eq_iff hr_lt hr₀_lt]
      omega
    simp only [map_smul, b.ortho, Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · exact absurd h.symm hidx
    · simp
  rw [hsum0, mul_zero]

theorem uCoord_apply_finBlockBasis_disjointSumCoeff (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) (γ : ℕ → 𝕜) (i j : ℕ) :
    uCoord b m₁ m₂ β hv₀ i (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) j) =
      if i = j then 1 else 0 := by
  rw [finBlockBasis_disjointSumCoeff_eq, map_add, uCoord_apply_disjointLeftBlock,
    uCoord_apply_disjointRightBlock, add_zero]

/-- Diagonal projection coefficient `b_{ii} = u_i^*(Q v_i)` (`main.tex:217-218`). -/
noncomputable def betaDiag (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β : ℕ → 𝕜) (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    (Q : X →L[𝕜] X) (i : ℕ) : 𝕜 :=
  uCoord b m₁ m₂ β hv₀ i (Q (disjointLeftBlock b m₁ m₂ β i))

/-- Diagonal projection coefficient `c_{ii} = u_i^*(Q w_i)` (`main.tex:217-218`). -/
noncomputable def gammaDiag (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ : ℕ) (β γ : ℕ → 𝕜) (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    (Q : X →L[𝕜] X) (i : ℕ) : 𝕜 :=
  uCoord b m₁ m₂ β hv₀ i (Q (disjointRightBlock b m₁ m₂ γ i))

/-- Identity `b_{ii} + c_{ii} = 1` for every `i : ℕ` (`main.tex:218`). -/
theorem β_diag_add_γ_diag [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure)
    (hQ_proj : Q.comp Q = Q) (i : ℕ) :
    betaDiag b m₁ m₂ β hv₀ Q i + gammaDiag b m₁ m₂ β γ hv₀ Q i = 1 := by
  have hu₀ : finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0 ≠ 0 :=
    finBlockBasis_disjointSumCoeff_zero_ne_zero b hv₀
  have hnorm : ((‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ : ℝ) : 𝕜) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]
    exact norm_ne_zero_iff.mpr hu₀
  have hu_mem : finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) i ∈
      LinearMap.range Q.toLinearMap := by
    rw [hQ_range]
    have hscaled : finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) i =
        ((‖finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) 0‖ : ℝ) : 𝕜) •
          finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ) i := by
      rw [finBlockBasis_uNormCoeff_eq, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    rw [hscaled]
    exact Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  rcases hu_mem with ⟨x, hx⟩
  have hQu : Q (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) i) =
      finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) i := by
    rw [← hx]
    exact DFunLike.congr_fun hQ_proj x
  rw [betaDiag, gammaDiag, ← map_add, ← map_add, ← finBlockBasis_disjointSumCoeff_eq, hQu,
    uCoord_apply_finBlockBasis_disjointSumCoeff]
  simp

end DisjointBlockSetup

section RademacherSign

/-- Rademacher sign `±1 : 𝕜` indexed by `Bool`. -/
@[expose] def radSign (𝕜 : Type*) [Ring 𝕜] (s : Bool) : 𝕜 :=
  if s then 1 else -1

@[simp]
theorem radSign_true (𝕜 : Type*) [Ring 𝕜] : radSign 𝕜 true = 1 :=
  rfl

@[simp]
theorem radSign_false (𝕜 : Type*) [Ring 𝕜] : radSign 𝕜 false = -1 :=
  rfl

@[simp]
theorem radSign_mul_self (𝕜 : Type*) [Ring 𝕜] (s : Bool) : radSign 𝕜 s * radSign 𝕜 s = 1 := by
  cases s <;> simp

theorem norm_radSign (𝕜 : Type*) [NormedRing 𝕜] [NormOneClass 𝕜] (s : Bool) :
    ‖radSign 𝕜 s‖ = 1 := by
  cases s <;> simp

private lemma sum_radSign_bool (𝕜 : Type*) [Ring 𝕜] :
    (∑ s : Bool, radSign 𝕜 s) = 0 := by
  simp

private def boolConsEquiv (N : ℕ) : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun ε := (ε 0, fun i ↦ ε i.succ)
  left_inv p := by
    rcases p with ⟨b, ε'⟩
    ext <;> simp
  right_inv ε := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma sum_radSign_mul_radSign (𝕜 : Type*) [Ring 𝕜] (N : ℕ) (j₁ j₂ : Fin N) :
    (∑ ε : Fin N → Bool, radSign 𝕜 (ε j₁) * radSign 𝕜 (ε j₂)) =
      if j₁ = j₂ then ((2 ^ N : ℕ) : 𝕜) else 0 := by
  induction N with
  | zero => exact Fin.elim0 j₁
  | succ N ih =>
    rw [← Equiv.sum_comp (boolConsEquiv N), Fintype.sum_prod_type]
    refine Fin.cases ?_ ?_ j₁ <;> refine Fin.cases ?_ ?_ j₂
    · simp [boolConsEquiv, pow_succ', two_mul]
    · intro k₂
      simp [boolConsEquiv, eq_comm]
    · intro k₁
      simp [boolConsEquiv, Fin.succ_ne_zero]
    · intro k₁ k₂
      simp only [boolConsEquiv, Equiv.coe_fn_mk, Fin.cons_succ]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_bool, Fin.succ_inj]
      simp_rw [← two_mul]
      rw [← Finset.mul_sum, ih k₂ k₁]
      simp [pow_succ', two_mul, mul_ite]

end RademacherSign

section RademacherBound

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private def negBlockIndices (n N : ℕ) (ε : Fin N → Bool) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ ε j = false).biUnion
    fun j ↦ Finset.Ico (j.1 * n) ((j.1 + 1) * n)

private noncomputable def blockSignOp (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (n N : ℕ) (ε : Fin N → Bool) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X - (2 : 𝕜) • b.proj (negBlockIndices n N ε)

private lemma norm_blockSignOp_le (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (n N : ℕ) (ε : Fin N → Bool) :
    ‖blockSignOp b n N ε‖ ≤ 2 * uncondBound b + 1 := by
  calc ‖blockSignOp b n N ε‖
      ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖(2 : 𝕜) • b.proj (negBlockIndices n N ε)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + ‖(2 : 𝕜)‖ * ‖b.proj (negBlockIndices n N ε)‖ := by
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact norm_smul_le _ _
    _ ≤ 1 + 2 * uncondBound b := by
        have h2 : ‖(2 : 𝕜)‖ = 2 := by
          rw [← Nat.cast_ofNat (n := 2), RCLike.norm_natCast]
          norm_num
        rw [h2]
        gcongr
        exact norm_proj_le_uncondBound b _
    _ = 2 * uncondBound b + 1 := by ring

omit [CompleteSpace X] in
private lemma blockSignOp_basis_of_lt (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {n N r : ℕ} (hr : r < n) (j : Fin N) (ε : Fin N → Bool) :
    blockSignOp b n N ε (b (j.1 * n + r)) = radSign 𝕜 (ε j) • b (j.1 * n + r) := by
  have hmem_Ico : j.1 * n + r ∈ Finset.Ico (j.1 * n) ((j.1 + 1) * n) := by
    rw [Finset.mem_Ico]
    have : (j.1 + 1) * n = j.1 * n + n := by ring
    omega
  have hmem_iff : j.1 * n + r ∈ negBlockIndices n N ε ↔ ε j = false := by
    simp only [negBlockIndices, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨j', hj', hlo, hhi⟩
      have hj_eq : j'.1 = j.1 := by nlinarith
      have : j' = j := Fin.ext hj_eq
      rwa [← this]
    · intro hfalse
      exact ⟨j, hfalse, Finset.mem_Ico.mp hmem_Ico⟩
  simp only [blockSignOp, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    b.proj_apply_basis_mem]
  cases hε : ε j
  · have hmem : j.1 * n + r ∈ negBlockIndices n N ε := hmem_iff.mpr hε
    simp only [hmem, ↓reduceIte, radSign_false]
    module
  · have hnmem : j.1 * n + r ∉ negBlockIndices n N ε := by
      rw [hmem_iff, hε]
      simp
    simp only [hnmem, ↓reduceIte, radSign_true]
    module

omit [CompleteSpace X] in
private lemma blockSignOp_disjointLeftBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ N : ℕ} (β : ℕ → 𝕜) (j : Fin N) (ε : Fin N → Bool) :
    blockSignOp b (m₁ + m₂) N ε (disjointLeftBlock b m₁ m₂ β j.1) =
      radSign 𝕜 (ε j) • disjointLeftBlock b m₁ m₂ β j.1 := by
  simp only [disjointLeftBlock_apply, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_lt : r < m₁ + m₂ :=
    Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.le_add_right _ _)
  rw [blockSignOp_basis_of_lt b hr_lt j ε, smul_smul, mul_comm (β r), ← smul_smul]

omit [CompleteSpace X] in
private lemma blockSignOp_disjointRightBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ N : ℕ} (γ : ℕ → 𝕜) (j : Fin N) (ε : Fin N → Bool) :
    blockSignOp b (m₁ + m₂) N ε (disjointRightBlock b m₁ m₂ γ j.1) =
      radSign 𝕜 (ε j) • disjointRightBlock b m₁ m₂ γ j.1 := by
  simp only [disjointRightBlock_apply, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_lt : m₁ + r < m₁ + m₂ := Nat.add_lt_add_left (Finset.mem_range.mp hr) m₁
  rw [add_assoc, blockSignOp_basis_of_lt b hr_lt j ε, smul_smul, mul_comm (γ r), ← smul_smul]

private def shiftedBlockIndices (off m n N : ℕ) : Finset ℕ :=
  (Finset.range N).biUnion fun i ↦ (Finset.range m).image fun r ↦ i * n + off + r

private noncomputable def shiftedBlockProj (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (off m n N : ℕ) : X →L[𝕜] X :=
  b.proj (shiftedBlockIndices off m n N)

private lemma norm_shiftedBlockProj_le (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (off m n N : ℕ) :
    ‖shiftedBlockProj b off m n N‖ ≤ uncondBound b :=
  norm_proj_le_uncondBound b _

omit [CompleteSpace X] in
private lemma rightBlockProj_apply_u (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ N : ℕ) (β γ : ℕ → 𝕜) (j : ℕ) :
    shiftedBlockProj b m₁ m₂ (m₁ + m₂) N
        (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) j) =
      if j < N then disjointRightBlock b m₁ m₂ γ j else 0 := by
  rw [finBlockBasis_disjointSumCoeff_eq, shiftedBlockProj, map_add, disjointLeftBlock_apply,
    disjointRightBlock_apply, map_sum, map_sum]
  have hleft0 :
      ∑ r ∈ Finset.range m₁,
        b.proj (shiftedBlockIndices m₁ m₂ (m₁ + m₂) N) (β r • b (j * (m₁ + m₂) + r)) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hr_m₁ : r < m₁ := Finset.mem_range.mp hr
    have hr_lt : r < m₁ + m₂ := Nat.lt_of_lt_of_le hr_m₁ (Nat.le_add_right _ _)
    have hnmem : j * (m₁ + m₂) + r ∉ shiftedBlockIndices m₁ m₂ (m₁ + m₂) N := by
      simp only [shiftedBlockIndices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      rintro ⟨i, _, s, hs, heq⟩
      have hs_lt : m₁ + s < m₁ + m₂ := Nat.add_lt_add_left hs m₁
      rw [add_assoc (i * (m₁ + m₂))] at heq
      have hpair := (block_index_eq_iff hs_lt hr_lt).mp heq
      omega
    rw [map_smul, b.proj_apply_basis_mem]
    simp [hnmem]
  rw [hleft0, zero_add]
  by_cases hj : j < N
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro r hr
    have hmem : j * (m₁ + m₂) + m₁ + r ∈ shiftedBlockIndices m₁ m₂ (m₁ + m₂) N := by
      simp only [shiftedBlockIndices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨j, hj, r, Finset.mem_range.mp hr, rfl⟩
    rw [map_smul, b.proj_apply_basis_mem]
    simp [hmem]
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hr_lt : m₁ + r < m₁ + m₂ := Nat.add_lt_add_left (Finset.mem_range.mp hr) m₁
    have hnmem : j * (m₁ + m₂) + m₁ + r ∉ shiftedBlockIndices m₁ m₂ (m₁ + m₂) N := by
      simp only [shiftedBlockIndices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      rintro ⟨i, hi, s, hs, heq⟩
      have hs_lt : m₁ + s < m₁ + m₂ := Nat.add_lt_add_left hs m₁
      rw [add_assoc (i * (m₁ + m₂)), add_assoc (j * (m₁ + m₂))] at heq
      have hpair := (block_index_eq_iff hs_lt hr_lt).mp heq
      omega
    rw [map_smul, b.proj_apply_basis_mem]
    simp [hnmem]

omit [CompleteSpace X] in
private lemma leftBlockProj_apply_u (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m₁ m₂ N : ℕ) (β γ : ℕ → 𝕜) (j : ℕ) :
    shiftedBlockProj b 0 m₁ (m₁ + m₂) N
        (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) j) =
      if j < N then disjointLeftBlock b m₁ m₂ β j else 0 := by
  rw [finBlockBasis_disjointSumCoeff_eq, shiftedBlockProj, map_add, disjointLeftBlock_apply,
    disjointRightBlock_apply, map_sum, map_sum]
  have hright0 :
      ∑ r ∈ Finset.range m₂,
        b.proj (shiftedBlockIndices 0 m₁ (m₁ + m₂) N) (γ r • b (j * (m₁ + m₂) + m₁ + r)) =
        0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hr_lt : m₁ + r < m₁ + m₂ := Nat.add_lt_add_left (Finset.mem_range.mp hr) m₁
    have hnmem : j * (m₁ + m₂) + m₁ + r ∉ shiftedBlockIndices 0 m₁ (m₁ + m₂) N := by
      simp only [shiftedBlockIndices, add_zero, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      rintro ⟨i, _, s, hs, heq⟩
      have hs_lt : s < m₁ + m₂ := Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
      rw [add_assoc (j * (m₁ + m₂))] at heq
      have hpair := (block_index_eq_iff hs_lt hr_lt).mp heq
      omega
    rw [map_smul, b.proj_apply_basis_mem]
    simp [hnmem]
  rw [hright0, add_zero]
  by_cases hj : j < N
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro r hr
    have hmem : j * (m₁ + m₂) + r ∈ shiftedBlockIndices 0 m₁ (m₁ + m₂) N := by
      simp only [shiftedBlockIndices, add_zero, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      exact ⟨j, hj, r, Finset.mem_range.mp hr, rfl⟩
    rw [map_smul, b.proj_apply_basis_mem]
    simp [hmem]
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hr_lt : r < m₁ + m₂ :=
      Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.le_add_right _ _)
    have hnmem : j * (m₁ + m₂) + r ∉ shiftedBlockIndices 0 m₁ (m₁ + m₂) N := by
      simp only [shiftedBlockIndices, add_zero, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      rintro ⟨i, hi, s, hs, heq⟩
      have hs_lt : s < m₁ + m₂ := Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
      have hpair := (block_index_eq_iff hs_lt hr_lt).mp heq
      omega
    rw [map_smul, b.proj_apply_basis_mem]
    simp [hnmem]

omit [CompleteSpace X] in
private lemma proj_eq_sum_uCoord_of_apply_u (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1) (N : ℕ)
    (P : X →L[𝕜] X) (target : ℕ → X)
    (hPu : ∀ k, P (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) k) =
      if k < N then target k else 0)
    {z : X}
    (hz : z ∈ (Submodule.span 𝕜
      (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure) :
    P z = ∑ j ∈ Finset.range N, uCoord b m₁ m₂ β hv₀ j z • target j := by
  let L₂ : X →L[𝕜] X := ∑ j ∈ Finset.range N, (uCoord b m₁ m₂ β hv₀ j).smulRight (target j)
  have hL₂_apply : ∀ x : X,
      L₂ x = ∑ j ∈ Finset.range N, uCoord b m₁ m₂ β hv₀ j x • target j := fun x ↦ by simp [L₂]
  rw [← hL₂_apply]
  have heq_on : Set.EqOn P L₂
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure := by
    refine Set.EqOn.closure ?_ P.continuous L₂.continuous
    intro x hx
    change x ∈ Submodule.span 𝕜
      (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ))) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      rw [finBlockBasis_uNormCoeff_eq, map_smul, map_smul]
      congr 1
      rw [hL₂_apply, hPu]
      simp only [uCoord_apply_finBlockBasis_disjointSumCoeff, ite_smul, one_smul, zero_smul]
      by_cases hk : k < N
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [hjk]
        · intro hkN
          exact absurd (Finset.mem_range.mpr hk) hkN
      · simp only [hk, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hjk : j ≠ k := by
          have := Finset.mem_range.mp hj
          omega
        simp [hjk]
    | zero => simp
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul c x _ ihx => simp [ihx]
  exact heq_on hz

private lemma rademacher_cross_proj_bound (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    {K : ℝ} (hK : 0 ≤ K) {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) (src tgt : ℕ → X)
    (hJ_src : ∀ (N : ℕ) (j : Fin N) (ε : Fin N → Bool),
      blockSignOp b (m₁ + m₂) N ε (src j.1) = radSign 𝕜 (ε j) • src j.1)
    (hJ_tgt : ∀ (N : ℕ) (j : Fin N) (ε : Fin N → Bool),
      blockSignOp b (m₁ + m₂) N ε (tgt j.1) = radSign 𝕜 (ε j) • tgt j.1)
    (P : ℕ → X →L[𝕜] X) (hP_norm : ∀ N, ‖P N‖ ≤ uncondBound b)
    (hPu : ∀ N k, P N (finBlockBasis b (m₁ + m₂) (disjointSumCoeff m₁ β γ) k) =
      if k < N then tgt k else 0)
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • (uCoord b m₁ m₂ β hv₀ i (Q (src i)) • tgt i)‖ ≤
      (2 * uncondBound b + 1) ^ 2 * uncondBound b * K * ‖∑ i ∈ A, a i • src i‖ := by
  let N : ℕ := A.sup id + 1
  have hAN : ∀ i ∈ A, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hCu_pos : 0 < uncondBound b := uncondBound_pos b
  have hJ_nonneg : 0 ≤ 2 * uncondBound b + 1 := by linarith
  let xSrc : X := ∑ i ∈ A, a i • src i
  have havg :
      ∑ ε : Fin N → Bool,
        blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc))) =
      ((2 ^ N : ℕ) : 𝕜) •
        ∑ i ∈ A, a i • (uCoord b m₁ m₂ β hv₀ i (Q (src i)) • tgt i) := by
    have hterm : ∀ ε : Fin N → Bool,
        blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc))) =
        ∑ j : Fin N, ∑ i ∈ A,
          (if hi : i < N then
            (a i * uCoord b m₁ m₂ β hv₀ j.1 (Q (src i)) *
              (radSign 𝕜 (ε ⟨i, hi⟩) * radSign 𝕜 (ε j))) • tgt j.1
          else 0) := by
      intro ε
      have hJx : blockSignOp b (m₁ + m₂) N ε xSrc =
          ∑ i ∈ A, (if hi : i < N then
            (a i * radSign 𝕜 (ε ⟨i, hi⟩)) • src i
          else 0) := by
        simp only [xSrc, map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro i hi
        have hiN := hAN i hi
        split_ifs
        rw [hJ_src N ⟨i, hiN⟩ ε, smul_smul]
      have hQJx_mem : Q (blockSignOp b (m₁ + m₂) N ε xSrc) ∈
          (Submodule.span 𝕜
            (Set.range
              (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure := by
        rw [← hQ_range]
        exact LinearMap.mem_range_self _ _
      rw [proj_eq_sum_uCoord_of_apply_u b hv₀ N (P N) tgt (hPu N) hQJx_mem,
        Finset.sum_range, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hJ_tgt N j ε, hJx, map_sum, map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      have hiN := hAN i hi
      split_ifs
      simp only [map_smul, smul_eq_mul, smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := A)]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i < N := hAN i hi
    have hdite_eq : ∀ (j : Fin N) (ε : Fin N → Bool),
        (if hi' : i < N then
          (a i * uCoord b m₁ m₂ β hv₀ j.1 (Q (src i)) *
            (radSign 𝕜 (ε ⟨i, hi'⟩) * radSign 𝕜 (ε j))) • tgt j.1
        else 0) =
        (a i * uCoord b m₁ m₂ β hv₀ j.1 (Q (src i)) *
          (radSign 𝕜 (ε ⟨i, hiN⟩) * radSign 𝕜 (ε j))) • tgt j.1 := fun j ε ↦ by
      split_ifs
      rfl
    simp_rw [hdite_eq, ← Finset.sum_smul, ← Finset.mul_sum, sum_radSign_mul_radSign]
    rw [Finset.sum_eq_single ⟨i, hiN⟩]
    · simp only [↓reduceIte, smul_smul]
      congr 1
      ring
    · intro j _ hji
      have hne : (⟨i, hiN⟩ : Fin N) ≠ j := Ne.symm hji
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hnorm_sum :
      ‖∑ ε : Fin N → Bool,
        blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc)))‖ ≤
      (2 : ℝ) ^ N * ((2 * uncondBound b + 1) ^ 2 * uncondBound b * K * ‖xSrc‖) := by
    calc ‖∑ ε : Fin N → Bool,
          blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc)))‖
        ≤ ∑ ε : Fin N → Bool,
            ‖blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ε : Fin N → Bool,
            (2 * uncondBound b + 1) ^ 2 * uncondBound b * K * ‖xSrc‖ := by
          apply Finset.sum_le_sum
          intro ε _
          have h1 : ‖blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc)))‖ ≤
              (2 * uncondBound b + 1) * ‖P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc))‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_blockSignOp_le b _ _ ε) (norm_nonneg _))
          have h2 : ‖P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc))‖ ≤
              uncondBound b * ‖Q (blockSignOp b (m₁ + m₂) N ε xSrc)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hP_norm N) (norm_nonneg _))
          have h3 : ‖Q (blockSignOp b (m₁ + m₂) N ε xSrc)‖ ≤
              K * ‖blockSignOp b (m₁ + m₂) N ε xSrc‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _))
          have h4 : ‖blockSignOp b (m₁ + m₂) N ε xSrc‖ ≤
              (2 * uncondBound b + 1) * ‖xSrc‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_blockSignOp_le b _ _ ε) (norm_nonneg _))
          calc ‖blockSignOp b (m₁ + m₂) N ε (P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc)))‖
              ≤ (2 * uncondBound b + 1) * ‖P N (Q (blockSignOp b (m₁ + m₂) N ε xSrc))‖ := h1
            _ ≤ (2 * uncondBound b + 1) *
                  (uncondBound b * ‖Q (blockSignOp b (m₁ + m₂) N ε xSrc)‖) :=
                mul_le_mul_of_nonneg_left h2 hJ_nonneg
            _ ≤ (2 * uncondBound b + 1) *
                  (uncondBound b * (K * ‖blockSignOp b (m₁ + m₂) N ε xSrc‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h3 hCu_pos.le) hJ_nonneg
            _ ≤ (2 * uncondBound b + 1) *
                  (uncondBound b * (K * ((2 * uncondBound b + 1) * ‖xSrc‖))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h4 hK) hCu_pos.le) hJ_nonneg
            _ = (2 * uncondBound b + 1) ^ 2 * uncondBound b * K * ‖xSrc‖ := by ring
      _ = (2 : ℝ) ^ N * ((2 * uncondBound b + 1) ^ 2 * uncondBound b * K * ‖xSrc‖) := by
          simp [Fintype.card_bool]
  rw [havg, norm_smul, RCLike.norm_natCast, Nat.cast_pow, Nat.cast_ofNat] at hnorm_sum
  exact le_of_mul_le_mul_left hnorm_sum h2N_pos

/-- **Rademacher diagonal projection bound (`main.tex:219`)**: if `Q : X →L[𝕜] X` (`‖Q‖ ≤ K`)
projects onto the closed span of `finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)`, then
the diagonal operators `v_i ↦ betaDiag i • w_i` and `w_i ↦ gammaDiag i • v_i` are bounded on finite
linear combinations by `(2 * uncondBound b + 1) ^ 2 * uncondBound b * K`. -/
theorem rademacher_diagonal_domination (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    {K : ℝ} (hK : 0 ≤ K) {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • (betaDiag b m₁ m₂ β hv₀ Q i • disjointRightBlock b m₁ m₂ γ i)‖ ≤
        (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
          ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ ∧
      ‖∑ i ∈ A, a i • (gammaDiag b m₁ m₂ β γ hv₀ Q i • disjointLeftBlock b m₁ m₂ β i)‖ ≤
        (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
          ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖ :=
  ⟨rademacher_cross_proj_bound b hv₀ hK hQ_range hQ_norm
      (disjointLeftBlock b m₁ m₂ β) (disjointRightBlock b m₁ m₂ γ)
      (fun _ j ε ↦ blockSignOp_disjointLeftBlock b β j ε)
      (fun _ j ε ↦ blockSignOp_disjointRightBlock b γ j ε)
      (fun N ↦ shiftedBlockProj b m₁ m₂ (m₁ + m₂) N)
      (fun N ↦ norm_shiftedBlockProj_le b m₁ m₂ (m₁ + m₂) N)
      (fun N k ↦ rightBlockProj_apply_u b m₁ m₂ N β γ k) A a,
   rademacher_cross_proj_bound b hv₀ hK hQ_range hQ_norm
      (disjointRightBlock b m₁ m₂ γ) (disjointLeftBlock b m₁ m₂ β)
      (fun _ j ε ↦ blockSignOp_disjointRightBlock b γ j ε)
      (fun _ j ε ↦ blockSignOp_disjointLeftBlock b β j ε)
      (fun N ↦ shiftedBlockProj b 0 m₁ (m₁ + m₂) N)
      (fun N ↦ norm_shiftedBlockProj_le b 0 m₁ (m₁ + m₂) N)
      (fun N k ↦ leftBlockProj_apply_u b m₁ m₂ N β γ k) A a⟩

end RademacherBound

section UniformEquivalence

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma unscale_shiftedBlock_sum_norm_le (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (off m n : ℕ) (hoff : off + m ≤ n) (coeff : ℕ → 𝕜) {d : ℕ → 𝕜} {c : ℝ} (hc : 0 < c)
    (hd : ∀ i, c ≤ ‖d i‖) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • ∑ r ∈ Finset.range m, coeff r • b (i * n + off + r)‖ ≤
      (4 * uncondBound b / c) *
        ‖∑ i ∈ A, a i • (d i • ∑ r ∈ Finset.range m, coeff r • b (i * n + off + r))‖ := by
  let x : X := ∑ i ∈ A, a i • (d i • ∑ r ∈ Finset.range m, coeff r • b (i * n + off + r))
  let S : Finset ℕ := A.biUnion fun i ↦ (Finset.range m).image fun r ↦ i * n + off + r
  let mult : ℕ → 𝕜 := fun k ↦ (d (k / n))⁻¹
  have hm_bound : ∀ k ∈ S, ‖mult k‖ ≤ c⁻¹ := by
    intro k _
    rw [norm_inv]
    exact inv_anti₀ hc (hd (k / n))
  have hcoord : ∀ i ∈ A, ∀ r ∈ Finset.range m,
      b.coord (i * n + off + r) x = a i * d i * coeff r := by
    intro i hi r hr
    have hr_lt : off + r < n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hr) off) hoff
    simp only [x, Finset.smul_sum, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single r]
      · simp only [b.ortho, Pi.single_apply, ↓reduceIte]
        ring
      · intro s _ hsr
        simp [b.ortho, hsr]
      · intro hrA
        exact absurd hr hrA
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro s hs
      have hs_lt : off + s < n :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hs) off) hoff
      have hidx : j * n + off + s ≠ i * n + off + r := by
        rw [add_assoc (j * n), add_assoc (i * n), ne_eq, block_index_eq_iff hs_lt hr_lt]
        tauto
      simp [b.ortho, hidx]
    · intro hiA
      exact absurd hi hiA
  have hsum_eq :
      ∑ k ∈ S, mult k • b.coord k x • b k =
        ∑ i ∈ A, a i • ∑ r ∈ Finset.range m, coeff r • b (i * n + off + r) := by
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_image, Finset.smul_sum]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr_lt : off + r < n :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hr) off) hoff
        have hn_pos : 0 < n := by omega
        have hdiv : (i * n + off + r) / n = i := by
          have heq : i * n + off + r = (off + r) + n * i := by ring
          rw [heq, Nat.add_mul_div_left _ _ hn_pos, Nat.div_eq_of_lt hr_lt, zero_add]
        have hdi : d i ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hc (hd i)).ne'
        rw [hcoord i hi r hr, smul_smul, smul_smul]
        congr 1
        simp only [mult, hdiv]
        calc (d i)⁻¹ * (a i * d i * coeff r) = ((d i)⁻¹ * d i) * (a i * coeff r) := by ring
          _ = a i * coeff r := by rw [inv_mul_cancel₀ hdi, one_mul]
      · intro r₁ _ r₂ _ h
        dsimp only at h
        omega
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hki hkj
      rcases Finset.mem_image.mp hki with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hkj with ⟨r₂, hr₂, heq⟩
      have hr₁_lt : off + r₁ < n :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hr₁) off) hoff
      have hr₂_lt : off + r₂ < n :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hr₂) off) hoff
      rw [add_assoc (j * n), add_assoc (i * n)] at heq
      exact hij ((block_index_eq_iff hr₂_lt hr₁_lt).mp heq).1.symm
  calc ‖∑ i ∈ A, a i • ∑ r ∈ Finset.range m, coeff r • b (i * n + off + r)‖
      = ‖∑ k ∈ S, mult k • b.coord k x • b k‖ := by rw [hsum_eq]
    _ ≤ 4 * c⁻¹ * uncondBound b * ‖x‖ :=
        b.norm_sum_smul_coord_smul_le (norm_proj_le_uncondBound b) S (inv_nonneg.mpr hc.le)
          hm_bound x
    _ = (4 * uncondBound b / c) * ‖x‖ := by ring

/-- One-sided right-to-left block norm domination under uniform lower bound on `‖betaDiag i‖`
(`main.tex:220-221`). -/
theorem disjointRightBlock_norm_le_of_diag_lower (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    {K : ℝ} (hK : 0 ≤ K) {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) {c : ℝ} (hc : 0 < c)
    (hbetaDiag : ∀ i, c ≤ ‖betaDiag b m₁ m₂ β hv₀ Q i‖) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖ ≤
      (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
        ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ := by
  have h1 := unscale_shiftedBlock_sum_norm_le b m₁ m₂ (m₁ + m₂) le_rfl γ hc hbetaDiag A a
  have h2 := (rademacher_diagonal_domination b hv₀ hK hQ_range hQ_norm A a).1
  have hCu_pos : 0 < uncondBound b := uncondBound_pos b
  have hpre : 0 ≤ 4 * uncondBound b / c := by positivity
  calc ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖
      ≤ (4 * uncondBound b / c) *
          ‖∑ i ∈ A, a i • (betaDiag b m₁ m₂ β hv₀ Q i • disjointRightBlock b m₁ m₂ γ i)‖ := h1
    _ ≤ (4 * uncondBound b / c) *
          ((2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
            ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖) :=
        mul_le_mul_of_nonneg_left h2 hpre
    _ = (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
          ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ := by ring

/-- Symmetric left-to-right block norm domination under uniform lower bound on `‖gammaDiag i‖`
(`main.tex:222-223`). -/
theorem disjointLeftBlock_norm_le_of_diag_lower (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    {K : ℝ} (hK : 0 ≤ K) {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) {c : ℝ} (hc : 0 < c)
    (hgammaDiag : ∀ i, c ≤ ‖gammaDiag b m₁ m₂ β γ hv₀ Q i‖) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ ≤
      (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
        ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖ := by
  have h1 :
      ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ ≤
        (4 * uncondBound b / c) *
          ‖∑ i ∈ A, a i • (gammaDiag b m₁ m₂ β γ hv₀ Q i • disjointLeftBlock b m₁ m₂ β i)‖ := by
    simpa [disjointLeftBlock_apply, add_zero] using
      unscale_shiftedBlock_sum_norm_le b 0 m₁ (m₁ + m₂) (by omega) β hc hgammaDiag A a
  have h2 := (rademacher_diagonal_domination b hv₀ hK hQ_range hQ_norm A a).2
  have hCu_pos : 0 < uncondBound b := uncondBound_pos b
  have hpre : 0 ≤ 4 * uncondBound b / c := by positivity
  calc ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖
      ≤ (4 * uncondBound b / c) *
          ‖∑ i ∈ A, a i • (gammaDiag b m₁ m₂ β γ hv₀ Q i • disjointLeftBlock b m₁ m₂ β i)‖ := h1
    _ ≤ (4 * uncondBound b / c) *
          ((2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
            ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖) :=
        mul_le_mul_of_nonneg_left h2 hpre
    _ = (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
          ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖ := by ring

/-- Two-sided uniform equivalence of `{disjointLeftBlock b m₁ m₂ β i}` and
`{disjointRightBlock b m₁ m₂ γ i}` when both diagonal projections are bounded below by `c > 0`
(`main.tex:224`). -/
theorem disjointBlocks_equiv_of_diag_lower (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ} {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b m₁ m₂ β 0‖ = 1)
    {K : ℝ} (hK : 0 ≤ K) {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (m₁ + m₂) (uNormCoeff b m₁ m₂ β γ)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) {c : ℝ} (hc : 0 < c)
    (hbetaDiag : ∀ i, c ≤ ‖betaDiag b m₁ m₂ β hv₀ Q i‖)
    (hgammaDiag : ∀ i, c ≤ ‖gammaDiag b m₁ m₂ β γ hv₀ Q i‖) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖ ≤
        (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
          ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ ∧
      ‖∑ i ∈ A, a i • disjointLeftBlock b m₁ m₂ β i‖ ≤
        (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K *
          ‖∑ i ∈ A, a i • disjointRightBlock b m₁ m₂ γ i‖ :=
  ⟨disjointRightBlock_norm_le_of_diag_lower b hv₀ hK hQ_range hQ_norm hc hbetaDiag A a,
   disjointLeftBlock_norm_le_of_diag_lower b hv₀ hK hQ_range hQ_norm hc hgammaDiag A a⟩

/-- Constant coefficient sequence for `v₀ = ‖b 0‖⁻¹ • b 0` (`m₁ = 1`, `main.tex:225`). -/
noncomputable def shiftLeftCoeff (b : UnconditionalSchauderBasis ℕ 𝕜 X) : ℕ → 𝕜 :=
  fun _ ↦ ((‖b 0‖ : ℝ) : 𝕜)⁻¹

omit [CompleteSpace X] in
private lemma norm_basis_zero_ne_zero (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    ‖b 0‖ ≠ 0 := by
  intro h0
  have h1 := b.one_le_norm_coord_mul_norm 0
  rw [h0, mul_zero] at h1
  linarith

omit [CompleteSpace X] in
theorem norm_disjointLeftBlock_shiftLeftCoeff (b : UnconditionalSchauderBasis ℕ 𝕜 X) (m : ℕ) :
    ‖disjointLeftBlock b 1 m (shiftLeftCoeff b) 0‖ = 1 := by
  have hb0 : ‖b 0‖ ≠ 0 := norm_basis_zero_ne_zero b
  simp [disjointLeftBlock_apply, shiftLeftCoeff, norm_smul, inv_mul_cancel₀ hb0]

private def shiftBlockIndex (m n : ℕ) : ℕ :=
  (n / m) * (1 + m) + 1 + (n % m)

private lemma strictMono_shiftBlockIndex {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (shiftBlockIndex m) := by
  intro n₁ n₂ hn
  have hm0 : 0 < m := by omega
  have h1 : n₁ = m * (n₁ / m) + n₁ % m := (Nat.div_add_mod n₁ m).symm
  have h2 : n₂ = m * (n₂ / m) + n₂ % m := (Nat.div_add_mod n₂ m).symm
  have hr₁ : n₁ % m < m := Nat.mod_lt n₁ hm0
  have hr₂ : n₂ % m < m := Nat.mod_lt n₂ hm0
  simp only [shiftBlockIndex]
  by_cases hdiv : n₁ / m = n₂ / m
  · rw [hdiv] at h1 ⊢
    omega
  · have hdiv_lt : n₁ / m < n₂ / m := Nat.lt_of_le_of_ne (Nat.div_le_div_right hn.le) hdiv
    have hsucc : n₁ / m + 1 ≤ n₂ / m := hdiv_lt
    have hmul : (n₁ / m + 1) * (1 + m) ≤ (n₂ / m) * (1 + m) :=
      Nat.mul_le_mul_right (1 + m) hsucc
    have hexp : (n₁ / m + 1) * (1 + m) = (n₁ / m) * (1 + m) + 1 + m := by ring
    omega

private lemma strictMono_mul_one_add (m : ℕ) :
    StrictMono (fun i : ℕ ↦ i * (1 + m)) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_right hij (by omega)

/-- Shift specialization (`main.tex:225`): taking `v₀ = ‖b 0‖⁻¹ • b 0` (`m₁ = 1`) and
`w₀ = ∑ r ∈ range m, coeff r • b (1 + r)` (`m₂ = m`), non-degenerate diagonal bounds imply
uniform `K'`-equivalence of `finBlockBasis b m coeff` to `b` with `K'` independent of `m, coeff`. -/
theorem finBlockBasis_equiv_of_shift_diag_lower (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → b.IsKEquivalentToSeq K₀ (fun i ↦ b (φ i)))
    {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (hm : 1 ≤ m) {coeff : ℕ → 𝕜}
    {Q : X →L[𝕜] X}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range (finBlockBasis b (1 + m)
          (uNormCoeff b 1 m (shiftLeftCoeff b) coeff)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) {c : ℝ} (hc : 0 < c)
    (hbetaDiag : ∀ i, c ≤
      ‖betaDiag b 1 m (shiftLeftCoeff b) (norm_disjointLeftBlock_shiftLeftCoeff b m) Q i‖)
    (hgammaDiag : ∀ i, c ≤
      ‖gammaDiag b 1 m (shiftLeftCoeff b) coeff
        (norm_disjointLeftBlock_shiftLeftCoeff b m) Q i‖) :
    b.IsKEquivalentToSeq
      (max 1 (K₀ ^ 2 * max ‖b 0‖ ‖b 0‖⁻¹ *
        ((4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K)))
      (finBlockBasis b m coeff) := by
  let C_diag : ℝ := (4 * uncondBound b / c) * (2 * uncondBound b + 1) ^ 2 * uncondBound b * K
  let K' : ℝ := max 1 (K₀ ^ 2 * max ‖b 0‖ ‖b 0‖⁻¹ * C_diag)
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hK'0 : 0 < K' := lt_of_lt_of_le zero_lt_one hK'1
  have hCu_pos : 0 < uncondBound b := uncondBound_pos b
  have hC_diag_nn : 0 ≤ C_diag := by dsimp [C_diag]; positivity
  have hK₀_pos : 0 < K₀ := by linarith
  have hb0_pos : 0 < ‖b 0‖ := lt_of_le_of_ne (norm_nonneg _) (norm_basis_zero_ne_zero b).symm
  have hK'_bound : K₀ ^ 2 * max ‖b 0‖ ‖b 0‖⁻¹ * C_diag ≤ K' := le_max_right _ _
  refine (b.isKEquivalentToSeq_def K' (finBlockBasis b m coeff)).2 ⟨hK'1, fun A a ↦ ?_⟩
  have hdiag := disjointBlocks_equiv_of_diag_lower b (norm_disjointLeftBlock_shiftLeftCoeff b m)
    (by linarith) hQ_range hQ_norm hc hbetaDiag hgammaDiag A a
  have hleft_eq :
      ‖∑ i ∈ A, a i • disjointLeftBlock b 1 m (shiftLeftCoeff b) i‖ =
        ‖b 0‖⁻¹ * ‖∑ i ∈ A, a i • b (i * (1 + m))‖ := by
    have hsum :
        ∑ i ∈ A, a i • disjointLeftBlock b 1 m (shiftLeftCoeff b) i =
          ((‖b 0‖ : ℝ) : 𝕜)⁻¹ • ∑ i ∈ A, a i • b (i * (1 + m)) := by
      simp only [disjointLeftBlock_apply, Finset.range_one, Finset.sum_singleton, add_zero,
        shiftLeftCoeff, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_comm (a i), ← smul_smul]
    rw [hsum, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
  have hsub_left := hsub (fun i ↦ i * (1 + m)) (strictMono_mul_one_add m)
  let B : Finset ℕ := A.biUnion fun i ↦ (Finset.range m).image fun r ↦ i * m + r
  let d : ℕ → 𝕜 := fun k ↦ a (k / m) * coeff (k % m)
  have hB_fin : ∑ k ∈ B, d k • b k = ∑ i ∈ A, a i • finBlockBasis b m coeff i := by
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_image, finBlockBasis_apply, Finset.smul_sum]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr_lt : r < m := Finset.mem_range.mp hr
        have hm0 : 0 < m := by omega
        have hdiv : (i * m + r) / m = i := by
          have heq : i * m + r = r + m * i := by ring
          rw [heq, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt hr_lt, zero_add]
        have hmod : (i * m + r) % m = r := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [d, hdiv, hmod, mul_smul]
      · intro r₁ _ r₂ _ h
        dsimp only at h
        omega
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hki hkj
      rcases Finset.mem_image.mp hki with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hkj with ⟨r₂, hr₂, heq⟩
      have hr₁_lt : r₁ < m := Finset.mem_range.mp hr₁
      have hr₂_lt : r₂ < m := Finset.mem_range.mp hr₂
      exact hij ((block_index_eq_iff hr₂_lt hr₁_lt).mp heq).1.symm
  have hB_right :
      ∑ k ∈ B, d k • b (shiftBlockIndex m k) =
        ∑ i ∈ A, a i • disjointRightBlock b 1 m coeff i := by
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_image, disjointRightBlock_apply, Finset.smul_sum]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr_lt : r < m := Finset.mem_range.mp hr
        have hm0 : 0 < m := by omega
        have hdiv : (i * m + r) / m = i := by
          have heq : i * m + r = r + m * i := by ring
          rw [heq, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt hr_lt, zero_add]
        have hmod : (i * m + r) % m = r := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [d, shiftBlockIndex, hdiv, hmod, mul_smul]
      · intro r₁ _ r₂ _ h
        dsimp only at h
        omega
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hki hkj
      rcases Finset.mem_image.mp hki with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hkj with ⟨r₂, hr₂, heq⟩
      have hr₁_lt : r₁ < m := Finset.mem_range.mp hr₁
      have hr₂_lt : r₂ < m := Finset.mem_range.mp hr₂
      exact hij ((block_index_eq_iff hr₂_lt hr₁_lt).mp heq).1.symm
  have hsub_right := hsub (shiftBlockIndex m) (strictMono_shiftBlockIndex hm)
  have hfin_le_right :
      ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ ≤
        K₀ * ‖∑ i ∈ A, a i • disjointRightBlock b 1 m coeff i‖ := by
    rw [← hB_fin, ← hB_right]
    exact hsub_right.norm_basis_sum_le B d
  have hright_le_fin :
      ‖∑ i ∈ A, a i • disjointRightBlock b 1 m coeff i‖ ≤
        K₀ * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ := by
    rw [← hB_fin, ← hB_right]
    exact hsub_right.norm_seq_sum_le B d
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hK'0]
    have hstep1 :
        ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ ≤
          (K₀ ^ 2 * ‖b 0‖⁻¹ * C_diag) * ‖∑ i ∈ A, a i • b i‖ := by
      calc ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖
          ≤ K₀ * ‖∑ i ∈ A, a i • disjointRightBlock b 1 m coeff i‖ := hfin_le_right
        _ ≤ K₀ * (C_diag * ‖∑ i ∈ A, a i • disjointLeftBlock b 1 m (shiftLeftCoeff b) i‖) :=
            mul_le_mul_of_nonneg_left hdiag.1 hK₀_pos.le
        _ = K₀ * (C_diag * (‖b 0‖⁻¹ * ‖∑ i ∈ A, a i • b (i * (1 + m))‖)) := by
            rw [hleft_eq]
        _ ≤ K₀ * (C_diag * (‖b 0‖⁻¹ * (K₀ * ‖∑ i ∈ A, a i • b i‖))) := by
            gcongr
            exact hsub_left.norm_seq_sum_le A a
        _ = (K₀ ^ 2 * ‖b 0‖⁻¹ * C_diag) * ‖∑ i ∈ A, a i • b i‖ := by ring
    have hcoeff_le : K₀ ^ 2 * ‖b 0‖⁻¹ * C_diag ≤ K' := by
      calc K₀ ^ 2 * ‖b 0‖⁻¹ * C_diag
          ≤ K₀ ^ 2 * max ‖b 0‖ ‖b 0‖⁻¹ * C_diag := by
            gcongr
            exact le_max_right _ _
        _ ≤ K' := hK'_bound
    exact hstep1.trans (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))
  · have hstep2 :
        ‖∑ i ∈ A, a i • b i‖ ≤
          (K₀ ^ 2 * ‖b 0‖ * C_diag) * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ := by
      have hb0_mul_left :
          ‖∑ i ∈ A, a i • b (i * (1 + m))‖ =
            ‖b 0‖ * ‖∑ i ∈ A, a i • disjointLeftBlock b 1 m (shiftLeftCoeff b) i‖ := by
        rw [hleft_eq, ← mul_assoc, mul_inv_cancel₀ hb0_pos.ne', one_mul]
      calc ‖∑ i ∈ A, a i • b i‖
          ≤ K₀ * ‖∑ i ∈ A, a i • b (i * (1 + m))‖ := hsub_left.norm_basis_sum_le A a
        _ = K₀ * (‖b 0‖ * ‖∑ i ∈ A, a i • disjointLeftBlock b 1 m (shiftLeftCoeff b) i‖) := by
            rw [hb0_mul_left]
        _ ≤ K₀ * (‖b 0‖ * (C_diag * ‖∑ i ∈ A, a i • disjointRightBlock b 1 m coeff i‖)) := by
            gcongr
            exact hdiag.2
        _ ≤ K₀ * (‖b 0‖ * (C_diag * (K₀ * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖))) := by
            gcongr
        _ = (K₀ ^ 2 * ‖b 0‖ * C_diag) * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ := by ring
    have hcoeff_le : K₀ ^ 2 * ‖b 0‖ * C_diag ≤ K' := by
      calc K₀ ^ 2 * ‖b 0‖ * C_diag
          ≤ K₀ ^ 2 * max ‖b 0‖ ‖b 0‖⁻¹ * C_diag := by
            gcongr
            exact le_max_left _ _
        _ ≤ K' := hK'_bound
    exact hstep2.trans (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))

/-- Dual basic sequence specialization (`main.tex:227`): applying the disjoint-block
equivalence argument directly to `b.dualBasis`. -/
theorem dual_disjointBlocks_equiv_of_diag_lower (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m₁ m₂ : ℕ}
    {β γ : ℕ → 𝕜} (hv₀ : ‖disjointLeftBlock b.dualBasis m₁ m₂ β 0‖ = 1)
    {K : ℝ} (hK : 0 ≤ K)
    {Q : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure →L[𝕜]
      (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure}
    (hQ_range : LinearMap.range Q.toLinearMap =
      (Submodule.span 𝕜
        (Set.range
          (finBlockBasis b.dualBasis (m₁ + m₂)
            (uNormCoeff b.dualBasis m₁ m₂ β γ)))).topologicalClosure)
    (hQ_norm : ‖Q‖ ≤ K) {c : ℝ} (hc : 0 < c)
    (hbetaDiag : ∀ i, c ≤ ‖betaDiag b.dualBasis m₁ m₂ β hv₀ Q i‖)
    (hgammaDiag : ∀ i, c ≤ ‖gammaDiag b.dualBasis m₁ m₂ β γ hv₀ Q i‖) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • disjointRightBlock b.dualBasis m₁ m₂ γ i‖ ≤
        (4 * uncondBound b.dualBasis / c) * (2 * uncondBound b.dualBasis + 1) ^ 2 *
          uncondBound b.dualBasis * K *
          ‖∑ i ∈ A, a i • disjointLeftBlock b.dualBasis m₁ m₂ β i‖ ∧
      ‖∑ i ∈ A, a i • disjointLeftBlock b.dualBasis m₁ m₂ β i‖ ≤
        (4 * uncondBound b.dualBasis / c) * (2 * uncondBound b.dualBasis + 1) ^ 2 *
          uncondBound b.dualBasis * K *
          ‖∑ i ∈ A, a i • disjointRightBlock b.dualBasis m₁ m₂ γ i‖ :=
  disjointBlocks_equiv_of_diag_lower b.dualBasis hv₀ hK hQ_range hQ_norm hc hbetaDiag hgammaDiag A a

end UniformEquivalence

end

end Papers.arxiv_2202_07057
