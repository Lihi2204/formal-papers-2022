module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v2),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00712.Defs

/-!
# Upper Bounds for the Lattice Size of $T_{p_1 \dots p_d}$

Explicit unimodular matrix construction $A \in \mathrm{GL}(d + 1, \mathbb{Z})$ proving the
upper bounds $\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) \le k + 3$ and
$\mathrm{ls}_\square(T_{p_1 \dots p_d}) \le k + 2$ whenever $d \ge 1$, $p_d \ge 2$, and
$p_d \ge \alpha^2 - \alpha$, where $\alpha = \sum_{i < d} p_i$ and
$k = \lfloor (p_d - 2)/(\alpha + 1) \rfloor$.

## Main declarations

- `Papers.arxiv_2209_00712.upperBoundMatrix`: explicit unimodular matrix in
  $\mathrm{GL}(d + 1, \mathbb{Z})$ witnessing both upper bounds.
- `Papers.arxiv_2209_00712.simplexTAlpha_le_simplexTK_add_two`,
  `Papers.arxiv_2209_00712.alpha_mul_succ_simplexTK_le`,
  `Papers.arxiv_2209_00712.pd_sub_alpha_mul_succ_le`: quadratic-regime floor inequalities.
- `Papers.arxiv_2209_00712.upperBoundMatrix_simplexT_subset_smul_coordinateSimplex`,
  `Papers.arxiv_2209_00712.upperBoundMatrix_simplexT_subset_smul_unitCube`: explicit
  dilate-containment witnesses inside $(k + 3)\Delta$ and $[0, k + 2]^{d+1}$.
- `Papers.arxiv_2209_00712.l1Size_upperBoundMatrix_simplexT_le`:
  $l_1(A T_{p_1 \dots p_d}) \le k + 3$.
- `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_le`: simplex upper bound
  $\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) \le k + 3$.
- `Papers.arxiv_2209_00712.latticeSizeCube_simplexT_le`: unit-cube upper bound
  $\mathrm{ls}_\square(T_{p_1 \dots p_d}) \le k + 2$.

## Source correspondence

- `main.tex`:
  - Proposition `P: upper_bound` (lines 328–365):
    `Papers.arxiv_2209_00712.upperBoundMatrix`,
    `Papers.arxiv_2209_00712.l1Size_upperBoundMatrix_simplexT_le`,
    `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_le`.
  - Proof of `T:Main2` upper bound (lines 476–483):
    `Papers.arxiv_2209_00712.latticeSizeCube_simplexT_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

section MatrixDef

private def ubLastIdx {d : ℕ} (hd : 1 ≤ d) : Fin d :=
  ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private def ubValFn {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) (i j : Fin (d + 1)) : ℤ :=
  let lastIdx := ubLastIdx hd
  let m : ℤ := (simplexTK hd p : ℤ) + 1
  let c : ℤ := (p lastIdx : ℤ) - (simplexTAlpha p : ℤ) * m - 1
  Fin.lastCases
    (Fin.lastCases c (fun l ↦ if l = lastIdx then -1 else m) j)
    (fun r ↦ if r = lastIdx then (if j = Fin.last d then 1 else 0)
      else if j = r.castSucc then 1 else 0)
    i

private def ubInvFn {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) (i j : Fin (d + 1)) : ℤ :=
  let lastIdx := ubLastIdx hd
  let m : ℤ := (simplexTK hd p : ℤ) + 1
  let c : ℤ := (p lastIdx : ℤ) - (simplexTAlpha p : ℤ) * m - 1
  Fin.lastCases
    (if j = lastIdx.castSucc then 1 else 0)
    (fun r ↦ if r = lastIdx then
      (Fin.lastCases (-1) (fun l ↦ if l = lastIdx then c else m) j)
      else if j = r.castSucc then 1 else 0)
    i

private lemma ubVal_mul_ubInv {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    Matrix.of (ubValFn hd p) * Matrix.of (ubInvFn hd p) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (ubLastIdx hd))]
    refine Fin.lastCases ?_ (fun s ↦ ?_) j
    · have hsum0 : ∑ l ∈ Finset.univ.erase (ubLastIdx hd),
          ubValFn hd p (Fin.last d) l.castSucc *
            ubInvFn hd p l.castSucc (Fin.last d) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hne : l ≠ ubLastIdx hd := (Finset.mem_erase.mp hl).1
        simp [ubValFn, ubInvFn, hne, (Fin.castSucc_ne_last l).symm]
      rw [hsum0, zero_add]
      simp [ubValFn, ubInvFn, (Fin.castSucc_ne_last _).symm]
    · by_cases hs : s = ubLastIdx hd
      · subst hs
        have hsum0 : ∑ l ∈ Finset.univ.erase (ubLastIdx hd),
            ubValFn hd p (Fin.last d) l.castSucc *
              ubInvFn hd p l.castSucc (ubLastIdx hd).castSucc = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hne : l ≠ ubLastIdx hd := (Finset.mem_erase.mp hl).1
          simp [ubValFn, ubInvFn, hne, hne.symm, Fin.castSucc_inj]
        rw [hsum0, zero_add]
        simp [ubValFn, ubInvFn, (Fin.castSucc_ne_last _).symm]
      · have hsum_s : ∑ l ∈ Finset.univ.erase (ubLastIdx hd),
            ubValFn hd p (Fin.last d) l.castSucc *
              ubInvFn hd p l.castSucc s.castSucc = (simplexTK hd p : ℤ) + 1 := by
          rw [Finset.sum_eq_single s]
          · simp [ubValFn, ubInvFn, hs]
          · intro l hl_mem hls
            have hne : l ≠ ubLastIdx hd := (Finset.mem_erase.mp hl_mem).1
            simp [ubValFn, ubInvFn, hne, Ne.symm hls, Fin.castSucc_inj]
          · intro hmem
            exact False.elim (hmem (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
        rw [hsum_s]
        simp [ubValFn, ubInvFn, hs, (Fin.castSucc_ne_last s).symm]
  · by_cases hr : r = ubLastIdx hd
    · subst hr
      have hsum0 : ∑ l : Fin d,
          ubValFn hd p (ubLastIdx hd).castSucc l.castSucc * ubInvFn hd p l.castSucc j = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          simp [ubValFn, Fin.castSucc_ne_last l]
      rw [hsum0, zero_add]
      simp [ubValFn, ubInvFn, eq_comm]
    · have hsum_r : ∑ l : Fin d,
          ubValFn hd p r.castSucc l.castSucc * ubInvFn hd p l.castSucc j =
            ubInvFn hd p r.castSucc j := by
        rw [Finset.sum_eq_single r]
        · simp [ubValFn, hr]
        · intro l _ hlr
          simp [ubValFn, hr, hlr, Fin.castSucc_inj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ r))
      rw [hsum_r]
      simp [ubValFn, ubInvFn, hr, eq_comm]

private lemma ubInv_mul_ubVal {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    Matrix.of (ubInvFn hd p) * Matrix.of (ubValFn hd p) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · have hsum : ∑ l : Fin d,
        ubInvFn hd p (Fin.last d) l.castSucc * ubValFn hd p l.castSucc j =
          ubValFn hd p (ubLastIdx hd).castSucc j := by
      rw [Finset.sum_eq_single (ubLastIdx hd)]
      · simp [ubInvFn]
      · intro l _ hl
        simp [ubInvFn, hl, Fin.castSucc_inj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum]
    simp [ubInvFn, ubValFn, (Fin.castSucc_ne_last _).symm, eq_comm]
  · by_cases hr : r = ubLastIdx hd
    · subst hr
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (ubLastIdx hd))]
      refine Fin.lastCases ?_ (fun s ↦ ?_) j
      · have hsum0 : ∑ l ∈ Finset.univ.erase (ubLastIdx hd),
            ubInvFn hd p (ubLastIdx hd).castSucc l.castSucc *
              ubValFn hd p l.castSucc (Fin.last d) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hne : l ≠ ubLastIdx hd := (Finset.mem_erase.mp hl).1
          simp [ubValFn, hne, (Fin.castSucc_ne_last l).symm]
        rw [hsum0, zero_add]
        simp [ubInvFn, ubValFn]
      · by_cases hs : s = ubLastIdx hd
        · subst hs
          have hsum0 : ∑ l ∈ Finset.univ.erase (ubLastIdx hd),
              ubInvFn hd p (ubLastIdx hd).castSucc l.castSucc *
                ubValFn hd p l.castSucc (ubLastIdx hd).castSucc = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hne : l ≠ ubLastIdx hd := (Finset.mem_erase.mp hl).1
            simp [ubValFn, hne, hne.symm, Fin.castSucc_inj]
          rw [hsum0, zero_add]
          simp [ubInvFn, ubValFn]
        · have hsum_s : ∑ l ∈ Finset.univ.erase (ubLastIdx hd),
              ubInvFn hd p (ubLastIdx hd).castSucc l.castSucc *
                ubValFn hd p l.castSucc s.castSucc = (simplexTK hd p : ℤ) + 1 := by
            rw [Finset.sum_eq_single s]
            · simp [ubInvFn, ubValFn, hs]
            · intro l _ hls
              by_cases hl : l = ubLastIdx hd
              · simp [hl, ubValFn]
              · simp [ubValFn, hl, Ne.symm hls, Fin.castSucc_inj]
            · intro hmem
              exact False.elim (hmem (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
          rw [hsum_s]
          simp [ubInvFn, ubValFn, hs, Ne.symm hs]
    · have hsum_r : ∑ l : Fin d,
          ubInvFn hd p r.castSucc l.castSucc * ubValFn hd p l.castSucc j =
            ubValFn hd p r.castSucc j := by
        rw [Finset.sum_eq_single r]
        · simp [ubInvFn, hr]
        · intro l _ hlr
          simp [ubInvFn, hr, hlr, Fin.castSucc_inj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ r))
      rw [hsum_r]
      simp [ubInvFn, ubValFn, hr, eq_comm]

/-- The explicit unimodular matrix in $\mathrm{GL}(d + 1, \mathbb{Z})$ realizing both
$\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) \le k + 3$ and
$\mathrm{ls}_\square(T_{p_1 \dots p_d}) \le k + 2$. -/
def upperBoundMatrix {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ where
  val := Matrix.of (ubValFn hd p)
  inv := Matrix.of (ubInvFn hd p)
  val_inv := ubVal_mul_ubInv hd p
  inv_val := ubInv_mul_ubVal hd p

/-- Entry-by-entry characterization of `Papers.arxiv_2209_00712.upperBoundMatrix`. -/
theorem upperBoundMatrix_apply {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) (i j : Fin (d + 1)) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i j =
      Fin.lastCases
        (Fin.lastCases
          ((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
            (simplexTAlpha p : ℤ) * ((simplexTK hd p : ℤ) + 1) - 1)
          (fun l ↦ if l = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -1
            else (simplexTK hd p : ℤ) + 1)
          j)
        (fun r ↦ if r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then
            (if j = Fin.last d then 1 else 0)
          else if j = r.castSucc then 1 else 0)
        i := by
  change ubValFn hd p i j = _
  rfl

/-- Entries of rows $r < d - 1$ of `Papers.arxiv_2209_00712.upperBoundMatrix`. -/
theorem upperBoundMatrix_apply_castSucc_of_ne {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    {r : Fin d} (hr : r ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) (j : Fin (d + 1)) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r.castSucc j =
      if j = r.castSucc then 1 else 0 := by
  change ubValFn hd p r.castSucc j = _
  simp [ubValFn, ubLastIdx, hr]

/-- Entries of row $d - 1$ of `Papers.arxiv_2209_00712.upperBoundMatrix`. -/
theorem upperBoundMatrix_apply_lastIdx {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (j : Fin (d + 1)) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
        (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc j =
      if j = Fin.last d then 1 else 0 := by
  change ubValFn hd p (ubLastIdx hd).castSucc j = _
  simp [ubValFn]

/-- Entries of the last row of `Papers.arxiv_2209_00712.upperBoundMatrix` at columns
$l < d - 1$. -/
theorem upperBoundMatrix_apply_last_castSucc_of_ne {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    {l : Fin d} (hl : l ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (Fin.last d) l.castSucc =
      (simplexTK hd p : ℤ) + 1 := by
  change ubValFn hd p (Fin.last d) l.castSucc = _
  simp [ubValFn, ubLastIdx, hl]

/-- Entry `(Fin.last d, (⟨d - 1, _⟩ : Fin d).castSucc)` of
`Papers.arxiv_2209_00712.upperBoundMatrix`. -/
theorem upperBoundMatrix_apply_last_lastIdx {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
        (Fin.last d) (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = -1 := by
  change ubValFn hd p (Fin.last d) (ubLastIdx hd).castSucc = _
  simp [ubValFn]

/-- Entry `(Fin.last d, Fin.last d)` of `Papers.arxiv_2209_00712.upperBoundMatrix`. -/
theorem upperBoundMatrix_apply_last_last {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (Fin.last d) (Fin.last d) =
      (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
        (simplexTAlpha p : ℤ) * ((simplexTK hd p : ℤ) + 1) - 1 := by
  change ubValFn hd p (Fin.last d) (Fin.last d) = _
  simp [ubValFn, ubLastIdx]

end MatrixDef

section ArithmeticBounds

/-- Under $p_d \ge 2$ and $p_d \ge \alpha^2 - \alpha$, we have $\alpha \le k + 2$. -/
theorem simplexTAlpha_le_simplexTK_add_two {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    simplexTAlpha p ≤ simplexTK hd p + 2 := by
  let α : ℕ := simplexTAlpha p
  change α ≤ simplexTK hd p + 2
  by_cases hα : α < 2
  · omega
  · have hα2 : 2 ≤ α := by omega
    have hmul : (α - 2) * (α + 1) ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2 := by
      have hmulZ : ((α - 2 : ℤ) * ((α : ℤ) + 1)) ≤
          ((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) - 2) := by
        have hsq : ((α ^ 2 - α : ℕ) : ℤ) = (α : ℤ) ^ 2 - (α : ℤ) := by
          exact_mod_cast natCast_alpha_sq_sub p
        have halpZ : (α : ℤ) ^ 2 - (α : ℤ) ≤ (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) := by
          have : (α ^ 2 - α : ℕ) ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := halpha
          have := (Nat.cast_le (α := ℤ)).mpr this
          linarith
        nlinarith
      zify [hα2, hpd]
      exact hmulZ
    have hdiv : α - 2 ≤ simplexTK hd p := by
      rw [simplexTK_def]
      calc α - 2 = ((α - 2) * (α + 1)) / (α + 1) := (Nat.mul_div_left (α - 2) (by omega)).symm
        _ ≤ (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2) / (α + 1) := Nat.div_le_div_right hmul
    omega

/-- Under $p_d \ge 2$ and $p_d \ge \alpha^2 - \alpha$, we have $\alpha(k + 1) \le p_d$. -/
theorem alpha_mul_succ_simplexTK_le {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    simplexTAlpha p * (simplexTK hd p + 1) ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  by_contra hlt
  push Not at hlt
  have hlow := simplexTK_mul_add_two_le hd hpd
  let α : ℕ := simplexTAlpha p
  let k : ℕ := simplexTK hd p
  have hka : k + 2 < α := by
    have : k * α + k + 2 < α * k + α := by
      calc k * α + k + 2 = k * (α + 1) + 2 := by ring
        _ ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := hlow
        _ < α * (k + 1) := hlt
        _ = α * k + α := by ring
    nlinarith
  have hα2 : 2 ≤ α := by omega
  have hk2 : k + 1 ≤ α - 2 := by omega
  have hsq : α ^ 2 - α ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := halpha
  have hle_sub : α * (α - 2) ≤ α ^ 2 - α := by
    zify [hα2, (show α ≤ α ^ 2 by rw [sq]; exact Nat.le_mul_self _)]
    nlinarith
  have hcontrad : p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ < p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
    calc p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ < α * (k + 1) := hlt
      _ ≤ α * (α - 2) := Nat.mul_le_mul_left α hk2
      _ ≤ α ^ 2 - α := hle_sub
      _ ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := hsq
  exact Nat.lt_irrefl _ hcontrad

/-- Upper floor bound $p_d - \alpha(k + 1) \le k + 2$ in $\mathbb{Z}$ under $p_d \ge 2$. -/
theorem pd_sub_alpha_mul_succ_le {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
        (simplexTAlpha p : ℤ) * ((simplexTK hd p : ℤ) + 1) ≤
      (simplexTK hd p : ℤ) + 2 := by
  have hlt : ((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℕ) : ℤ) <
      (((simplexTK hd p + 1) * (simplexTAlpha p + 1) + 2 : ℕ) : ℤ) :=
    Int.ofNat_lt.mpr (lt_simplexTK_succ_mul_add_two hd hpd)
  push_cast at hlt
  linarith

end ArithmeticBounds

section UpperBounds

private lemma matrix_mulVec_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (j₀ i : ι) : (A *ᵥ Pi.single j₀ (1 : ℤ)) i = A i j₀ := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma ubMatrix_mulVec_single_of_ne {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    {l : Fin d} (hl : l ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
        Pi.single l.castSucc (1 : ℤ) =
      Pi.single l.castSucc 1 + ((simplexTK hd p : ℤ) + 1) • Pi.single (Fin.last d) 1 := by
  ext i
  rw [matrix_mulVec_single_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [upperBoundMatrix_apply_last_castSucc_of_ne hd p hl,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last l).symm, Pi.single_eq_same]
    ring
  · by_cases hr : r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    · subst hr
      simp only [upperBoundMatrix_apply_lastIdx, Fin.castSucc_ne_last, ↓reduceIte,
        Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hl.symm),
        Pi.single_eq_of_ne (Fin.castSucc_ne_last _), mul_zero, zero_add]
    · by_cases hrl : r = l
      · subst hrl
        simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr, ↓reduceIte,
          Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_ne_last r), mul_zero, add_zero]
      · simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr,
          Fin.castSucc_inj.ne.mpr (Ne.symm hrl), ↓reduceIte,
          Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hrl),
          Pi.single_eq_of_ne (Fin.castSucc_ne_last r), mul_zero, add_zero]

private lemma ubMatrix_mulVec_single_lastIdx {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
        Pi.single (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc (1 : ℤ) =
      -Pi.single (Fin.last d) (1 : ℤ) := by
  ext i
  rw [matrix_mulVec_single_one, Pi.neg_apply]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [upperBoundMatrix_apply_last_lastIdx, Pi.single_eq_same]
  · by_cases hr : r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    · subst hr
      simp only [upperBoundMatrix_apply_lastIdx, Fin.castSucc_ne_last, ↓reduceIte,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last _), neg_zero]
    · simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr,
        Fin.castSucc_inj.ne.mpr (Ne.symm hr), ↓reduceIte,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last r), neg_zero]

private lemma ubMatrix_mulVec_single_last {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
        Pi.single (Fin.last d) (1 : ℤ) =
      Pi.single (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc 1 +
        ((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
          (simplexTAlpha p : ℤ) * ((simplexTK hd p : ℤ) + 1) - 1) •
            Pi.single (Fin.last d) (1 : ℤ) := by
  ext i
  rw [matrix_mulVec_single_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [upperBoundMatrix_apply_last_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm,
      Pi.single_eq_same]
    ring
  · by_cases hr : r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    · subst hr
      simp only [upperBoundMatrix_apply_lastIdx, ↓reduceIte, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last _), mul_zero, add_zero]
    · simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr, (Fin.castSucc_ne_last r).symm,
        ↓reduceIte, Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hr),
        Pi.single_eq_of_ne (Fin.castSucc_ne_last r), mul_zero, add_zero]

private lemma sum_erase_last_natCast {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    ∑ l ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, (p l : ℤ) =
      (simplexTAlpha p : ℤ) := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hZ : (simplexTAlpha p : ℤ) + (p lastIdx : ℤ) = ∑ l : Fin d, (p l : ℤ) := by
    exact_mod_cast simplexTAlpha_add_last hd p
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin d)) (fun l ↦ (p l : ℤ))
    (Finset.mem_univ lastIdx)] at hZ
  linarith

private lemma sum_castSucc_last_row {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    ∑ l : Fin d,
        (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (Fin.last d) l.castSucc *
          (p l : ℤ) =
      (simplexTAlpha p : ℤ) * ((simplexTK hd p : ℤ) + 1) -
        (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastIdx)]
  have hlast : (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
      (Fin.last d) lastIdx.castSucc = -1 := upperBoundMatrix_apply_last_lastIdx hd p
  have hrest : ∑ l ∈ Finset.univ.erase lastIdx,
      (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
        (Fin.last d) l.castSucc * (p l : ℤ) =
      (∑ l ∈ Finset.univ.erase lastIdx, (p l : ℤ)) * ((simplexTK hd p : ℤ) + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : l ≠ lastIdx := (Finset.mem_erase.mp hl).1
    rw [upperBoundMatrix_apply_last_castSucc_of_ne hd p hne, mul_comm]
  rw [hrest, sum_erase_last_natCast hd p, hlast]
  ring

private lemma ubMatrix_mulVec_apex {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ simplexTApexInt p =
      Fin.snoc (fun i : Fin d ↦
        if i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then 1 else (p i : ℤ)) (-1) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp_rw [simplexTApexInt_castSucc, simplexTApexInt_last, mul_one]
    rw [sum_castSucc_last_row hd p, upperBoundMatrix_apply_last_last hd p, Fin.snoc_last]
    ring
  · by_cases hr : r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    · subst hr
      have h0 : ∑ l : Fin d,
          (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
            (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc l.castSucc *
            simplexTApexInt p l.castSucc = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          simp only [upperBoundMatrix_apply_lastIdx, Fin.castSucc_ne_last l, ↓reduceIte, zero_mul]
      rw [h0, zero_add, upperBoundMatrix_apply_lastIdx, simplexTApexInt_last, Fin.snoc_castSucc]
      simp
    · have hsum_r : ∑ l : Fin d,
          (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r.castSucc l.castSucc *
            simplexTApexInt p l.castSucc = (p r : ℤ) := by
        rw [Finset.sum_eq_single r]
        · simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr, ↓reduceIte, one_mul,
            simplexTApexInt_castSucc]
        · intro l _ hlr
          simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr, Fin.castSucc_inj.ne.mpr hlr,
            ↓reduceIte, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ r))
      rw [hsum_r]
      simp only [upperBoundMatrix_apply_castSucc_of_ne hd p hr, (Fin.castSucc_ne_last r).symm,
        ↓reduceIte, zero_mul, add_zero, Fin.snoc_castSucc]
      simp [hr]

private lemma pi_single_add_smul_last_bounds {d : ℕ} {j₀ : Fin (d + 1)}
    (hj₀ : j₀ ≠ Fin.last d) {c k : ℤ} (hk0 : 0 ≤ k) (hc0 : 0 ≤ c) (hc_le : c ≤ k + 2) :
    let w : Fin (d + 1) → ℤ := Pi.single j₀ 1 + c • Pi.single (Fin.last d) 1
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ k + 2) ∧ ∑ i, w i ≤ k + 3 := by
  intro w
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · by_cases hil : i = Fin.last d
    · subst hil; simpa [w, Pi.single_eq_of_ne hj₀.symm] using hc0
    · by_cases hij : i = j₀
      · subst hij; simp [w, Pi.single_eq_of_ne hil]
      · simp [w, Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hij]
  · by_cases hil : i = Fin.last d
    · subst hil; simpa [w, Pi.single_eq_of_ne hj₀.symm] using hc_le
    · by_cases hij : i = j₀
      · subst hij; simp [w, Pi.single_eq_of_ne hil]; omega
      · simp [w, Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hij]; omega
  · simp only [w, Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    linarith

private lemma ubImage_vert_bounds {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    {z : Fin (d + 1) → ℤ} (hz : z ∈ simplexTVertexInt p) :
    let w : Fin (d + 1) → ℤ :=
      (upperBoundMatrix hd p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z +
        Pi.single (Fin.last d) 1
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ (simplexTK hd p : ℤ) + 2) ∧
      ∑ i, w i ≤ (simplexTK hd p : ℤ) + 3 := by
  intro w
  let k : ℕ := simplexTK hd p
  have hα_le : simplexTAlpha p ≤ k + 2 := simplexTAlpha_le_simplexTK_add_two hd hpd halpha
  have hmul_le : simplexTAlpha p * (k + 1) ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
    alpha_mul_succ_simplexTK_le hd hpd halpha
  have hpd_le : (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
      (simplexTAlpha p : ℤ) * ((k : ℤ) + 1) ≤ (k : ℤ) + 2 :=
    pd_sub_alpha_mul_succ_le hd hpd
  rw [mem_simplexTVertexInt_iff] at hz
  rcases hz with rfl | ⟨j, rfl⟩
  · let v : Fin d → ℤ := fun r ↦
      if r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then 1 else (p r : ℤ)
    have hw_eq : w = Fin.snoc v 0 := by
      dsimp only [w]
      rw [ubMatrix_mulVec_apex]
      ext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [v]
      · simp [v]
    rw [hw_eq]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp
      · rw [Fin.snoc_castSucc]
        by_cases hr : r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;> simp [v, hr]
    · refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp; omega
      · rw [Fin.snoc_castSucc]
        by_cases hr : r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
        · simp [v, hr]; omega
        · have hr_lt : r.val + 1 < d := by
            have := r.isLt
            have : r.val ≠ d - 1 := fun h ↦ hr (Fin.ext h)
            omega
          have hpr_le : p r ≤ k + 2 := (apply_le_simplexTAlpha p hr_lt).trans hα_le
          simp only [v, hr, ↓reduceIte]
          exact_mod_cast hpr_le
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
      simp_rw [Fin.snoc_castSucc]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)]
      have hlast_val : v ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 1 := by simp [v]
      have hrest : ∑ r ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, v r =
          (simplexTAlpha p : ℤ) := by
        calc ∑ r ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, v r
            = ∑ r ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, (p r : ℤ) :=
              Finset.sum_congr rfl fun r hr ↦ by simp [v, (Finset.mem_erase.mp hr).1]
          _ = (simplexTAlpha p : ℤ) := sum_erase_last_natCast hd p
      rw [hlast_val, hrest]
      have hαZ : (simplexTAlpha p : ℤ) ≤ (k : ℤ) + 2 := by exact_mod_cast hα_le
      linarith
  · cases j using Fin.lastCases with
    | last =>
      have hw_eq : w = Pi.single (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc 1 +
          ((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
            (simplexTAlpha p : ℤ) * ((k : ℤ) + 1)) • Pi.single (Fin.last d) 1 := by
        dsimp only [w]
        rw [ubMatrix_mulVec_single_last]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> ring
      rw [hw_eq]
      have hrem_nn : 0 ≤ (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) -
          (simplexTAlpha p : ℤ) * ((k : ℤ) + 1) := by
        have : (simplexTAlpha p : ℤ) * ((k : ℤ) + 1) ≤
            (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) := by exact_mod_cast hmul_le
        linarith
      exact pi_single_add_smul_last_bounds (Fin.castSucc_ne_last _) (Int.natCast_nonneg k)
        hrem_nn hpd_le
    | cast l =>
      by_cases hl : l = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
      · subst hl
        have hw_eq : w = 0 := by
          dsimp only [w]
          rw [ubMatrix_mulVec_single_lastIdx, neg_add_cancel]
        rw [hw_eq]
        simp; omega
      · have hw_eq : w = Pi.single l.castSucc (1 : ℤ) +
            ((k : ℤ) + 2) • Pi.single (Fin.last d) (1 : ℤ) := by
          dsimp only [w]
          rw [ubMatrix_mulVec_single_of_ne hd p hl]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> ring
        rw [hw_eq]
        exact pi_single_add_smul_last_bounds (Fin.castSucc_ne_last l) (Int.natCast_nonneg k)
          (by omega) le_rfl

private lemma ubImage_subset_bounds {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ simplexT p) :
    let y := matrixAffineEquiv (upperBoundMatrix hd p) (Pi.single (Fin.last d) (1 : ℤ)) x
    (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ ((simplexTK hd p + 2 : ℕ) : ℝ)) ∧
      ∑ i, y i ≤ ((simplexTK hd p + 3 : ℕ) : ℝ) := by
  let f := matrixAffineEquiv (upperBoundMatrix hd p) (Pi.single (Fin.last d) (1 : ℤ))
  let k : ℕ := simplexTK hd p
  let S : Set (Fin (d + 1) → ℝ) :=
    {y | (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ ((k + 2 : ℕ) : ℝ)) ∧
      ∑ i, y i ≤ ((k + 3 : ℕ) : ℝ)}
  have hS_conv : Convex ℝ S := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)),
      fun i ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * y₁ i + b * y₂ i ≤ a * ((k + 2 : ℕ) : ℝ) + b * ((k + 2 : ℕ) : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.1 i) ha)
              (mul_le_mul_of_nonneg_left (hy₂.2.1 i) hb)
        _ = ((k + 2 : ℕ) : ℝ) := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      calc a * ∑ i, y₁ i + b * ∑ i, y₂ i ≤
            a * ((k + 3 : ℕ) : ℝ) + b * ((k + 3 : ℕ) : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁.2.2 ha)
              (mul_le_mul_of_nonneg_left hy₂.2.2 hb)
        _ = ((k + 3 : ℕ) : ℝ) := by rw [← add_mul, hab, one_mul]
  have hmem_conv : f x ∈ convexHull ℝ ((f.toAffineMap ∘ intCast) ''
      (simplexTVertexInt p : Set (Fin (d + 1) → ℤ))) := by
    rw [Set.image_comp, ← f.toAffineMap.image_convexHull, ← simplexT_def]
    exact ⟨x, hx, rfl⟩
  refine convexHull_min ?_ hS_conv hmem_conv
  rintro _ ⟨z, hz, rfl⟩
  change f (intCast z) ∈ S
  rw [matrixAffineEquiv_intCast]
  have hw := ubImage_vert_bounds hd hpd halpha hz
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [intCast_apply]
    exact_mod_cast hw.1 i
  · simp only [intCast_apply]
    exact_mod_cast hw.2.1 i
  · simp only [intCast_apply]
    exact_mod_cast hw.2.2

/-- Under $d \ge 1$, $p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$, the explicit unimodular map
associated with `Papers.arxiv_2209_00712.upperBoundMatrix` sends $T_{p_1 \dots p_d}$ into
$(k + 3) \Delta$. -/
theorem upperBoundMatrix_simplexT_subset_smul_coordinateSimplex {d : ℕ} (hd : 1 ≤ d)
    {p : Fin d → ℕ} (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    matrixAffineEquiv (upperBoundMatrix hd p) (Pi.single (Fin.last d) (1 : ℤ)) '' simplexT p ⊆
      ((simplexTK hd p + 3 : ℕ) : ℝ) • TauCeti.coordinateSimplex (Fin (d + 1)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_smul_coordinateSimplex_iff (Nat.cast_nonneg _)]
  have hb := ubImage_subset_bounds hd hpd halpha x hx
  exact ⟨hb.1, hb.2.2⟩

/-- Under $d \ge 1$, $p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$, the explicit unimodular map
associated with `Papers.arxiv_2209_00712.upperBoundMatrix` sends $T_{p_1 \dots p_d}$ into
$[0, k + 2]^{d+1}$. -/
theorem upperBoundMatrix_simplexT_subset_smul_unitCube {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    matrixAffineEquiv (upperBoundMatrix hd p) (Pi.single (Fin.last d) (1 : ℤ)) '' simplexT p ⊆
      ((simplexTK hd p + 2 : ℕ) : ℝ) • Set.Icc (0 : Fin (d + 1) → ℝ) 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_smul_unitCube_iff (Nat.cast_nonneg _)]
  have hb := ubImage_subset_bounds hd hpd halpha x hx
  exact fun i ↦ ⟨hb.1 i, hb.2.1 i⟩

/-- The explicit upper-bound matrix yields $l_1(A T_{p_1 \dots p_d}) \le k + 3$. -/
theorem l1Size_upperBoundMatrix_simplexT_le {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    l1Size (matrixAffineEquiv (upperBoundMatrix hd p) 0 '' simplexT p) ≤
      ((simplexTK hd p + 3 : ℕ) : ℝ) := by
  let f := matrixAffineEquiv (upperBoundMatrix hd p) (Pi.single (Fin.last d) (1 : ℤ))
  have himg : f '' simplexT p =
      intCast (Pi.single (Fin.last d) (1 : ℤ)) +ᵥ
        (matrixAffineEquiv (upperBoundMatrix hd p) 0 '' simplexT p) := by
    ext y
    simp only [f, Set.mem_image, Set.mem_vadd_set, matrixAffineEquiv_apply, intCast_zero,
      add_zero, vadd_eq_add]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, by rw [← h]; abel⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rw [← h]; abel⟩⟩
  have hl1 : l1Size (f '' simplexT p) ≤ ((simplexTK hd p + 3 : ℕ) : ℝ) :=
    l1Size_le_of_subset_smul_coordinateSimplex ((simplexT_nonempty p).image f)
      (Nat.cast_nonneg _) (upperBoundMatrix_simplexT_subset_smul_coordinateSimplex hd hpd halpha)
  have hbdd := ((simplexT_isLatticePolytope p).image_affineEquiv
    (isUnimodularAffineEquiv_matrixAffineEquiv (upperBoundMatrix hd p) 0)).isBounded
  rwa [himg, l1Size_vadd _ hbdd] at hl1

/-- Upper bound for the simplex lattice size of $T_{p_1 \dots p_d}$: whenever $d \ge 1$,
$p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$, we have
$\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) \le \lfloor (p_d - 2)/(\alpha + 1) \rfloor + 3$. -/
theorem latticeSizeSimplex_simplexT_le {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    latticeSizeSimplex (simplexT p) ≤ simplexTK hd p + 3 :=
  latticeSizeSimplex_le_of_l1Size (simplexT_isLatticePolytope p) (simplexT_nonempty p)
    (isUnimodularAffineEquiv_matrixAffineEquiv (upperBoundMatrix hd p) 0)
    (l1Size_upperBoundMatrix_simplexT_le hd hpd halpha)

/-- Upper bound for the unit-cube lattice size of $T_{p_1 \dots p_d}$: whenever $d \ge 1$,
$p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$, we have
$\mathrm{ls}_\square(T_{p_1 \dots p_d}) \le \lfloor (p_d - 2)/(\alpha + 1) \rfloor + 2$. -/
theorem latticeSizeCube_simplexT_le {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    latticeSizeCube (simplexT p) ≤ simplexTK hd p + 2 :=
  latticeSizeCube_le (isUnimodularAffineEquiv_matrixAffineEquiv _ _)
    (upperBoundMatrix_simplexT_subset_smul_unitCube hd hpd halpha)

end UpperBounds

end Papers.arxiv_2209_00712
