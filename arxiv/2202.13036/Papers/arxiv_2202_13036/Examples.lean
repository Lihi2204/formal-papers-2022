module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Hehui Wang, "New error bounds
   for the extended vertical LCP", arXiv:2202.13036, https://arxiv.org/abs/2202.13036. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_13036.ErrorBounds
public import Papers.arxiv_2202_13036.Rearrangements

/-!
# Numerical Examples and Error-Bound Comparisons

Formalization of the concrete $2 \times 2$ block-matrix examples from Sections 2 and 4 of Wu and
Wang (`arXiv:2202.13036`), together with the general comparison inequality
`rearrangementErrorConst A ≤ convexErrorConst A`:

1. **General row-rearrangement vs. convex-simplex domination**:
   every row-rearranged two-block convex combination `(1 - D) A'_j + D A'_l` (`j < l`) is a
   row-simplex convex combination `diagConvexComb A d`, so
   `rearrangementErrorConst A ≤ convexErrorConst A` whenever `HasRowWProperty A` and `2 ≤ |κ|`
   (`rearrangementErrorConst_le_convexErrorConst`).
2. **Example 4.1 (`example41A`)**: three $2 \times 2$ matrices with identical second rows;
   `HasRowWProperty example41A`, `convexErrorConst example41A = 1`,
   `rearrangementErrorConst example41A = 1`, and `Nat.card (rowRearrangementSet example41A) = 6`.
3. **Example 2.1 / Example 4.2 (`example21A`)**: three $2 \times 2$ matrices requiring row
   rearrangements; `HasRowWProperty example21A`, `convexErrorConst example21A = 3`,
   `rearrangementErrorConst example21A = 3`, failure of strict row diagonal dominance
   (`not_isStrictlyRowDiagDominant_example21A`), and `(supScaledOffDiag example21A).perronRoot > 1`
   (`one_lt_perronRoot_supScaledOffDiag_example21A`), showing Theorems 3.2 and 3.3 do not apply.
4. **Example 4.3 (`example43A`)**: four $2 \times 2$ matrices; `HasRowWProperty example43A`,
   `convexErrorConst example43A = 4`, `rearrangementErrorConst example43A = 4`, failure of strict
   row diagonal dominance (`not_isStrictlyRowDiagDominant_example43A`), and
   `(supScaledOffDiag example43A).perronRoot > 1`
   (`one_lt_perronRoot_supScaledOffDiag_example43A`).

## Main declarations

- `Papers.arxiv_2202_13036.rearrangementErrorConst_le_convexErrorConst`: general upper bound
  `rearrangementErrorConst A ≤ convexErrorConst A` under `HasRowWProperty A`.
- `Papers.arxiv_2202_13036.example41A`, `Papers.arxiv_2202_13036.hasRowWProperty_example41A`,
  `Papers.arxiv_2202_13036.convexErrorConst_example41A`,
  `Papers.arxiv_2202_13036.rearrangementErrorConst_example41A`,
  `Papers.arxiv_2202_13036.card_rowRearrangementSet_example41A`: Example 4.1.
- `Papers.arxiv_2202_13036.example21A`, `Papers.arxiv_2202_13036.hasRowWProperty_example21A`,
  `Papers.arxiv_2202_13036.convexErrorConst_example21A`,
  `Papers.arxiv_2202_13036.rearrangementErrorConst_example21A`,
  `Papers.arxiv_2202_13036.not_isStrictlyRowDiagDominant_example21A`,
  `Papers.arxiv_2202_13036.one_lt_perronRoot_supScaledOffDiag_example21A`: Example 2.1 and
  Example 4.2.
- `Papers.arxiv_2202_13036.example43A`, `Papers.arxiv_2202_13036.hasRowWProperty_example43A`,
  `Papers.arxiv_2202_13036.convexErrorConst_example43A`,
  `Papers.arxiv_2202_13036.rearrangementErrorConst_example43A`,
  `Papers.arxiv_2202_13036.not_isStrictlyRowDiagDominant_example43A`,
  `Papers.arxiv_2202_13036.one_lt_perronRoot_supScaledOffDiag_example43A`: Example 4.3.

## Source correspondence

- `main.tex`, Section 2: Example 2.1 (lines 330–537); Section 4:
  Example 4.1 (lines 1165–1199), Example 4.2 (lines 1205–1245), and Example 4.3 (lines
  1246–1298).
-/

public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2202_13036

/-! ### 1. General bound `rearrangementErrorConst A ≤ convexErrorConst A` -/

section GeneralComparison

/-- Every row-rearranged two-block convex combination `(1 - diag(w)) A'_j + diag(w) A'_l` (`j < l`)
with `w ∈ [0, 1]^ι` equals `diagConvexComb A d` for a weight family `d ∈ RowSimplex κ ι`. -/
theorem exists_rowSimplex_eq_rearrangement_comb {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) (σ : RowRearrangementPerm κ ι)
    {j l : κ} (hjl : j < l) {w : ι → ℝ} (hw : w ∈ Set.Icc (0 : ι → ℝ) 1) :
    ∃ d ∈ RowSimplex κ ι,
      (1 - diagonal w) * applyRowRearrangement A σ j + diagonal w * applyRowRearrangement A σ l =
        diagConvexComb A d := by
  classical
  have hne : ∀ i : ι, σ i j ≠ σ i l := fun i ↦ (σ i).injective.ne hjl.ne
  let d : κ → ι → ℝ := fun m i ↦
    if m = σ i j then 1 - w i else if m = σ i l then w i else 0
  have hd : d ∈ RowSimplex κ ι := by
    refine ⟨fun m i ↦ ?_, fun i ↦ ?_⟩
    · have h0i : 0 ≤ w i := hw.1 i
      have h1i : w i ≤ 1 := hw.2 i
      dsimp only [d]
      split_ifs <;> linarith
    · rw [Finset.sum_eq_add (σ i j) (σ i l) (hne i)]
      · simp [d, (hne i).symm]
      · intro m _ hne_ab
        simp [d, hne_ab.1, hne_ab.2]
      · intro hj_not; exact absurd (Finset.mem_univ (σ i j)) hj_not
      · intro hl_not; exact absurd (Finset.mem_univ (σ i l)) hl_not
  refine ⟨d, hd, ?_⟩
  ext i c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, applyRowRearrangement_apply, diagConvexComb_apply]
  have hsum_i : ∀ (α : ℝ) (f : ι → ℝ),
      (∑ m : ι, (if i = m then α else 0) * f m) = α * f i := by
    intro α f
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [Ne.symm hmi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsub_i : ∀ (α : ℝ) (f : ι → ℝ),
      (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then α else 0)) * f m) =
        (1 - α) * f i := by
    intro α f
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [Ne.symm hmi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsub_i, hsum_i, Finset.sum_eq_add (σ i j) (σ i l) (hne i)]
  · simp [d, (hne i).symm]
  · intro m _ hne_ab
    simp [d, hne_ab.1, hne_ab.2]
  · intro hj_not; exact absurd (Finset.mem_univ (σ i j)) hj_not
  · intro hl_not; exact absurd (Finset.mem_univ (σ i l)) hl_not

/-- Under `HasRowWProperty A` and `∃ j l : κ, j < l`, the classical row-rearrangement constant is
always bounded above by `convexErrorConst A`: `rearrangementErrorConst A ≤ convexErrorConst A`. -/
theorem rearrangementErrorConst_le_convexErrorConst {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [LinearOrder κ] (hκ : ∃ j l : κ, j < l) [Fintype ι] [DecidableEq ι]
    {A : κ → Matrix ι ι ℝ} (hW : HasRowWProperty A) :
    rearrangementErrorConst A ≤ convexErrorConst A := by
  rw [rearrangementErrorConst_def]
  obtain ⟨j₀, l₀, hjl₀⟩ := hκ
  have hne : {r : ℝ | ∃ (A' : κ → Matrix ι ι ℝ) (_ : A' ∈ rowRearrangementSet A)
      (j l : κ) (_ : j < l) (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
      r = (((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹).linftyOpNorm}.Nonempty :=
    ⟨(((1 - diagonal (0 : ι → ℝ)) * A j₀ + diagonal (0 : ι → ℝ) * A l₀)⁻¹).linftyOpNorm,
      A, ⟨fun _ ↦ 1, rfl⟩, j₀, l₀, hjl₀, 0, ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨A', ⟨σ, rfl⟩, j, l, hjl, w, hw, rfl⟩
  obtain ⟨d, hd, hcomb⟩ := exists_rowSimplex_eq_rearrangement_comb A σ hjl hw
  rw [hcomb]
  exact le_convexErrorConst hW hd

end GeneralComparison

/-! ### 2. Planar $2 \times 2$ inverse-norm helper, `Fin 2` norm helper, and Perron lower bound -/

section PlanarHelpers

private lemma norm_finTwo_eq_max (x y : ℝ) : ‖(![x, y] : Fin 2 → ℝ)‖ = max |x| |y| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg x))]
    intro i
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 1

private lemma twoByTwo_template_isUnit_and_linftyOpNorm_inv_le {u v w C : ℝ}
    (hu : 1 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hrow0 : 1 + v ≤ C * (u + v * w)) (hrow1 : w + u ≤ C * (u + v * w)) :
    IsUnit (Matrix.of ![![u, v], ![-w, 1]]) ∧
      (Matrix.of ![![u, v], ![-w, 1]])⁻¹.linftyOpNorm ≤ C := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![u, v], ![-w, 1]]
  have hdet_eq : M.det = u + v * w := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet_pos : 0 < M.det := by
    rw [hdet_eq]
    nlinarith
  have hunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  refine ⟨hunit, ?_⟩
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    (u + v * w)⁻¹ • Matrix.of ![![1, -v], ![w, u]]
  have hMinv_eq : M⁻¹ = Minv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hdet_pos.ne']
    · simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hdet_pos.ne']
      ring
  rw [hMinv_eq, Matrix.linftyOpNorm_def]
  rw [← Real.coe_toNNReal C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal C hC]
  have hden_pos : 0 < u + v * w := by nlinarith
  fin_cases i
  · dsimp only
    have hrow0_eq : ∑ j : Fin 2, (‖Minv ⟨0, by decide⟩ j‖₊ : ℝ) =
        |u + v * w|⁻¹ + |u + v * w|⁻¹ * |v| := by
      simp [Fin.sum_univ_two, coe_nnNorm, Real.norm_eq_abs, Minv]
    rw [hrow0_eq, abs_of_pos hden_pos, abs_of_nonneg hv, ← mul_one_add, inv_mul_le_iff₀ hden_pos]
    nlinarith
  · dsimp only
    have hrow1_eq : ∑ j : Fin 2, (‖Minv ⟨1, by decide⟩ j‖₊ : ℝ) =
        |u + v * w|⁻¹ * |w| + |u + v * w|⁻¹ * |u| := by
      simp [Fin.sum_univ_two, coe_nnNorm, Real.norm_eq_abs, Minv]
    rw [hrow1_eq, abs_of_pos hden_pos, abs_of_nonneg hw, abs_of_nonneg (by linarith),
      ← mul_add, inv_mul_le_iff₀ hden_pos]
    nlinarith

private lemma one_lt_perronRoot_antiDiag_finTwo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 < a * b) :
    1 < (Matrix.of ![![(0 : ℝ), a], ![b, 0]]).perronRoot := by
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, a], ![b, 0]]
  have hM2 : M ^ 2 = (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hM_even : ∀ k : ℕ, M ^ (2 * k) = ((a * b) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, ih, hM2, smul_mul_smul_comm,
        Matrix.mul_one, pow_succ]
  have hrow_ge : ∀ k : ℕ, (a * b) ^ k ≤ ‖(M.map Complex.ofReal) ^ (2 * k)‖ := by
    intro k
    have hpow_map : (M.map Complex.ofReal) ^ (2 * k) = (M ^ (2 * k)).map Complex.ofReal := by
      clear hM_even
      induction (2 * k) with
      | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, ihm]
        ext i j
        simp [Matrix.mul_apply]
    rw [hpow_map, hM_even k, Matrix.linfty_opNorm_def]
    have hle_sup : (∑ j : Fin 2, ‖((((a * b) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        Complex.ofReal) 0 j‖₊) ≤
        Finset.univ.sup fun i : Fin 2 ↦
          ∑ j : Fin 2, ‖((((a * b) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
            Complex.ofReal) i j‖₊ :=
      Finset.le_sup (f := fun i : Fin 2 ↦
        ∑ j : Fin 2, ‖((((a * b) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
          Complex.ofReal) i j‖₊) (Finset.mem_univ (0 : Fin 2))
    have hrow0 : ((∑ j : Fin 2, ‖((((a * b) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        Complex.ofReal) 0 j‖₊ : ℝ≥0) : ℝ) = (a * b) ^ k := by
      simp [Fin.sum_univ_two, abs_of_nonneg ha, abs_of_nonneg hb]
    exact hrow0.symm.trans_le (NNReal.coe_le_coe.mpr hle_sup)
  have hsqrt_le : Real.sqrt (a * b) ≤ M.perronRoot := by
    rw [Matrix.perronRoot_eq_gelfandRadius]
    have htend_even : Filter.Tendsto
        (fun k : ℕ ↦ ‖(M.map Complex.ofReal) ^ (2 * (k + 1))‖ ^ ((2 * (k + 1) : ℝ)⁻¹))
        Filter.atTop (nhds (gelfandRadius (M.map Complex.ofReal))) := by
      have hsub : Filter.Tendsto (fun k : ℕ ↦ 2 * (k + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
      have hcomp := (tendsto_gelfandRadius (M.map Complex.ofReal)).comp hsub
      simpa [Function.comp_def, Nat.cast_mul, Nat.cast_add] using hcomp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_even ?_
    filter_upwards with k
    have hk_pos : (0 : ℝ) < (2 * (k + 1) : ℝ) := by positivity
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    calc
      Real.sqrt (a * b) = (a * b) ^ ((2 : ℝ)⁻¹) := by
            rw [Real.sqrt_eq_rpow, one_div]
      _ = ((a * b) ^ (k + 1 : ℝ)) ^ ((2 * (k + 1) : ℝ)⁻¹) := by
            rw [← Real.rpow_mul hab_nn]
            congr 1
            field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
      _ = (((a * b) ^ (k + 1) : ℝ)) ^ ((2 * (k + 1) : ℝ)⁻¹) := by
            norm_cast
      _ ≤ ‖(M.map Complex.ofReal) ^ (2 * (k + 1))‖ ^ ((2 * (k + 1) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg hab_nn _) (hrow_ge (k + 1)) (inv_nonneg.mpr hk_pos.le)
  have hsqrt_gt : 1 < Real.sqrt (a * b) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hab
  exact hsqrt_gt.trans_le hsqrt_le

end PlanarHelpers

/-! ### 3. Example 4.1 -/

section Example41

/-- Block matrix family $\mathbf{A} = (A_0, A_1, A_2)$ from Example 4.1 of `arXiv:2202.13036`. -/
def example41A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 1], ![-1, 1]],
    Matrix.of ![![2, 1], ![-1, 1]],
    Matrix.of ![![1, 3], ![-1, 1]]]

private lemma diagConvexComb_example41A_eq (d : Fin 3 → Fin 2 → ℝ)
    (hd : d ∈ RowSimplex (Fin 3) (Fin 2)) :
    diagConvexComb example41A d =
      Matrix.of ![![1 + d 1 0, 1 + 2 * d 2 0], ![-1, 1]] := by
  have hs0 : d 0 0 + d 1 0 + d 2 0 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hd.2 0
  have hs1 : d 0 1 + d 1 1 + d 2 1 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hd.2 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagConvexComb_apply, Fin.sum_univ_three, example41A] <;> linarith

/-- `example41A` has the row `W`-property. -/
theorem hasRowWProperty_example41A : HasRowWProperty example41A := by
  rw [hasRowWProperty_iff_forall_rowSimplex_isUnit]
  intro d hd
  rw [diagConvexComb_example41A_eq d hd]
  have h10 : 0 ≤ d 1 0 := hd.1 1 0
  have h20 : 0 ≤ d 2 0 := hd.1 2 0
  exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + d 1 0) (v := 1 + 2 * d 2 0)
    (w := 1) (C := 1) (by linarith) (by linarith) zero_le_one zero_le_one
    (by nlinarith) (by nlinarith)).1

/-- **Example 4.1**: `convexErrorConst example41A = 1`. -/
theorem convexErrorConst_example41A : convexErrorConst example41A = 1 := by
  apply le_antisymm
  · rw [convexErrorConst_def]
    refine csSup_le (nonempty_rowSimplex.image _) ?_
    rintro r ⟨d, hd, rfl⟩
    dsimp only
    rw [diagConvexComb_example41A_eq d hd]
    have h10 : 0 ≤ d 1 0 := hd.1 1 0
    have h20 : 0 ≤ d 2 0 := hd.1 2 0
    exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + d 1 0) (v := 1 + 2 * d 2 0)
      (w := 1) (C := 1) (by linarith) (by linarith) zero_le_one zero_le_one
      (by nlinarith) (by nlinarith)).2
  · let d₀ : Fin 3 → Fin 2 → ℝ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0]
    have hd₀ : d₀ ∈ RowSimplex (Fin 3) (Fin 2) := by
      refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j <;> simp [d₀]
      · simp [d₀, Fin.sum_univ_three]
    have hnorm : (diagConvexComb example41A d₀)⁻¹.linftyOpNorm = 1 := by
      rw [diagConvexComb_example41A_eq d₀ hd₀]
      have hle : (Matrix.of ![![1 + d₀ 1 0, 1 + 2 * d₀ 2 0], ![-1, 1]])⁻¹.linftyOpNorm ≤ 1 :=
        (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + d₀ 1 0) (v := 1 + 2 * d₀ 2 0)
          (w := 1) (C := 1) (by simp [d₀]) (by simp [d₀]) zero_le_one zero_le_one
          (by simp [d₀]) (by simp [d₀])).2
      have hge : 1 ≤ (Matrix.of ![![1 + d₀ 1 0, 1 + 2 * d₀ 2 0], ![-1, 1]])⁻¹.linftyOpNorm := by
        let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 + d₀ 1 0, 1 + 2 * d₀ 2 0], ![-1, 1]]
        have hvec := norm_mulVec_le_linftyOpNorm M⁻¹ ![1, -1]
        have hMv : M *ᵥ ![1, 0] = ![1, -1] := by
          ext i
          fin_cases i <;> simp [M, d₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hdet : IsUnit M.det := by
          rw [Matrix.det_fin_two]
          norm_num [M, d₀]
        have hMinv : M⁻¹ *ᵥ ![1, -1] = ![1, 0] := by
          rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
        rw [hMinv, norm_finTwo_eq_max, norm_finTwo_eq_max] at hvec
        norm_num at hvec
        exact hvec
      exact le_antisymm hle hge
    exact hnorm ▸ le_convexErrorConst hasRowWProperty_example41A hd₀

/-- **Example 4.1**: `rearrangementErrorConst example41A = 1 = convexErrorConst example41A`. -/
theorem rearrangementErrorConst_example41A : rearrangementErrorConst example41A = 1 := by
  apply le_antisymm
  · exact (rearrangementErrorConst_le_convexErrorConst ⟨0, 1, zero_lt_one⟩
      hasRowWProperty_example41A).trans_eq convexErrorConst_example41A
  · rw [rearrangementErrorConst_def]
    have hbdd : BddAbove {r : ℝ | ∃ (A' : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
        (_ : A' ∈ rowRearrangementSet example41A) (j l : Fin 3) (_ : j < l)
        (d : Fin 2 → ℝ) (_ : d ∈ Set.Icc (0 : Fin 2 → ℝ) 1),
        r = (((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹).linftyOpNorm} := by
      refine ⟨1, ?_⟩
      rintro r ⟨A', ⟨σ, rfl⟩, j, l, hjl, w, hw, rfl⟩
      obtain ⟨d, hd, hcomb⟩ := exists_rowSimplex_eq_rearrangement_comb example41A σ hjl hw
      rw [hcomb]
      exact (le_convexErrorConst hasRowWProperty_example41A hd).trans_eq convexErrorConst_example41A
    have hcomb0 : (1 - diagonal (0 : Fin 2 → ℝ)) * example41A 0 +
        diagonal (0 : Fin 2 → ℝ) * example41A 1 =
        diagConvexComb example41A ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [example41A, diagConvexComb_apply, Fin.sum_univ_three]
    have hval1 : (((1 - diagonal (0 : Fin 2 → ℝ)) * example41A 0 +
        diagonal (0 : Fin 2 → ℝ) * example41A 1)⁻¹).linftyOpNorm = 1 := by
      rw [hcomb0, diagConvexComb_example41A_eq _ ⟨fun j i ↦ by fin_cases j <;> simp,
        fun i ↦ by simp [Fin.sum_univ_three]⟩]
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![1 + (![fun _ : Fin 2 ↦ (1 : ℝ), fun _ ↦ 0, fun _ ↦ 0] 1 0),
          1 + 2 * (![fun _ : Fin 2 ↦ (1 : ℝ), fun _ ↦ 0, fun _ ↦ 0] 2 0)], ![-1, 1]]
      have hle : M⁻¹.linftyOpNorm ≤ 1 :=
        (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + 0) (v := 1 + 2 * 0)
          (w := 1) (C := 1) (by norm_num) (by norm_num) zero_le_one zero_le_one
          (by norm_num) (by norm_num)).2
      have hge : 1 ≤ M⁻¹.linftyOpNorm := by
        have hvec := norm_mulVec_le_linftyOpNorm M⁻¹ ![1, -1]
        have hMv : M *ᵥ ![1, 0] = ![1, -1] := by
          ext i
          fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hdet : IsUnit M.det := by
          rw [Matrix.det_fin_two]
          norm_num [M]
        have hMinv : M⁻¹ *ᵥ ![1, -1] = ![1, 0] := by
          rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
        rw [hMinv, norm_finTwo_eq_max, norm_finTwo_eq_max] at hvec
        norm_num at hvec
        exact hvec
      exact le_antisymm hle hge
    exact hval1 ▸ le_csSup hbdd ⟨example41A, ⟨fun _ ↦ 1, rfl⟩, 0, 1, zero_lt_one, 0,
      ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩

/-- **Example 4.1**: `Nat.card (rowRearrangementSet example41A) = 6` (since all three blocks share
second row `[-1, 1]` while their first rows are pairwise distinct). -/
theorem card_rowRearrangementSet_example41A :
    Nat.card (rowRearrangementSet example41A) = 6 := by
  let φ : Equiv.Perm (Fin 3) → (Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :=
    fun τ ↦ applyRowRearrangement example41A ![τ, 1]
  have hrange : Set.range φ = rowRearrangementSet example41A := by
    ext B
    simp only [Set.mem_range, mem_rowRearrangementSet_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨![τ, 1], rfl⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨σ 0, ?_⟩
      have hrow1 : ∀ (k : Fin 3) (c : Fin 2), example41A k 1 c = if c = 0 then -1 else 1 := by
        intro k c
        fin_cases k <;> fin_cases c <;> simp [example41A]
      ext j i c
      fin_cases i <;> simp [φ, applyRowRearrangement_apply, hrow1]
  have hinj : Function.Injective φ := by
    intro τ₁ τ₂ h
    ext j
    have h0 : applyRowRearrangement example41A ![τ₁, 1] j 0 0 =
        applyRowRearrangement example41A ![τ₂, 1] j 0 0 :=
      congrFun (congrFun (congrFun h j) 0) 0
    have h1 : applyRowRearrangement example41A ![τ₁, 1] j 0 1 =
        applyRowRearrangement example41A ![τ₂, 1] j 0 1 :=
      congrFun (congrFun (congrFun h j) 0) 1
    simp only [applyRowRearrangement_apply, Matrix.cons_val_zero] at h0 h1
    generalize hm₁ : τ₁ j = m₁ at h0 h1 ⊢
    generalize hm₂ : τ₂ j = m₂ at h0 h1 ⊢
    fin_cases m₁ <;> fin_cases m₂ <;> simp_all [example41A]
  rw [← hrange, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  decide

end Example41

/-! ### 4. Example 2.1 and Example 4.2 -/

section Example21And42

/-- Block matrix family $\mathbf{A} = (A_0, A_1, A_2)$ from Example 2.1 / Example 4.2 of
`arXiv:2202.13036`. -/
def example21A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 1], ![-1, 1]],
    Matrix.of ![![1, 0], ![-2, 1]],
    Matrix.of ![![2, 1], ![0, 1]]]

private lemma diagConvexComb_example21A_eq (d : Fin 3 → Fin 2 → ℝ)
    (hd : d ∈ RowSimplex (Fin 3) (Fin 2)) :
    diagConvexComb example21A d =
      Matrix.of ![![1 + d 2 0, d 0 0 + d 2 0], ![-(d 0 1 + 2 * d 1 1), 1]] := by
  have hs0 : d 0 0 + d 1 0 + d 2 0 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hd.2 0
  have hs1 : d 0 1 + d 1 1 + d 2 1 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hd.2 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagConvexComb_apply, Fin.sum_univ_three, example21A] <;> linarith

/-- **Example 4.2** (row $\mathcal{W}$-property): `example21A` has the row `W`-property. -/
theorem hasRowWProperty_example21A : HasRowWProperty example21A := by
  rw [hasRowWProperty_iff_forall_rowSimplex_isUnit]
  intro d hd
  rw [diagConvexComb_example21A_eq d hd]
  have h00 : 0 ≤ d 0 0 := hd.1 0 0
  have h10 : 0 ≤ d 1 0 := hd.1 1 0
  have h20 : 0 ≤ d 2 0 := hd.1 2 0
  have h01 : 0 ≤ d 0 1 := hd.1 0 1
  have h11 : 0 ≤ d 1 1 := hd.1 1 1
  have h21 : 0 ≤ d 2 1 := hd.1 2 1
  have hs0 : d 0 0 + d 1 0 + d 2 0 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hd.2 0
  have hs1 : d 0 1 + d 1 1 + d 2 1 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hd.2 1
  exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + d 2 0) (v := d 0 0 + d 2 0)
    (w := d 0 1 + 2 * d 1 1) (C := 3) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by nlinarith) (by nlinarith)).1

/-- **Example 4.2** (convex error-bound constant): `convexErrorConst example21A = 3`. -/
theorem convexErrorConst_example21A : convexErrorConst example21A = 3 := by
  apply le_antisymm
  · rw [convexErrorConst_def]
    refine csSup_le (nonempty_rowSimplex.image _) ?_
    rintro r ⟨d, hd, rfl⟩
    dsimp only
    rw [diagConvexComb_example21A_eq d hd]
    have h00 : 0 ≤ d 0 0 := hd.1 0 0
    have h10 : 0 ≤ d 1 0 := hd.1 1 0
    have h20 : 0 ≤ d 2 0 := hd.1 2 0
    have h01 : 0 ≤ d 0 1 := hd.1 0 1
    have h11 : 0 ≤ d 1 1 := hd.1 1 1
    have h21 : 0 ≤ d 2 1 := hd.1 2 1
    have hs0 : d 0 0 + d 1 0 + d 2 0 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hd.2 0
    have hs1 : d 0 1 + d 1 1 + d 2 1 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hd.2 1
    exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + d 2 0) (v := d 0 0 + d 2 0)
      (w := d 0 1 + 2 * d 1 1) (C := 3) (by linarith) (by linarith) (by linarith) (by norm_num)
      (by nlinarith) (by nlinarith)).2
  · let d₁ : Fin 3 → Fin 2 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0]
    have hd₁ : d₁ ∈ RowSimplex (Fin 3) (Fin 2) := by
      refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j <;> simp [d₁]
      · simp [d₁, Fin.sum_univ_three]
    have hnorm : (diagConvexComb example21A d₁)⁻¹.linftyOpNorm = 3 := by
      have hcomb : diagConvexComb example21A d₁ = example21A 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [example21A, d₁, diagConvexComb_apply, Fin.sum_univ_three]
      rw [hcomb]
      have hle : (example21A 1)⁻¹.linftyOpNorm ≤ 3 := by
        rw [← hcomb]
        exact (le_convexErrorConst hasRowWProperty_example21A hd₁).trans (by
          rw [convexErrorConst_def]
          refine csSup_le (nonempty_rowSimplex.image _) ?_
          rintro r ⟨d, hd, rfl⟩
          dsimp only
          rw [diagConvexComb_example21A_eq d hd]
          have h00 : 0 ≤ d 0 0 := hd.1 0 0
          have h10 : 0 ≤ d 1 0 := hd.1 1 0
          have h20 : 0 ≤ d 2 0 := hd.1 2 0
          have h01 : 0 ≤ d 0 1 := hd.1 0 1
          have h11 : 0 ≤ d 1 1 := hd.1 1 1
          have h21 : 0 ≤ d 2 1 := hd.1 2 1
          have hs0 : d 0 0 + d 1 0 + d 2 0 = 1 := by
            simpa [Fin.sum_univ_three, add_assoc] using hd.2 0
          have hs1 : d 0 1 + d 1 1 + d 2 1 = 1 := by
            simpa [Fin.sum_univ_three, add_assoc] using hd.2 1
          exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1 + d 2 0)
            (v := d 0 0 + d 2 0) (w := d 0 1 + 2 * d 1 1) (C := 3) (by linarith) (by linarith)
            (by linarith) (by norm_num) (by nlinarith) (by nlinarith)).2)
      have hge : 3 ≤ (example21A 1)⁻¹.linftyOpNorm := by
        have hvec := norm_mulVec_le_linftyOpNorm (example21A 1)⁻¹ ![1, 1]
        have hMv : example21A 1 *ᵥ ![1, 3] = ![1, 1] := by
          ext i
          fin_cases i <;>
            simp [example21A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        have hdet : IsUnit (example21A 1).det := by
          rw [Matrix.det_fin_two]
          norm_num [example21A]
        have hMinv : (example21A 1)⁻¹ *ᵥ ![1, 1] = ![1, 3] := by
          rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        rw [hMinv, norm_finTwo_eq_max, norm_finTwo_eq_max] at hvec
        norm_num at hvec
        exact hvec
      exact le_antisymm hle hge
    exact hnorm ▸ le_convexErrorConst hasRowWProperty_example21A hd₁

/-- **Example 2.1 / Example 4.2**: `rearrangementErrorConst example21A = 3`. -/
theorem rearrangementErrorConst_example21A : rearrangementErrorConst example21A = 3 := by
  apply le_antisymm
  · exact (rearrangementErrorConst_le_convexErrorConst ⟨0, 1, zero_lt_one⟩
      hasRowWProperty_example21A).trans_eq convexErrorConst_example21A
  · rw [rearrangementErrorConst_def]
    have hbdd : BddAbove {r : ℝ | ∃ (A' : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
        (_ : A' ∈ rowRearrangementSet example21A) (j l : Fin 3) (_ : j < l)
        (d : Fin 2 → ℝ) (_ : d ∈ Set.Icc (0 : Fin 2 → ℝ) 1),
        r = (((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹).linftyOpNorm} := by
      refine ⟨3, ?_⟩
      rintro r ⟨A', ⟨σ, rfl⟩, j, l, hjl, w, hw, rfl⟩
      obtain ⟨d, hd, hcomb⟩ := exists_rowSimplex_eq_rearrangement_comb example21A σ hjl hw
      rw [hcomb]
      exact (le_convexErrorConst hasRowWProperty_example21A hd).trans_eq convexErrorConst_example21A
    have hcomb1 : (1 - diagonal (1 : Fin 2 → ℝ)) * example21A 0 +
        diagonal (1 : Fin 2 → ℝ) * example21A 1 = example21A 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [example21A]
    have hval3 : (((1 - diagonal (1 : Fin 2 → ℝ)) * example21A 0 +
        diagonal (1 : Fin 2 → ℝ) * example21A 1)⁻¹).linftyOpNorm = 3 := by
      rw [hcomb1]
      have hvec := norm_mulVec_le_linftyOpNorm (example21A 1)⁻¹ ![1, 1]
      have hMv : example21A 1 *ᵥ ![1, 3] = ![1, 1] := by
        ext i
        fin_cases i <;>
          simp [example21A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      have hdet : IsUnit (example21A 1).det := by
        rw [Matrix.det_fin_two]
        norm_num [example21A]
      have hMinv : (example21A 1)⁻¹ *ᵥ ![1, 1] = ![1, 3] := by
        rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [hMinv, norm_finTwo_eq_max, norm_finTwo_eq_max] at hvec
      norm_num at hvec
      have hle3 : (example21A 1)⁻¹.linftyOpNorm ≤ 3 := by
        have hcomb_d1 : example21A 1 =
            diagConvexComb example21A ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [example21A, diagConvexComb_apply, Fin.sum_univ_three]
        rw [hcomb_d1]
        exact (le_convexErrorConst hasRowWProperty_example21A
          ⟨fun j i ↦ by fin_cases j <;> simp, fun i ↦ by simp [Fin.sum_univ_three]⟩).trans_eq
          convexErrorConst_example21A
      exact le_antisymm hle3 hvec
    exact hval3 ▸ le_csSup hbdd ⟨example21A, ⟨fun _ ↦ 1, rfl⟩, 0, 1, zero_lt_one, 1,
      ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩, rfl⟩

/-- **Example 4.2** (non-applicability of Theorem 3.3): `example21A 0` is not strictly row
diagonally dominant. -/
theorem not_isStrictlyRowDiagDominant_example21A :
    ¬ (example21A 0).IsStrictlyRowDiagDominant := by
  intro hdom
  have h0 := hdom 0
  simp [example21A, Matrix.offDiagRowSum_def, Fin.sum_univ_two] at h0

/-- **Example 4.2** (non-applicability of Theorem 3.2): `supScaledOffDiag example21A` has Perron
root strictly greater than `1` (namely `√2 > 1`). -/
theorem one_lt_perronRoot_supScaledOffDiag_example21A :
    1 < (supScaledOffDiag example21A).perronRoot := by
  have heq : supScaledOffDiag example21A = Matrix.of ![![(0 : ℝ), 1], ![2, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [supScaledOffDiag_apply, example21A, offDiagNegPart_apply_self]
    · simp only [supScaledOffDiag_apply, Matrix.of_apply]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro k _
        fin_cases k <;>
          simp [example21A, offDiagNegPart_apply_ne]; norm_num
      · refine le_trans ?_
          (Finset.le_sup' (f := fun k : Fin 3 ↦
            (example21A k 0 0)⁻¹ * |offDiagNegPart (example21A k) 0 1|) (Finset.mem_univ 0))
        simp [example21A, offDiagNegPart_apply_ne]
    · simp only [supScaledOffDiag_apply, Matrix.of_apply]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro k _
        fin_cases k <;>
          simp [example21A, offDiagNegPart_apply_ne]
      · refine le_trans ?_
          (Finset.le_sup' (f := fun k : Fin 3 ↦
            (example21A k 1 1)⁻¹ * |offDiagNegPart (example21A k) 1 0|) (Finset.mem_univ 1))
        simp [example21A, offDiagNegPart_apply_ne]
    · simp [supScaledOffDiag_apply, example21A, offDiagNegPart_apply_self]
  rw [heq]
  exact one_lt_perronRoot_antiDiag_finTwo zero_le_one (by norm_num) (by norm_num)

end Example21And42

/-! ### 5. Example 4.3 -/

section Example43

/-- Block matrix family $\mathbf{A} = (A_0, A_1, A_2, A_3)$ from Example 4.3 of `arXiv:2202.13036`.
-/
def example43A : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 1], ![-1, 1]],
    Matrix.of ![![1, 0], ![-2, 1]],
    Matrix.of ![![4, 1], ![0, 1]],
    Matrix.of ![![2, 0], ![-3, 1]]]

private lemma diagConvexComb_example43A_eq (d : Fin 4 → Fin 2 → ℝ)
    (hd : d ∈ RowSimplex (Fin 4) (Fin 2)) :
    diagConvexComb example43A d =
      Matrix.of ![![1 + 3 * d 2 0 + d 3 0, d 0 0 + d 2 0],
        ![-(d 0 1 + 2 * d 1 1 + 3 * d 3 1), 1]] := by
  have hs0 : d 0 0 + d 1 0 + d 2 0 + d 3 0 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hd.2 0
  have hs1 : d 0 1 + d 1 1 + d 2 1 + d 3 1 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hd.2 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagConvexComb_apply, Fin.sum_univ_four, example43A] <;> linarith

/-- **Example 4.3** (row $\mathcal{W}$-property): `example43A` has the row `W`-property. -/
theorem hasRowWProperty_example43A : HasRowWProperty example43A := by
  rw [hasRowWProperty_iff_forall_rowSimplex_isUnit]
  intro d hd
  rw [diagConvexComb_example43A_eq d hd]
  have h00 : 0 ≤ d 0 0 := hd.1 0 0
  have h10 : 0 ≤ d 1 0 := hd.1 1 0
  have h20 : 0 ≤ d 2 0 := hd.1 2 0
  have h30 : 0 ≤ d 3 0 := hd.1 3 0
  have h01 : 0 ≤ d 0 1 := hd.1 0 1
  have h11 : 0 ≤ d 1 1 := hd.1 1 1
  have h21 : 0 ≤ d 2 1 := hd.1 2 1
  have h31 : 0 ≤ d 3 1 := hd.1 3 1
  have hs0 : d 0 0 + d 1 0 + d 2 0 + d 3 0 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hd.2 0
  have hs1 : d 0 1 + d 1 1 + d 2 1 + d 3 1 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hd.2 1
  exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le
    (u := 1 + 3 * d 2 0 + d 3 0) (v := d 0 0 + d 2 0)
    (w := d 0 1 + 2 * d 1 1 + 3 * d 3 1) (C := 4)
    (by linarith) (by linarith) (by linarith) (by norm_num)
    (by nlinarith) (by nlinarith)).1

/-- **Example 4.3** (convex error-bound constant): `convexErrorConst example43A = 4`. -/
theorem convexErrorConst_example43A : convexErrorConst example43A = 4 := by
  apply le_antisymm
  · rw [convexErrorConst_def]
    refine csSup_le (nonempty_rowSimplex.image _) ?_
    rintro r ⟨d, hd, rfl⟩
    dsimp only
    rw [diagConvexComb_example43A_eq d hd]
    have h00 : 0 ≤ d 0 0 := hd.1 0 0
    have h10 : 0 ≤ d 1 0 := hd.1 1 0
    have h20 : 0 ≤ d 2 0 := hd.1 2 0
    have h30 : 0 ≤ d 3 0 := hd.1 3 0
    have h01 : 0 ≤ d 0 1 := hd.1 0 1
    have h11 : 0 ≤ d 1 1 := hd.1 1 1
    have h21 : 0 ≤ d 2 1 := hd.1 2 1
    have h31 : 0 ≤ d 3 1 := hd.1 3 1
    have hs0 : d 0 0 + d 1 0 + d 2 0 + d 3 0 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hd.2 0
    have hs1 : d 0 1 + d 1 1 + d 2 1 + d 3 1 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hd.2 1
    exact (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le
      (u := 1 + 3 * d 2 0 + d 3 0) (v := d 0 0 + d 2 0)
      (w := d 0 1 + 2 * d 1 1 + 3 * d 3 1) (C := 4)
      (by linarith) (by linarith) (by linarith) (by norm_num)
      (by nlinarith) (by nlinarith)).2
  · let dStar : Fin 4 → Fin 2 → ℝ :=
      ![fun _ ↦ 0, ![1, 0], fun _ ↦ 0, ![0, 1]]
    have hdStar : dStar ∈ RowSimplex (Fin 4) (Fin 2) := by
      refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j <;> fin_cases i <;> simp [dStar]
      · fin_cases i <;> simp [dStar, Fin.sum_univ_four]
    have hcombStar : diagConvexComb example43A dStar = Matrix.of ![![1, 0], ![-3, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [example43A, dStar, diagConvexComb_apply, Fin.sum_univ_four]
    have hnorm : (diagConvexComb example43A dStar)⁻¹.linftyOpNorm = 4 := by
      rw [hcombStar]
      let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-3, 1]]
      have hle : B⁻¹.linftyOpNorm ≤ 4 :=
        (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1) (v := 0) (w := 3) (C := 4)
          le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      have hge : 4 ≤ B⁻¹.linftyOpNorm := by
        have hvec := norm_mulVec_le_linftyOpNorm B⁻¹ ![1, 1]
        have hMv : B *ᵥ ![1, 4] = ![1, 1] := by
          ext i
          fin_cases i <;>
            simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        have hdet : IsUnit B.det := by
          rw [Matrix.det_fin_two]
          norm_num [B]
        have hMinv : B⁻¹ *ᵥ ![1, 1] = ![1, 4] := by
          rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec]
        rw [hMinv, norm_finTwo_eq_max, norm_finTwo_eq_max] at hvec
        norm_num at hvec
        exact hvec
      exact le_antisymm hle hge
    exact hnorm ▸ le_convexErrorConst hasRowWProperty_example43A hdStar

/-- **Example 4.3**: `rearrangementErrorConst example43A = 4 = convexErrorConst example43A`. -/
theorem rearrangementErrorConst_example43A : rearrangementErrorConst example43A = 4 := by
  apply le_antisymm
  · exact (rearrangementErrorConst_le_convexErrorConst ⟨0, 1, zero_lt_one⟩
      hasRowWProperty_example43A).trans_eq convexErrorConst_example43A
  · rw [rearrangementErrorConst_def]
    have hbdd : BddAbove {r : ℝ | ∃ (A' : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
        (_ : A' ∈ rowRearrangementSet example43A) (j l : Fin 4) (_ : j < l)
        (d : Fin 2 → ℝ) (_ : d ∈ Set.Icc (0 : Fin 2 → ℝ) 1),
        r = (((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹).linftyOpNorm} := by
      refine ⟨4, ?_⟩
      rintro r ⟨A', ⟨σ, rfl⟩, j, l, hjl, w, hw, rfl⟩
      obtain ⟨d, hd, hcomb⟩ := exists_rowSimplex_eq_rearrangement_comb example43A σ hjl hw
      rw [hcomb]
      exact (le_convexErrorConst hasRowWProperty_example43A hd).trans_eq convexErrorConst_example43A
    let wStar : Fin 2 → ℝ := ![0, 1]
    have hwStar : wStar ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun i ↦ by fin_cases i <;> simp [wStar], fun i ↦ by fin_cases i <;> simp [wStar]⟩
    have hcomb13 : (1 - diagonal wStar) * example43A 1 + diagonal wStar * example43A 3 =
        Matrix.of ![![1, 0], ![-3, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [example43A, wStar, Matrix.mul_apply, Fin.sum_univ_two]
    have hval4 : (((1 - diagonal wStar) * example43A 1 +
        diagonal wStar * example43A 3)⁻¹).linftyOpNorm = 4 := by
      rw [hcomb13]
      let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-3, 1]]
      have hle : B⁻¹.linftyOpNorm ≤ 4 :=
        (twoByTwo_template_isUnit_and_linftyOpNorm_inv_le (u := 1) (v := 0) (w := 3) (C := 4)
          le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      have hge : 4 ≤ B⁻¹.linftyOpNorm := by
        have hvec := norm_mulVec_le_linftyOpNorm B⁻¹ ![1, 1]
        have hMv : B *ᵥ ![1, 4] = ![1, 1] := by
          ext i
          fin_cases i <;>
            simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        have hdet : IsUnit B.det := by
          rw [Matrix.det_fin_two]
          norm_num [B]
        have hMinv : B⁻¹ *ᵥ ![1, 1] = ![1, 4] := by
          rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec]
        rw [hMinv, norm_finTwo_eq_max, norm_finTwo_eq_max] at hvec
        norm_num at hvec
        exact hvec
      exact le_antisymm hle hge
    exact hval4 ▸ le_csSup hbdd ⟨example43A, ⟨fun _ ↦ 1, rfl⟩, 1, 3, by decide, wStar, hwStar, rfl⟩

/-- **Example 4.3** (non-applicability of Theorem 3.3): `example43A 0` is not strictly row
diagonally dominant. -/
theorem not_isStrictlyRowDiagDominant_example43A :
    ¬ (example43A 0).IsStrictlyRowDiagDominant := by
  intro hdom
  have h0 := hdom 0
  simp [example43A, Matrix.offDiagRowSum_def, Fin.sum_univ_two] at h0

/-- **Example 4.3** (non-applicability of Theorem 3.2): `supScaledOffDiag example43A` has Perron
root strictly greater than `1` (namely `√3 > 1`). -/
theorem one_lt_perronRoot_supScaledOffDiag_example43A :
    1 < (supScaledOffDiag example43A).perronRoot := by
  have heq : supScaledOffDiag example43A = Matrix.of ![![(0 : ℝ), 1], ![3, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [supScaledOffDiag_apply, example43A, offDiagNegPart_apply_self]
    · simp only [supScaledOffDiag_apply, Matrix.of_apply]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro k _
        fin_cases k <;>
          simp [example43A, offDiagNegPart_apply_ne]; norm_num
      · refine le_trans ?_
          (Finset.le_sup' (f := fun k : Fin 4 ↦
            (example43A k 0 0)⁻¹ * |offDiagNegPart (example43A k) 0 1|) (Finset.mem_univ 0))
        simp [example43A, offDiagNegPart_apply_ne]
    · simp only [supScaledOffDiag_apply, Matrix.of_apply]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro k _
        fin_cases k <;>
          simp [example43A, offDiagNegPart_apply_ne]; norm_num
      · refine le_trans ?_
          (Finset.le_sup' (f := fun k : Fin 4 ↦
            (example43A k 1 1)⁻¹ * |offDiagNegPart (example43A k) 1 0|) (Finset.mem_univ 3))
        simp [example43A, offDiagNegPart_apply_ne]
    · simp [supScaledOffDiag_apply, example43A, offDiagNegPart_apply_self]
  rw [heq]
  exact one_lt_perronRoot_antiDiag_finTwo zero_le_one (by norm_num) (by norm_num)

end Example43

end Papers.arxiv_2202_13036
