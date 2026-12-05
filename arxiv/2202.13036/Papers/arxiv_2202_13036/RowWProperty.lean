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

public import Papers.arxiv_2202_13036.Defs

/-!
# Minimum Linearization, Convex Ratio Bounds, and Row $\mathcal{W}$-Property Equivalences

Formalization of Lemmas 3.1–3.5, Remark 3.1, Eq. (3.4), and solution uniqueness from Section 3 of
Wu and Wang (`arXiv:2202.13036`):

1. **Difference of finite minima as a convex combination (Lemma 3.1, Eq. (3.1))**: for any finite
   families `a b : κ → ℝ`, there exists `lam : κ → ℝ` in `[0, 1]` with `∑ j, lam j = 1` such that
   `min_j a_j - min_j b_j = ∑ j, lam_j (a_j - b_j)` (`exists_convex_comb_sub_inf`).
2. **Convex combination ratio inequalities (Lemma 3.2, Eq. (3.3))**: weighted ratio bound
   `(∑ j, t_j b_j) / (∑ j, t_j a_j) ≤ max_j (|b_j| / a_j)` (`sum_mul_div_sum_mul_le_sup`),
   reciprocal specialization (`inv_sum_mul_le_sup_inv`), and sub-convex bound
   `∑ j, t_j b_j ≤ max_j |b_j|` for `∑ j, t_j ≤ 1` (`sum_mul_le_sup_abs_of_sum_le_one`).
3. **Row $\mathcal{W}$-property characterizations (Lemmas 3.3, 3.4, Remark 3.1, Lemma 3.5)**:
   - Sznajder–Gowda characterization via arbitrary nonnegative diagonal weights with strictly
     positive row sum (`hasRowWProperty_iff_forall_nonneg_diag_det_ne_zero`, Lemma 3.3).
   - Simplex-normalized characterization via `d ∈ RowSimplex κ ι`
     (`hasRowWProperty_iff_forall_rowSimplex_isUnit`, Lemma 3.4) and its two-block specialization
     (`hasRowWProperty_finTwo_iff`, Remark 3.1).
   - Tail-reduction equivalence for `(A₀, A₁, …, A_k)` vs `(A₀, ∑_{j≥1} D_j A_j)`
     (`hasRowWProperty_option_iff_forall_tail`, Lemma 3.5).
4. **Residual linearization and uniqueness (Eq. (3.4))**: representation
   `evlcpResidual A q x - evlcpResidual A q xStar = diagConvexComb A d *ᵥ (x - xStar)` for some
   `d ∈ RowSimplex κ ι` (`evlcpResidual_sub_eq_diagConvexComb`) and uniqueness of `EVLCP(A, q)`
   solutions under `HasRowWProperty A` (`eq_of_isEVLCPSolution_of_hasRowWProperty`).

## Main declarations

- `Papers.arxiv_2202_13036.exists_convex_comb_sub_inf`: Lemma 3.1 (`\label{eq:31}`).
- `Papers.arxiv_2202_13036.sum_mul_div_sum_mul_le_sup`,
  `Papers.arxiv_2202_13036.inv_sum_mul_le_sup_inv`,
  `Papers.arxiv_2202_13036.sum_mul_le_sup_abs_of_sum_le_one`: Lemma 3.2 (`\label{eq:33}`) and
  sub-convex corollary.
- `Papers.arxiv_2202_13036.hasRowWProperty_iff_forall_nonneg_diag_det_ne_zero`: Lemma 3.3.
- `Papers.arxiv_2202_13036.hasRowWProperty_iff_forall_rowSimplex_isUnit`,
  `Papers.arxiv_2202_13036.hasRowWProperty_finTwo_iff`: Lemma 3.4 and Remark 3.1.
- `Papers.arxiv_2202_13036.evlcpResidual_sub_eq_diagConvexComb`,
  `Papers.arxiv_2202_13036.eq_of_isEVLCPSolution_of_hasRowWProperty`: Eq. (3.4) and uniqueness of
  EVLCP solutions under the row $\mathcal{W}$-property.
- `Papers.arxiv_2202_13036.hasRowWProperty_option_iff_forall_tail`: Lemma 3.5.

## Source correspondence

- `main.tex`, Section 1 (lines 218–220) and Section 3:
  Lemma 3.1 (`\label{eq:31}`, lines 549–556), Lemma 3.2 (`\label{eq:33}`, lines 611–642),
  Lemma 3.3 (lines 647–655), Lemma 3.4 and Remark 3.1 (lines 661–696), Eq. (3.4) (lines
  701–713), and Lemma 3.5 (lines 1021–1084).
-/

public section

open Matrix

namespace Papers.arxiv_2202_13036

/-! ### 1. Minimum difference linearization (Lemma 3.1) -/

section MinLinearization

private lemma exists_convex_comb_sub_min_two (a₁ a₂ b₁ b₂ : ℝ) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      min a₁ a₂ - min b₁ b₂ = (1 - t) * (a₁ - b₁) + t * (a₂ - b₂) := by
  by_cases h1 : a₁ ≤ a₂ ∧ b₁ ≤ b₂
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [min_eq_left h1.1, min_eq_left h1.2]
    ring
  · by_cases h2 : a₂ ≤ a₁ ∧ b₂ ≤ b₁
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [min_eq_right h2.1, min_eq_right h2.2]
      ring
    · have hdenom_ne : (a₂ - b₂) - (a₁ - b₁) ≠ 0 := by
        intro heq
        have hdiff : a₁ - a₂ = b₁ - b₂ := by linarith
        rcases le_total a₁ a₂ with ha | ha
        · exact h1 ⟨ha, by linarith⟩
        · exact h2 ⟨ha, by linarith⟩
      let t : ℝ := (min a₁ a₂ - min b₁ b₂ - (a₁ - b₁)) / ((a₂ - b₂) - (a₁ - b₁))
      have ht_eq : (1 - t) * (a₁ - b₁) + t * (a₂ - b₂) = min a₁ a₂ - min b₁ b₂ := by
        dsimp only [t]
        field_simp [hdenom_ne]
        ring
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        rcases le_total a₁ a₂ with ha | ha
        · have hb : b₂ < b₁ := by
            by_contra hle
            exact h1 ⟨ha, not_lt.mp hle⟩
          have hpos : 0 < (a₂ - b₂) - (a₁ - b₁) := by linarith
          dsimp only [t]
          rw [min_eq_left ha, min_eq_right hb.le]
          refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
        · have hb : b₁ < b₂ := by
            by_contra hle
            exact h2 ⟨ha, not_lt.mp hle⟩
          have hden_pos : 0 < -((a₂ - b₂) - (a₁ - b₁)) := by linarith
          dsimp only [t]
          rw [min_eq_right ha, min_eq_left hb.le, ← neg_div_neg_eq]
          have hnum : 0 ≤ -(a₂ - b₁ - (a₁ - b₁)) := by linarith
          refine ⟨div_nonneg hnum hden_pos.le, (div_le_one hden_pos).mpr (by linarith)⟩
      exact ⟨t, ht_mem, ht_eq.symm⟩

private lemma exists_convex_comb_sub_finset_inf {κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (a b : κ → ℝ) :
    ∃ lam : κ → ℝ, (∀ j, lam j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j ∈ s, lam j = 1) ∧
      s.inf' hs a - s.inf' hs b = ∑ j ∈ s, lam j * (a j - b j) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    refine ⟨fun j ↦ if j = x then 1 else 0, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs <;> simp
    · simp
    · simp
  | cons x s hx hs ih =>
    obtain ⟨lam', hlam'_mem, hlam'_sum, hlam'_eq⟩ := ih
    rw [Finset.inf'_cons (H := hs) (hb := hx), Finset.inf'_cons (H := hs) (hb := hx)]
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      exists_convex_comb_sub_min_two (a x) (s.inf' hs a) (b x) (s.inf' hs b)
    refine ⟨fun j ↦ if j = x then 1 - t else t * lam' j, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hj
      · exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
      · exact ⟨mul_nonneg ht_mem.1 (hlam'_mem j).1,
          by nlinarith [ht_mem.1, ht_mem.2, (hlam'_mem j).1, (hlam'_mem j).2]⟩
    · rw [Finset.sum_cons]
      simp only [↓reduceIte]
      have htail : ∑ j ∈ s, (if j = x then 1 - t else t * lam' j) = ∑ j ∈ s, t * lam' j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [ne_of_mem_of_not_mem hj hx]
      rw [htail, ← Finset.mul_sum, hlam'_sum, mul_one]
      ring
    · rw [Finset.sum_cons]
      simp only [↓reduceIte]
      have htail : ∑ j ∈ s, (if j = x then 1 - t else t * lam' j) * (a j - b j) =
          ∑ j ∈ s, t * (lam' j * (a j - b j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [ne_of_mem_of_not_mem hj hx]
        ring
      rw [htail, ← Finset.mul_sum, ← hlam'_eq]
      exact ht_eq

/-- **Lemma 3.1** (`\label{eq:31}`): for any two finite families `a b : κ → ℝ` indexed by a
nonempty finite type `κ`, there exist convex-combination weights `lam : κ → ℝ` in `[0, 1]` summing
to `1` such that `min_j a_j - min_j b_j = ∑ j, lam j * (a j - b j)`. -/
theorem exists_convex_comb_sub_inf {κ : Type*} [Fintype κ] [Nonempty κ] (a b : κ → ℝ) :
    ∃ lam : κ → ℝ, (∀ j : κ, lam j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j : κ, lam j = 1) ∧
      (Finset.univ.inf' Finset.univ_nonempty a - Finset.univ.inf' Finset.univ_nonempty b =
        ∑ j : κ, lam j * (a j - b j)) :=
  exists_convex_comb_sub_finset_inf Finset.univ Finset.univ_nonempty a b

end MinLinearization

/-! ### 2. Convex ratio inequalities (Lemma 3.2) -/

section ConvexRatio

/-- **Lemma 3.2** (`\label{eq:33}`): if `a j > 0`, `t j ∈ [0, 1]`, and `∑ j, t j = 1`, then
`(∑ j, t j * b j) / (∑ j, t j * a j) ≤ max_j (|b j| / a j)`. -/
theorem sum_mul_div_sum_mul_le_sup {κ : Type*} [Fintype κ] [Nonempty κ]
    {a b t : κ → ℝ} (ha : ∀ j : κ, 0 < a j) (ht_nonneg : ∀ j : κ, 0 ≤ t j)
    (ht_sum : ∑ j : κ, t j = 1) :
    (∑ j : κ, t j * b j) / (∑ j : κ, t j * a j) ≤
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ |b j| / a j := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ |b j| / a j
  have hden_pos : 0 < ∑ j : κ, t j * a j := by
    have hsum_pos : 0 < ∑ j : κ, t j := by linarith
    obtain ⟨j, _, htj_pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ ht_nonneg j)).mp hsum_pos
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (ht_nonneg j) (ha j).le)
      ⟨j, Finset.mem_univ j, mul_pos htj_pos (ha j)⟩
  rw [div_le_iff₀ hden_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_le : |b j| / a j ≤ M :=
    Finset.le_sup' (f := fun l : κ ↦ |b l| / a l) (Finset.mem_univ j)
  have hbj : b j ≤ M * a j :=
    (le_abs_self (b j)).trans ((div_le_iff₀ (ha j)).mp hj_le)
  calc
    t j * b j ≤ t j * (M * a j) := mul_le_mul_of_nonneg_left hbj (ht_nonneg j)
    _ = M * (t j * a j) := by ring

/-- Specialization of **Lemma 3.2** to `b j = 1`:
`1 / (∑ j, t j * a j) ≤ max_j (1 / a j)`. -/
theorem inv_sum_mul_le_sup_inv {κ : Type*} [Fintype κ] [Nonempty κ]
    {a t : κ → ℝ} (ha : ∀ j : κ, 0 < a j) (ht_nonneg : ∀ j : κ, 0 ≤ t j)
    (ht_sum : ∑ j : κ, t j = 1) :
    1 / (∑ j : κ, t j * a j) ≤ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ 1 / a j := by
  simpa only [mul_one, abs_one, ht_sum] using
    sum_mul_div_sum_mul_le_sup (b := fun _ : κ ↦ (1 : ℝ)) ha ht_nonneg ht_sum

/-- Sub-convex combination inequality from Section 3 (lines 627–642): if `0 ≤ t j` and
`∑ j, t j ≤ 1`, then `∑ j, t j * b j ≤ max_j |b j|`. -/
theorem sum_mul_le_sup_abs_of_sum_le_one {κ : Type*} [Fintype κ] [Nonempty κ]
    {b t : κ → ℝ} (ht_nonneg : ∀ j : κ, 0 ≤ t j) (ht_sum : ∑ j : κ, t j ≤ 1) :
    ∑ j : κ, t j * b j ≤ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ |b j| := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ |b j|
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (b j₀)).trans (Finset.le_sup' (f := fun l : κ ↦ |b l|) (Finset.mem_univ j₀))
  calc
    ∑ j : κ, t j * b j ≤ ∑ j : κ, t j * M := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hbj : b j ≤ M :=
        (le_abs_self (b j)).trans (Finset.le_sup' (f := fun l : κ ↦ |b l|) (Finset.mem_univ j))
      exact mul_le_mul_of_nonneg_left hbj (ht_nonneg j)
    _ = (∑ j : κ, t j) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right ht_sum hM_nonneg
    _ = M := one_mul M

end ConvexRatio

/-! ### 3. Row W-property characterizations (Lemmas 3.3, 3.4, Remark 3.1, Lemma 3.5) -/

section RowWCharacterizations

/-- **Lemma 3.3** (Sznajder–Gowda 1995): a block matrix family `A : κ → Matrix ι ι ℝ` has the
row `W`-property if and only if `∑ j, diagonal (x j) * A j` has nonzero determinant for all
nonnegative diagonal weights `x : κ → ι → ℝ` with `∑ j, x j i > 0` for every row `i`. -/
theorem hasRowWProperty_iff_forall_nonneg_diag_det_ne_zero {κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) :
    HasRowWProperty A ↔
      ∀ x : κ → ι → ℝ, (∀ j i, 0 ≤ x j i) → (∀ i, 0 < ∑ j : κ, x j i) →
        (∑ j : κ, diagonal (x j) * A j).det ≠ 0 := by
  classical
  constructor
  · intro hW x hx_nonneg hx_pos hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow_bounds : ∀ i : ι,
        (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (A j *ᵥ v) i) ≤ 0 ∧
          0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A j *ᵥ v) i) := by
      intro i
      have hsum_i : ∑ j : κ, x j i * (A j *ᵥ v) i = 0 := by
        have h := congrFun hv0 i
        simpa [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] using h
      refine ⟨?_, ?_⟩
      · by_contra hgt
        push Not at hgt
        have hall_pos : ∀ j : κ, 0 < (A j *ᵥ v) i := fun j ↦
          hgt.trans_le (Finset.inf'_le (fun l : κ ↦ (A l *ᵥ v) i) (Finset.mem_univ j))
        obtain ⟨j₁, _, hxj₁⟩ :=
          (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hx_nonneg j i)).mp (hx_pos i)
        have hpos_sum : 0 < ∑ j : κ, x j i * (A j *ᵥ v) i :=
          Finset.sum_pos' (fun j _ ↦ mul_nonneg (hx_nonneg j i) (hall_pos j).le)
            ⟨j₁, Finset.mem_univ j₁, mul_pos hxj₁ (hall_pos j₁)⟩
        linarith
      · by_contra hlt
        push Not at hlt
        have hall_neg : ∀ j : κ, (A j *ᵥ v) i < 0 := fun j ↦
          (Finset.le_sup' (fun l : κ ↦ (A l *ᵥ v) i) (Finset.mem_univ j)).trans_lt hlt
        obtain ⟨j₁, _, hxj₁⟩ :=
          (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hx_nonneg j i)).mp (hx_pos i)
        have hneg_sum : ∑ j : κ, x j i * (A j *ᵥ v) i < 0 := by
          have hpos_neg : 0 < ∑ j : κ, x j i * (-(A j *ᵥ v) i) :=
            Finset.sum_pos' (fun j _ ↦ mul_nonneg (hx_nonneg j i) (neg_nonneg.mpr (hall_neg j).le))
              ⟨j₁, Finset.mem_univ j₁, mul_pos hxj₁ (neg_pos.mpr (hall_neg j₁))⟩
          have hneg_eq : (∑ j : κ, x j i * (-(A j *ᵥ v) i)) =
              -(∑ j : κ, x j i * (A j *ᵥ v) i) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        linarith
    exact hv_ne (hW v hrow_bounds)
  · intro hdet v hrow
    have hex_row : ∀ i : ι, ∃ w : κ → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : κ, w j = 1) ∧
        ∑ j : κ, w j * (A j *ᵥ v) i = 0 := by
      intro i
      have hrow_i := hrow i
      simp only [Finset.inf'_le_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and] at hrow_i
      obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hrow_i
      let a : ℝ := -((A j₁ *ᵥ v) i)
      let b : ℝ := (A j₂ *ᵥ v) i
      have ha : 0 ≤ a := neg_nonneg.mpr hj₁
      have hb : 0 ≤ b := hj₂
      by_cases hab : a + b = 0
      · have ha0 : a = 0 := by linarith
        refine ⟨fun j ↦ if j = j₁ then 1 else 0, ?_, ?_, ?_⟩
        · intro j; dsimp only; split_ifs <;> norm_num
        · simp
        · simp [a] at ha0
          simp [ha0]
      · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
        have hj12 : j₁ ≠ j₂ := by
          intro heq
          subst heq
          have : a + b = 0 := by dsimp only [a, b]; ring
          exact hab this
        refine ⟨fun j ↦ if j = j₁ then b / (a + b) else if j = j₂ then a / (a + b) else 0,
          ?_, ?_, ?_⟩
        · intro j
          dsimp only
          split_ifs
          · exact div_nonneg hb hab_pos.le
          · exact div_nonneg ha hab_pos.le
          · exact le_rfl
        · rw [Finset.sum_eq_add j₁ j₂ hj12]
          · simp only [↓reduceIte, hj12.symm]
            field_simp [hab_pos.ne']
            ring
          · intro j _ hjne
            simp [hjne.1, hjne.2]
          · intro hj1_not
            exact absurd (Finset.mem_univ j₁) hj1_not
          · intro hj2_not
            exact absurd (Finset.mem_univ j₂) hj2_not
        · rw [Finset.sum_eq_add j₁ j₂ hj12]
          · simp only [↓reduceIte, hj12.symm]
            have h1 : (A j₁ *ᵥ v) i = -a := by dsimp only [a]; ring
            have h2 : (A j₂ *ᵥ v) i = b := rfl
            rw [h1, h2]
            field_simp [hab_pos.ne']
            ring
          · intro j _ hjne
            simp [hjne.1, hjne.2]
          · intro hj1_not
            exact absurd (Finset.mem_univ j₁) hj1_not
          · intro hj2_not
            exact absurd (Finset.mem_univ j₂) hj2_not
    let x : κ → ι → ℝ := fun j i ↦ (Classical.choose (hex_row i)) j
    have hx_spec : ∀ i : ι, (∀ j, 0 ≤ x j i) ∧ (∑ j : κ, x j i = 1) ∧
        ∑ j : κ, x j i * (A j *ᵥ v) i = 0 := fun i ↦ Classical.choose_spec (hex_row i)
    have hunit : IsUnit (∑ j : κ, diagonal (x j) * A j) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hdet x (fun j i ↦ (hx_spec i).1 j)
          (fun i ↦ by rw [(hx_spec i).2.1]; exact zero_lt_one)))
    have hmul0 : (∑ j : κ, diagonal (x j) * A j) *ᵥ v = 0 := by
      ext i
      simpa [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] using
        (hx_spec i).2.2
    exact Matrix.mulVec_injective_iff_isUnit.mpr hunit (hmul0.trans (Matrix.mulVec_zero _).symm)

/-- **Lemma 3.4**: a block matrix family `A : κ → Matrix ι ι ℝ` has the row `W`-property if and
only if `diagConvexComb A d` is nonsingular (`IsUnit`) for every `d ∈ RowSimplex κ ι`. -/
theorem hasRowWProperty_iff_forall_rowSimplex_isUnit {κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) :
    HasRowWProperty A ↔ ∀ d ∈ RowSimplex κ ι, IsUnit (diagConvexComb A d) := by
  rw [hasRowWProperty_iff_forall_nonneg_diag_det_ne_zero]
  constructor
  · intro hdet d hd
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, diagConvexComb_def]
    exact hdet d hd.1 fun i ↦ by rw [hd.2 i]; exact zero_lt_one
  · intro hunit x hx_nonneg hx_pos
    let s : ι → ℝ := fun i ↦ ∑ j : κ, x j i
    let d : κ → ι → ℝ := fun j i ↦ x j i / s i
    have hd : d ∈ RowSimplex κ ι := by
      refine ⟨fun j i ↦ div_nonneg (hx_nonneg j i) (hx_pos i).le, fun i ↦ ?_⟩
      simp only [d, ← Finset.sum_div, s]
      exact div_self (hx_pos i).ne'
    have hfactor : ∑ j : κ, diagonal (x j) * A j = diagonal s * diagConvexComb A d := by
      ext i l
      simp only [Matrix.sum_apply, Matrix.diagonal_mul, diagConvexComb_apply, d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (hx_pos i).ne']
    rw [hfactor, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hx_pos i).ne') ?_
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hunit d hd))

/-- **Remark 3.1**: when `κ = Fin 2` (`k = 1`), Lemma 3.4 reduces to Lemma 2.2 of Zhang–Chen–Xiu
(2009): `(A 0, A 1)` has the row `W`-property iff `(1 - diagonal d) * A 0 + diagonal d * A 1` is
nonsingular for all `d ∈ [0, 1]^ι`. -/
theorem hasRowWProperty_finTwo_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℝ) :
    HasRowWProperty A ↔
      ∀ d : ι → ℝ, d ∈ Set.Icc (0 : ι → ℝ) 1 →
        IsUnit ((1 - diagonal d) * A 0 + diagonal d * A 1) := by
  rw [hasRowWProperty_iff_forall_rowSimplex_isUnit]
  constructor
  · intro h d hd
    let d' : Fin 2 → ι → ℝ := ![fun i ↦ 1 - d i, d]
    have hd' : d' ∈ RowSimplex (Fin 2) ι := by
      refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
      · have h0i : 0 ≤ d i := hd.1 i
        have h1i : d i ≤ 1 := hd.2 i
        fin_cases j <;> simp [d', h0i, h1i]
      · simp [d', Fin.sum_univ_two]
    have hcomb : diagConvexComb A d' = (1 - diagonal d) * A 0 + diagonal d * A 1 := by
      ext i l
      simp only [diagConvexComb_apply, Fin.sum_univ_two, d', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
            (1 - c) * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_i, hsum_i]
    rw [← hcomb]
    exact h d' hd'
  · intro h d hd
    have hd1 : ∀ i : ι, d 1 i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ mem_Icc_of_mem_rowSimplex hd 1 i
    have hd0 : ∀ i : ι, d 0 i = 1 - d 1 i := fun i ↦ by
      have hs := hd.2 i
      rw [Fin.sum_univ_two] at hs
      linarith
    have hcomb : diagConvexComb A d = (1 - diagonal (d 1)) * A 0 + diagonal (d 1) * A 1 := by
      ext i l
      simp only [diagConvexComb_apply, Fin.sum_univ_two, hd0, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
            (1 - c) * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_i, hsum_i]
    rw [hcomb]
    exact h (d 1) ⟨fun i ↦ (hd1 i).1, fun i ↦ (hd1 i).2⟩

/-! ### 4. Residual difference linearization and solution uniqueness (Eq. (3.4)) -/

/-- **Equation (3.4)**: for any `x, xStar : ι → ℝ`, there exists `d ∈ RowSimplex κ ι` such that
`evlcpResidual A q x - evlcpResidual A q xStar = diagConvexComb A d *ᵥ (x - xStar)`. -/
theorem evlcpResidual_sub_eq_diagConvexComb {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x xStar : ι → ℝ) :
    ∃ d ∈ RowSimplex κ ι,
      evlcpResidual A q x - evlcpResidual A q xStar = diagConvexComb A d *ᵥ (x - xStar) := by
  have hex_row : ∀ i : ι, ∃ lam : κ → ℝ, (∀ j, lam j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j : κ, lam j = 1) ∧
      evlcpResidual A q x i - evlcpResidual A q xStar i =
        ∑ j : κ, lam j * ((A j *ᵥ x + q j) i - (A j *ᵥ xStar + q j) i) := fun i ↦
    exists_convex_comb_sub_inf (fun j ↦ (A j *ᵥ x + q j) i) (fun j ↦ (A j *ᵥ xStar + q j) i)
  let d : κ → ι → ℝ := fun j i ↦ (Classical.choose (hex_row i)) j
  have hd_spec : ∀ i : ι, (∀ j, d j i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j : κ, d j i = 1) ∧
      evlcpResidual A q x i - evlcpResidual A q xStar i =
        ∑ j : κ, d j i * ((A j *ᵥ x + q j) i - (A j *ᵥ xStar + q j) i) :=
    fun i ↦ Classical.choose_spec (hex_row i)
  refine ⟨d, ⟨fun j i ↦ (hd_spec i).1 j |>.1, fun i ↦ (hd_spec i).2.1⟩, ?_⟩
  ext i
  rw [Pi.sub_apply, (hd_spec i).2.2, diagConvexComb_def, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.add_apply,
    Matrix.mulVec_sub, Pi.sub_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Uniqueness of EVLCP solutions under the row `W`-property** (Section 1, line 218 & Section 3,
line 701): if `A` has `HasRowWProperty A`, then `EVLCP(A, q)` admits at most one solution. -/
theorem eq_of_isEVLCPSolution_of_hasRowWProperty {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] {A : κ → Matrix ι ι ℝ} (hW : HasRowWProperty A)
    {q : κ → ι → ℝ} {x₁ x₂ : ι → ℝ} (h₁ : IsEVLCPSolution A q x₁)
    (h₂ : IsEVLCPSolution A q x₂) :
    x₁ = x₂ := by
  classical
  obtain ⟨d, hd, hlin⟩ := evlcpResidual_sub_eq_diagConvexComb A q x₁ x₂
  rw [h₁, h₂, sub_self] at hlin
  have hunit : IsUnit (diagConvexComb A d) :=
    (hasRowWProperty_iff_forall_rowSimplex_isUnit A).mp hW d hd
  have hdiff0 : x₁ - x₂ = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (hlin.symm.trans (Matrix.mulVec_zero _).symm)
  exact sub_eq_zero.mp hdiff0

/-! ### 5. Tail convex-combination characterization (Lemma 3.5) -/

/-- **Lemma 3.5**: the block family `(A₀, A₁, …, A_k)` indexed by `Option κ'` has the row
`W`-property if and only if the two-block family `![A₀, diagConvexComb Atail d]` has the row
`W`-property for every tail weight family `d ∈ RowSimplex κ' ι`. -/
theorem hasRowWProperty_option_iff_forall_tail {κ' ι : Type*} [Fintype κ'] [Nonempty κ']
    [Fintype ι] [DecidableEq ι] (A₀ : Matrix ι ι ℝ) (Atail : κ' → Matrix ι ι ℝ) :
    HasRowWProperty (Option.elim · A₀ Atail) ↔
      ∀ d ∈ RowSimplex κ' ι, HasRowWProperty ![A₀, diagConvexComb Atail d] := by
  let A : Option κ' → Matrix ι ι ℝ := fun o ↦ Option.elim o A₀ Atail
  constructor
  · intro hW d hd
    rw [hasRowWProperty_finTwo_iff]
    intro dHat hdHat
    let dBar : Option κ' → ι → ℝ := fun o i ↦
      Option.elim o (1 - dHat i) (fun j ↦ dHat i * d j i)
    have hdBar : dBar ∈ RowSimplex (Option κ') ι := by
      refine ⟨fun o i ↦ ?_, fun i ↦ ?_⟩
      · have h0i : 0 ≤ dHat i := hdHat.1 i
        have h1i : dHat i ≤ 1 := hdHat.2 i
        cases o with
        | none => simp [dBar, h1i]
        | some j => exact mul_nonneg h0i (hd.1 j i)
      · rw [Fintype.sum_option]
        simp only [dBar, Option.elim_none, Option.elim_some, ← Finset.mul_sum, hd.2 i, mul_one]
        ring
    have hcomb : (1 - diagonal dHat) * A₀ + diagonal dHat * diagConvexComb Atail d =
        diagConvexComb A dBar := by
      ext i l
      simp only [diagConvexComb_apply, Fintype.sum_option, A, dBar, Option.elim_none,
        Option.elim_some, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
      have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
            (1 - c) * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_i, hsum_i, Finset.mul_sum]
      refine congrArg ((1 - dHat i) * A₀ i l + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hcomb]
    exact (hasRowWProperty_iff_forall_rowSimplex_isUnit A).mp hW dBar hdBar
  · intro htail
    rw [hasRowWProperty_iff_forall_rowSimplex_isUnit]
    intro dBar hdBar
    let dHat : ι → ℝ := fun i ↦ 1 - dBar none i
    have hdBar0 : ∀ i : ι, dBar none i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i ↦ mem_Icc_of_mem_rowSimplex hdBar none i
    have hdHat : dHat ∈ Set.Icc (0 : ι → ℝ) 1 := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := (hdBar0 i).2
        simp only [Pi.zero_apply]
        dsimp only [dHat]
        linarith
      · have h0 := (hdBar0 i).1
        simp only [Pi.one_apply]
        dsimp only [dHat]
        linarith
    have htail_sum : ∀ i : ι, ∑ j : κ', dBar (some j) i = dHat i := fun i ↦ by
      have hs := hdBar.2 i
      rw [Fintype.sum_option] at hs
      dsimp only [dHat]
      linarith
    let d : κ' → ι → ℝ := fun j i ↦
      if dHat i = 0 then (1 : ℝ) / (Fintype.card κ' : ℝ) else dBar (some j) i / dHat i
    have hd : d ∈ RowSimplex κ' ι := by
      refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
      · have h0i : 0 ≤ dHat i := hdHat.1 i
        dsimp only [d]
        split_ifs
        · positivity
        · exact div_nonneg (hdBar.1 (some j) i) h0i
      · dsimp only [d]
        by_cases h0 : dHat i = 0
        · simp [h0, Finset.sum_const, nsmul_eq_mul]
        · simp only [h0, ↓reduceIte, ← Finset.sum_div, htail_sum i]
          exact div_self h0
    have hcomb : diagConvexComb A dBar =
        (1 - diagonal dHat) * A₀ + diagonal dHat * diagConvexComb Atail d := by
      ext i l
      simp only [diagConvexComb_apply, Fintype.sum_option, A, Option.elim_none, Option.elim_some,
        Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
      have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
            (1 - c) * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_i, hsum_i, Finset.mul_sum]
      have h0_eq : dBar none i = 1 - dHat i := by dsimp only [dHat]; ring
      rw [h0_eq]
      refine congrArg ((1 - dHat i) * A₀ i l + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      dsimp only [d]
      by_cases h0 : dHat i = 0
      · have hbar0 : dBar (some j) i = 0 := by
          have hs := htail_sum i
          rw [h0] at hs
          exact Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ hdBar.1 (some m) i) |>.mp
            hs j (Finset.mem_univ j)
        simp [h0, hbar0]
      · simp only [h0, ↓reduceIte]
        rw [← mul_assoc, mul_div_cancel₀ _ h0]
    rw [hcomb]
    exact (hasRowWProperty_finTwo_iff ![A₀, diagConvexComb Atail d]).mp (htail d hd) dHat hdHat

end RowWCharacterizations

end Papers.arxiv_2202_13036
