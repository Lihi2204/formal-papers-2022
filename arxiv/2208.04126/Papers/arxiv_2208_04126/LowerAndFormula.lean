module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04126.OscillationAndUpper
public import Papers.arxiv_2208_04126.SumFunction
public import TauCeti.Algebra.BigOperators.Fin

/-!
# Lower Box Dimension Estimate and Exact Box Dimension Formula (Sections 4.3–4.4)

Establishes the lower oscillation bound (Lemma ), the lower box dimension
theorem (Theorem , ), the exact box dimension formula
for normalized and general generalized affine FIFs (Theorem ,
), the computable sufficient condition (Theorem  and
Remark ), and the constant-sum corollaries (Corollary  and
Remark ).

## Main declarations

- `Papers.arxiv_2208_04126.exists_levelOscillationVec_ge`: Lemma .
- `Papers.arxiv_2208_04126.one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn`:
  Theorem .
- `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_normalized`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq`: Theorem .
- `Papers.arxiv_2208_04126.isLipschitzOnIcc_sumFunction_of_isLipschitzOnIcc`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one_lipS`:
  Theorem  and Remark .
- `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_sumFunction_const`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const`:
  Corollary  and Remark .

## Source correspondence

- `FIF-JR.tex`:
  - Section 4.3 (`lines 993–1144`): Lemma , ,
    , , Theorem ,
    .
  - Section 4.4 (`lines 1147–1282`): Theorem , ,
    Theorem , Remark , Corollary ,
    Remark .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped Matrix Topology

/-! ### Lower Oscillation Vector Bound and Theorem `th:lower` (Section 4.3) -/

section LowerBoxDimensionEstimate

private lemma subinterval_endpoints_le' {N : ℕ} {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) :
    a + (j : ℝ) / (N : ℝ) ^ k * (b - a) ≤ a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a) := by
  have hfrac : (j : ℝ) / (N : ℝ) ^ k ≤ ((j : ℝ) + 1) / (N : ℝ) ^ k :=
    div_le_div_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) k)
  linarith [mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hab)]

private lemma subinterval_subset_Icc' {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) : subinterval N a b k j ⊆ Icc a b := by
  rw [subinterval_def]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hj_nonneg : 0 ≤ (j : ℝ) / (N : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hNk_pos.le
  have hj_le_one : ((j : ℝ) + 1) / (N : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hNk_pos]; exact_mod_cast (j.isLt : j.val + 1 ≤ N ^ k)
  exact Icc_subset_Icc (by linarith [mul_nonneg hj_nonneg (sub_nonneg.mpr hab)])
    (by linarith [mul_le_of_le_one_left (sub_nonneg.mpr hab) hj_le_one])

private lemma bddAbove_oscillationSet_of_continuousOn' {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    BddAbove {d : ℝ | ∃ x' ∈ Icc a b, ∃ x'' ∈ Icc a b, |g x' - g x''| = d} := by
  by_cases hab : a ≤ b
  · have hcomp : IsCompact (g '' Icc a b) := isCompact_Icc.image_of_continuousOn hg
    refine ⟨sSup (g '' Icc a b) - sInf (g '' Icc a b), ?_⟩
    rintro _ ⟨x', hx', x'', hx'', rfl⟩
    have := le_csSup hcomp.bddAbove ⟨x', hx', rfl⟩
    have := csInf_le hcomp.bddBelow ⟨x', hx', rfl⟩
    have := le_csSup hcomp.bddAbove ⟨x'', hx'', rfl⟩
    have := csInf_le hcomp.bddBelow ⟨x'', hx'', rfl⟩
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hempty : {d : ℝ | ∃ x' ∈ Icc a b, ∃ x'' ∈ Icc a b, |g x' - g x''| = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hx', _, _, _⟩ ↦ hab (hx'.1.trans hx'.2)
    rw [hempty]; exact bddAbove_empty

private lemma div_pow_sub_one_lt' {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {r : ℕ} (hr : r < N ^ k) :
    r / N ^ (k - 1) < N := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1)), mul_comm]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hNk : N ^ (k - 1) * N = N ^ k := by conv_rhs => rw [hk_eq, pow_succ]
  rwa [hNk]

private lemma mul_add_lt_pow_of_lt' {N k : ℕ} (hk : 1 ≤ k) {a b : ℕ}
    (ha : a < N ^ (k - 1)) (hb : b < N) : a * N + b < N ^ k := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hNk : N ^ (k - 1) * N = N ^ k := by conv_rhs => rw [hk_eq, pow_succ]
  calc a * N + b < a * N + N := Nat.add_lt_add_left hb _
    _ = (a + 1) * N := by ring
    _ ≤ N ^ (k - 1) * N := Nat.mul_le_mul_right N ha
    _ = N ^ k := hNk

private abbrev prodFinAddEquiv' (N k q : ℕ) : Fin (N ^ k) × Fin (N ^ q) ≃ Fin (N ^ (k + q)) :=
  finProdFinEquiv.trans (finCongr (pow_add N k q).symm)

private lemma subinterval_subinterval_eq_add' {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) (k q : ℕ)
    (j : Fin (N ^ k)) (m : Fin (N ^ q)) :
    subinterval N (a + (j : ℝ) / (N : ℝ) ^ k * (b - a))
      (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) q m =
      subinterval N a b (k + q) (prodFinAddEquiv' N k q (j, m)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNk_ne : (N : ℝ) ^ k ≠ 0 := (pow_pos hN_pos k).ne'
  have hNq_ne : (N : ℝ) ^ q ≠ 0 := (pow_pos hN_pos q).ne'
  have hpow : (N : ℝ) ^ (k + q) = (N : ℝ) ^ k * (N : ℝ) ^ q := pow_add (N : ℝ) k q
  have hdiff : (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) -
      (a + (j : ℝ) / (N : ℝ) ^ k * (b - a)) = (b - a) / (N : ℝ) ^ k := by
    field_simp [hNk_ne]; ring
  rw [subinterval_def, subinterval_def]
  dsimp [prodFinAddEquiv', finProdFinEquiv]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hdiff, hpow]
  congr 1 <;> (field_simp [hNk_ne, hNq_ne]; ring)

private lemma levelOscillation_add_eq_sum' {N : ℕ} (hN : 1 ≤ N) (g : ℝ → ℝ) (a b : ℝ) (k q : ℕ) :
    levelOscillation N g a b (k + q) =
      ∑ j : Fin (N ^ k), levelOscillation N g
        (a + (j : ℝ) / (N : ℝ) ^ k * (b - a))
        (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) q := by
  rw [levelOscillation_def]
  simp_rw [levelOscillation_def, subinterval_subinterval_eq_add' hN a b k q]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (prodFinAddEquiv' N k q)
    (fun idx ↦ oscillationOn g (subinterval N a b (k + q) idx))).symm

private lemma mulVec_lowerScalingMatrix_apply {S : ℝ → ℝ} {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (w : Fin (N ^ k) → ℝ) (r : Fin (N ^ k)) :
    (lowerScalingMatrix S N k *ᵥ w) r =
      ∑ m : Fin N,
        lowerScaleBound S N k ⟨r.val / N ^ (k - 1), div_pow_sub_one_lt' hN hk r.isLt⟩
          ⟨(r.val % N ^ (k - 1)) * N + m.val,
            mul_add_lt_pow_of_lt' hk (Nat.mod_lt r.val (pow_pos hN (k - 1))) m.isLt⟩ *
        w ⟨(r.val % N ^ (k - 1)) * N + m.val,
            mul_add_lt_pow_of_lt' hk (Nat.mod_lt r.val (pow_pos hN (k - 1))) m.isLt⟩ := by
  let i₀ : Fin N := ⟨r.val / N ^ (k - 1), div_pow_sub_one_lt' hN hk r.isLt⟩
  let ℓ₀ : Fin (N ^ (k - 1)) := ⟨r.val % N ^ (k - 1), Nat.mod_lt r.val (pow_pos hN (k - 1))⟩
  let idx : Fin N → Fin (N ^ k) :=
    fun m ↦ ⟨ℓ₀.val * N + m.val, mul_add_lt_pow_of_lt' hk ℓ₀.isLt m.isLt⟩
  simp only [Matrix.mulVec, dotProduct]
  have h_ent : ∀ j : Fin (N ^ k),
      lowerScalingMatrix S N k r j * w j =
        if j.val / N = ℓ₀.val then lowerScaleBound S N k i₀ j * w j else 0 := fun j ↦ by
    rw [lowerScalingMatrix_def, Matrix.of_apply]
    by_cases hcond : 0 < N ∧ j.val / N = r.val % N ^ (k - 1) ∧ r.val / N ^ (k - 1) < N
    · rw [dite_eq_left hcond, ite_eq_left hcond.2.1]
    · have hne : ¬ (j.val / N = ℓ₀.val) := fun h ↦ hcond ⟨hN, h, i₀.isLt⟩
      rw [dite_eq_right hcond, ite_eq_right hne, zero_mul]
  simp_rw [h_ent]; rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun j : Fin (N ^ k) ↦ j.val / N = ℓ₀.val) =
      Finset.univ.image idx := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hj ↦ ⟨⟨j.val % N, Nat.mod_lt j.val hN⟩, Fin.ext ?_⟩, ?_⟩
    · dsimp [idx]; have hdiv := Nat.div_add_mod j.val N; rw [hj] at hdiv; nlinarith
    · rintro ⟨m, rfl⟩
      dsimp [idx]; rw [mul_comm ℓ₀.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt m.isLt, add_zero]
  rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))]

private theorem lowerScalingMatrix_mulVec_sub_le_levelOscillationVec_succ {N : ℕ} (hN : 2 ≤ N)
    {S f : ℝ → ℝ} (hS_cont : ContinuousOn S (Icc 0 1)) {beta : ℝ}
    (hbeta : ∀ (i : Fin N) (D : Set ℝ),
      D ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → D.Nonempty →
      ∀ t ∈ D, |oscillationOn f D -
        |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)| ≤
        beta * Metric.diam D)
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ) (r : Fin (N ^ k)) :
    (lowerScalingMatrix S N k *ᵥ levelOscillationVec N f k q) r -
      beta * (N : ℝ) ^ (-(k : ℤ)) ≤
      levelOscillationVec N f k (q + 1) r := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let i : Fin N := ⟨r.val / N ^ (k - 1), div_pow_sub_one_lt' hN1 hk r.isLt⟩
  let ℓ : Fin (N ^ (k - 1)) := ⟨r.val % N ^ (k - 1), Nat.mod_lt r.val (pow_pos hN1 (k - 1))⟩
  let idx : Fin N → Fin (N ^ k) :=
    fun m ↦ ⟨ℓ.val * N + m.val, mul_add_lt_pow_of_lt' hk ℓ.isLt m.isLt⟩
  have hdyad_bound : ∀ j : Fin (N ^ k),
      lowerScaleBound S N k i j * levelOscillationVec N f k q j -
        beta * (N : ℝ) ^ (-(k + 1 : ℤ)) ≤
      levelOscillation N f
        ((i : ℝ) / (N : ℝ) + (j : ℝ) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)))
        ((i : ℝ) / (N : ℝ) + ((j : ℝ) + 1) / (N : ℝ) ^ k *
          (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))) q := fun j ↦ by
    set a_ij : ℝ := (i : ℝ) / (N : ℝ) +
      (j : ℝ) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))
    set b_ij : ℝ := (i : ℝ) / (N : ℝ) +
      ((j : ℝ) + 1) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))
    have hab_ij : a_ij ≤ b_ij :=
      subinterval_endpoints_le' (div_le_div_of_nonneg_right (by linarith) hN_pos.le) k j
    rw [levelOscillation_def]
    have hterm : ∀ s : Fin (N ^ q),
        lowerScaleBound S N k i j *
            oscillationOn f
              (subinterval N ((j : ℝ) / (N : ℝ) ^ k) (((j : ℝ) + 1) / (N : ℝ) ^ k) q s) -
            beta * Metric.diam (subinterval N a_ij b_ij q s) ≤
          oscillationOn f (subinterval N a_ij b_ij q s) := fun s ↦ by
      have hcor := (oscillationOn_subset_dyadicSubinterval_bounds hN hS_cont hbeta k i j
        (subinterval_subset_Icc' hN1 hab_ij q s) (subinterval_nonempty hN1 hab_ij q s)).1
      have hsub1 := subinterval_subinterval_eq_add' hN1
        ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) k q j s
      have hsub2 := subinterval_subinterval_eq_add' hN1 0 1 k q j s
      simp only [zero_add, sub_zero, mul_one] at hsub2
      have himg := image_fifSubInvMap_dyadicSubinterval hN (k + q) i (prodFinAddEquiv' N k q (j, s))
      rw [dyadicSubinterval_def, unitSubinterval_def, ← hsub1, ← hsub2] at himg
      rwa [himg] at hcor
    have hsum_eq :
        ∑ s : Fin (N ^ q),
          (lowerScaleBound S N k i j *
              oscillationOn f
                (subinterval N ((j : ℝ) / (N : ℝ) ^ k) (((j : ℝ) + 1) / (N : ℝ) ^ k) q s) -
            beta * Metric.diam (subinterval N a_ij b_ij q s)) =
        lowerScaleBound S N k i j * levelOscillationVec N f k q j -
          beta * (N : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        levelOscillationVec_apply, levelOscillation_def]
      congr 2; simp_rw [diam_subinterval hN1 hab_ij q]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiff_ij : b_ij - a_ij = (N : ℝ) ^ (-(k + 1 : ℤ)) := by
        dsimp [a_ij, b_ij]
        have hcast : ((k + 1 : ℤ)) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, zpow_neg, zpow_natCast, pow_succ]
        field_simp [hN_ne, (pow_pos hN_pos k).ne']; ring
      rw [hdiff_ij, Nat.cast_pow]; field_simp [(pow_pos hN_pos q).ne']
    exact hsum_eq ▸ Finset.sum_le_sum fun s _ ↦ hterm s
  have hr_eq : (r.val : ℝ) = (i.val : ℝ) * (N : ℝ) ^ (k - 1) + (ℓ.val : ℝ) := by
    have h1 : ((N ^ (k - 1) * (r.val / N ^ (k - 1)) + r.val % N ^ (k - 1) : ℕ) : ℝ) =
        (r.val : ℝ) := by exact_mod_cast Nat.div_add_mod r.val (N ^ (k - 1))
    dsimp [i, ℓ]; push_cast at h1; linarith
  have hNk_r : (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm; conv_lhs => rw [hk_eq, pow_succ]
  have hend : ∀ (m : Fin N) (c : ℝ),
      (r : ℝ) / (N : ℝ) ^ k +
        ((m : ℝ) + c) / (N : ℝ) ^ 1 * (((r : ℝ) + 1) / (N : ℝ) ^ k - (r : ℝ) / (N : ℝ) ^ k) =
      (i : ℝ) / (N : ℝ) + ((idx m : ℝ) + c) / (N : ℝ) ^ k *
        (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)) := fun m c ↦ by
    dsimp [idx]; rw [pow_one, Nat.cast_add, Nat.cast_mul, hr_eq, hNk_r]
    field_simp [hN_ne, (pow_pos hN_pos (k - 1)).ne']; ring
  have hsplit : levelOscillationVec N f k (q + 1) r =
      ∑ m : Fin N, levelOscillation N f
        ((i : ℝ) / (N : ℝ) + (idx m : ℝ) / (N : ℝ) ^ k *
          (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)))
        ((i : ℝ) / (N : ℝ) + ((idx m : ℝ) + 1) / (N : ℝ) ^ k *
          (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))) q := by
    rw [levelOscillationVec_apply, Nat.add_comm q 1,
      levelOscillation_add_eq_sum' hN1 f
        ((r : ℝ) / (N : ℝ) ^ k) (((r : ℝ) + 1) / (N : ℝ) ^ k) 1 q,
      ← Equiv.sum_comp (finCongr (pow_one N)).symm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [finCongr_symm_apply, Fin.val_cast]
    have h0 := hend m 0; simp only [add_zero] at h0; rw [h0, hend m 1]
  rw [hsplit, mulVec_lowerScalingMatrix_apply hN1 hk]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ hdyad_bound (idx m)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hz : -(k + 1 : ℤ) = (-1 : ℤ) + (-(k : ℤ)) := by ring
  have hterm_eq : (N : ℝ) * (beta * (N : ℝ) ^ (-(k + 1 : ℤ))) =
      beta * (N : ℝ) ^ (-(k : ℤ)) := by
    rw [hz, zpow_add₀ hN_ne, zpow_neg_one]; field_simp [hN_ne]
  rwa [hterm_eq] at hsum

private lemma levelOscillationVec_add_ge_iter {N : ℕ} (hN : 2 ≤ N) {S f : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc 0 1)) {beta : ℝ}
    (hbeta : ∀ (i : Fin N) (D : Set ℝ),
      D ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → D.Nonempty →
      ∀ t ∈ D, |oscillationOn f D -
        |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)| ≤
        beta * Metric.diam D)
    {k : ℕ} (hk : 1 ≤ k) (q n : ℕ) (r : Fin (N ^ k)) :
    (((lowerScalingMatrix S N k) ^ n) *ᵥ levelOscillationVec N f k q) r -
      ∑ ℓ ∈ Finset.range n,
        (((lowerScalingMatrix S N k) ^ ℓ) *ᵥ
          (fun _ : Fin (N ^ k) ↦ beta * (N : ℝ) ^ (-(k : ℤ)))) r ≤
      levelOscillationVec N f k (q + n) r := by
  let M' : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ := lowerScalingMatrix S N k
  let u : Fin (N ^ k) → ℝ := fun _ ↦ beta * (N : ℝ) ^ (-(k : ℤ))
  have hM'_nn : ∀ a b : Fin (N ^ k), 0 ≤ M' a b := lowerScalingMatrix_nonneg S N k
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have h1 := lowerScalingMatrix_mulVec_sub_le_levelOscillationVec_succ
      hN hS_cont hbeta hk (q + n) r
    have hM'_mul :
        (M' *ᵥ (fun s ↦ ((M' ^ n) *ᵥ levelOscillationVec N f k q) s -
          ∑ ℓ ∈ Finset.range n, ((M' ^ ℓ) *ᵥ u) s)) r ≤
        (M' *ᵥ levelOscillationVec N f k (q + n)) r := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (ih s) (hM'_nn r s)
    have hstep : ∀ (A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ) (w : Fin (N ^ k) → ℝ),
        ∑ x, M' r x * (A *ᵥ w) x = ((M' * A) *ᵥ w) r := fun A w ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.mulVec_mulVec w M' A) r
    have hdist :
        (M' *ᵥ (fun s ↦ ((M' ^ n) *ᵥ levelOscillationVec N f k q) s -
          ∑ ℓ ∈ Finset.range n, ((M' ^ ℓ) *ᵥ u) s)) r =
        ((M' ^ (n + 1)) *ᵥ levelOscillationVec N f k q) r -
          ∑ ℓ ∈ Finset.range n, ((M' ^ (ℓ + 1)) *ᵥ u) r := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · have h := hstep (M' ^ n) (levelOscillationVec N f k q); rw [← pow_succ'] at h
        simpa [Matrix.mulVec, dotProduct] using h
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have h := hstep (M' ^ ℓ) u; rw [← pow_succ'] at h
        simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using h
    have hrange : (∑ ℓ ∈ Finset.range n, ((M' ^ (ℓ + 1)) *ᵥ u) r) + u r =
        ∑ ℓ ∈ Finset.range (n + 1), ((M' ^ ℓ) *ᵥ u) r := by
      rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
    have hq : q + (n + 1) = q + n + 1 := Nat.add_assoc q n 1
    rw [hq]
    simp only [levelOscillationVec_apply] at *
    dsimp [M', u] at *
    linarith

/-- Lemma : assume `(A1)`–`(A6)` with $y_0 = y_N = 0$. If
$\lim_{p \to \infty} O_p(f, I) = \infty$, then for any $k \ge 1$ and any positive vector
$v \in \mathbb{R}^{N^k}$, there exists $p \ge 1$ such that $V(f, k, p) \ge v$. -/
theorem exists_levelOscillationVec_ge {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    (hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop)
    {k : ℕ} (hk : 1 ≤ k) (v : Fin (N ^ k) → ℝ) :
    ∃ p ≥ 1, ∀ r : Fin (N ^ k), v r ≤ levelOscillationVec N f k p r := by
  have hN1 : 1 ≤ N := by omega
  have hne_pair : (Finset.univ : Finset (Fin (N ^ k) × Fin (N ^ k))).Nonempty :=
    ⟨(⟨0, pow_pos hN1 k⟩, ⟨0, pow_pos hN1 k⟩), Finset.mem_univ _⟩
  have hne_fin : (Finset.univ : Finset (Fin (N ^ k))).Nonempty :=
    ⟨⟨0, pow_pos hN1 k⟩, Finset.mem_univ _⟩
  obtain ⟨beta, _, hbeta⟩ := oscillationOn_sub_abs_mul_le hN hy0 hyN hS hf
  let M' : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ := lowerScalingMatrix S N k
  let u : Fin (N ^ k) → ℝ := fun _ ↦ beta * (N : ℝ) ^ (-(k : ℤ))
  have hpow_pos := lowerScalingMatrix_pow_pos hN hk hS.continuousOn hS_pos
  let α : ℝ := Finset.univ.inf' hne_pair (fun p : Fin (N ^ k) × Fin (N ^ k) ↦ (M' ^ k) p.1 p.2)
  have hα_pos : 0 < α := (Finset.lt_inf'_iff hne_pair).mpr fun p _ ↦ hpow_pos p.1 p.2
  have hα_le : ∀ r s : Fin (N ^ k), α ≤ (M' ^ k) r s := fun r s ↦
    Finset.inf'_le (fun p : Fin (N ^ k) × Fin (N ^ k) ↦ (M' ^ k) p.1 p.2) (Finset.mem_univ (r, s))
  let C : ℝ := Finset.univ.sup' hne_fin v +
    Finset.univ.sup' hne_fin (fun r ↦ ∑ ℓ ∈ Finset.range k, ((M' ^ ℓ) *ᵥ u) r)
  have hshift_inf : Tendsto (fun q : ℕ ↦ levelOscillation N f 0 1 (k + q)) atTop atTop := by
    have h := hosc_inf.comp (tendsto_add_atTop_nat k)
    simpa [Function.comp_def, Nat.add_comm] using h
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp
    (hshift_inf.eventually (eventually_ge_atTop (C / α)))
  refine ⟨q₀ + k, by omega, fun r ↦ ?_⟩
  have hiter := levelOscillationVec_add_ge_iter hN hS.continuousOn hbeta hk q₀ k r
  have hpow_mul : α * levelOscillation N f 0 1 (k + q₀) ≤
      ((M' ^ k) *ᵥ levelOscillationVec N f k q₀) r := by
    rw [← sum_levelOscillationVec_eq_levelOscillation hN1 f k q₀, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hα_le r s) ?_
    rw [levelOscillationVec_apply]; exact levelOscillation_nonneg N f _ _ q₀
  have hC_le : C ≤ α * levelOscillation N f 0 1 (k + q₀) :=
    (div_le_iff₀' hα_pos).mp (hq₀ q₀ le_rfl)
  have hv_le : v r ≤ Finset.univ.sup' hne_fin v := Finset.le_sup' v (Finset.mem_univ r)
  have hu_le : (∑ ℓ ∈ Finset.range k, ((M' ^ ℓ) *ᵥ u) r) ≤
      Finset.univ.sup' hne_fin (fun s ↦ ∑ ℓ ∈ Finset.range k, ((M' ^ ℓ) *ᵥ u) s) :=
    Finset.le_sup' (fun s ↦ ∑ ℓ ∈ Finset.range k, ((M' ^ ℓ) *ᵥ u) s) (Finset.mem_univ r)
  dsimp [M', u, C] at *
  linarith

private lemma liminf_nat_shift_clean {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, 0 ≤ a k ∧ a k ≤ M) (d : ℕ) :
    liminf a atTop = liminf (fun k ↦ a (k + d)) atTop := by
  have hca : IsCoboundedUnder (· ≥ ·) atTop a :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨M, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha k).2)⟩
  have hcs : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ a (k + d)) :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨M, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha (k + d)).2)⟩
  have hba : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha k).1)⟩
  have hbs : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ a (k + d)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha (k + d)).1)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le hcs ?_
    filter_upwards [(tendsto_add_atTop_nat d).eventually (eventually_lt_of_lt_liminf hb hba)]
      with k hk using le_of_lt hk
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le hca ?_
    filter_upwards [(tendsto_sub_atTop_nat d).eventually (eventually_lt_of_lt_liminf hb hbs),
      eventually_ge_atTop d] with n hn hd
    rw [Nat.sub_add_cancel hd] at hn; exact le_of_lt hn

private lemma log_levelOscillation_div_bounded' {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    ∃ M : ℝ, ∀ k : ℕ,
      0 ≤ Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N) ∧
        Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N) ≤ M := by
  have hN1 : 1 ≤ N := by omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let C : ℝ := oscillationOn g (Icc 0 1)
  have hC_nn : 0 ≤ C := oscillationOn_nonneg g (Icc 0 1)
  refine ⟨1 + Real.log (C + 1) / Real.log N, fun k ↦ ?_⟩
  have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
  have hosc_nn := levelOscillation_nonneg N g 0 1 (k + 1)
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hden_pos.le, ?_⟩
  have hosc_le : levelOscillation N g 0 1 (k + 1) ≤ ((N ^ (k + 1) : ℕ) : ℝ) * C := by
    rw [levelOscillation_def]
    refine (Finset.sum_le_sum fun j _ ↦ oscillationOn_mono
      (subinterval_subset_Icc' hN1 zero_le_one (k + 1) j)
      (bddAbove_oscillationSet_of_continuousOn' hg)).trans_eq ?_
    dsimp [C]; simp [Finset.sum_const, nsmul_eq_mul]
  have hK_pos : (0 : ℝ) < ((N ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hN1 (k + 1))
  have h1_le_K : (1 : ℝ) ≤ ((N ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos hN1 (k + 1)
  have hlog_le := Real.log_le_log (by linarith) (by nlinarith :
    levelOscillation N g 0 1 (k + 1) + 1 ≤ ((N ^ (k + 1) : ℕ) : ℝ) * (C + 1))
  rw [Real.log_mul hK_pos.ne' (by linarith), Nat.cast_pow, Real.log_pow, div_le_iff₀ hden_pos] at *
  have hmul : (1 + Real.log (C + 1) / Real.log N) * (((k + 1 : ℕ) : ℝ) * Real.log N) =
      ((k + 1 : ℕ) : ℝ) * Real.log N + ((k + 1 : ℕ) : ℝ) * Real.log (C + 1) := by
    field_simp [hlogN_pos.ne']
  have h1_le_k1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  linarith [mul_le_mul_of_nonneg_right h1_le_k1 (Real.log_nonneg (by linarith : 1 ≤ C + 1))]

private lemma continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} {S f : ℝ → ℝ} (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    ContinuousOn f (Icc (0 : ℝ) 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hcont := hf.1; rwa [h0, h1] at hcont

/-- Theorem : assume `(A1)`–`(A6)` with
$y_0 = y_N = 0$. If $\lim_{p \to \infty} O_p(f, I) = \infty$, then
$\underline{\dim}_B \Gamma f \ge 1 + \frac{\log \rho_S}{\log N}$. -/
theorem one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    (hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop) :
    1 + Real.log (verticalSpectralRadius S N) / Real.log N ≤
      coordLowerBoxDim (graphOn 0 1 f) := by
  have hN1 : 1 ≤ N := by omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_cont := continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid hN hf
  by_cases hρ_le1 : verticalSpectralRadius S N ≤ 1
  · have hρ_pos := verticalSpectralRadius_pos hN hS hS_pos
    have hlog_le : Real.log (verticalSpectralRadius S N) / Real.log N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hρ_pos.le hρ_le1) hlogN_pos.le
    exact (by linarith : 1 + Real.log (verticalSpectralRadius S N) / Real.log N ≤ 1).trans
      (one_le_coordLowerBoxDim_graphOn zero_lt_one hf_cont)
  · push Not at hρ_le1
    obtain ⟨beta, hbeta_nn, hbeta⟩ := oscillationOn_sub_abs_mul_le hN hy0 hyN hS hf
    obtain ⟨M_osc, hM_osc⟩ := log_levelOscillation_div_bounded' hN hf_cont
    set a : ℕ → ℝ := fun n ↦
      Real.log (levelOscillation N f 0 1 (n + 1) + 1) / (((n + 1 : ℕ) : ℝ) * Real.log N)
    have hlim_low := tendsto_perronRoot_lowerScalingMatrix hN hS.continuousOn hS_pos
    rw [lowerSpectralLimit_eq_upperSpectralLimit hN hS hS_pos, ← verticalSpectralRadius_def]
      at hlim_low
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (((tendsto_order.1 hlim_low).1 1 hρ_le1))
    have hfor_k : ∀ k : ℕ, 1 ≤ k → 1 < Matrix.perronRoot (lowerScalingMatrix S N k) →
        Real.log (Matrix.perronRoot (lowerScalingMatrix S N k)) / Real.log N ≤
          liminf a atTop := fun k hk hρk_gt1 ↦ by
      have hne_fin : (Finset.univ : Finset (Fin (N ^ k))).Nonempty :=
        ⟨⟨0, pow_pos hN1 k⟩, Finset.mem_univ _⟩
      let M' : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ := lowerScalingMatrix S N k
      let ρk : ℝ := Matrix.perronRoot M'
      have hM'_nn : ∀ r c : Fin (N ^ k), 0 ≤ M' r c := lowerScalingMatrix_nonneg S N k
      have : Nonempty (Fin (N ^ k)) := ⟨⟨0, pow_pos hN1 k⟩⟩
      obtain ⟨_, ⟨v₀, hv₀_pos, hMv₀⟩, _⟩ := perronFrobenius_irreducible
        (lowerScalingMatrix_isPrimitive hN hk hS.continuousOn hS_pos).isIrreducible
      let u : Fin (N ^ k) → ℝ := fun _ ↦ beta * (N : ℝ) ^ (-(k : ℤ))
      have hu_nn : 0 ≤ beta * (N : ℝ) ^ (-(k : ℤ)) :=
        mul_nonneg hbeta_nn (zpow_nonneg (Nat.cast_nonneg N) _)
      refine le_of_forall_lt_imp_le_of_dense fun y₀ hy₀_lt ↦ ?_
      have hy₀_mul : y₀ * Real.log N < Real.log ρk := (lt_div_iff₀ hlogN_pos).mp hy₀_lt
      let τ : ℝ := max ((1 + ρk) / 2) (Real.exp ((y₀ * Real.log N + Real.log ρk) / 2))
      have hτ_gt1 : 1 < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hτ_lt_ρk : τ < ρk := by
        refine max_lt (by linarith) ?_
        have hρk_pos : 0 < ρk := zero_lt_one.trans hρk_gt1
        conv_rhs => rw [← Real.exp_log hρk_pos]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hy₀_lt_logτ : y₀ < Real.log τ / Real.log N := by
        rw [lt_div_iff₀ hlogN_pos]
        have h1 : (y₀ * Real.log N + Real.log ρk) / 2 ≤ Real.log τ := by
          rw [← Real.log_exp ((y₀ * Real.log N + Real.log ρk) / 2)]
          exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
        linarith
      let vmin : ℝ := Finset.univ.inf' hne_fin v₀
      have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff hne_fin).mpr fun r _ ↦ hv₀_pos r
      let α : ℝ := 1 + (beta * (N : ℝ) ^ (-(k : ℤ)) / (ρk - τ)) / vmin
      have hα_pos : 0 < α := add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (div_nonneg hu_nn (sub_pos.mpr hτ_lt_ρk).le) hvmin_pos.le)
      let v : Fin (N ^ k) → ℝ := α • v₀
      have hv_pos : ∀ r : Fin (N ^ k), 0 < v r := fun r ↦ mul_pos hα_pos (hv₀_pos r)
      have hMv : M' *ᵥ v = ρk • v := by dsimp [v, ρk]; rw [Matrix.mulVec_smul, hMv₀, smul_comm]
      have hu_le_v : ∀ r : Fin (N ^ k), u r ≤ (ρk - τ) * v r := fun r ↦ by
        have h1 : beta * (N : ℝ) ^ (-(k : ℤ)) / (ρk - τ) ≤ α * vmin := by
          have := (div_le_iff₀ hvmin_pos).mp (le_add_of_nonneg_of_le zero_le_one le_rfl :
            (beta * (N : ℝ) ^ (-(k : ℤ)) / (ρk - τ)) / vmin ≤ α)
          linarith
        have h2 : vmin ≤ v₀ r := Finset.inf'_le v₀ (Finset.mem_univ r)
        have h3 : beta * (N : ℝ) ^ (-(k : ℤ)) / (ρk - τ) ≤ v r :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hα_pos.le)
        exact (div_le_iff₀' (sub_pos.mpr hτ_lt_ρk)).mp h3
      obtain ⟨q, _, hq⟩ := exists_levelOscillationVec_ge hN hy0 hyN hS hS_pos hf hosc_inf hk v
      have hpow_ge : ∀ (n : ℕ) (r : Fin (N ^ k)),
          τ ^ n * v r ≤ levelOscillationVec N f k (q + n) r := fun n ↦ by
        induction n with
        | zero => intro r; simpa using hq r
        | succ n ih =>
          intro r
          have hstep := lowerScalingMatrix_mulVec_sub_le_levelOscillationVec_succ
            hN hS.continuousOn hbeta hk (q + n) r
          have hM'_mul : ((M' *ᵥ (fun s ↦ τ ^ n * v s))) r ≤
              ((M' *ᵥ levelOscillationVec N f k (q + n))) r := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (ih s) (hM'_nn r s)
          have hMv_n : (M' *ᵥ (fun s ↦ τ ^ n * v s)) r = τ ^ n * ρk * v r := by
            have hsmul : (fun s ↦ τ ^ n * v s) = (τ ^ n) • v := rfl
            rw [hsmul, Matrix.mulVec_smul, hMv, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul]
            ring
          have hpow1 : (1 : ℝ) ≤ τ ^ n := one_le_pow₀ hτ_gt1.le
          have halg : τ ^ (n + 1) * v r ≤ τ ^ n * ρk * v r - u r := by
            have : τ ^ n * ρk * v r - τ ^ (n + 1) * v r = τ ^ n * ((ρk - τ) * v r) := by
              rw [pow_succ]; ring
            nlinarith [hu_le_v r, mul_nonneg (sub_nonneg.mpr hτ_lt_ρk.le) (hv_pos r).le]
          have hq : q + (n + 1) = q + n + 1 := Nat.add_assoc q n 1
          rw [hq]
          simp only [levelOscillationVec_apply] at *
          dsimp [M', u] at *
          linarith
      let Sv : ℝ := ∑ r : Fin (N ^ k), v r
      have hSv_pos : 0 < Sv := Finset.sum_pos (fun r _ ↦ hv_pos r) hne_fin
      have hosc_ge : ∀ n : ℕ, τ ^ n * Sv ≤ levelOscillation N f 0 1 (k + (q + n)) := fun n ↦ by
        rw [← sum_levelOscillationVec_eq_levelOscillation hN1 f k (q + n), Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ ↦ hpow_ge n r
      let d : ℕ := k + q - 1
      have hd_eq : d + 1 = k + q := Nat.sub_add_cancel (by omega)
      rw [liminf_nat_shift_clean hM_osc d]
      have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ a (n + d)) :=
        IsBoundedUnder.isCoboundedUnder_ge
          ⟨M_osc, eventually_map.mpr (Eventually.of_forall fun n ↦ (hM_osc (n + d)).2)⟩
      let lb : ℕ → ℝ := fun n : ℕ ↦
        ((n : ℝ) * Real.log τ + Real.log Sv) / (((n + d + 1 : ℕ) : ℝ) * Real.log N)
      have hlb_tend : Tendsto lb atTop (𝓝 (Real.log τ / Real.log N)) := by
        have hnum : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + d + 1 : ℕ) : ℝ)) *
            (Real.log τ / Real.log N) +
            Real.log Sv / (((n + d + 1 : ℕ) : ℝ) * Real.log N)) atTop
            (𝓝 (1 * (Real.log τ / Real.log N) + 0)) := by
          have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + d + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
            have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n + d + 1 : ℕ) : ℝ)) =
                fun n : ℕ ↦ 1 - ((d + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ) := by
              ext n
              have hden : ((n + d + 1 : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
              push_cast; field_simp [hden]; ring
            rw [hrew]
            simpa only [Function.comp_def, Nat.add_assoc, sub_zero] using
              (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := ((d + 1 : ℕ) : ℝ))).div_atTop
                  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (d + 1))))
          have h2 : Tendsto (fun n : ℕ ↦ Real.log Sv / (((n + d + 1 : ℕ) : ℝ) * Real.log N))
              atTop (𝓝 0) :=
            (tendsto_const_nhds (x := Real.log Sv)).div_atTop
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (d + 1))).atTop_mul_const
                hlogN_pos)
          exact (h1.mul (tendsto_const_nhds (x := Real.log τ / Real.log N))).add h2
        rw [one_mul, add_zero] at hnum
        refine hnum.congr fun n ↦ ?_
        dsimp [lb]
        have hden : ((n + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hden, hlogN_pos.ne']
      have hlb_le : ∀ n : ℕ, lb n ≤ a (n + d) := fun n ↦ by
        dsimp [lb, a]
        have hidx : n + d + 1 = k + (q + n) := by omega
        rw [hidx]
        have hden_pos : 0 < ((k + (q + n) : ℕ) : ℝ) * Real.log N :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hlogN_pos
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hpos1 : 0 < τ ^ n * Sv := mul_pos (pow_pos (zero_lt_one.trans hτ_gt1) n) hSv_pos
        rw [← Real.log_pow, ← Real.log_mul (pow_pos (zero_lt_one.trans hτ_gt1) n).ne' hSv_pos.ne']
        exact Real.log_le_log hpos1 (by linarith [hosc_ge n])
      have hle_liminf : Real.log τ / Real.log N ≤ liminf (fun n : ℕ ↦ a (n + d)) atTop := by
        refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
        refine le_liminf_of_le hcobdd ?_
        exact (((tendsto_order.1 hlb_tend).1 z hz).mono fun n hn ↦ hn.le.trans (hlb_le n))
      exact hy₀_lt_logτ.le.trans hle_liminf
    have hlim_div : Tendsto
        (fun m : ℕ ↦ Real.log (Matrix.perronRoot (lowerScalingMatrix S N (m + 1))) / Real.log N)
        atTop (𝓝 (Real.log (verticalSpectralRadius S N) / Real.log N)) :=
      ((Real.continuousAt_log (by linarith : verticalSpectralRadius S N ≠ 0)).tendsto.comp
        hlim_low).div_const _
    have hlim_le : Real.log (verticalSpectralRadius S N) / Real.log N ≤ liminf a atTop :=
      le_of_tendsto hlim_div
        (Filter.eventually_atTop.mpr ⟨K₀, fun m hm ↦ hfor_k (m + 1) (Nat.succ_pos m) (hK₀ m hm)⟩)
    linarith [lowerBoxDim_graphOn_ge_liminf_levelOscillation hN hf_cont]

end LowerBoxDimensionEstimate

/-! ### Exact Box Dimension Formula (Theorem `thm-bdim`, Section 4.4) -/

section ExactBoxDimensionFormula

private lemma upperBoxDim_graphOn_le_one_of_not_tendsto_levelOscillation {N : ℕ} (hN : 2 ≤ N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hnot : ¬ Tendsto (levelOscillation N g 0 1) atTop atTop) :
    coordUpperBoxDim (graphOn 0 1 g) ≤ 1 := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hmono : ∀ {m k : ℕ}, m ≤ k → levelOscillation N g 0 1 m ≤ levelOscillation N g 0 1 k :=
    fun hmk ↦ levelOscillation_monotone (by omega : 1 ≤ N) zero_le_one hg hmk
  have hbdd_osc : ∃ B : ℝ, ∀ n : ℕ, levelOscillation N g 0 1 n ≤ B := by
    by_contra hunbdd
    push Not at hunbdd
    refine hnot (Filter.tendsto_atTop.mpr fun b ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := hunbdd b
    exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ hn₀.le.trans (hmono hn)⟩
  obtain ⟨B, hB⟩ := hbdd_osc
  let B' : ℝ := max B 0
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + 1) + 1) /
        (((k + 1 : ℕ) : ℝ) * Real.log N)) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
      div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N g 0 1 (k + 1)]))
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le)⟩
  let ub : ℕ → ℝ := fun k ↦ Real.log (B' + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N)
  have hub_tend : Tendsto ub atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hlogN_pos)
  have hub_bdd : IsBoundedUnder (· ≤ ·) atTop ub :=
    ⟨1, eventually_map.mpr (((tendsto_order.1 hub_tend).2 1 zero_lt_one).mono fun _ h ↦ h.le)⟩
  have hlim_le : limsup (fun k : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + 1) + 1) /
      (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ 0 := by
    have h1 := limsup_le_limsup (Eventually.of_forall fun k ↦
      div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith [levelOscillation_nonneg N g 0 1 (k + 1)])
          (by linarith [hB (k + 1), le_max_left B 0]))
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le) hcobdd hub_bdd
    rwa [hub_tend.limsup_eq] at h1
  linarith [upperBoxDim_graphOn_le_limsup_levelOscillation hN hg]

/-- Theorem  (, normalized domain $[0, 1]$ with
$y_0 = y_N = 0$): assume `(A1)`–`(A6)`. If $\lim_{p \to \infty} O_p(f, I) = \infty$ and
$\rho_S > 1$, then $\dim_B \Gamma f = 1 + \frac{\log \rho_S}{\log N}$; otherwise
$\dim_B \Gamma f = 1$. -/
theorem coordBoxDim_graphOn_eq_of_normalized {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    ((Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < verticalSpectralRadius S N) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N) ∧
    (¬ (Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < verticalSpectralRadius S N) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_cont := continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid hN hf
  have hbdd_gr : Bornology.IsBounded (graphOn 0 1 f) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf_cont)).isBounded
  have hne_gr : (graphOn 0 1 f).Nonempty := ⟨(0, f 0), 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨hosc_inf, hρ_gt1⟩
    have hlow := one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn
      hN hy0 hyN hS hS_pos hf hosc_inf
    have hup := coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit
      hN hy0 hyN hS hS_pos.notIdenticallyZeroOnSubintervals hf
    rw [← verticalSpectralRadius_def] at hup
    have hlog_pos : 0 ≤ Real.log (verticalSpectralRadius S N) / Real.log N :=
      div_nonneg (Real.log_nonneg hρ_gt1.le) hlogN_pos.le
    rw [max_eq_right (by linarith)] at hup
    have hmid := coordLowerBoxDim_le_coordUpperBoxDim hbdd_gr hne_gr
    exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩
  · intro hnot
    have hlow1 : 1 ≤ coordLowerBoxDim (graphOn 0 1 f) :=
      one_le_coordLowerBoxDim_graphOn zero_lt_one hf_cont
    have hmid := coordLowerBoxDim_le_coordUpperBoxDim hbdd_gr hne_gr
    have hup1 : coordUpperBoxDim (graphOn 0 1 f) ≤ 1 := by
      by_cases hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop
      · have hρ_le1 : verticalSpectralRadius S N ≤ 1 := by
          by_contra hgt; exact hnot ⟨hosc_inf, lt_of_not_ge hgt⟩
        have hρ_pos := verticalSpectralRadius_pos hN hS hS_pos
        have hup := coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit
          hN hy0 hyN hS hS_pos.notIdenticallyZeroOnSubintervals hf
        rw [← verticalSpectralRadius_def] at hup
        have hlog_le : Real.log (verticalSpectralRadius S N) / Real.log N ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hρ_pos.le hρ_le1) hlogN_pos.le
        rw [max_eq_left (by linarith)] at hup
        exact hup
      · exact upperBoxDim_graphOn_le_one_of_not_tendsto_levelOscillation hN hf_cont hosc_inf
    exact ⟨le_antisymm (hmid.trans hup1) hlow1, le_antisymm hup1 (hlow1.trans hmid)⟩

/-- Theorem  (, general domain $[x_0, x_N]$): under
`(A1)`–`(A6)` on any uniform grid $x_0 < x_1 < \dots < x_N$, letting $f^*$ and $S^*$ denote the
normalized FIF and scaling function on $[0, 1]$ (`normFunc x y f` and `normScale x S`),
$\dim_B \Gamma f = 1 + \frac{\log \rho_{S^*}}{\log N}$ if
$\lim_{p \to \infty} O_p(f^*, [0, 1]) = \infty$ and $\rho_{S^*} > 1$, and $\dim_B \Gamma f = 1$
otherwise. -/
theorem coordBoxDim_graphOn_eq {N : ℕ} (hN : 2 ≤ N) {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hx_uni : IsUniformGrid x) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S (x 0) (x (Fin.last N)) lam)
    (hS_pos : IsPositiveOnIcc S (x 0) (x (Fin.last N)))
    (hf : IsGeneralizedAffineFIF x y S f) :
    ((Tendsto (levelOscillation N (normFunc x y f) 0 1) atTop atTop ∧
        1 < verticalSpectralRadius (normScale x S) N) →
      coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) =
        1 + Real.log (verticalSpectralRadius (normScale x S) N) / Real.log N ∧
      coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f) =
        1 + Real.log (verticalSpectralRadius (normScale x S) N) / Real.log N) ∧
    (¬ (Tendsto (levelOscillation N (normFunc x y f) 0 1) atTop atTop ∧
        1 < verticalSpectralRadius (normScale x S) N) →
      coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) = 1 ∧
      coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f) = 1) := by
  have : NeZero N := ⟨by omega⟩
  have hf_star := isGeneralizedAffineFIF_normFunc hx hf
  rw [normNodes_eq_uniformGrid hx hx_uni] at hf_star
  have hx0 : x 0 < x (Fin.last N) := hx (Fin.lt_def.mpr (by simp; omega))
  have hS_star := isLipschitzOnIcc_normScale hx0 hS
  have hS_star_pos := isPositiveOnIcc_normScale hx0.le hS_pos
  have hdim_low := coordLowerBoxDim_graphOn_normFunc (y := y) hx hf.1
  have hdim_up := coordUpperBoxDim_graphOn_normFunc (y := y) hx hf.1
  rw [← hdim_low, ← hdim_up]
  exact coordBoxDim_graphOn_eq_of_normalized hN
    (normValues_zero x y) (normValues_last hx y) hS_star hS_star_pos hf_star

end ExactBoxDimensionFormula

/-! ### Sufficient Condition and Constant-Sum Corollaries (Section 4.4) -/

section SufficientConditionAndConstantSum

/-- If $S$ is Lipschitz on $[0, 1]$ with constant $\lambda$, then the sum function
$\gamma(x) = \sum_{i=0}^{N-1} |S(L_i(x))|$ is also Lipschitz on $[0, 1]$ with constant $\lambda$. -/
theorem isLipschitzOnIcc_sumFunction_of_isLipschitzOnIcc {N : ℕ} (hN : 2 ≤ N) {S : ℝ → ℝ}
    {lam : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam) :
    IsLipschitzOnIcc (sumFunction S N) 0 1 lam := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  refine ⟨hS.1, fun x' hx' x'' hx'' ↦ ?_⟩
  rw [sumFunction_apply, sumFunction_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin N,
      |(|S (Dynamics.fifSubMap (uniformGrid N) i x')| -
        |S (Dynamics.fifSubMap (uniformGrid N) i x'')|)| ≤
        lam * |x' - x''| / (N : ℝ) := fun i ↦ by
    have hpart : Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
        ((div_le_one (Nat.cast_pos.mpr hN1)).mpr (by exact_mod_cast (i.isLt : i.val + 1 ≤ N)))
    have hm1 := hpart (fifSubMap_uniformGrid_mem_Icc hN1 i hx')
    have hm2 := hpart (fifSubMap_uniformGrid_mem_Icc hN1 i hx'')
    have hdiff : Dynamics.fifSubMap (uniformGrid N) i x' -
        Dynamics.fifSubMap (uniformGrid N) i x'' = (x' - x'') / (N : ℝ) := by
      simp only [fifSubMap_uniformGrid hN1]; ring
    calc |(|S (Dynamics.fifSubMap (uniformGrid N) i x')| -
            |S (Dynamics.fifSubMap (uniformGrid N) i x'')|)|
        ≤ |S (Dynamics.fifSubMap (uniformGrid N) i x') -
            S (Dynamics.fifSubMap (uniformGrid N) i x'')| := abs_abs_sub_abs_le _ _
      _ ≤ lam * |Dynamics.fifSubMap (uniformGrid N) i x' -
            Dynamics.fifSubMap (uniformGrid N) i x''| := hS.2 _ hm1 _ hm2
      _ = lam * |x' - x''| / (N : ℝ) := by
          rw [hdiff, abs_div, abs_of_pos hN_pos]; ring
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

private abbrev prodFinSuccEquiv (N k : ℕ) : Fin N × Fin (N ^ k) ≃ Fin (N ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' N k).symm)

private lemma dyadicSubinterval_eq_subinterval_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (i : Fin N) (j : Fin (N ^ k)) :
    dyadicSubinterval N k i j =
      subinterval N 0 1 (k + 1) (prodFinSuccEquiv N k (i, j)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hNk_ne : (N : ℝ) ^ k ≠ 0 := (pow_pos hN_pos k).ne'
  have hpow : (N : ℝ) ^ (k + 1) = (N : ℝ) * (N : ℝ) ^ k := pow_succ' (N : ℝ) k
  rw [dyadicSubinterval_def, subinterval_def, subinterval_def]
  dsimp [prodFinSuccEquiv, finProdFinEquiv]
  simp only [zero_add, sub_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hpow]
  congr 1 <;> (field_simp [hN_ne, hNk_ne]; ring)

private lemma sum_oscillationOn_dyadicSubinterval_eq_levelOscillation {N : ℕ} (hN : 1 ≤ N)
    (g : ℝ → ℝ) (k : ℕ) :
    ∑ j : Fin (N ^ k), ∑ i : Fin N, oscillationOn g (dyadicSubinterval N k i j) =
      levelOscillation N g 0 1 (k + 1) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', levelOscillation_def]
  simp_rw [dyadicSubinterval_eq_subinterval_succ hN k]
  exact Equiv.sum_comp (prodFinSuccEquiv N k)
    (fun idx ↦ oscillationOn g (subinterval N 0 1 (k + 1) idx))

/-- Unified lower oscillation recurrence under sign-weight alignment $\varepsilon_i S(u) = |S(u)|$
on $I_i$: $O_{k+1}(f, I) \ge \gamma_{\min} O_k(f, I) - (L_\gamma M_f + |C_h|)$. -/
private lemma levelOscillation_succ_ge_of_sign_weights {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    {ε : Fin N → ℝ} (hε_abs : ∀ i : Fin N, |ε i| = 1)
    (hε_mul : ∀ (i : Fin N) {u : ℝ},
      u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → ε i * S u = |S u|)
    {γ_min L_γ : ℝ} (hγ_nn : 0 ≤ γ_min) (hLγ_nn : 0 ≤ L_γ)
    (hγ_min : ∀ x ∈ Icc (0 : ℝ) 1, γ_min ≤ sumFunction S N x)
    (hγ_lip : ∀ x' ∈ Icc (0 : ℝ) 1, ∀ x'' ∈ Icc (0 : ℝ) 1,
      |sumFunction S N x' - sumFunction S N x''| ≤ L_γ * |x' - x''|)
    (k : ℕ) :
    γ_min * levelOscillation N f 0 1 k -
      (L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) +
        |∑ i : Fin N, ε i * (y i.succ - y i.castSucc)|) ≤
      levelOscillation N f 0 1 (k + 1) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by have h := hf.1; rwa [h0, h1] at h
  have hcomp_abs : IsCompact ((fun x : ℝ ↦ |f x|) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hf_cont.abs
  let M_f : ℝ := sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1)
  have habs_f_le : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M_f := fun x hx01 ↦
    le_csSup hcomp_abs.bddAbove ⟨x, hx01, rfl⟩
  let C_h : ℝ := ∑ i : Fin N, ε i * (y i.succ - y i.castSucc)
  have hsum_f : ∀ x ∈ Icc (0 : ℝ) 1,
      ∑ i : Fin N, ε i * f (Dynamics.fifSubMap (uniformGrid N) i x) =
        sumFunction S N x * f x + ∑ i : Fin N, ε i *
          piecewiseLinearInterp (uniformGrid N) y
            (Dynamics.fifSubMap (uniformGrid N) i x) := fun x hx01 ↦ by
    have hterm : ∀ i : Fin N,
        ε i * f (Dynamics.fifSubMap (uniformGrid N) i x) =
          |S (Dynamics.fifSubMap (uniformGrid N) i x)| * f x +
            ε i * piecewiseLinearInterp (uniformGrid N) y
              (Dynamics.fifSubMap (uniformGrid N) i x) := fun i ↦ by
      have hm := fifSubMap_uniformGrid_mem_Icc hN1 i hx01
      have hrec := isGeneralizedAffineFIF_eq_on_Icc_of_normalized hN hy0 hyN hf i hm
      rw [Dynamics.fifSubInvMap_fifSubMap hx i x] at hrec
      calc ε i * f (Dynamics.fifSubMap (uniformGrid N) i x)
          = (ε i * S (Dynamics.fifSubMap (uniformGrid N) i x)) * f x +
              ε i * piecewiseLinearInterp (uniformGrid N) y
                (Dynamics.fifSubMap (uniformGrid N) i x) := by rw [hrec]; ring
        _ = |S (Dynamics.fifSubMap (uniformGrid N) i x)| * f x +
              ε i * piecewiseLinearInterp (uniformGrid N) y
                (Dynamics.fifSubMap (uniformGrid N) i x) := by rw [hε_mul i hm]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← sumFunction_apply]
  have hsum_h_diff : ∀ {x' x'' : ℝ}, x' ∈ Icc (0 : ℝ) 1 → x'' ∈ Icc (0 : ℝ) 1 →
      (∑ i : Fin N, ε i * piecewiseLinearInterp (uniformGrid N) y
        (Dynamics.fifSubMap (uniformGrid N) i x')) -
      (∑ i : Fin N, ε i * piecewiseLinearInterp (uniformGrid N) y
        (Dynamics.fifSubMap (uniformGrid N) i x'')) = (x' - x'') * C_h := by
    intro x' x'' hx' hx''
    have heval : ∀ (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ∀ i : Fin N,
        piecewiseLinearInterp (uniformGrid N) y (Dynamics.fifSubMap (uniformGrid N) i x) =
          (1 - x) * y i.castSucc + x * y i.succ := fun x hx01 i ↦ by
      have hmem := fifSubMap_uniformGrid_mem_Icc hN1 i hx01
      have hmem' : Dynamics.fifSubMap (uniformGrid N) i x ∈
          Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
        simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hmem
      rw [piecewiseLinearInterp_eq_segmentInterp hx i hmem', segmentInterp_apply,
        fifSubMap_uniformGrid hN1, uniformGrid_apply, uniformGrid_apply]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hN_ne]; ring
    simp_rw [heval x' hx', heval x'' hx'']
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcell : ∀ j : Fin (N ^ k),
      γ_min * oscillationOn f (unitSubinterval N k j) -
        (L_γ * M_f + |C_h|) * (N : ℝ) ^ (-(k : ℤ)) ≤
      ∑ i : Fin N, oscillationOn f (dyadicSubinterval N k i j) := fun j ↦ by
    have hI_sub := unitSubinterval_subset_Icc hN1 k j
    have hI_comp : IsCompact (unitSubinterval N k j) := isCompact_subinterval N 0 1 k j
    have hI_ne := unitSubinterval_nonempty hN1 k j
    obtain ⟨x'_0, hx'_0, hmax⟩ := hI_comp.exists_isMaxOn hI_ne (hf_cont.mono hI_sub)
    obtain ⟨x''_0, hx''_0, hmin⟩ := hI_comp.exists_isMinOn hI_ne (hf_cont.mono hI_sub)
    have hosc_le : oscillationOn f (unitSubinterval N k j) ≤ f x'_0 - f x''_0 := by
      rw [oscillationOn_def]
      refine csSup_le (by
        obtain ⟨x0, hx0⟩ := hI_ne; exact ⟨0, x0, hx0, x0, hx0, by simp⟩) ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha_le : f a ≤ f x'_0 := hmax ha
      have hb_le : f b ≤ f x'_0 := hmax hb
      have ha_ge : f x''_0 ≤ f a := hmin ha
      have hb_ge : f x''_0 ≤ f b := hmin hb
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hx'01 := hI_sub hx'_0
    have hx''01 := hI_sub hx''_0
    have hdist_le : |x'_0 - x''_0| ≤ (N : ℝ) ^ (-(k : ℤ)) := by
      have hd := Metric.dist_le_diam_of_mem hI_comp.isBounded hx'_0 hx''_0
      rwa [Real.dist_eq, diam_unitSubinterval hN1 k j] at hd
    have hdiff_sum :
        ∑ i : Fin N, ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
          f (Dynamics.fifSubMap (uniformGrid N) i x''_0)) =
        sumFunction S N x'_0 * (f x'_0 - f x''_0) +
          (sumFunction S N x'_0 - sumFunction S N x''_0) * f x''_0 +
          (x'_0 - x''_0) * C_h := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsum_f x'_0 hx'01, hsum_f x''_0 hx''01]
      have hh := hsum_h_diff hx'01 hx''01
      linarith
    have herr_γ : |(sumFunction S N x'_0 - sumFunction S N x''_0) * f x''_0| ≤
        L_γ * M_f * (N : ℝ) ^ (-(k : ℤ)) := by
      rw [abs_mul]
      exact (mul_le_mul
        ((hγ_lip _ hx'01 _ hx''01).trans (mul_le_mul_of_nonneg_left hdist_le hLγ_nn))
        (habs_f_le _ hx''01) (abs_nonneg _)
        (mul_nonneg hLγ_nn (zpow_nonneg (Nat.cast_nonneg N) _))).trans_eq (by ring)
    have herr_h : |(x'_0 - x''_0) * C_h| ≤ |C_h| * (N : ℝ) ^ (-(k : ℤ)) := by
      rw [abs_mul, mul_comm |x'_0 - x''_0|]
      exact mul_le_mul_of_nonneg_left hdist_le (abs_nonneg C_h)
    have hterm_osc : ∀ i : Fin N,
        ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
          f (Dynamics.fifSubMap (uniformGrid N) i x''_0)) ≤
          oscillationOn f (dyadicSubinterval N k i j) := fun i ↦ by
      have hbdd := bddAbove_oscillationSet_of_continuousOn'
        (hf_cont.mono (dyadicSubinterval_subset_Icc hN1 k i j))
      have hm1 : Dynamics.fifSubMap (uniformGrid N) i x'_0 ∈ dyadicSubinterval N k i j := by
        rw [← image_fifSubMap_unitSubinterval hN k i j]; exact ⟨x'_0, hx'_0, rfl⟩
      have hm2 : Dynamics.fifSubMap (uniformGrid N) i x''_0 ∈ dyadicSubinterval N k i j := by
        rw [← image_fifSubMap_unitSubinterval hN k i j]; exact ⟨x''_0, hx''_0, rfl⟩
      calc ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
              f (Dynamics.fifSubMap (uniformGrid N) i x''_0))
          ≤ |ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
              f (Dynamics.fifSubMap (uniformGrid N) i x''_0))| := le_abs_self _
        _ = |f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
              f (Dynamics.fifSubMap (uniformGrid N) i x''_0)| := by
            rw [abs_mul, hε_abs i, one_mul]
        _ ≤ oscillationOn f (dyadicSubinterval N k i j) := by
            rw [oscillationOn_def]; exact le_csSup hbdd ⟨_, hm1, _, hm2, rfl⟩
    have h0_le_osc : 0 ≤ f x'_0 - f x''_0 :=
      (oscillationOn_nonneg f (unitSubinterval N k j)).trans hosc_le
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_osc i
    rw [hdiff_sum] at h1
    have h2 : γ_min * (f x'_0 - f x''_0) ≤ sumFunction S N x'_0 * (f x'_0 - f x''_0) :=
      mul_le_mul_of_nonneg_right (hγ_min x'_0 hx'01) h0_le_osc
    have h3 : γ_min * oscillationOn f (unitSubinterval N k j) ≤ γ_min * (f x'_0 - f x''_0) :=
      mul_le_mul_of_nonneg_left hosc_le hγ_nn
    have h4 := (abs_le.mp herr_γ).1
    have h5 := (abs_le.mp herr_h).1
    dsimp [M_f] at *
    have hdist_c : (L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h|) *
        (N : ℝ) ^ (-(k : ℤ)) =
        L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) * (N : ℝ) ^ (-(k : ℤ)) +
          |C_h| * (N : ℝ) ^ (-(k : ℤ)) := add_mul _ _ _
    linarith
  rw [← sum_oscillationOn_dyadicSubinterval_eq_levelOscillation hN1 f k]
  refine (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq' ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, levelOscillation_def]
  simp only [unitSubinterval_def]
  congr 1
  rw [Nat.cast_pow, ← zpow_natCast]
  calc (N : ℝ) ^ (k : ℤ) *
        ((L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h|) * (N : ℝ) ^ (-(k : ℤ)))
      = (L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h|) *
          ((N : ℝ) ^ (k : ℤ) * (N : ℝ) ^ (-(k : ℤ))) := by ring
    _ = L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h| := by
        rw [← zpow_add₀ hN_ne, add_neg_cancel, zpow_zero, mul_one]

/-- Theorem  and Remark : assume `(A1)`–`(A6)` with
$y_0 = y_N = 0$, $\gamma_* > 1$, and $\gamma$ Lipschitz on $[0, 1]$ with constant $\lambda'$.
If there exists $k_0 \ge 1$ such that
$O_{k_0}(f, [0, 1]) > \lambda' M_f / (\gamma_* - 1)$, where
$M_f = \sup_{x \in [0, 1]} |f(x)|$, then
$\dim_B \Gamma f = 1 + \frac{\log \rho_S}{\log N}$. -/
theorem coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    {lam lam' : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hgamma_lip : IsLipschitzOnIcc (sumFunction S N) 0 1 lam')
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    (hgamma_gt1 : 1 < sumFunctionInf S N)
    {k₀ : ℕ}
    (hosc₀ : lam' * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) / (sumFunctionInf S N - 1) <
      levelOscillation N f 0 1 k₀) :
    coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N ∧
    coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hCh0 : ∑ i : Fin N, (1 : ℝ) * (y i.succ - y i.castSucc) = 0 := by
    simp only [one_mul]
    rw [Fin.sum_univ_succ_sub_castSucc, hy0, hyN, sub_self]
  have hγ_inf_le : ∀ x ∈ Icc (0 : ℝ) 1, sumFunctionInf S N ≤ sumFunction S N x := fun x hx ↦ by
    rw [sumFunctionInf_def]
    exact csInf_le (isCompact_Icc.image_of_continuousOn
      (continuousOn_sumFunction hN1 hS.continuousOn)).bddBelow ⟨x, hx, rfl⟩
  let γ_star : ℝ := sumFunctionInf S N
  let M_f : ℝ := sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1)
  let c : ℝ := lam' * M_f / (γ_star - 1)
  let δ : ℝ := levelOscillation N f 0 1 k₀ - c
  have hδ_pos : 0 < δ := sub_pos.mpr hosc₀
  have hγ_sub_ne : γ_star - 1 ≠ 0 := (sub_pos.mpr hgamma_gt1).ne'
  have hiter : ∀ m : ℕ, c + γ_star ^ m * δ ≤ levelOscillation N f 0 1 (k₀ + m) := by
    intro m
    induction m with
    | zero => dsimp [δ]; ring_nf; exact le_rfl
    | succ m ih =>
      have hstep := levelOscillation_succ_ge_of_sign_weights (ε := fun _ ↦ 1) hN hy0 hyN hf
        (fun _ ↦ by norm_num)
        (fun i {u} hu ↦ by
          have hu01 : u ∈ Icc (0 : ℝ) 1 :=
            Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
              ((div_le_one (Nat.cast_pos.mpr hN1)).mpr
                (by exact_mod_cast (i.isLt : i.val + 1 ≤ N))) hu
          rw [one_mul, abs_of_pos (hS_pos u hu01)])
        (zero_lt_one.trans hgamma_gt1).le hgamma_lip.1.le hγ_inf_le hgamma_lip.2 (k₀ + m)
      rw [hCh0, abs_zero, add_zero, Nat.add_assoc] at hstep
      have hc_id : γ_star * c - lam' * M_f = c := by dsimp [c]; field_simp [hγ_sub_ne]; ring
      have hpow : c + γ_star ^ (m + 1) * δ =
          γ_star * (c + γ_star ^ m * δ) - lam' * M_f := by
        rw [pow_succ']; linarith [hc_id]
      have hmul : γ_star * (c + γ_star ^ m * δ) ≤
          γ_star * levelOscillation N f 0 1 (k₀ + m) :=
        mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hgamma_gt1).le
      dsimp [γ_star, M_f] at *
      linarith
  have hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop := by
    have hsub_tend : Tendsto (fun m : ℕ ↦ c + γ_star ^ m * δ) atTop atTop := by
      change Tendsto (fun m : ℕ ↦ c + sumFunctionInf S N ^ m * δ) atTop atTop
      exact Filter.Tendsto.add_atTop tendsto_const_nhds
        ((tendsto_pow_atTop_atTop_of_one_lt hgamma_gt1).atTop_mul_const hδ_pos)
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hsub_tend.eventually (eventually_ge_atTop b))
    refine Filter.eventually_atTop.mpr ⟨k₀ + m₀, fun n hn ↦ ?_⟩
    have hm := hm₀ (n - k₀) (by omega)
    have hidx : k₀ + (n - k₀) = n := Nat.add_sub_cancel' (by omega)
    have hle := hiter (n - k₀)
    rw [hidx] at hle
    exact hm.trans hle
  have hρ_gt1 : 1 < verticalSpectralRadius S N :=
    hgamma_gt1.trans_le (sumFunctionInf_le_verticalSpectralRadius hN hS hS_pos)
  exact (coordBoxDim_graphOn_eq_of_normalized hN hy0 hyN hS hS_pos hf).1 ⟨hosc_inf, hρ_gt1⟩

/-- Theorem  specialized to $\lambda' = \lambda_S$ (the Lipschitz
constant of $S$ on $[0, 1]$). -/
theorem coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one_lipS {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    (hgamma_gt1 : 1 < sumFunctionInf S N)
    {k₀ : ℕ}
    (hosc₀ : lam * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) / (sumFunctionInf S N - 1) <
      levelOscillation N f 0 1 k₀) :
    coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N ∧
    coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N :=
  coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one hN hy0 hyN hS hS_pos
    (isLipschitzOnIcc_sumFunction_of_isLipschitzOnIcc hN hS) hf hgamma_gt1 hosc₀

private lemma eqOn_zero_of_isGeneralizedAffineFIF_zero_nodes {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy_zero : ∀ k : Fin (N + 1), y k = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    EqOn f (fun _ ↦ 0) (Icc (0 : ℝ) 1) := by
  have : NeZero N := ⟨by omega⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hzero_fif : IsGeneralizedAffineFIF (uniformGrid N) y S (fun _ ↦ 0) := by
    refine ⟨continuousOn_const, fun k ↦ (hy_zero k).symm, fun i u hu ↦ ?_⟩
    have hu' : Dynamics.fifSubMap (uniformGrid N) i u ∈
        Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
      rw [h0, h1] at hu
      have hm := fifSubMap_uniformGrid_mem_Icc (by omega) i hu
      simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hm
    have hh0 : piecewiseLinearInterp (uniformGrid N) y
        (Dynamics.fifSubMap (uniformGrid N) i u) = 0 := by
      rw [piecewiseLinearInterp_eq_segmentInterp hx i hu', segmentInterp_apply,
        hy_zero i.castSucc, hy_zero i.succ]
      simp
    have hb0 : Dynamics.fifBoundaryInterp (uniformGrid N) y u = 0 := by
      rw [Dynamics.fifBoundaryInterp_apply, hy_zero 0, hy_zero (Fin.last N)]; simp
    simp [generalizedAffineMap_apply, hh0, hb0]
  have hS_cont' : ContinuousOn S (Icc (uniformGrid N 0) (uniformGrid N (Fin.last N))) := by
    rw [h0, h1]; exact hS.continuousOn
  have hS_vc' : IsVerticallyContractiveOnIcc S (uniformGrid N 0) (uniformGrid N (Fin.last N)) := by
    rw [h0, h1]; exact hS_vc
  have heq := (eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF hx hS_cont' hS_vc' hf).trans
    (eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF hx hS_cont' hS_vc' hzero_fif).symm
  rwa [h0, h1] at heq

private lemma levelOscillation_succ_le_const_sum_add {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ∃ beta ≥ 0, ∀ k : ℕ,
      levelOscillation N f 0 1 (k + 1) ≤ gamma0 * levelOscillation N f 0 1 k + beta := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨beta, hbeta_nn, hbeta⟩ := oscillationOn_sub_abs_mul_le hN hy0 hyN hS hf
  refine ⟨beta, hbeta_nn, fun k ↦ ?_⟩
  have hcell : ∀ j : Fin (N ^ k),
      ∑ i : Fin N, oscillationOn f (dyadicSubinterval N k i j) ≤
        gamma0 * oscillationOn f (unitSubinterval N k j) + beta * (N : ℝ) ^ (-(k : ℤ)) := fun j ↦ by
    let x_j : ℝ := ((j : ℝ) + 1 / 2) / (N : ℝ) ^ k
    have hx_j_mem : x_j ∈ unitSubinterval N k j := by
      rw [unitSubinterval_def, subinterval_def, mem_Icc]
      simp only [zero_add, sub_zero, mul_one]
      have hpow_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN_pos k
      exact ⟨div_le_div_of_nonneg_right (by linarith) hpow_pos.le,
        div_le_div_of_nonneg_right (by linarith) hpow_pos.le⟩
    have hx_j_01 : x_j ∈ Icc (0 : ℝ) 1 := unitSubinterval_subset_Icc hN1 k j hx_j_mem
    have hterm : ∀ i : Fin N,
        oscillationOn f (dyadicSubinterval N k i j) ≤
          |S (Dynamics.fifSubMap (uniformGrid N) i x_j)| *
            oscillationOn f (unitSubinterval N k j) +
            beta * (N : ℝ) ^ (-(k + 1 : ℤ)) := fun i ↦ by
      have ht_mem : Dynamics.fifSubMap (uniformGrid N) i x_j ∈ dyadicSubinterval N k i j := by
        rw [← image_fifSubMap_unitSubinterval hN k i j]; exact ⟨x_j, hx_j_mem, rfl⟩
      have h1 := oscillationOn_dyadicSubinterval_sub_le hN hbeta k i j ht_mem
      linarith [(abs_le.mp h1).2]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← sumFunction_apply, hconst x_j hx_j_01,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hz : -(k + 1 : ℤ) = (-1 : ℤ) + (-(k : ℤ)) := by ring
    rw [hz, zpow_add₀ hN_ne, zpow_neg_one]; field_simp [hN_ne]
  rw [← sum_oscillationOn_dyadicSubinterval_eq_levelOscillation hN1 f k]
  refine (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, levelOscillation_def]
  simp only [unitSubinterval_def]
  congr 1
  rw [Nat.cast_pow, ← zpow_natCast]
  calc
    (N : ℝ) ^ (k : ℤ) * (beta * (N : ℝ) ^ (-(k : ℤ))) =
        beta * ((N : ℝ) ^ (k : ℤ) * (N : ℝ) ^ (-(k : ℤ))) := by ring
    _ = beta := by rw [← zpow_add₀ hN_ne, add_neg_cancel, zpow_zero, mul_one]

/-- Remark : when $S$ is steady on $[0, 1]$ (`IsSteadyOnIcc S N`) and
$\gamma(x) \equiv \gamma_0$ on $[0, 1]$, $\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$
if $\gamma_0 > 1$ and $\lim_{p \to \infty} O_p(f, [0, 1]) = \infty$, and $\dim_B \Gamma f = 1$
otherwise. -/
theorem coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_steady : IsSteadyOnIcc S N)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ Tendsto (levelOscillation N f 0 1) atTop atTop) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ Tendsto (levelOscillation N f 0 1) atTop atTop) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_cont := continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid hN hf
  have hbdd_gr : Bornology.IsBounded (graphOn 0 1 f) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf_cont)).isBounded
  have hne_gr : (graphOn 0 1 f).Nonempty := ⟨(0, f 0), 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hγ_nn : 0 ≤ gamma0 := by
    rw [← hconst 0 (left_mem_Icc.mpr zero_le_one), sumFunction_apply]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨beta, hbeta_nn, hup_rec⟩ :=
    levelOscillation_succ_le_const_sum_add hN hy0 hyN hS hf hconst
  obtain ⟨M_osc, hM_osc⟩ := log_levelOscillation_div_bounded' hN hf_cont
  have hlow1 : 1 ≤ coordLowerBoxDim (graphOn 0 1 f) :=
    one_le_coordLowerBoxDim_graphOn zero_lt_one hf_cont
  have hmid := coordLowerBoxDim_le_coordUpperBoxDim hbdd_gr hne_gr
  refine ⟨?_, ?_⟩
  · rintro ⟨hγ_gt1, hosc_inf⟩
    have hsub_ne : gamma0 - 1 ≠ 0 := (sub_pos.mpr hγ_gt1).ne'
    have hup_iter : ∀ k : ℕ, levelOscillation N f 0 1 k ≤
        gamma0 ^ k * (levelOscillation N f 0 1 0 + beta / (gamma0 - 1)) -
          beta / (gamma0 - 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hrem : gamma0 * (beta / (gamma0 - 1)) - beta = beta / (gamma0 - 1) := by
          field_simp [hsub_ne]; ring
        have hmul := mul_le_mul_of_nonneg_left ih hγ_nn
        rw [mul_sub, ← mul_assoc, ← pow_succ'] at hmul
        linarith [hup_rec k]
    have hup_dim : coordUpperBoxDim (graphOn 0 1 f) ≤ 1 + Real.log gamma0 / Real.log N := by
      let C₀ : ℝ := levelOscillation N f 0 1 0 + beta / (gamma0 - 1) + 1
      have hC₀_pos : 0 < C₀ := by
        dsimp [C₀]
        linarith [levelOscillation_nonneg N f 0 1 0, div_nonneg hbeta_nn (sub_pos.mpr hγ_gt1).le]
      have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
          (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
            (((k + 1 : ℕ) : ℝ) * Real.log N)) :=
        IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
          div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]))
            (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le)⟩
      let ub : ℕ → ℝ := fun k ↦
        Real.log C₀ / (((k + 1 : ℕ) : ℝ) * Real.log N) + Real.log gamma0 / Real.log N
      have hub_tend : Tendsto ub atTop (𝓝 (Real.log gamma0 / Real.log N)) := by
        change Tendsto (fun k : ℕ ↦
          Real.log C₀ / (((k + 1 : ℕ) : ℝ) * Real.log N) + Real.log gamma0 / Real.log N)
          atTop (𝓝 (Real.log gamma0 / Real.log N))
        simpa only [Function.comp_def, zero_add] using
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
              hlogN_pos)).add tendsto_const_nhds
      have hub_bdd : IsBoundedUnder (· ≤ ·) atTop ub :=
        ⟨Real.log gamma0 / Real.log N + 1,
          eventually_map.mpr (((tendsto_order.1 hub_tend).2 _ (by linarith)).mono fun _ h ↦ h.le)⟩
      have hlim_le : limsup (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
          (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ Real.log gamma0 / Real.log N := by
        have h1 := limsup_le_limsup (Eventually.of_forall fun k ↦ by
          have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
            mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
          have hpow1 : (1 : ℝ) ≤ gamma0 ^ (k + 1) := one_le_pow₀ hγ_gt1.le
          have hc_nn : 0 ≤ beta / (gamma0 - 1) := div_nonneg hbeta_nn (sub_pos.mpr hγ_gt1).le
          have harg : levelOscillation N f 0 1 (k + 1) + 1 ≤ gamma0 ^ (k + 1) * C₀ := by
            dsimp [C₀]; nlinarith [hup_iter (k + 1)]
          have hlog_le := Real.log_le_log
            (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]) harg
          rw [Real.log_mul (pow_pos (zero_lt_one.trans hγ_gt1) (k + 1)).ne' hC₀_pos.ne',
            Real.log_pow] at hlog_le
          refine (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_eq ?_
          have hne_k1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          dsimp [ub]; field_simp [hne_k1, hlogN_pos.ne']; ring) hcobdd hub_bdd
        rwa [hub_tend.limsup_eq] at h1
      linarith [upperBoxDim_graphOn_le_limsup_levelOscillation hN hf_cont]
    have hlow_dim : 1 + Real.log gamma0 / Real.log N ≤ coordLowerBoxDim (graphOn 0 1 f) := by
      classical
      let ε : Fin N → ℝ := fun i ↦
        if ∀ u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), 0 ≤ S u then 1 else -1
      have hε_abs : ∀ i : Fin N, |ε i| = 1 := fun i ↦ by dsimp [ε]; split_ifs <;> norm_num
      have hε_mul : ∀ (i : Fin N) {u : ℝ},
          u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → ε i * S u = |S u| :=
        fun i {u} hu ↦ by
          dsimp [ε]; split_ifs with hpos
          · rw [one_mul, abs_of_nonneg (hpos u hu)]
          · rcases hS_steady i with hp | hn
            · exact absurd hp hpos
            · rw [neg_one_mul, abs_of_nonpos (hn u hu)]
      let C_h : ℝ := ∑ i : Fin N, ε i * (y i.succ - y i.castSucc)
      let c : ℝ := |C_h| / (gamma0 - 1)
      obtain ⟨k₀, hk₀_gt⟩ := Filter.eventually_atTop.mp
        (hosc_inf.eventually (eventually_gt_atTop (c + 1)))
      have hk₀ : c < levelOscillation N f 0 1 k₀ := by linarith [hk₀_gt k₀ le_rfl]
      let δ : ℝ := levelOscillation N f 0 1 k₀ - c
      have hδ_pos : 0 < δ := sub_pos.mpr hk₀
      have hiter : ∀ m : ℕ, c + gamma0 ^ m * δ ≤ levelOscillation N f 0 1 (k₀ + m) := by
        intro m
        induction m with
        | zero => dsimp [δ]; ring_nf; exact le_rfl
        | succ m ih =>
          have hstep := levelOscillation_succ_ge_of_sign_weights hN hy0 hyN hf
            hε_abs hε_mul hγ_nn le_rfl
            (fun x hx01 ↦ (hconst x hx01).ge)
            (fun x' hx' x'' hx'' ↦ by rw [hconst x' hx', hconst x'' hx'']; simp) (k₀ + m)
          rw [zero_mul, zero_add, Nat.add_assoc] at hstep
          have hc_id : gamma0 * c - |C_h| = c := by dsimp [c]; field_simp [hsub_ne]; ring
          have hpow : c + gamma0 ^ (m + 1) * δ =
              gamma0 * (c + gamma0 ^ m * δ) - |C_h| := by
            rw [pow_succ']; linarith [hc_id]
          have hmul : gamma0 * (c + gamma0 ^ m * δ) ≤
              gamma0 * levelOscillation N f 0 1 (k₀ + m) :=
            mul_le_mul_of_nonneg_left ih hγ_nn
          dsimp [C_h] at *
          linarith
      let d : ℕ := k₀
      set a : ℕ → ℝ := fun n ↦
        Real.log (levelOscillation N f 0 1 (n + 1) + 1) / (((n + 1 : ℕ) : ℝ) * Real.log N)
      refine (lowerBoxDim_graphOn_ge_liminf_levelOscillation hN hf_cont).trans' ?_
      rw [liminf_nat_shift_clean hM_osc d]
      have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ a (n + d)) :=
        IsBoundedUnder.isCoboundedUnder_ge
          ⟨M_osc, eventually_map.mpr (Eventually.of_forall fun n ↦ (hM_osc (n + d)).2)⟩
      let lb : ℕ → ℝ := fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) * Real.log gamma0 + Real.log δ) /
          (((n + d + 1 : ℕ) : ℝ) * Real.log N)
      have hlb_tend : Tendsto lb atTop (𝓝 (Real.log gamma0 / Real.log N)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
          have hrew : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ)) =
              fun n : ℕ ↦ 1 - (d : ℝ) / ((n + d + 1 : ℕ) : ℝ) := by
            ext n
            have hden : (n : ℝ) + (d : ℝ) + 1 ≠ 0 := by
              exact_mod_cast Nat.succ_ne_zero (n + d)
            push_cast; field_simp [hden]; ring
          rw [hrew]
          simpa only [Function.comp_def, Nat.add_assoc, sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (d : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (d + 1))))
        have h2 : Tendsto (fun n : ℕ ↦ Real.log δ / (((n + d + 1 : ℕ) : ℝ) * Real.log N))
            atTop (𝓝 0) :=
          (tendsto_const_nhds (x := Real.log δ)).div_atTop
            ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (d + 1))).atTop_mul_const
              hlogN_pos)
        have h3 := (h1.mul (tendsto_const_nhds (x := Real.log gamma0 / Real.log N))).add h2
        rw [one_mul, add_zero] at h3
        refine h3.congr fun n ↦ ?_
        dsimp [lb]
        have hden : ((n + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hden, hlogN_pos.ne']
      have hlb_le : ∀ n : ℕ, lb n ≤ a (n + d) := fun n ↦ by
        dsimp [lb, d, a]
        have hidx : n + k₀ + 1 = k₀ + (n + 1) := by omega
        rw [hidx]
        have hden_pos : 0 < ((k₀ + (n + 1) : ℕ) : ℝ) * Real.log N :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hlogN_pos
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hc_nn : 0 ≤ c := div_nonneg (abs_nonneg _) (sub_pos.mpr hγ_gt1).le
        have hpos1 : 0 < gamma0 ^ (n + 1) * δ :=
          mul_pos (pow_pos (zero_lt_one.trans hγ_gt1) (n + 1)) hδ_pos
        rw [← Real.log_pow,
          ← Real.log_mul (pow_pos (zero_lt_one.trans hγ_gt1) (n + 1)).ne' hδ_pos.ne']
        exact Real.log_le_log hpos1 (by linarith [hiter (n + 1)])
      have hle_liminf : Real.log gamma0 / Real.log N ≤ liminf (fun n : ℕ ↦ a (n + d)) atTop := by
        refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
        refine le_liminf_of_le hcobdd ?_
        exact (((tendsto_order.1 hlb_tend).1 y hy).mono fun n hn ↦ hn.le.trans (hlb_le n))
      dsimp [a] at hle_liminf
      linarith
    exact ⟨le_antisymm (hmid.trans hup_dim) hlow_dim,
      le_antisymm hup_dim (hlow_dim.trans hmid)⟩
  · intro hnot
    have hup1 : coordUpperBoxDim (graphOn 0 1 f) ≤ 1 := by
      by_cases hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop
      · have hγ_le1 : gamma0 ≤ 1 := by
          by_contra hgt; exact hnot ⟨lt_of_not_ge hgt, hosc_inf⟩
        have hiter1 : ∀ k : ℕ,
            levelOscillation N f 0 1 k ≤ levelOscillation N f 0 1 0 + (k : ℝ) * beta := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hstep := hup_rec k
            have hosc_nn := levelOscillation_nonneg N f 0 1 k
            push_cast; nlinarith
        have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
            (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
              (((k + 1 : ℕ) : ℝ) * Real.log N)) :=
          IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
            div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]))
              (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le)⟩
        let C₁ : ℝ := levelOscillation N f 0 1 0 + beta + 1
        have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith [levelOscillation_nonneg N f 0 1 0]
        let ub : ℕ → ℝ := fun k ↦
          Real.log C₁ / (((k + 1 : ℕ) : ℝ) * Real.log N) +
            (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log N
        have hub_tend : Tendsto ub atTop (𝓝 0) := by
          change Tendsto (fun k : ℕ ↦
            Real.log C₁ / (((k + 1 : ℕ) : ℝ) * Real.log N) +
              (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log N) atTop (𝓝 0)
          have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          simpa only [Function.comp_def, add_zero, zero_div] using
            (tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
                hlogN_pos)).add
              ((hlog_div.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).div_const _)
        have hub_bdd : IsBoundedUnder (· ≤ ·) atTop ub :=
          ⟨1, eventually_map.mpr (((tendsto_order.1 hub_tend).2 1 zero_lt_one).mono fun _ h ↦ h.le)⟩
        have hlim_le : limsup (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
            (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ 0 := by
          have h1 := limsup_le_limsup (Eventually.of_forall fun k ↦ by
            have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
              mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
            have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            have hO0_nn := levelOscillation_nonneg N f 0 1 0
            have harg : levelOscillation N f 0 1 (k + 1) + 1 ≤
                ((k + 1 : ℕ) : ℝ) * C₁ := by
              dsimp [C₁]; nlinarith [hiter1 (k + 1)]
            have hlog_le := Real.log_le_log
              (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]) harg
            rw [Real.log_mul hk1_pos.ne' hC₁_pos.ne'] at hlog_le
            refine (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_eq ?_
            dsimp [ub]; rw [add_div, div_div]; ring) hcobdd hub_bdd
          rwa [hub_tend.limsup_eq] at h1
        linarith [upperBoxDim_graphOn_le_limsup_levelOscillation hN hf_cont]
      · exact upperBoxDim_graphOn_le_one_of_not_tendsto_levelOscillation hN hf_cont hosc_inf
    exact ⟨le_antisymm (hmid.trans hup1) hlow1, le_antisymm hup1 (hlow1.trans hmid)⟩

/-- Barnsley–Massopust nonnegative-scaling case noted in Remark : when
$S(x) \ge 0$ on $[0, 1]$ and $\gamma(x) \equiv \gamma_0$ on $[0, 1]$,
$\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$ if $\gamma_0 > 1$ and the interpolation
points are not collinear ($\exists k, y_k \ne 0$), and $\dim_B \Gamma f = 1$ otherwise. -/
theorem coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ S x)
    (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hN1 : 1 ≤ N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by have h := hf.1; rwa [h0, h1] at h
  have hpart : ∀ i : Fin N, Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ⊆ Icc (0 : ℝ) 1 :=
    fun i ↦ Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
      ((div_le_one (Nat.cast_pos.mpr hN1)).mpr (by exact_mod_cast (i.isLt : i.val + 1 ≤ N)))
  have hmain := coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const
    hN hy0 hyN hS (fun i ↦ Or.inl fun x hx_i ↦ hS_nn x (hpart i hx_i)) hf hconst
  refine ⟨?_, ?_⟩
  · rintro ⟨hγ_gt1, ⟨k₁, hyk₁⟩⟩
    have hCh0 : ∑ i : Fin N, (1 : ℝ) * (y i.succ - y i.castSucc) = 0 := by
      simp only [one_mul]; rw [Fin.sum_univ_succ_sub_castSucc, hy0, hyN, sub_self]
    have hrec_ge : ∀ k : ℕ,
        gamma0 * levelOscillation N f 0 1 k ≤ levelOscillation N f 0 1 (k + 1) := fun k ↦ by
      have hstep := levelOscillation_succ_ge_of_sign_weights (ε := fun _ ↦ 1) hN hy0 hyN hf
        (fun _ ↦ by norm_num)
        (fun i {u} hu ↦ by rw [one_mul, abs_of_nonneg (hS_nn u (hpart i hu))])
        (zero_lt_one.trans hγ_gt1).le le_rfl (fun x hx01 ↦ (hconst x hx01).ge)
        (fun x' hx' x'' hx'' ↦ by rw [hconst x' hx', hconst x'' hx'']; simp) k
      rwa [zero_mul, hCh0, abs_zero, add_zero, sub_zero] at hstep
    have hosc0_pos : 0 < levelOscillation N f 0 1 0 := by
      rw [levelOscillation_def, ← Equiv.sum_comp (finCongr (pow_zero N)).symm, Fin.sum_univ_one]
      simp only [subinterval_def, finCongr_symm_apply, CharP.cast_eq_zero, pow_zero, div_one,
        zero_mul, add_zero, sub_zero, zero_add, one_mul, oscillationOn_def]
      refine lt_of_lt_of_le (abs_pos.mpr hyk₁) ?_
      have hk₁_mem : uniformGrid N k₁ ∈ Icc (0 : ℝ) 1 := by
        rw [← h0, ← h1]; exact ⟨hx.monotone (Fin.zero_le k₁), hx.monotone (Fin.le_last k₁)⟩
      have hdiff_eq : |f (uniformGrid N k₁) - f (uniformGrid N 0)| = |y k₁| := by
        rw [hf.2.1 k₁, hf.2.1 0, hy0, sub_zero]
      rw [← hdiff_eq]
      exact le_csSup (bddAbove_oscillationSet_of_continuousOn' hf_cont)
        ⟨_, hk₁_mem, _, by rw [h0]; exact left_mem_Icc.mpr zero_le_one, rfl⟩
    have hpow_ge : ∀ k : ℕ,
        gamma0 ^ k * levelOscillation N f 0 1 0 ≤ levelOscillation N f 0 1 k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hγ_gt1).le).trans (hrec_ge k)
    have hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop := by
      have hpow_tend := (tendsto_pow_atTop_atTop_of_one_lt hγ_gt1).atTop_mul_const hosc0_pos
      refine Filter.tendsto_atTop.mpr fun b ↦ ?_
      obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hpow_tend.eventually (eventually_ge_atTop b))
      exact Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hk₀ k hk).trans (hpow_ge k)⟩
    exact hmain.1 ⟨hγ_gt1, hosc_inf⟩
  · intro hnot
    by_cases hγ_gt1 : 1 < gamma0
    · have hy_zero : ∀ k : Fin (N + 1), y k = 0 := fun k ↦ by
        by_contra hyk; exact hnot ⟨hγ_gt1, ⟨k, hyk⟩⟩
      have hf0 := eqOn_zero_of_isGeneralizedAffineFIF_zero_nodes hN hy_zero hS hS_vc hf
      have hosc_zero : ∀ n : ℕ, levelOscillation N f 0 1 n = 0 := fun n ↦
        Finset.sum_eq_zero fun j _ ↦ by
          rw [oscillationOn_def]
          have hset : {d : ℝ | ∃ x' ∈ subinterval N 0 1 n j,
              ∃ x'' ∈ subinterval N 0 1 n j, |f x' - f x''| = d} = {0} :=
            Set.Subset.antisymm
              (fun d ⟨a, ha, b, hb, hd⟩ ↦ by
                have hsub := subinterval_subset_Icc' hN1 zero_le_one n j
                simp [← hd, hf0 (hsub ha), hf0 (hsub hb)])
              (Set.singleton_subset_iff.mpr (by
                obtain ⟨a, ha⟩ := subinterval_nonempty hN1 zero_le_one n j
                exact ⟨a, ha, a, ha, by simp⟩))
          rw [hset, csSup_singleton]
      have hnot_inf : ¬ Tendsto (levelOscillation N f 0 1) atTop atTop := fun hinf ↦ by
        obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hinf.eventually (eventually_gt_atTop (1 : ℝ)))
        linarith [hn n le_rfl, hosc_zero n]
      exact hmain.2 (fun h ↦ hnot_inf h.2)
    · exact hmain.2 (fun h ↦ hγ_gt1 h.1)

/-- Corollary : assume `(A1)`–`(A6)` with $y_0 = y_N = 0$ and
$\gamma(x) \equiv \gamma_0$ on $[0, 1]$. If $\gamma_0 > 1$ and the interpolation points
$\{(k/N, y_k)\}_{k=0}^N$ are not collinear ($\exists k, y_k \ne 0$), then
$\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$; otherwise $\dim_B \Gamma f = 1$. -/
theorem coordBoxDim_graphOn_eq_of_sumFunction_const {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) :=
  coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const
    hN hy0 hyN hS (fun x hx ↦ (hS_pos x hx).le) hS_vc hf hconst

end SufficientConditionAndConstantSum

end Papers.arxiv_2208_04126
