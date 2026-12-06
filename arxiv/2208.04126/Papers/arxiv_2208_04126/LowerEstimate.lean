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
# Lower Box Dimension Estimate (Section 4.3)

Establishes the lower oscillation bound (Lemma 4.7) and the lower box dimension
theorem (Theorem 4.8) for normalized generalized affine fractal interpolation functions.

## Main declarations

- `Papers.arxiv_2208_04126.exists_levelOscillationVec_ge`: Lemma 4.7.
- `Papers.arxiv_2208_04126.one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn`:
  Theorem 4.8.

## Source correspondence

- `FIF-JR.tex`:
  - Section 4.3 (`lines 993–1144`): Lemma 4.7 (`lem:limit_o`) and Theorem 4.8 (`th:lower`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped Matrix Topology

/-! ### Lower Oscillation Vector Bound and Theorem 4.8 (Section 4.3) -/

section LowerBoxDimensionEstimate

private lemma subinterval_endpoints_le' {N : ℕ} {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) :
    a + (j : ℝ) / (N : ℝ) ^ k * (b - a) ≤ a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a) := by
  have hfrac : (j : ℝ) / (N : ℝ) ^ k ≤ ((j : ℝ) + 1) / (N : ℝ) ^ k :=
    div_le_div_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) k)
  linarith [mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hab)]

lemma subinterval_subset_Icc' {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) : subinterval N a b k j ⊆ Icc a b := by
  rw [subinterval_def]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hj_nonneg : 0 ≤ (j : ℝ) / (N : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hNk_pos.le
  have hj_le_one : ((j : ℝ) + 1) / (N : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hNk_pos]; exact_mod_cast (j.isLt : j.val + 1 ≤ N ^ k)
  exact Icc_subset_Icc (by linarith [mul_nonneg hj_nonneg (sub_nonneg.mpr hab)])
    (by linarith [mul_le_of_le_one_left (sub_nonneg.mpr hab) hj_le_one])

lemma bddAbove_oscillationSet_of_continuousOn' {g : ℝ → ℝ} {a b : ℝ}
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

/-- Lemma 4.7: assume `(A1)`–`(A6)` with $y_0 = y_N = 0$. If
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

lemma liminf_nat_shift_clean {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, 0 ≤ a k ∧ a k ≤ M) (d : ℕ) :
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

lemma log_levelOscillation_div_bounded' {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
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

lemma continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} {S f : ℝ → ℝ} (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    ContinuousOn f (Icc (0 : ℝ) 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hcont := hf.1; rwa [h0, h1] at hcont

/-- Theorem 4.8: assume `(A1)`–`(A6)` with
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

end Papers.arxiv_2208_04126
