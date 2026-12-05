module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import Papers.arxiv_2210_00805.GradientDescent
public import Papers.arxiv_2210_00805.GradientDescentMeasurability
public import Papers.arxiv_2210_00805.OneNeuron

import all Papers.arxiv_2210_00805.GradientDescent
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel Measurability of Piecewise-Affine Region Counts

Countable rational-secant characterization and Borel measurability of `affinePieceCount` along
1D intervals `[0, c]` for continuous piecewise-affine stochastic processes, specialized to
single-step perturbed gradient descent updates (`gdUpdateStep`) and full training sequences
(`gdTrainSeq`) in Karner, Kazeev, and Petersen (`arXiv:2210.00805v4`).

## Main declarations

- `measurable_affinePieceCount_of_continuousOn`: Borel measurability of
  `a ↦ affinePieceCount (F a) (Set.Icc 0 c)` for continuous finite-breakpoint families `F`.
- `measurable_affinePieceCount_ann_family`: Borel measurability for fixed-architecture ANN families.
- `measurable_affinePieceCount_gdUpdateStep`: Borel measurability of the single-step affine
  piece count on `StepSampleSpace Φ`.
- `measurable_deriv_of_differentiable`, `squareLoss_deriv_measurable`: Borel measurability of
  loss derivatives.
- `measurable_gdTrainSeq_layerWeight_layerBias`, `measurable_affinePieceCount_gdTrainSeq`: Borel
  measurability of weights, biases, and affine piece counts for `gdTrainSeq` on
  `FullSampleSpace Φ`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory

section PieceCountMeasurability

private abbrev QBox (c : ℝ) : Type :=
  {q : ℚ × ℚ // (0 : ℝ) ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) < (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ c}

private lemma nonempty_qbox {c : ℝ} (hc : 0 < c) : Nonempty (QBox c) := by
  obtain ⟨q₁, hq₁_pos, hq₁_lt⟩ := exists_rat_btwn hc
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn hq₁_lt
  exact ⟨⟨(q₁, q₂), hq₁_pos.le, by exact_mod_cast hq₂_gt, hq₂_lt.le⟩⟩

private lemma affineMap_real_apply (A : ℝ →ᵃ[ℝ] ℝ) (t : ℝ) : A t = A 0 + t * A.linear 1 := by
  have h : A.linear t = A t - A 0 := by
    simpa [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub A t 0
  have hlin : A.linear t = t * A.linear 1 := by
    conv_lhs => rw [show t = t • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
  linarith

private lemma continuous_affineMap_real (A : ℝ →ᵃ[ℝ] ℝ) : Continuous A := by
  rw [show (A : ℝ → ℝ) = fun t ↦ A 0 + t * A.linear 1 from funext (affineMap_real_apply A)]
  fun_prop

private lemma affineMap_real_eq_of_ne {A B : ℝ →ᵃ[ℝ] ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hx : A x = B x) (hy : A y = B y) : A = B := by
  have hAx := affineMap_real_apply A x
  have hAy := affineMap_real_apply A y
  have hBx := affineMap_real_apply B x
  have hBy := affineMap_real_apply B y
  have hs : A.linear 1 = B.linear 1 := mul_left_cancel₀ (sub_ne_zero.mpr hxy.symm) (by linarith)
  rw [hs] at hAx
  have h0 : A 0 = B 0 := by linarith
  ext t
  rw [affineMap_real_apply A t, affineMap_real_apply B t, hs, h0]

private lemma eqOn_Icc_of_Ioo_real {f g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Set.Icc u v)) (hg : ContinuousOn g (Set.Icc u v))
    (heq : Set.EqOn f g (Set.Ioo u v)) : Set.EqOn f g (Set.Icc u v) := by
  have hclosed : IsClosed {t ∈ Set.Icc u v | f t = g t} := by
    rw [show {t ∈ Set.Icc u v | f t = g t} = Set.Icc u v ∩ (fun t ↦ f t - g t) ⁻¹' {0} by
      ext t; simp [sub_eq_zero]]
    exact (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcl := hclosed.closure_subset_iff.mpr (fun t ht ↦ ⟨Set.Ioo_subset_Icc_self ht, heq ht⟩)
  rw [closure_Ioo huv.ne] at hcl
  exact fun t ht ↦ (hcl ht).2

private noncomputable def secantAffineMap (g : ℝ → ℝ) (p q : ℚ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := g p + ((g q - g p) / ((q : ℝ) - (p : ℝ))) * (t - (p : ℝ))
  linear := ((g q - g p) / ((q : ℝ) - (p : ℝ))) • LinearMap.id
  map_vadd' v t := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

private lemma secantAffineMap_apply (g : ℝ → ℝ) (p q : ℚ) (t : ℝ) :
    secantAffineMap g p q t = g p + ((g q - g p) / ((q : ℝ) - (p : ℝ))) * (t - (p : ℝ)) := rfl

private lemma secantAffineMap_left (g : ℝ → ℝ) (p q : ℚ) :
    secantAffineMap g p q p = g p := by
  simp [secantAffineMap_apply]

private lemma secantAffineMap_right (g : ℝ → ℝ) {p q : ℚ} (hpq : p ≠ q) :
    secantAffineMap g p q q = g q := by
  have hne : (q : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
  rw [secantAffineMap_apply]
  field_simp [hne]
  ring

private noncomputable def bpGridMeas (c : ℝ) (T : Finset ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if h : i - 1 < T.card then (T.orderEmbOfFin rfl) ⟨i - 1, h⟩ else c

private lemma bpGridMeas_lt {c : ℝ} (hc : 0 < c) {T : Finset ℝ}
    (hT : ∀ x ∈ T, 0 < x ∧ x < c) {i : ℕ} (hi : i ≤ T.card) :
    bpGridMeas c T i < bpGridMeas c T (i + 1) := by
  cases i with
  | zero =>
    rcases Nat.eq_zero_or_pos T.card with hk0 | hkpos
    · simp [bpGridMeas, hk0, hc]
    · simp only [bpGridMeas, ↓reduceIte, Nat.sub_self, hkpos, ↓reduceDIte]
      exact (hT _ (Finset.orderEmbOfFin_mem T rfl ⟨0, hkpos⟩)).1
  | succ m =>
    by_cases hm : m + 1 < T.card
    · simp only [bpGridMeas, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, show m < T.card by omega, hm, ↓reduceDIte]
      exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    · have hmk : m < T.card := by omega
      simp only [bpGridMeas, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hmk, hm, ↓reduceDIte]
      exact (hT _ (Finset.orderEmbOfFin_mem T rfl ⟨m, hmk⟩)).2

private lemma bpGridMeas_mono {c : ℝ} (hc : 0 < c) {T : Finset ℝ}
    (hT : ∀ x ∈ T, 0 < x ∧ x < c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T.card + 1) :
    bpGridMeas c T i ≤ bpGridMeas c T j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (le_of_lt (bpGridMeas_lt hc hT (by omega)))

private lemma affinePieceCount_le_succ_iff {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 c)) (hfin : (nonAffineSet f (Set.Icc 0 c)).Finite)
    (K : ℕ) :
    affinePieceCount f (Set.Icc 0 c) ≤ K + 1 ↔
      ∃ pu : Fin (K + 1) → QBox c,
        ∀ ab : QBox c,
          IsAffineOn f (Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ)) →
            ∃ i : Fin (K + 1),
              f ab.1.1 = secantAffineMap f (pu i).1.1 (pu i).1.2 ab.1.1 ∧
              f ab.1.2 = secantAffineMap f (pu i).1.1 (pu i).1.2 ab.1.2 := by
  classical
  obtain ⟨q₀⟩ := nonempty_qbox hc
  constructor
  · intro hle
    obtain ⟨P, hpart⟩ := isIntervalAffinePartition_of_finite_nonAffineSet hc hf hfin
    have hpwa : IsPiecewiseAffineOn f (Set.Icc 0 c) :=
      isPiecewiseAffineOn_iff.mpr ⟨P, hpart.toIsAffineCover Set.ordConnected_Icc⟩
    rcases isAffineCover_iff.mp ((isAffineCover_affinePieceCount hpwa).mono_count hle) with
      ⟨V, _, hVcov, hVaff⟩
    choose B hB using fun i ↦ isAffineOn_iff.mp (hVaff i)
    let F : Fin (K + 1) → Set ℝ := fun i ↦ {t ∈ Set.Icc 0 c | f t = B i t}
    have hF_closed : ∀ i, IsClosed (F i) := fun i ↦ by
      rw [show F i = Set.Icc 0 c ∩ (fun t ↦ f t - B i t) ⁻¹' {0} by
        ext t; simp [F, sub_eq_zero]]
      exact (hf.sub (continuous_affineMap_real (B i)).continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hF_cov : Set.Icc 0 c ⊆ ⋃ i, F i := fun x hx ↦ by
      rcases Set.mem_iUnion.mp (hVcov hx) with ⟨i, hi⟩
      have hsub : Set.Icc 0 c ∩ V i ⊆ F i := fun y hy ↦ ⟨hy.1, hB i hy⟩
      exact Set.mem_iUnion.mpr ⟨i, (hF_closed i).closure_subset_iff.mpr hsub hi⟩
    have hex_eq : ∀ ab : QBox c, IsAffineOn f (Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ)) →
        ∃ i : Fin (K + 1), B i = secantAffineMap f ab.1.1 ab.1.2 := by
      intro ab hab_aff
      obtain ⟨A, hA⟩ := isAffineOn_iff.mp hab_aff
      have hab_sub : Set.Icc (ab.1.1 : ℝ) (ab.1.2 : ℝ) ⊆ Set.Icc 0 c :=
        Set.Icc_subset_Icc ab.2.1 ab.2.2.2
      have hA_Icc := eqOn_Icc_of_Ioo_real ab.2.2.1 (hf.mono hab_sub)
        (continuous_affineMap_real A).continuousOn hA
      have hne_q : ab.1.1 ≠ ab.1.2 :=
        fun h ↦ lt_irrefl (ab.1.1 : ℝ) (congrArg (Rat.cast : ℚ → ℝ) h ▸ ab.2.2.1)
      have hA_sec : A = secantAffineMap f ab.1.1 ab.1.2 := affineMap_real_eq_of_ne
        (by exact_mod_cast hne_q)
        ((hA_Icc ⟨le_rfl, ab.2.2.1.le⟩).symm.trans (secantAffineMap_left f _ _).symm)
        ((hA_Icc ⟨ab.2.2.1.le, le_rfl⟩).symm.trans (secantAffineMap_right f hne_q).symm)
      by_contra hnone
      push Not at hnone
      let U : Set ℝ := ⋃ i : Fin (K + 1), {t : ℝ | B i t = A t}
      have hU_fin : U.Finite := Set.finite_iUnion fun i ↦ Set.Subsingleton.finite
        fun x hx y hy ↦ by_contra fun hxy ↦
          hnone i (affineMap_real_eq_of_ne hxy hx hy |>.trans hA_sec)
      have hIoo_inf : (Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ)).Infinite := Set.Ioo_infinite ab.2.2.1
      obtain ⟨t, htIoo, htU⟩ := (hIoo_inf.sdiff hU_fin).nonempty
      have htIcc : t ∈ Set.Icc 0 c := hab_sub (Set.Ioo_subset_Icc_self htIoo)
      rcases Set.mem_iUnion.mp (hF_cov htIcc) with ⟨i, _, hi⟩
      exact htU (Set.mem_iUnion.mpr ⟨i, hi.symm.trans (hA htIoo)⟩)
    let P_i : Fin (K + 1) → Prop :=
      fun i ↦ ∃ ab : QBox c, B i = secantAffineMap f ab.1.1 ab.1.2
    have hpu : ∀ i : Fin (K + 1), ∃ ab : QBox c,
        P_i i → B i = secantAffineMap f ab.1.1 ab.1.2 := fun i ↦ by
      by_cases hi : P_i i
      · obtain ⟨ab, hab⟩ := hi
        exact ⟨ab, fun _ ↦ hab⟩
      · exact ⟨q₀, fun h ↦ absurd h hi⟩
    choose pu hpu_spec using hpu
    refine ⟨pu, fun ab hab_aff ↦ ?_⟩
    obtain ⟨i, hi⟩ := hex_eq ab hab_aff
    have hBi : B i = secantAffineMap f (pu i).1.1 (pu i).1.2 := hpu_spec i ⟨ab, hi⟩
    have hB_sec : secantAffineMap f (pu i).1.1 (pu i).1.2 = secantAffineMap f ab.1.1 ab.1.2 :=
      hBi.symm.trans hi
    have hne_q : ab.1.1 ≠ ab.1.2 :=
      fun h ↦ lt_irrefl (ab.1.1 : ℝ) (congrArg (Rat.cast : ℚ → ℝ) h ▸ ab.2.2.1)
    refine ⟨i, ?_, ?_⟩
    · rw [hB_sec, secantAffineMap_left]
    · rw [hB_sec, secantAffineMap_right f hne_q]
  · rintro ⟨pu, hpu⟩
    let A : Fin (K + 1) → ℝ →ᵃ[ℝ] ℝ := fun i ↦ secantAffineMap f (pu i).1.1 (pu i).1.2
    let T : Finset ℝ := hfin.toFinset.filter (fun x ↦ 0 < x ∧ x < c)
    have hT : ∀ x ∈ T, 0 < x ∧ x < c := fun _ hx ↦ (Finset.mem_filter.mp hx).2
    let I_open : Fin (T.card + 1) → Set ℝ :=
      fun r ↦ Set.Ioo (bpGridMeas c T r.1) (bpGridMeas c T (r.1 + 1))
    have hr_bounds : ∀ r : Fin (T.card + 1),
        0 ≤ bpGridMeas c T r.1 ∧ bpGridMeas c T (r.1 + 1) ≤ c ∧
        bpGridMeas c T r.1 < bpGridMeas c T (r.1 + 1) := fun r ↦
      ⟨(rfl : (0 : ℝ) = bpGridMeas c T 0) ▸ bpGridMeas_mono hc hT (Nat.zero_le _) (by omega),
       (bpGridMeas_mono hc hT (by omega) le_rfl).trans (by simp [bpGridMeas]),
       bpGridMeas_lt hc hT (Nat.lt_succ_iff.mp r.isLt)⟩
    have hr_eq : ∀ r : Fin (T.card + 1),
        ∃ i : Fin (K + 1), Set.EqOn f (A i) (I_open r) := by
      intro r
      obtain ⟨h0_le, hc_ge, hlt⟩ := hr_bounds r
      have hdisj : Disjoint (nonAffineSet f (Set.Icc 0 c)) (I_open r) := by
        rw [Set.disjoint_left]
        intro x hx hxIoo
        have hxT : x ∈ T := Finset.mem_filter.mpr
          ⟨hfin.mem_toFinset.mpr hx, ⟨h0_le.trans_lt hxIoo.1, hxIoo.2.trans_le hc_ge⟩⟩
        obtain ⟨idx, hidx⟩ := (T.orderIsoOfFin rfl).surjective ⟨x, hxT⟩
        have hx_eq : bpGridMeas c T (idx.1 + 1) = x := by
          simp only [bpGridMeas, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, idx.2, ↓reduceDIte]
          exact congrArg Subtype.val hidx
        rcases le_or_gt (idx.1 + 1) r.1 with hle | hgt
        · linarith [bpGridMeas_mono hc hT hle (by omega), hxIoo.1]
        · linarith [bpGridMeas_mono hc hT (show r.1 + 1 ≤ idx.1 + 1 by omega) (by omega), hxIoo.2]
      obtain ⟨Br, hBr⟩ :=
        isAffineOn_iff.mp (isAffineOn_Ioo_of_disjoint_nonAffineSet h0_le hc_ge hdisj)
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      let ab : QBox c := ⟨(a, b), h0_le.trans ha1.le, by exact_mod_cast hb1, hb2.le.trans hc_ge⟩
      have hab_sub : Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ) ⊆ I_open r :=
        Set.Ioo_subset_Ioo ha1.le hb2.le
      obtain ⟨i, hi1, hi2⟩ := hpu ab (isAffineOn_iff.mpr ⟨Br, hBr.mono hab_sub⟩)
      have hBr_eq : Br = A i := affineMap_real_eq_of_ne
        (by exact_mod_cast (by intro h; rw [h] at hb1; exact lt_irrefl _ hb1 : a ≠ b))
        ((hBr ⟨ha1, ab.2.2.1.trans hb2⟩).symm.trans hi1)
        ((hBr ⟨ha1.trans ab.2.2.1, hb2⟩).symm.trans hi2)
      exact ⟨i, fun t ht ↦ (hBr ht).trans (congrFun (congrArg DFunLike.coe hBr_eq) t)⟩
    let V : Fin (K + 1) → Set ℝ :=
      fun i ↦ ⋃ (r : Fin (T.card + 1)) (_ : Set.EqOn f (A i) (I_open r)), I_open r
    refine affinePieceCount_le (isAffineCover_iff.mpr
      ⟨V, fun i ↦ isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo,
       fun x hx ↦ ?_, fun i ↦ isAffineOn_iff.mpr ⟨A i, fun t ht ↦ ?_⟩⟩)
    · have hex : ∀ m ≤ T.card, x ≤ bpGridMeas c T (m + 1) →
          ∃ r : Fin (T.card + 1), x ∈ Set.Icc (bpGridMeas c T r.1) (bpGridMeas c T (r.1 + 1)) := by
        intro m
        induction m with
        | zero => intro _ h1; exact ⟨0, ⟨hx.1, h1⟩⟩
        | succ m ih =>
          intro hm h2
          rcases le_or_gt x (bpGridMeas c T (m + 1)) with hle | hgt
          · exact ih (by omega) hle
          · exact ⟨⟨m + 1, by omega⟩, ⟨hgt.le, h2⟩⟩
      obtain ⟨r, hr_mem⟩ := hex T.card le_rfl (by simpa [bpGridMeas] using hx.2)
      obtain ⟨i, hi⟩ := hr_eq r
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hsub_cl : I_open r ⊆ Set.Icc 0 c ∩ V i := fun t ht ↦
        ⟨⟨(hr_bounds r).1.trans ht.1.le, ht.2.le.trans (hr_bounds r).2.1⟩,
          Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hi, ht⟩⟩⟩
      have hcl_Icc : Set.Icc (bpGridMeas c T r.1) (bpGridMeas c T (r.1 + 1)) ⊆
          closure (Set.Icc 0 c ∩ V i) := by
        rw [← closure_Ioo (hr_bounds r).2.2.ne]
        exact closure_mono hsub_cl
      exact hcl_Icc hr_mem
    · rcases Set.mem_iUnion.mp ht.2 with ⟨r, hr⟩
      rcases Set.mem_iUnion.mp hr with ⟨hi, htr⟩
      exact hi htr

private lemma measurableSet_affinePieceCount_le {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc : 0 < c) {F : α → ℝ → ℝ}
    (hF_meas : ∀ t : ℝ, Measurable (fun a ↦ F a t))
    (hF_cont : ∀ a : α, ContinuousOn (F a) (Set.Icc 0 c))
    (hF_fin : ∀ a : α, (nonAffineSet (F a) (Set.Icc 0 c)).Finite)
    (P : ℕ) :
    MeasurableSet {a : α | affinePieceCount (F a) (Set.Icc 0 c) ≤ P} := by
  cases P with
  | zero =>
    have hemp : {a : α | affinePieceCount (F a) (Set.Icc 0 c) ≤ 0} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Nat.le_zero, Set.mem_empty_iff_false, iff_false]
      intro h0
      obtain ⟨Q, hpart⟩ :=
        isIntervalAffinePartition_of_finite_nonAffineSet hc (hF_cont a) (hF_fin a)
      have hpwa : IsPiecewiseAffineOn (F a) (Set.Icc 0 c) :=
        isPiecewiseAffineOn_iff.mpr ⟨Q, hpart.toIsAffineCover Set.ordConnected_Icc⟩
      have hcov0 := h0 ▸ isAffineCover_affinePieceCount hpwa
      have hne : (Set.Icc 0 c).Nonempty := ⟨0, ⟨le_rfl, hc.le⟩⟩
      exact hne.ne_empty (isAffineCover_zero_iff.mp hcov0)
    rw [hemp]
    exact MeasurableSet.empty
  | succ K =>
    have hmeas_aff : ∀ ab : QBox c,
        MeasurableSet {a : α | IsAffineOn (F a) (Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ))} := by
      intro ab
      have hset : {a : α | IsAffineOn (F a) (Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ))} =
          ⋂ r : {r : ℚ // (ab.1.1 : ℝ) < (r : ℝ) ∧ (r : ℝ) < ab.1.2},
            {a : α | F a r.1 = secantAffineMap (F a) ab.1.1 ab.1.2 r.1} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, secantAffineMap_apply]
        exact (isAffineOn_Ioo_rat_iff ab.2.2.1
          ((hF_cont a).mono (Set.Icc_subset_Icc ab.2.1 ab.2.2.2))).trans
          ⟨fun H r hr ↦ H r hr.1 hr.2, fun H r h1 h2 ↦ H r ⟨h1, h2⟩⟩
      rw [hset]
      refine MeasurableSet.iInter fun r ↦ ?_
      have h1 := hF_meas r.1
      have h2 := hF_meas ab.1.1
      have h3 := hF_meas ab.1.2
      have hsec : Measurable (fun a ↦ secantAffineMap (F a) ab.1.1 ab.1.2 r.1) := by
        simp only [secantAffineMap_apply]
        fun_prop
      exact measurableSet_eq_fun h1 hsec
    have heq : {a : α | affinePieceCount (F a) (Set.Icc 0 c) ≤ K + 1} =
        ⋃ pu : Fin (K + 1) → QBox c,
          ⋂ ab : QBox c,
            ({a : α | IsAffineOn (F a) (Set.Ioo (ab.1.1 : ℝ) (ab.1.2 : ℝ))}ᶜ ∪
              ⋃ i : Fin (K + 1),
                {a : α | F a ab.1.1 = secantAffineMap (F a) (pu i).1.1 (pu i).1.2 ab.1.1 ∧
                  F a ab.1.2 = secantAffineMap (F a) (pu i).1.1 (pu i).1.2 ab.1.2}) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff]
      rw [affinePieceCount_le_succ_iff hc (hF_cont a) (hF_fin a) K]
      simp_rw [imp_iff_not_or]
    rw [heq]
    refine MeasurableSet.iUnion fun pu ↦ MeasurableSet.iInter fun ab ↦
      MeasurableSet.union (hmeas_aff ab).compl (MeasurableSet.iUnion fun i ↦ ?_)
    have h1 := hF_meas ab.1.1
    have h2 := hF_meas ab.1.2
    have h3 := hF_meas (pu i).1.1
    have h4 := hF_meas (pu i).1.2
    have hs1 : Measurable (fun a ↦ secantAffineMap (F a) (pu i).1.1 (pu i).1.2 ab.1.1) := by
      simp only [secantAffineMap_apply]; fun_prop
    have hs2 : Measurable (fun a ↦ secantAffineMap (F a) (pu i).1.1 (pu i).1.2 ab.1.2) := by
      simp only [secantAffineMap_apply]; fun_prop
    exact (measurableSet_eq_fun h1 hs1).inter (measurableSet_eq_fun h2 hs2)

/-- Borel measurability of `a ↦ affinePieceCount (F a) (Set.Icc 0 c)` (`c > 0`) for any
pointwise-measurable family of continuous piecewise-affine functions `F : α → ℝ → ℝ`. -/
theorem measurable_affinePieceCount_of_continuousOn {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc : 0 < c) {F : α → ℝ → ℝ}
    (hF_meas : ∀ t : ℝ, Measurable (fun a ↦ F a t))
    (hF_cont : ∀ a : α, ContinuousOn (F a) (Set.Icc 0 c))
    (hF_fin : ∀ a : α, (nonAffineSet (F a) (Set.Icc 0 c)).Finite) :
    Measurable (fun a ↦ affinePieceCount (F a) (Set.Icc 0 c)) := by
  refine measurable_of_Iic fun P ↦ ?_
  exact measurableSet_affinePieceCount_le hc hF_meas hF_cont hF_fin P

/-- Invariance of `affinePieceCount` under `Fin 1 → ℝ` coordinate projection. -/
theorem affinePieceCount_fin_one_eq (g : ℝ → Fin 1 → ℝ) (S : Set ℝ)
    (hg : IsPiecewiseAffineOn g S) :
    affinePieceCount g S = affinePieceCount (fun t ↦ g t 0) S := by
  let proj0 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj 0
  let lift0 : ℝ →ᵃ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun y _ ↦ y
      linear := { toFun := fun y _ ↦ y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_vadd' := fun _ _ ↦ rfl }
  have h1 : (fun t ↦ g t 0) = proj0 ∘ g := rfl
  have h2 : g = lift0 ∘ (fun t ↦ g t 0) := by
    ext t i; fin_cases i; rfl
  rcases isPiecewiseAffineOn_iff.mp hg with ⟨P, hP⟩
  have hg0 : IsPiecewiseAffineOn (fun t ↦ g t 0) S :=
    h1 ▸ isPiecewiseAffineOn_iff.mpr ⟨P, hP.comp_affine proj0⟩
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [h2]
    exact affinePieceCount_comp_affine_le lift0 hg0
  · rw [h1]
    exact affinePieceCount_comp_affine_le proj0 hg

end PieceCountMeasurability

section NeuralNetworkMeasurability

/-- Uncurried `ℕ`-indexed weight lookup for measurability proofs without dependent casts. -/
def layerWeight (Ψ : ANN) (l r c : ℕ) : ℝ :=
  if h : r < Ψ.dimAt (l + 1) ∧ c < Ψ.dimAt l then
    (Ψ.layerAt l).weight ⟨r, h.1⟩ ⟨c, h.2⟩
  else 0

/-- Uncurried `ℕ`-indexed bias lookup for measurability proofs without dependent casts. -/
def layerBias (Ψ : ANN) (l r : ℕ) : ℝ :=
  if h : r < Ψ.dimAt (l + 1) then
    (Ψ.layerAt l).bias ⟨r, h⟩
  else 0

/-- Uncurried `ℕ`-indexed preactivation lookup for measurability proofs without dependent casts. -/
def preactNat (Ψ : ANN) (j : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ Ψ.length ∧ k < Ψ.dimAt j then
    preact Ψ j h.1 h.2.1 (fun i ↦ x i.1) ⟨k, h.2.2⟩
  else 0

lemma preactNat_one (Ψ : ANN) (x : ℕ → ℝ) {k : ℕ} (hk : k < Ψ.dimAt 1) :
    preactNat Ψ 1 x k =
      (∑ m ∈ Finset.range (Ψ.dimAt 0), layerWeight Ψ 0 k m * x m) + layerBias Ψ 0 k := by
  have hcond : 1 ≤ 1 ∧ 1 ≤ Ψ.length ∧ k < Ψ.dimAt 1 := ⟨le_rfl, Ψ.one_le_length, hk⟩
  rw [preactNat, dite_eq_left hcond]
  rw [congrFun (preact_one Ψ (fun i : Fin Ψ.inDim ↦ x i.1)) ⟨k, hk⟩]
  erw [AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (f := fun m ↦ layerWeight Ψ 0 k m * x m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (m : ℕ) < Ψ.dimAt 0 := m.isLt.trans_eq Ψ.dimAt_zero.symm
    have hlw : layerWeight Ψ 0 k m.1 = (Ψ.layerAt 0).weight ⟨k, hk⟩ m := by
      unfold layerWeight
      exact dite_eq_left ⟨hk, hm0⟩
    rw [hlw]
  · simp [layerBias, hk]

lemma preactNat_succ (Ψ : ANN) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < Ψ.length)
    (x : ℕ → ℝ) {k : ℕ} (hk : k < Ψ.dimAt (j + 1)) :
    preactNat Ψ (j + 1) x k =
      (∑ r ∈ Finset.range (Ψ.dimAt j), layerWeight Ψ j k r * relu (preactNat Ψ j x r)) +
        layerBias Ψ j k := by
  have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ Ψ.length ∧ k < Ψ.dimAt (j + 1) := ⟨by omega, hj2, hk⟩
  rw [preactNat, dite_eq_left hcond]
  rw [congrFun (preact_succ Ψ hj1 hj2 (fun i : Fin Ψ.inDim ↦ x i.1)) ⟨k, hk⟩,
    AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range
      (f := fun r ↦ layerWeight Ψ j k r * relu (preactNat Ψ j x r))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcond_r : 1 ≤ j ∧ j ≤ Ψ.length ∧ r.1 < Ψ.dimAt j := ⟨hj1, hj2.le, r.isLt⟩
    have hlw : layerWeight Ψ j k r.1 = (Ψ.layerAt j).weight ⟨k, hk⟩ r := by
      simp [layerWeight, hk, r.isLt]
    have hpn : preactNat Ψ j x r.1 = preact Ψ j hj1 hj2.le (fun i ↦ x i.1) r := by
      rw [preactNat, dite_eq_left hcond_r]
    rw [hlw, hpn]
    rfl
  · simp [layerBias, hk]

lemma realize_zero_eq_preactNat (Ψ : ANN) (hout : Ψ.outDim = 1) (x : ℕ → ℝ) :
    Ψ.realize relu (fun i ↦ x i.1) ⟨0, hout ▸ zero_lt_one⟩ =
      preactNat Ψ Ψ.length x 0 := by
  have h0 : 0 < Ψ.dimAt Ψ.length := by rw [Ψ.dimAt_length, hout]; exact zero_lt_one
  have hcond : 1 ≤ Ψ.length ∧ Ψ.length ≤ Ψ.length ∧ 0 < Ψ.dimAt Ψ.length :=
    ⟨Ψ.one_le_length, le_rfl, h0⟩
  rw [preactNat, dite_eq_left hcond]
  have hpl := preact_length Ψ (fun i : Fin Ψ.inDim ↦ x i.1)
  have hpre := congrFun hpl ((⟨0, hout ▸ zero_lt_one⟩ : Fin Ψ.outDim).cast Ψ.dimAt_length.symm)
  simp only [castVec_apply, Fin.cast_cast, Fin.cast_refl, id_eq] at hpre
  exact hpre.symm

/-- Measurability of `preactNat (Ψ a) j x k` for any fixed-architecture family `Ψ : α → ANN`
with measurable layer weights and biases. -/
theorem measurable_preactNat_family {α : Type*} [MeasurableSpace α]
    (Φ : ANN) (Ψ : α → ANN) (hdims : ∀ a, (Ψ a).dims = Φ.dims)
    (hw : ∀ l r c, Measurable (fun a ↦ layerWeight (Ψ a) l r c))
    (hb : ∀ l r, Measurable (fun a ↦ layerBias (Ψ a) l r))
    (x : ℕ → ℝ) :
    ∀ j k, Measurable (fun a ↦ preactNat (Ψ a) j x k)
  | 0, k => by
    have hfun : (fun a ↦ preactNat (Ψ a) 0 x k) = fun _ ↦ 0 := by
      ext a; simp [preactNat]
    rw [hfun]
    exact measurable_const
  | 1, k => by
    by_cases hk : k < Φ.dimAt 1
    · have hfun : (fun a ↦ preactNat (Ψ a) 1 x k) =
          fun a ↦ (∑ m ∈ Finset.range (Φ.dimAt 0), layerWeight (Ψ a) 0 k m * x m) +
            layerBias (Ψ a) 0 k := by
        ext a
        have hkω : k < (Ψ a).dimAt 1 := by rw [ANN.dimAt_eq_of_dims_eq (hdims a) 1]; exact hk
        rw [preactNat_one (Ψ a) x hkω, ANN.dimAt_eq_of_dims_eq (hdims a) 0]
      rw [hfun]
      exact (Finset.measurable_sum _ fun m _ ↦ (hw 0 k m).mul measurable_const).add (hb 0 k)
    · have hfun : (fun a ↦ preactNat (Ψ a) 1 x k) = fun _ ↦ 0 := by
        ext a
        have hkω : ¬ k < (Ψ a).dimAt 1 := by rw [ANN.dimAt_eq_of_dims_eq (hdims a) 1]; exact hk
        simp [preactNat, hkω]
      rw [hfun]
      exact measurable_const
  | j + 2, k => by
    have ih := measurable_preactNat_family Φ Ψ hdims hw hb x (j + 1)
    by_cases hj : j + 2 ≤ Φ.length
    · by_cases hk : k < Φ.dimAt (j + 2)
      · have hfun : (fun a ↦ preactNat (Ψ a) (j + 2) x k) =
            fun a ↦ (∑ r ∈ Finset.range (Φ.dimAt (j + 1)),
              layerWeight (Ψ a) (j + 1) k r * relu (preactNat (Ψ a) (j + 1) x r)) +
              layerBias (Ψ a) (j + 1) k := by
          ext a
          have hjω : j + 1 < (Ψ a).length := by
            rw [ANN.length_eq_of_dims_eq (hdims a)]; omega
          have hkω : k < (Ψ a).dimAt (j + 2) := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims a) (j + 2)]; exact hk
          rw [preactNat_succ (Ψ a) (by omega) hjω x hkω,
            ANN.dimAt_eq_of_dims_eq (hdims a) (j + 1)]
        rw [hfun]
        refine (Finset.measurable_sum _ fun r _ ↦
          (hw (j + 1) k r).mul (continuous_relu.measurable.comp (ih r))).add (hb (j + 1) k)
      · have hfun : (fun a ↦ preactNat (Ψ a) (j + 2) x k) = fun _ ↦ 0 := by
          ext a
          have hkω : ¬ k < (Ψ a).dimAt (j + 2) := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims a) (j + 2)]; exact hk
          simp [preactNat, hkω]
        rw [hfun]
        exact measurable_const
    · have hfun : (fun a ↦ preactNat (Ψ a) (j + 2) x k) = fun _ ↦ 0 := by
        ext a
        have hjω : ¬ j + 2 ≤ (Ψ a).length := by
          rw [ANN.length_eq_of_dims_eq (hdims a)]; exact hj
        simp [preactNat, hjω]
      rw [hfun]
      exact measurable_const

/-- Measurability of `affinePieceCount` along a line segment `γ` for any fixed-architecture family
`Ψ : α → ANN` with `Φ.HasPosDims`, `Φ.outDim = 1`, and measurable weights/biases. -/
theorem measurable_affinePieceCount_ann_family {α : Type*} [MeasurableSpace α]
    (Φ : ANN) (Ψ : α → ANN) (γ : LineSegment Φ.inDim)
    (hdims : ∀ a, (Ψ a).dims = Φ.dims)
    (hw : ∀ l r c, Measurable (fun a ↦ layerWeight (Ψ a) l r c))
    (hb : ∀ l r, Measurable (fun a ↦ layerBias (Ψ a) l r))
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1) :
    Measurable (fun a : α ↦
      (affinePieceCount ((Ψ a).realize relu ∘
        castVec (ANN.inDim_eq_of_dims_eq (hdims a)) ∘ γ.coordAffineMap)
        (Set.Icc 0 γ.len) : ℝ)) := by
  let castVecAffine : ∀ {m n : ℕ} (h : m = n), (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) := fun h ↦
    { toFun := castVec h.symm
      linear := { toFun := castVec h.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_vadd' := fun _ _ ↦ rfl }
  let Γ : ∀ a, ℝ →ᵃ[ℝ] (Fin (Ψ a).inDim → ℝ) := fun a ↦
    { toFun := castVec (ANN.inDim_eq_of_dims_eq (hdims a)) ∘ γ.coordAffineMap
      linear :=
        { toFun := fun t ↦
            castVec (ANN.inDim_eq_of_dims_eq (hdims a)) (γ.coordAffineMap.linear t)
          map_add' := fun u v ↦ by
            ext i; exact congrFun (γ.coordAffineMap.linear.map_add u v) _
          map_smul' := fun c u ↦ by
            ext i; exact congrFun (γ.coordAffineMap.linear.map_smul c u) _ }
      map_vadd' := fun v t ↦ by
        ext i; exact congrFun (γ.coordAffineMap.map_vadd v t) _ }
  have hΓ_cont : ∀ a, Continuous (Γ a) := fun a ↦ by
    change Continuous (fun t ↦
      castVec (ANN.inDim_eq_of_dims_eq (hdims a)) (γ.coordAffineMap t))
    exact (continuous_castVec _).comp
      ((PiLp.continuous_ofLp 2 _).comp γ.lipschitzWith_eval.continuous)
  have hΨpos : ∀ a, (Ψ a).HasPosDims := fun a ↦ by
    rw [ANN.hasPosDims_def, hdims a, ← ANN.hasPosDims_def]; exact hpos
  have houtΨ : ∀ a, (Ψ a).outDim = 1 := fun a ↦
    (ANN.outDim_eq_of_dims_eq (hdims a)).trans hout
  have hpc_eq : ∀ a : α,
      affinePieceCount ((Ψ a).realize relu ∘ Γ a) (Set.Icc 0 γ.len) =
      affinePieceCount (fun t : ℝ ↦
        (Ψ a).realize relu (Γ a t) ⟨0, houtΨ a ▸ zero_lt_one⟩) (Set.Icc 0 γ.len) := by
    intro a
    have hpwa : IsPiecewiseAffineOn ((Ψ a).realize relu ∘ Γ a) (Set.Icc 0 γ.len) :=
      ANN.isPiecewiseAffineOn_realize_relu_comp_affine (Ψ a) (Γ a)
        (fun k _ hk₂ ↦ (ANN.hasPosDims_iff _).mp (hΨpos a) k hk₂.le)
        Set.ordConnected_Icc
    let f₁ : ℝ → Fin 1 → ℝ := fun t i ↦
      (Ψ a).realize relu (Γ a t) (i.cast (houtΨ a).symm)
    have hproj : (fun t : ℝ ↦ (Ψ a).realize relu (Γ a t) ⟨0, houtΨ a ▸ zero_lt_one⟩) =
        fun t ↦ f₁ t 0 := rfl
    have hcast : ((Ψ a).realize relu ∘ Γ a) = (castVecAffine (houtΨ a).symm) ∘ f₁ := by
      ext t i; rfl
    have hf1_eq : f₁ = (castVecAffine (houtΨ a)) ∘ ((Ψ a).realize relu ∘ Γ a) := by
      ext t i; rfl
    have hpwa₁ : IsPiecewiseAffineOn f₁ (Set.Icc 0 γ.len) := by
      rcases isPiecewiseAffineOn_iff.mp hpwa with ⟨P, hP⟩
      rw [hf1_eq]
      exact isPiecewiseAffineOn_iff.mpr ⟨P, hP.comp_affine _⟩
    have hle1 : affinePieceCount ((Ψ a).realize relu ∘ Γ a) (Set.Icc 0 γ.len) ≤
        affinePieceCount f₁ (Set.Icc 0 γ.len) := by
      rw [hcast]
      exact affinePieceCount_comp_affine_le _ hpwa₁
    have hle2 : affinePieceCount f₁ (Set.Icc 0 γ.len) ≤
        affinePieceCount ((Ψ a).realize relu ∘ Γ a) (Set.Icc 0 γ.len) := by
      rw [hf1_eq]
      exact affinePieceCount_comp_affine_le _ hpwa
    rw [hproj, ← affinePieceCount_fin_one_eq f₁ (Set.Icc 0 γ.len) hpwa₁]
    exact le_antisymm hle1 hle2
  simp only [show (fun a : α ↦
      (affinePieceCount ((Ψ a).realize relu ∘
        castVec (ANN.inDim_eq_of_dims_eq (hdims a)) ∘ γ.coordAffineMap)
        (Set.Icc 0 γ.len) : ℝ)) =
      fun a ↦ (affinePieceCount ((Ψ a).realize relu ∘ Γ a) (Set.Icc 0 γ.len) : ℝ) from rfl]
  simp_rw [hpc_eq]
  refine measurable_from_top.comp (measurable_affinePieceCount_of_continuousOn γ.len_pos
    (fun t ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_))
  · let xNat : ℕ → ℝ := fun i ↦ if h : i < Φ.inDim then γ.coordAffineMap t ⟨i, h⟩ else 0
    have hfun : (fun a : α ↦ (Ψ a).realize relu (Γ a t) ⟨0, houtΨ a ▸ zero_lt_one⟩) =
        fun a ↦ preactNat (Ψ a) Φ.length xNat 0 := by
      ext a
      rw [← ANN.length_eq_of_dims_eq (hdims a), ← realize_zero_eq_preactNat (Ψ a) (houtΨ a) xNat]
      congr 1
      ext i
      have hi : i.1 < Φ.inDim := by rw [← ANN.inDim_eq_of_dims_eq (hdims a)]; exact i.isLt
      simp only [Γ, AffineMap.coe_mk, Function.comp_apply, castVec_apply,
        LineSegment.coordAffineMap_apply, xNat, dite_eq_left hi]
      rfl
    rw [hfun]
    exact measurable_preactNat_family Φ Ψ hdims hw hb xNat Φ.length 0
  · exact ((continuous_apply _).comp
      ((ANN.continuous_realize (Ψ a) continuous_relu).comp (hΓ_cont a))).continuousOn
  · have hpwa : IsPiecewiseAffineOn ((Ψ a).realize relu ∘ Γ a) (Set.Icc 0 γ.len) :=
      ANN.isPiecewiseAffineOn_realize_relu_comp_affine (Ψ a) (Γ a)
        (fun k _ hk₂ ↦ (ANN.hasPosDims_iff _).mp (hΨpos a) k hk₂.le)
        Set.ordConnected_Icc
    have hpwa0 : IsPiecewiseAffineOn
        (fun t : ℝ ↦ (Ψ a).realize relu (Γ a t) ⟨0, houtΨ a ▸ zero_lt_one⟩)
        (Set.Icc 0 γ.len) := by
      rcases isPiecewiseAffineOn_iff.mp hpwa with ⟨P, hP⟩
      have hproj_eq : (fun t : ℝ ↦ (Ψ a).realize relu (Γ a t) ⟨0, houtΨ a ▸ zero_lt_one⟩) =
          ((AffineMap.proj ⟨0, houtΨ a ▸ zero_lt_one⟩ : (Fin (Ψ a).outDim → ℝ) →ᵃ[ℝ] ℝ)) ∘
            ((Ψ a).realize relu ∘ Γ a) := rfl
      rw [hproj_eq]
      exact isPiecewiseAffineOn_iff.mpr ⟨P, hP.comp_affine
        (AffineMap.proj ⟨0, houtΨ a ▸ zero_lt_one⟩ : (Fin (Ψ a).outDim → ℝ) →ᵃ[ℝ] ℝ)⟩
    exact finite_nonAffineSet_of_isPiecewiseAffineOn
      ((continuous_apply _).comp
        ((ANN.continuous_realize (Ψ a) continuous_relu).comp (hΓ_cont a))).continuousOn hpwa0

/-- Borel measurability of the single-step perturbed gradient descent affine piece count on
`StepSampleSpace Φ`. -/
theorem measurable_affinePieceCount_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1) :
    Measurable (fun ω : StepSampleSpace Φ ↦
      (affinePieceCount
        ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
          castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)) := by
  let Ψ : StepSampleSpace Φ → ANN :=
    fun ω ↦ gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
  have hdims : ∀ ω, (Ψ ω).dims = Φ.dims := fun ω ↦ dims_gdUpdateStep Φ ell X Y lam eps _ _
  have hw : ∀ l r c, Measurable (fun ω ↦ layerWeight (Ψ ω) l r c) := by
    intro l r c
    by_cases h : l < Φ.length ∧ r < Φ.dimAt (l + 1) ∧ c < Φ.dimAt l
    · have hfun : (fun ω ↦ layerWeight (Ψ ω) l r c) =
          fun ω ↦ (Φ.layerAt l).weight ⟨r, h.2.1⟩ ⟨c, h.2.2⟩ -
            lam * (1 + eps ⟨l, h.1⟩ * stepWeightNoise ω ⟨l, h.1⟩ ⟨r, h.2.1⟩) *
              exactWeightUpdate Φ ell X Y (l + 1) ⟨r, h.2.1⟩ ⟨c, h.2.2⟩ := by
        ext ω
        have hrω : r < (Ψ ω).dimAt (l + 1) := by
          rw [ANN.dimAt_eq_of_dims_eq (hdims ω) (l + 1)]; exact h.2.1
        have hcω : c < (Ψ ω).dimAt l := by
          rw [ANN.dimAt_eq_of_dims_eq (hdims ω) l]; exact h.2.2
        simp only [layerWeight, hrω, hcω, and_self, ↓reduceDIte, Ψ,
          layerAt_gdUpdateStep _ _ _ _ _ _ _ _ l h.1, AffineLayer.weight_cast, Fin.cast_mk,
          gdUpdateLayer_def, Matrix.of_apply]
      rw [hfun]
      have hnoise : Measurable (fun ω : StepSampleSpace Φ ↦
          stepWeightNoise ω ⟨l, h.1⟩ ⟨r, h.2.1⟩) := by
        simpa [stepWeightNoise_def] using
          measurable_pi_apply (⟨⟨l, h.1⟩, (true, ⟨r, h.2.1⟩)⟩ : StepNoiseIdx Φ)
      fun_prop
    · have hfun : (fun ω ↦ layerWeight (Ψ ω) l r c) = fun _ ↦ 0 := by
        ext ω
        by_cases hrc : r < (Ψ ω).dimAt (l + 1) ∧ c < (Ψ ω).dimAt l
        · exfalso; apply h
          rw [ANN.dimAt_eq_of_dims_eq (hdims ω) (l + 1),
            ANN.dimAt_eq_of_dims_eq (hdims ω) l] at hrc
          have hl : l < Φ.length := by
            by_contra hnl
            have h0 := Φ.dimAt_eq_zero_of_gt (show Φ.length < l + 1 by omega)
            omega
          exact ⟨hl, hrc⟩
        · simp [layerWeight, hrc]
      rw [hfun]
      exact measurable_const
  have hb : ∀ l r, Measurable (fun ω ↦ layerBias (Ψ ω) l r) := by
    intro l r
    by_cases h : l < Φ.length ∧ r < Φ.dimAt (l + 1)
    · have hfun : (fun ω ↦ layerBias (Ψ ω) l r) =
          fun ω ↦ (Φ.layerAt l).bias ⟨r, h.2⟩ -
            lam * (1 + eps ⟨l, h.1⟩ * stepBiasNoise ω ⟨l, h.1⟩ ⟨r, h.2⟩) *
              exactBiasUpdate Φ ell X Y (l + 1) ⟨r, h.2⟩ := by
        ext ω
        have hrω : r < (Ψ ω).dimAt (l + 1) := by
          rw [ANN.dimAt_eq_of_dims_eq (hdims ω) (l + 1)]; exact h.2
        simp only [layerBias, hrω, ↓reduceDIte, Ψ,
          layerAt_gdUpdateStep _ _ _ _ _ _ _ _ l h.1, AffineLayer.bias_cast, Fin.cast_mk,
          gdUpdateLayer_def]
      rw [hfun]
      have hnoise : Measurable (fun ω : StepSampleSpace Φ ↦
          stepBiasNoise ω ⟨l, h.1⟩ ⟨r, h.2⟩) := by
        simpa [stepBiasNoise_def] using
          measurable_pi_apply (⟨⟨l, h.1⟩, (false, ⟨r, h.2⟩)⟩ : StepNoiseIdx Φ)
      fun_prop
    · have hfun : (fun ω ↦ layerBias (Ψ ω) l r) = fun _ ↦ 0 := by
        ext ω
        by_cases hr : r < (Ψ ω).dimAt (l + 1)
        · exfalso; apply h
          rw [ANN.dimAt_eq_of_dims_eq (hdims ω) (l + 1)] at hr
          have hl : l < Φ.length := by
            by_contra hnl
            have h0 := Φ.dimAt_eq_zero_of_gt (show Φ.length < l + 1 by omega)
            omega
          exact ⟨hl, hr⟩
        · simp [layerBias, hr]
      rw [hfun]
      exact measurable_const
  exact measurable_affinePieceCount_ann_family Φ Ψ γ hdims hw hb hpos hout

/-- The derivative of any globally differentiable function `f : ℝ → ℝ` is Borel measurable. -/
theorem measurable_deriv_of_differentiable {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Measurable (deriv f) := by
  let g : ℕ → ℝ → ℝ := fun k x ↦ ((k : ℝ) + 1) * (f (x + 1 / ((k : ℝ) + 1)) - f x)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    have hcont : Continuous (g k) :=
      continuous_const.mul ((hf.continuous.comp (continuous_id.add continuous_const)).sub
        hf.continuous)
    exact hcont.measurable
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hslope := (hf.differentiableAt (x := x)).hasDerivAt.tendsto_slope_zero
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop
      (nhdsWithin (0 : ℝ) {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
    positivity
  have hcomp := hslope.comp h1
  simpa only [Function.comp_def, g, smul_eq_mul, one_div, inv_inv] using hcomp

/-- For every target `y : ℝ`, `y' ↦ deriv (squareLoss y) y'` is Borel measurable. -/
theorem squareLoss_deriv_measurable (y : ℝ) : Measurable (deriv (squareLoss y)) := by
  have hfun : deriv (squareLoss y) = fun y' ↦ -2 * (y - y') := funext (deriv_squareLoss y)
  rw [hfun]
  fun_prop

private lemma measurable_actMask_nat {α : Type*} [MeasurableSpace α]
    (Φ : ANN) (Ψ : α → ANN) (hdims : ∀ a, (Ψ a).dims = Φ.dims)
    (hw : ∀ l r c, Measurable (fun a ↦ layerWeight (Ψ a) l r c))
    (hb : ∀ l r, Measurable (fun a ↦ layerBias (Ψ a) l r))
    (x : ℕ → ℝ) :
    ∀ j k, Measurable (fun a ↦ if hk : k < Φ.dimAt j then
      actMask (Ψ a) j (fun i ↦ x i.1) ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk⟩
      else 0)
  | j, k => by
    by_cases hj : 1 ≤ j ∧ j ≤ Φ.length
    · by_cases hk : k < Φ.dimAt j
      · have hpre : Measurable (fun a ↦ preactNat (Ψ a) j x k) :=
          measurable_preactNat_family Φ Ψ hdims hw hb x j k
        have hfun : (fun a ↦ if hk' : k < Φ.dimAt j then
            actMask (Ψ a) j (fun i ↦ x i.1)
              ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
            else 0) =
            fun a ↦ if 0 ≤ preactNat (Ψ a) j x k then (1 : ℝ) else 0 := by
          ext a
          have hjω : 1 ≤ j ∧ j ≤ (Ψ a).length := by
            rw [ANN.length_eq_of_dims_eq (hdims a)]; exact hj
          have hkω : k < (Ψ a).dimAt j := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims a) j]; exact hk
          simp only [dite_eq_left hk, actMask_of_mem hjω.1 hjω.2]
          have hpn : preactNat (Ψ a) j x k =
              preact (Ψ a) j hjω.1 hjω.2 (fun i ↦ x i.1) ⟨k, hkω⟩ := by
            rw [preactNat, dite_eq_left ⟨hjω.1, hjω.2, hkω⟩]
          rw [hpn]
        rw [hfun]
        exact Measurable.ite (measurableSet_le measurable_const hpre)
          measurable_const measurable_const
      · have hfun : (fun a ↦ if hk' : k < Φ.dimAt j then
            actMask (Ψ a) j (fun i ↦ x i.1)
              ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
            else 0) = fun _ ↦ 0 := by
          ext a; exact dite_eq_right hk
        rw [hfun]; exact measurable_const
    · have hfun : (fun a ↦ if hk' : k < Φ.dimAt j then
          actMask (Ψ a) j (fun i ↦ x i.1)
            ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
          else 0) = fun _ ↦ 0 := by
        ext a
        split_ifs with hk'
        · have hjω : ¬ (1 ≤ j ∧ j ≤ (Ψ a).length) := by
            rw [ANN.length_eq_of_dims_eq (hdims a)]; exact hj
          have h0 : (if h : 1 ≤ j ∧ j ≤ (Ψ a).length then
              fun k ↦ if 0 ≤ preact (Ψ a) j h.1 h.2 (fun i ↦ x i.1) k then (1 : ℝ) else 0
              else 0)
              ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩ = 0 := by
            rw [dite_eq_right hjω]; rfl
          exact h0
        · rfl
      rw [hfun]; exact measurable_const

private lemma measurable_backpropDeltaSample_nat {α : Type*} [MeasurableSpace α]
    (Φ : ANN) (Ψ : α → ANN) (ell : ℝ → ℝ → ℝ)
    (hdims : ∀ a, (Ψ a).dims = Φ.dims)
    (hw : ∀ l r c, Measurable (fun a ↦ layerWeight (Ψ a) l r c))
    (hb : ∀ l r, Measurable (fun a ↦ layerBias (Ψ a) l r))
    (hout : Φ.outDim = 1)
    (x : ℕ → ℝ) (y : ℝ) (hEll : Measurable (deriv (ell y))) :
    ∀ d j k, j = Φ.length - d → 1 ≤ j → j ≤ Φ.length →
      Measurable (fun a ↦ if hk : k < Φ.dimAt j then
        backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y j
          ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk⟩
        else 0)
  | 0, j, k, hj_eq, hj1, hj2 => by
    subst hj_eq
    rw [Nat.sub_zero] at *
    by_cases hk : k < Φ.dimAt Φ.length
    · have houtΨ : ∀ a, (Ψ a).outDim = 1 := fun a ↦
        (ANN.outDim_eq_of_dims_eq (hdims a)).trans hout
      have hfun : (fun a ↦ if hk' : k < Φ.dimAt Φ.length then
          backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y Φ.length
            ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) Φ.length).symm ▸ hk'⟩
          else 0) =
          fun a ↦ deriv (ell y) (preactNat (Ψ a) Φ.length x 0) := by
        ext a
        have hkω : k < (Ψ a).dimAt (Ψ a).length := by
          rw [ANN.length_eq_of_dims_eq (hdims a), ANN.dimAt_eq_of_dims_eq (hdims a) Φ.length]
          exact hk
        have hlen := ANN.length_eq_of_dims_eq (hdims a)
        simp only [dite_eq_left hk]
        have hcast_bd : ∀ (L : ℕ) (hL : (Ψ a).length = L) (hkL : k < (Ψ a).dimAt L),
            backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y L ⟨k, hkL⟩ =
            deriv (ell y) ((Ψ a).realize relu (fun i ↦ x i.1) ⟨0, houtΨ a ▸ zero_lt_one⟩) := by
          intro L hL hkL; subst hL
          exact backpropDeltaSample_length (Ψ a) ell (fun i ↦ x i.1) y (houtΨ a ▸ zero_lt_one) _
        rw [hcast_bd Φ.length hlen _, realize_zero_eq_preactNat (Ψ a) (houtΨ a) x, hlen]
      rw [hfun]
      exact hEll.comp (measurable_preactNat_family Φ Ψ hdims hw hb x Φ.length 0)
    · have hfun : (fun a ↦ if hk' : k < Φ.dimAt Φ.length then
          backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y Φ.length
            ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) Φ.length).symm ▸ hk'⟩
          else 0) = fun _ ↦ 0 := by
        ext a; exact dite_eq_right hk
      rw [hfun]; exact measurable_const
  | d + 1, j, k, hj_eq, hj1, hj2 => by
    have hlt : j < Φ.length := by omega
    have hj1_eq : j + 1 = Φ.length - d := by omega
    have ih := measurable_backpropDeltaSample_nat Φ Ψ ell hdims hw hb hout x y hEll
      d (j + 1)
    by_cases hk : k < Φ.dimAt j
    · have hact : Measurable (fun a ↦ if hk' : k < Φ.dimAt j then
          actMask (Ψ a) j (fun i ↦ x i.1) ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
          else 0) :=
        measurable_actMask_nat Φ Ψ hdims hw hb x j k
      have hfun : (fun a ↦ if hk' : k < Φ.dimAt j then
          backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y j
            ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
          else 0) =
          fun a ↦
            (if hk' : k < Φ.dimAt j then
              actMask (Ψ a) j (fun i ↦ x i.1)
                ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
              else 0) *
            ∑ r ∈ Finset.range (Φ.dimAt (j + 1)),
              layerWeight (Ψ a) j r k *
                (if hr : r < Φ.dimAt (j + 1) then
                  backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y (j + 1)
                    ⟨r, (ANN.dimAt_eq_of_dims_eq (hdims a) (j + 1)).symm ▸ hr⟩
                else 0) := by
        ext a
        have hltω : j < (Ψ a).length := by rw [ANN.length_eq_of_dims_eq (hdims a)]; exact hlt
        simp only [dite_eq_left hk]
        rw [backpropDeltaSample_step (Ψ a) ell (fun i ↦ x i.1) y hj1 hltω]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Fintype.sum_equiv (finCongr (ANN.dimAt_eq_of_dims_eq (hdims a) (j + 1))) _ _
          fun r ↦ ?_
        have hr_lt : r.1 < Φ.dimAt (j + 1) :=
          r.isLt.trans_eq (ANN.dimAt_eq_of_dims_eq (hdims a) (j + 1))
        have hkω : k < (Ψ a).dimAt j := by
          rw [ANN.dimAt_eq_of_dims_eq (hdims a) j]; exact hk
        have hlw : layerWeight (Ψ a) j r.1 k =
            ((Ψ a).layerAt j).weight r ⟨k, hkω⟩ := by
          unfold layerWeight
          exact dite_eq_left ⟨r.isLt, hkω⟩
        simp only [finCongr_apply, Fin.val_cast, dite_eq_left hr_lt, hlw]
      rw [hfun]
      refine hact.mul (Finset.measurable_sum _ fun r _ ↦ ?_)
      exact (hw j r k).mul (ih r hj1_eq (by omega) (by omega))
    · have hfun : (fun a ↦ if hk' : k < Φ.dimAt j then
          backpropDeltaSample (Ψ a) ell (fun i ↦ x i.1) y j
            ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims a) j).symm ▸ hk'⟩
          else 0) = fun _ ↦ 0 := by
        ext a; exact dite_eq_right hk
      rw [hfun]; exact measurable_const

/-- Borel measurability of every layer weight and bias in the full training sequence `gdTrainSeq`
on `FullSampleSpace Φ`, given measurability of the loss derivatives `y' ↦ deriv (ell (Y i)) y'`. -/
theorem measurable_gdTrainSeq_layerWeight_layerBias (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ) (hout : Φ.outDim = 1)
    (hEll : ∀ i : Fin M, Measurable (deriv (ell (Y i)))) :
    ∀ n l r c,
      Measurable (fun ω : FullSampleSpace Φ ↦
        layerWeight (gdTrainSeq Φ ell X Y lamSeq eps
          (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n) l r c) ∧
      Measurable (fun ω : FullSampleSpace Φ ↦
        layerBias (gdTrainSeq Φ ell X Y lamSeq eps
          (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n) l r)
  | 0, _, _, _ => by
    simp only [gdTrainSeq_zero]
    exact ⟨measurable_const, measurable_const⟩
  | 1, _, _, _ => by
    simp only [gdTrainSeq_one]
    exact ⟨measurable_const, measurable_const⟩
  | n + 2, l, r, c => by
    have ih := measurable_gdTrainSeq_layerWeight_layerBias Φ ell X Y lamSeq eps hout hEll (n + 1)
    let θb : FullSampleSpace Φ → ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ :=
      fun ω m ↦ stepBiasNoise (ω m)
    let θw : FullSampleSpace Φ → ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ :=
      fun ω m ↦ stepWeightNoise (ω m)
    let Ψprev : FullSampleSpace Φ → ANN := fun ω ↦
      gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
    let Ψnext : FullSampleSpace Φ → ANN := fun ω ↦
      gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 2)
    have hdims_prev : ∀ ω, (Ψprev ω).dims = Φ.dims := fun ω ↦
      dims_gdTrainSeq Φ ell X Y lamSeq eps _ _ (n + 1)
    have hdims_next : ∀ ω, (Ψnext ω).dims = Φ.dims := fun ω ↦
      dims_gdTrainSeq Φ ell X Y lamSeq eps _ _ (n + 2)
    have hw_prev : ∀ l' r' c', Measurable (fun ω ↦ layerWeight (Ψprev ω) l' r' c') :=
      fun l' r' c' ↦ (ih l' r' c').1
    have hb_prev : ∀ l' r', Measurable (fun ω ↦ layerBias (Ψprev ω) l' r') :=
      fun l' r' ↦ (ih l' r' 0).2
    let hxNat : Fin M → ℕ → ℝ := fun i m ↦ if h : m < Φ.inDim then X i ⟨m, h⟩ else 0
    have hback : ∀ (i : Fin M) (j k : ℕ), 1 ≤ j → j ≤ Φ.length →
        Measurable (fun ω : FullSampleSpace Φ ↦
          if hk : k < Φ.dimAt j then
            backpropDeltaSample (Ψprev ω) ell
              (fun m ↦ castVec (ANN.inDim_eq_of_dims_eq (hdims_prev ω)) (X i) m) (Y i) j
              ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims_prev ω) j).symm ▸ hk⟩
          else 0) := by
      intro i j k hj1 hj2
      have hcast_eq : ∀ ω, (fun m : Fin (Ψprev ω).inDim ↦
          castVec (ANN.inDim_eq_of_dims_eq (hdims_prev ω)) (X i) m) =
          fun m ↦ hxNat i m.1 := fun ω ↦ by
        ext m
        have hm : m.1 < Φ.inDim := by rw [← ANN.inDim_eq_of_dims_eq (hdims_prev ω)]; exact m.isLt
        dsimp only [hxNat]
        rw [dite_eq_left hm]
        rfl
      simp_rw [hcast_eq]
      exact measurable_backpropDeltaSample_nat Φ Ψprev ell hdims_prev hw_prev hb_prev hout
        (hxNat i) (Y i) (hEll i) (Φ.length - j) j k (by omega) hj1 hj2
    have hexactBias : ∀ (j k : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length) (hk : k < Φ.dimAt j),
        Measurable (fun ω : FullSampleSpace Φ ↦
          exactBiasUpdate (Ψprev ω) ell
            (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1))
              (X i)) Y j
            ⟨k, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1) j).symm ▸ hk⟩) := by
      intro j k hj1 hj2 hk
      have hfun : (fun ω : FullSampleSpace Φ ↦
          exactBiasUpdate (Ψprev ω) ell
            (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1))
              (X i)) Y j
            ⟨k, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1) j).symm ▸ hk⟩) =
          fun ω ↦ (M : ℝ)⁻¹ * ∑ i : Fin M,
            if hk' : k < Φ.dimAt j then
              backpropDeltaSample (Ψprev ω) ell
                (fun m ↦ castVec (ANN.inDim_eq_of_dims_eq (hdims_prev ω)) (X i) m) (Y i) j
                ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims_prev ω) j).symm ▸ hk'⟩
            else 0 := by
        ext ω
        rw [exactBiasUpdate_def]
        simp only [dite_eq_left hk]
      rw [hfun]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hback i j k hj1 hj2)
    have hexactWeight : ∀ (j k m : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length)
        (hk : k < Φ.dimAt j) (hm : m < Φ.dimAt (j - 1)),
        Measurable (fun ω : FullSampleSpace Φ ↦
          exactWeightUpdate (Ψprev ω) ell
            (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1))
              (X i)) Y j
            ⟨k, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1) j).symm ▸ hk⟩
            ⟨m, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
              (j - 1)).symm ▸ hm⟩) := by
      intro j k m hj1 hj2 hk hm
      have hpost : ∀ i : Fin M, Measurable (fun ω : FullSampleSpace Φ ↦
          (if h1 : j = 1 then
            castVec (by subst h1; exact (Ψprev ω).dimAt_zero)
              (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i))
          else if h2 : 2 ≤ j ∧ j ≤ (Ψprev ω).length then
            multidimAct relu (preact (Ψprev ω) (j - 1) (by omega) (by omega)
              (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i)))
          else 0)
            ⟨m, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
              (j - 1)).symm ▸ hm⟩) := by
        intro i
        by_cases hj_eq : j = 1
        · subst hj_eq
          have hm0 : m < Φ.inDim := by rw [← Φ.dimAt_zero]; exact hm
          have hfun : (fun ω : FullSampleSpace Φ ↦
              (if h1 : (1 : ℕ) = 1 then
                castVec (h1 ▸ (Ψprev ω).dimAt_zero)
                  (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i))
              else if h2 : 2 ≤ 1 ∧ 1 ≤ (Ψprev ω).length then
                multidimAct relu (preact (Ψprev ω) 0 (by omega) (by omega)
                  (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i)))
              else 0)
                ⟨m, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1) 0).symm ▸ hm⟩) =
              fun _ ↦ X i ⟨m, hm0⟩ := by
            ext ω
            rw [dite_eq_left rfl, castVec_apply, castVec_apply]
            rfl
          rw [hfun]; exact measurable_const
        · have hj2_le : 2 ≤ j := by omega
          have hfun : (fun ω : FullSampleSpace Φ ↦
              (if h1 : j = 1 then
                castVec (by subst h1; exact (Ψprev ω).dimAt_zero)
                  (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i))
              else if h2 : 2 ≤ j ∧ j ≤ (Ψprev ω).length then
                multidimAct relu (preact (Ψprev ω) (j - 1) (by omega) (by omega)
                  (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i)))
              else 0)
                ⟨m, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
                  (j - 1)).symm ▸ hm⟩) =
              fun ω ↦ relu (preactNat (Ψprev ω) (j - 1) (hxNat i) m) := by
            ext ω
            have hj2ω : 2 ≤ j ∧ j ≤ (Ψprev ω).length :=
              ⟨hj2_le, by rw [ANN.length_eq_of_dims_eq (hdims_prev ω)]; exact hj2⟩
            have hmω : m < (Ψprev ω).dimAt (j - 1) := by
              rw [ANN.dimAt_eq_of_dims_eq (hdims_prev ω) (j - 1)]; exact hm
            rw [dite_eq_right hj_eq, dite_eq_left hj2ω, multidimAct_apply, preactNat,
              dite_eq_left ⟨by omega, by omega, hmω⟩]
            congr 2
            ext q
            have hq : q.1 < Φ.inDim := by
              rw [← ANN.inDim_eq_of_dims_eq (hdims_prev ω)]; exact q.isLt
            dsimp only [hxNat]
            rw [dite_eq_left hq]
            rfl
          rw [hfun]
          exact continuous_relu.measurable.comp
            (measurable_preactNat_family Φ Ψprev hdims_prev hw_prev hb_prev (hxNat i) (j - 1) m)
      have hfun : (fun ω : FullSampleSpace Φ ↦
          exactWeightUpdate (Ψprev ω) ell
            (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1))
              (X i)) Y j
            ⟨k, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1) j).symm ▸ hk⟩
            ⟨m, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
              (j - 1)).symm ▸ hm⟩) =
          fun ω ↦ (M : ℝ)⁻¹ * ∑ i : Fin M,
            (if hk' : k < Φ.dimAt j then
              backpropDeltaSample (Ψprev ω) ell
                (fun q ↦ castVec (ANN.inDim_eq_of_dims_eq (hdims_prev ω)) (X i) q) (Y i) j
                ⟨k, (ANN.dimAt_eq_of_dims_eq (hdims_prev ω) j).symm ▸ hk'⟩
            else 0) *
            (if h1 : j = 1 then
              castVec (by subst h1; exact (Ψprev ω).dimAt_zero)
                (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i))
            else if h2 : 2 ≤ j ∧ j ≤ (Ψprev ω).length then
              multidimAct relu (preact (Ψprev ω) (j - 1) (by omega) (by omega)
                (castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)) (X i)))
            else 0)
              ⟨m, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
                (j - 1)).symm ▸ hm⟩ := by
        ext ω
        rw [exactWeightUpdate_def, Matrix.of_apply]
        simp only [dite_eq_left hk]
      rw [hfun]
      exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (hback i j k hj1 hj2).mul (hpost i))
    constructor
    · by_cases h : l < Φ.length ∧ r < Φ.dimAt (l + 1) ∧ c < Φ.dimAt l
      · have hfun : (fun ω : FullSampleSpace Φ ↦ layerWeight (Ψnext ω) l r c) =
            fun ω ↦
              layerWeight (Ψprev ω) l r c -
                lamSeq (n + 1) * (1 + eps ⟨l, h.1⟩ * stepWeightNoise (ω (n + 1)) ⟨l, h.1⟩
                  ⟨r, h.2.1⟩) *
                  exactWeightUpdate (Ψprev ω) ell
                    (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω)
                      (n + 1)) (X i)) Y (l + 1)
                    ⟨r, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
                      (l + 1)).symm ▸ h.2.1⟩
                    ⟨c, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
                      ((l + 1) - 1)).symm ▸ h.2.2⟩ := by
          ext ω
          have hlω : l < (Ψprev ω).length := by
            rw [ANN.length_eq_of_dims_eq (hdims_prev ω)]; exact h.1
          have hr_prev : r < (Ψprev ω).dimAt (l + 1) := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims_prev ω) (l + 1)]; exact h.2.1
          have hc_prev : c < (Ψprev ω).dimAt l := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims_prev ω) l]; exact h.2.2
          have hr_next : r < (Ψnext ω).dimAt (l + 1) := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims_next ω) (l + 1)]; exact h.2.1
          have hc_next : c < (Ψnext ω).dimAt l := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims_next ω) l]; exact h.2.2
          have hstep := gdTrainSeq_succ_of_one_le Φ ell X Y lamSeq eps (θb ω) (θw ω)
            (n := n + 1) (by omega)
          have hprev_lw : layerWeight (Ψprev ω) l r c =
              ((Ψprev ω).layerAt l).weight ⟨r, hr_prev⟩ ⟨c, hc_prev⟩ := by
            unfold layerWeight; exact dite_eq_left ⟨hr_prev, hc_prev⟩
          have hnext_lw : layerWeight (Ψnext ω) l r c =
              ((Ψnext ω).layerAt l).weight ⟨r, hr_next⟩ ⟨c, hc_next⟩ := by
            unfold layerWeight; exact dite_eq_left ⟨hr_next, hc_next⟩
          rw [hnext_lw, hprev_lw]
          have hcast_w : ∀ (A B : ANN) (hAB : A = B) (hrA : r < A.dimAt (l + 1))
              (hcA : c < A.dimAt l),
              (A.layerAt l).weight ⟨r, hrA⟩ ⟨c, hcA⟩ =
              (B.layerAt l).weight ⟨r, hAB ▸ hrA⟩ ⟨c, hAB ▸ hcA⟩ := by
            intro A B hAB hrA hcA; subst hAB; rfl
          rw [hcast_w (Ψnext ω) _ hstep hr_next hc_next,
            layerAt_gdUpdateStep _ _ _ _ _ _ _ _ l hlω, AffineLayer.weight_cast,
            gdUpdateLayer_def]
          simp only [Fin.cast_mk, Matrix.of_apply]
          rfl
        rw [hfun]
        have hnoise : Measurable (fun ω : FullSampleSpace Φ ↦
            stepWeightNoise (ω (n + 1)) ⟨l, h.1⟩ ⟨r, h.2.1⟩) := by
          have h1 : Measurable (fun s : StepSampleSpace Φ ↦
              stepWeightNoise s ⟨l, h.1⟩ ⟨r, h.2.1⟩) := by
            simpa [stepWeightNoise_def] using
              measurable_pi_apply (⟨⟨l, h.1⟩, (true, ⟨r, h.2.1⟩)⟩ : StepNoiseIdx Φ)
          exact h1.comp (measurable_pi_apply (n + 1))
        exact (hw_prev l r c).sub ((measurable_const.mul (measurable_const.add
          (measurable_const.mul hnoise))).mul
          (hexactWeight (l + 1) r c (by omega) h.1 h.2.1 h.2.2))
      · have hfun : (fun ω : FullSampleSpace Φ ↦ layerWeight (Ψnext ω) l r c) = fun _ ↦ 0 := by
          ext ω
          by_cases hrc : r < (Ψnext ω).dimAt (l + 1) ∧ c < (Ψnext ω).dimAt l
          · exfalso; apply h
            rw [ANN.dimAt_eq_of_dims_eq (hdims_next ω) (l + 1),
              ANN.dimAt_eq_of_dims_eq (hdims_next ω) l] at hrc
            have hl : l < Φ.length := by
              by_contra hnl
              have h0 := Φ.dimAt_eq_zero_of_gt (show Φ.length < l + 1 by omega)
              omega
            exact ⟨hl, hrc⟩
          · unfold layerWeight; exact dite_eq_right hrc
        rw [hfun]; exact measurable_const
    · by_cases h : l < Φ.length ∧ r < Φ.dimAt (l + 1)
      · have hfun : (fun ω : FullSampleSpace Φ ↦ layerBias (Ψnext ω) l r) =
            fun ω ↦
              layerBias (Ψprev ω) l r -
                lamSeq (n + 1) * (1 + eps ⟨l, h.1⟩ * stepBiasNoise (ω (n + 1)) ⟨l, h.1⟩
                  ⟨r, h.2⟩) *
                  exactBiasUpdate (Ψprev ω) ell
                    (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω)
                      (n + 1)) (X i)) Y (l + 1)
                    ⟨r, (dimAt_gdTrainSeq Φ ell X Y lamSeq eps (θb ω) (θw ω) (n + 1)
                      (l + 1)).symm ▸ h.2⟩ := by
          ext ω
          have hlω : l < (Ψprev ω).length := by
            rw [ANN.length_eq_of_dims_eq (hdims_prev ω)]; exact h.1
          have hr_prev : r < (Ψprev ω).dimAt (l + 1) := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims_prev ω) (l + 1)]; exact h.2
          have hr_next : r < (Ψnext ω).dimAt (l + 1) := by
            rw [ANN.dimAt_eq_of_dims_eq (hdims_next ω) (l + 1)]; exact h.2
          have hstep := gdTrainSeq_succ_of_one_le Φ ell X Y lamSeq eps (θb ω) (θw ω)
            (n := n + 1) (by omega)
          have hprev_lb : layerBias (Ψprev ω) l r = ((Ψprev ω).layerAt l).bias ⟨r, hr_prev⟩ := by
            unfold layerBias; exact dite_eq_left hr_prev
          have hnext_lb : layerBias (Ψnext ω) l r = ((Ψnext ω).layerAt l).bias ⟨r, hr_next⟩ := by
            unfold layerBias; exact dite_eq_left hr_next
          rw [hnext_lb, hprev_lb]
          have hcast_b : ∀ (A B : ANN) (hAB : A = B) (hrA : r < A.dimAt (l + 1)),
              (A.layerAt l).bias ⟨r, hrA⟩ = (B.layerAt l).bias ⟨r, hAB ▸ hrA⟩ := by
            intro A B hAB hrA; subst hAB; rfl
          rw [hcast_b (Ψnext ω) _ hstep hr_next,
            layerAt_gdUpdateStep _ _ _ _ _ _ _ _ l hlω, AffineLayer.bias_cast,
            gdUpdateLayer_def]
          simp only [Fin.cast_mk]
          rfl
        rw [hfun]
        have hnoise : Measurable (fun ω : FullSampleSpace Φ ↦
            stepBiasNoise (ω (n + 1)) ⟨l, h.1⟩ ⟨r, h.2⟩) := by
          have h1 : Measurable (fun s : StepSampleSpace Φ ↦ stepBiasNoise s ⟨l, h.1⟩ ⟨r, h.2⟩) := by
            simpa [stepBiasNoise_def] using
              measurable_pi_apply (⟨⟨l, h.1⟩, (false, ⟨r, h.2⟩)⟩ : StepNoiseIdx Φ)
          exact h1.comp (measurable_pi_apply (n + 1))
        exact (hb_prev l r).sub ((measurable_const.mul (measurable_const.add
          (measurable_const.mul hnoise))).mul
          (hexactBias (l + 1) r (by omega) h.1 h.2))
      · have hfun : (fun ω : FullSampleSpace Φ ↦ layerBias (Ψnext ω) l r) = fun _ ↦ 0 := by
          ext ω
          by_cases hr : r < (Ψnext ω).dimAt (l + 1)
          · exfalso; apply h
            rw [ANN.dimAt_eq_of_dims_eq (hdims_next ω) (l + 1)] at hr
            have hl : l < Φ.length := by
              by_contra hnl
              have h0 := Φ.dimAt_eq_zero_of_gt (show Φ.length < l + 1 by omega)
              omega
            exact ⟨hl, hr⟩
          · unfold layerBias; exact dite_eq_right hr
        rw [hfun]; exact measurable_const

/-- Borel measurability of the `n`-th perturbed gradient descent affine piece count along `γ` on
`FullSampleSpace Φ`, given measurability of the loss derivatives `y' ↦ deriv (ell (Y i)) y'`. -/
theorem measurable_affinePieceCount_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hEll : ∀ i : Fin M, Measurable (deriv (ell (Y i)))) (n : ℕ) :
    Measurable (fun ω : FullSampleSpace Φ ↦
      (affinePieceCount
        ((gdTrainSeq Φ ell X Y lamSeq eps
          (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n).realize relu ∘
          castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps
            (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n) ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)) := by
  let Ψ : FullSampleSpace Φ → ANN := fun ω ↦
    gdTrainSeq Φ ell X Y lamSeq eps
      (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
  have hdims : ∀ ω, (Ψ ω).dims = Φ.dims := fun ω ↦
    dims_gdTrainSeq Φ ell X Y lamSeq eps _ _ n
  have hw : ∀ l r c, Measurable (fun ω ↦ layerWeight (Ψ ω) l r c) := fun l r c ↦
    (measurable_gdTrainSeq_layerWeight_layerBias Φ ell X Y lamSeq eps hout hEll n l r c).1
  have hb : ∀ l r, Measurable (fun ω ↦ layerBias (Ψ ω) l r) := fun l r ↦
    (measurable_gdTrainSeq_layerWeight_layerBias Φ ell X Y lamSeq eps hout hEll n l r 0).2
  exact measurable_affinePieceCount_ann_family Φ Ψ γ hdims hw hb hpos hout

end NeuralNetworkMeasurability

end Papers.arxiv_2210_00805
