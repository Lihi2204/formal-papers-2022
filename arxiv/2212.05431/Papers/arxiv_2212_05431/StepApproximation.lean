/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.StepFunctions
public import Papers.arxiv_2212_05431.TwoValuedDomination

import Mathlib.MeasureTheory.Measure.Regular

/-!
# Annihilating Step Approximation and Two-Valued Convex Domination

`L¹`-close annihilating step approximations and two-valued `{A_k, B_k}` step-function domination
for separately convex functions on `[0, 1)`:

1. **Annihilating step approximation**: `exists_stepApprox_annihilating`,
   approximating a system `φ_k : [0, 1) → [A_k, B_k]` (`A_k < 0 < B_k`) annihilating `M` on
   `[0, 1)` by `{[A_k, B_k]}`-valued step functions `f_k` on `[0, 1)` close in measure and
   preserving all `S ∈ M` product integrals.
2. **Canonical sign table and two-valued convex domination**:
   `canonicalSignTable`, `signPatternIndex`, and `exists_twoValued_step_dominating`, replacing
   bounded step functions `f_k` on `[0, 1)` by `{A_k, B_k}`-valued step functions `ξ_k` adapted to
   a canonical `2^n`-interval partition with identical multilinear moments and dominating
   separately convex expectations.

## Source correspondence

- Specification file: `main.tex`.
- Section 2:
  `exists_stepApprox_annihilating`, `exists_twoValued_step_dominating`.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2212_05431

/-! ### Annihilating step approximation on `[0, 1)` -/

private lemma isStepFunOn_indicator_union_Ico {k : ℕ} (α β : Fin k → ℝ)
    (hbounds : ∀ i, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1) :
    IsStepFunOn 0 1 ((⋃ i : Fin k, Set.Ico (α i) (β i)).indicator (1 : ℝ → ℝ)) := by
  induction k with
  | zero =>
    convert isStepFunOn_zero zero_le_one using 1
    ext t
    simp
  | succ k ih =>
    let A_set : Set ℝ := ⋃ i : Fin k, Set.Ico (α i.castSucc) (β i.castSucc)
    let B_set : Set ℝ := Set.Ico (α (Fin.last k)) (β (Fin.last k))
    have hunion : (⋃ i : Fin (k + 1), Set.Ico (α i) (β i)) = A_set ∪ B_set := by
      ext t
      simp only [Set.mem_iUnion, Fin.exists_fin_succ', Set.mem_union, A_set, B_set]
    have hfun : (A_set ∪ B_set).indicator (1 : ℝ → ℝ) =
        A_set.indicator 1 + B_set.indicator 1 - A_set.indicator 1 * B_set.indicator 1 := by
      ext t
      by_cases hA : t ∈ A_set <;> by_cases hB : t ∈ B_set <;> simp [hA, hB]
    rw [hunion, hfun]
    have hA_step : IsStepFunOn 0 1 (A_set.indicator (1 : ℝ → ℝ)) :=
      ih (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc) (fun i ↦ hbounds i.castSucc)
    have hB_step : IsStepFunOn 0 1 (B_set.indicator (1 : ℝ → ℝ)) := by
      simpa using isStepFunOn_indicator (hbounds (Fin.last k)).1 (hbounds (Fin.last k)).2.1
        (hbounds (Fin.last k)).2.2 1
    exact (hA_step.add hB_step).sub (hA_step.mul hB_step)

private lemma exists_Ico_union_approx_measurableSet {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (α β : Fin k → ℝ),
      (∀ i, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1) ∧
      volume.real (symmDiff E (⋃ i : Fin k, Set.Ico (α i) (β i))) < ε := by
  have hE_fin : volume E ≠ ⊤ :=
    ((measure_mono hE_sub).trans_lt measure_Ico_lt_top).ne
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  obtain ⟨U, hEU, hU_open, hU_fin, hUE_lt⟩ :=
    hE_meas.exists_isOpen_sdiff_lt hE_fin (ENNReal.ofReal_pos.mpr hhalf_pos).ne'
  let Q : Set (ℚ × ℚ) := {p | Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U}
  have hU_cover : U = ⋃ p : Q, Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨p, hxp⟩ ↦ p.2 hxp⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x (half_pos hr))
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x (half_pos hr))
    have hsub_ball : Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ Metric.ball x r := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact ⟨⟨(q₁, q₂), hsub_ball.trans hball⟩, ⟨hq₁b, hq₂a⟩⟩
  by_cases hQ_empty : Q = ∅
  · have hU_empty : U = ∅ := by
      rw [hU_cover, hQ_empty]
      simp
    have hE_empty : E = ∅ := Set.eq_empty_of_subset hEU hU_empty
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    simp [hE_empty, hε]
  · have : Nonempty Q := Set.nonempty_coe_sort.mpr (Set.nonempty_iff_ne_empty.mpr hQ_empty)
    obtain ⟨f, hf_surj⟩ := exists_surjective_nat Q
    let V : ℕ → Set ℝ := fun N ↦ ⋃ n ∈ Finset.range N, Set.Ioo ((f n).1.1 : ℝ) ((f n).1.2 : ℝ)
    have hV_sub : ∀ N, V N ⊆ U := by
      intro N x hx
      simp only [V, Set.mem_iUnion, Finset.mem_range] at hx
      rcases hx with ⟨n, _, hxn⟩
      exact (f n).2 hxn
    have hV_union : (⋃ N : ℕ, V N) = U := by
      ext x
      rw [hU_cover, Set.mem_iUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨N, hx⟩
        simp only [V, Set.mem_iUnion, Finset.mem_range] at hx
        rcases hx with ⟨n, _, hxn⟩
        exact ⟨f n, hxn⟩
      · rintro ⟨p, hxp⟩
        obtain ⟨n, rfl⟩ := hf_surj p
        refine ⟨n + 1, ?_⟩
        simp only [V, Set.mem_iUnion, Finset.mem_range]
        exact ⟨n, Nat.lt_succ_self n, hxp⟩
    have hV_mono : Monotone V := by
      intro N₁ N₂ hN x hx
      simp only [V, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      rcases hx with ⟨n, hn, hxn⟩
      exact ⟨n, hn.trans_le hN, hxn⟩
    have hV_meas : ∀ N, MeasurableSet (V N) := fun _ ↦
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
    have htend_V : Tendsto (fun N ↦ volume (V N)) atTop (nhds (volume U)) := by
      rw [← hV_union]
      exact tendsto_measure_iUnion_atTop hV_mono
    have htend_diff : Tendsto (fun N ↦ volume (U \ V N)) atTop (nhds 0) := by
      have heq : ∀ N, volume (U \ V N) = volume U - volume (V N) := fun N ↦
        measure_sdiff (hV_sub N) (hV_meas N).nullMeasurableSet
          ((measure_mono (hV_sub N)).trans_lt hU_fin).ne
      simp_rw [heq]
      rw [← tsub_self (volume U)]
      exact ENNReal.Tendsto.sub tendsto_const_nhds htend_V (Or.inr hU_fin.ne)
    have hev : ∀ᶠ N in atTop, volume (U \ V N) < ENNReal.ofReal (ε / 2) :=
      (tendsto_order.mp htend_diff).2 _ (ENNReal.ofReal_pos.mpr hhalf_pos)
    obtain ⟨N, hUV_lt⟩ := hev.exists
    let α : Fin N → ℝ := fun n ↦
      if ((f n.1).1.1 : ℝ) ≤ ((f n.1).1.2 : ℝ) then max 0 (min 1 ((f n.1).1.1 : ℝ)) else 0
    let β : Fin N → ℝ := fun n ↦
      if ((f n.1).1.1 : ℝ) ≤ ((f n.1).1.2 : ℝ) then max 0 (min 1 ((f n.1).1.2 : ℝ)) else 0
    have hbounds : ∀ n : Fin N, 0 ≤ α n ∧ α n ≤ β n ∧ β n ≤ 1 := by
      intro n
      dsimp only [α, β]
      split_ifs with hle
      · refine ⟨le_max_left _ _, ?_, max_le zero_le_one (min_le_left _ _)⟩
        exact max_le_max_left 0 (min_le_min_left 1 hle)
      · exact ⟨le_rfl, le_rfl, zero_le_one⟩
    let W : Set ℝ := ⋃ n : Fin N, Set.Ico (α n) (β n)
    have hVN_sub_W : V N ∩ Set.Ico (0 : ℝ) 1 ⊆ W := by
      rintro x ⟨hxV, hx01⟩
      simp only [V, Set.mem_iUnion, Finset.mem_range] at hxV
      rcases hxV with ⟨n, hn, hxn⟩
      have hle : ((f n).1.1 : ℝ) ≤ ((f n).1.2 : ℝ) := (hxn.1.trans hxn.2).le
      simp only [W, Set.mem_iUnion]
      refine ⟨⟨n, hn⟩, ?_, ?_⟩
      · dsimp only [α]
        simp only [hle, ↓reduceIte]
        exact max_le hx01.1 ((min_le_right _ _).trans hxn.1.le)
      · dsimp only [β]
        simp only [hle, ↓reduceIte]
        exact lt_max_of_lt_right (lt_min hx01.2 hxn.2)
    have hW_sub_VN : W \ (V N ∩ Set.Ico (0 : ℝ) 1) ⊆ (Finset.univ.image α : Set ℝ) := by
      rintro x ⟨hxW, hxnot⟩
      simp only [W, Set.mem_iUnion] at hxW
      rcases hxW with ⟨n, hxn⟩
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      refine ⟨n, ?_⟩
      by_contra hne
      have hlt_a : α n < x := lt_of_le_of_ne hxn.1 hne
      have hle : ((f n.1).1.1 : ℝ) ≤ ((f n.1).1.2 : ℝ) := by
        by_contra hnot
        have hα0 : α n = 0 := by dsimp only [α]; simp only [hnot, ↓reduceIte]
        have hβ0 : β n = 0 := by dsimp only [β]; simp only [hnot, ↓reduceIte]
        rw [hα0, hβ0] at hxn
        exact not_lt_of_ge hxn.1 hxn.2
      have hα_eq : α n = max 0 (min 1 ((f n.1).1.1 : ℝ)) := by
        dsimp only [α]; simp only [hle, ↓reduceIte]
      have hβ_eq : β n = max 0 (min 1 ((f n.1).1.2 : ℝ)) := by
        dsimp only [β]; simp only [hle, ↓reduceIte]
      have hx0 : 0 ≤ x := (hbounds n).1.trans hxn.1
      have hx1 : x < 1 := hxn.2.trans_le (hbounds n).2.2
      have hx_gt : ((f n.1).1.1 : ℝ) < x := by
        have hmin_lt : min 1 ((f n.1).1.1 : ℝ) < x := (le_max_right 0 _).trans_lt (hα_eq ▸ hlt_a)
        rcases min_cases 1 ((f n.1).1.1 : ℝ) with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith
      have hx_lt : x < ((f n.1).1.2 : ℝ) := by
        have hx_lt_max : x < max 0 (min 1 ((f n.1).1.2 : ℝ)) := hβ_eq ▸ hxn.2
        rcases lt_max_iff.mp hx_lt_max with h0 | hmin
        · linarith
        · exact (lt_min_iff.mp hmin).2
      apply hxnot
      refine ⟨?_, ⟨hx0, hx1⟩⟩
      simp only [V, Set.mem_iUnion, Finset.mem_range]
      exact ⟨n.1, n.2, ⟨hx_gt, hx_lt⟩⟩
    have hW_diff_zero : volume (W \ (V N ∩ Set.Ico (0 : ℝ) 1)) = 0 :=
      measure_mono_null hW_sub_VN ((Finset.finite_toSet (Finset.univ.image α)).measure_zero volume)
    have hEW_sub : symmDiff E W ⊆ (U \ E) ∪ ((U \ V N) ∪ (W \ (V N ∩ Set.Ico (0 : ℝ) 1))) := by
      intro x hx
      rw [Set.mem_symmDiff] at hx
      rcases hx with ⟨hxE, hxW⟩ | ⟨hxW, hxE⟩
      · right; left
        exact ⟨hEU hxE, fun hxV ↦ hxW (hVN_sub_W ⟨hxV, hE_sub hxE⟩)⟩
      · by_cases hxV : x ∈ V N ∩ Set.Ico (0 : ℝ) 1
        · left
          exact ⟨hV_sub N hxV.1, hxE⟩
        · right; right
          exact ⟨hxW, hxV⟩
    have hvol_lt : volume (symmDiff E W) < ENNReal.ofReal ε := by
      have hUV_lt0 : volume (U \ V N) + 0 < ENNReal.ofReal (ε / 2) + 0 := by simpa using hUV_lt
      calc volume (symmDiff E W)
          ≤ volume ((U \ E) ∪ ((U \ V N) ∪ (W \ (V N ∩ Set.Ico (0 : ℝ) 1)))) :=
            measure_mono hEW_sub
        _ ≤ volume (U \ E) + (volume (U \ V N) + volume (W \ (V N ∩ Set.Ico (0 : ℝ) 1))) :=
            (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
        _ < ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (ε / 2) + 0) := by
            rw [hW_diff_zero]
            exact ENNReal.add_lt_add hUE_lt hUV_lt0
        _ = ENNReal.ofReal ε := by
            rw [add_zero, ← ENNReal.ofReal_add hhalf_pos.le hhalf_pos.le, add_halves]
    refine ⟨N, α, β, hbounds, ?_⟩
    rw [Measure.real, ← ENNReal.toReal_ofReal hε.le]
    exact (ENNReal.toReal_lt_toReal
      (lt_of_lt_of_le hvol_lt ENNReal.ofReal_lt_top.le).ne
      ENNReal.ofReal_ne_top).mpr hvol_lt

private lemma exists_stepApprox_L1 {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ≤ 0) (hb₀ : 0 ≤ b₀)
    (hψ_mem : ∀ x ∈ Set.Ico (0 : ℝ) 1, ψ x ∈ Set.Icc a₀ b₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → ℝ,
      IsStepFunOn 0 1 g ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, g x ∈ Set.Icc a₀ b₀) ∧
      ∫ x in Set.Ico (0 : ℝ) 1, |ψ x - g x| < η := by
  let R : ℝ := max (-a₀) b₀ + 1
  have hR_pos : 0 < R := by
    dsimp only [R]
    linarith [le_max_right (-a₀) b₀]
  have hψ_abs : ∀ x ∈ Set.Ico (0 : ℝ) 1, |ψ x| ≤ R - 1 := by
    intro x hx
    have hmem := hψ_mem x hx
    dsimp only [R]
    rw [add_sub_cancel_right]
    exact abs_le.mpr ⟨by linarith [hmem.1, le_max_left (-a₀) b₀],
      hmem.2.trans (le_max_right (-a₀) b₀)⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * R / (η / 2))
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M₀)
  have hstep_width : 2 * R / (M : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : 2 * R < (M₀ : ℝ) * (η / 2) := (div_lt_iff₀ (half_pos hη)).mp hM₀
    have h2 : (M₀ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self M₀)
    nlinarith [half_pos hη]
  let c : Fin M → ℝ := fun m ↦ -R + (m : ℝ) * (2 * R / (M : ℝ))
  let d_pt : Fin M → ℝ := fun m ↦ -R + ((m : ℝ) + 1) * (2 * R / (M : ℝ))
  let E : Fin M → Set ℝ := fun m ↦ (ψ ⁻¹' Set.Ico (c m) (d_pt m)) ∩ Set.Ico (0 : ℝ) 1
  have hE_meas : ∀ m : Fin M, MeasurableSet (E m) := fun m ↦
    (hψ_meas measurableSet_Ico).inter measurableSet_Ico
  have hE_sub : ∀ m : Fin M, E m ⊆ Set.Ico (0 : ℝ) 1 := fun _ ↦ Set.inter_subset_right
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hm₁ := hx₁.1
    have hm₂ := hx₂.1
    simp only [Set.mem_preimage, Set.mem_Ico, c, d_pt] at hm₁ hm₂
    have hwidth_pos : 0 < 2 * R / (M : ℝ) := div_pos (mul_pos zero_lt_two hR_pos) hM_pos
    have hlt1 : ((m₁ : ℕ) : ℝ) < ((m₂ : ℕ) : ℝ) + 1 :=
      (mul_lt_mul_iff_of_pos_right hwidth_pos).mp (by linarith [hm₁.1, hm₂.2])
    have hlt2 : ((m₂ : ℕ) : ℝ) < ((m₁ : ℕ) : ℝ) + 1 :=
      (mul_lt_mul_iff_of_pos_right hwidth_pos).mp (by linarith [hm₂.1, hm₁.2])
    have hnat1 : (m₁ : ℕ) < (m₂ : ℕ) + 1 := by exact_mod_cast hlt1
    have hnat2 : (m₂ : ℕ) < (m₁ : ℕ) + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  have hE_union : (⋃ m : Fin M, E m) = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
    have habs := abs_le.mp (hψ_abs x hx)
    have hlow : -R ≤ ψ x := by linarith [habs.1]
    have hhigh : ψ x < R := by linarith [habs.2]
    let k_nat : ℕ := Nat.floor ((ψ x + R) / (2 * R / (M : ℝ)))
    have hwidth_pos : 0 < 2 * R / (M : ℝ) := div_pos (mul_pos zero_lt_two hR_pos) hM_pos
    have hq_nonneg : 0 ≤ (ψ x + R) / (2 * R / (M : ℝ)) :=
      div_nonneg (by linarith) hwidth_pos.le
    have hq_lt : (ψ x + R) / (2 * R / (M : ℝ)) < (M : ℝ) := by
      rw [div_lt_iff₀ hwidth_pos]
      have : (M : ℝ) * (2 * R / (M : ℝ)) = 2 * R := mul_div_cancel₀ _ hM_pos.ne'
      linarith
    have hk_lt : k_nat < M := by
      rw [← @Nat.cast_lt ℝ]
      exact (Nat.floor_le hq_nonneg).trans_lt hq_lt
    refine ⟨⟨k_nat, hk_lt⟩, ⟨?_, ?_⟩, hx⟩
    · simp only [c]
      have hfl : (k_nat : ℝ) ≤ (ψ x + R) / (2 * R / (M : ℝ)) := Nat.floor_le hq_nonneg
      rw [le_div_iff₀ hwidth_pos] at hfl
      linarith
    · simp only [d_pt]
      have hfl : (ψ x + R) / (2 * R / (M : ℝ)) < (k_nat : ℝ) + 1 :=
        Nat.lt_floor_add_one ((ψ x + R) / (2 * R / (M : ℝ)))
      rw [div_lt_iff₀ hwidth_pos] at hfl
      linarith
  have hc_abs : ∀ m : Fin M, |c m| ≤ R := by
    intro m
    dsimp only [c]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hmM : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr m.2.le
    have hwidth_pos : 0 < 2 * R / (M : ℝ) := div_pos (mul_pos zero_lt_two hR_pos) hM_pos
    rw [abs_le]
    constructor
    · nlinarith
    · have : (m : ℝ) * (2 * R / (M : ℝ)) ≤ (M : ℝ) * (2 * R / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hmM hwidth_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this
      linarith
  let eps_m : ℝ := (η / 2) / ((M : ℝ) * R)
  have heps_pos : 0 < eps_m := div_pos (half_pos hη) (mul_pos hM_pos hR_pos)
  have hex_W : ∀ m : Fin M, ∃ (k : ℕ) (α β : Fin k → ℝ),
      (∀ i, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1) ∧
      volume.real (symmDiff (E m) (⋃ i : Fin k, Set.Ico (α i) (β i))) < eps_m :=
    fun m ↦ exists_Ico_union_approx_measurableSet (hE_meas m) (hE_sub m) heps_pos
  choose k_m α_m β_m hbounds_m hsymm_m using hex_W
  let W : Fin M → Set ℝ := fun m ↦ ⋃ i : Fin (k_m m), Set.Ico (α_m m i) (β_m m i)
  let g₀ : ℝ → ℝ := fun x ↦ ∑ m : Fin M, c m * (W m).indicator 1 x
  let g : ℝ → ℝ := fun x ↦ max a₀ (min b₀ (g₀ x))
  have hg₀_step : IsStepFunOn 0 1 g₀ :=
    IsStepFunOn.finset_sum Finset.univ zero_le_one fun m _ ↦
      (isStepFunOn_indicator_union_Ico (α_m m) (β_m m) (hbounds_m m)).smul (c m)
  have hg_step : IsStepFunOn 0 1 g := hg₀_step.clamp ha₀ hb₀
  have hg_mem : ∀ x ∈ Set.Ico (0 : ℝ) 1, g x ∈ Set.Icc a₀ b₀ := by
    intro x _
    dsimp only [g]
    exact ⟨le_max_left _ _, max_le (ha₀.trans hb₀) (min_le_left _ _)⟩
  refine ⟨g, hg_step, hg_mem, ?_⟩
  let s : ℝ → ℝ := fun x ↦ ∑ m : Fin M, c m * (E m).indicator 1 x
  have hpointwise : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      |ψ x - g x| ≤ 2 * R / (M : ℝ) + ∑ m : Fin M, R * (symmDiff (E m) (W m)).indicator 1 x := by
    intro x hx
    have hclamp_close : |ψ x - g x| ≤ |ψ x - g₀ x| := by
      have hψx := hψ_mem x hx
      have hneg := neg_abs_le (ψ x - g₀ x)
      have hpos_abs := le_abs_self (ψ x - g₀ x)
      dsimp only [g]
      rw [abs_le]
      rcases le_total (g₀ x) b₀ with h1 | h1
      · rw [min_eq_right h1]
        rcases le_total a₀ (g₀ x) with h2 | h2
        · rw [max_eq_right h2]
          exact ⟨hneg, hpos_abs⟩
        · rw [max_eq_left h2]
          exact ⟨by linarith [hψx.1], by linarith [hneg]⟩
      · rw [min_eq_left h1, max_eq_right (ha₀.trans hb₀)]
        exact ⟨by linarith [hpos_abs], by linarith [hψx.2]⟩
    have hxU : x ∈ ⋃ m : Fin M, E m := hE_union.symm ▸ hx
    obtain ⟨m₀, hxm₀⟩ := Set.mem_iUnion.mp hxU
    have hsx : s x = c m₀ := by
      dsimp only [s]
      rw [Finset.sum_eq_single m₀]
      · simp [Set.indicator_of_mem hxm₀]
      · intro m _ hne
        have hdisj := hE_disj hne
        rw [Function.onFun, Set.disjoint_left] at hdisj
        simp [Set.indicator_of_notMem (fun h ↦ hdisj h hxm₀)]
      · intro hmem
        exact absurd (Finset.mem_univ m₀) hmem
    have hψ_s : |ψ x - s x| ≤ 2 * R / (M : ℝ) := by
      rw [hsx]
      have hm₀_mem := hxm₀.1
      simp only [Set.mem_preimage, Set.mem_Ico, c, d_pt] at hm₀_mem
      rw [abs_le]
      constructor <;> linarith [hm₀_mem.1, hm₀_mem.2]
    have hs_g₀ : |s x - g₀ x| ≤ ∑ m : Fin M, R * (symmDiff (E m) (W m)).indicator 1 x := by
      dsimp only [s, g₀]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      refine mul_le_mul (hc_abs m) ?_ (abs_nonneg _) hR_pos.le
      by_cases hxE : x ∈ E m <;> by_cases hxW : x ∈ W m
      · have hnot : x ∉ symmDiff (E m) (W m) := by simp [Set.mem_symmDiff, hxE, hxW]
        simp [Set.indicator_of_mem hxE, Set.indicator_of_mem hxW, Set.indicator_of_notMem hnot]
      · have hmem : x ∈ symmDiff (E m) (W m) := by simp [Set.mem_symmDiff, hxE, hxW]
        simp [Set.indicator_of_mem hxE, Set.indicator_of_notMem hxW, Set.indicator_of_mem hmem]
      · have hmem : x ∈ symmDiff (E m) (W m) := by simp [Set.mem_symmDiff, hxE, hxW]
        simp [Set.indicator_of_notMem hxE, Set.indicator_of_mem hxW, Set.indicator_of_mem hmem]
      · have hnot : x ∉ symmDiff (E m) (W m) := by simp [Set.mem_symmDiff, hxE, hxW]
        simp [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxW,
          Set.indicator_of_notMem hnot]
    calc |ψ x - g x|
        ≤ |ψ x - g₀ x| := hclamp_close
      _ ≤ |ψ x - s x| + |s x - g₀ x| := abs_sub_le _ _ _
      _ ≤ 2 * R / (M : ℝ) + ∑ m : Fin M, R * (symmDiff (E m) (W m)).indicator 1 x :=
          add_le_add hψ_s hs_g₀
  have hmeas_W : ∀ m : Fin M, MeasurableSet (W m) := fun _ ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  have hsub_symm : ∀ m : Fin M, symmDiff (E m) (W m) ⊆ Set.Ico (0 : ℝ) 1 := by
    intro m x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨hxE, _⟩ | ⟨hxW, _⟩
    · exact hE_sub m hxE
    · simp only [W, Set.mem_iUnion] at hxW
      rcases hxW with ⟨i, hxi⟩
      exact ⟨(hbounds_m m i).1.trans hxi.1, hxi.2.trans_le (hbounds_m m i).2.2⟩
  have hfin_symm : ∀ m : Fin M, volume (symmDiff (E m) (W m)) ≠ ⊤ := fun m ↦
    ((measure_mono (hsub_symm m)).trans_lt measure_Ico_lt_top).ne
  have hint_lhs : IntegrableOn (fun x ↦ |ψ x - g x|) (Set.Ico (0 : ℝ) 1) :=
    ((IntegrableOn.of_bound measure_Ico_lt_top hψ_meas.aestronglyMeasurable R
      (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          rw [Real.norm_eq_abs]; linarith [hψ_abs x hx])).sub (hg_step.integrableOn _)).norm
  have hint_rhs : IntegrableOn
      (fun x ↦ 2 * R / (M : ℝ) + ∑ m : Fin M, R * (symmDiff (E m) (W m)).indicator 1 x)
      (Set.Ico (0 : ℝ) 1) := by
    refine (integrableOn_const (hs := measure_Ico_lt_top.ne)).add ?_
    refine (integrable_finsetSum Finset.univ fun m _ ↦ ?_).integrableOn
    refine Integrable.const_mul ?_ R
    rw [integrable_indicator_iff ((hE_meas m).symmDiff (hmeas_W m))]
    exact integrableOn_const (hs := hfin_symm m)
  calc ∫ x in Set.Ico (0 : ℝ) 1, |ψ x - g x|
      ≤ ∫ x in Set.Ico (0 : ℝ) 1,
          (2 * R / (M : ℝ) + ∑ m : Fin M, R * (symmDiff (E m) (W m)).indicator 1 x) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ico hpointwise
    _ = 2 * R / (M : ℝ) + ∑ m : Fin M, R * volume.real (symmDiff (E m) (W m)) := by
        rw [integral_add (integrableOn_const (hs := measure_Ico_lt_top.ne))
          ((integrable_finsetSum Finset.univ fun m _ ↦
            (Integrable.const_mul (by
              rw [integrable_indicator_iff ((hE_meas m).symmDiff (hmeas_W m))]
              exact integrableOn_const (hs := hfin_symm m)) R)).integrableOn)]
        congr 1
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_mul]
        · rw [integral_finsetSum Finset.univ]
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [integral_const_mul, integral_indicator ((hE_meas m).symmDiff (hmeas_W m))]
            simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real, Measure.restrict_apply ((hE_meas m).symmDiff (hmeas_W m)),
              Set.inter_eq_left.mpr (hsub_symm m)]
          · intro m _
            refine (Integrable.integrableOn ?_).const_mul R
            rw [integrable_indicator_iff ((hE_meas m).symmDiff (hmeas_W m))]
            exact integrableOn_const (hs := hfin_symm m)
    _ < η / 2 + ∑ _m : Fin M, R * eps_m := by
        refine add_lt_add_of_lt_of_le hstep_width (Finset.sum_le_sum fun m _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hsymm_m m).le hR_pos.le
    _ = η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [eps_m]
        rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hM_pos hR_pos).ne', add_halves]

private lemma abs_integral_prod_sub_le {n : ℕ} (S : Finset (Fin n)) {φ g : Fin n → ℝ → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hg_meas : ∀ k, Measurable (g k))
    {R : ℝ} (hR1 : 1 ≤ R)
    (hφ_bd : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, |φ k x| ≤ R)
    (hg_bd : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, |g k x| ≤ R)
    {η : ℝ}
    (hL1 : ∀ k, ∫ x in Set.Ico (0 : ℝ) 1, |φ k x - g k x| ≤ η) :
    |∫ x in Set.Ico (0 : ℝ) 1, (∏ j ∈ S, φ j x - ∏ j ∈ S, g j x)| ≤
      (S.card : ℝ) * R ^ S.card * η := by
  classical
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hpoint : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      |∏ j ∈ S, φ j x - ∏ j ∈ S, g j x| ≤ ∑ j ∈ S, R ^ S.card * |φ j x - g j x| := by
    intro x hx
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha]
      have hdecomp : φ a x * ∏ j ∈ s, φ j x - g a x * ∏ j ∈ s, g j x =
          (φ a x - g a x) * ∏ j ∈ s, φ j x + g a x * (∏ j ∈ s, φ j x - ∏ j ∈ s, g j x) := by ring
      rw [hdecomp]
      have h1 : |(φ a x - g a x) * ∏ j ∈ s, φ j x| ≤ R ^ (s.card + 1) * |φ a x - g a x| := by
        rw [abs_mul, Finset.abs_prod]
        have hprod : ∏ j ∈ s, |φ j x| ≤ R ^ s.card :=
          prod_abs_le_pow s hR0 fun j _ ↦ hφ_bd j x hx
        have hR_le : R ^ s.card ≤ R ^ (s.card + 1) := pow_le_pow_right₀ hR1 (Nat.le_succ _)
        calc |φ a x - g a x| * ∏ j ∈ s, |φ j x|
            ≤ |φ a x - g a x| * R ^ (s.card + 1) :=
              mul_le_mul_of_nonneg_left (hprod.trans hR_le) (abs_nonneg _)
          _ = R ^ (s.card + 1) * |φ a x - g a x| := mul_comm _ _
      have h2 : |g a x * (∏ j ∈ s, φ j x - ∏ j ∈ s, g j x)| ≤
          ∑ j ∈ s, R ^ (s.card + 1) * |φ j x - g j x| := by
        rw [abs_mul]
        calc |g a x| * |∏ j ∈ s, φ j x - ∏ j ∈ s, g j x|
            ≤ R * ∑ j ∈ s, R ^ s.card * |φ j x - g j x| :=
              mul_le_mul (hg_bd a x hx) ih (abs_nonneg _) hR0
          _ = ∑ j ∈ s, R ^ (s.card + 1) * |φ j x - g j x| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← mul_assoc, ← pow_succ']
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hint_prod : ∀ h : Fin n → ℝ → ℝ, (∀ k, Measurable (h k)) →
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, |h k x| ≤ R) →
      IntegrableOn (fun x ↦ ∏ j ∈ S, h j x) (Set.Ico (0 : ℝ) 1) := by
    intro h hh_meas hh_bd
    refine IntegrableOn.of_bound measure_Ico_lt_top
      (Finset.measurable_prod S fun j _ ↦ hh_meas j).aestronglyMeasurable (R ^ S.card) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact prod_abs_le_pow S hR0 fun j _ ↦ hh_bd j x hx
  have hint_lhs : IntegrableOn (fun x ↦ |∏ j ∈ S, φ j x - ∏ j ∈ S, g j x|) (Set.Ico (0 : ℝ) 1) :=
    ((hint_prod φ hφ_meas hφ_bd).sub (hint_prod g hg_meas hg_bd)).norm
  have hint_each : ∀ j : Fin n, IntegrableOn (fun x ↦ |φ j x - g j x|) (Set.Ico (0 : ℝ) 1) := by
    intro j
    refine IntegrableOn.of_bound measure_Ico_lt_top
      ((hφ_meas j).sub (hg_meas j)).norm.aestronglyMeasurable (2 * R) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_sub_le (φ j x) 0 (g j x)
    simp only [sub_zero, zero_sub, abs_neg] at h1
    linarith [h1, hφ_bd j x hx, hg_bd j x hx]
  have hint_rhs : IntegrableOn (fun x ↦ ∑ j ∈ S, R ^ S.card * |φ j x - g j x|)
      (Set.Ico (0 : ℝ) 1) :=
    integrable_finsetSum S fun j _ ↦ (hint_each j).const_mul (R ^ S.card)
  calc |∫ x in Set.Ico (0 : ℝ) 1, (∏ j ∈ S, φ j x - ∏ j ∈ S, g j x)|
      ≤ ∫ x in Set.Ico (0 : ℝ) 1, |∏ j ∈ S, φ j x - ∏ j ∈ S, g j x| :=
        by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ ∏ j ∈ S, φ j x - ∏ j ∈ S, g j x)
    _ ≤ ∫ x in Set.Ico (0 : ℝ) 1, ∑ j ∈ S, R ^ S.card * |φ j x - g j x| :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ico hpoint
    _ = ∑ j ∈ S, R ^ S.card * ∫ x in Set.Ico (0 : ℝ) 1, |φ j x - g j x| := by
        rw [integral_finsetSum S (fun j _ ↦ (hint_each j).const_mul (R ^ S.card))]
        refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ _j ∈ S, R ^ S.card * η :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hL1 j) (pow_nonneg hR0 _)
    _ = (S.card : ℝ) * R ^ S.card * η := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma mul_lt_one_of_lt_inv {μ x : ℝ} (hμ : 0 ≤ μ) (hx : x < (1 + μ)⁻¹) :
    (1 + μ) * x < 1 := by
  have hpos : 0 < 1 + μ := by linarith
  calc (1 + μ) * x < (1 + μ) * (1 + μ)⁻¹ := mul_lt_mul_of_pos_left hx hpos
    _ = 1 := mul_inv_cancel₀ hpos.ne'

private lemma integral_step_shift_diff_le {h : ℝ → ℝ} (hh : IsStepFunOn 0 1 h)
    {m : ℕ} {y : Fin (m + 1) → ℝ} {v : Fin m → ℝ}
    (hy0 : y 0 = 0) (hylast : y (Fin.last m) = 1) (hymono : Monotone y)
    (hval : ∀ j : Fin m, ∀ t ∈ Set.Ico (y j.castSucc) (y j.succ), h t = v j)
    {R : ℝ} (hR : 0 ≤ R) (hh_bd : ∀ x ∈ Set.Ico (0 : ℝ) 1, |h x| ≤ R)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ x in Set.Ico (0 : ℝ) ((1 + μ)⁻¹), |h x - h ((1 + μ) * x)| ≤
      2 * R * (m : ℝ) * μ := by
  have hpos : 0 < 1 + μ := by linarith
  have hinv_le_one : (1 + μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hpoint : ∀ x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹),
      |h x - h ((1 + μ) * x)| ≤
        ∑ j : Fin m, (2 * R) * (Set.Ico (y j.succ - μ) (y j.succ)).indicator 1 x := by
    intro x hx
    have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hinv_le_one⟩
    have hx_scaled01 : (1 + μ) * x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨mul_nonneg hpos.le hx.1, mul_lt_one_of_lt_inv hμ hx.2⟩
    have hx' : x ∈ Set.Ico (y 0) (y (Fin.last m)) := by rwa [hy0, hylast]
    obtain ⟨j₀, hj₀, _⟩ := exists_unique_subinterval hymono hx'
    by_cases hscaled_in : (1 + μ) * x ∈ Set.Ico (y j₀.castSucc) (y j₀.succ)
    · rw [hval j₀ x hj₀, hval j₀ ((1 + μ) * x) hscaled_in, sub_self, abs_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · have hge_succ : y j₀.succ ≤ (1 + μ) * x := by
        by_contra hlt
        push Not at hlt
        apply hscaled_in
        refine ⟨hj₀.1.trans ?_, hlt⟩
        nlinarith [hx.1]
      have hle_plus : (1 + μ) * x ≤ x + μ := by nlinarith [hx01.2]
      have hx_band : x ∈ Set.Ico (y j₀.succ - μ) (y j₀.succ) := ⟨by linarith, hj₀.2⟩
      have habs_le : |h x - h ((1 + μ) * x)| ≤ 2 * R := by
        have h1 := abs_sub_le (h x) 0 (h ((1 + μ) * x))
        simp only [sub_zero, zero_sub, abs_neg] at h1
        linarith [h1, hh_bd x hx01, hh_bd ((1 + μ) * x) hx_scaled01]
      calc |h x - h ((1 + μ) * x)|
          ≤ (2 * R) * (Set.Ico (y j₀.succ - μ) (y j₀.succ)).indicator 1 x := by
            simp [Set.indicator_of_mem hx_band, habs_le]
        _ ≤ ∑ j : Fin m, (2 * R) * (Set.Ico (y j.succ - μ) (y j.succ)).indicator 1 x :=
            Finset.single_le_sum (f := fun j : Fin m ↦
              (2 * R) * (Set.Ico (y j.succ - μ) (y j.succ)).indicator 1 x)
              (fun j _ ↦ mul_nonneg (by positivity)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (Finset.mem_univ j₀)
  have hint_lhs : IntegrableOn (fun x ↦ |h x - h ((1 + μ) * x)|) (Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) := by
    have h1 := hh.integrableOn (Set.Ico (0 : ℝ) ((1 + μ)⁻¹))
    have h2 : IntegrableOn (fun x ↦ h ((1 + μ) * x)) (Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) := by
      have hsc := ((hh.extend_Ico le_rfl (by linarith)).rescale hμ)
      refine (hsc.integrableOn (Set.Ico (0 : ℝ) ((1 + μ)⁻¹))).congr_fun
        (fun x (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) ↦ ?_) measurableSet_Ico
      dsimp only
      have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hinv_le_one⟩
      exact ite_mem_pos hx01 _ _
    exact (h1.sub h2).norm
  have hint_rhs : IntegrableOn
      (fun x ↦ ∑ j : Fin m, (2 * R) * (Set.Ico (y j.succ - μ) (y j.succ)).indicator 1 x)
      (Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) := by
    refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).integrableOn
    refine Integrable.const_mul ?_ (2 * R)
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne)
  calc ∫ x in Set.Ico (0 : ℝ) ((1 + μ)⁻¹), |h x - h ((1 + μ) * x)|
      ≤ ∫ x in Set.Ico (0 : ℝ) ((1 + μ)⁻¹),
          ∑ j : Fin m, (2 * R) * (Set.Ico (y j.succ - μ) (y j.succ)).indicator 1 x :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ico hpoint
    _ = ∑ j : Fin m, (2 * R) *
          ∫ x in Set.Ico (0 : ℝ) ((1 + μ)⁻¹),
            (Set.Ico (y j.succ - μ) (y j.succ)).indicator 1 x := by
        rw [integral_finsetSum Finset.univ]
        · refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        · intro j _
          refine (Integrable.integrableOn ?_).const_mul (2 * R)
          rw [integrable_indicator_iff measurableSet_Ico]
          exact integrableOn_const (hs := measure_Ico_lt_top.ne)
    _ ≤ ∑ _j : Fin m, (2 * R) * μ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [integral_indicator measurableSet_Ico]
        simp only [Pi.one_apply]
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply measurableSet_Ico]
        calc (volume (Set.Ico (y j.succ - μ) (y j.succ) ∩ Set.Ico 0 (1 + μ)⁻¹)).toReal
            ≤ (volume (Set.Ico (y j.succ - μ) (y j.succ))).toReal :=
              ENNReal.toReal_mono measure_Ico_lt_top.ne (measure_mono Set.inter_subset_left)
          _ = μ := by
              rw [Real.volume_Ico, show y j.succ - (y j.succ - μ) = μ by ring,
                ENNReal.toReal_ofReal hμ]
    _ = 2 * R * (m : ℝ) * μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma integral_Ico_left_comp_mul_le {f₁ f₂ : ℝ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ x in Set.Ico (0 : ℝ) ((1 + μ)⁻¹), |f₁ ((1 + μ) * x) - f₂ ((1 + μ) * x)| ≤
      ∫ z in Set.Ico (0 : ℝ) 1, |f₁ z - f₂ z| := by
  have hpos : 0 < 1 + μ := by linarith
  have hinv_le_one : (1 + μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcov := integral_Ico_mul_left hpos
    (fun u ↦ (Set.Ico (0 : ℝ) 1).indicator (fun z ↦ |f₁ z - f₂ z|) u)
  have hlhs_eq : ∫ x in Set.Ico (0 : ℝ) ((1 + μ)⁻¹), |f₁ ((1 + μ) * x) - f₂ ((1 + μ) * x)| =
      ∫ x in Set.Ico (0 : ℝ) 1,
        (Set.Ico (0 : ℝ) 1).indicator (fun z ↦ |f₁ z - f₂ z|) ((1 + μ) * x) := by
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico]
    congr 1; ext x
    dsimp only [Set.indicator]
    by_cases hxL : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹)
    · have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxL.1, hxL.2.trans_le hinv_le_one⟩
      have hux : (1 + μ) * x ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨mul_nonneg hpos.le hxL.1, mul_lt_one_of_lt_inv hμ hxL.2⟩
      simp only [hxL, hx01, hux, ↓reduceIte]
    · simp only [hxL, ↓reduceIte]
      by_cases hx01 : x ∈ Set.Ico (0 : ℝ) 1
      · have hux : (1 + μ) * x ∉ Set.Ico (0 : ℝ) 1 := by
          rintro ⟨_, hlt1⟩
          apply hxL
          refine ⟨hx01.1, ?_⟩
          calc x = (1 + μ)⁻¹ * ((1 + μ) * x) := (inv_mul_cancel_left₀ hpos.ne' x).symm
            _ < (1 + μ)⁻¹ * 1 := mul_lt_mul_of_pos_left hlt1 (inv_pos.mpr hpos)
            _ = (1 + μ)⁻¹ := mul_one _
        simp only [hx01, hux, ↓reduceIte]
      · simp only [hx01, ↓reduceIte]
  rw [hlhs_eq, hcov, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right (by linarith))]
  calc (1 + μ)⁻¹ * ∫ z in Set.Ico (0 : ℝ) 1, |f₁ z - f₂ z|
      ≤ 1 * ∫ z in Set.Ico (0 : ℝ) 1, |f₁ z - f₂ z| :=
        mul_le_mul_of_nonneg_right hinv_le_one (integral_nonneg fun _ ↦ abs_nonneg _)
    _ = ∫ z in Set.Ico (0 : ℝ) 1, |f₁ z - f₂ z| := one_mul _

/-- **Lemma 2.2**: Given measurable functions `φ_k : [0, 1) → [A_k, B_k]`
(`A_k < 0 < B_k`) whose products over every nonempty `S ∈ M` have zero integral on `[0, 1)`, for
every `δ > 0` there exist step functions `f_k` on `[0, 1)` taking values in `[A_k, B_k]`,
approximating `φ_k` up to `δ` outside a set of measure `< δ`, and satisfying
`∫_{[0, 1)} ∏_{j ∈ S} f_j = 0` for all nonempty `S ∈ M`. -/
theorem exists_stepApprox_annihilating {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : Fin n → ℝ → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, φ k x ∈ Set.Icc (A k) (B k))
    (M : Finset (Finset (Fin n)))
    (hφ_orth : ∀ S ∈ M, S.Nonempty → ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Fin n → ℝ → ℝ,
      (∀ k, IsStepFunOn 0 1 (f k)) ∧
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, f k x ∈ Set.Icc (A k) (B k)) ∧
      (∀ k, volume.real {x ∈ Set.Ico (0 : ℝ) 1 | δ < |φ k x - f k x|} < δ) ∧
      (∀ S ∈ M, S.Nonempty → ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f j x = 0) := by
  classical
  cases n with
  | zero =>
    refine ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun S _ hS ↦ ?_⟩
    rcases hS with ⟨k, _⟩
    exact k.elim0
  | succ n =>
    let R : ℝ := 1 + ∑ k : Fin (n + 1), (max (-A k) (B k) + 1)
    have hR1 : 1 ≤ R := one_le_one_add_sum_max hAB
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hbd_of_mem : ∀ (h : Fin (n + 1) → ℝ → ℝ),
        (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, h k x ∈ Set.Icc (A k) (B k)) →
        ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, |h k x| ≤ R :=
      fun _ hh k _ hx ↦ bound_le_one_add_sum_max hAB (hh k _ hx)
    let C : Fin (n + 1) → ℝ := fun k ↦ min (-A k) (B k)
    have hC_pos : ∀ k, 0 < C k := fun k ↦ lt_min (neg_pos.mpr (hAB k).1) (hAB k).2
    let W : ℝ := 1 + ∑ S ∈ M.filter Finset.Nonempty,
      (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card)
    have hW1 : 1 ≤ W := by
      dsimp only [W]
      have : 0 ≤ ∑ S ∈ M.filter Finset.Nonempty,
          (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card) :=
        Finset.sum_nonneg fun S _ ↦ mul_nonneg
          (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hC_pos j).le)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR_pos.le _))
      linarith
    have hW_pos : 0 < W := zero_lt_one.trans_le hW1
    let ε₁ : ℝ := δ * min (δ / 8) 1
    have hε₁_pos : 0 < ε₁ := mul_pos hδ (lt_min (by linarith) zero_lt_one)
    have hex_h₀ : ∀ k : Fin (n + 1), ∃ h : ℝ → ℝ,
        IsStepFunOn 0 1 h ∧
        (∀ x ∈ Set.Ico (0 : ℝ) 1, h x ∈ Set.Icc (A k) (B k)) ∧
        ∫ x in Set.Ico (0 : ℝ) 1, |φ k x - h x| < ε₁ :=
      fun k ↦ exists_stepApprox_L1 (hφ_meas k) (hAB k).1.le (hAB k).2.le (hφ_mem k) hε₁_pos
    choose h₀ hh₀_step hh₀_mem hh₀_L1 using hex_h₀
    have hh₀_step' := fun k ↦ isStepFunOn_def.mp (hh₀_step k)
    choose m_k y_k v_k hy0_k hylast_k hymono_k _ hval_k using hh₀_step'
    let M_part : ℝ := 1 + ∑ k : Fin (n + 1), ((m_k k : ℝ) + 1)
    have hM_part1 : 1 ≤ M_part := by
      dsimp only [M_part]
      have : 0 ≤ ∑ k : Fin (n + 1), ((m_k k : ℝ) + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hM_part_pos : 0 < M_part := zero_lt_one.trans_le hM_part1
    let η : ℝ := min ε₁ (min ((δ / 4) / W) ((δ * (δ / 8)) / (2 * R * M_part * W)))
    have hη_pos : 0 < η := lt_min hε₁_pos (lt_min (div_pos (by linarith) hW_pos)
      (div_pos (mul_pos hδ (by linarith)) (by positivity)))
    have hex_g : ∀ k : Fin (n + 1), ∃ g : ℝ → ℝ,
        IsStepFunOn 0 1 g ∧
        (∀ x ∈ Set.Ico (0 : ℝ) 1, g x ∈ Set.Icc (A k) (B k)) ∧
        ∫ x in Set.Ico (0 : ℝ) 1, |φ k x - g x| < η :=
      fun k ↦ exists_stepApprox_L1 (hφ_meas k) (hAB k).1.le (hAB k).2.le (hφ_mem k) hη_pos
    choose g hg_step hg_mem hg_L1 using hex_g
    let μ : ℝ := ∑ S ∈ M.filter Finset.Nonempty,
      (∏ j ∈ S, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, g j x|
    have hμ_le_Wη : μ ≤ W * η := by
      have hsum_le : ∑ S ∈ M.filter Finset.Nonempty,
          (∏ j ∈ S, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, g j x| ≤
          ∑ S ∈ M.filter Finset.Nonempty,
            (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card * η) := by
        refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hC_pos j).le)
        have hS_mem := Finset.mem_filter.mp hS
        have hφ0 : ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x = 0 := hφ_orth S hS_mem.1 hS_mem.2
        have hdiff_int : ∫ x in Set.Ico (0 : ℝ) 1, (∏ j ∈ S, φ j x - ∏ j ∈ S, g j x) =
            -(∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, g j x) := by
          rw [integral_sub (integrableOn_Ico_prod hAB S hφ_meas hφ_mem)
            (integrableOn_Ico_prod hAB S (fun k ↦ (hg_step k).measurable) hg_mem), hφ0, zero_sub]
        have habs_eq : |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, g j x| =
            |∫ x in Set.Ico (0 : ℝ) 1, (∏ j ∈ S, φ j x - ∏ j ∈ S, g j x)| := by
          rw [hdiff_int, abs_neg]
        rw [habs_eq]
        exact abs_integral_prod_sub_le S hφ_meas (fun k ↦ (hg_step k).measurable) hR1
          (hbd_of_mem φ hφ_mem) (hbd_of_mem g hg_mem) (fun k ↦ (hg_L1 k).le)
      have hfactor : ∑ S ∈ M.filter Finset.Nonempty,
          (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card * η) =
          (∑ S ∈ M.filter Finset.Nonempty,
            (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card)) * η := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      dsimp only [μ, W]
      calc ∑ S ∈ M.filter Finset.Nonempty,
              (∏ j ∈ S, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, g j x|
          ≤ (∑ S ∈ M.filter Finset.Nonempty,
              (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card)) * η := hsum_le.trans_eq hfactor
        _ ≤ (1 + ∑ S ∈ M.filter Finset.Nonempty,
              (∏ j ∈ S, (C j)⁻¹) * ((S.card : ℝ) * R ^ S.card)) * η := by
            nlinarith [hη_pos]
    have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun S _ ↦ mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hC_pos j).le) (abs_nonneg _)
    have hμ_lt_quarter : μ ≤ δ / 4 := by
      have hη1 : η ≤ (δ / 4) / W := (min_le_right _ _).trans (min_le_left _ _)
      calc μ ≤ W * η := hμ_le_Wη
        _ ≤ W * ((δ / 4) / W) := mul_le_mul_of_nonneg_left hη1 hW_pos.le
        _ = δ / 4 := mul_div_cancel₀ _ hW_pos.ne'
    have hshift_bound : ∀ k : Fin (n + 1), 2 * R * (m_k k : ℝ) * μ ≤ δ * (δ / 8) := by
      intro k
      have hη2 : η ≤ (δ * (δ / 8)) / (2 * R * M_part * W) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hm_le : (m_k k : ℝ) ≤ M_part := by
        dsimp only [M_part]
        have hle : (m_k k : ℝ) + 1 ≤ ∑ i : Fin (n + 1), ((m_k i : ℝ) + 1) :=
          Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (m_k i : ℝ) + 1)
            (fun i _ ↦ by positivity) (Finset.mem_univ k)
        linarith
      calc 2 * R * (m_k k : ℝ) * μ
          ≤ 2 * R * M_part * (W * η) := by
            have h1 : 2 * R * (m_k k : ℝ) ≤ 2 * R * M_part := by nlinarith
            exact mul_le_mul h1 hμ_le_Wη hμ_nonneg (by positivity)
        _ = (2 * R * M_part * W) * η := by ring
        _ ≤ (2 * R * M_part * W) * ((δ * (δ / 8)) / (2 * R * M_part * W)) :=
            mul_le_mul_of_nonneg_left hη2 (by positivity)
        _ = δ * (δ / 8) := mul_div_cancel₀ _ (by positivity)
    obtain ⟨gExt, hgExt_eq, hgExt_step_tail, hgExt_mem, hgExt_orth⟩ :=
      exists_stepExtension_annihilating hAB (fun k ↦ (hg_step k).measurable) hg_mem M
    let f : Fin (n + 1) → ℝ → ℝ := fun k x ↦
      if x ∈ Set.Ico (0 : ℝ) 1 then gExt k ((1 + μ) * x) else 0
    have hgExt_trunc_step : ∀ k : Fin (n + 1), IsStepFunOn 0 (1 + μ)
        (fun u ↦ if u ∈ Set.Ico (0 : ℝ) (1 + μ) then gExt k u else 0) := by
      intro k
      have heq : (fun u ↦ if u ∈ Set.Ico (0 : ℝ) (1 + μ) then gExt k u else 0) =
          g k + fun u ↦ if u ∈ Set.Ico 1 (1 + μ) then gExt k u else 0 := by
        ext u
        dsimp only [Pi.add_apply]
        by_cases hu01 : u ∈ Set.Ico (0 : ℝ) 1
        · have hu0μ : u ∈ Set.Ico (0 : ℝ) (1 + μ) := ⟨hu01.1, by linarith [hu01.2]⟩
          have hu1μ : u ∉ Set.Ico 1 (1 + μ) := fun h ↦ not_lt_of_ge h.1 hu01.2
          rw [ite_mem_pos hu0μ, ite_mem_neg hu1μ, hgExt_eq k u hu01, add_zero]
        · rw [(hg_step k).eq_zero_of_notMem hu01, zero_add]
          by_cases hu1μ : u ∈ Set.Ico 1 (1 + μ)
          · have hu0μ : u ∈ Set.Ico (0 : ℝ) (1 + μ) := ⟨by linarith [hu1μ.1], hu1μ.2⟩
            rw [ite_mem_pos hu0μ, ite_mem_pos hu1μ]
          · have hu0μ : u ∉ Set.Ico (0 : ℝ) (1 + μ) := fun h ↦ hu01
              ⟨h.1, not_le.mp (fun h1 ↦ hu1μ ⟨h1, h.2⟩)⟩
            rw [ite_mem_neg hu0μ, ite_mem_neg hu1μ]
      rw [heq]
      exact ((hg_step k).extend_Ico le_rfl (by linarith)).add
        ((hgExt_step_tail k).extend_Ico zero_le_one le_rfl)
    have hf_step : ∀ k : Fin (n + 1), IsStepFunOn 0 1 (f k) := by
      intro k
      have heq : f k = fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then
          (if (1 + μ) * x ∈ Set.Ico (0 : ℝ) (1 + μ) then gExt k ((1 + μ) * x) else 0) else 0 := by
        ext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
        · have hux : (1 + μ) * x ∈ Set.Ico (0 : ℝ) (1 + μ) :=
            ⟨mul_nonneg (by linarith) hx.1, by nlinarith [hx.2]⟩
          dsimp only [f]
          rw [ite_mem_pos hx, ite_mem_pos hx, ite_mem_pos hux]
        · dsimp only [f]
          rw [ite_mem_neg hx, ite_mem_neg hx]
      rw [heq]
      exact (hgExt_trunc_step k).rescale hμ_nonneg
    have hf_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, f k x ∈ Set.Icc (A k) (B k) := by
      intro k x hx
      dsimp only [f]
      rw [ite_mem_pos hx]
      exact hgExt_mem k ((1 + μ) * x) ⟨mul_nonneg (by linarith) hx.1, by nlinarith [hx.2]⟩
    refine ⟨f, hf_step, hf_mem, ?_, ?_⟩
    · intro k
      have hpos : 0 < 1 + μ := by linarith
      have hinv_le_one : (1 + μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      let I_left : Set ℝ := Set.Ico (0 : ℝ) ((1 + μ)⁻¹)
      let I_right : Set ℝ := Set.Ico ((1 + μ)⁻¹) 1
      let E_bad : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | δ < |φ k x - f k x|}
      let E_left : Set ℝ := {x ∈ I_left | δ < |φ k x - g k ((1 + μ) * x)|}
      have hE_sub : E_bad ⊆ E_left ∪ I_right := by
        intro x hx
        rcases hx with ⟨hx01, hx_gt⟩
        by_cases hlt : x < (1 + μ)⁻¹
        · left
          refine ⟨⟨hx01.1, hlt⟩, ?_⟩
          have hux : (1 + μ) * x ∈ Set.Ico (0 : ℝ) 1 :=
            ⟨mul_nonneg hpos.le hx01.1, mul_lt_one_of_lt_inv hμ_nonneg hlt⟩
          have hfx : f k x = g k ((1 + μ) * x) := by
            dsimp only [f]
            rw [ite_mem_pos hx01, hgExt_eq k _ hux]
          rwa [← hfx]
        · right
          push Not at hlt
          exact ⟨hlt, hx01.2⟩
      have hint_L1_left : ∫ x in I_left, |φ k x - g k ((1 + μ) * x)| ≤ δ * (δ / 2) := by
        have hpoint4 : ∀ x ∈ I_left, |φ k x - g k ((1 + μ) * x)| ≤
            (|φ k x - h₀ k x| + |h₀ k x - h₀ k ((1 + μ) * x)|) +
            (|h₀ k ((1 + μ) * x) - φ k ((1 + μ) * x)| +
              |φ k ((1 + μ) * x) - g k ((1 + μ) * x)|) := by
          intro x _
          linarith [abs_sub_le (φ k x) (h₀ k x) (g k ((1 + μ) * x)),
            abs_sub_le (h₀ k x) (h₀ k ((1 + μ) * x)) (g k ((1 + μ) * x)),
            abs_sub_le (h₀ k ((1 + μ) * x)) (φ k ((1 + μ) * x)) (g k ((1 + μ) * x))]
        have hint_1 : IntegrableOn (fun x ↦ |φ k x - h₀ k x|) I_left := by
          refine ((IntegrableOn.of_bound measure_Ico_lt_top (hφ_meas k).aestronglyMeasurable R
            (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x
                  (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹))
                rw [Real.norm_eq_abs]; exact hbd_of_mem φ hφ_mem k x
                  ⟨hx.1, hx.2.trans_le hinv_le_one⟩)).sub
            ((hh₀_step k).integrableOn I_left)).norm
        have hint_2 : IntegrableOn (fun x ↦ |h₀ k x - h₀ k ((1 + μ) * x)|) I_left := by
          refine (((hh₀_step k).integrableOn I_left).sub ?_).norm
          refine ((((hh₀_step k).extend_Ico le_rfl (by linarith)).rescale hμ_nonneg).integrableOn
            I_left).congr_fun
            (fun x (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) ↦ ?_) measurableSet_Ico
          dsimp only
          have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hinv_le_one⟩
          exact ite_mem_pos hx01 _ _
        have hint_3 : IntegrableOn (fun x ↦ |h₀ k ((1 + μ) * x) - φ k ((1 + μ) * x)|) I_left := by
          refine IntegrableOn.of_bound measure_Ico_lt_top
            (((hh₀_step k).measurable.comp (measurable_const.mul measurable_id)).sub
              ((hφ_meas k).comp (measurable_const.mul measurable_id))).norm.aestronglyMeasurable
            (2 * R) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x
            (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹))
          have hux : (1 + μ) * x ∈ Set.Ico (0 : ℝ) 1 :=
            ⟨mul_nonneg hpos.le hx.1, mul_lt_one_of_lt_inv hμ_nonneg hx.2⟩
          rw [Real.norm_eq_abs, abs_abs]
          have htri := abs_sub_le (h₀ k ((1 + μ) * x)) 0 (φ k ((1 + μ) * x))
          simp only [sub_zero, zero_sub, abs_neg] at htri
          linarith [htri, hbd_of_mem h₀ hh₀_mem k _ hux, hbd_of_mem φ hφ_mem k _ hux]
        have hint_4 : IntegrableOn (fun x ↦ |φ k ((1 + μ) * x) - g k ((1 + μ) * x)|) I_left := by
          refine IntegrableOn.of_bound measure_Ico_lt_top
            (((hφ_meas k).comp (measurable_const.mul measurable_id)).sub
              ((hg_step k).measurable.comp
                (measurable_const.mul measurable_id))).norm.aestronglyMeasurable
            (2 * R) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x
            (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹))
          have hux : (1 + μ) * x ∈ Set.Ico (0 : ℝ) 1 :=
            ⟨mul_nonneg hpos.le hx.1, mul_lt_one_of_lt_inv hμ_nonneg hx.2⟩
          rw [Real.norm_eq_abs, abs_abs]
          have htri := abs_sub_le (φ k ((1 + μ) * x)) 0 (g k ((1 + μ) * x))
          simp only [sub_zero, zero_sub, abs_neg] at htri
          linarith [htri, hbd_of_mem φ hφ_mem k _ hux, hbd_of_mem g hg_mem k _ hux]
        have hint_lhs : IntegrableOn (fun x ↦ |φ k x - g k ((1 + μ) * x)|) I_left := by
          refine ((IntegrableOn.of_bound measure_Ico_lt_top (hφ_meas k).aestronglyMeasurable R
            (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x
                  (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹))
                rw [Real.norm_eq_abs]; exact hbd_of_mem φ hφ_mem k x
                  ⟨hx.1, hx.2.trans_le hinv_le_one⟩)).sub ?_).norm
          refine ((((hg_step k).extend_Ico le_rfl (by linarith)).rescale hμ_nonneg).integrableOn
            I_left).congr_fun
            (fun x (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) ↦ ?_) measurableSet_Ico
          dsimp only
          have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hinv_le_one⟩
          exact ite_mem_pos hx01 _ _
        have hI_sub : I_left ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_le hinv_le_one⟩
        have hb1 : ∫ x in I_left, |φ k x - h₀ k x| ≤ ε₁ :=
          (setIntegral_mono_set
            ((IntegrableOn.of_bound measure_Ico_lt_top (hφ_meas k).aestronglyMeasurable R
              (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
                  rw [Real.norm_eq_abs]; exact hbd_of_mem φ hφ_mem k x hx)).sub
              ((hh₀_step k).integrableOn _)).norm
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hI_sub)).trans (hh₀_L1 k).le
        have hb2 : ∫ x in I_left, |h₀ k x - h₀ k ((1 + μ) * x)| ≤ δ * (δ / 8) :=
          (integral_step_shift_diff_le (hh₀_step k) (hy0_k k) (hylast_k k) (hymono_k k)
            (hval_k k) hR_pos.le (hbd_of_mem h₀ hh₀_mem k) hμ_nonneg).trans (hshift_bound k)
        have hb3 : ∫ x in I_left, |h₀ k ((1 + μ) * x) - φ k ((1 + μ) * x)| ≤ ε₁ := by
          have hsymm : ∫ z in Set.Ico (0 : ℝ) 1, |h₀ k z - φ k z| =
              ∫ z in Set.Ico (0 : ℝ) 1, |φ k z - h₀ k z| :=
            setIntegral_congr_fun measurableSet_Ico fun z _ ↦ abs_sub_comm _ _
          exact (integral_Ico_left_comp_mul_le hμ_nonneg).trans
            (hsymm.trans_le (hh₀_L1 k).le)
        have hb4 : ∫ x in I_left, |φ k ((1 + μ) * x) - g k ((1 + μ) * x)| ≤ η :=
          (integral_Ico_left_comp_mul_le hμ_nonneg).trans (hg_L1 k).le
        have hε₁_le : ε₁ ≤ δ * (δ / 8) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hδ.le
        have hη_le : η ≤ δ * (δ / 8) := (min_le_left _ _).trans hε₁_le
        calc ∫ x in I_left, |φ k x - g k ((1 + μ) * x)|
            ≤ ∫ x in I_left,
                ((|φ k x - h₀ k x| + |h₀ k x - h₀ k ((1 + μ) * x)|) +
                  (|h₀ k ((1 + μ) * x) - φ k ((1 + μ) * x)| +
                    |φ k ((1 + μ) * x) - g k ((1 + μ) * x)|)) :=
              setIntegral_mono_on hint_lhs ((hint_1.add hint_2).add (hint_3.add hint_4))
                measurableSet_Ico hpoint4
          _ = (∫ x in I_left, (|φ k x - h₀ k x| + |h₀ k x - h₀ k ((1 + μ) * x)|)) +
              (∫ x in I_left, (|h₀ k ((1 + μ) * x) - φ k ((1 + μ) * x)| +
                |φ k ((1 + μ) * x) - g k ((1 + μ) * x)|)) :=
              integral_add (hint_1.add hint_2) (hint_3.add hint_4)
          _ = ((∫ x in I_left, |φ k x - h₀ k x|) +
                (∫ x in I_left, |h₀ k x - h₀ k ((1 + μ) * x)|)) +
                ((∫ x in I_left, |h₀ k ((1 + μ) * x) - φ k ((1 + μ) * x)|) +
                  (∫ x in I_left, |φ k ((1 + μ) * x) - g k ((1 + μ) * x)|)) := by
              congr 1
              · exact integral_add hint_1 hint_2
              · exact integral_add hint_3 hint_4
          _ ≤ δ * (δ / 8) + δ * (δ / 8) + (δ * (δ / 8) + δ * (δ / 8)) := by linarith
          _ = δ * (δ / 2) := by ring
      have hvol_left : volume.real E_left ≤ δ / 2 := by
        let ν : Measure ℝ := volume.restrict I_left
        have hint_ν : Integrable (fun x ↦ |φ k x - g k ((1 + μ) * x)|) ν := by
          refine ((IntegrableOn.of_bound measure_Ico_lt_top (hφ_meas k).aestronglyMeasurable R
            (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x
                  (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹))
                rw [Real.norm_eq_abs]; exact hbd_of_mem φ hφ_mem k x
                  ⟨hx.1, hx.2.trans_le hinv_le_one⟩)).sub ?_).norm
          refine ((((hg_step k).extend_Ico le_rfl (by linarith)).rescale hμ_nonneg).integrableOn
            I_left).congr_fun
            (fun x (hx : x ∈ Set.Ico (0 : ℝ) ((1 + μ)⁻¹)) ↦ ?_) measurableSet_Ico
          dsimp only
          have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hinv_le_one⟩
          exact ite_mem_pos hx01 _ _
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all ν fun _ ↦ abs_nonneg _) hint_ν δ
        have hmeas_ge : {x | δ ≤ |φ k x - g k ((1 + μ) * x)|} ∩ I_left =
            {x ∈ I_left | δ ≤ |φ k x - g k ((1 + μ) * x)|} := by
          ext x; simp [and_comm]
        have hmeas_eq : ν.real {x | δ ≤ |φ k x - g k ((1 + μ) * x)|} =
            volume.real {x ∈ I_left | δ ≤ |φ k x - g k ((1 + μ) * x)|} := by
          have hmset : MeasurableSet {x | δ ≤ |φ k x - g k ((1 + μ) * x)|} :=
            measurableSet_le measurable_const
              ((hφ_meas k).sub
                ((hg_step k).measurable.comp (measurable_const.mul measurable_id))).norm
          rw [Measure.real, Measure.real, Measure.restrict_apply hmset, hmeas_ge]
        have hfin_left : volume {x ∈ I_left | δ ≤ |φ k x - g k ((1 + μ) * x)|} ≠ ⊤ :=
          ((measure_mono (fun _ (hx : _ ∈ {y ∈ I_left | _}) ↦ hx.1)).trans_lt measure_Ico_lt_top).ne
        have hsub_le : volume.real E_left ≤
            volume.real {x ∈ I_left | δ ≤ |φ k x - g k ((1 + μ) * x)|} :=
          ENNReal.toReal_mono hfin_left (measure_mono fun x (hx : x ∈ E_left) ↦ ⟨hx.1, hx.2.le⟩)
        rw [hmeas_eq] at hmarkov
        have hprod_le : δ * volume.real E_left ≤ δ * (δ / 2) :=
          (mul_le_mul_of_nonneg_left hsub_le hδ.le).trans (hmarkov.trans hint_L1_left)
        exact le_of_mul_le_mul_left hprod_le hδ
      have hvol_right : volume.real I_right < δ / 2 := by
        rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hinv_le_one)]
        have hdiff_eq : 1 - (1 + μ)⁻¹ = μ / (1 + μ) := by
          field_simp [hpos.ne']
          ring
        have hle_μ : μ / (1 + μ) ≤ μ := div_le_self hμ_nonneg (by linarith)
        linarith
      have hfin_left' : volume E_left < ⊤ :=
        (measure_mono (fun _ (hx : _ ∈ E_left) ↦ hx.1)).trans_lt measure_Ico_lt_top
      calc volume.real E_bad
          ≤ volume.real (E_left ∪ I_right) :=
            ENNReal.toReal_mono (measure_union_lt_top hfin_left' measure_Ico_lt_top).ne
              (measure_mono hE_sub)
        _ ≤ volume.real E_left + volume.real I_right := measureReal_union_le E_left I_right
        _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hvol_left hvol_right
        _ = δ := add_halves δ
    · intro S hSM hS
      have hpos : 0 < 1 + μ := by linarith
      have heq : Set.EqOn (fun x ↦ ∏ j ∈ S, f j x)
          (fun x ↦ ∏ j ∈ S, gExt j ((1 + μ) * x)) (Set.Ico (0 : ℝ) 1) := by
        intro x hx
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        exact ite_mem_pos hx _ _
      rw [setIntegral_congr_fun measurableSet_Ico heq]
      have hcov := integral_Ico_mul_left hpos (fun u ↦ ∏ j ∈ S, gExt j u)
      rw [hcov, hgExt_orth S hSM hS, mul_zero]

end Papers.arxiv_2212_05431

end
