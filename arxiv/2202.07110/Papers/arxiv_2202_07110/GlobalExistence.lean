module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.GlobalAndBlowUp
public import Papers.arxiv_2202_07110.LocalWellPosedness
public import Papers.arxiv_2202_07110.UniqueContinuation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_07110.EnergyUniqueness
import Papers.arxiv_2202_07110.GalerkinApprox

/-!
# Global Existence (`thm2.1`), Continuation (`thm2.2`), and Non-Vacuity Witnesses

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Theorem 2.1 (`thm2_1`, `thm2_1_extend`, `template.tex:192-205`)**: for any `c > 0` and
   initial data `u₀ ∈ H³(𝕊)` whose momentum `m₀ = u₀ - u₀'' ∈ H¹(𝕊)` does not change sign,
   the unique local strong solution of `(2.2.1)` exists globally in
   `C⁰([0, ∞), H³(𝕊)) ∩ C¹([0, ∞), H²(𝕊))`.
2. **Blow-up continuation criterion (`thm2_2_continuation`)**: any local strong `H³(𝕊)` solution
   of `(2.2.1)` on `[0, T)` satisfying `‖u‖_{L^\infty} + ‖u_x‖_{L^\infty} < M` extends past `T`.
3. **Unconditional non-degenerate joint-hypothesis witnesses** across the main theorems (`thm2_1`,
   `thm2_2`, `thm3_1`, `cor3_1`, `thm3_2`, `cor3_2`, `lem4_1`, `lem4_2`, `lem5_1`, `prop6_1`,
   `cor6_1`, `prop6_2`, `thm2_3`, `thm2_4`, `thm6_1`), including the smooth non-constant strictly
   positive-momentum initial datum `100 + cos (2πx)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Theorem 2.1: Global Existence in $H^3(\mathbb{S})$ (`template.tex:192-205`) -/

section GlobalExistenceTheorem21

private lemma isZeroEqSolutionOn_iff_isStrongSolutionOn {c : ℝ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} :
    IsZeroEqSolutionOn c J u ↔ IsStrongSolutionOn 0 c 1 J u := by
  rw [isZeroEqSolutionOn_iff, isStrongSolutionOn_iff]; simp only [zero_add, zero_smul]

private lemma isZeroEqSolutionOn_mono_ge {c : ℝ} {J₁ J₂ : Set ℝ} (hsub : J₁ ⊆ J₂)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J₂ u) :
    IsZeroEqSolutionOn c J₁ u := by
  rw [isZeroEqSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hc, ut, hut_c, hut_d, hpde⟩
  exact ⟨hc.mono hsub, ut, hut_c.mono hsub, fun t ht ↦ (hut_d t (hsub ht)).mono hsub,
    fun t ht ↦ hpde t (hsub ht)⟩

private lemma eq_zeroEqRhs_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) :
    ContinuousOn u J ∧
      (∀ t ∈ J,
        HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
          (zeroEqRhs c (u t)) J t) := by
  rw [isZeroEqSolutionOn_iff] at hu
  rcases hu with ⟨hc, ut, _, hut_d, hpde⟩
  refine ⟨hc, fun t ht ↦ ?_⟩
  have hhelm : PeriodicSobolev.helmholtzL 0 (ut t) =
      PeriodicSobolev.helmholtzL 0 (zeroEqRhs c (u t)) := by
    rw [helmholtzL_zeroEqRhs, ← hpde t ht]; abel
  have hut_eq : ut t = zeroEqRhs c (u t) := by
    simpa only [PeriodicSobolev.helmholtzInvL_helmholtzL] using
      congrArg (PeriodicSobolev.helmholtzInvL 0) hhelm
  simpa only [hut_eq] using hut_d t ht

/-- **Theorem 2.1 (`thm2.1`, `template.tex:192-205`)**: if `0 < c`, `u₀ ∈ H³(𝕊)`, and the initial
momentum `m₀ = u₀ - u₀'' ∈ H¹(𝕊)` does not change sign, then there exists a unique global strong
solution `u ∈ C⁰([0, ∞), H³(𝕊)) ∩ C¹([0, ∞), H²(𝕊))` of `(2.2.1)` with `u 0 = u₀` (agreeing
with every local or global strong solution starting at `u₀`). -/
theorem thm2_1 {c : ℝ} (hc : 0 < c) (u₀ : PeriodicSobolev 1 1 3)
    (hm₀ : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u₀))) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = u₀ ∧ IsZeroEqSolutionOn c (Ici 0) u ∧
        (∀ v : ℝ → PeriodicSobolev 1 1 3, ∀ T > 0,
          v 0 = u₀ → IsZeroEqSolutionOn c (Ico 0 T) v → ∀ t ∈ Ico 0 T, v t = u t) ∧
        (∀ v : ℝ → PeriodicSobolev 1 1 3,
          v 0 = u₀ → IsZeroEqSolutionOn c (Ici 0) v → ∀ t ∈ Ici (0 : ℝ), v t = u t) := by
  let K : ℝ := ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u₀ y|
  let E : Set ℝ :=
    { T : ℝ | 0 < T ∧ ∃ v : ℝ → PeriodicSobolev 1 1 3, v 0 = u₀ ∧ IsZeroEqSolutionOn c (Ico 0 T) v }
  have hE_ne : E.Nonempty := by
    obtain ⟨v, hv0, hv⟩ := exists_local_isZeroEqSolutionOn_Icc c u₀
    exact ⟨galerkinTime c u₀, galerkinTime_pos c u₀, v, hv0,
      isZeroEqSolutionOn_mono_ge Ico_subset_Icc_self hv⟩
  have hE_unbdd : ¬ BddAbove E := by
    intro hbdd
    set T_star : ℝ := sSup E
    have hT_pos : 0 < T_star := by
      obtain ⟨T₀, hT₀⟩ := hE_ne
      exact lt_of_lt_of_le hT₀.1 (le_csSup hbdd hT₀)
    let B : ℝ := Real.exp (c * (K / 2) * T_star) * ‖u₀‖
    have hB : 0 ≤ B := by positivity
    let τ : ℝ := uniformGalerkinTime c B
    have hτ_pos : 0 < τ := uniformGalerkinTime_pos c hB
    obtain ⟨T₁, hT₁_mem, hT₁_gt⟩ :=
      exists_lt_of_lt_csSup hE_ne (by linarith : T_star - τ / 4 < T_star)
    have hT₁_le : T₁ ≤ T_star := le_csSup hbdd hT₁_mem
    rcases hT₁_mem with ⟨hT₁_pos, v₁, hv₁_0, hv₁⟩
    have hm_v₁ : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤
      1) (momentum (v₁ 0))) := by
      rw [hv₁_0]; exact hm₀
    have hv₁_bdd : ∀ t ∈ Ico 0 T₁, ‖v₁ t‖ ≤ B := fun t ht ↦ by
      have hlem := lem4_2_explicit hc hv₁ hm_v₁ t ht
      rw [hv₁_0] at hlem
      have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
      have hexp : Real.exp (c * (K / 2) * t) ≤ Real.exp (c * (K / 2) * T_star) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.le.trans hT₁_le) (by positivity))
      exact hlem.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
    let t₁ : ℝ := max 0 (T₁ - τ / 2)
    have ht₁_mem : t₁ ∈ Ico 0 T₁ :=
      ⟨le_max_left _ _, max_lt hT₁_pos (sub_lt_self T₁ (half_pos hτ_pos))⟩
    obtain ⟨w, hw0, hw⟩ := exists_local_isZeroEqSolutionOn_Icc_of_norm_le hB (hv₁_bdd t₁ ht₁_mem)
    have hmap : MapsTo (fun t ↦ t + (-t₁)) (Icc t₁ (t₁ + τ)) (Icc 0 τ) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hw_ext, _⟩ := isZeroEqSolutionOn_glue_Ico hv₁ ht₁_mem
      (isZeroEqSolutionOn_shift hw (-t₁) hmap) (lt_add_of_pos_right t₁ hτ_pos)
      (by simp only [add_neg_cancel, hw0])
    have hu_ext_0 : (if (0 : ℝ) ≤ t₁ then v₁ 0 else w (0 + (-t₁))) = u₀ := by
      simp only [ht₁_mem.1, ↓reduceIte, hv₁_0]
    have hmem_ext : t₁ + τ ∈ E :=
      ⟨by linarith [ht₁_mem.1, hτ_pos], _, hu_ext_0, hw_ext⟩
    have hgt_star : T_star < t₁ + τ := by
      have hge : T₁ - τ / 2 ≤ t₁ := le_max_right _ _
      linarith
    exact hgt_star.not_ge (le_csSup hbdd hmem_ext)
  have hN_exists : ∀ n : ℕ, ∃ T > (n : ℝ) + 1,
      ∃ v : ℝ → PeriodicSobolev 1 1 3, v 0 = u₀ ∧ IsZeroEqSolutionOn c (Ico 0 T) v := fun n ↦ by
    by_contra hnone
    push Not at hnone
    refine hE_unbdd ⟨(n : ℝ) + 1, fun T hT ↦ ?_⟩
    by_contra! hgt
    rcases hT with ⟨_, v, hv0, hv⟩
    exact hnone T hgt v hv0 hv
  choose Tseq hTseq vseq hvseq0 hvseq using hN_exists
  let u : ℝ → PeriodicSobolev 1 1 3 := fun t ↦ vseq (Nat.floor (max t 0)) t
  have hu_agree : ∀ (M : ℕ) {t : ℝ}, t ∈ Ico 0 (M : ℝ) → u t = vseq M t := fun M t ht ↦ by
    let j : ℕ := Nat.floor (max t 0)
    have hj_eq : j = Nat.floor t := by simp [j, max_eq_left ht.1]
    have ht_j : t < Tseq j := by
      have h1 : t < (j : ℝ) + 1 := by rw [hj_eq]; exact Nat.lt_floor_add_one t
      exact h1.trans (hTseq j)
    have ht_M : t < Tseq M := (ht.2.trans (lt_add_one (M : ℝ))).trans (hTseq M)
    have hsub1 : Ico 0 (min (Tseq j) (Tseq M)) ⊆ Ico 0 (Tseq j) :=
      Ico_subset_Ico_right (min_le_left _ _)
    have hsub2 : Ico 0 (min (Tseq j) (Tseq M)) ⊆ Ico 0 (Tseq M) :=
      Ico_subset_Ico_right (min_le_right _ _)
    exact eq_on_of_isStrongSolutionOn_eq_at
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 (isZeroEqSolutionOn_mono_ge hsub1 (hvseq j)))
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 (isZeroEqSolutionOn_mono_ge hsub2 (hvseq M)))
      (convex_Ico 0 (min (Tseq j) (Tseq M)))
      ⟨le_rfl, lt_min (by linarith [hTseq j]) (by linarith [hTseq M])⟩
      ((hvseq0 j).trans (hvseq0 M).symm) t ⟨ht.1, lt_min ht_j ht_M⟩
  have hu0 : u 0 = u₀ := by
    have h0 := hu_agree 1 ⟨le_rfl, by norm_num⟩
    rw [h0, hvseq0 1]
  have hu_sol : IsZeroEqSolutionOn c (Ici 0) u := by
    have hcont : ContinuousOn u (Ici 0) := fun t ht ↦ by
      let M : ℕ := Nat.floor t + 1
      have hlt : t < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one t
      have hmem : Ico 0 (M : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_nhdsWithin.2 ⟨Iio (M : ℝ), isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩
      have hsub : Ico 0 (M : ℝ) ⊆ Ico 0 (Tseq M) :=
        Ico_subset_Ico_right ((lt_add_one (M : ℝ)).le.trans (hTseq M).le)
      have hcM := ((eq_zeroEqRhs_of_isZeroEqSolutionOn (hvseq M)).1.mono hsub t
        ⟨ht, hlt⟩).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun s hs ↦ hu_agree M hs)
          (hu_agree M ⟨ht, hlt⟩)
      exact hcM.mono_of_mem_nhdsWithin hmem
    have hut_cont : ContinuousOn (fun t ↦ zeroEqRhs c (u t)) (Ici 0) := fun t ht ↦ by
      let M : ℕ := Nat.floor t + 1
      have hlt : t < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one t
      have hmem : Ico 0 (M : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_nhdsWithin.2 ⟨Iio (M : ℝ), isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩
      rcases (isZeroEqSolutionOn_iff c (Ico 0 (Tseq M)) (vseq M)).1 (hvseq M) with
        ⟨_, utM, hutM_c, _, hpdeM⟩
      have hutM_eq : ∀ s ∈ Ico 0 (Tseq M), utM s = zeroEqRhs c (vseq M s) := fun s hs ↦ by
        have hhelm : PeriodicSobolev.helmholtzL 0 (utM s) =
            PeriodicSobolev.helmholtzL 0 (zeroEqRhs c (vseq M s)) := by
          rw [helmholtzL_zeroEqRhs, ← hpdeM s hs]; abel
        simpa only [PeriodicSobolev.helmholtzInvL_helmholtzL] using
          congrArg (PeriodicSobolev.helmholtzInvL 0) hhelm
      have hsub : Ico 0 (M : ℝ) ⊆ Ico 0 (Tseq M) :=
        Ico_subset_Ico_right ((lt_add_one (M : ℝ)).le.trans (hTseq M).le)
      have hcM := ((hutM_c.mono hsub).congr (fun s hs ↦ (hutM_eq s (hsub hs)).symm) t
        ⟨ht, hlt⟩).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun s hs ↦ congrArg (zeroEqRhs c) (hu_agree M hs))
          (congrArg (zeroEqRhs c) (hu_agree M ⟨ht, hlt⟩))
      exact hcM.mono_of_mem_nhdsWithin hmem
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
          (zeroEqRhs c (u t)) (Ici 0) t := fun t ht ↦ by
      let M : ℕ := Nat.floor t + 1
      have hlt : t < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one t
      have hmem : Ico 0 (M : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_nhdsWithin.2 ⟨Iio (M : ℝ), isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩
      have hsub : Ico 0 (M : ℝ) ⊆ Ico 0 (Tseq M) :=
        Ico_subset_Ico_right ((lt_add_one (M : ℝ)).le.trans (hTseq M).le)
      have hdM := ((eq_zeroEqRhs_of_isZeroEqSolutionOn (hvseq M)).2 t (hsub ⟨ht, hlt⟩)).mono hsub
      have hd_congr := hdM.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦
          congrArg (PeriodicSobolev.toLower (by omega : 2 ≤ 3)) (hu_agree M hs))
        (congrArg (PeriodicSobolev.toLower (by omega : 2 ≤ 3)) (hu_agree M ⟨ht, hlt⟩))
      rw [← hu_agree M ⟨ht, hlt⟩] at hd_congr
      exact hd_congr.mono_of_mem_nhdsWithin hmem
    rw [isZeroEqSolutionOn_iff]
    exact ⟨hcont, fun t ↦ zeroEqRhs c (u t), hut_cont, hderiv,
      fun t _ ↦ by rw [helmholtzL_zeroEqRhs, neg_add_cancel_comm]⟩
  refine ⟨u, hu0, hu_sol, fun v T hT hv0 hv t ht ↦ ?_, fun v hv0 hv t ht ↦ ?_⟩
  · exact eq_on_of_isStrongSolutionOn_eq_at
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 hv)
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1
        (isZeroEqSolutionOn_mono_ge Ico_subset_Ici_self hu_sol))
      (convex_Ico 0 T) ⟨le_rfl, hT⟩ (hv0.trans hu0.symm) t ht
  · exact eq_on_of_isStrongSolutionOn_eq_at
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 hv)
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 hu_sol)
      (convex_Ici 0) le_rfl (hv0.trans hu0.symm) t ht

/-- Global extension of any given local strong solution `v` on `[0, T)` of `(2.2.1)` when `m₀`
does not change sign. -/
theorem thm2_1_extend {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {v : ℝ → PeriodicSobolev 1 1 3}
    (hv : IsZeroEqSolutionOn c (Ico 0 T) v)
    (hm₀ : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (v 0)))) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = v 0 ∧ IsZeroEqSolutionOn c (Ici 0) u ∧ ∀ t ∈ Ico 0 T, u t = v t := by
  obtain ⟨u, hu0, hu_sol, huniq, _⟩ := thm2_1 hc (v 0) hm₀
  exact ⟨u, hu0, hu_sol, fun t ht ↦ (huniq v T hT rfl hv t ht).symm⟩

/-- **Blow-up continuation criterion (`thm2.2`)**: any local strong `H³(𝕊)` solution `u` of
`(2.2.1)` (`c > 0`) on `[0, T)` satisfying `‖u‖_{L^\infty} + ‖u_x‖_{L^\infty} < M` extends
strictly past `T` to `[0, T + δ)`. -/
theorem thm2_2_continuation {c T M : ℝ} (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hbdd : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| +
        |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| < M) :
    ∃ δ > 0, ∃ u_ext : ℝ → PeriodicSobolev 1 1 3,
      IsZeroEqSolutionOn c (Ico 0 (T + δ)) u_ext ∧ ∀ t ∈ Ico 0 T, u_ext t = u t := by
  obtain ⟨_, B, hB, hbd⟩ := thm2_2_finite hc hu hM hbdd
  exact exists_extend_isZeroEqSolutionOn_of_bdd hT hB.le hu hbd

end GlobalExistenceTheorem21

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

private def posWaveFun : ℝ → ℝ := fun x ↦ 100 + Real.cos (2 * Real.pi * x)

private lemma periodic_posWaveFun : Function.Periodic posWaveFun 1 := fun x ↦ by
  dsimp only [posWaveFun]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma contDiff_posWaveFun : ContDiff ℝ 3 posWaveFun :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Non-constant smooth `1`-periodic initial datum `u₀(x) = 100 + cos (2πx)` in `H³(𝕊)` with
strictly positive momentum `m₀ = u₀ - u₀'' > 0` everywhere. -/
def positiveWaveData : PeriodicSobolev 1 1 3 :=
  PeriodicSobolev.ofContDiff periodic_posWaveFun contDiff_posWaveFun

theorem evalLift_positiveWaveData (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 3) positiveWaveData x =
      100 + Real.cos (2 * Real.pi * x) :=
  PeriodicSobolev.evalLift_ofContDiff (by omega : 1 ≤ 3) periodic_posWaveFun contDiff_posWaveFun x

theorem positiveWaveData_ne_zero : positiveWaveData ≠ 0 := by
  intro h0
  have hev := congrArg (fun w ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w 0) h0
  rw [evalLift_positiveWaveData, PeriodicSobolev.evalLift_zero] at hev
  simp only [mul_zero, Real.cos_zero] at hev
  norm_num at hev

theorem positiveWaveData_nonconstant :
    deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) positiveWaveData) (1 / 4) ≠ 0 := by
  rw [show PeriodicSobolev.evalLift (by omega : 1 ≤ 3) positiveWaveData = posWaveFun from
    funext evalLift_positiveWaveData]
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) (1 / 4) := by
    simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi)
  have hder : HasDerivAt posWaveFun (-(2 * Real.pi) * Real.sin (Real.pi / 2)) (1 / 4) := by
    refine (hlin.cos.const_add 100).congr_deriv ?_
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]; ring
  rw [hder.deriv, Real.sin_pi_div_two, mul_one, neg_ne_zero]
  linarith [Real.pi_pos]

theorem momentum_positiveWaveData_pos (x : ℝ) :
    0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum positiveWaveData) x := by
  rw [evalLift_momentum, show PeriodicSobolev.evalLift (by omega : 1 ≤ 3) positiveWaveData =
    posWaveFun from funext evalLift_positiveWaveData]
  have hd1 : deriv posWaveFun = fun y ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * y) := by
    ext y
    have hlin : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * z) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    exact ((hlin.cos.const_add 100).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv posWaveFun) x = -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x) := by
    rw [hd1]
    have hlin : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * z) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact (((hlin.sin).const_mul (-(2 * Real.pi))).congr_deriv (by ring)).deriv
  rw [hd2]
  dsimp only [posWaveFun]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi_sq : (2 * Real.pi) ^ 2 ≤ 64 := by
    nlinarith [Real.pi_pos, hpi]
  have hcos : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
  nlinarith [sq_nonneg (2 * Real.pi)]

/-- Unconditional non-constant global joint-hypothesis witness for Theorems 2.1, 3.1, 3.2,
Corollaries 3.1, 3.2, and Lemmas 4.1, 4.2, 5.1 (`positiveWaveData`). -/
theorem witness_global_positiveWave :
    StandingParams 0 1 1 ∧ IsZeroEqParams 0 1 1 ∧
      ∃ u : ℝ → PeriodicSobolev 1 1 3,
        u 0 = positiveWaveData ∧ u 0 ≠ 0 ∧
        (deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0)) (1 / 4) ≠ 0) ∧
        NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) ∧
        IsZeroEqSolutionOn 1 (Ici 0) u ∧ IsStrongSolutionOn 0 1 1 (Ici 0) u := by
  have hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
      (momentum positiveWaveData)) :=
    (nonSignChanging_iff _).mpr (Or.inl fun x ↦ (momentum_positiveWaveData_pos x).le)
  obtain ⟨u, hu0, hu, _, _⟩ := thm2_1 zero_lt_one positiveWaveData hm0
  refine ⟨(standingParams_iff 0 1 1).mpr ⟨le_rfl, zero_lt_one, le_rfl⟩,
    (isZeroEqParams_iff 0 1 1).mpr ⟨rfl, rfl, zero_lt_one⟩,
    u, hu0, ?_, ?_, ?_, hu, isZeroEqSolutionOn_iff_isStrongSolutionOn.1 hu⟩
  · rw [hu0]; exact positiveWaveData_ne_zero
  · rw [hu0]; exact positiveWaveData_nonconstant
  · rw [hu0]; exact hm0

/-- Unconditional non-trivial joint-hypothesis witness for Theorem 2.2 on `[0, ∞)` (nonzero
constant solution `u ≡ 1`) and on `[0, 1)` (non-constant solution from `positiveWaveData`). -/
theorem witness_thm2_2 :
    ((0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 ≠ 0 ∧ IsZeroEqSolutionOn 1 (Ici 0) u ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| +
          |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| < 2) ∧
    (∃ M > 0, ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = positiveWaveData ∧
      IsZeroEqSolutionOn 1 (Ico 0 1) u ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ,
        |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| +
          |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| < M) := by
  refine ⟨⟨zero_lt_one, by norm_num, fun _ ↦ PeriodicSobolev.const 3 1, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    have hev := congrArg (fun w ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w 0) h0
    rw [PeriodicSobolev.evalLift_const, PeriodicSobolev.evalLift_zero] at hev
    exact one_ne_zero hev
  · exact isZeroEqSolutionOn_iff_isStrongSolutionOn.2 (const_isStrongSolutionOn 0 1 1 1 (Ici 0))
  · intro t _ x
    rw [show PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (PeriodicSobolev.const 3 (1 : ℝ)) =
        fun _ ↦ 1 from funext fun y ↦ PeriodicSobolev.evalLift_const (by omega : 1 ≤ 3) 1 y,
      deriv_const']
    norm_num
  · obtain ⟨_, _, u, hu0, _, _, hm0, hu, _⟩ := witness_global_positiveWave
    have hu1 : IsZeroEqSolutionOn 1 (Ico 0 1) u := isZeroEqSolutionOn_mono_ge Ico_subset_Ici_self hu
    obtain ⟨B, hB, hu_bd⟩ := (lem5_1 zero_lt_one zero_lt_one hu1 (hu0 ▸ hm0)).1
    obtain ⟨K, hK, hux_bd⟩ := lem4_1 zero_lt_one hu1 (hu0 ▸ hm0)
    refine ⟨B + K + 1, by positivity, u, hu0, hu1, fun t ht x ↦ ?_⟩
    linarith [hu_bd t ht x, hux_bd t ht x]

/-- Unconditional non-degenerate witness for Proposition 6.1 and Theorem 6.1. -/
theorem witness_unique_continuation_nondegenerate :
    (StandingParams 1 1 1 ∧ IsH1 1 1 1 ∧ IsH2 1 1 1 ∧
      positiveWaveData.toRealFracSobolev ≠ 0 ∧
      ∀ x : ℝ, 0 < nonlocalDensity 1 1 1 (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
        positiveWaveData.toRealFracSobolev x) ∧
    (StandingParams 1 1 1 ∧ IsH1 1 1 1 ∧ IsH2 1 1 1 ∧
      ∃ u : ℝ → RealFracSobolev (Fin 1) 2,
        IsNonlocalSolutionOn 1 1 1 (by norm_num : (3 / 2 : ℝ) < 2) (Ici 0) u ∧
        (∃ t ∈ Ici (0 : ℝ), u t ≠ 0) ∧
        ¬ IsCompact (closure { q : ↥(Ici (0 : ℝ)) × UnitAddCircle |
          realSobolevRep (u q.1.1).val (fun _ : Fin 1 ↦ q.2) ≠ 0 })) := by
  refine ⟨⟨(standingParams_iff 1 1 1).mpr ⟨zero_le_one, zero_lt_one, le_rfl⟩,
    (isH1_iff 1 1 1).mpr ⟨rfl, zero_le_one, by norm_num⟩,
    by rw [isH2_iff]; norm_num, ?_, ?_⟩, ?_⟩
  · intro h0
    have hev := congrArg (fun w ↦ fracEval (3 : ℕ) w 0) h0
    rw [fracEval_toRealFracSobolev (by omega : 1 ≤ 3), evalLift_positiveWaveData, fracEval_zero]
      at hev
    simp only [mul_zero, Real.cos_zero] at hev
    norm_num at hev
  · intro x
    have h1 : IsH1 1 1 1 := (isH1_iff 1 1 1).mpr ⟨rfl, zero_le_one, by norm_num⟩
    rw [nonlocalDensity_eq_of_isH1 h1 (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)),
      fracEval_toRealFracSobolev (by omega : 1 ≤ 3), evalLift_positiveWaveData]
    have hsq1 : 0 ≤ ((3 * 1 - 1) / 2 : ℝ) *
        (fracEval ((3 : ℕ) - 1)
          (fracDeriv (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) positiveWaveData.toRealFracSobolev)
          x) ^ 2 := by
      positivity
    have hpos2 : 0 < (1 / 2 : ℝ) * (100 + Real.cos (2 * Real.pi * x)) ^ 2 := by
      have hge : (1 : ℝ) ≤ 100 + Real.cos (2 * Real.pi * x) := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
      positivity
    linarith
  · have hsol := constFrac_isNonlocalSolutionOn 1 1 1 (by norm_num : (3 / 2 : ℝ) < 2) 1 (Ici 0)
    have hne : ∃ t ∈ Ici (0 : ℝ), constFrac (2 : ℝ) 1 ≠ 0 := ⟨0, mem_Ici.mpr le_rfl, fun h0 ↦ by
      have hev := congrArg (fun w ↦ fracEval 2 w 0) h0
      rw [fracEval_constFrac (by norm_num : (1 / 2 : ℝ) < 2), fracEval_zero] at hev
      exact one_ne_zero hev⟩
    exact ⟨(standingParams_iff 1 1 1).mpr ⟨zero_le_one, zero_lt_one, le_rfl⟩,
      (isH1_iff 1 1 1).mpr ⟨rfl, zero_le_one, by norm_num⟩,
      by rw [isH2_iff]; norm_num, fun _ ↦ constFrac 2 1, hsol, hne,
      thm6_1_ici (by norm_num : (3 / 2 : ℝ) < 2) hsol hne⟩

/-- Unconditional joint-hypothesis witness showing that all parameter, geometric, and vanishing
hypotheses of Theorems 2.3 and 2.4 (`H1`, `H2`-odd, `H2`-even-$H^3$) are jointly inhabited. -/
theorem witness_thm2_3_and_thm2_4_hypotheses :
    (StandingParams 1 1 1 ∧ IsH1 1 1 1 ∧ (1 : ℝ) ∈ Ioo 0 2 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      IsNonlocalSolutionOn 1 1 1 (by norm_num : (3 / 2 : ℝ) < 2) (Ico 0 2) (fun _ ↦ 0) ∧
      (∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), fracEval 2 (0 : RealFracSobolev (Fin 1) 2) x = 0) ∧
      deriv (fun _ : ℝ ↦ fracEval 2 (0 : RealFracSobolev (Fin 1) 2) (1 / 4)) 1 = 0 ∧
      deriv (fun _ : ℝ ↦ fracEval 2 (0 : RealFracSobolev (Fin 1) 2) (1 / 2)) 1 = 0) ∧
    (StandingParams 3 1 3 ∧ IsH2 3 1 3 ∧ Odd 3 ∧
      IsNonlocalSolutionOn 3 1 3 (by norm_num : (3 / 2 : ℝ) < 2) (Ico 0 2) (fun _ ↦ 0)) ∧
    (StandingParams 2 1 2 ∧ IsH2 2 1 2 ∧ Even 2 ∧
      IsStrongSolutionOn 2 1 2 (Ico 0 2) (fun _ ↦ 0) ∧
      NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤
        1) (momentum (0 : PeriodicSobolev 1 1 3)))) := by
  have hz2 : (0 : RealFracSobolev (Fin 1) 2) = constFrac 2 0 := by
    apply fracEval_injective (by norm_num : (1 / 2 : ℝ) < 2)
    ext x; rw [fracEval_zero, fracEval_constFrac (by norm_num : (1 / 2 : ℝ) < 2)]
  have hz3 : (0 : PeriodicSobolev 1 1 3) = PeriodicSobolev.const 3 0 := by
    apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 3)
    ext x; rw [PeriodicSobolev.evalLift_zero, PeriodicSobolev.evalLift_const]
  refine ⟨⟨(standingParams_iff 1 1 1).mpr ⟨zero_le_one, zero_lt_one, le_rfl⟩,
    (isH1_iff 1 1 1).mpr ⟨rfl, zero_le_one, by norm_num⟩,
    ⟨zero_lt_one, by norm_num⟩, by norm_num, ?_, fun _ _ ↦ fracEval_zero 2 _,
    by simp [fracEval_zero], by simp [fracEval_zero]⟩,
    ⟨(standingParams_iff 3 1 3).mpr ⟨by norm_num, zero_lt_one, by omega⟩,
      by rw [isH2_iff]; norm_num, ⟨1, by ring⟩, ?_⟩,
    ⟨(standingParams_iff 2 1 2).mpr ⟨by norm_num, zero_lt_one, by omega⟩,
      by rw [isH2_iff]; norm_num, ⟨1, by ring⟩, ?_, ?_⟩⟩
  · simpa only [← hz2] using
      constFrac_isNonlocalSolutionOn 1 1 1 (by norm_num : (3 / 2 : ℝ) < 2) 0 (Ico 0 2)
  · simpa only [← hz2] using
      constFrac_isNonlocalSolutionOn 3 1 3 (by norm_num : (3 / 2 : ℝ) < 2) 0 (Ico 0 2)
  · simpa only [← hz3] using const_isStrongSolutionOn 2 1 2 0 (Ico 0 2)
  · exact (nonSignChanging_iff _).mpr (Or.inl fun x ↦ by
      rw [momentum_def, map_zero, PeriodicSobolev.evalLift_zero])

end NonVacuityWitnesses

end Papers.arxiv_2202_07110
