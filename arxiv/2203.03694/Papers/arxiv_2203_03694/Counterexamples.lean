module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, "Multiscale
   linearization of nonautonomous systems", arXiv:2203.03694, https://arxiv.org/abs/2203.03694,
   DOI: https://doi.org/10.1017/prm.2022.63. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03694.ContinuousEvol
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 3 Counterexamples: Center Non-Uniqueness and Measurable Projections

Formalized counterexamples demonstrating the exact boundaries of Theorem 2 (`\label{THM2}`,
`main.tex`, lines 609–635) under all Section 3 standing hypotheses:

1. **Center non-uniqueness (`K^c ≠ ∅`)**: On `EuclideanSpace ℝ (Fin 2)` with `Ks = ∅`,
   `Ku = {0}`, `Kc = {1}`, `A(t)(x₁, x₂) = (x₁, 0)`, and a Peano-type nonlinearity `f`, all
   standing hypotheses hold, yet no boundedly deviating `\bar H` can map every classical solution
   of `\eqref{sde}` to an integral or classical solution of `\eqref{sde2}`.
2. **Measurable projections**: On `ℝ` with `A(t) = -id`, `f(t, x) = 1`, `Ks = {0}`, `Ku = ∅`,
   `Kc = {1}`, `P^0(t) = 1_{[0, 1)}(t) · id`, `P^1(t) = 1_{[1, ∞)}(t) · id`, all standing
   hypotheses hold, yet neither a continuous `H` solving `\eqref{sde1}` classically nor a
   continuous `\bar H` solving `\eqref{sde2}` classically can exist.

## Main declarations

- `Papers.«arxiv-2203.03694».counterexample_barH_center_nonunique`,
  `Papers.«arxiv-2203.03694».counterexample_barH_center_nonunique_classical`
- `Papers.«arxiv-2203.03694».counterexample_sde1_not_classical`,
  `Papers.«arxiv-2203.03694».counterexample_sde2_not_classical`
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2203_03694

/-! ### Counterexample 1: Failure of `\bar H` when `Kc ≠ ∅` (Peano non-uniqueness) -/

section Counterexample1

/-- Orthogonal coordinate projection onto index `k : Fin 2` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ce1Proj (k : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ EuclideanSpace.single k (x k)
      map_add' := fun x y ↦ by
        ext j; simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.single_apply]
        split_ifs <;> ring }
    1 (fun x ↦ by
      have hns : ‖EuclideanSpace.single k (x k)‖ = ‖x k‖ := by simp [PiLp.norm_single]
      change ‖EuclideanSpace.single k (x k)‖ ≤ 1 * ‖x‖
      rw [one_mul, hns, Real.norm_eq_abs]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k)

/-- Pointwise evaluation of `ce1Proj`. -/
@[simp, grind =]
lemma ce1Proj_apply (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ce1Proj k x = EuclideanSpace.single k (x k) := by rfl

private lemma ce1Proj_comp_self (k : Fin 2) : (ce1Proj k).comp (ce1Proj k) = ce1Proj k := by
  ext x j; simp only [ContinuousLinearMap.comp_apply, ce1Proj_apply, PiLp.single_apply]
  split_ifs <;> simp

private lemma ce1Proj_comp_ne {k l : Fin 2} (hkl : k ≠ l) :
    (ce1Proj k).comp (ce1Proj l) = 0 := by
  ext x j; simp only [ContinuousLinearMap.comp_apply, ce1Proj_apply, PiLp.single_apply,
    zero_apply, PiLp.zero_apply]; by_cases hj : j = k <;> simp [hj, hkl]

private lemma ce1Proj_sum_eq_id :
    ce1Proj 0 + ce1Proj 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x j; fin_cases j <;> simp

private lemma norm_ce1Proj_eq_one (k : Fin 2) : ‖ce1Proj k‖ = 1 :=
  le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    (by simpa [PiLp.norm_single] using (ce1Proj k).le_opNorm (EuclideanSpace.single k (1 : ℝ)))

/-- Stable index set `Ks = ∅` for Counterexample 1. -/
def ce1Ks : Finset (Fin 2) := ∅

/-- Unfolding identity for `ce1Ks`. -/
lemma ce1Ks_def : ce1Ks = ∅ := by rfl

/-- Unstable index set `Ku = {0}` for Counterexample 1. -/
def ce1Ku : Finset (Fin 2) := {0}

/-- Unfolding identity for `ce1Ku`. -/
lemma ce1Ku_def : ce1Ku = {0} := by rfl

/-- Center index set `Kc = {1}` for Counterexample 1. -/
def ce1Kc : Finset (Fin 2) := {1}

/-- Unfolding identity for `ce1Kc`. -/
lemma ce1Kc_def : ce1Kc = {1} := by rfl

/-- Constant coordinate projection family `P k t = ce1Proj k` for Counterexample 1. -/
noncomputable def ce1P (k : Fin 2) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ce1Proj k

/-- Pointwise evaluation of `ce1P`. -/
@[simp, grind =]
lemma ce1P_apply (k : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ce1P k t x = EuclideanSpace.single k (x k) := by rfl

private lemma ce1P_def (k : Fin 2) (t : ℝ) : ce1P k t = ce1Proj k := by rfl

/-- Constant diagonal linear generator `A(t)(x₁, x₂) = (x₁, 0)` for Counterexample 1. -/
noncomputable def ce1A (_ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ce1Proj 0

/-- Pointwise evaluation of `ce1A`. -/
@[simp, grind =]
lemma ce1A_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ce1A t x = EuclideanSpace.single 0 (x 0) := by rfl

private lemma ce1A_def (t : ℝ) : ce1A t = ce1Proj 0 := by rfl

/-- Continuous bounded Peano-type nonlinearity for Counterexample 1. -/
noncomputable def ce1F (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2⁻¹ * min (max (x 1) 0) 1) • EuclideanSpace.single 0 1 +
    (2 * min (Real.sqrt (max (x 1) 0)) 1) • EuclideanSpace.single 1 1

/-- Pointwise evaluation of `ce1F`. -/
@[simp, grind =]
lemma ce1F_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ce1F t x = (2⁻¹ * min (max (x 1) 0) 1) • EuclideanSpace.single 0 1 +
      (2 * min (Real.sqrt (max (x 1) 0)) 1) • EuclideanSpace.single 1 1 := by rfl

/-- Contraction weight `λ_k = 1 / 2` for Counterexample 1. -/
noncomputable def ce1Lam (_ : Fin 2) : ℝ := 2⁻¹

/-- Pointwise evaluation of `ce1Lam`. -/
@[simp, grind =]
lemma ce1Lam_apply (k : Fin 2) : ce1Lam k = 2⁻¹ := by rfl

/-- Lipschitz weight `μ_k(t) = 1 / 2` for Counterexample 1. -/
noncomputable def ce1Mu (_ : Fin 2) (_ : ℝ) : ℝ := 2⁻¹

/-- Pointwise evaluation of `ce1Mu`. -/
@[simp, grind =]
lemma ce1Mu_apply (k : Fin 2) (t : ℝ) : ce1Mu k t = 2⁻¹ := by rfl

/-- Bound weight `ν_k(t) = 1 / 2` for Counterexample 1. -/
noncomputable def ce1Nu (_ : Fin 2) (_ : ℝ) : ℝ := 2⁻¹

/-- Pointwise evaluation of `ce1Nu`. -/
@[simp, grind =]
lemma ce1Nu_apply (k : Fin 2) (t : ℝ) : ce1Nu k t = 2⁻¹ := by rfl

private lemma ce1_continuousOn_A : ContinuousOn ce1A (Ici 0) := continuousOn_const

private lemma ce1_continuousOn_F :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ce1F p.1 p.2) (Ici 0 ×ˢ univ) := by
  have hx1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  refine (((continuous_const.mul ((hx1.max continuous_const).min continuous_const)).smul
    continuous_const).add ((continuous_const.mul ((hx1.max continuous_const).sqrt.min
    continuous_const)).smul continuous_const)).continuousOn

/-- Multiscale projection decomposition holds for Counterexample 1. -/
theorem ce1_isContinuousMultiscale : IsContinuousMultiscale ce1Ks ce1Ku ce1Kc ce1P := by
  rw [isContinuousMultiscale_iff]
  refine ⟨by simp [ce1Ks_def], by simp [ce1Ks_def], by simp [ce1Ku_def, ce1Kc_def], ?_, ?_, ?_⟩
  · intro t _; simp only [ce1Ks_def, ce1Ku_def, ce1Kc_def, ce1P_def, Finset.sum_empty,
      Finset.sum_singleton, zero_add]; exact ce1Proj_sum_eq_id
  · intro t _ k _ l _ hkl; rw [ce1P_def, ce1P_def]; exact ce1Proj_comp_ne hkl
  · intro k _; rw [show ce1P k = fun _ ↦ ce1Proj k from funext fun t ↦ ce1P_def k t]
    exact aestronglyMeasurable_const

private lemma ce1_halfLineLinearEvol_eq {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLineLinearEvol ce1A t s x = Real.exp (t - s) • ce1Proj 0 x + ce1Proj 1 x := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ Real.exp (τ - s) • ce1Proj 0 x + ce1Proj 1 x
  have hsol : IsHalfLineLinearSol ce1A φ := by
    rw [isHalfLineLinearSol_iff]; intro τ _
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u - s)) (Real.exp (τ - s)) τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).exp
    have hAx : ce1A τ (φ τ) = Real.exp (τ - s) • ce1Proj 0 x := by
      have hc00 := DFunLike.congr_fun (ce1Proj_comp_self 0) x
      have hc01 := DFunLike.congr_fun (ce1Proj_comp_ne (by decide : (0 : Fin 2) ≠ 1)) x
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hc00 hc01
      rw [ce1A_def]; dsimp only [φ]; rw [map_add, map_smul, hc00, hc01, add_zero]
    have hd : HasDerivAt φ (Real.exp (τ - s) • ce1Proj 0 x) τ := by
      simpa [φ] using (hexp.smul_const (ce1Proj 0 x)).add_const (ce1Proj 1 x)
    rw [hAx]; exact hd.hasDerivWithinAt
  have heq := hsol.eq_evol ce1_continuousOn_A ht hs
  rw [show φ s = x by simpa [φ] using DFunLike.congr_fun ce1Proj_sum_eq_id x] at heq
  exact heq.symm

private lemma ce1_norm_evol_proj0 {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖(halfLineLinearEvol ce1A t s).comp (ce1P 0 s)‖ = Real.exp (t - s) := by
  have hcomp : (halfLineLinearEvol ce1A t s).comp (ce1P 0 s) =
      Real.exp (t - s) • ce1Proj 0 := by
    ext x j; rw [ContinuousLinearMap.comp_apply, ce1P_def, ce1_halfLineLinearEvol_eq ht hs]
    have hc00 := DFunLike.congr_fun (ce1Proj_comp_self 0) x
    have hc10 := DFunLike.congr_fun (ce1Proj_comp_ne (by decide : (1 : Fin 2) ≠ 0)) x
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hc00 hc10
    rw [hc00, hc10, add_zero]; simp
  rw [hcomp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_ce1Proj_eq_one, mul_one]

/-- Standing Green-integral assumptions `\eqref{c1}`–`\eqref{c4}` hold for Counterexample 1. -/
theorem ce1_hasContinuousStandingAssumptions :
    HasContinuousStandingAssumptions ce1A ce1Ks ce1Ku ce1P ce1Lam ce1Mu ce1Nu := by
  rw [hasContinuousStandingAssumptions_iff]
  refine ⟨fun k _ ↦ ?_, fun k hk ↦ by simp [ce1Ks_def] at hk, ?_⟩
  · refine ⟨by simp, ?_, ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · rw [show ce1Mu k = fun _ ↦ 2⁻¹ from rfl]; exact aestronglyMeasurable_const
    · rw [show ce1Nu k = fun _ ↦ 2⁻¹ from rfl]; exact aestronglyMeasurable_const
  · intro k hk; rw [ce1Ku_def, Finset.mem_singleton] at hk; subst hk
    have hint : ∀ t : ℝ, 0 ≤ t →
        IntegrableOn (fun s ↦ ‖(halfLineLinearEvol ce1A t s).comp (ce1P 0 s)‖ * (2⁻¹ : ℝ))
          (Ioi t) volume ∧
        (∫ s in Ioi t, ‖(halfLineLinearEvol ce1A t s).comp (ce1P 0 s)‖ * (2⁻¹ : ℝ)) = 2⁻¹ := by
      intro t ht
      have hcongr : EqOn (fun s ↦ ‖(halfLineLinearEvol ce1A t s).comp (ce1P 0 s)‖ * (2⁻¹ : ℝ))
          (fun s ↦ (Real.exp t * 2⁻¹) * Real.exp (-s)) (Ioi t) := fun s hs ↦ by
        dsimp only; rw [ce1_norm_evol_proj0 ht (ht.trans hs.le), Real.exp_sub, div_eq_mul_inv,
          ← Real.exp_neg]; ring
      have hi : IntegrableOn (fun s ↦ (Real.exp t * 2⁻¹) * Real.exp (-s)) (Ioi t) volume :=
        (integrableOn_exp_neg_Ioi t).const_mul _
      refine ⟨hi.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_neg_Ioi, show Real.exp t * 2⁻¹ * Real.exp (-t) =
          (Real.exp t * Real.exp (-t)) * 2⁻¹ by ring, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    refine ⟨fun t ht ↦ by simpa [ce1Nu_apply] using (hint t ht).1,
      ⟨2⁻¹, fun t ht ↦ by simpa [ce1Nu_apply] using (hint t ht).2.le⟩,
      fun t ht ↦ by simpa [ce1Mu_apply] using (hint t ht).1,
      fun t ht ↦ by simpa [ce1Mu_apply, ce1Lam_apply] using (hint t ht).2.le⟩

private lemma ce1_bound_F :
    ∀ k ∈ ce1Ks ∪ ce1Ku, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖ce1P k t (ce1F t x)‖ ≤ ce1Nu k t := by
  intro k hk t _ x; have hk0 : k = 0 := by simpa [ce1Ks_def, ce1Ku_def] using hk
  subst hk0
  have hnonneg : 0 ≤ min (max (x 1) 0) 1 := le_min (le_max_right _ _) zero_le_one
  have hle1 : min (max (x 1) 0) 1 ≤ 1 := min_le_right _ _
  rw [ce1P_apply, show (ce1F t x) 0 = 2⁻¹ * min (max (x 1) 0) 1 by simp [ce1F_apply],
    PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hnonneg),
    ce1Nu_apply]; linarith

private lemma abs_clamp01_sub_le (a b : ℝ) :
    |min (max a 0) 1 - min (max b 0) 1| ≤ |a - b| := by
  have hm := abs_max_sub_max_le_abs (-max a 0) (-max b 0) (-1)
  rw [max_neg_neg, max_neg_neg, show -min (max a 0) 1 - -min (max b 0) 1 =
    -(min (max a 0) 1 - min (max b 0) 1) by ring, abs_neg,
    show -max a 0 - -max b 0 = -(max a 0 - max b 0) by ring, abs_neg] at hm
  exact hm.trans (abs_max_sub_max_le_abs a b 0)

private lemma ce1_lip_F :
    ∀ k ∈ ce1Ks ∪ ce1Ku, ∀ t : ℝ, 0 ≤ t → ∀ x y,
      ‖ce1P k t (ce1F t x) - ce1P k t (ce1F t y)‖ ≤ ce1Mu k t * ‖x - y‖ := by
  intro k hk t _ x y; have hk0 : k = 0 := by simpa [ce1Ks_def, ce1Ku_def] using hk
  subst hk0
  have hsub : EuclideanSpace.single (0 : Fin 2) ((ce1F t x) 0) -
      EuclideanSpace.single (0 : Fin 2) ((ce1F t y) 0) =
      EuclideanSpace.single (0 : Fin 2) ((ce1F t x) 0 - (ce1F t y) 0) := by
    ext j; simp only [PiLp.sub_apply, PiLp.single_apply]; split_ifs <;> ring
  rw [ce1P_apply, ce1P_apply, hsub, show (ce1F t x) 0 = 2⁻¹ * min (max (x 1) 0) 1 by
    simp [ce1F_apply], show (ce1F t y) 0 = 2⁻¹ * min (max (y 1) 0) 1 by simp [ce1F_apply],
    PiLp.norm_single, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), ce1Mu_apply]
  refine mul_le_mul_of_nonneg_left ((abs_clamp01_sub_le (x 1) (y 1)).trans ?_) (by norm_num)
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 1

private noncomputable def ce1yA : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

private lemma ce1yA_sol : IsHalfLineNonlinearSol ce1A ce1F ce1yA := by
  rw [isHalfLineNonlinearSol_iff]; intro t _
  have hf0 : ce1F t (ce1yA t) = 0 := by ext j; fin_cases j <;> simp [ce1F_apply, ce1yA]
  rw [show ce1A t (ce1yA t) = 0 from map_zero (ce1A t), hf0, add_zero]
  exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2))

private noncomputable def ce1yB2 (t : ℝ) : ℝ := if t ≤ 1 then t ^ 2 else 2 * t - 1

private lemma ce1yB2_continuous : Continuous ce1yB2 :=
  Continuous.if_le (continuous_pow 2)
    ((continuous_const.mul continuous_id).sub continuous_const) continuous_id continuous_const
    fun t ht ↦ by rw [ht]; norm_num

private lemma ce1yB2_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt ce1yB2 (2 * min (Real.sqrt (max (ce1yB2 t) 0)) 1) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | h1t
  · have hev : ce1yB2 =ᶠ[nhds t] fun u ↦ u ^ 2 := by
      filter_upwards [Iio_mem_nhds ht1] with u hu; simp [ce1yB2, hu.le]
    simpa [ce1yB2, ht1.le, max_eq_left (sq_nonneg t), Real.sqrt_sq ht] using
      (by simpa using hasDerivAt_pow 2 t : HasDerivAt _ (2 * t) t).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt ce1yB2 2 (Iic 1) 1 :=
      (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).hasDerivWithinAt :
        HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) 2 (Iic 1) 1).congr
        (fun u hu ↦ by have hu' : u ≤ 1 := hu; simp [ce1yB2, hu']) (by simp [ce1yB2])
    have hright : HasDerivWithinAt ce1yB2 2 (Ici 1) 1 :=
      (by simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2 |>.sub_const 1).hasDerivWithinAt :
        HasDerivWithinAt (fun u : ℝ ↦ 2 * u - 1) 2 (Ici 1) 1).congr (fun u hu ↦ by
        by_cases hu1 : u ≤ 1
        · have h1 : u = 1 := le_antisymm hu1 hu; subst h1; simp [ce1yB2]; norm_num
        · simp [ce1yB2, hu1]) (by simp [ce1yB2]; norm_num)
    simpa [ce1yB2] using
      hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hleft.union hright)
  · have hev : ce1yB2 =ᶠ[nhds t] fun u ↦ 2 * u - 1 := by
      filter_upwards [Ioi_mem_nhds h1t] with u hu; simp [ce1yB2, not_le.mpr hu]
    have hgt1 : 1 < ce1yB2 t := by
      simp only [ce1yB2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1t)]; linarith
    have hsqrt : 1 < Real.sqrt (max (ce1yB2 t) 0) := by
      rw [max_eq_left (by linarith)]; exact Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hgt1
    simpa [min_eq_right hsqrt.le] using
      (by simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1 :
        HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t).congr_of_eventuallyEq hev

private noncomputable def ce1g (t : ℝ) : ℝ := 2⁻¹ * min (max (ce1yB2 t) 0) 1

private lemma ce1g_continuous : Continuous ce1g :=
  continuous_const.mul ((ce1yB2_continuous.max continuous_const).min continuous_const)

private noncomputable def ce1yB1 (t : ℝ) : ℝ :=
  Real.exp t * ∫ r in (0 : ℝ)..t, Real.exp (-r) * ce1g r

private lemma ce1yB1_hasDerivAt (t : ℝ) : HasDerivAt ce1yB1 (ce1yB1 t + ce1g t) t := by
  have hc : Continuous (fun r : ℝ ↦ Real.exp (-r) * ce1g r) :=
    (Real.continuous_exp.comp continuous_neg).mul ce1g_continuous
  have hmul := (Real.hasDerivAt_exp t).mul (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
  have heq : Real.exp t * (∫ r in (0 : ℝ)..t, Real.exp (-r) * ce1g r) +
      Real.exp t * (Real.exp (-t) * ce1g t) = ce1yB1 t + ce1g t := by
    dsimp only [ce1yB1]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [show (Real.exp * fun τ ↦ ∫ r in (0 : ℝ)..τ, Real.exp (-r) * ce1g r) = ce1yB1 from rfl,
    heq] at hmul

private noncomputable def ce1yB (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ce1yB1 t • EuclideanSpace.single 0 1 + ce1yB2 t • EuclideanSpace.single 1 1

private lemma ce1yB_zero : ce1yB 0 = 0 := by
  simp [ce1yB, show ce1yB1 0 = 0 by simp [ce1yB1], show ce1yB2 0 = 0 by simp [ce1yB2]]

private lemma ce1yB_sol : IsHalfLineNonlinearSol ce1A ce1F ce1yB := by
  rw [isHalfLineNonlinearSol_iff]; intro t ht
  have hsum := ((ce1yB1_hasDerivAt t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((ce1yB2_hasDerivAt ht).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hEq : ce1A t (ce1yB t) + ce1F t (ce1yB t) =
      (ce1yB1 t + ce1g t) • EuclideanSpace.single 0 1 +
        (2 * min (Real.sqrt (max (ce1yB2 t) 0)) 1) • EuclideanSpace.single 1 1 := by
    ext j; fin_cases j <;> simp [ce1A_apply, ce1F_apply, ce1yB, ce1g]
  rw [hEq]; exact hsum.hasDerivWithinAt

private lemma ce1yB_exp_mul_ge {t : ℝ} (ht : 2 ≤ t) :
    2⁻¹ * (Real.exp (-1) - Real.exp (-2)) ≤ Real.exp (-t) * (ce1yB t) 0 := by
  rw [show (ce1yB t) 0 = ce1yB1 t by simp [ce1yB], ce1yB1, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]
  have ht0 : 0 ≤ t := by linarith
  have hc : Continuous (fun r : ℝ ↦ Real.exp (-r) * ce1g r) :=
    (Real.continuous_exp.comp continuous_neg).mul ce1g_continuous
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioc 0 t := fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans ht⟩
  have hmono : (∫ r in Ioc (1 : ℝ) 2, Real.exp (-r) * ce1g r) ≤
      ∫ r in Ioc (0 : ℝ) t, Real.exp (-r) * ce1g r :=
    setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp (hc.intervalIntegrable 0 t))
      (ae_of_all _ fun r ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (le_min (le_max_right _ _) zero_le_one))) hsub.eventuallySubset
  have h12_eq : EqOn (fun r : ℝ ↦ Real.exp (-r) * ce1g r)
      (fun r : ℝ ↦ 2⁻¹ * Real.exp (-r)) (Ioc (1 : ℝ) 2) := fun r hr ↦ by
    have hy : 1 < ce1yB2 r := by simp [ce1yB2, not_le.mpr hr.1]; linarith [hr.1]
    have hg : ce1g r = 2⁻¹ := by
      simp only [ce1g, max_eq_left (by linarith : 0 ≤ ce1yB2 r), min_eq_right hy.le, mul_one]
    dsimp only; rw [hg, mul_comm]
  have hderiv : ∀ r ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-r)) r := fun r _ ↦ by
    simpa using (hasDerivAt_id r).neg.exp.fun_neg
  have hval : ∫ r in (1 : ℝ)..2, 2⁻¹ * Real.exp (-r) = 2⁻¹ * (Real.exp (-1) - Real.exp (-2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 1 2)]; ring
  rw [intervalIntegral.integral_of_le ht0, ← hval, intervalIntegral.integral_of_le (by norm_num)]
  exact (setIntegral_congr_fun measurableSet_Ioc h12_eq.symm).trans_le hmono

private noncomputable def ce1Coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact PiLp.norm_apply_le x 0)

private lemma ce1Coord0_apply (x : EuclideanSpace ℝ (Fin 2)) : ce1Coord0 x = x 0 := by rfl

private lemma ce1_forcing_continuousOn {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsHalfLineNonlinearSol ce1A ce1F y) :
    ContinuousOn (fun t ↦ ∑ k ∈ ce1Kc, ce1P k t (ce1F t (y t))) (Ici 0) := by
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun t ht ↦ ((isHalfLineNonlinearSol_iff.mp hy) t ht).continuousWithinAt
  have hF : ContinuousOn (fun t ↦ ce1F t (y t)) (Ici 0) :=
    ce1_continuousOn_F.comp (continuousOn_id.prodMk hy_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hP : ContinuousOn (fun t ↦ ce1Proj 1 (ce1F t (y t))) (Ici 0) :=
    (ce1Proj 1).continuous.comp_continuousOn hF
  simpa only [ce1Kc_def, Finset.sum_singleton, ce1P_def] using hP

private lemma ce1_integralSol_coord0_evol {y z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsHalfLineNonlinearSol ce1A ce1F y)
    (hz : IsHalfLineForcedIntegralSol ce1A (fun t ↦ ∑ k ∈ ce1Kc, ce1P k t (ce1F t (y t))) z)
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) * (z t) 0 = (z 0) 0 := by
  have hz_class := isHalfLineForcedSol_iff.mp <|
    hz.isHalfLineForcedSol_of_continuousOn ce1_continuousOn_A (ce1_forcing_continuousOn hy)
  let q : ℝ → ℝ := fun r ↦ Real.exp (-r) * (z r) 0
  have hq_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt q 0 (Ici 0) r := fun r hr ↦ by
    have hw : HasDerivWithinAt (fun τ ↦ (z τ) 0) ((z r) 0) (Ici 0) r := by
      simpa [ce1Coord0_apply, ce1Kc_def] using
        (hasDerivWithinAt_const r (Ici 0) ce1Coord0).clm_apply (hz_class r hr)
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-r)) (Ici 0) r := by
      simpa using (hasDerivAt_id r).neg.exp.hasDerivWithinAt
    have hprod := hexp.mul hw
    rwa [show (-Real.exp (-r)) * (z r) 0 + Real.exp (-r) * (z r) 0 = 0 by ring] at hprod
  have hq_fderiv : ∀ r ∈ Ici (0 : ℝ), fderivWithin ℝ q (Ici 0) r = 0 := fun r hr ↦ by
    rw [(hq_deriv r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici (0 : ℝ) r hr)]; ext; simp
  simpa [q] using (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hq_deriv r hr).differentiableWithinAt) hq_fderiv ht le_rfl

/-- Counterexample 1: All standing hypotheses of Theorem 2 (`\label{THM2}`) hold on
`EuclideanSpace ℝ (Fin 2)` with `Kc = {1}`, yet no boundedly deviating map `\bar H` can send
every classical solution `y` of `\eqref{sde}` to an integral solution of `\eqref{sde2}`. -/
theorem counterexample_barH_center_nonunique :
    ContinuousOn ce1A (Ici 0) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ce1F p.1 p.2) (Ici 0 ×ˢ univ) ∧
    IsContinuousMultiscale ce1Ks ce1Ku ce1Kc ce1P ∧
    HasContinuousStandingAssumptions ce1A ce1Ks ce1Ku ce1P ce1Lam ce1Mu ce1Nu ∧
    (∀ k ∈ ce1Ks ∪ ce1Ku, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖ce1P k t (ce1F t x)‖ ≤ ce1Nu k t) ∧
    (∀ k ∈ ce1Ks ∪ ce1Ku, ∀ t : ℝ, 0 ≤ t → ∀ x y,
      ‖ce1P k t (ce1F t x) - ce1P k t (ce1F t y)‖ ≤ ce1Mu k t * ‖x - y‖) ∧
    ((∑ k ∈ ce1Ks, ce1Lam k) + (∑ k ∈ ce1Ku, ce1Lam k) < 1) ∧
    (¬ ∃ barH : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 2), IsHalfLineNonlinearSol ce1A ce1F y →
        IsHalfLineForcedIntegralSol ce1A (fun t ↦ ∑ k ∈ ce1Kc, ce1P k t (ce1F t (y t)))
          (fun t ↦ barH t (y t)))) := by
  refine ⟨ce1_continuousOn_A, ce1_continuousOn_F, ce1_isContinuousMultiscale,
    ce1_hasContinuousStandingAssumptions, ce1_bound_F, ce1_lip_F,
    by simp [ce1Ks_def, ce1Ku_def]; norm_num, ?_⟩
  rintro ⟨barH, ⟨C, hC⟩, hsol⟩
  have hest : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)), IsHalfLineNonlinearSol ce1A ce1F y →
      ∀ t : ℝ, 0 ≤ t → |(barH 0 (y 0)) 0 - Real.exp (-t) * (y t) 0| ≤ C * Real.exp (-t) := by
    intro y hy t ht
    rw [show (barH 0 (y 0)) 0 - Real.exp (-t) * (y t) 0 =
      Real.exp (-t) * (barH t (y t) - y t) 0 by
        rw [← ce1_integralSol_coord0_evol hy (hsol y hy) ht, PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hnorm : |(barH t (y t) - y t) 0| ≤ C := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (barH t (y t) - y t) 0).trans (hC t ht (y t))
    exact (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-t)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hzero : (barH 0 0) 0 = 0 := abs_nonpos_iff.mp <|
    le_of_tendsto_of_tendsto tendsto_const_nhds htend <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa [ce1yA] using hest ce1yA ce1yA_sol t ht
  have hδ : 0 < 2⁻¹ * (Real.exp (-1) - Real.exp (-2)) :=
    mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  have hle_delta : 2⁻¹ * (Real.exp (-1) - Real.exp (-2)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend <| by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have h1 := hest ce1yB ce1yB_sol t (by linarith)
      simp only [ce1yB_zero, hzero, zero_sub, abs_neg] at h1
      have h2 := ce1yB_exp_mul_ge ht
      rw [abs_of_nonneg (hδ.le.trans h2)] at h1; exact h2.trans h1
  linarith

/-- Classical-solution corollary of Counterexample 1: no boundedly deviating map `\bar H` can
send every classical solution `y` of `\eqref{sde}` to a classical solution of `\eqref{sde2}`. -/
theorem counterexample_barH_center_nonunique_classical :
    ContinuousOn ce1A (Ici 0) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ce1F p.1 p.2) (Ici 0 ×ˢ univ) ∧
    IsContinuousMultiscale ce1Ks ce1Ku ce1Kc ce1P ∧
    HasContinuousStandingAssumptions ce1A ce1Ks ce1Ku ce1P ce1Lam ce1Mu ce1Nu ∧
    (∀ k ∈ ce1Ks ∪ ce1Ku, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖ce1P k t (ce1F t x)‖ ≤ ce1Nu k t) ∧
    (∀ k ∈ ce1Ks ∪ ce1Ku, ∀ t : ℝ, 0 ≤ t → ∀ x y,
      ‖ce1P k t (ce1F t x) - ce1P k t (ce1F t y)‖ ≤ ce1Mu k t * ‖x - y‖) ∧
    ((∑ k ∈ ce1Ks, ce1Lam k) + (∑ k ∈ ce1Ku, ce1Lam k) < 1) ∧
    (¬ ∃ barH : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 2), IsHalfLineNonlinearSol ce1A ce1F y →
        IsHalfLineForcedSol ce1A (fun t ↦ ∑ k ∈ ce1Kc, ce1P k t (ce1F t (y t)))
          (fun t ↦ barH t (y t)))) := by
  refine ⟨ce1_continuousOn_A, ce1_continuousOn_F, ce1_isContinuousMultiscale,
    ce1_hasContinuousStandingAssumptions, ce1_bound_F, ce1_lip_F,
    by simp [ce1Ks_def, ce1Ku_def]; norm_num, ?_⟩
  rintro ⟨barH, hbd, hsol⟩
  refine counterexample_barH_center_nonunique.2.2.2.2.2.2.2 ⟨barH, hbd, fun y hy ↦ ?_⟩
  exact ((hsol y hy).isHalfLineForcedMildSol ce1_continuousOn_A fun t ht ↦
    ((ce1_forcing_continuousOn hy).mono (fun r hr ↦ (uIcc_of_le ht ▸ hr).1)).intervalIntegrable)
      |>.isHalfLineForcedIntegralSol ce1_continuousOn_A

end Counterexample1

/-! ### Counterexample 2: Failure of classical differentiability for measurable `P^k(t)` -/

section Counterexample2

/-- Constant linear generator `A(t) = -id` on `ℝ` for Counterexample 2. -/
noncomputable def ce2A (_ : ℝ) : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ

/-- Pointwise evaluation of `ce2A`. -/
@[simp, grind =]
lemma ce2A_apply (t x : ℝ) : ce2A t x = -x := by rfl

/-- Constant nonlinearity `f(t, x) = 1` on `ℝ` for Counterexample 2. -/
def ce2F (_ _ : ℝ) : ℝ := 1

/-- Pointwise evaluation of `ce2F`. -/
@[simp, grind =]
lemma ce2F_apply (t x : ℝ) : ce2F t x = 1 := by rfl

/-- Stable index set `Ks = {0}` for Counterexample 2. -/
def ce2Ks : Finset (Fin 2) := {0}

/-- Unfolding identity for `ce2Ks`. -/
lemma ce2Ks_def : ce2Ks = {0} := by rfl

/-- Unstable index set `Ku = ∅` for Counterexample 2. -/
def ce2Ku : Finset (Fin 2) := ∅

/-- Unfolding identity for `ce2Ku`. -/
lemma ce2Ku_def : ce2Ku = ∅ := by rfl

/-- Center index set `Kc = {1}` for Counterexample 2. -/
def ce2Kc : Finset (Fin 2) := {1}

/-- Unfolding identity for `ce2Kc`. -/
lemma ce2Kc_def : ce2Kc = {1} := by rfl

/-- Discontinuous Borel-measurable projection family `P^0(t) = 1_{[0, 1)}(t) · id` and
`P^1(t) = 1_{[1, ∞)}(t) · id` for Counterexample 2. -/
noncomputable def ce2P (k : Fin 2) (t : ℝ) : ℝ →L[ℝ] ℝ :=
  if k = 0 then (if t < 1 then ContinuousLinearMap.id ℝ ℝ else 0)
  else (if t < 1 then 0 else ContinuousLinearMap.id ℝ ℝ)

/-- Pointwise evaluation of `ce2P`. -/
@[simp, grind =]
lemma ce2P_apply (k : Fin 2) (t x : ℝ) :
    ce2P k t x = if k = 0 then (if t < 1 then x else 0) else (if t < 1 then 0 else x) := by
  dsimp only [ce2P]; split_ifs <;> rfl

private lemma ce2P_def (k : Fin 2) (t : ℝ) :
    ce2P k t = if k = 0 then (if t < 1 then ContinuousLinearMap.id ℝ ℝ else 0)
      else (if t < 1 then 0 else ContinuousLinearMap.id ℝ ℝ) := by rfl

/-- Contraction weight `λ_k = 1 / 2` for Counterexample 2. -/
noncomputable def ce2Lam (_ : Fin 2) : ℝ := 2⁻¹

/-- Pointwise evaluation of `ce2Lam`. -/
@[simp, grind =]
lemma ce2Lam_apply (k : Fin 2) : ce2Lam k = 2⁻¹ := by rfl

/-- Lipschitz weight `μ_k(t) = 1 / 4` for Counterexample 2. -/
noncomputable def ce2Mu (_ : Fin 2) (_ : ℝ) : ℝ := 4⁻¹

/-- Pointwise evaluation of `ce2Mu`. -/
@[simp, grind =]
lemma ce2Mu_apply (k : Fin 2) (t : ℝ) : ce2Mu k t = 4⁻¹ := by rfl

/-- Bound weight `ν_k(t) = 1` for Counterexample 2. -/
def ce2Nu (_ : Fin 2) (_ : ℝ) : ℝ := 1

/-- Pointwise evaluation of `ce2Nu`. -/
@[simp, grind =]
lemma ce2Nu_apply (k : Fin 2) (t : ℝ) : ce2Nu k t = 1 := by rfl

private lemma ce2_continuousOn_A : ContinuousOn ce2A (Ici 0) := continuousOn_const

private lemma ce2_continuousOn_F :
    ContinuousOn (fun p : ℝ × ℝ ↦ ce2F p.1 p.2) (Ici 0 ×ˢ univ) := continuousOn_const

/-- Multiscale projection decomposition holds for Counterexample 2. -/
theorem ce2_isContinuousMultiscale : IsContinuousMultiscale ce2Ks ce2Ku ce2Kc ce2P := by
  rw [isContinuousMultiscale_iff]
  refine ⟨by simp [ce2Ku_def], by simp [ce2Ks_def, ce2Kc_def], by simp [ce2Ku_def], ?_, ?_, ?_⟩
  · intro t _; ext; by_cases ht1 : t < 1 <;>
      simp [ce2Ks_def, ce2Ku_def, ce2Kc_def, ce2P_apply, ht1]
  · intro t _ k _ l _ hkl; ext; fin_cases k <;> fin_cases l <;> simp_all [ce2P_apply]
  · intro k _; fin_cases k <;> dsimp
    · rw [show ce2P 0 = fun t ↦ if t < 1 then ContinuousLinearMap.id ℝ ℝ else 0 from
        funext fun t ↦ by simp [ce2P_def]]
      exact (stronglyMeasurable_const.ite (measurableSet_Iio (a := (1 : ℝ)))
        stronglyMeasurable_const).aestronglyMeasurable
    · rw [show ce2P 1 = fun t ↦ if t < 1 then 0 else ContinuousLinearMap.id ℝ ℝ from
        funext fun t ↦ by simp [ce2P_def]]
      exact (stronglyMeasurable_const.ite (measurableSet_Iio (a := (1 : ℝ)))
        stronglyMeasurable_const).aestronglyMeasurable

private lemma ce2_halfLineLinearEvol_eq {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    halfLineLinearEvol ce2A t s x = Real.exp (-(t - s)) * x := by
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-(τ - s)) * x
  have hsol : IsHalfLineLinearSol ce2A φ := by
    rw [isHalfLineLinearSol_iff]; intro τ _
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - s))) (-Real.exp (-(τ - s))) τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).neg.exp
    rw [show ce2A τ (φ τ) = -Real.exp (-(τ - s)) * x by simp [ce2A_apply, φ]]
    exact (hexp.mul_const x).hasDerivWithinAt
  have heq := hsol.eq_evol ce2_continuousOn_A ht hs
  rw [show φ s = x by simp [φ]] at heq; exact heq.symm

private lemma ce2_norm_evol_proj0 {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖(halfLineLinearEvol ce2A t s).comp (ce2P 0 s)‖ =
      if s < 1 then Real.exp (-(t - s)) else 0 := by
  by_cases hs1 : s < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
    have hcomp : (halfLineLinearEvol ce2A t s).comp (ce2P 0 s) =
        Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [ce2P_apply, hs1, ce2_halfLineLinearEvol_eq ht hs]
    rw [hcomp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_id, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs1]
    have hcomp : (halfLineLinearEvol ce2A t s).comp (ce2P 0 s) = 0 := by
      ext; simp [ce2P_apply, hs1]
    rw [hcomp, norm_zero]

/-- Standing Green-integral assumptions `\eqref{c1}`–`\eqref{c4}` hold for Counterexample 2. -/
theorem ce2_hasContinuousStandingAssumptions :
    HasContinuousStandingAssumptions ce2A ce2Ks ce2Ku ce2P ce2Lam ce2Mu ce2Nu := by
  rw [hasContinuousStandingAssumptions_iff]
  refine ⟨fun k _ ↦ ?_, ?_, fun k hk ↦ by simp [ce2Ku_def] at hk⟩
  · refine ⟨by simp, ?_, ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · rw [show ce2Mu k = fun _ ↦ 4⁻¹ from rfl]; exact aestronglyMeasurable_const
    · rw [show ce2Nu k = fun _ ↦ 1 from rfl]; exact aestronglyMeasurable_const
  · intro k hk; rw [ce2Ks_def, Finset.mem_singleton] at hk; subst hk
    have hint : ∀ (c : ℝ) (hc : 0 ≤ c) (t : ℝ) (ht : 0 ≤ t),
        IntervalIntegrable (fun s ↦ ‖(halfLineLinearEvol ce2A t s).comp (ce2P 0 s)‖ * c)
          volume 0 t ∧
        (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol ce2A t s).comp (ce2P 0 s)‖ * c) ≤ c := by
      intro c hc t ht
      let g : ℝ → ℝ := fun s ↦ if s < 1 then Real.exp (-(t - s)) * c else 0
      have hdom_cont : Continuous (fun s : ℝ ↦ Real.exp (-(t - s)) * c) :=
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul continuous_const
      have hdom_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t - s)) * c) volume 0 t :=
        hdom_cont.intervalIntegrable 0 t
      have hg_int : IntervalIntegrable g volume 0 t := by
        refine hdom_int.mono_fun (hdom_cont.stronglyMeasurable.ite
          (measurableSet_Iio (a := (1 : ℝ))) stronglyMeasurable_const).aestronglyMeasurable
          (ae_of_all _ fun s ↦ ?_)
        dsimp only [g]; rw [Real.norm_of_nonneg (by split_ifs <;> positivity),
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hc)]
        split_ifs <;> [exact le_rfl; exact mul_nonneg (Real.exp_pos _).le hc]
      have heq : EqOn g (fun s ↦ ‖(halfLineLinearEvol ce2A t s).comp (ce2P 0 s)‖ * c)
          (uIcc 0 t) := fun s hs ↦ by
        dsimp only [g]; rw [ce2_norm_evol_proj0 ht (uIcc_of_le ht ▸ hs).1]; split_ifs <;> simp
      have hII : IntervalIntegrable
          (fun s ↦ ‖(halfLineLinearEvol ce2A t s).comp (ce2P 0 s)‖ * c) volume 0 t :=
        hg_int.congr (heq.mono uIoc_subset_uIcc)
      have hint_dom : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * c = (1 - Real.exp (-t)) * c := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ Real.exp (-(t - u)) * c)
          (fun s _ ↦ (by simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg.exp :
            HasDerivAt (fun u : ℝ ↦ Real.exp (-(t - u))) _ s).mul_const c) hdom_int]
        simp only [sub_self, neg_zero, Real.exp_zero, sub_zero]; ring
      have hmono := intervalIntegral.integral_mono_on ht hII hdom_int fun s hs ↦ by
        rw [ce2_norm_evol_proj0 ht hs.1]
        split_ifs <;> [exact le_rfl; exact (zero_mul c).symm ▸ mul_nonneg (Real.exp_pos _).le hc]
      exact ⟨hII, hmono.trans (hint_dom ▸ by nlinarith [Real.exp_pos (-t)])⟩
    refine ⟨fun t ht ↦ by simpa [ce2Nu_apply] using (hint 1 zero_le_one t ht).1,
      ⟨1, fun t ht ↦ by simpa [ce2Nu_apply] using (hint 1 zero_le_one t ht).2⟩,
      fun t ht ↦ by simpa [ce2Mu_apply] using (hint 4⁻¹ (by norm_num) t ht).1,
      fun t ht ↦ by simpa [ce2Mu_apply, ce2Lam_apply] using
        (hint 4⁻¹ (by norm_num) t ht).2.trans (by norm_num)⟩

private lemma ce2_bound_F :
    ∀ k ∈ ce2Ks ∪ ce2Ku, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖ce2P k t (ce2F t x)‖ ≤ ce2Nu k t := by
  intro k hk t _ x; have hk0 : k = 0 := by simpa [ce2Ks_def, ce2Ku_def] using hk
  subst hk0
  simp only [ce2F_apply, ce2P_apply, ce2Nu_apply, Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma ce2_lip_F :
    ∀ k ∈ ce2Ks ∪ ce2Ku, ∀ t : ℝ, 0 ≤ t → ∀ x y,
      ‖ce2P k t (ce2F t x) - ce2P k t (ce2F t y)‖ ≤ ce2Mu k t * ‖x - y‖ := by
  intro k hk t _ x y; have hk0 : k = 0 := by simpa [ce2Ks_def, ce2Ku_def] using hk
  subst hk0; simp only [ce2F_apply, ce2P_apply, sub_self, norm_zero, ce2Mu_apply]
  exact mul_nonneg (by norm_num) (norm_nonneg _)

private lemma false_of_deriv_jump {z : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_lt : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (-z t + a) t)
    (hz_one : HasDerivAt z (-z 1 + b) 1) : False := by
  have hε : 0 < |a - b| / 3 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by norm_num)
  obtain ⟨δ₁, hδ₁, hcont1⟩ := Metric.continuousAt_iff.mp hz_one.continuousAt (|a - b| / 3) hε
  obtain ⟨δ₂, hδ₂, hslope1⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hz_one) (|a - b| / 3) hε
  set t : ℝ := 1 - min (1 / 2) (min δ₁ δ₂ / 2)
  have ht0 : 0 < t := by linarith [min_le_left (1 / 2 : ℝ) (min δ₁ δ₂ / 2)]
  have ht1 : t < 1 := by
    linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos (lt_min hδ₁ hδ₂))]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope z (fun c ↦ -z c + a) ht1
    (hz_cont.mono (fun u hu ↦ ht0.le.trans hu.1)) (fun c hc ↦ hz_lt c ⟨ht0.trans hc.1, hc.2⟩)
  have hzc := hcont1 (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    linarith [hc.1, min_le_right (1 / 2 : ℝ) (min δ₁ δ₂ / 2), min_le_left δ₁ δ₂])
  have hzs := hslope1 ht1.ne (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1)]
    linarith [min_le_right (1 / 2 : ℝ) (min δ₁ δ₂ / 2), min_le_right δ₁ δ₂])
  have hslope_eq : slope z 1 t = -z c + a := by
    rw [slope_def_field, hslope]
    field_simp [sub_ne_zero.mpr ht1.ne, sub_ne_zero.mpr ht1.ne.symm]; ring
  rw [hslope_eq, Real.dist_eq] at hzs; rw [Real.dist_eq] at hzc
  have htri := abs_add_le ((-z c + a) - (-z 1 + b)) (z c - z 1)
  rw [show (-z c + a) - (-z 1 + b) + (z c - z 1) = a - b by ring] at htri; linarith

/-- Counterexample 2 (`\eqref{sde1}`): All standing hypotheses of Theorem 2 (`\label{THM2}`) hold
with measurable discontinuous projections `ce2P`, yet no continuous `H` can send every classical
linear solution `x` to a classical everywhere-differentiable solution of `\eqref{sde1}`. -/
theorem counterexample_sde1_not_classical :
    ContinuousOn ce2A (Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ ce2F p.1 p.2) (Ici 0 ×ˢ univ) ∧
    IsContinuousMultiscale ce2Ks ce2Ku ce2Kc ce2P ∧
    HasContinuousStandingAssumptions ce2A ce2Ks ce2Ku ce2P ce2Lam ce2Mu ce2Nu ∧
    (∀ k ∈ ce2Ks ∪ ce2Ku, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖ce2P k t (ce2F t x)‖ ≤ ce2Nu k t) ∧
    (∀ k ∈ ce2Ks ∪ ce2Ku, ∀ t : ℝ, 0 ≤ t → ∀ x y,
      ‖ce2P k t (ce2F t x) - ce2P k t (ce2F t y)‖ ≤ ce2Mu k t * ‖x - y‖) ∧
    ((∑ k ∈ ce2Ks, ce2Lam k) + (∑ k ∈ ce2Ku, ce2Lam k) < 1) ∧
    (¬ ∃ H : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∀ x : ℝ → ℝ, IsHalfLineLinearSol ce2A x →
        IsHalfLineForcedSol ce2A (fun t ↦ ∑ k ∈ ce2Ks ∪ ce2Ku, ce2P k t (ce2F t (H t (x t))))
          (fun t ↦ H t (x t)))) := by
  refine ⟨ce2_continuousOn_A, ce2_continuousOn_F, ce2_isContinuousMultiscale,
    ce2_hasContinuousStandingAssumptions, ce2_bound_F, ce2_lip_F,
    by simp [ce2Ks_def, ce2Ku_def]; norm_num, ?_⟩
  rintro ⟨H, hH_cont, hsol⟩
  have h0_sol : IsHalfLineLinearSol ce2A (0 : ℝ → ℝ) := by
    rw [isHalfLineLinearSol_iff]; intro t _
    rw [show ce2A t ((0 : ℝ → ℝ) t) = 0 from map_zero (ce2A t)]
    exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  let z : ℝ → ℝ := fun t ↦ H t 0
  have hz_sol := isHalfLineForcedSol_iff.mp (hsol (0 : ℝ → ℝ) h0_sol)
  have hz_cont : ContinuousOn z (Ici 0) :=
    hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hsum_eq : ∀ t : ℝ, (∑ k ∈ ce2Ks ∪ ce2Ku, ce2P k t (ce2F t (H t ((0 : ℝ → ℝ) t)))) =
      if t < 1 then (1 : ℝ) else 0 := fun t ↦ by
    simp [ce2Ks_def, ce2Ku_def, ce2F_apply, ce2P_apply]
  exact false_of_deriv_jump one_ne_zero hz_cont
    (fun t ht ↦ by
      have hd := (hz_sol t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      rw [hsum_eq t] at hd; simpa [z, ce2A_apply, ht.2] using hd)
    (by have hd := (hz_sol 1 zero_le_one).hasDerivAt (Ici_mem_nhds one_pos)
        rw [hsum_eq 1] at hd; simpa [z, ce2A_apply] using hd)

/-- Counterexample 2 (`\eqref{sde2}`): All standing hypotheses of Theorem 2 (`\label{THM2}`) hold
with measurable discontinuous projections `ce2P`, yet no continuous `\bar H` can send every
classical nonlinear solution `y` to a classical everywhere-differentiable solution of
`\eqref{sde2}`. -/
theorem counterexample_sde2_not_classical :
    ContinuousOn ce2A (Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ ce2F p.1 p.2) (Ici 0 ×ˢ univ) ∧
    IsContinuousMultiscale ce2Ks ce2Ku ce2Kc ce2P ∧
    HasContinuousStandingAssumptions ce2A ce2Ks ce2Ku ce2P ce2Lam ce2Mu ce2Nu ∧
    (∀ k ∈ ce2Ks ∪ ce2Ku, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖ce2P k t (ce2F t x)‖ ≤ ce2Nu k t) ∧
    (∀ k ∈ ce2Ks ∪ ce2Ku, ∀ t : ℝ, 0 ≤ t → ∀ x y,
      ‖ce2P k t (ce2F t x) - ce2P k t (ce2F t y)‖ ≤ ce2Mu k t * ‖x - y‖) ∧
    ((∑ k ∈ ce2Ks, ce2Lam k) + (∑ k ∈ ce2Ku, ce2Lam k) < 1) ∧
    (¬ ∃ barH : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∀ y : ℝ → ℝ, IsHalfLineNonlinearSol ce2A ce2F y →
        IsHalfLineForcedSol ce2A (fun t ↦ ∑ k ∈ ce2Kc, ce2P k t (ce2F t (y t)))
          (fun t ↦ barH t (y t)))) := by
  refine ⟨ce2_continuousOn_A, ce2_continuousOn_F, ce2_isContinuousMultiscale,
    ce2_hasContinuousStandingAssumptions, ce2_bound_F, ce2_lip_F,
    by simp [ce2Ks_def, ce2Ku_def]; norm_num, ?_⟩
  rintro ⟨barH, hbarH_cont, hsol⟩
  let y : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hy_sol : IsHalfLineNonlinearSol ce2A ce2F y := by
    rw [isHalfLineNonlinearSol_iff]; intro t _
    rw [show ce2A t (y t) + ce2F t (y t) = Real.exp (-t) by simp [ce2A_apply, ce2F_apply, y]]
    exact (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t).neg.exp :
      HasDerivAt y (Real.exp (-t)) t).hasDerivWithinAt
  let z : ℝ → ℝ := fun t ↦ barH t (y t)
  have hz_sol := isHalfLineForcedSol_iff.mp (hsol y hy_sol)
  have hz_cont : ContinuousOn z (Ici 0) :=
    hbarH_cont.comp (continuousOn_id.prodMk
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn)
      fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hsum_eq : ∀ t : ℝ, (∑ k ∈ ce2Kc, ce2P k t (ce2F t (y t))) =
      if t < 1 then (0 : ℝ) else 1 := fun t ↦ by simp [ce2Kc_def, ce2F_apply, ce2P_apply]
  exact false_of_deriv_jump zero_ne_one hz_cont
    (fun t ht ↦ by
      have hd := (hz_sol t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      rw [hsum_eq t] at hd; simpa [z, ce2A_apply, ht.2] using hd)
    (by have hd := (hz_sol 1 zero_le_one).hasDerivAt (Ici_mem_nhds one_pos)
        rw [hsum_eq 1] at hd; simpa [z, ce2A_apply] using hd)

end Counterexample2

end Papers.arxiv_2203_03694
