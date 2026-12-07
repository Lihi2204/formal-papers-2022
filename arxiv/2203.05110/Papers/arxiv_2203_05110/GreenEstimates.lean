module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Fečkan, Marko Kostić, Daniel
   Velinov, "$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive
   equations on Banach space", arXiv:2203.05110, https://arxiv.org/abs/2203.05110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05110.Defs
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green's Kernel Norm Estimates and Integrability

This module proves the Section 2 norm estimates and genuine interval integrability for Green's
kernel $H(t, \tau)$ (Lemmas 2.5, 2.6, 2.7, and 2.8):
- `norm_impulseProd_le` and `exp_integral_bound`: operator-norm bounds on ordered impulse
  subproducts and exact exponential kernel integrals.
- `sum_norm_greenKernel_impulse_le`, `sum_norm_greenKernel_apply_impulse_le` (Lemma 2.5,
  `main.tex`, lines 366–423) and `sum_norm_greenKernelComm_impulse_le`,
  `sum_norm_greenKernelComm_apply_impulse_le` (Lemma 2.6, `main.tex`, lines 426–472):
  impulse-sum bounds $C_1$ and $C'_1$.
- `measurable_opNorm_of_strongContinuous`, `intervalIntegrable_norm_greenKernel`, and
  `intervalIntegrable_norm_greenKernelComm`: lower semicontinuity / measurability of operator
  norms for strongly continuous families and interval integrability of $\tau \mapsto \|H(t,
  \tau)\|$.
- `norm_greenKernel_le`, `integral_norm_greenKernel_le` (Lemma 2.7, `main.tex`, lines 476–524),
  and `integral_norm_greenKernelComm_le` (Lemma 2.8, `main.tex`, lines 527–573): uniform pointwise
  and $L^1$ kernel bounds $C_2$ and $C'_2$.

## Main declarations

- `Papers.arxiv_2203_05110.norm_impulseProd_le`,
  `Papers.arxiv_2203_05110.exp_integral_bound`: elementary subproduct and exponential bounds.
- `Papers.arxiv_2203_05110.sum_norm_greenKernel_impulse_le`,
  `Papers.arxiv_2203_05110.sum_norm_greenKernel_apply_impulse_le`,
  `Papers.arxiv_2203_05110.sum_norm_greenKernelComm_impulse_le`,
  `Papers.arxiv_2203_05110.sum_norm_greenKernelComm_apply_impulse_le`: Lemmas 2.5 and 2.6.
- `Papers.arxiv_2203_05110.measurable_opNorm_of_strongContinuous`,
  `Papers.arxiv_2203_05110.intervalIntegrable_norm_greenKernel`,
  `Papers.arxiv_2203_05110.intervalIntegrable_norm_greenKernelComm`: kernel norm integrability.
- `Papers.arxiv_2203_05110.norm_greenKernel_le`,
  `Papers.arxiv_2203_05110.integral_norm_greenKernel_le`,
  `Papers.arxiv_2203_05110.integral_norm_greenKernelComm_le`: Lemmas 2.7 and 2.8.

## Source correspondence

- `main.tex` (`arXiv:2203.05110`), Section 2 (Lemmas 2.5–2.8,
  lines 364–573).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2203_05110

/-! ### 1. Impulse-Product Norm Bounds and Exponential Integrals -/

section ElementaryBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Nonnegativity of `impulseProdBound G B`. -/
lemma impulseProdBound_nonneg (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) : 0 ≤ impulseProdBound G B :=
  zero_le_one.trans (one_le_impulseProdBound G B)

private lemma norm_foldl_impulseProd_le (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) :
    ∀ (l : List (Fin G.numImpulses)), l.Nodup → ∀ (acc : X →L[ℝ] X),
      ‖l.foldl (fun a i ↦ a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ)) acc‖ ≤
        ‖acc‖ * ∏ i ∈ l.toFinset, max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1
  | [], _, acc => by simp
  | a :: t, hnodup, acc => by
    rw [List.nodup_cons] at hnodup; simp only [List.foldl_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnodup.1)]
    have hprod : 0 ≤ ∏ i ∈ t.toFinset,
        max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1 :=
      Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)
    have hstep : ‖acc.comp (ContinuousLinearMap.id ℝ X + (B a).restrictScalars ℝ)‖ ≤
        ‖acc‖ * max ‖ContinuousLinearMap.id ℝ X + (B a).restrictScalars ℝ‖ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg acc))
    exact (norm_foldl_impulseProd_le G B t hnodup.2 _).trans
      ((mul_le_mul_of_nonneg_right hstep hprod).trans_eq (by ring))

/-- Every ordered subproduct `impulseProd G B P` is bounded in operator norm by the product
over the selected indices of `max ‖E + B_i‖ 1`. -/
lemma norm_impulseProd_le_prod_filter (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) (P : Fin G.numImpulses → Prop) [DecidablePred P] :
    ‖impulseProd G B P‖ ≤
      ∏ i ∈ Finset.univ.filter P, max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1 := by
  let l := (List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P i))
  have hnodup : l.Nodup := (List.nodup_reverse.mpr (List.nodup_finRange G.numImpulses)).filter _
  have htoFinset : l.toFinset = Finset.univ.filter P := by ext i; simp [l]
  have hbase := norm_foldl_impulseProd_le G B l hnodup (ContinuousLinearMap.id ℝ X)
  rw [htoFinset] at hbase
  have hprod : 0 ≤ ∏ i ∈ Finset.univ.filter P,
      max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1 :=
    Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)
  exact hbase.trans
    ((mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le hprod).trans_eq (one_mul _))

private lemma prod_filter_le_univ (G : ImpulsiveGrid) (P : Fin G.numImpulses → Prop)
    [DecidablePred P] (m : Fin G.numImpulses → ℝ) (hm : ∀ i, 1 ≤ m i) :
    (∏ i ∈ Finset.univ.filter P, m i) ≤ ∏ i : Fin G.numImpulses, m i := by
  have hnonneg : 0 ≤ ∏ i ∈ Finset.univ.filter P, m i :=
    Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hm i)
  have hrest : 1 ≤ ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), m i := by
    refine Finset.induction_on (Finset.univ.filter (fun i ↦ ¬ P i)) (by simp) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha]; exact one_le_mul_of_one_le_of_one_le (hm a) ih
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P m]
  exact le_mul_of_one_le_right hnonneg hrest

/-- Uniform operator-norm bound `‖impulseProd G B P‖ ≤ impulseProdBound G B`. -/
lemma norm_impulseProd_le (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) (P : Fin G.numImpulses → Prop) [DecidablePred P] :
    ‖impulseProd G B P‖ ≤ impulseProdBound G B :=
  (norm_impulseProd_le_prod_filter G B P).trans (prod_filter_le_univ G P _ fun _ ↦ le_max_right _ _)

/-- The composition of two impulse subproducts over disjoint index sets has operator norm bounded
by `impulseProdBound G B`. -/
lemma norm_impulseProd_comp_le_of_disjoint (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    {P₁ P₂ : Fin G.numImpulses → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hdisj : ∀ i : Fin G.numImpulses, ¬ (P₁ i ∧ P₂ i)) :
    ‖(impulseProd G B P₁).comp (impulseProd G B P₂)‖ ≤ impulseProdBound G B := by
  let m : Fin G.numImpulses → ℝ := fun i ↦
    max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1
  have hm_one : ∀ i, 1 ≤ m i := fun _ ↦ le_max_right _ _
  have hs_disj : Disjoint (Finset.univ.filter P₁) (Finset.univ.filter P₂) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hdisj i ⟨h1, h2⟩
  have hunion : Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ =
      Finset.univ.filter (fun i ↦ P₁ i ∨ P₂ i) := by ext i; simp
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_impulseProd_le_prod_filter G B P₁)
    (norm_impulseProd_le_prod_filter G B P₂) (norm_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hm_one i))).trans ?_
  rw [← Finset.prod_union hs_disj, hunion]; exact prod_filter_le_univ G _ m hm_one

end ElementaryBounds

/-- Positivity of `(exp(γ * ω) - 1) / γ` for `γ ≠ 0` and `ω > 0`. -/
lemma exp_div_pos {γ ω : ℝ} (hγ : γ ≠ 0) (hω : 0 < ω) : 0 < (Real.exp (γ * ω) - 1) / γ := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hω))) hneg
  · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos hω))) hpos

/-- Monotonicity of `t ↦ (exp(γ * t) - 1) / γ` for every `γ ≠ 0`. -/
lemma exp_div_mono {γ t ω : ℝ} (hγ : γ ≠ 0) (htω : t ≤ ω) :
    (Real.exp (γ * t) - 1) / γ ≤ (Real.exp (γ * ω) - 1) / γ := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · exact div_le_div_of_nonpos_of_le hneg.le
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htω hneg.le)) 1)
  · exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htω hpos.le)) 1) hpos.le

/-- Interval integrability of `τ ↦ exp(γ * (c - τ))` on any interval `[a, b]`. -/
lemma intervalIntegrable_exp_const_sub (γ c a b : ℝ) :
    IntervalIntegrable (fun τ ↦ Real.exp (γ * (c - τ))) volume a b :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a b

private lemma integral_exp_const_sub {γ : ℝ} (hγ : γ ≠ 0) (c a b : ℝ) :
    (∫ τ in a..b, Real.exp (γ * (c - τ))) =
      (Real.exp (γ * (c - a)) - Real.exp (γ * (c - b))) / γ := by
  have hderiv : ∀ τ ∈ uIcc a b,
      HasDerivAt (fun τ ↦ -Real.exp (γ * (c - τ)) / γ) (Real.exp (γ * (c - τ))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s ↦ γ * (c - s)) (-γ) τ := by
      simpa using ((hasDerivAt_id τ).const_sub c).const_mul γ
    have h2 : HasDerivAt (fun s ↦ -Real.exp (γ * (c - s)) / γ)
        (-(Real.exp (γ * (c - τ)) * (-γ)) / γ) τ :=
      (((Real.hasDerivAt_exp _).comp τ h1).neg).div_const γ
    convert h2 using 1; field_simp [hγ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_exp_const_sub γ c a b)]; ring

private lemma integral_exp_sub {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, Real.exp (γ * (t - τ))) = (Real.exp (γ * t) - 1) / γ := by
  rw [integral_exp_const_sub hγ t 0 t]; simp

/-- Exact value of `∫_0^ω exp(γ * (ω + t - τ)) dτ` for `γ ≠ 0`. -/
lemma integral_exp_add_sub {γ ω t : ℝ} (hγ : γ ≠ 0) :
    (∫ τ in (0 : ℝ)..ω, Real.exp (γ * (ω + t - τ))) =
      Real.exp (γ * t) * ((Real.exp (γ * ω) - 1) / γ) := by
  have hfun : (fun τ ↦ Real.exp (γ * (ω + t - τ))) =
      fun τ ↦ Real.exp (γ * t) * Real.exp (γ * (ω - τ)) := by
    ext τ; rw [← Real.exp_add]; congr 1; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_exp_sub hγ ω]

private lemma integral_exp_add_sub_Ioc {γ t ω : ℝ} (hγ : γ ≠ 0) :
    (∫ τ in t..ω, Real.exp (γ * (t + ω - τ))) = (Real.exp (γ * ω) - Real.exp (γ * t)) / γ := by
  rw [integral_exp_const_sub hγ (t + ω) t ω, show t + ω - t = ω by ring, show t + ω - ω = t by ring]

/-- Uniform envelope `exp(γ * t) ≤ max (exp(γ * ω)) 1` on `[0, ω]` regardless of the sign of `γ`. -/
lemma exp_mul_le_max {γ t ω : ℝ} (ht0 : 0 ≤ t) (htω : t ≤ ω) :
    Real.exp (γ * t) ≤ max (Real.exp (γ * ω)) 1 := by
  rcases le_total 0 γ with hγ | hγ
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htω hγ)).trans (le_max_left _ _)
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ ht0)).trans (le_max_right _ _)

/-- Combined exponential integral and growth bounds for `γ ≠ 0` and `0 ≤ t ≤ ω`. -/
lemma exp_integral_bound {γ ω t : ℝ} (hγ : γ ≠ 0) (hω : 0 < ω) (ht0 : 0 ≤ t) (htω : t ≤ ω) :
    0 < (Real.exp (γ * ω) - 1) / γ ∧
    (∫ τ in (0 : ℝ)..t, Real.exp (γ * (t - τ))) = (Real.exp (γ * t) - 1) / γ ∧
    (∫ τ in (0 : ℝ)..ω, Real.exp (γ * (ω + t - τ))) =
      Real.exp (γ * t) * ((Real.exp (γ * ω) - 1) / γ) ∧
    Real.exp (γ * t) ≤ max (Real.exp (γ * ω)) 1 :=
  ⟨exp_div_pos hγ hω, integral_exp_sub hγ t, integral_exp_add_sub hγ, exp_mul_le_max ht0 htω⟩

/-! ### 2. Kernel Commutation Splitting and Lemma 2.5 -/

section KernelBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Operator-norm bound for a composition of two continuous linear operators. -/
lemma opNorm_comp2_bound {A₁ A₂ : X →L[ℝ] X} {b₁ b₂ : ℝ}
    (h₁ : ‖A₁‖ ≤ b₁) (h₂ : ‖A₂‖ ≤ b₂) : ‖A₁.comp A₂‖ ≤ b₁ * b₂ :=
  (ContinuousLinearMap.opNorm_comp_le A₁ A₂).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

/-- Operator-norm bound for a five-fold composition of continuous linear operators. -/
lemma opNorm_comp5_bound {A₁ A₂ A₃ A₄ A₅ : X →L[ℝ] X} {b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h₁ : ‖A₁‖ ≤ b₁) (h₂ : ‖A₂‖ ≤ b₂) (h₃ : ‖A₃‖ ≤ b₃) (h₄ : ‖A₄‖ ≤ b₄) (h₅ : ‖A₅‖ ≤ b₅) :
    ‖A₁.comp (A₂.comp (A₃.comp (A₄.comp A₅)))‖ ≤ b₁ * b₂ * b₃ * b₄ * b₅ :=
  (opNorm_comp2_bound h₁ (opNorm_comp2_bound h₂
    (opNorm_comp2_bound h₃ (opNorm_comp2_bound h₄ h₅)))).trans_eq (by ring)

private lemma foldl_impulseProd_comp_comm (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) (T : X →L[ℝ] X)
    (hT : ∀ i : Fin G.numImpulses,
      T.comp ((B i).restrictScalars ℝ) = ((B i).restrictScalars ℝ).comp T) :
    ∀ (l : List (Fin G.numImpulses)) (acc : X →L[ℝ] X),
      acc.comp T = T.comp acc →
      (l.foldl (fun a i ↦ a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ)) acc).comp
        T = T.comp (l.foldl
          (fun a i ↦ a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ)) acc)
  | [], _, hacc => hacc
  | i :: t, acc, hacc => by
    simp only [List.foldl_cons]; refine foldl_impulseProd_comp_comm G B T hT t _ ?_; ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, map_add]
    have h1 : acc (T x) = T (acc x) := DFunLike.congr_fun hacc x
    have h2 : (B i).restrictScalars ℝ (T x) = T ((B i).restrictScalars ℝ x) :=
      (DFunLike.congr_fun (hT i) x).symm
    have h3 : acc (T ((B i).restrictScalars ℝ x)) = T (acc ((B i).restrictScalars ℝ x)) :=
      DFunLike.congr_fun hacc _
    rw [h1, h2, h3]

/-- Under `(A1)`, every ordered impulse subproduct commutes with `S.realOperator s` for `s ≥ 0`. -/
lemma impulseProd_comp_realOperator (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    (P : Fin G.numImpulses → Prop) [DecidablePred P] {s : ℝ} (hs : 0 ≤ s) :
    (impulseProd G B P).comp (S.realOperator s) =
      (S.realOperator s).comp (impulseProd G B P) := by
  refine foldl_impulseProd_comp_comm G B (S.realOperator s) (fun i ↦ hcomm i s hs) _ _ ?_
  rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Under `(A1)`, for `τ < t ≤ ω`, the first branch of `greenKernel` splits into the monodromy
term with semigroup argument `ω - τ` plus the direct propagator `S(t - τ) ∏_{τ < τ_i < t}`. -/
lemma greenKernel_of_lt (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t τ : ℝ} (htω : t ≤ G.omega) (hτt : τ < t) :
    greenKernel G S B Rinv t τ =
      (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
        (Rinv.comp ((S.realOperator (G.omega - τ)).comp
          ((impulseProd G B (fun i ↦ t ≤ G.tau i)).comp
            (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)))))) +
      (S.realOperator (t - τ)).comp
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)) := by
  have hsemi : (S.realOperator (G.omega - t)).comp (S.realOperator (t - τ)) =
      S.realOperator (G.omega - τ) := by
    rw [← S.realOperator_add (G.omega - t) (t - τ) (sub_nonneg.mpr htω) (sub_nonneg.mpr hτt.le)]
    congr 1; ring
  rw [greenKernel_def]; simp only [hτt, ↓reduceIte, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (impulseProd G B (fun i ↦ t ≤ G.tau i)),
    impulseProd_comp_realOperator G S B hcomm _ (sub_nonneg.mpr hτt.le),
    ContinuousLinearMap.comp_assoc (S.realOperator (t - τ)),
    ← ContinuousLinearMap.comp_assoc (S.realOperator (G.omega - t)), hsemi]

/-- Exponential operator-norm upper bound on `greenKernel G S B Rinv t τ` for `τ < t ≤ ω`. -/
lemma norm_greenKernel_le_exp_of_lt (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t τ : ℝ} (ht0 : 0 ≤ t) (htω : t ≤ G.omega) (hτt : τ < t) (hτω : τ ≤ G.omega) :
    ‖greenKernel G S B Rinv t τ‖ ≤
      M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - τ)) +
        M * impulseProdBound G B * Real.exp (γ * (t - τ)) := by
  have hexp : Real.exp (γ * t) * Real.exp (γ * (G.omega - τ)) =
      Real.exp (γ * (G.omega + t - τ)) := by rw [← Real.exp_add]; congr 1; ring
  have ht1 : ‖(S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
      (Rinv.comp ((S.realOperator (G.omega - τ)).comp
        ((impulseProd G B (fun i ↦ t ≤ G.tau i)).comp
          (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t))))))‖ ≤
      M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - τ)) :=
    (opNorm_comp5_bound (hS.bound t ht0)
      (norm_impulseProd_le G B (fun i ↦ G.tau i < t)) (le_refl ‖Rinv‖)
      (hS.bound (G.omega - τ) (sub_nonneg.mpr hτω))
      (norm_impulseProd_comp_le_of_disjoint G B
        (fun i (hi : t ≤ G.tau i ∧ τ < G.tau i ∧ G.tau i < t) ↦ not_lt_of_ge hi.1 hi.2.2))).trans_eq
      (by linear_combination M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * hexp)
  have ht2 : ‖(S.realOperator (t - τ)).comp
      (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t))‖ ≤
      M * impulseProdBound G B * Real.exp (γ * (t - τ)) :=
    (opNorm_comp2_bound (hS.bound (t - τ) (sub_nonneg.mpr hτt.le))
      (norm_impulseProd_le G B (fun i ↦ τ < G.tau i ∧ G.tau i < t))).trans_eq (by ring)
  rw [greenKernel_of_lt G S B Rinv hcomm htω hτt]
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Exponential operator-norm upper bound on `greenKernel G S B Rinv t τ` for `0 ≤ t ≤ τ ≤ ω`. -/
lemma norm_greenKernel_le_exp_of_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {t τ : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτω : τ ≤ G.omega) :
    ‖greenKernel G S B Rinv t τ‖ ≤
      M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - τ)) := by
  rw [greenKernel_def]; simp only [not_lt_of_ge htτ, ↓reduceIte]
  have hexp : Real.exp (γ * t) * Real.exp (γ * (G.omega - τ)) =
      Real.exp (γ * (G.omega + t - τ)) := by rw [← Real.exp_add]; congr 1; ring
  exact (opNorm_comp5_bound (hS.bound t ht0)
    (norm_impulseProd_le G B (fun i ↦ G.tau i < t)) (le_refl ‖Rinv‖)
    (hS.bound (G.omega - τ) (sub_nonneg.mpr hτω))
    (norm_impulseProd_le G B (fun i ↦ τ < G.tau i))).trans_eq
    (by linear_combination M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * hexp)

/-- Nonnegativity of `boundC1` whenever `0 ≤ M`. -/
lemma boundC1_nonneg (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) {M : ℝ} (hM : 0 ≤ M) (γ : ℝ) : 0 ≤ boundC1 G B Rinv d M γ := by
  have hP := impulseProdBound_nonneg G B; rw [boundC1_def]; split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Lemma 2.5 (`main.tex`, lines 366–423)**: bound on the weighted impulse sum
$\sum_{i=1}^m \|H(t, \tau_i)\| \|d_i\| \le C_1$ for all $t \in [0, \omega]$. -/
theorem sum_norm_greenKernel_impulse_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X) (d : Fin G.numImpulses → X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ∑ i : Fin G.numImpulses, ‖greenKernel G S B Rinv t (G.tau i)‖ * ‖d i‖ ≤
      boundC1 G B Rinv d M γ := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP1 := one_le_impulseProdBound G B
  have hP := impulseProdBound_nonneg G B; have hPP : P ≤ P ^ 2 := by nlinarith
  rw [boundC1_def]; split_ifs with hγ
  · let E₂ := max (Real.exp (2 * γ * G.omega)) 1; have hE₂ : 1 ≤ E₂ := le_max_right _ _
    have hfactor : ∀ i : Fin G.numImpulses,
        ‖greenKernel G S B Rinv t (G.tau i)‖ ≤
          M * P ^ 2 * E₂ * (M * ‖Rinv‖ + 1) * Real.exp (γ * (G.omega - G.tau i)) := by
      intro i; have hτω : G.tau i ≤ G.omega := (G.tau_lt_omega i).le
      have hexp1 : Real.exp (γ * (G.omega + t - G.tau i)) ≤
          E₂ * Real.exp (γ * (G.omega - G.tau i)) := by
        rw [show Real.exp (γ * (G.omega + t - G.tau i)) =
            Real.exp (γ * t) * Real.exp (γ * (G.omega - G.tau i)) by
          rw [← Real.exp_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right
          ((Real.exp_le_exp.mpr (by nlinarith [G.omega_pos, ht.2])).trans (le_max_left _ _))
          (Real.exp_nonneg _)
      rcases lt_or_ge (G.tau i) t with hτt | htτ
      · have hexp2 : Real.exp (γ * (t - G.tau i)) ≤ E₂ * Real.exp (γ * (G.omega - G.tau i)) :=
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hγ.le)).trans
            ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hE₂ (Real.exp_nonneg _)))
        exact (norm_greenKernel_le_exp_of_lt G S B Rinv hS hcomm ht.1 ht.2 hτt hτω).trans
          ((by gcongr : M ^ 2 * P ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - G.tau i)) +
              M * P * Real.exp (γ * (t - G.tau i)) ≤
              M ^ 2 * P ^ 2 * ‖Rinv‖ * (E₂ * Real.exp (γ * (G.omega - G.tau i))) +
              M * P ^ 2 * (E₂ * Real.exp (γ * (G.omega - G.tau i)))).trans_eq (by ring))
      · have hle1 : ‖greenKernel G S B Rinv t (G.tau i)‖ ≤
            M ^ 2 * P ^ 2 * ‖Rinv‖ * (E₂ * Real.exp (γ * (G.omega - G.tau i))) :=
          (norm_greenKernel_le_exp_of_le G S B Rinv hS ht.1 htτ hτω).trans (by gcongr)
        have hnonneg : 0 ≤ M * P ^ 2 * E₂ * Real.exp (γ * (G.omega - G.tau i)) := by positivity
        nlinarith
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hfactor i) (norm_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  · push Not at hγ
    have hfactor : ∀ i : Fin G.numImpulses,
        ‖greenKernel G S B Rinv t (G.tau i)‖ ≤ M * P ^ 2 * (M * ‖Rinv‖ + 1) := by
      intro i; have hτω : G.tau i ≤ G.omega := (G.tau_lt_omega i).le
      have hexp1 : Real.exp (γ * (G.omega + t - G.tau i)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ (by linarith [ht.1]))
      rcases lt_or_ge (G.tau i) t with hτt | htτ
      · have hexp2 : Real.exp (γ * (t - G.tau i)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ (sub_nonneg.mpr hτt.le))
        exact (norm_greenKernel_le_exp_of_lt G S B Rinv hS hcomm ht.1 ht.2 hτt hτω).trans
          ((by gcongr : M ^ 2 * P ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - G.tau i)) +
              M * P * Real.exp (γ * (t - G.tau i)) ≤
              M ^ 2 * P ^ 2 * ‖Rinv‖ * 1 + M * P ^ 2 * 1).trans_eq (by ring))
      · have hle1 : ‖greenKernel G S B Rinv t (G.tau i)‖ ≤ M ^ 2 * P ^ 2 * ‖Rinv‖ * 1 :=
          (norm_greenKernel_le_exp_of_le G S B Rinv hS ht.1 htτ hτω).trans (by gcongr)
        have hnonneg : 0 ≤ M * P ^ 2 := by positivity
        nlinarith
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hfactor i) (norm_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum]

/-- Apply-form corollary of Lemma 2.5:
$\sum_{i=1}^m \|H(t, \tau_i) d_i\| \le C_1$ for all $t \in [0, \omega]$. -/
theorem sum_norm_greenKernel_apply_impulse_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X) (d : Fin G.numImpulses → X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ∑ i : Fin G.numImpulses, ‖greenKernel G S B Rinv t (G.tau i) (d i)‖ ≤
      boundC1 G B Rinv d M γ :=
  (Finset.sum_le_sum fun _ _ ↦ ContinuousLinearMap.le_opNorm _ _).trans
    (sum_norm_greenKernel_impulse_le G S B Rinv d hS hcomm ht)

/-! ### 3. Lemma 2.6 -/

private lemma norm_greenKernelComm_le_exp_of_lt (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M) {t τ : ℝ} (hτt : τ < t) :
    ‖greenKernelComm G S B ρ Rinv t τ‖ ≤
      M * ‖Rinv‖ * impulseProdBound G B * ‖(ρ : X →L[ℂ] X)‖ * Real.exp (γ * (t - τ)) := by
  rw [greenKernelComm_def]; simp only [hτt, ↓reduceIte]
  have h1 := hS.bound (t - τ) (sub_nonneg.mpr hτt.le)
  have h2 := norm_impulseProd_le G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)
  refine (opNorm_comp2_bound (le_refl ‖(ρ : X →L[ℂ] X).restrictScalars ℝ‖)
    (opNorm_comp2_bound (le_refl ‖Rinv‖) (opNorm_comp2_bound h1 h2))).trans_eq ?_
  rw [ContinuousLinearMap.norm_restrictScalars (ρ : X →L[ℂ] X)]; ring

private lemma norm_greenKernelComm_le_exp_of_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {t τ : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτω : τ ≤ G.omega) :
    ‖greenKernelComm G S B ρ Rinv t τ‖ ≤
      M * ‖Rinv‖ * impulseProdBound G B * Real.exp (γ * (t + G.omega - τ)) := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  have hP := impulseProdBound_nonneg G B
  rw [greenKernelComm_def]; simp only [not_lt_of_ge htτ, ↓reduceIte]
  have h1 := hS.bound (t + G.omega - τ) (by linarith)
  have h2 := norm_impulseProd_comp_le_of_disjoint G B
    (fun i (hi : G.tau i < t ∧ τ < G.tau i) ↦ lt_irrefl _ (hi.1.trans (htτ.trans_lt hi.2)))
  have hmul : ‖S.realOperator (t + G.omega - τ)‖ *
      (‖(impulseProd G B (fun i ↦ G.tau i < t)).comp
        (impulseProd G B (fun i ↦ τ < G.tau i))‖ * ‖Rinv‖) ≤
      (M * Real.exp (γ * (t + G.omega - τ))) * (impulseProdBound G B * ‖Rinv‖) := by gcongr
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))).trans (hmul.trans_eq (by ring))
  rw [← ContinuousLinearMap.comp_assoc (impulseProd G B (fun i ↦ G.tau i < t))]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Nonnegativity of `boundC1'` whenever `0 ≤ M`. -/
lemma boundC1'_nonneg (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X)
    (Rinv : X →L[ℝ] X) (d : Fin G.numImpulses → X) {M : ℝ} (hM : 0 ≤ M) (γ : ℝ) :
    0 ≤ boundC1' G B ρ Rinv d M γ := by
  have hP := impulseProdBound_nonneg G B; rw [boundC1'_def]; split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Lemma 2.6 (`main.tex`, lines 426–472)**: sharper impulse-sum bound
$\sum_{i=1}^m \|H(t, \tau_i)\| \|d_i\| \le C'_1$ for the commuting-resolvent Green's kernel. -/
theorem sum_norm_greenKernelComm_impulse_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ∑ i : Fin G.numImpulses, ‖greenKernelComm G S B ρ Rinv t (G.tau i)‖ * ‖d i‖ ≤
      boundC1' G B ρ Rinv d M γ := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  rw [boundC1'_def]
  split_ifs with hγ
  · let Eρ := max ‖(ρ : X →L[ℂ] X)‖ (Real.exp (γ * G.omega))
    have hfactor : ∀ i : Fin G.numImpulses,
        ‖greenKernelComm G S B ρ Rinv t (G.tau i)‖ ≤
          M * ‖Rinv‖ * P * Eρ * Real.exp (γ * (G.omega - G.tau i)) := by
      intro i; have hτω : G.tau i ≤ G.omega := (G.tau_lt_omega i).le
      rcases lt_or_ge (G.tau i) t with hτt | htτ
      · have hexp : Real.exp (γ * (t - G.tau i)) ≤ Real.exp (γ * (G.omega - G.tau i)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hγ.le)
        have : ‖(ρ : X →L[ℂ] X)‖ ≤ Eρ := le_max_left _ _
        exact (norm_greenKernelComm_le_exp_of_lt G S B ρ Rinv hS hτt).trans (by gcongr)
      · have hexp : Real.exp (γ * (t + G.omega - G.tau i)) ≤
            Eρ * Real.exp (γ * (G.omega - G.tau i)) := by
          rw [show Real.exp (γ * (t + G.omega - G.tau i)) =
              Real.exp (γ * t) * Real.exp (γ * (G.omega - G.tau i)) by
            rw [← Real.exp_add]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ.le)).trans
              (le_max_right _ _)) (Real.exp_nonneg _)
        exact (norm_greenKernelComm_le_exp_of_le G S B ρ Rinv hS ht.1 htτ hτω).trans ((by gcongr :
          M * ‖Rinv‖ * P * Real.exp (γ * (t + G.omega - G.tau i)) ≤
            M * ‖Rinv‖ * P * (Eρ * Real.exp (γ * (G.omega - G.tau i)))).trans_eq (by ring))
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hfactor i) (norm_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  · push Not at hγ; let Eρ := max ‖(ρ : X →L[ℂ] X)‖ 1
    have hfactor : ∀ i : Fin G.numImpulses,
        ‖greenKernelComm G S B ρ Rinv t (G.tau i)‖ ≤ M * ‖Rinv‖ * P * Eρ := by
      intro i; have hτω : G.tau i ≤ G.omega := (G.tau_lt_omega i).le
      rcases lt_or_ge (G.tau i) t with hτt | htτ
      · have hexp : Real.exp (γ * (t - G.tau i)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ (sub_nonneg.mpr hτt.le))
        have : ‖(ρ : X →L[ℂ] X)‖ ≤ Eρ := le_max_left _ _
        exact (norm_greenKernelComm_le_exp_of_lt G S B ρ Rinv hS hτt).trans ((by gcongr :
          M * ‖Rinv‖ * P * ‖(ρ : X →L[ℂ] X)‖ * Real.exp (γ * (t - G.tau i)) ≤
            M * ‖Rinv‖ * P * Eρ * 1).trans_eq (mul_one _))
      · have hexp : Real.exp (γ * (t + G.omega - G.tau i)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ (by linarith [ht.1]))
        exact (norm_greenKernelComm_le_exp_of_le G S B ρ Rinv hS ht.1 htτ hτω).trans
          (mul_le_mul_of_nonneg_left (hexp.trans (le_max_right _ _)) (by positivity))
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hfactor i) (norm_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum]

/-- Apply-form corollary of Lemma 2.6:
$\sum_{i=1}^m \|H(t, \tau_i) d_i\| \le C'_1$ for the commuting-resolvent Green's kernel. -/
theorem sum_norm_greenKernelComm_apply_impulse_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ∑ i : Fin G.numImpulses, ‖greenKernelComm G S B ρ Rinv t (G.tau i) (d i)‖ ≤
      boundC1' G B ρ Rinv d M γ :=
  (Finset.sum_le_sum fun _ _ ↦ ContinuousLinearMap.le_opNorm _ _).trans
    (sum_norm_greenKernelComm_impulse_le G S B ρ Rinv d hS ht)

/-! ### 4. Operator-Norm Measurability, Integrability, and Lemmas 2.7–2.8 -/

/-- The operator norm `τ ↦ ‖A τ‖` of a strongly continuous family `A : ℝ → (X →L[ℝ] X)` is
lower semicontinuous, hence Borel measurable. -/
lemma measurable_opNorm_of_strongContinuous {A : ℝ → (X →L[ℝ] X)}
    (hA : ∀ x : X, Continuous (fun τ ↦ A τ x)) :
    Measurable (fun τ ↦ ‖A τ‖) := by
  refine LowerSemicontinuous.measurable fun τ₀ a ha ↦ ?_
  by_cases ha0 : a < 0
  · exact Filter.Eventually.of_forall fun τ ↦ ha0.trans_le (norm_nonneg _)
  · push Not at ha0
    have hnot : ¬ (‖A τ₀‖ ≤ a) := not_le_of_gt ha
    have hex : ∃ x : X, a * ‖x‖ < ‖A τ₀ x‖ := by
      by_contra hall
      push Not at hall
      exact hnot (ContinuousLinearMap.opNorm_le_bound (A τ₀) ha0 hall)
    obtain ⟨x, hx⟩ := hex
    have hx_pos : 0 < ‖x‖ := by
      by_contra hx0
      push Not at hx0
      have hx_eq : x = 0 := norm_le_zero_iff.mp hx0
      subst hx_eq
      simp at hx
    have hopen : IsOpen {τ : ℝ | a * ‖x‖ < ‖A τ x‖} :=
      isOpen_lt continuous_const (hA x).norm
    filter_upwards [hopen.mem_nhds hx] with τ hτ
    have hmul : a * ‖x‖ < ‖A τ‖ * ‖x‖ := hτ.trans_le (ContinuousLinearMap.le_opNorm (A τ) x)
    exact lt_of_mul_lt_mul_right hmul hx_pos.le

private lemma measurable_of_finite_cover {ι : Type*} [Countable ι] {f : ℝ → ℝ}
    {E : ι → Set ℝ} (hE_meas : ∀ a, MeasurableSet (E a))
    (hE_cover : ∀ τ : ℝ, ∃ a, τ ∈ E a)
    {g : ι → ℝ → ℝ} (hg_meas : ∀ a, Measurable (g a))
    (hfg : ∀ a τ, τ ∈ E a → f τ = g a τ) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ a : ι, E a ∩ (g a) ⁻¹' s := by
    ext τ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := hE_cover τ
      exact ⟨a, ha, by rwa [← hfg a τ ha]⟩
    · rintro ⟨a, ha, h⟩
      rwa [hfg a τ ha]
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (hE_meas a).inter (hg_meas a hs)

private lemma kernelPartition_measurable (G : ImpulsiveGrid) (t : ℝ)
    (p : Bool × Finset (Fin G.numImpulses)) :
    MeasurableSet ((if p.1 then Iio t else Ici t) ∩
      ⋂ i : Fin G.numImpulses, if i ∈ p.2 then Iio (G.tau i) else Ici (G.tau i)) := by
  rcases p with ⟨b, s⟩
  refine MeasurableSet.inter ?_ ?_
  · cases b
    · exact measurableSet_Ici
    · exact measurableSet_Iio
  · exact MeasurableSet.iInter fun i ↦ by
      split_ifs <;> [exact measurableSet_Iio; exact measurableSet_Ici]

private lemma kernelPartition_cover (G : ImpulsiveGrid) (t τ : ℝ) :
    ∃ p : Bool × Finset (Fin G.numImpulses),
      τ ∈ (if p.1 then Iio t else Ici t) ∩
        ⋂ i : Fin G.numImpulses, if i ∈ p.2 then Iio (G.tau i) else Ici (G.tau i) := by
  refine ⟨(decide (τ < t), Finset.univ.filter fun i ↦ τ < G.tau i), ?_, ?_⟩
  · by_cases h : τ < t
    · simp [h]
    · simp [h, not_lt.mp h]
  · rw [mem_iInter]
    intro i
    by_cases h : τ < G.tau i
    · simp [h]
    · simp [h, not_lt.mp h]

private lemma kernelPartition_mem_tau_iff (G : ImpulsiveGrid) {t τ : ℝ}
    {p : Bool × Finset (Fin G.numImpulses)}
    (hτ : τ ∈ (if p.1 then Iio t else Ici t) ∩
      ⋂ i : Fin G.numImpulses, if i ∈ p.2 then Iio (G.tau i) else Ici (G.tau i))
    (i : Fin G.numImpulses) : τ < G.tau i ↔ i ∈ p.2 := by
  have hi := mem_iInter.mp hτ.2 i
  by_cases hs : i ∈ p.2
  · simp only [hs, ↓reduceIte, mem_Iio] at hi
    exact ⟨fun _ ↦ hs, fun _ ↦ hi⟩
  · simp only [hs, ↓reduceIte, mem_Ici] at hi
    exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge hi), fun hmem ↦ absurd hmem hs⟩

/-- Uniform pointwise operator-norm bound on `greenKernel G S B Rinv t τ` for `t, τ ∈ [0, ω]`. -/
theorem norm_greenKernel_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t τ : ℝ} (ht : t ∈ Icc 0 G.omega) (hτ : τ ∈ Icc 0 G.omega) :
    ‖greenKernel G S B Rinv t τ‖ ≤
      (M * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * max (Real.exp (γ * G.omega)) 1 +
        impulseProdBound G B) * M * max (Real.exp (γ * G.omega)) 1 := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  let E := max (Real.exp (γ * G.omega)) 1
  have hE1 : 1 ≤ E := le_max_right _ _; have hE : 0 ≤ E := by positivity
  rcases lt_or_ge τ t with hτt | htτ
  · have hexp2 : Real.exp (γ * (t - τ)) ≤ E :=
      exp_mul_le_max (sub_nonneg.mpr hτt.le) (by linarith [hτ.1, ht.2])
    have hexp1 : Real.exp (γ * (G.omega + t - τ)) ≤ E * E := by
      rw [show Real.exp (γ * (G.omega + t - τ)) =
          Real.exp (γ * G.omega) * Real.exp (γ * (t - τ)) by rw [← Real.exp_add]; congr 1; ring]
      exact mul_le_mul (le_max_left _ _) hexp2 (Real.exp_nonneg _) hE
    exact (norm_greenKernel_le_exp_of_lt G S B Rinv hS hcomm ht.1 ht.2 hτt hτ.2).trans ((by gcongr :
      M ^ 2 * P ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - τ)) + M * P * Real.exp (γ * (t - τ)) ≤
        M ^ 2 * P ^ 2 * ‖Rinv‖ * (E * E) + M * P * E).trans_eq (by ring))
  · have hexp1 : Real.exp (γ * (G.omega + t - τ)) ≤ E * E :=
      (exp_mul_le_max (by linarith [ht.1, hτ.2]) (by linarith [htτ])).trans
        ((mul_one E).symm.trans_le (mul_le_mul_of_nonneg_left hE1 hE))
    have hle1 : ‖greenKernel G S B Rinv t τ‖ ≤ M ^ 2 * P ^ 2 * ‖Rinv‖ * (E * E) :=
      (norm_greenKernel_le_exp_of_le G S B Rinv hS ht.1 htτ hτ.2).trans (by gcongr)
    have hnonneg : 0 ≤ P * M * E := by positivity
    nlinarith

/-- Interval integrability of `τ ↦ ‖greenKernel G S B Rinv t τ‖` on `[0, G.omega]`. -/
theorem intervalIntegrable_norm_greenKernel (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    IntervalIntegrable (fun τ ↦ ‖greenKernel G S B Rinv t τ‖) volume 0 G.omega := by
  let L₁ : X →L[ℝ] X :=
    (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
      (Rinv.comp ((S.realOperator (G.omega - t)).comp
        (impulseProd G B (fun i ↦ t ≤ G.tau i))))) + ContinuousLinearMap.id ℝ X
  let L₂ : X →L[ℝ] X :=
    (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp Rinv)
  let A : Bool × Finset (Fin G.numImpulses) → ℝ → (X →L[ℝ] X) := fun p τ ↦
    if p.1 then
      L₁.comp ((S.realOperator (t - τ)).comp
        (impulseProd G B (fun i ↦ i ∈ p.2 ∧ G.tau i < t)))
    else
      L₂.comp ((S.realOperator (G.omega - τ)).comp
        (impulseProd G B (fun i ↦ i ∈ p.2)))
  have hmeas : Measurable (fun τ ↦ ‖greenKernel G S B Rinv t τ‖) := by
    refine measurable_of_finite_cover (kernelPartition_measurable G t) (kernelPartition_cover G t)
      (g := fun p τ ↦ ‖A p τ‖) (fun p ↦ measurable_opNorm_of_strongContinuous fun x ↦ ?_) ?_
    · rcases p with ⟨b, s⟩
      cases b
      · simp only [A, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.comp_apply]
        exact L₂.continuous.comp
          ((hS.continuous_realOperator_apply _).comp (continuous_const.sub continuous_id))
      · simp only [A, ↓reduceIte, ContinuousLinearMap.comp_apply]
        exact L₁.continuous.comp
          ((hS.continuous_realOperator_apply _).comp (continuous_const.sub continuous_id))
    · rintro ⟨b, s⟩ τ hτ
      have htau : ∀ i, τ < G.tau i ↔ i ∈ s := kernelPartition_mem_tau_iff G hτ
      have hp_eq : (fun i ↦ τ < G.tau i) = (fun i ↦ i ∈ s) :=
        funext fun i ↦ propext (htau i)
      have hp_and : (fun i ↦ τ < G.tau i ∧ G.tau i < t) = (fun i ↦ i ∈ s ∧ G.tau i < t) :=
        funext fun i ↦ propext (and_congr_left fun _ ↦ htau i)
      cases b
      · have hge : t ≤ τ := by simpa using hτ.1
        rw [greenKernel_def]
        simp only [not_lt_of_ge hge, ↓reduceIte, A, Bool.false_eq_true, L₂, hp_eq,
          ContinuousLinearMap.comp_assoc]
      · have hlt : τ < t := by simpa using hτ.1
        rw [greenKernel_def]
        simp only [hlt, ↓reduceIte, A, L₁, hp_and]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le G.omega_pos.le]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := (M * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * max (Real.exp (γ * G.omega)) 1 +
      impulseProdBound G B) * M * max (Real.exp (γ * G.omega)) 1)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_greenKernel_le G S B Rinv hS hcomm ht (Ioc_subset_Icc_self hτ)

/-- Interval integrability of `τ ↦ ‖greenKernelComm G S B ρ Rinv t τ‖` on `[0, G.omega]`. -/
theorem intervalIntegrable_norm_greenKernelComm (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    IntervalIntegrable (fun τ ↦ ‖greenKernelComm G S B ρ Rinv t τ‖) volume 0 G.omega := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  let Eρ := max ‖(ρ : X →L[ℂ] X)‖ 1
  let E := max (Real.exp (γ * G.omega)) 1
  let A : Bool × Finset (Fin G.numImpulses) → ℝ → (X →L[ℝ] X) := fun p τ ↦
    if p.1 then
      (ρ.toContinuousLinearMap.restrictScalars ℝ).comp
        (Rinv.comp ((S.realOperator (t - τ)).comp
          (impulseProd G B (fun i ↦ i ∈ p.2 ∧ G.tau i < t))))
    else
      (S.realOperator (t + G.omega - τ)).comp
        ((impulseProd G B (fun i ↦ G.tau i < t)).comp
          ((impulseProd G B (fun i ↦ i ∈ p.2)).comp Rinv))
  have hmeas : Measurable (fun τ ↦ ‖greenKernelComm G S B ρ Rinv t τ‖) := by
    refine measurable_of_finite_cover (kernelPartition_measurable G t) (kernelPartition_cover G t)
      (g := fun p τ ↦ ‖A p τ‖) (fun p ↦ measurable_opNorm_of_strongContinuous fun x ↦ ?_) ?_
    · rcases p with ⟨b, s⟩
      cases b
      · simp only [A, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.comp_apply]
        exact (hS.continuous_realOperator_apply _).comp (continuous_const.sub continuous_id)
      · simp only [A, ↓reduceIte, ContinuousLinearMap.comp_apply]
        exact (ρ.toContinuousLinearMap.restrictScalars ℝ).continuous.comp
          (Rinv.continuous.comp
            ((hS.continuous_realOperator_apply _).comp (continuous_const.sub continuous_id)))
    · rintro ⟨b, s⟩ τ hτ
      have htau : ∀ i, τ < G.tau i ↔ i ∈ s := kernelPartition_mem_tau_iff G hτ
      have hp_eq : (fun i ↦ τ < G.tau i) = (fun i ↦ i ∈ s) :=
        funext fun i ↦ propext (htau i)
      have hp_and : (fun i ↦ τ < G.tau i ∧ G.tau i < t) = (fun i ↦ i ∈ s ∧ G.tau i < t) :=
        funext fun i ↦ propext (and_congr_left fun _ ↦ htau i)
      cases b
      · have hge : t ≤ τ := by simpa using hτ.1
        rw [greenKernelComm_def]
        simp only [not_lt_of_ge hge, ↓reduceIte, A, Bool.false_eq_true, hp_eq]
      · have hlt : τ < t := by simpa using hτ.1
        rw [greenKernelComm_def]
        simp only [hlt, ↓reduceIte, A, hp_and]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le G.omega_pos.le]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := M * ‖Rinv‖ * P * Eρ * E)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτ_icc := Ioc_subset_Icc_self hτ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  rcases lt_or_ge τ t with hτt | htτ
  · have hexp : Real.exp (γ * (t - τ)) ≤ E :=
      exp_mul_le_max (sub_nonneg.mpr hτt.le) (by linarith [hτ_icc.1, ht.2])
    have hρ : ‖(ρ : X →L[ℂ] X)‖ ≤ Eρ := le_max_left _ _
    exact (norm_greenKernelComm_le_exp_of_lt G S B ρ Rinv hS hτt).trans (by gcongr)
  · have hexp : Real.exp (γ * (t + G.omega - τ)) ≤ E :=
      exp_mul_le_max (by linarith [ht.1, hτ_icc.2]) (by linarith [htτ])
    have h1 : (1 : ℝ) ≤ Eρ := le_max_right _ _
    have hle := norm_greenKernelComm_le_exp_of_le G S B ρ Rinv hS ht.1 htτ hτ_icc.2
    have hstep : M * ‖Rinv‖ * P * Real.exp (γ * (t + G.omega - τ)) ≤
        M * ‖Rinv‖ * P * 1 * E := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    exact hle.trans (hstep.trans (by gcongr))

/-- Nonnegativity of `boundC2` whenever `0 ≤ M`. -/
lemma boundC2_nonneg (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M : ℝ} (hM : 0 ≤ M) (γ : ℝ) : 0 ≤ boundC2 G B Rinv M γ := by
  have hP := impulseProdBound_nonneg G B; rw [boundC2_def]; split_ifs with hγ
  · have := (exp_div_pos hγ G.omega_pos).le; positivity
  · have := G.omega_pos.le; positivity

/-- Piecewise upper bound on the interval integral of an integrable function `f` on `[a, b]`
split at `c ∈ [a, b]`. -/
lemma integral_le_piecewise_of_nonneg {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f g₁ g₂ : ℝ → ℝ} (hf_int : IntervalIntegrable f volume a b)
    (hle₁ : ∀ x ∈ Ico a c, f x ≤ g₁ x) (hle₂ : ∀ x ∈ Icc c b, f x ≤ g₂ x)
    (hg₁ : IntervalIntegrable g₁ volume a c) (hg₂ : IntervalIntegrable g₂ volume c b) :
    (∫ x in a..b, f x) ≤ (∫ x in a..c, g₁ x) + ∫ x in c..b, g₂ x := by
  let g : ℝ → ℝ := fun x ↦ if x < c then g₁ x else g₂ x
  have hae_ac : ∀ᵐ x ∂volume, x ∈ uIoc a c → g x = g₁ x := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with x hxc hx
    rw [uIoc_of_le hac] at hx; simp [g, lt_of_le_of_ne hx.2 hxc]
  have hae_cb : ∀ᵐ x ∂volume, x ∈ uIoc c b → g x = g₂ x := by
    filter_upwards with x hx; rw [uIoc_of_le hcb] at hx; simp [g, not_lt_of_gt hx.1]
  have hg_ac : IntervalIntegrable g volume a c := hg₁.congr_ae (by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ac] with x hx h using (hx h).symm)
  have hg_cb : IntervalIntegrable g volume c b := hg₂.congr_ae (by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_cb] with x hx h using (hx h).symm)
  have hle : ∀ x ∈ Icc a b, f x ≤ g x := fun x hx ↦ by
    by_cases hxc : x < c
    · simp only [g, hxc, ↓reduceIte]; exact hle₁ x ⟨hx.1, hxc⟩
    · simp only [g, hxc, ↓reduceIte]; exact hle₂ x ⟨not_lt.mp hxc, hx.2⟩
  calc (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
        intervalIntegral.integral_mono_on (hac.trans hcb) hf_int (hg_ac.trans hg_cb) hle
    _ = (∫ x in a..c, g x) + ∫ x in c..b, g x :=
        (intervalIntegral.integral_add_adjacent_intervals hg_ac hg_cb).symm
    _ = (∫ x in a..c, g₁ x) + ∫ x in c..b, g₂ x := by
        rw [intervalIntegral.integral_congr_ae hae_ac, intervalIntegral.integral_congr_ae hae_cb]

/-- Evaluation and upper bound for the combined exponential majorant integrals yielding
`boundC2`. -/
lemma integral_exp_kernel_combo_le (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ t : ℝ} (hM : 0 ≤ M) (ht : t ∈ Icc 0 G.omega) :
    (∫ τ in (0 : ℝ)..t,
        M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - τ)) +
          M * impulseProdBound G B * Real.exp (γ * (t - τ))) +
      (∫ τ in t..G.omega,
        M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * Real.exp (γ * (G.omega + t - τ))) ≤
      boundC2 G B Rinv M γ := by
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  let c₁ := M ^ 2 * P ^ 2 * ‖Rinv‖; let c₂ := M * P
  have he₃ := intervalIntegrable_exp_const_sub γ (G.omega + t) 0 G.omega
  have hsub₁ : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) G.omega := by
    rw [uIcc_of_le ht.1, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_right ht.2
  have hsub₂ : uIcc t G.omega ⊆ uIcc (0 : ℝ) G.omega := by
    rw [uIcc_of_le ht.2, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_left ht.1
  rw [intervalIntegral.integral_add
        ((intervalIntegrable_exp_const_sub γ (G.omega + t) 0 t).const_mul c₁)
        ((intervalIntegrable_exp_const_sub γ t 0 t).const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (he₃.mono_set hsub₁) (he₃.mono_set hsub₂)
  rw [show c₁ * (∫ x in (0 : ℝ)..t, Real.exp (γ * (G.omega + t - x))) +
        c₂ * (∫ x in (0 : ℝ)..t, Real.exp (γ * (t - x))) +
        c₁ * (∫ x in t..G.omega, Real.exp (γ * (G.omega + t - x))) =
      c₁ * (∫ τ in (0 : ℝ)..G.omega, Real.exp (γ * (G.omega + t - τ))) +
        c₂ * (∫ τ in (0 : ℝ)..t, Real.exp (γ * (t - τ))) by rw [← hadj]; ring]
  rw [boundC2_def]; split_ifs with hγ
  · have hpos := (exp_div_pos hγ G.omega_pos).le
    have hint1 : (∫ τ in (0 : ℝ)..G.omega, Real.exp (γ * (G.omega + t - τ))) ≤
        max (Real.exp (γ * G.omega)) 1 * ((Real.exp (γ * G.omega) - 1) / γ) := by
      rw [integral_exp_add_sub hγ]; exact mul_le_mul_of_nonneg_right (exp_mul_le_max ht.1 ht.2) hpos
    have hint2 : (∫ τ in (0 : ℝ)..t, Real.exp (γ * (t - τ))) ≤
        (Real.exp (γ * G.omega) - 1) / γ := by
      rw [integral_exp_sub hγ]; exact exp_div_mono hγ ht.2
    exact (by gcongr : c₁ * (∫ τ in (0 : ℝ)..G.omega, Real.exp (γ * (G.omega + t - τ))) +
        c₂ * (∫ τ in (0 : ℝ)..t, Real.exp (γ * (t - τ))) ≤
        c₁ * (max (Real.exp (γ * G.omega)) 1 * ((Real.exp (γ * G.omega) - 1) / γ)) +
        c₂ * ((Real.exp (γ * G.omega) - 1) / γ)).trans_eq (by dsimp [c₁, c₂]; ring)
  · push Not at hγ; subst hγ; have htω := ht.2
    simp only [zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    exact (by gcongr : c₁ * G.omega + c₂ * t ≤ c₁ * G.omega + c₂ * G.omega).trans_eq
      (by dsimp [c₁, c₂]; ring)

/-- **Lemma 2.7 (`main.tex`, lines 476–524)**: $L^1$ bound on Green's kernel
$\int_0^\omega \|H(t, \tau)\|\, d\tau \le C_2$ for all $t \in [0, \omega]$. -/
theorem integral_norm_greenKernel_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    (∫ τ in (0 : ℝ)..G.omega, ‖greenKernel G S B Rinv t τ‖) ≤ boundC2 G B Rinv M γ := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; let c₁ := M ^ 2 * P ^ 2 * ‖Rinv‖; let c₂ := M * P
  exact (integral_le_piecewise_of_nonneg ht.1 ht.2
    (intervalIntegrable_norm_greenKernel G S B Rinv hS hcomm ht)
    (fun τ hτ ↦ norm_greenKernel_le_exp_of_lt G S B Rinv hS hcomm ht.1 ht.2 hτ.2
      (hτ.2.le.trans ht.2))
    (fun τ hτ ↦ norm_greenKernel_le_exp_of_le G S B Rinv hS ht.1 hτ.1 hτ.2)
    (((intervalIntegrable_exp_const_sub γ (G.omega + t) 0 t).const_mul c₁).add
      ((intervalIntegrable_exp_const_sub γ t 0 t).const_mul c₂))
    ((intervalIntegrable_exp_const_sub γ (G.omega + t) t G.omega).const_mul c₁)).trans
    (integral_exp_kernel_combo_le G B Rinv hM ht)

/-- Nonnegativity of `boundC2'` whenever `0 ≤ M`. -/
lemma boundC2'_nonneg (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X)
    (Rinv : X →L[ℝ] X) {M : ℝ} (hM : 0 ≤ M) (γ : ℝ) : 0 ≤ boundC2' G B ρ Rinv M γ := by
  have hP := impulseProdBound_nonneg G B; rw [boundC2'_def]; split_ifs with hγ
  · have := (exp_div_pos hγ G.omega_pos).le; positivity
  · have := G.omega_pos.le; positivity

/-- **Lemma 2.8 (`main.tex`, lines 527–573)**: sharper $L^1$ bound
$\int_0^\omega \|H(t, \tau)\|\, d\tau \le C'_2$ for the commuting-resolvent Green's kernel. -/
theorem integral_norm_greenKernelComm_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    (∫ τ in (0 : ℝ)..G.omega, ‖greenKernelComm G S B ρ Rinv t τ‖) ≤ boundC2' G B ρ Rinv M γ := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  let Eρ := max ‖(ρ : X →L[ℂ] X)‖ 1; let c := M * ‖Rinv‖ * P * Eρ; have hc : 0 ≤ c := by positivity
  have hsplit := integral_le_piecewise_of_nonneg ht.1 ht.2
    (intervalIntegrable_norm_greenKernelComm G S B ρ Rinv hS ht)
    (fun τ hτ ↦ (norm_greenKernelComm_le_exp_of_lt G S B ρ Rinv hS hτ.2).trans (by
      have : ‖(ρ : X →L[ℂ] X)‖ ≤ Eρ := le_max_left _ _; dsimp [c]; gcongr))
    (fun τ hτ ↦ (norm_greenKernelComm_le_exp_of_le G S B ρ Rinv hS ht.1 hτ.1 hτ.2).trans
      (mul_le_mul_of_nonneg_right
        ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
        (Real.exp_nonneg _)))
    ((intervalIntegrable_exp_const_sub γ t 0 t).const_mul c)
    ((intervalIntegrable_exp_const_sub γ (t + G.omega) t G.omega).const_mul c)
  rw [boundC2'_def]; split_ifs with hγ
  · refine hsplit.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_sub hγ t, integral_exp_add_sub_Ioc hγ]; ring
  · push Not at hγ; subst hγ; refine hsplit.trans_eq ?_
    simp only [zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]; ring

end KernelBounds

end Papers.arxiv_2203_05110

end
