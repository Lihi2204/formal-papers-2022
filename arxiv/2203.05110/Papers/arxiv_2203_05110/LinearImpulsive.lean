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
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Linear Impulsive Evolution and Periodicity Criteria

This module formalizes ordered impulse product algebra, semigroup–periodicity commutation, and
Lemmas 2.1–2.2 of Fečkan, Kostić, and Velinov on $(\omega, \rho)$-periodic linear impulsive
evolution equations on a complex Banach space $X$:
- Ordered impulse product algebra (`impulseProd_eq_id_of_forall_not`, `impulseProd_split_at_tau`,
  `impulseProd_split_of_not_tau`, `commute_impulseProd`).
- Lemma 2.1 (`isOmegaRhoPeriodic_ode_iff_endpoint`): $(\omega, \rho)$-periodicity of classical
  solutions to the non-impulsive integro-differential equation via Grönwall uniqueness.
- Semigroup–generator commutation (`commutesSemigroupRho_iff_generator_comm`): equivalence between
  `CommutesSemigroupRho S ρ` and generator commutation with `ρ`.
- Lemma 2.2 (`isOmegaRhoPeriodic_homLinear_iff_endpoint`,
  `isOmegaRhoPeriodic_homLinear_iff_algebraic`, `exists_omegaRhoPeriodic_homLinear_iff`):
  periodicity criterion for the homogeneous linear impulsive equation on $[0, \infty)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2203_05110
open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal
open ContinuousLinearMap (comp_assoc id_comp comp_id comp_apply id_apply add_comp comp_add
  sub_comp comp_sub)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ### 1. Ordered Impulse Product Algebra -/

private lemma foldl_comp_init {ι : Type*} (step : ι → X →L[ℝ] X) (init : X →L[ℝ] X) (L : List ι) :
    L.foldl (fun acc i ↦ acc.comp (step i)) init = init.comp (foldOps step L) := by
  induction L generalizing init with
  | nil => simp [foldOps_def]
  | cons x xs ih =>
    simp only [foldOps_def, List.foldl_cons, id_comp]
    rw [ih (init.comp (step x)), ih (step x), comp_assoc]
private lemma foldOps_append {ι : Type*} (step : ι → X →L[ℝ] X) (L₁ L₂ : List ι) :
    foldOps step (L₁ ++ L₂) = (foldOps step L₁).comp (foldOps step L₂) := by
  simp only [foldOps_def, List.foldl_append]; exact foldl_comp_init step _ L₂
private lemma filter_append_of_gt {α : Type*} [LinearOrder α] (p₁ p₂ p : α → Bool)
    (hor : ∀ i, p i = (p₁ i || p₂ i)) (hord : ∀ i j, p₁ i = true → p₂ j = true → i < j) :
    ∀ L : List α, L.Pairwise (· > ·) → L.filter p = L.filter p₂ ++ L.filter p₁
  | [], _ => rfl
  | x :: xs, hL => by
    rcases List.pairwise_cons.mp hL with ⟨hx, hxs⟩
    have ih := filter_append_of_gt p₁ p₂ p hor hord xs hxs
    cases hp2 : p₂ x
    · cases hp1 : p₁ x
      · simp [hor x, hp1, hp2, ih]
      · have hnil : xs.filter p₂ = [] := List.filter_eq_nil_iff.mpr fun y hy hp2y ↦
          absurd (hord x y hp1 hp2y) (lt_asymm (hx y hy))
        simp [hor x, hp1, hp2, ih, hnil]
    · have hp1 : p₁ x = false := by
        cases h : p₁ x with | false => rfl | true => exact absurd (hord x x h hp2) (lt_irrefl x)
      simp [hor x, hp2, hp1, ih]

private def impulseStep {n : ℕ} (B : Fin n → X →L[ℂ] X) (i : Fin n) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ
lemma impulseProd_congr (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    {P Q : Fin G.numImpulses → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i, P i ↔ Q i) :
    impulseProd G B P = impulseProd G B Q := by
  rw [impulseProd_def G B P, impulseProd_def G B Q]
  congr 1; exact List.filter_congr fun i _ ↦ by simp [hPQ i]
lemma impulseProd_eq_id_of_forall_not (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    {P : Fin G.numImpulses → Prop} [DecidablePred P] (hP : ∀ i, ¬ P i) :
    impulseProd G B P = ContinuousLinearMap.id ℝ X := by
  rw [impulseProd_def G B P, List.filter_eq_nil_iff.mpr (fun i _ ↦ by simp [hP i]), List.foldl_nil]
lemma impulseProd_comp_of_ordered (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    {P₁ P₂ P : Fin G.numImpulses → Prop} [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P]
    (hor : ∀ i, P i ↔ P₁ i ∨ P₂ i) (hord : ∀ i j, P₁ i → P₂ j → i < j) :
    (impulseProd G B P₂).comp (impulseProd G B P₁) = impulseProd G B P := by
  have hfilt : (List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P i)) =
      (List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P₂ i)) ++
        (List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P₁ i)) :=
    filter_append_of_gt (fun i ↦ decide (P₁ i)) (fun i ↦ decide (P₂ i)) (fun i ↦ decide (P i))
      (fun i ↦ by rw [Bool.eq_iff_iff]; simp [hor i])
      (fun i j hi hj ↦ by simp only [decide_eq_true_eq] at hi hj; exact hord i j hi hj)
      (List.finRange G.numImpulses).reverse
      (List.pairwise_reverse.mpr (List.pairwise_lt_finRange G.numImpulses))
  rw [impulseProd_def, impulseProd_def, impulseProd_def, hfilt]
  exact (foldOps_append (impulseStep B) _ _).symm
lemma impulseProd_split_at_tau (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hne_a : a = s → ∀ i, G.tau i ≠ a) :
    (impulseProd G B (fun i ↦ s ≤ G.tau i ∧ G.tau i < b)).comp
      (impulseProd G B (fun i ↦ a < G.tau i ∧ G.tau i < s)) =
      impulseProd G B (fun i ↦ a < G.tau i ∧ G.tau i < b) := by
  refine impulseProd_comp_of_ordered G B (fun i ↦ ⟨?_, ?_⟩)
    (fun i j hi hj ↦ G.tau_strictMono.lt_iff_lt.mp (hi.2.trans_le hj.1))
  · rintro ⟨ha, hb⟩; exact (lt_or_ge (G.tau i) s).imp (fun hlt ↦ ⟨ha, hlt⟩) (fun hge ↦ ⟨hge, hb⟩)
  · rintro (⟨ha, hs⟩ | ⟨hs, hb⟩)
    · exact ⟨ha, hs.trans_le hsb⟩
    · refine ⟨?_, hb⟩
      rcases eq_or_lt_of_le has with rfl | hlt
      · exact lt_of_le_of_ne hs (Ne.symm (hne_a rfl i))
      · exact hlt.trans_le hs
lemma impulseProd_split_of_not_tau (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hs : ∀ i, G.tau i ≠ s) :
    (impulseProd G B (fun i ↦ s < G.tau i ∧ G.tau i < b)).comp
      (impulseProd G B (fun i ↦ a < G.tau i ∧ G.tau i < s)) =
      impulseProd G B (fun i ↦ a < G.tau i ∧ G.tau i < b) := by
  rw [impulseProd_congr G B (P := fun i ↦ s < G.tau i ∧ G.tau i < b)
    (Q := fun i ↦ s ≤ G.tau i ∧ G.tau i < b) (fun i ↦ ⟨fun ⟨hlt, hb⟩ ↦ ⟨hlt.le, hb⟩,
      fun ⟨hle, hb⟩ ↦ ⟨lt_of_le_of_ne hle (Ne.symm (hs i)), hb⟩⟩)]
  exact impulseProd_split_at_tau G B has hsb (fun heq i ↦ heq ▸ hs i)
lemma norm_foldOps_le {ι : Type*} (step : ι → X →L[ℝ] X) (w : ι → ℝ)
    (hw : ∀ i, ‖step i‖ ≤ w i) (L : List ι) : ‖foldOps step L‖ ≤ (L.map w).prod := by
  induction L with
  | nil => simpa [foldOps_def] using ContinuousLinearMap.norm_id_le
  | cons x xs ih =>
    simp only [foldOps_def, List.foldl_cons, id_comp, List.map_cons, List.prod_cons]
    rw [foldl_comp_init]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hw x) ih (norm_nonneg _) ((norm_nonneg _).trans (hw x)))
private lemma sublist_prod_le_of_one_le {α : Type*} {w : α → ℝ} (hw1 : ∀ a, 1 ≤ w a) :
    ∀ {L₁ L₂ : List α}, L₁.Sublist L₂ → (L₁.map w).prod ≤ (L₂.map w).prod
  | _, _, .slnil => le_rfl
  | L₁, _, .cons a h => by
    rw [List.map_cons, List.prod_cons]
    have hnn : 0 ≤ (L₁.map w).prod := List.prod_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; linarith [hw1 b]
    simpa only [one_mul] using
      mul_le_mul (hw1 a) (sublist_prod_le_of_one_le hw1 h) hnn (by linarith [hw1 a])
  | _, _, .cons_cons a h => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact mul_le_mul_of_nonneg_left (sublist_prod_le_of_one_le hw1 h) (by linarith [hw1 a])

private lemma norm_impulseProd_le (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] :
    ‖impulseProd G B P‖ ≤ impulseProdBound G B := by
  rw [impulseProd_def, impulseProdBound_def, Fin.prod_univ_def, ← List.prod_reverse,
    ← List.map_reverse]
  exact (norm_foldOps_le (impulseStep B)
      (fun i ↦ max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1)
      (fun i ↦ le_max_left _ _) _).trans
    (sublist_prod_le_of_one_le (fun i ↦ le_max_right _ _) List.filter_sublist)
private lemma commute_foldOps {ι : Type*} (T : X →L[ℝ] X) (step : ι → X →L[ℝ] X)
    (hcomm : ∀ i, T.comp (step i) = (step i).comp T) (L : List ι) :
    T.comp (foldOps step L) = (foldOps step L).comp T := by
  induction L with
  | nil => simp [foldOps_def, comp_id, id_comp]
  | cons x xs ih =>
    simp only [foldOps_def, List.foldl_cons, id_comp]
    rw [foldl_comp_init, ← comp_assoc, hcomm x, comp_assoc, ih, ← comp_assoc]

lemma commute_impulseProd (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] {T : X →L[ℝ] X}
    (hTB : ∀ i : Fin G.numImpulses,
      T.comp ((B i).restrictScalars ℝ) = ((B i).restrictScalars ℝ).comp T) :
    T.comp (impulseProd G B P) = (impulseProd G B P).comp T := by
  rw [impulseProd_def G B P]
  refine commute_foldOps T (impulseStep B) (fun i ↦ ?_) _
  simp only [impulseStep, comp_add, add_comp, comp_id, id_comp, hTB i]

/-! ### 2. Lemma 2.1: Periodicity Criterion for Integro-Differential ODEs -/

/-- **Lemma 2.1**: Under `(A5)` and `(A6)` and local Lipschitz regularity of `f`
and `g` (on `0 ≤ s ≤ t`), a classical solution `y` on `[0, ∞)` of the integro-differential equation
`y'(t) = f(t, y(t), ∫_0^t g(t, s, y(t)) ds)` is `(ω, ρ)`-periodic if and only if
`y(ω) = ρ(y(0))`. -/
theorem isOmegaRhoPeriodic_ode_iff_endpoint [CompleteSpace X] {ω : ℝ} (hω : 0 < ω) (ρ : X ≃L[ℂ] X)
    {f : ℝ → X → X → X} {g : ℝ → ℝ → X → X} (hf_lip : ∀ T ≥ 0, ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
      ∀ x₁ ∈ Metric.closedBall (0 : X) R, ∀ x₂ ∈ Metric.closedBall (0 : X) R,
      ∀ z₁ ∈ Metric.closedBall (0 : X) R, ∀ z₂ ∈ Metric.closedBall (0 : X) R,
      dist (f t x₁ z₁) (f t x₂ z₂) ≤ L * (dist x₁ x₂ + dist z₁ z₂))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ × X ↦ g p.1 p.2.1 p.2.2)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ×ˢ univ))
    (hg_lip : ∀ T ≥ 0, ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t,
      ∀ x₁ ∈ Metric.closedBall (0 : X) R, ∀ x₂ ∈ Metric.closedBall (0 : X) R,
      dist (g t s x₁) (g t s x₂) ≤ L * dist x₁ x₂) (hA5 : ∀ t ≥ 0, ∀ z : X,
      f (t + ω) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + ω), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)))
    (hA6 : ∀ t ≥ 0, ∀ s ∈ Icc 0 (t + ω), ∀ z : X, g (t + ω) s (ρ z) = ρ (g t s z))
    {y : ℝ → X} (hy_sol : IsIntegroDiffOdeSol f g y) :
    IsOmegaRhoPeriodic ω ρ y ↔ y ω = ρ (y 0) := by
  constructor
  · intro hper; simpa [zero_add] using hper 0 le_rfl
  · intro hend
    have hy_cont : ContinuousOn y (Ici 0) := fun t ht ↦
      ((isIntegroDiffOdeSol_iff f g y).mp hy_sol t ht).continuousWithinAt
    let rhoR : X →L[ℝ] X := ρ.toContinuousLinearMap.restrictScalars ℝ
    let L_inv : X →L[ℝ] X := ρ.symm.toContinuousLinearMap.restrictScalars ℝ
    let x : ℝ → X := fun t ↦ ρ.symm (y (t + ω))
    have hx_cont : ContinuousOn x (Ici 0) := ρ.symm.continuous.comp_continuousOn
      (hy_cont.comp (continuous_add_const ω).continuousOn fun t ht ↦
        mem_Ici.mpr (by linarith [mem_Ici.mp ht]))
    have hx_sol : IsIntegroDiffOdeSol f g x := by
      rw [isIntegroDiffOdeSol_iff] at hy_sol ⊢; intro t ht
      have htw : 0 ≤ t + ω := by linarith
      have hy_eq : y (t + ω) = ρ (x t) := by simp [x]
      have hg_int : IntervalIntegrable (fun s ↦ g t s (x t)) volume 0 (t + ω) :=
        ContinuousOn.intervalIntegrable_of_Icc htw
          (hg_cont.comp (continuous_const.prodMk
            (continuous_id.prodMk continuous_const)).continuousOn
            fun s hs ↦ ⟨ht, hs.1, trivial⟩)
      have hint_eq : (∫ s in (0 : ℝ)..(t + ω), g (t + ω) s (y (t + ω))) =
          ρ (∫ s in (0 : ℝ)..(t + ω), g t s (x t)) := by
        rw [intervalIntegral.integral_congr (fun s hs ↦ by
              rw [uIcc_of_le htw] at hs; rw [hy_eq, hA6 t ht s hs (x t)]
              simp only [rhoR, ContinuousLinearMap.coe_restrictScalars',
                ContinuousLinearEquiv.coe_coe] :
              EqOn _ (fun s ↦ rhoR (g t s (x t))) _),
          rhoR.intervalIntegral_comp_comm hg_int]; rfl
      have hrhs : L_inv (f (t + ω) (y (t + ω))
          (∫ s in (0 : ℝ)..(t + ω), g (t + ω) s (y (t + ω)))) =
          f t (x t) (∫ s in (0 : ℝ)..t, g t s (x t)) := by
        rw [hint_eq, hy_eq, hA5 t ht (x t)]; simp [L_inv]
      have hcomp := L_inv.hasFDerivAt.comp_hasDerivWithinAt (s := Ici 0) t (by
        simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (hy_sol (t + ω) htw).hasFDerivWithinAt.comp_hasDerivWithinAt t
            ((hasDerivAt_id t).add_const ω).hasDerivWithinAt
            (fun u hu ↦ mem_Ici.mpr (by dsimp; linarith [mem_Ici.mp hu])))
      rwa [hrhs] at hcomp
    intro t₀ ht₀
    set T : ℝ := t₀ + 1; have hT : 0 < T := by linarith
    obtain ⟨Rx, hRx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (hx_cont.mono Set.Icc_subset_Ici_self)
    obtain ⟨Ry, hRy⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (hy_cont.mono Set.Icc_subset_Ici_self)
    set R : ℝ := max (max Rx Ry) 0; have hR : 0 ≤ R := le_max_right _ _
    obtain ⟨Lg, hLg⟩ := hg_lip T hT.le R hR
    obtain ⟨Mg0, hMg0⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
        (hg_cont.comp (continuous_fst.prodMk
          (continuous_snd.prodMk (continuous_const (y := (0 : X))))).continuousOn
          fun p hp ↦ ⟨hp.1.1, hp.2.1, trivial⟩)
    set Mg : ℝ := max Mg0 0; set R' : ℝ := max R ((Mg + (Lg : ℝ) * R) * T)
    obtain ⟨Lf, hLf⟩ := hf_lip T hT.le R' (hR.trans (le_max_left _ _))
    have hV_lip : ∀ t ∈ Ico 0 T, LipschitzOnWith (Lf * (1 + Lg * ⟨T, hT.le⟩))
          (fun z ↦ f t z (∫ s in (0 : ℝ)..t, g t s z)) (Metric.closedBall (0 : X) R) := by
      intro t ht; have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
      rw [lipschitzOnWith_iff_dist_le_mul]; intro z₁ hz₁ z₂ hz₂
      have hint_mem : ∀ z ∈ Metric.closedBall (0 : X) R,
          (∫ s in (0 : ℝ)..t, g t s z) ∈ Metric.closedBall (0 : X) R' := by
        intro z hz
        have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖∫ s in (0 : ℝ)..t, g t s z‖ ≤ (Mg + (Lg : ℝ) * R) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                rw [uIoc_of_le ht_icc.1] at hs
                have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht_icc.2⟩
                have hlip_s :=
                  hLg t ht_icc s ⟨hs.1.le, hs.2⟩ z hz 0 (Metric.mem_closedBall_self hR)
                rw [dist_eq_norm, dist_zero_right] at hlip_s
                have h0 := (hMg0 (t, s) ⟨ht_icc, hs_icc⟩).trans (le_max_left Mg0 0)
                dsimp only [Function.comp_apply] at h0
                calc ‖g t s z‖ ≤ ‖g t s 0‖ + ‖g t s z - g t s 0‖ := norm_le_insert' _ _
                  _ ≤ Mg + (Lg : ℝ) * R := by nlinarith [NNReal.coe_nonneg Lg]
          _ ≤ (Mg + (Lg : ℝ) * R) * T := by
              rw [sub_zero, abs_of_nonneg ht_icc.1]
              exact mul_le_mul_of_nonneg_left ht_icc.2 (by positivity)
          _ ≤ R' := le_max_right _ _
      have hint_diff : dist (∫ s in (0 : ℝ)..t, g t s z₁) (∫ s in (0 : ℝ)..t, g t s z₂) ≤
          (Lg : ℝ) * T * dist z₁ z₂ := by
        have hint : ∀ z, IntervalIntegrable (fun s ↦ g t s z) volume 0 t := fun z ↦
          ContinuousOn.intervalIntegrable_of_Icc ht_icc.1
            (hg_cont.comp (continuous_const.prodMk
              (continuous_id.prodMk continuous_const)).continuousOn
              fun s hs ↦ ⟨ht_icc.1, hs.1, trivial⟩)
        rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint z₁) (hint z₂)]
        calc ‖∫ s in (0 : ℝ)..t, (g t s z₁ - g t s z₂)‖ ≤ ((Lg : ℝ) * dist z₁ z₂) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                rw [uIoc_of_le ht_icc.1] at hs; rw [← dist_eq_norm]
                exact hLg t ht_icc s ⟨hs.1.le, hs.2⟩ z₁ hz₁ z₂ hz₂
          _ ≤ ((Lg : ℝ) * dist z₁ z₂) * T := by
              rw [sub_zero, abs_of_nonneg ht_icc.1]
              exact mul_le_mul_of_nonneg_left ht_icc.2 (by positivity)
          _ = (Lg : ℝ) * T * dist z₁ z₂ := by ring
      calc dist (f t z₁ (∫ s in (0 : ℝ)..t, g t s z₁)) (f t z₂ (∫ s in (0 : ℝ)..t, g t s z₂))
          ≤ (Lf : ℝ) * (dist z₁ z₂ + (Lg : ℝ) * T * dist z₁ z₂) :=
            (hLf t ht_icc z₁ (Metric.closedBall_subset_closedBall (le_max_left _ _) hz₁)
              z₂ (Metric.closedBall_subset_closedBall (le_max_left _ _) hz₂)
              _ (hint_mem z₁ hz₁) _ (hint_mem z₂ hz₂)).trans
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl hint_diff) (NNReal.coe_nonneg _))
        _ = ((Lf * (1 + Lg * ⟨T, hT.le⟩) : ℝ≥0) : ℝ) * dist z₁ z₂ := by
            change _ = ((Lf : ℝ) * (1 + (Lg : ℝ) * T)) * dist z₁ z₂; ring
    have hgron := dist_le_of_trajectories_ODE_of_mem hV_lip
      (hx_cont.mono fun u hu ↦ mem_Ici.mpr hu.1)
      (fun t ht ↦ (hx_sol t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun t ht ↦ Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (hRx t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _))))
      (hy_cont.mono fun u hu ↦ mem_Ici.mpr hu.1)
      (fun t ht ↦ (hy_sol t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun t ht ↦ Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (hRy t (Ico_subset_Icc_self ht)).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (show dist (x 0) (y 0) ≤ 0 by simp [x, zero_add, hend]) t₀ ⟨ht₀, by linarith⟩
    simp only [zero_mul, dist_le_zero] at hgron; simpa [x] using congrArg ρ hgron

/-! ### 2b. Semigroup–Generator Commutation with $\rho$ -/

/-- The periodicity isomorphism $\rho$ commutes with the $C_0$-semigroup $T(t)$ ($t \ge 0$) if and
only if $\rho$ preserves the generator domain and intertwines the infinitesimal generator $A$. -/
theorem commutesSemigroupRho_iff_generator_comm [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (ρ : X ≃L[ℂ] X) :
    CommutesSemigroupRho S ρ ↔
      ∃ hdom : ∀ x : X, ρ x ∈ S.domain ↔ x ∈ S.domain,
        ∀ (x : X) (hx : x ∈ S.generator.domain),
          S.generator ⟨ρ x, by
            rw [S.generator_domain, hdom, ← S.generator_domain]
            exact hx⟩ = ρ (S.generator ⟨x, hx⟩) := by
  let e : X ≃L[ℝ] X :=
    { toLinearEquiv := ρ.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := ρ.continuous_toFun
      continuous_invFun := ρ.continuous_invFun }
  constructor
  · intro hSρ
    have hT : ∀ (s : ℝ≥0) (y : X),
        S s ((ρ.toContinuousLinearMap.restrictScalars ℝ) y) =
          (ρ.toContinuousLinearMap.restrictScalars ℝ) (S s y) := fun s y ↦ by
      have h := DFunLike.congr_fun (hSρ (s : ℝ) s.coe_nonneg) y
      simp only [comp_apply, S.realOperator_coe] at h
      exact h.symm
    have hT_inv : ∀ (s : ℝ≥0) (y : X),
        S s ((ρ.symm.toContinuousLinearMap.restrictScalars ℝ) y) =
          (ρ.symm.toContinuousLinearMap.restrictScalars ℝ) (S s y) := fun s y ↦ by
      have h := congrArg ρ.symm (hT s (ρ.symm y))
      simpa using h.symm
    have hdom : ∀ x : X, ρ x ∈ S.domain ↔ x ∈ S.domain := fun x ↦ by
      constructor
      · intro hρx
        obtain ⟨hmem, _⟩ := S.generator_commute_of_commute
          (ρ.symm.toContinuousLinearMap.restrictScalars ℝ) hT_inv ⟨ρ x, hρx⟩
        simpa using hmem
      · intro hx
        obtain ⟨hmem, _⟩ := S.generator_commute_of_commute
          (ρ.toContinuousLinearMap.restrictScalars ℝ) hT ⟨x, hx⟩
        exact hmem
    refine ⟨hdom, fun x hx ↦ ?_⟩
    have hx_dom : x ∈ S.domain := by rwa [← S.generator_domain]
    obtain ⟨hmem, hgen⟩ := S.generator_commute_of_commute
      (ρ.toContinuousLinearMap.restrictScalars ℝ) hT ⟨x, hx_dom⟩
    exact hgen
  · rintro ⟨hdom, hcomm⟩ t ht
    have hmap := S.map_comm_of_generator_comm e hdom hcomm
    ext x
    simp only [comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe]
    have hts : S.realOperator t = S t.toNNReal := S.realOperator_def t
    rw [hts]
    exact (hmap t.toNNReal x).symm

/-! ### 3. Lemma 2.2: Homogeneous Linear Impulsive Evolution -/

lemma periodicImpulseTime_add_numImpulses (G : ImpulsiveGrid)
    (hm : 0 < G.numImpulses) (k : ℕ) :
    periodicImpulseTime G (k + G.numImpulses) = periodicImpulseTime G k + G.omega := by
  rw [periodicImpulseTime_def G (k + G.numImpulses), periodicImpulseTime_def G k]
  simp only [hm, ↓reduceDIte, Nat.add_mod_right, Nat.add_div_right _ hm,
    Nat.cast_add, Nat.cast_one]; ring
lemma periodicImpulseTime_pos (G : ImpulsiveGrid) (k : ℕ) :
    0 < periodicImpulseTime G k := by
  rw [periodicImpulseTime_def]; split_ifs with hm
  · linarith [G.tau_pos ⟨k % G.numImpulses, Nat.mod_lt k hm⟩,
      mul_nonneg (Nat.cast_nonneg (k / G.numImpulses)) G.omega_pos.le]
  · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) G.omega_pos
lemma periodicImpulseTime_lt_omega_iff (G : ImpulsiveGrid) (k : ℕ) :
    periodicImpulseTime G k < G.omega ↔ k < G.numImpulses := by
  rw [periodicImpulseTime_def]; split_ifs with hm
  · refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ by
      simp only [Nat.div_eq_of_lt hlt, Nat.cast_zero, zero_mul, add_zero]; exact G.tau_lt_omega _⟩
    have : (1 : ℝ) ≤ (k / G.numImpulses : ℕ) := Nat.one_le_cast.mpr (Nat.div_pos (not_lt.mp hge) hm)
    have := G.tau_pos ⟨k % G.numImpulses, Nat.mod_lt k hm⟩; nlinarith [G.omega_pos]
  · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    simp only [hm0, not_lt_zero, iff_false, not_lt]; nlinarith [G.omega_pos]
lemma periodicImpulseTime_of_lt (G : ImpulsiveGrid) {k : ℕ} (hk : k < G.numImpulses) :
    periodicImpulseTime G k = G.tau ⟨k, hk⟩ := by
  have hm : 0 < G.numImpulses := Nat.zero_lt_of_lt hk; rw [periodicImpulseTime_def]
  simp only [hm, ↓reduceDIte, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk,
    Nat.cast_zero, zero_mul, add_zero]
lemma periodicImpulseJump_of_lt (G : ImpulsiveGrid) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) {k : ℕ} (hk : k < G.numImpulses) :
    periodicImpulseJump G d ρ k = d ⟨k, hk⟩ := by
  have hm : 0 < G.numImpulses := Nat.zero_lt_of_lt hk; rw [periodicImpulseJump_def]
  simp only [hm, ↓reduceDIte, Nat.div_eq_of_lt hk, pow_zero, Nat.mod_eq_of_lt hk]; rfl
lemma lt_periodicBoundIdx_of_hasPeriodicImpulse (G : ImpulsiveGrid) {t : ℝ} {k : ℕ}
    (hk : hasPeriodicImpulse G k t) : k < periodicBoundIdx G t := by
  rcases hk with ⟨hm, hlt⟩; by_contra hge; push Not at hge
  have ht_le : t ≤ ((Nat.ceil (t / G.omega) : ℕ) : ℝ) * G.omega :=
    (div_le_iff₀ G.omega_pos).mp (Nat.le_ceil _)
  rw [periodicImpulseTime_def] at hlt; simp only [hm, ↓reduceDIte] at hlt
  have hdiv_ge : Nat.ceil (t / G.omega) + 1 ≤ k / G.numImpulses :=
    (Nat.le_div_iff_mul_le hm).mpr ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hge)
  have hdivR : ((Nat.ceil (t / G.omega) : ℕ) : ℝ) + 1 ≤ ((k / G.numImpulses : ℕ) : ℝ) := by
    exact_mod_cast hdiv_ge
  have := G.tau_pos ⟨k % G.numImpulses, Nat.mod_lt k hm⟩; nlinarith [G.omega_pos]
private lemma filter_range_eq_of_bound {Q : ℕ → Prop} [DecidablePred Q] {M N : ℕ}
    (hM : ∀ k, Q k → k < M) (hMN : M ≤ N) :
    (List.range M).reverse.filter (fun k ↦ decide (Q k)) =
      (List.range N).reverse.filter (fun k ↦ decide (Q k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have hnil : ((List.range d).map (M + ·)).reverse.filter (fun k ↦ decide (Q k)) = [] := by
    rw [List.filter_eq_nil_iff]; intro k hk
    rcases List.mem_map.mp (List.mem_reverse.mp hk) with ⟨i, _, rfl⟩
    simp only [decide_eq_true_eq]; exact fun hQk ↦ absurd (hM _ hQk) (by omega)
  rw [List.range_add, List.reverse_append, List.filter_append, hnil, List.nil_append]
lemma periodicImpulseProd_eq_of_bound
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) {M₁ M₂ : ℕ} {Q : ℕ → Prop}
    [DecidablePred Q] (hM₁ : ∀ k, Q k → k < M₁) (hM₂ : ∀ k, Q k → k < M₂) :
    periodicImpulseProd G B M₁ Q = periodicImpulseProd G B M₂ Q := by
  rw [periodicImpulseProd_def G B M₁ Q, periodicImpulseProd_def G B M₂ Q]
  rw [filter_range_eq_of_bound hM₁ (le_max_left M₁ M₂),
    filter_range_eq_of_bound hM₂ (le_max_right M₁ M₂)]
lemma periodicImpulseProd_congr
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (M : ℕ)
    {Q₁ Q₂ : ℕ → Prop} [DecidablePred Q₁] [DecidablePred Q₂] (hQ : ∀ k, Q₁ k ↔ Q₂ k) :
    periodicImpulseProd G B M Q₁ = periodicImpulseProd G B M Q₂ := by
  rw [periodicImpulseProd_def G B M Q₁, periodicImpulseProd_def G B M Q₂]
  congr 1; refine List.filter_congr fun k _ ↦ by simp [hQ k]
lemma periodicImpulseProd_eq_id_of_forall_not
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (M : ℕ)
    {Q : ℕ → Prop} [DecidablePred Q] (hQ : ∀ k, ¬ Q k) :
    periodicImpulseProd G B M Q = ContinuousLinearMap.id ℝ X := by
  rw [periodicImpulseProd_def G B M Q]
  rw [List.filter_eq_nil_iff.mpr (fun k _ ↦ by simp [hQ k]), foldOps_def, List.foldl_nil]
lemma periodicImpulseProd_comp_of_ordered
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (M : ℕ)
    {Q₁ Q₂ Q : ℕ → Prop} [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred Q]
    (hor : ∀ k, Q k ↔ Q₁ k ∨ Q₂ k) (hord : ∀ i j, Q₁ i → Q₂ j → i < j) :
    (periodicImpulseProd G B M Q₂).comp (periodicImpulseProd G B M Q₁) =
      periodicImpulseProd G B M Q := by
  have hfilt : (List.range M).reverse.filter (fun k ↦ decide (Q k)) =
      (List.range M).reverse.filter (fun k ↦ decide (Q₂ k)) ++
        (List.range M).reverse.filter (fun k ↦ decide (Q₁ k)) :=
    filter_append_of_gt (fun k ↦ decide (Q₁ k)) (fun k ↦ decide (Q₂ k)) (fun k ↦ decide (Q k))
      (fun k ↦ by rw [Bool.eq_iff_iff]; simp [hor k])
      (fun i j hi hj ↦ by simp only [decide_eq_true_eq] at hi hj; exact hord i j hi hj)
      (List.range M).reverse (List.pairwise_reverse.mpr List.pairwise_lt_range)
  simp only [periodicImpulseProd_def G B M]; rw [hfilt, foldOps_append]
lemma periodicImpulseTime_strictMono_of_pos (G : ImpulsiveGrid) (hm : 0 < G.numImpulses) :
    StrictMono (periodicImpulseTime G) := by
  intro a b hab; simp only [periodicImpulseTime_def, hm, ↓reduceDIte]
  rcases lt_or_eq_of_le (Nat.div_le_div_right hab.le) with hdiv_lt | hdiv_eq
  · have hdivR : ((a / G.numImpulses : ℕ) : ℝ) + 1 ≤ ((b / G.numImpulses : ℕ) : ℝ) := by
      exact_mod_cast hdiv_lt
    have := G.tau_lt_omega ⟨a % G.numImpulses, Nat.mod_lt a hm⟩
    have := G.tau_pos ⟨b % G.numImpulses, Nat.mod_lt b hm⟩; nlinarith [G.omega_pos]
  · have hmod_lt : a % G.numImpulses < b % G.numImpulses := by
      have ha_eq := Nat.div_add_mod a G.numImpulses; have hb_eq := Nat.div_add_mod b G.numImpulses
      rw [hdiv_eq] at ha_eq; omega
    have := G.tau_strictMono (show (⟨a % G.numImpulses, Nat.mod_lt a hm⟩ : Fin G.numImpulses) <
      ⟨b % G.numImpulses, Nat.mod_lt b hm⟩ from Fin.mk_lt_mk.mpr hmod_lt)
    rw [hdiv_eq]; linarith
lemma periodicImpulseTime_ne_omega_of_pos (G : ImpulsiveGrid)
    (hm : 0 < G.numImpulses) (k : ℕ) : periodicImpulseTime G k ≠ G.omega := by
  rw [periodicImpulseTime_def]; simp only [hm, ↓reduceDIte]; intro heq
  rcases Nat.eq_zero_or_pos (k / G.numImpulses) with hq0 | hqpos
  · simp only [hq0, Nat.cast_zero, zero_mul, add_zero] at heq; exact (G.tau_lt_omega _).ne heq
  · have : (1 : ℝ) ≤ ((k / G.numImpulses : ℕ) : ℝ) := by exact_mod_cast hqpos
    have := G.tau_pos ⟨k % G.numImpulses, Nat.mod_lt k hm⟩; nlinarith [G.omega_pos]
lemma periodicImpulseProd_eq_impulseProd_of_le_omega
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (t : ℝ)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ k : ℕ, Q k ↔ ∃ i : Fin G.numImpulses, k = i.val ∧ P i) :
    periodicImpulseProd G B (periodicBoundIdx G t) Q = impulseProd G B P := by
  by_cases hm : 0 < G.numImpulses
  · have hM : ∀ k, Q k → k < G.numImpulses := fun k hk ↦ by
      obtain ⟨i, rfl, _⟩ := (hPQ k).mp hk; exact i.isLt
    have hMb : ∀ k, Q k → k < periodicBoundIdx G t := fun k hk ↦
      (hM k hk).trans_le (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    rw [periodicImpulseProd_eq_of_bound G B hMb hM]
    rw [periodicImpulseProd_def, impulseProd_def]
    have hfin : (List.finRange G.numImpulses).map Fin.val = List.range G.numImpulses := by
      apply List.ext_getElem <;> simp
    have hlist : ((List.range G.numImpulses).reverse.filter (fun k ↦ decide (Q k))) =
        ((List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P i))).map Fin.val := by
      rw [← hfin, ← List.map_reverse, List.filter_map]; congr 1
      refine List.filter_congr fun i _ ↦ ?_
      rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, decide_eq_true_eq, hPQ i.val]
      exact ⟨fun ⟨j, hj, hPj⟩ ↦ Fin.ext hj ▸ hPj, fun hPi ↦ ⟨i, rfl, hPi⟩⟩
    rw [hlist, foldOps_def, List.foldl_map]; congr 1; ext acc i
    simp only [periodicImpulseOp_def, hm, ↓reduceDIte, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
    rw [periodicImpulseProd_eq_id_of_forall_not G B _ (fun k hk ↦ by
          obtain ⟨i, _, _⟩ := (hPQ k).mp hk; exact Fin.elim0 (hm0 ▸ i)),
      impulseProd_eq_id_of_forall_not G B fun i ↦ Fin.elim0 (hm0 ▸ i)]
lemma periodicImpulseProd_shift_add_numImpulses
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (hm : 0 < G.numImpulses) (M : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ k, Q k → G.numImpulses ≤ k) :
    periodicImpulseProd G B (M + G.numImpulses) Q =
      periodicImpulseProd G B M (fun j ↦ Q (j + G.numImpulses)) := by
  rw [periodicImpulseProd_def, periodicImpulseProd_def]
  have hnil : (List.range G.numImpulses).reverse.filter (fun k ↦ decide (Q k)) = [] := by
    rw [List.filter_eq_nil_iff]; intro k hk; rw [List.mem_reverse, List.mem_range] at hk
    simp only [decide_eq_true_eq]; exact fun hQk ↦ absurd (hQ k hQk) (not_le_of_gt hk)
  have hlist : ((List.range (M + G.numImpulses)).reverse.filter (fun k ↦ decide (Q k))) =
      ((List.range M).reverse.filter (fun j ↦ decide (Q (j + G.numImpulses)))).map
        (fun j ↦ j + G.numImpulses) := by
    rw [Nat.add_comm M G.numImpulses, List.range_add, List.reverse_append, List.filter_append,
      hnil, List.append_nil, ← List.map_reverse, List.filter_map]
    congr 1
    · ext j; exact Nat.add_comm G.numImpulses j
    · refine List.filter_congr fun j _ ↦ by simp [Nat.add_comm]
  rw [hlist, foldOps_def, foldOps_def, List.foldl_map]; congr 1; ext acc j
  simp only [periodicImpulseOp_def, hm, ↓reduceDIte, Nat.add_mod_right]
lemma commute_periodicImpulseProd
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (M : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] {T : X →L[ℝ] X} (hTB : ∀ i : Fin G.numImpulses,
      T.comp ((B i).restrictScalars ℝ) = ((B i).restrictScalars ℝ).comp T) :
    T.comp (periodicImpulseProd G B M Q) = (periodicImpulseProd G B M Q).comp T := by
  refine commute_foldOps T (periodicImpulseOp G B) (fun k ↦ ?_) _
  rw [periodicImpulseOp_def]; split_ifs with hm
  · simp only [comp_add, add_comp, comp_id, id_comp, hTB _]
  · simp only [comp_id, id_comp]
private lemma homLinear_isLinearImpulsiveMildSolOn (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    {y : ℝ → X} (hy : IsHomLinearImpulsiveMildSol G S B d ρ y) :
    IsLinearImpulsiveMildSolOn G S B d 0 y := by
  rw [isLinearImpulsiveMildSolOn_iff]; intro t ht
  have ht0 : 0 ≤ t := ht.1; have htw : t ≤ G.omega := ht.2
  rw [hy t ht0, periodicImpulseProd_eq_impulseProd_of_le_omega G B t (fun i ↦ G.tau i < t) _ fun k ↦
    ⟨fun ⟨_, hlt⟩ ↦ (by
        have hk := (periodicImpulseTime_lt_omega_iff G k).mp (hlt.trans_le htw)
        refine ⟨⟨k, hk⟩, rfl, ?_⟩; rwa [periodicImpulseTime_of_lt G hk] at hlt),
     fun ⟨i, hi, hlt⟩ ↦ hi ▸ ⟨Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i),
      by rwa [periodicImpulseTime_of_lt G i.isLt]⟩⟩]
  simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero]; congr 1
  by_cases hm : 0 < G.numImpulses
  · refine Finset.sum_bij (fun k hk ↦ ⟨k, (periodicImpulseTime_lt_omega_iff G k).mp
        ((Finset.mem_filter.mp hk).2.2.trans_le htw)⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hk_lt := (periodicImpulseTime_lt_omega_iff G k).mp
          ((Finset.mem_filter.mp hk).2.2.trans_le htw)
        have hlt := (Finset.mem_filter.mp hk).2.2
        rwa [periodicImpulseTime_of_lt G hk_lt] at hlt⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ by
        have hlt_i : periodicImpulseTime G i.val < t := by
          rw [periodicImpulseTime_of_lt G i.isLt]; exact (Finset.mem_filter.mp hi).2
        exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (lt_periodicBoundIdx_of_hasPeriodicImpulse G ⟨hm, hlt_i⟩), ⟨hm, hlt_i⟩⟩, Fin.ext rfl⟩)
      (fun k hk ↦ ?_)
    have hk_lt := (periodicImpulseTime_lt_omega_iff G k).mp
      ((Finset.mem_filter.mp hk).2.2.trans_le htw)
    have hseq_k := periodicImpulseTime_of_lt G hk_lt
    rw [periodicImpulseJump_of_lt G d ρ hk_lt,
      periodicImpulseProd_eq_impulseProd_of_le_omega G B t
        (fun j ↦ G.tau ⟨k, hk_lt⟩ < G.tau j ∧ G.tau j < t) _ (fun l ↦
        ⟨fun ⟨⟨_, hkl⟩, ⟨_, hlt⟩⟩ ↦ by
          have hl := (periodicImpulseTime_lt_omega_iff G l).mp (hlt.trans_le htw)
          have hseq_l := periodicImpulseTime_of_lt G hl
          exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq_k, ← hseq_l], by rwa [← hseq_l]⟩,
         fun ⟨j, hj, hkj, hjt⟩ ↦ hj ▸ ⟨⟨hm, by rwa [hseq_k, periodicImpulseTime_of_lt G j.isLt]⟩,
           ⟨hm, by rwa [periodicImpulseTime_of_lt G j.isLt]⟩⟩⟩)]
    simp only [hseq_k]
  · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
    have h1 : (Finset.range (periodicBoundIdx G t)).filter
        (fun k ↦ hasPeriodicImpulse G k t) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hm h.1
    have h2 : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < t)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ Fin.elim0 (hm0 ▸ i)
    simp only [h1, h2, Finset.sum_empty]
lemma mildSolOn_omega_eq (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) {f : ℝ → X} {y : ℝ → X}
    (hy : IsLinearImpulsiveMildSolOn G S B d f y) :
    y G.omega = S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y 0)) +
      (∫ τ in (0 : ℝ)..G.omega,
        S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))) +
      ∑ i : Fin G.numImpulses,
        S.realOperator (G.omega - G.tau i) (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)) := by
  have h1 := (isLinearImpulsiveMildSolOn_iff G S B d f y).mp hy G.omega ⟨G.omega_pos.le, le_rfl⟩
  have hfilt : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < G.omega)) =
      Finset.univ := by ext i; simp [G.tau_lt_omega i]
  rw [h1, impulseProd_congr G B (fun i ↦ ⟨fun _ ↦ trivial, fun _ ↦ G.tau_lt_omega i⟩),
    intervalIntegral.integral_congr fun τ _ ↦ congrArg (S.realOperator (G.omega - τ))
      (DFunLike.congr_fun
        (impulseProd_congr G B fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩) (f τ)),
    hfilt]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg (S.realOperator (G.omega - G.tau i))
    (DFunLike.congr_fun
      (impulseProd_congr G B fun j ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega j⟩⟩) (d i))
lemma exists_norm_realOperator_le_of_le_natCast [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ n → ‖S.realOperator s‖ ≤ C := by
  obtain ⟨M₀, _, hM₀⟩ := S.exists_norm_realOperator_le_on_unitInterval
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  refine ⟨M ^ (n + 1), pow_pos hM_pos _, fun s hs0 hsn ↦ ?_⟩
  induction n generalizing s with
  | zero => rw [le_antisymm (by simpa using hsn) hs0, S.realOperator_zero, pow_one]
            exact ContinuousLinearMap.norm_id_le.trans hM_ge1
  | succ n ih =>
    rcases le_total s n with hle | hge
    · exact (ih s hs0 hle).trans (pow_le_pow_right₀ hM_ge1 (Nat.le_succ _))
    · have hs1 : s - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hge, by push_cast at hsn; linarith⟩
      rw [show s = (s - n) + (n : ℝ) by ring, pow_succ']
      exact (S.norm_realOperator_add_le _ _ hs1.1 (Nat.cast_nonneg n)).trans
        (mul_le_mul ((hM₀ (s - n) hs1.1 hs1.2).trans (le_max_left _ _))
          (ih (n : ℝ) (Nat.cast_nonneg n) le_rfl) (norm_nonneg _) hM_pos.le)
lemma continuous_realOperator_eval [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, x₀⟩
  obtain ⟨C, _, hC_bound⟩ := exists_norm_realOperator_le_of_le_natCast S ⌈max (s₀ + 1) 0⌉₊
  set M : ℝ := max C 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ s ∈ Iio (s₀ + 1), ‖S.realOperator s‖ ≤ M := fun s hs ↦ by
    rcases le_total s 0 with hs0 | hs0
    · rw [S.realOperator_of_nonpos hs0]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
    · exact (hC_bound s hs0 ((le_of_lt hs).trans ((le_max_left _ _).trans (Nat.le_ceil _)))).trans
        (le_max_left _ _)
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (S.continuous_realOperator_apply x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ 1) ((ε / 2) / M),
    lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos (half_pos hε) hM_pos), fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hs_lt1 : p.1 < s₀ + 1 := by
    have : |p.1 - s₀| < 1 := (hp.1.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp this).2]
  have hx_d : dist p.2 x₀ < (ε / 2) / M := hp.2.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hx_d ⊢
  rw [show S.realOperator p.1 p.2 - S.realOperator s₀ x₀ =
    S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator s₀ x₀) by
    rw [map_sub, sub_add_sub_cancel]]
  calc ‖S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator s₀ x₀)‖
      ≤ ‖S.realOperator p.1‖ * ‖p.2 - x₀‖ + dist (S.realOperator p.1 x₀) (S.realOperator s₀ x₀) :=
        (norm_add_le _ _).trans (add_le_add ((S.realOperator p.1).le_opNorm _)
          (by rw [dist_eq_norm]))
    _ < M * ((ε / 2) / M) + ε / 2 := add_lt_add_of_le_of_lt
        (mul_le_mul (hM_bound p.1 hs_lt1) hx_d.le (norm_nonneg _) hM_pos.le)
        (hδ₁ ((hp.1.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)))
    _ = ε := by rw [mul_div_cancel₀ _ hM_pos.ne', add_halves]

omit [NormedSpace ℂ X] in
private lemma intervalIntegrable_of_open_piecewise (G : ImpulsiveGrid)
    {ψ : ℝ → X} (hcont : ∀ j : Fin (G.numImpulses + 1),
      ContinuousOn ψ (Ioo (G.node j.castSucc) (G.node j.succ)))
    {C : ℝ} (hbdd : ∀ τ ∈ Icc 0 G.omega, ‖ψ τ‖ ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ G.omega) :
    IntervalIntegrable ψ volume a b := by
  have hsub : ∀ j : Fin (G.numImpulses + 1),
      IntervalIntegrable ψ volume (G.node j.castSucc) (G.node j.succ) := fun j ↦ by
    have h_ioo : IntegrableOn ψ (Ioo (G.node j.castSucc) (G.node j.succ)) volume := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        ((hcont j).aestronglyMeasurable measurableSet_Ioo) C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hbdd x ⟨(G.node_mem_Icc j.castSucc).1.trans hx.1.le,
        hx.2.le.trans (G.node_mem_Icc j.succ).2⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (G.node_strictMono.monotone (Fin.castSucc_le_succ j))).mpr
        (h_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hprefix : ∀ (n : ℕ) (hn : n ≤ G.numImpulses + 1),
      IntervalIntegrable ψ volume 0 (G.node ⟨n, Nat.lt_succ_of_le hn⟩) := by
    intro n; induction n with
    | zero => intro hn
              rw [show (⟨0, Nat.lt_succ_of_le hn⟩ : Fin
                (G.numImpulses + 2)) = 0 from rfl, G.node_zero]
    | succ n ih =>
      intro hn
      exact (ih (Nat.le_of_succ_le hn)).trans (hsub ⟨n, Nat.lt_of_succ_le hn⟩)
  have hfull : IntervalIntegrable ψ volume 0 G.omega := by
    have hlast := hprefix (G.numImpulses + 1) le_rfl
    rwa [show (⟨G.numImpulses + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (G.numImpulses + 2)) =
      Fin.last _ from rfl, G.node_last] at hlast
  exact hfull.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le G.omega_pos.le]; exact fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩)
lemma open_interval_gt_tau_iff (G : ImpulsiveGrid) (j : Fin (G.numImpulses + 1))
    {τ : ℝ} (hτ : τ ∈ Ioo (G.node j.castSucc) (G.node j.succ)) (i : Fin G.numImpulses) :
    τ < G.tau i ↔ j.val ≤ i.val := by
  constructor
  · intro hlt; by_contra hlt2; push Not at hlt2
    have hle : G.node i.castSucc.succ ≤ G.node j.castSucc :=
      G.node_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    rw [G.node_succ_castSucc] at hle; linarith [hτ.1]
  · intro hle
    have hle' : G.node j.succ ≤ G.node i.castSucc.succ :=
      G.node_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    rw [G.node_succ_castSucc] at hle'; exact hτ.2.trans_le hle'
private lemma norm_semigroup_impulseProd_f_le
    (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) {f : ℝ → X} {Mf CS : ℝ}
    (hMf : ∀ τ ∈ Icc 0 G.omega, ‖f τ‖ ≤ Mf)
    (hCS : ∀ s : ℝ, 0 ≤ s → s ≤ (⌈G.omega⌉₊ : ℝ) → ‖S.realOperator s‖ ≤ CS)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] {t τ : ℝ} (ht : t ≤ G.omega)
    (hτ : τ ∈ Icc 0 G.omega) :
    ‖S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ P i) (f τ))‖ ≤
      max CS 1 * (impulseProdBound G B * max Mf 0) := by
  have hΦ_nn : 0 ≤ impulseProdBound G B * max Mf 0 :=
    mul_nonneg (zero_le_one.trans (one_le_impulseProdBound G B)) (le_max_right _ _)
  have hΦ_le : ‖impulseProd G B (fun i ↦ τ < G.tau i ∧ P i) (f τ)‖ ≤
      impulseProdBound G B * max Mf 0 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_impulseProd_le G B _) ((hMf τ hτ).trans (le_max_left _ _))
        (norm_nonneg _) (zero_le_one.trans (one_le_impulseProdBound G B)))
  rcases le_total τ t with hτt | htτ
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hCS _ (sub_nonneg.mpr hτt)
        ((sub_le_self _ hτ.1).trans (ht.trans (Nat.le_ceil _)))).trans (le_max_left _ _))
        hΦ_le (norm_nonneg _) (zero_le_one.trans (le_max_right CS 1)))
  · rw [S.realOperator_of_nonpos (sub_nonpos.mpr htτ), id_apply]
    calc ‖impulseProd G B (fun i ↦ τ < G.tau i ∧ P i) (f τ)‖
        ≤ 1 * (impulseProdBound G B * max Mf 0) := by linarith
      _ ≤ max CS 1 * (impulseProdBound G B * max Mf 0) :=
          mul_le_mul_of_nonneg_right (le_max_right CS 1) hΦ_nn
lemma intervalIntegrable_semigroup_impulseProd_f [CompleteSpace X]
    (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega))
    (P : Fin G.numImpulses → Prop) [DecidablePred P] {a b t : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ G.omega) (ht : t ≤ G.omega) :
    IntervalIntegrable (fun τ ↦ S.realOperator (t - τ)
      (impulseProd G B (fun i ↦ τ < G.tau i ∧ P i) (f τ))) volume a b := by
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨CS, _, hCS_bound⟩ := exists_norm_realOperator_le_of_le_natCast S ⌈G.omega⌉₊
  refine intervalIntegrable_of_open_piecewise G
    (C := max CS 1 * (impulseProdBound G B * max Mf0 0)) (fun j ↦ ?_)
    (fun τ hτ ↦ norm_semigroup_impulseProd_f_le G S B hMf0 hCS_bound P ht hτ) ha0 hab hb
  let Pj : X →L[ℝ] X := impulseProd G B (fun i ↦ j.val ≤ i.val ∧ P i)
  have hsub : Ioo (G.node j.castSucc) (G.node j.succ) ⊆ Icc 0 G.omega :=
    Ioo_subset_Icc_self.trans fun x hx ↦
      ⟨(G.node_mem_Icc j.castSucc).1.trans hx.1, hx.2.trans (G.node_mem_Icc j.succ).2⟩
  have hΦ : ContinuousOn (fun τ ↦ impulseProd G B (fun i ↦ τ < G.tau i ∧ P i) (f τ))
      (Ioo (G.node j.castSucc) (G.node j.succ)) :=
    (Pj.continuous.comp_continuousOn (hf.mono hsub)).congr fun τ hτ ↦ by
      dsimp only [Pj, Function.comp_apply]
      rw [impulseProd_congr G B (fun i ↦ and_congr_left fun _ ↦ open_interval_gt_tau_iff G j hτ i)]
  exact (continuous_realOperator_eval S).comp_continuousOn
    ((continuous_const.sub continuous_id).continuousOn.prodMk hΦ)
lemma piecewiseContOn_of_mildSolOn [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega))
    {y : ℝ → X} (hy : IsLinearImpulsiveMildSolOn G S B d f y) :
    ∃ z : PiecewiseContOn G X, ∀ t ∈ Icc 0 G.omega, y t = z t := by
  rw [isLinearImpulsiveMildSolOn_iff] at hy
  let y_form : ℝ → X := fun t ↦ S.realOperator t (impulseProd G B (fun i ↦ G.tau i < t) (y 0)) +
    (∫ τ in (0 : ℝ)..t,
      S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (f τ))) +
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), S.realOperator (t - G.tau i)
        (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i))
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨CS, _, hCS_bound⟩ := exists_norm_realOperator_le_of_le_natCast S ⌈G.omega⌉₊
  have hpiece_lt : ∀ (k : Fin (G.numImpulses + 1)) {t : ℝ}, t ∈ G.pieceSet k →
      ∀ i : Fin G.numImpulses, G.tau i < t ↔ i.val < k.val := by
    intro k t ht i; constructor
    · intro hlt; by_contra hge; push Not at hge
      have hle : G.node k.succ ≤ G.node i.castSucc.succ :=
        G.node_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [G.node_succ_castSucc] at hle
      have ht_le : t ≤ G.node k.succ := by
        by_cases hk0 : k = 0
        · subst hk0; rw [G.pieceSet_zero] at ht; exact ht.2
        · rw [G.pieceSet_of_ne_zero hk0] at ht; exact ht.2
      linarith
    · intro hlt
      have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0] at hlt; exact Nat.not_lt_zero _ hlt
      rw [G.pieceSet_of_ne_zero hk0] at ht
      have hle : G.node i.castSucc.succ ≤ G.node k.castSucc :=
        G.node_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [G.node_succ_castSucc] at hle; exact hle.trans_lt ht.1
  have hpiece_approx : ∀ k : Fin (G.numImpulses + 1),
      ∃ g : ℝ → X, ContinuousOn g (Icc (G.node k.castSucc) (G.node k.succ)) ∧
        ∀ t ∈ G.pieceSet k, y_form t = g t := by
    intro k
    let a := G.node k.castSucc; let b := G.node k.succ
    let Ik : Finset (Fin G.numImpulses) := Finset.univ.filter (fun i ↦ i.val < k.val)
    let w : Fin G.numImpulses → X :=
      fun i ↦ impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ j.val < k.val) (d i)
    let Φ : ℝ → X := fun τ ↦ impulseProd G B (fun i ↦ τ < G.tau i ∧ i.val < k.val) (f τ)
    let g : ℝ → X := fun t ↦ S.realOperator t (impulseProd G B (fun i ↦ i.val < k.val) (y 0)) +
      (∫ τ in (0 : ℝ)..t, S.realOperator (t - τ) (Φ τ)) + ∑ i ∈ Ik, S.realOperator (t - G.tau i)
        (w i)
    have hab_icc : Icc a b ⊆ Icc 0 G.omega := fun s hs ↦
      ⟨(G.node_mem_Icc k.castSucc).1.trans hs.1, hs.2.trans (G.node_mem_Icc k.succ).2⟩
    set Bnd : ℝ := max CS 1 * (impulseProdBound G B * max Mf0 0)
    have h_op_bdd : ∀ t ∈ Icc a b, ∀ τ ∈ Icc 0 G.omega, ‖S.realOperator (t - τ) (Φ τ)‖ ≤ Bnd :=
      fun t ht τ hτ ↦ norm_semigroup_impulseProd_f_le G S B hMf0 hCS_bound _ (hab_icc ht).2 hτ
    have h_int_full : ∀ t ∈ Icc a b,
        IntervalIntegrable (fun τ ↦ S.realOperator (t - τ) (Φ τ)) volume 0 G.omega := fun t ht ↦
      intervalIntegrable_semigroup_impulseProd_f G S B hf
        (fun i ↦ i.val < k.val) le_rfl G.omega_pos.le le_rfl (hab_icc ht).2
    have hint_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, S.realOperator (t - τ) (Φ τ))
        (Icc a b) := by
      rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε; have ht₀_icc := hab_icc ht₀
      have hsub0 : uIcc 0 t₀ ⊆ uIcc 0 G.omega := by
        rw [uIcc_of_le ht₀_icc.1, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_right ht₀_icc.2
      have hBnd1_pos : 0 < Bnd + 1 := by
        linarith [mul_nonneg (zero_le_one.trans (le_max_right CS 1))
          (mul_nonneg (zero_le_one.trans (one_le_impulseProdBound G B)) (le_max_right Mf0 0))]
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bnd)
          (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun t ht ↦ by
            rw [uIoc_of_le ht₀_icc.1]
            exact ((h_int_full t ht).mono_set hsub0).1.aestronglyMeasurable)
          (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun t ht ↦
            ae_of_all _ fun τ hτ ↦ by
              rw [uIoc_of_le ht₀_icc.1] at hτ
              exact h_op_bdd t ht τ ⟨hτ.1.le, hτ.2.trans ht₀_icc.2⟩)
          intervalIntegrable_const
          (ae_of_all _ fun τ _ ↦ ((continuous_realOperator_eval S).comp
            ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousAt.tendsto
            |>.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, S.realOperator (t - τ) (Φ τ))
            (𝓝[Icc a b] t₀) (𝓝 (∫ τ in (0 : ℝ)..t₀, S.realOperator (t₀ - τ) (Φ τ))))
        (ε / 2) (half_pos hε)
      refine ⟨min δ₁ ((ε / 2) / (Bnd + 1)),
        lt_min hδ₁_pos (div_pos (half_pos hε) hBnd1_pos), fun t ht hdist ↦ ?_⟩
      have hsub1 : uIcc t₀ t ⊆ Icc 0 G.omega := by
        rw [← uIcc_of_le G.omega_pos.le]
        exact uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ht₀_icc)) (mem_uIcc.mpr (Or.inl (hab_icc ht)))
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((h_int_full t ht).mono_set hsub0) ((h_int_full t ht).mono_set
          (by rwa [uIcc_of_le G.omega_pos.le]))
      rw [dist_eq_norm, ← hadj, add_sub_right_comm]
      have hd2 : |t - t₀| < (ε / 2) / (Bnd + 1) := by
        simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
      have htail : ‖∫ τ in t₀..t, S.realOperator (t - τ) (Φ τ)‖ < ε / 2 := calc
        ‖∫ τ in t₀..t, S.realOperator (t - τ) (Φ τ)‖ ≤ (Bnd + 1) * |t - t₀| :=
          (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
            h_op_bdd t ht τ (hsub1 (uIoc_subset_uIcc hτ))).trans
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        _ < (Bnd + 1) * ((ε / 2) / (Bnd + 1)) := mul_lt_mul_of_pos_left hd2 hBnd1_pos
        _ = ε / 2 := mul_div_cancel₀ _ hBnd1_pos.ne'
      exact (norm_add_le _ _).trans_lt (by
        rw [← dist_eq_norm, ← add_halves ε]
        exact add_lt_add (hδ₁ ht (hdist.trans_le (min_le_left _ _))) htail)
    refine ⟨g, ((S.continuous_realOperator_apply _).continuousOn.add hint_cont).add ?_, ?_⟩
    · induction Ik using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((S.continuous_realOperator_apply (w i)).comp
          (continuous_id.sub continuous_const)).continuousOn.add ih
    · intro t ht
      have hfilt : Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < t) = Ik := by
        ext i; simp [Ik, hpiece_lt k ht i]
      simp only [y_form, g, Φ, w, hfilt]
      rw [impulseProd_congr G B (fun i ↦ hpiece_lt k ht i),
        intervalIntegral.integral_congr fun τ _ ↦ congrArg (S.realOperator (t - τ))
          (DFunLike.congr_fun
            (impulseProd_congr G B (fun i ↦ and_congr_right fun _ ↦ hpiece_lt k ht i)) (f τ)),
        Finset.sum_congr rfl fun i _ ↦ congrArg (S.realOperator (t - G.tau i)) (DFunLike.congr_fun
            (impulseProd_congr G B (fun j ↦ and_congr_right fun _ ↦ hpiece_lt k ht j)) (d i))]
  choose g hg_cont hg_eq using hpiece_approx
  refine ⟨PiecewiseContOn.ofPiecewise y_form
    (fun k ↦ ((hg_cont k).mono (by
      by_cases hk0 : k = 0
      · subst hk0; rw [G.pieceSet_zero]; exact Subset.rfl
      · rw [G.pieceSet_of_ne_zero hk0]; exact Ioc_subset_Icc_self)).congr (hg_eq k))
    (fun k hk ↦ ?_),
    fun t ht ↦ (hy t ht).trans (PiecewiseContOn.ofPiecewise_apply_of_mem y_form _ _ ht).symm⟩
  have hab := G.node_strictMono (Fin.castSucc_lt_succ (i := k))
  refine ⟨g k (G.node k.castSucc), ?_⟩
  have hnhds : 𝓝[>] (G.node k.castSucc) ≤
      𝓝[Icc (G.node k.castSucc) (G.node k.succ)] (G.node k.castSucc) := by
    rw [nhdsWithin_le_iff, mem_nhdsWithin]
    exact ⟨Iio (G.node k.succ), isOpen_Iio, hab, fun s hs ↦ ⟨hs.2.le, hs.1.le⟩⟩
  refine ((hg_cont k (G.node k.castSucc) (left_mem_Icc.mpr hab.le)).mono_left hnhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  exact (hg_eq k s (by rw [G.pieceSet_of_ne_zero hk]; exact ⟨hs.1, hs.2.le⟩)).symm
lemma periodicImpulseProd_shift_to_bound
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (hm : 0 < G.numImpulses)
    {t : ℝ} (_ht : 0 ≤ t) (Q₁ Q₁' : ℕ → Prop) [DecidablePred Q₁] [DecidablePred Q₁']
    (hQ₁ : ∀ j, Q₁ (j + G.numImpulses) ↔ Q₁' j) :
    periodicImpulseProd G B (periodicBoundIdx G t + G.numImpulses + 1)
      (fun l ↦ Q₁ l ∧ (0 < G.numImpulses ∧ G.omega < periodicImpulseTime G l ∧
        periodicImpulseTime G l < t + G.omega)) =
    periodicImpulseProd G B (periodicBoundIdx G t) (fun j ↦ Q₁' j ∧ hasPeriodicImpulse G j t) := by
  classical
  have hshift := periodicImpulseProd_shift_add_numImpulses G B hm (periodicBoundIdx G t + 1)
    (fun l ↦ Q₁ l ∧ (0 < G.numImpulses ∧ G.omega < periodicImpulseTime G l ∧
      periodicImpulseTime G l < t + G.omega))
    (fun l hl ↦ by
      have hgt : G.omega < periodicImpulseTime G l := hl.2.2.1
      by_contra hlt_m; push Not at hlt_m
      have := (periodicImpulseTime_lt_omega_iff G l).mpr hlt_m
      linarith [periodicImpulseTime_pos G l])
  have hbound := periodicImpulseProd_eq_of_bound G B
    (Q := fun j ↦ Q₁ (j + G.numImpulses) ∧ (0 < G.numImpulses ∧
      G.omega < periodicImpulseTime G (j + G.numImpulses) ∧
      periodicImpulseTime G (j + G.numImpulses) < t + G.omega))
    (fun j hj ↦ Nat.lt_succ_of_lt (lt_periodicBoundIdx_of_hasPeriodicImpulse G (t := t) (by
      have h2 := hj.2.2.2; rw [periodicImpulseTime_add_numImpulses G hm] at h2
      exact ⟨hm, by linarith⟩)))
    (fun j hj ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G (t := t) (by
      have h2 := hj.2.2.2; rw [periodicImpulseTime_add_numImpulses G hm] at h2
      exact ⟨hm, by linarith⟩))
  rw [show periodicBoundIdx G t + G.numImpulses + 1 = (periodicBoundIdx G t + 1) + G.numImpulses
    by omega, hshift, hbound]
  refine periodicImpulseProd_congr G B (periodicBoundIdx G t) fun j ↦ ?_
  rw [hQ₁ j, hasPeriodicImpulse_iff, periodicImpulseTime_add_numImpulses G hm]
  exact ⟨fun ⟨hq, _, _, hlt⟩ ↦ ⟨hq, hm, by linarith⟩,
    fun ⟨hq, _, hlt⟩ ↦ ⟨hq, hm, by linarith [periodicImpulseTime_pos G j], by linarith⟩⟩
lemma semigroup_periodicImpulseProd_rho_comm (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (ρ : X ≃L[ℂ] X) (hSρ : CommutesSemigroupRho S ρ) (hBρ : CommutesImpulseRho G B ρ)
    (M : ℕ) (Q : ℕ → Prop) [DecidablePred Q] {s : ℝ} (hs : 0 ≤ s) (v : X) :
    S.realOperator s (periodicImpulseProd G B M Q (ρ v)) =
      ρ (S.realOperator s (periodicImpulseProd G B M Q v)) := by
  have h1 := DFunLike.congr_fun (hSρ s hs) (periodicImpulseProd G B M Q v)
  have h2 := DFunLike.congr_fun (commute_periodicImpulseProd G B M Q hBρ) v
  simp only [comp_apply] at h1 h2; exact (congrArg (S.realOperator s) h2.symm).trans h1.symm

/-- **Lemma 2.2 (endpoint form)**: Under `(A1)–(A3)`, a mild solution `y` on
`[0, ∞)` of the homogeneous linear impulsive evolution equation belongs to `\Phi_{\omega, \rho}`
if and only if `y(\omega) = \rho(y(0))`. -/
theorem isOmegaRhoPeriodic_homLinear_iff_endpoint [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ) {y : ℝ → X} (hy : IsHomLinearImpulsiveMildSol G S B d ρ y) :
    y ∈ PhiOmegaRho G ρ ↔ y G.omega = ρ (y 0) := by
  constructor
  · intro hy_mem; simpa [zero_add] using hy_mem.2 0 le_rfl
  · intro hend; classical
    have hper : IsOmegaRhoPeriodic G.omega ρ y := by
      intro t ht
      by_cases hm : 0 < G.numImpulses
      · have hmono := periodicImpulseTime_strictMono_of_pos G hm
        have hne_w := periodicImpulseTime_ne_omega_of_pos G hm
        let M : ℕ := periodicBoundIdx G t + G.numImpulses + 1
        have hM_tw : ∀ k, hasPeriodicImpulse G k (t + G.omega) → k < M := fun k hk ↦ by
          rcases lt_or_ge k G.numImpulses with hk_lt | hk_ge
          · dsimp only [M]; omega
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
            have h1 := hk.2; rw [Nat.add_comm, periodicImpulseTime_add_numImpulses G hm] at h1
            have := lt_periodicBoundIdx_of_hasPeriodicImpulse G (t := t) (k := j) ⟨hm, by linarith⟩
            dsimp only [M]; omega
        have hM_w : ∀ k, hasPeriodicImpulse G k G.omega → k < M := fun k hk ↦
          (lt_periodicBoundIdx_of_hasPeriodicImpulse G hk).trans_le (by
            dsimp only [M]
            simp only [periodicBoundIdx_def, div_self G.omega_pos.ne', Nat.ceil_one]
            nlinarith [Nat.zero_le (Nat.ceil (t / G.omega))])
        have hsplit_w : ∀ (Q₁ : ℕ → Prop) [DecidablePred Q₁], (∀ j, Q₁ (j + G.numImpulses)) →
            periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l (t + G.omega)) =
            (periodicImpulseProd G B (periodicBoundIdx G t) (fun j ↦ hasPeriodicImpulse G j t)).comp
              (periodicImpulseProd G B (periodicBoundIdx G G.omega)
                (fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l G.omega)) := by
          intro Q₁ _ hQ₁
          rw [periodicImpulseProd_eq_of_bound G B
                (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2)
                (fun l hl ↦ hM_tw l hl.2),
              ← periodicImpulseProd_comp_of_ordered G B M
                (Q := fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l (t + G.omega))
                (Q₁ := fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l G.omega)
                (Q₂ := fun l ↦ Q₁ l ∧ (0 < G.numImpulses ∧ G.omega < periodicImpulseTime G l ∧
                  periodicImpulseTime G l < t + G.omega))
                (fun l ↦ ⟨fun ⟨h1, _, h2⟩ ↦ (lt_or_gt_of_ne (hne_w l)).imp
                    (fun hlw ↦ ⟨h1, hm, hlw⟩) (fun hwl ↦ ⟨h1, hm, hwl, h2⟩), by
                  rintro (⟨h1, _, hlw⟩ | ⟨h1, _, hwl, h2⟩)
                  · exact ⟨h1, hm, by linarith⟩
                  · exact ⟨h1, hm, h2⟩⟩)
                (fun i j hi hj ↦ hmono.lt_iff_lt.mp (hi.2.2.trans hj.2.2.1))]
          exact congrArg₂ ContinuousLinearMap.comp
            ((periodicImpulseProd_shift_to_bound G B hm ht Q₁ (fun _ ↦ True)
              (fun j ↦ ⟨fun _ ↦ trivial, fun _ ↦ hQ₁ j⟩)).trans
              (periodicImpulseProd_congr G B _ fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩))
            (periodicImpulseProd_eq_of_bound G B (fun l hl ↦ hM_w l hl.2)
              (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2))
        have hprod0 : periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
            (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) =
            (periodicImpulseProd G B (periodicBoundIdx G t) (fun j ↦ hasPeriodicImpulse G j t)).comp
              (impulseProd G B (fun _ ↦ True)) := by
          rw [periodicImpulseProd_congr G B _ (Q₁ := fun l ↦ hasPeriodicImpulse G l (t + G.omega))
              (Q₂ := fun l ↦ True ∧ hasPeriodicImpulse G l (t + G.omega))
              (fun l ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩),
            hsplit_w (fun _ ↦ True) (fun _ ↦ trivial)]
          exact congrArg _ (periodicImpulseProd_eq_impulseProd_of_le_omega G B G.omega _ _ fun k ↦
            ⟨fun ⟨_, hk⟩ ↦ ⟨⟨k, (periodicImpulseTime_lt_omega_iff G k).mp hk.2⟩, rfl, trivial⟩,
              fun ⟨i, hi, _⟩ ↦ hi ▸
                ⟨trivial, hm, (periodicImpulseTime_lt_omega_iff G i.val).mpr i.isLt⟩⟩)
        have hy_w := mildSolOn_omega_eq G S B d (homLinear_isLinearImpulsiveMildSolOn G S B d ρ hy)
        simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero] at hy_w
        have hS_tw_eq : (Finset.range (periodicBoundIdx G (t + G.omega))).filter
              (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) =
            (Finset.range M).filter (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨_, hk⟩ ↦ ⟨hM_tw k hk, hk⟩,
            fun ⟨_, hk⟩ ↦ ⟨lt_periodicBoundIdx_of_hasPeriodicImpulse G hk, hk⟩⟩
        have hcomm_w := DFunLike.congr_fun (commute_periodicImpulseProd G B (periodicBoundIdx G t)
          (fun j ↦ hasPeriodicImpulse G j t) (hSB G.omega G.omega_pos.le))
          ((impulseProd G B (fun _ ↦ True)) (y 0))
        simp only [comp_apply] at hcomm_w
        rw [hy (t + G.omega) (by linarith [G.omega_pos]), hprod0, comp_apply,
          S.realOperator_add_apply t G.omega ht G.omega_pos.le, hcomm_w,
          hS_tw_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun k ↦ k < G.numImpulses),
          hy t ht, map_add ρ,
          ← semigroup_periodicImpulseProd_rho_comm G S B ρ hSρ hBρ (periodicBoundIdx G t) _ ht
            (y 0),
          ← hend, hy_w, map_add (periodicImpulseProd G B (periodicBoundIdx G t) _),
          map_add (S.realOperator t)]
        rw [add_assoc]
        congr 1; congr 1
        · rw [map_sum, map_sum]
          refine Finset.sum_bij
            (fun k hk ↦ (⟨k, (Finset.mem_filter.mp hk).2⟩ : Fin G.numImpulses))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun r _ ↦ ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (by have := r.isLt; dsimp only [M]; omega), ⟨hm, (by
                rw [periodicImpulseTime_of_lt G r.isLt]; linarith [G.tau_lt_omega r])⟩⟩,
              r.isLt⟩, Fin.ext rfl⟩) (fun k hk ↦ ?_)
          have hk_lt := (Finset.mem_filter.mp hk).2
          have hseq_k := periodicImpulseTime_of_lt G hk_lt
          have hwt_nn : 0 ≤ G.omega - G.tau ⟨k, hk_lt⟩ := sub_nonneg.mpr (G.tau_lt_omega _).le
          rw [periodicImpulseJump_of_lt G d ρ hk_lt,
            hsplit_w (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l)) (fun j ↦ ⟨hm, (by
              rw [periodicImpulseTime_add_numImpulses G hm]
              linarith [periodicImpulseTime_pos G j, hseq_k, G.tau_lt_omega ⟨k, hk_lt⟩])⟩),
            periodicImpulseProd_eq_impulseProd_of_le_omega G B G.omega
              (fun r' ↦ G.tau ⟨k, hk_lt⟩ < G.tau r') _ (fun l ↦ ⟨fun ⟨hkl, hlw⟩ ↦ (by
                  have hl_lt := (periodicImpulseTime_lt_omega_iff G l).mp hlw.2
                  have h1 := hkl.2; rw [hseq_k, periodicImpulseTime_of_lt G hl_lt] at h1
                  exact ⟨⟨l, hl_lt⟩, rfl, h1⟩),
                 fun ⟨r', hr', hkr⟩ ↦ hr' ▸
                  ⟨⟨hm, by rwa [hseq_k, periodicImpulseTime_of_lt G r'.isLt]⟩,
                   ⟨hm, (periodicImpulseTime_lt_omega_iff G r'.val).mpr r'.isLt⟩⟩⟩),
            comp_apply,
            show t + G.omega - periodicImpulseTime G k = t + (G.omega - G.tau ⟨k, hk_lt⟩) by
              rw [hseq_k]; ring,
            S.realOperator_add_apply t _ ht hwt_nn]
          exact congrArg (S.realOperator t) (DFunLike.congr_fun
            (commute_periodicImpulseProd G B (periodicBoundIdx G t)
              (fun j ↦ hasPeriodicImpulse G j t) (hSB _ hwt_nn)) _)
        · rw [map_sum]
          refine Finset.sum_bij
            (t := (Finset.range (periodicBoundIdx G t)).filter (fun j ↦ hasPeriodicImpulse G j t))
            (fun k _ ↦ k - G.numImpulses)
            (fun k hk ↦ by
              rw [Finset.mem_filter] at hk
              obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk.2)
              have h1 := (Finset.mem_filter.mp hk.1).2.2
              rw [Nat.add_comm, periodicImpulseTime_add_numImpulses G hm] at h1
              rw [Nat.add_sub_cancel_left]
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (lt_periodicBoundIdx_of_hasPeriodicImpulse G ⟨hm, by linarith⟩), ⟨hm, by linarith⟩⟩)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              have h1 := not_lt.mp (Finset.mem_filter.mp hk₁).2
              have h2 := not_lt.mp (Finset.mem_filter.mp hk₂).2; omega)
            (fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              exact ⟨j + G.numImpulses, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj.1; dsimp only [M]; omega),
                  ⟨hm, (by rw [periodicImpulseTime_add_numImpulses G hm]; linarith [hj.2.2])⟩⟩,
                by omega⟩, Nat.add_sub_cancel j _⟩)
            (fun k hk ↦ ?_)
          rw [Finset.mem_filter] at hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk.2)
          have h1 := (Finset.mem_filter.mp hk.1).2.2
          rw [Nat.add_comm, periodicImpulseTime_add_numImpulses G hm] at h1
          rw [Nat.add_sub_cancel_left, Nat.add_comm G.numImpulses j,
            show t + G.omega - periodicImpulseTime G (j + G.numImpulses) =
              t - periodicImpulseTime G j by rw [periodicImpulseTime_add_numImpulses G hm]; ring,
            show periodicImpulseJump G d ρ (j + G.numImpulses) =
              ρ (periodicImpulseJump G d ρ j) by
              simp only [periodicImpulseJump_def, hm, ↓reduceDIte, Nat.add_div_right _ hm,
                Nat.add_mod_right, pow_succ']
              rfl,
            (periodicImpulseProd_eq_of_bound G B
              (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2)
              (fun l hl ↦ hM_tw l hl.2)).trans
              ((periodicImpulseProd_congr G B M fun l ↦
                ⟨fun ⟨ha, _, hb⟩ ↦ by
                  have ha2 := ha.2
                  rw [periodicImpulseTime_add_numImpulses G hm] at ha2
                  exact ⟨ha, hm, by linarith [ha2, periodicImpulseTime_pos G j], hb⟩,
                 fun ⟨ha, _, _, hb⟩ ↦ ⟨ha, ⟨hm, hb⟩⟩⟩).trans
              (periodicImpulseProd_shift_to_bound G B hm ht
                (Q₁ := fun l ↦ hasPeriodicImpulse G (j + G.numImpulses) (periodicImpulseTime G l))
                (Q₁' := fun l' ↦ hasPeriodicImpulse G j (periodicImpulseTime G l'))
                fun l' ↦ ⟨fun ⟨_, h1⟩ ↦ by
                    rw [periodicImpulseTime_add_numImpulses G hm,
                      periodicImpulseTime_add_numImpulses G hm] at h1
                    exact ⟨hm, by linarith⟩,
                  fun ⟨_, h1⟩ ↦ ⟨hm, by
                    rw [periodicImpulseTime_add_numImpulses G hm,
                      periodicImpulseTime_add_numImpulses G hm]; linarith⟩⟩))]
          exact semigroup_periodicImpulseProd_rho_comm G S B ρ hSρ hBρ
            (periodicBoundIdx G t) _ (s := t - periodicImpulseTime G j) (by linarith) _
      · have hno : ∀ s k, ¬ hasPeriodicImpulse G k s := fun _ _ h ↦ hm h.1
        have hys : ∀ s ≥ 0, y s = S.realOperator s (y 0) := fun s hs ↦ by
          have hfilt : (Finset.range (periodicBoundIdx G s)).filter
              (fun k ↦ hasPeriodicImpulse G k s) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun k _ ↦ hno s k
          rw [hy s hs]
          simp only [periodicImpulseProd_eq_id_of_forall_not G B _ (hno s), hfilt,
            Finset.sum_empty, add_zero, id_apply]
        rw [hys (t + G.omega) (by linarith [G.omega_pos]),
          S.realOperator_add_apply t G.omega ht G.omega_pos.le,
          ← hys G.omega G.omega_pos.le, hend, hys t ht]
        exact (DFunLike.congr_fun (hSρ t ht) (y 0)).symm
    obtain ⟨z₀, hz₀⟩ := piecewiseContOn_of_mildSolOn G S B d continuousOn_const
      (homLinear_isLinearImpulsiveMildSolOn G S B d ρ hy)
    have hpow : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → y (t + (n : ℝ) * G.omega) = (ρ ^ n) (y t) := by
      intro n; induction n with
      | zero => intro t _; simp; rfl
      | succ n ih =>
        intro t ht
        rw [show t + ((n + 1 : ℕ) : ℝ) * G.omega = (t + (n : ℝ) * G.omega) + G.omega by
            push_cast; ring,
          hper _ (add_nonneg ht (mul_nonneg (Nat.cast_nonneg n) G.omega_pos.le)),
          ih t ht, pow_succ']; rfl
    refine ⟨fun n ↦ ⟨{
        toFun := fun s ↦ (ρ ^ n) (z₀ s)
        eq_zero_of_notMem := fun s hs ↦ by rw [z₀.apply_eq_zero_of_notMem hs, map_zero]
        continuousOn_piece := fun k ↦
          (ρ ^ n).continuous.comp_continuousOn (z₀.continuousOn_piece k)
        exists_rightLim := fun k hk ↦ by
          obtain ⟨L, hL⟩ := z₀.exists_rightLim k hk
          exact ⟨(ρ ^ n) L, ((ρ ^ n).continuous.tendsto L).comp hL⟩ },
      fun t ht ↦ by rw [hpow n t ht.1, hz₀ t ht]; rfl⟩, hper⟩

/-- **Lemma 2.2 (algebraic monodromy form)**: Under `(A1)–(A3)`, a mild solution
`y` on `[0, ∞)` of the homogeneous linear impulsive evolution equation belongs to
`\Phi_{\omega, \rho}` if and only if
`monodromyOp G S B ρ (y 0) = ∑ i, S.realOperator (ω - τ_i) (impulseProd G B (τ_i < τ_j) (d i))`. -/
theorem isOmegaRhoPeriodic_homLinear_iff_algebraic [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ) {y : ℝ → X} (hy : IsHomLinearImpulsiveMildSol G S B d ρ y) :
    y ∈ PhiOmegaRho G ρ ↔ monodromyOp G S B ρ (y 0) =
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
            (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)) := by
  rw [isOmegaRhoPeriodic_homLinear_iff_endpoint G S B d ρ hSB hSρ hBρ hy]
  have hy_w := mildSolOn_omega_eq G S B d (homLinear_isLinearImpulsiveMildSolOn G S B d ρ hy)
  simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero] at hy_w
  rw [monodromyOp_def]; simp only [sub_apply, comp_apply]
  change y G.omega = ρ (y 0) ↔
    ρ (y 0) - S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y 0)) = _
  rw [hy_w]; exact ⟨fun h ↦ by rw [← h, add_sub_cancel_left], fun h ↦ by rw [← h]; abel⟩

/-- **Lemma 2.2 (existential monodromy form)**: Under `(A1)–(A3)`, there exists an
$(\omega, \rho)$-periodic mild solution $y \in \Phi_{\omega, \rho}$ of the homogeneous linear
impulsive evolution equation on $[0, \infty)$ if and only if there exists an initial value
$y_0 \in X$ solving the monodromy equation
`monodromyOp G S B ρ y₀ = ∑ i, S.realOperator (ω - τ_i) (impulseProd G B (τ_i < τ_j) (d i))`. -/
theorem exists_omegaRhoPeriodic_homLinear_iff [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ) :
    (∃ y : ℝ → X, IsHomLinearImpulsiveMildSol G S B d ρ y ∧ y ∈ PhiOmegaRho G ρ) ↔
      ∃ y₀ : X, monodromyOp G S B ρ y₀ =
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)) := by
  constructor
  · rintro ⟨y, hy_sol, hy_phi⟩
    exact ⟨y 0, (isOmegaRhoPeriodic_homLinear_iff_algebraic G S B d ρ hSB hSρ hBρ hy_sol).mp
      hy_phi⟩
  · rintro ⟨y₀, hy₀⟩
    let y : ℝ → X := fun t ↦
      S.realOperator t
        (periodicImpulseProd G B (periodicBoundIdx G t) (fun k ↦ hasPeriodicImpulse G k t) y₀) +
      ∑ k ∈ (Finset.range (periodicBoundIdx G t)).filter (fun k ↦ hasPeriodicImpulse G k t),
        S.realOperator (t - periodicImpulseTime G k)
          (periodicImpulseProd G B (periodicBoundIdx G t)
            (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧ hasPeriodicImpulse G l t)
            (periodicImpulseJump G d ρ k))
    have hno0 : ∀ k, ¬ hasPeriodicImpulse G k 0 := fun k h ↦
      not_lt_of_ge (periodicImpulseTime_pos G k).le h.2
    have hfilt0 : (Finset.range (periodicBoundIdx G 0)).filter
        (fun k ↦ hasPeriodicImpulse G k 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ hno0 k
    have hy0_eq : y 0 = y₀ := by
      simp only [y, S.realOperator_zero, periodicImpulseProd_eq_id_of_forall_not G B _ hno0,
        hfilt0, Finset.sum_empty, add_zero, id_apply]
    have hy_sol : IsHomLinearImpulsiveMildSol G S B d ρ y := fun t _ ↦ by
      simp only [y, hy0_eq]
    exact ⟨y, hy_sol,
      (isOmegaRhoPeriodic_homLinear_iff_algebraic G S B d ρ hSB hSρ hBρ hy_sol).mpr
        (hy0_eq.symm ▸ hy₀)⟩

end Papers.arxiv_2203_05110

end
