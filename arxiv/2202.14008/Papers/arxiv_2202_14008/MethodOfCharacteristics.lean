module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Euclidean Method of Characteristics for Crandall's Hamilton–Jacobi Family

This module proves the Euclidean core of the Hamilton–Jacobi test-function construction
(`exists_crandall_hj_family`) via the method of characteristics: given a `C²`
Hamiltonian `H : E × ℝ × E → ℝ` and a `C²` function `φ : E → ℝ` on an open neighborhood `U` of
`0` in `E = EuclideanSpace ℝ (Fin n)` satisfying strict positivity of the Euclidean Aronsson
operator at `0`, there exists a parameter-dependent `C²` family `Ψ : ℝ → E → ℝ` solving the
stationary Hamilton–Jacobi equation `H(x, Ψ ε x, ∇(Ψ ε) x) = H(0, φ 0 - ε, ∇φ 0)` near `0` with
matching value `φ 0 - ε` and gradient at `0`, a uniform strict Hessian gap over `φ` at `0`, and
jointly continuous spatial first and second derivatives.

## Main declarations

- `exists_crandall_hj_family`: existence of the local `C²` Hamilton–Jacobi family `Ψ`
  with strict Hessian gap and jointly continuous spatial gradient and Hessian.

## Source correspondence

- `main.tex` (arXiv:2202.14008v2), Step 2, `\label{lemmacrandall}`
  (citing Crandall 2003, *Arch. Rational Mech. Anal.* 167, Theorem 1): Euclidean core
  `exists_crandall_hj_family`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_14008

/-! ### 1. Autonomous Flow Regularity and Variational Equation -/

section FlowHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- For an autonomous globally `C¹`, globally Lipschitz vector field `V : E → E` on a
finite-dimensional real normed space, the flow `(t, x) ↦ nonautFlow (fun _ ↦ V) (-T) T 0 x t`
is jointly `C¹` on `(-T, T) × E`, with explicit partial derivatives and variational ODE. -/
private lemma autFlow_contDiffOn_and_variational {V : E → E} {T K : ℝ} (hT : 0 < T)
    (hV : ContDiff ℝ 1 V) (hV_lip : ∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖) :
    let F : ℝ → E → E := fun _ ↦ V
    let Φ : ℝ × E → E := fun p ↦ ODE.nonautFlow F (-T) T 0 p.2 p.1
    ContDiffOn ℝ 1 Φ (Ioo (-T) T ×ˢ univ) ∧
    (∀ p ∈ Ioo (-T) T ×ˢ univ,
      HasFDerivAt Φ
        ((ContinuousLinearMap.toSpanSingleton ℝ (V (Φ p))).coprod
          (fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2)) p) ∧
    (∀ x v : E, ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ Φ (s, y)) x v)
        (fderiv ℝ V (Φ (t, x)) (fderiv ℝ (fun y ↦ Φ (t, y)) x v)) t) := by
  intro F Φ
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hTT : -T ≤ T := by linarith
  have hF_cont : ContinuousOn (uncurry F) (Icc (-T) T ×ˢ univ) :=
    (hV.continuous.comp continuous_snd).continuousOn
  have hF_smooth : ∀ τ ∈ Icc (-T) T, ContDiff ℝ ((0 : ℕ∞) + 1) (F τ) := fun _ _ ↦ by
    simpa using hV
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc (-T) T ×ˢ univ) := by
    intro k hk
    have hk' : (k : WithTop ℕ∞) ≤ (1 : WithTop ℕ∞) := by exact_mod_cast hk
    exact ((hV.continuous_iteratedFDeriv hk').comp continuous_snd).continuousOn
  have hF_lip : ∀ τ ∈ Icc (-T) T, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := fun _ _ ↦ hV_lip
  have hpath := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) h0 hF_cont hF_smooth hF_iter hF_lip
  set P : E → C(Icc (-T) T, E) := fun x ↦
    ⟨fun t : Icc (-T) T ↦ ODE.nonautFlow F (-T) T 0 x t,
      (ODE.continuousOn_nonautFlow h0 hF_cont hF_lip x).comp_continuous continuous_subtype_val
        fun t ↦ t.2⟩
  have hP_cd : ContDiff ℝ 1 P := by simpa using hpath
  have hP_fderiv_cont : Continuous (fderiv ℝ P) := hP_cd.continuous_fderiv one_ne_zero
  have hΦ_cont : ContinuousOn Φ (Ioo (-T) T ×ˢ univ) := by
    have hcomp : Continuous (fun p : Icc (-T) T × E ↦ P p.2 p.1) :=
      continuous_eval.comp ((hP_cd.continuous.comp continuous_snd).prodMk continuous_fst)
    have hproj : ContinuousOn (fun p : ℝ × E ↦ (Set.projIcc (-T) T hTT p.1, p.2))
        (Ioo (-T) T ×ˢ univ) :=
      ((continuous_projIcc (h := hTT)).comp continuous_fst).prodMk continuous_snd |>.continuousOn
    refine (hcomp.comp_continuousOn hproj).congr fun p hp ↦ ?_
    simp [P, Φ, Set.projIcc_of_mem hTT (Ioo_subset_Icc_self hp.1)]
  have hD2_eq : ∀ p, ∀ hp : p ∈ Ioo (-T) T ×ˢ univ,
      fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2 =
        (ContinuousMap.evalCLM (R := ℝ) (⟨p.1, Ioo_subset_Icc_self hp.1⟩ : Icc (-T) T) :
          C(Icc (-T) T, E) →L[ℝ] E).comp (fderiv ℝ P p.2) := fun p hp ↦
    ((ContinuousMap.evalCLM (R := ℝ) (⟨p.1, Ioo_subset_Icc_self hp.1⟩ : Icc (-T) T) :
      C(Icc (-T) T, E) →L[ℝ] E).hasFDerivAt.comp p.2
        (hP_cd.differentiable one_ne_zero p.2).hasFDerivAt).fderiv
  have hD2_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2)
      (Ioo (-T) T ×ˢ univ) := by
    rw [continuousOn_clm_apply]; intro v
    have hcomp : Continuous (fun p : Icc (-T) T × E ↦ (fderiv ℝ P p.2 v) p.1) :=
      continuous_eval.comp
        (((hP_fderiv_cont.clm_apply continuous_const).comp continuous_snd).prodMk continuous_fst)
    refine (hcomp.comp_continuousOn (((continuous_projIcc (h := hTT)).comp continuous_fst).prodMk
      continuous_snd).continuousOn).congr fun p hp ↦ ?_
    simp [hD2_eq p hp, Set.projIcc_of_mem hTT (Ioo_subset_Icc_self hp.1)]
  have hD1_cont : ContinuousOn
      (fun p : ℝ × E ↦ ContinuousLinearMap.toSpanSingleton ℝ (V (Φ p))) (Ioo (-T) T ×ˢ univ) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      (hV.continuous.comp_continuousOn hΦ_cont)).congr fun p _ ↦ by
        ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hOpen : IsOpen (Ioo (-T) T ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hhasF : ∀ p ∈ Ioo (-T) T ×ˢ univ,
      HasFDerivAt Φ ((ContinuousLinearMap.toSpanSingleton ℝ (V (Φ p))).coprod
        (fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2)) p := fun p hp ↦
    (hasStrictFDerivAt_uncurry_coprod (u := p) (f := fun t y ↦ Φ (t, y))
      (f₁ := fun t y ↦ ContinuousLinearMap.toSpanSingleton ℝ (V (Φ (t, y))))
      (f₂ := fun t y ↦ fderiv ℝ (fun z ↦ Φ (t, z)) y)
      (Filter.eventually_of_mem (hOpen.mem_nhds hp) fun q hq ↦
        (ODE.hasDerivAt_nonautFlow h0 hF_cont hF_lip q.2 hq.1).hasFDerivAt)
      (Filter.eventually_of_mem (hOpen.mem_nhds hp) fun q hq ↦
        ((ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) h0 (Ioo_subset_Icc_self hq.1)
          hF_smooth hF_iter hF_lip).differentiable (by simp) q.2).hasFDerivAt)
      (hD1_cont.continuousAt (hOpen.mem_nhds hp))
      (hD2_cont.continuousAt (hOpen.mem_nhds hp))).hasFDerivAt
  have hcd : ContDiffOn ℝ 1 Φ (Ioo (-T) T ×ˢ univ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hOpen]
    refine ⟨fun p hp ↦ (hhasF p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ((ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn
      (hD1_cont.prodMk hD2_cont)).congr fun p hp ↦ (hhasF p hp).fderiv
  refine ⟨hcd, hhasF, fun x v t ht ↦ ?_⟩
  have huIcc_sub : ∀ s ∈ Ioo (-T) T, uIcc (0 : ℝ) s ⊆ Ioo (-T) T := fun s hs τ hτ ↦ by
    rw [mem_uIcc] at hτ
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hVΦ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ V (Φ (p.2, p.1))) (univ ×ˢ Ioo (-T) T) :=
    hV.comp_contDiffOn (hcd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p hp ↦ ⟨hp.2, mem_univ _⟩)
  have hD_int : ∀ s ∈ Ioo (-T) T, fderiv ℝ (fun y ↦ Φ (s, y)) x v =
      v + ∫ τ in (0 : ℝ)..s, fderiv ℝ V (Φ (τ, x)) (fderiv ℝ (fun y ↦ Φ (τ, y)) x v) := by
    intro s hs
    have hpar := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := fun y τ ↦ V (Φ (τ, y))) (x₀ := x) (u := univ) Filter.univ_mem (a := 0) (b := s)
      (hVΦ_cd.mono (prod_mono subset_rfl (huIcc_sub s hs)))
    have hsum' : HasFDerivAt (fun y ↦ Φ (s, y))
        (ContinuousLinearMap.id ℝ E + ∫ τ in (0 : ℝ)..s, fderiv ℝ (fun y ↦ V (Φ (τ, y))) x) x :=
      ((hasFDerivAt_id x).add hpar).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        ODE.nonautFlow_eq_integral h0 hF_cont hF_lip y (Ioo_subset_Icc_self hs))
    have hcomp_eq : ∀ τ ∈ Ioo (-T) T, fderiv ℝ (fun y ↦ V (Φ (τ, y))) x =
        (fderiv ℝ V (Φ (τ, x))).comp (fderiv ℝ (fun y ↦ Φ (τ, y)) x) := fun τ hτ ↦
      fderiv_comp x (hV.differentiable one_ne_zero _)
        ((ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) h0 (Ioo_subset_Icc_self hτ)
          hF_smooth hF_iter hF_lip).differentiable (by simp) x)
    have hint_clm : IntervalIntegrable (fun τ ↦ fderiv ℝ (fun y ↦ V (Φ (τ, y))) x)
        MeasureTheory.volume 0 s :=
      ((((hV.continuous_fderiv one_ne_zero).comp_continuousOn
        (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
        ).clm_comp (hD2_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)).mono (huIcc_sub s hs)).congr
        (fun τ hτ ↦ hcomp_eq τ (huIcc_sub s hs hτ)) |>.intervalIntegrable
    have hclm_eval : (∫ τ in (0 : ℝ)..s, fderiv ℝ (fun y ↦ V (Φ (τ, y))) x) v =
        ∫ τ in (0 : ℝ)..s, (fderiv ℝ (fun y ↦ V (Φ (τ, y))) x) v :=
      ((ContinuousLinearMap.apply ℝ E v).intervalIntegral_comp_comm hint_clm).symm
    rw [hsum'.fderiv, add_apply, ContinuousLinearMap.id_apply, hclm_eval]
    exact congrArg (v + ·) (intervalIntegral.integral_congr
      fun τ hτ ↦ by simp [hcomp_eq τ (huIcc_sub s hs hτ)])
  have hg_cont : ContinuousOn
      (fun τ ↦ fderiv ℝ V (Φ (τ, x)) (fderiv ℝ (fun y ↦ Φ (τ, y)) x v)) (Ioo (-T) T) :=
    ((hV.continuous_fderiv one_ne_zero).comp_continuousOn
      (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      ).clm_apply
      ((hD2_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).clm_apply continuousOn_const)
  exact ((intervalIntegral.integral_hasDerivAt_right
    (hg_cont.mono (huIcc_sub t ht)).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo (μ := MeasureTheory.volume) (x := t) ht)
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add v).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hD_int s hs)

end FlowHelpers

/-! ### 2. Characteristic Vector Field, Lagrange Bracket, and Linear Algebra Helpers -/

section CharacteristicHelpers

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev CharState (n : ℕ) := Euc n × ℝ × Euc n

private noncomputable def gradX (H : CharState n → ℝ) (q : CharState n) : Euc n :=
  gradient (fun x ↦ H (x, q.2.1, q.2.2)) q.1

private noncomputable def derivZ (H : CharState n → ℝ) (q : CharState n) : ℝ :=
  deriv (fun s ↦ H (q.1, s, q.2.2)) q.2.1

private noncomputable def gradP (H : CharState n → ℝ) (q : CharState n) : Euc n :=
  gradient (fun ξ ↦ H (q.1, q.2.1, ξ)) q.2.2

private noncomputable def charField (H : CharState n → ℝ) (q : CharState n) : CharState n :=
  (gradP H q, ⟪q.2.2, gradP H q⟫, -gradX H q - derivZ H q • q.2.2)

private lemma fderiv_charState_apply {H : CharState n → ℝ} {q : CharState n}
    (hH : DifferentiableAt ℝ H q) (w : CharState n) :
    fderiv ℝ H q w =
      ⟪gradX H q, w.1⟫ + derivZ H q * w.2.1 + ⟪gradP H q, w.2.2⟫ := by
  have h1 : fderiv ℝ H q (w.1, 0, 0) = ⟪gradX H q, w.1⟫ := by
    have hcomp : HasFDerivAt (fun x ↦ H (x, q.2.1, q.2.2))
        ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Euc n) (ℝ × Euc n))) q.1 :=
      hH.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
    rw [gradX, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hcomp.fderiv]; rfl
  have h2 : fderiv ℝ H q (0, w.2.1, 0) = derivZ H q * w.2.1 := by
    have hcomp : HasDerivAt (fun s ↦ H (q.1, s, q.2.2)) (fderiv ℝ H q (0, 1, 0)) q.2.1 :=
      hH.hasFDerivAt.comp_hasDerivAt q.2.1 ((hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
    rw [derivZ, hcomp.deriv,
      show (0, w.2.1, (0 : Euc n)) = w.2.1 • ((0 : Euc n), (1 : ℝ), (0 : Euc n)) by ext <;> simp,
      map_smul, smul_eq_mul, mul_comm]
  have h3 : fderiv ℝ H q (0, 0, w.2.2) = ⟪gradP H q, w.2.2⟫ := by
    let ι : Euc n →L[ℝ] CharState n :=
      (ContinuousLinearMap.inr ℝ (Euc n) (ℝ × Euc n)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc n))
    have hcomp : HasFDerivAt (fun ξ ↦ H (q.1, q.2.1, ξ)) ((fderiv ℝ H q).comp ι) q.2.2 :=
      hH.hasFDerivAt.comp q.2.2 (((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2.2))
        ).congr_fderiv (by ext v <;> simp [ι]))
    rw [gradP, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hcomp.fderiv]
    simp [ι]
  have hdecomp : w = (w.1, 0, 0) + (0, w.2.1, 0) + (0, 0, w.2.2) := by ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, h1, h2, h3]

private lemma contDiffOn_charField {U : Set (Euc n)} (hU : IsOpen U) {H : CharState n → ℝ}
    (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ))) :
    ContDiffOn ℝ 1 (gradX H) (U ×ˢ (univ ×ˢ univ)) ∧
    ContDiffOn ℝ 1 (derivZ H) (U ×ˢ (univ ×ˢ univ)) ∧
    ContDiffOn ℝ 1 (gradP H) (U ×ˢ (univ ×ˢ univ)) ∧
    ContDiffOn ℝ 1 (charField H) (U ×ˢ (univ ×ˢ univ)) := by
  have hOpen : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hDf : ContDiffOn ℝ 1 (fderiv ℝ H) (U ×ˢ (univ ×ˢ univ)) :=
    hH.fderiv_of_isOpen hOpen (by norm_num)
  have hX : ContDiffOn ℝ 1 (gradX H) (U ×ˢ (univ ×ˢ univ)) := by
    let L : (CharState n →L[ℝ] ℝ) →L[ℝ] Euc n :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inl ℝ (Euc n) (ℝ × Euc n)).precomp ℝ)
    refine (L.contDiff.comp_contDiffOn hDf).congr fun q hq ↦ ?_
    have hqH := (hH.differentiableOn (by norm_num) q hq).differentiableAt (hOpen.mem_nhds hq)
    have hcomp : HasFDerivAt (fun x ↦ H (x, q.2.1, q.2.2))
        ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Euc n) (ℝ × Euc n))) q.1 :=
      hqH.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
    simp [L, gradX, gradient, hcomp.fderiv]
  have hZ : ContDiffOn ℝ 1 (derivZ H) (U ×ˢ (univ ×ˢ univ)) := by
    let L : (CharState n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ), (0 : Euc n))
    refine (L.contDiff.comp_contDiffOn hDf).congr fun q hq ↦ ?_
    have hqH := (hH.differentiableOn (by norm_num) q hq).differentiableAt (hOpen.mem_nhds hq)
    have hcomp : HasDerivAt (fun s ↦ H (q.1, s, q.2.2)) (fderiv ℝ H q (0, 1, 0)) q.2.1 :=
      hqH.hasFDerivAt.comp_hasDerivAt q.2.1 ((hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
    simp [L, derivZ, hcomp.deriv]
  have hP : ContDiffOn ℝ 1 (gradP H) (U ×ˢ (univ ×ˢ univ)) := by
    let ι : Euc n →L[ℝ] CharState n :=
      (ContinuousLinearMap.inr ℝ (Euc n) (ℝ × Euc n)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc n))
    let L : (CharState n →L[ℝ] ℝ) →L[ℝ] Euc n :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ι.precomp ℝ)
    refine (L.contDiff.comp_contDiffOn hDf).congr fun q hq ↦ ?_
    have hqH := (hH.differentiableOn (by norm_num) q hq).differentiableAt (hOpen.mem_nhds hq)
    have hcomp : HasFDerivAt (fun ξ ↦ H (q.1, q.2.1, ξ)) ((fderiv ℝ H q).comp ι) q.2.2 :=
      hqH.hasFDerivAt.comp q.2.2 (((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2.2))
        ).congr_fderiv (by ext v <;> simp [ι]))
    simp [L, ι, gradP, gradient, hcomp.fderiv]
  have hp : ContDiffOn ℝ 1 (fun q : CharState n ↦ q.2.2) (U ×ˢ (univ ×ˢ univ)) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  exact ⟨hX, hZ, hP, hP.prodMk ((hp.inner ℝ hP).prodMk (hX.neg.sub (hZ.smul hp)))⟩

private lemma hasDerivAt_comp_charField_eq_zero {U : Set (Euc n)} (hU : IsOpen U)
    {H : CharState n → ℝ} (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {γ : ℝ → CharState n} {t : ℝ} (hγ_mem : γ t ∈ U ×ˢ (univ ×ˢ univ))
    (hγ_deriv : HasDerivAt γ (charField H (γ t)) t) :
    HasDerivAt (fun s ↦ H (γ s)) 0 t := by
  have hOpen : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hHd := (hH.differentiableOn (by norm_num) (γ t) hγ_mem).differentiableAt
    (hOpen.mem_nhds hγ_mem)
  have hchain : HasDerivAt (fun s ↦ H (γ s)) (fderiv ℝ H (γ t) (charField H (γ t))) t :=
    hHd.hasFDerivAt.comp_hasDerivAt t hγ_deriv
  have hzero : fderiv ℝ H (γ t) (charField H (γ t)) = 0 := by
    rw [fderiv_charState_apply hHd]
    simp only [charField, inner_sub_right, inner_neg_right, real_inner_smul_right]
    rw [real_inner_comm (gradP H (γ t)) (gradX H (γ t)),
      real_inner_comm (gradP H (γ t)) (γ t).2.2]
    ring
  rwa [hzero] at hchain

private lemma hasDerivAt_lagrangeBracket {U : Set (Euc n)} (hU : IsOpen U)
    {H : CharState n → ℝ} (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {q w : ℝ → CharState n} {t : ℝ}
    (hq_mem : q t ∈ U ×ˢ (univ ×ˢ univ))
    (hq_deriv : HasDerivAt q (charField H (q t)) t)
    (hw_deriv : HasDerivAt w (fderiv ℝ (charField H) (q t) (w t)) t) :
    HasDerivAt (fun s ↦ (w s).2.1 - ⟪(q s).2.2, (w s).1⟫)
      (-derivZ H (q t) * ((w t).2.1 - ⟪(q t).2.2, (w t).1⟫) + fderiv ℝ H (q t) (w t)) t := by
  have hOpen : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hnhds := hOpen.mem_nhds hq_mem
  have hHd := (hH.differentiableOn (by norm_num) (q t) hq_mem).differentiableAt hnhds
  obtain ⟨hX_cd, hZ_cd, hP_cd, _⟩ := contDiffOn_charField hU hH
  have hP_diff := (hP_cd.differentiableOn one_ne_zero (q t) hq_mem).differentiableAt hnhds
  have hX_diff := (hX_cd.differentiableOn one_ne_zero (q t) hq_mem).differentiableAt hnhds
  have hZ_diff := (hZ_cd.differentiableOn one_ne_zero (q t) hq_mem).differentiableAt hnhds
  have hV_fderiv : HasFDerivAt (charField H)
      ((fderiv ℝ (gradP H) (q t)).prod
        (((innerSL ℝ (q t).2.2).comp (fderiv ℝ (gradP H) (q t)) +
            (innerSL ℝ (gradP H (q t))).comp
              ((ContinuousLinearMap.snd ℝ ℝ (Euc n)).comp
                (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n)))).prod
          (-fderiv ℝ (gradX H) (q t) -
            (derivZ H (q t) • ((ContinuousLinearMap.snd ℝ ℝ (Euc n)).comp
                (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n))) +
              (fderiv ℝ (derivZ H) (q t)).smulRight (q t).2.2)))) (q t) := by
    have hp_fd : HasFDerivAt (fun r : CharState n ↦ r.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ (Euc n)).comp
          (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n))) (q t) :=
      hasFDerivAt_snd.comp (q t) hasFDerivAt_snd
    have hinner_fd : HasFDerivAt (fun r : CharState n ↦ ⟪r.2.2, gradP H r⟫)
        ((innerSL ℝ (q t).2.2).comp (fderiv ℝ (gradP H) (q t)) +
          (innerSL ℝ (gradP H (q t))).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Euc n)).comp
              (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n)))) (q t) := by
      refine (hp_fd.inner ℝ hP_diff.hasFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro u; simp [fderivInnerCLM_apply, real_inner_comm]
    exact hP_diff.hasFDerivAt.prodMk
      (hinner_fd.prodMk (hX_diff.hasFDerivAt.neg.sub (hZ_diff.hasFDerivAt.smul hp_fd)))
  have hVw := congrArg (fun L : CharState n →L[ℝ] CharState n ↦ L (w t)) hV_fderiv.fderiv
  have hw1 : HasDerivAt (fun s ↦ (w s).1) (fderiv ℝ (gradP H) (q t) (w t)) t := by
    have h : HasDerivAt (fun s ↦ (w s).1) (fderiv ℝ (charField H) (q t) (w t)).1 t :=
      (ContinuousLinearMap.fst ℝ (Euc n) (ℝ × Euc n)).hasFDerivAt.comp_hasDerivAt t hw_deriv
    simpa only [hVw, ContinuousLinearMap.prod_apply] using h
  have hw21 : HasDerivAt (fun s ↦ (w s).2.1)
      (⟪(q t).2.2, fderiv ℝ (gradP H) (q t) (w t)⟫ + ⟪gradP H (q t), (w t).2.2⟫) t := by
    let π : CharState n →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (Euc n)).comp (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n))
    have h : HasDerivAt (fun s ↦ (w s).2.1) (π (fderiv ℝ (charField H) (q t) (w t))) t :=
      π.hasFDerivAt.comp_hasDerivAt t hw_deriv
    simpa only [π, hVw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
      innerSL_apply_apply] using h
  have hqp : HasDerivAt (fun s ↦ (q s).2.2) (-gradX H (q t) - derivZ H (q t) • (q t).2.2) t := by
    let π : CharState n →L[ℝ] Euc n :=
      (ContinuousLinearMap.snd ℝ ℝ (Euc n)).comp (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n))
    have h : HasDerivAt (fun s ↦ (q s).2.2) (π (charField H (q t))) t :=
      π.hasFDerivAt.comp_hasDerivAt t hq_deriv
    simpa only [π, charField, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] using h
  have hcomb := hw21.sub (hqp.inner ℝ hw1)
  have hval : ⟪(q t).2.2, fderiv ℝ (gradP H) (q t) (w t)⟫ + ⟪gradP H (q t), (w t).2.2⟫ -
        (⟪(q t).2.2, fderiv ℝ (gradP H) (q t) (w t)⟫ +
          ⟪-gradX H (q t) - derivZ H (q t) • (q t).2.2, (w t).1⟫) =
      -derivZ H (q t) * ((w t).2.1 - ⟪(q t).2.2, (w t).1⟫) + fderiv ℝ H (q t) (w t) := by
    rw [fderiv_charState_apply hHd]
    simp only [inner_sub_left, inner_neg_left, real_inner_smul_left]; ring
  rwa [hval] at hcomb

private lemma isInvertible_proj_add_smul_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₀ : E} (he₀ : ‖e₀‖ = 1) {a : ℝ} (ha : a ≠ 0) :
    let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ e₀).smulRight e₀
    let L : E →L[ℝ] E := P + (a • innerSL ℝ e₀).smulRight e₀
    L.IsInvertible := by
  intro P L
  let Linv : E →L[ℝ] E := P + (a⁻¹ • innerSL ℝ e₀).smulRight e₀
  have he_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hinv : ∀ (b c : ℝ), b * c = 1 → ∀ w : E,
      (P + (b • innerSL ℝ e₀).smulRight e₀) ((P + (c • innerSL ℝ e₀).smulRight e₀) w) = w :=
    fun b c hbc w ↦ by
      simp only [P, add_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, inner_add_right, inner_sub_right, real_inner_smul_right, he_inner, mul_one]
      rw [sub_self, zero_add, ← mul_assoc, hbc, one_mul]; abel
  exact ⟨ContinuousLinearEquiv.equivOfInverse L Linv
    (hinv a⁻¹ a (inv_mul_cancel₀ ha)) (hinv a a⁻¹ (mul_inv_cancel₀ ha)), rfl⟩

private lemma schur_quadratic_bound {a b x y : ℝ} (ha : 0 < a) :
    (a / 2) * (x ^ 2 + y ^ 2) ≤ (2 * b ^ 2 / a + a) * x ^ 2 - 2 * b * |x| * |y| + a * y ^ 2 := by
  have h1 : 0 ≤ (a * |y| - 2 * b * |x|) ^ 2 / (2 * a) := by positivity
  have h2 : (a * |y| - 2 * b * |x|) ^ 2 / (2 * a) =
      (a / 2) * y ^ 2 - 2 * b * |x| * |y| + (2 * b ^ 2 / a) * x ^ 2 := by
    have hne : a ≠ 0 := ha.ne'
    calc (a * |y| - 2 * b * |x|) ^ 2 / (2 * a)
        = (a ^ 2 * |y| ^ 2 - 4 * a * b * |x| * |y| + 4 * b ^ 2 * |x| ^ 2) / (2 * a) := by ring
      _ = (a ^ 2 * y ^ 2 - 4 * a * b * |x| * |y| + 4 * b ^ 2 * x ^ 2) / (2 * a) := by
          rw [sq_abs x, sq_abs y]
      _ = (a / 2) * y ^ 2 - 2 * b * |x| * |y| + (2 * b ^ 2 / a) * x ^ 2 := by field_simp; ring
  have h3 : 0 ≤ (a / 2) * x ^ 2 := by positivity
  linarith

private lemma exists_cutoff_charField {U : Set (Euc n)} (hU : IsOpen U) {H : CharState n → ℝ}
    (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ))) {q₀ : CharState n} (hq₀ : q₀.1 ∈ U) :
    ∃ (V : CharState n → CharState n) (r K : ℝ),
      0 < r ∧ ball q₀ r ⊆ U ×ˢ (univ ×ˢ univ) ∧
      ContDiff ℝ 1 V ∧ (∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖) ∧
      (∀ q ∈ ball q₀ r, V q = charField H q) := by
  have hOpen : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hOpen q₀ ⟨hq₀, mem_univ _, mem_univ _⟩
  have hKU : closedBall q₀ (ρ / 2) ⊆ U ×ˢ (univ ×ˢ univ) :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hρsub
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_closedBall q₀ (ρ / 2)).exists_contDiff_cutoff hOpen hKU
  obtain ⟨_, _, _, hV_cd⟩ := contDiffOn_charField hU hH
  let V : CharState n → CharState n := fun q ↦ χ q • charField H q
  have hV_cd_glob : ContDiff ℝ 1 V :=
    hV_cd.contDiff_smul_of_tsupport_subset hOpen (hχ_smooth.of_le (by simp)).contDiffOn hχ_tsupp
  obtain ⟨K, hK_lip⟩ := hV_cd_glob.lipschitzWith_of_hasCompactSupport hχ_cpt.smul_right one_ne_zero
  refine ⟨V, ρ / 2, (K : ℝ), half_pos hρ, ball_subset_closedBall.trans hKU, hV_cd_glob,
    fun x y ↦ by simpa [dist_eq_norm] using hK_lip.dist_le_mul x y, fun q hq ↦ ?_⟩
  have hq1 : χ q = 1 := interior_subset (hχ_one (ball_subset_closedBall hq))
  simp [V, hq1]

private lemma eq_zero_of_hasDerivAt_mul {u c : ℝ → ℝ} {a b M : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (hu_cont : ContinuousOn u (Icc a b)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (c t * u t) t)
    (hc_bound : ∀ t ∈ Ioo a b, |c t| ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    u t = 0 := by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := u) (f' := fun s ↦ c s * u s)
    (δ := 0) (K := M) (ε := 0) h0 hu_cont hu_deriv (by simp [hu0])
    (fun s hs ↦ by
      rw [add_zero, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc_bound s hs) (abs_nonneg _)) t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact norm_le_zero_iff.mp hgr

private lemma contDiffOn_two_and_joint_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ε₁ R₂ : ℝ} {Ψ : ℝ → E → ℝ} {P : ℝ × E → E}
    (hε₁ : 0 < ε₁) (hOpen : IsOpen (Ioo (-ε₁) (2 * ε₁) ×ˢ ball (0 : E) R₂))
    (hP_cd : ContDiffOn ℝ 1 P (Ioo (-ε₁) (2 * ε₁) ×ˢ ball (0 : E) R₂))
    (hgrad : ∀ ε ∈ Icc 0 ε₁, ∀ x ∈ ball (0 : E) R₂,
      HasFDerivAt (Ψ ε) (InnerProductSpace.toDual ℝ E (P (ε, x))) x) :
    (∀ ε ∈ Icc 0 ε₁, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₂)) ∧
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (Ψ p.1) p.2) (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ p.1) x) p.2)
      (Icc 0 ε₁ ×ˢ ball 0 R₂) := by
  let L : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hsub : Icc 0 ε₁ ×ˢ ball (0 : E) R₂ ⊆ Ioo (-ε₁) (2 * ε₁) ×ˢ ball (0 : E) R₂ :=
    prod_mono (fun ε hε ↦ ⟨by linarith [hε.1], by linarith [hε.2]⟩) subset_rfl
  have hLP_cd : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ L (P p)) (Ioo (-ε₁) (2 * ε₁) ×ˢ ball (0 : E) R₂) :=
    L.contDiff.comp_contDiffOn hP_cd
  have hfderiv_eq : ∀ ε ∈ Icc 0 ε₁, ∀ x ∈ ball (0 : E) R₂, fderiv ℝ (Ψ ε) x = L (P (ε, x)) :=
    fun ε hε x hx ↦ (hgrad ε hε x hx).fderiv
  have hC2 : ∀ ε ∈ Icc 0 ε₁, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₂) := fun ε hε ↦ by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hgrad ε hε x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hLP_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun x hx ↦ hsub ⟨hε, hx⟩).congr fun x hx ↦ hfderiv_eq ε hε x hx
  have hC1_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (Ψ p.1) p.2) (Icc 0 ε₁ ×ˢ ball 0 R₂) :=
    (hLP_cd.continuousOn.mono hsub).congr fun p hp ↦ hfderiv_eq p.1 hp.1 p.2 hp.2
  have hDLP_cont : ContinuousOn
      (fun p : ℝ × E ↦ (fderiv ℝ (fun q ↦ L (P q)) p).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (Ioo (-ε₁) (2 * ε₁) ×ˢ ball (0 : E) R₂) :=
    (hLP_cd.continuousOn_fderiv_of_isOpen hOpen le_rfl).clm_comp continuousOn_const
  have hC2_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ p.1) x) p.2)
      (Icc 0 ε₁ ×ˢ ball 0 R₂) := by
    refine (hDLP_cont.mono hsub).congr fun p hp ↦ ?_
    have hD_LP : DifferentiableAt ℝ (fun q : ℝ × E ↦ L (P q)) p :=
      (hLP_cd.differentiableOn one_ne_zero p (hsub hp)).differentiableAt (hOpen.mem_nhds (hsub hp))
    have hslice_fd : HasFDerivAt (fun x : E ↦ L (P (p.1, x)))
        ((fderiv ℝ (fun q ↦ L (P q)) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := by
      have h : HasFDerivAt ((fun q : ℝ × E ↦ L (P q)) ∘ fun x : E ↦ (p.1, x))
          ((fderiv ℝ (fun q ↦ L (P q)) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
        hD_LP.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      exact h
    have hev : (fun x : E ↦ fderiv ℝ (Ψ p.1) x) =ᶠ[𝓝 p.2] (fun x : E ↦ L (P (p.1, x))) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hp.2) fun y hy ↦ hfderiv_eq p.1 hp.1 y hy
    rw [hev.fderiv_eq, hslice_fd.fderiv]
  exact ⟨hC2, hC1_cont, hC2_cont⟩

/-- Conservation of the Hamiltonian `H` along any trajectory of the cutoff flow `Φ` staying inside
`ball q₀ r₀ ⊆ U × ℝ × E` on `uIcc 0 s`. -/
private lemma hamiltonian_const_along_flow {U : Set (Euc n)} (hU : IsOpen U)
    {H : CharState n → ℝ} (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {V : CharState n → CharState n} {q₀ : CharState n} {r₀ T K_V : ℝ}
    (hT : 0 < T) (hball_r₀ : ball q₀ r₀ ⊆ U ×ˢ (univ ×ˢ univ))
    (hV_cd : ContDiff ℝ 1 V) (hV_lip : ∀ x y, ‖V x - V y‖ ≤ K_V * ‖x - y‖)
    (hV_eq : ∀ q ∈ ball q₀ r₀, V q = charField H q)
    (hΦ_cd : ContDiffOn ℝ 1 (fun p : ℝ × CharState n ↦
      ODE.nonautFlow (fun _ ↦ V) (-T) T 0 p.2 p.1) (Ioo (-T) T ×ˢ univ))
    {s : ℝ} {y₀ : CharState n}
    (hy_ball : ∀ τ ∈ uIcc (0 : ℝ) s, ODE.nonautFlow (fun _ ↦ V) (-T) T 0 y₀ τ ∈ ball q₀ r₀)
    (hy_Ioo : ∀ τ ∈ uIcc (0 : ℝ) s, τ ∈ Ioo (-T) T) :
    H (ODE.nonautFlow (fun _ ↦ V) (-T) T 0 y₀ s) = H y₀ := by
  let F_aut : ℝ → CharState n → CharState n := fun _ ↦ V
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hF_cont : ContinuousOn (uncurry F_aut) (Icc (-T) T ×ˢ univ) :=
    (hV_cd.continuous.comp continuous_snd).continuousOn
  have hF_lip : ∀ τ ∈ Icc (-T) T, ∀ x y, ‖F_aut τ x - F_aut τ y‖ ≤ K_V * ‖x - y‖ :=
    fun _ _ ↦ hV_lip
  have hderiv_H : ∀ τ ∈ Ioo (min 0 s) (max 0 s),
      HasDerivAt (fun r ↦ H (ODE.nonautFlow F_aut (-T) T 0 y₀ r) - H y₀) (0 *
        (H (ODE.nonautFlow F_aut (-T) T 0 y₀ τ) - H y₀)) τ := fun τ hτ ↦ by
    have hτu : τ ∈ uIcc 0 s := Ioo_subset_Icc_self hτ
    have hτb := hy_ball τ hτu
    have hγd : HasDerivAt (fun r ↦ ODE.nonautFlow F_aut (-T) T 0 y₀ r)
        (charField H (ODE.nonautFlow F_aut (-T) T 0 y₀ τ)) τ := by
      rw [← hV_eq _ hτb]
      exact ODE.hasDerivAt_nonautFlow h0T hF_cont hF_lip y₀ (hy_Ioo τ hτu)
    simpa only [zero_mul] using
      (hasDerivAt_comp_charField_eq_zero hU hH (hball_r₀ hτb) hγd).sub_const (H y₀)
  have hcont_H : ContinuousOn (fun r ↦ H (ODE.nonautFlow F_aut (-T) T 0 y₀ r) - H y₀)
      (uIcc 0 s) :=
    ((hH.continuousOn.mono hball_r₀).comp
      (hΦ_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hy_Ioo τ hτ, mem_univ _⟩) hy_ball).sub continuousOn_const
  have hzero := eq_zero_of_hasDerivAt_mul (a := min 0 s) (b := max 0 s) (M := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ hcont_H (by simp [ODE.nonautFlow_init F_aut h0T])
    hderiv_H (fun _ _ ↦ by simp) ⟨min_le_right _ _, le_max_right _ _⟩
  exact sub_eq_zero.mp hzero

/-- **Lagrange bracket vanishing along a characteristic**: if `s ↦ Φ(s, init (ε, w))` stays in
`ball q₀ r₀` on `uIcc 0 t₀`, `H(init (ε, w)) = c` on an open set `U_init` containing `(ε, w₀)`,
and the initial Lagrange bracket vanishes at `s = 0`, then it vanishes at `s = t₀`. -/
private lemma lagrangeBracket_eq_zero_at_time {U : Set (Euc n)} (hU : IsOpen U)
    {H : CharState n → ℝ} (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {V : CharState n → CharState n} {q₀ : CharState n} {r₀ T K_V : ℝ}
    (hT : 0 < T) (hball_r₀ : ball q₀ r₀ ⊆ U ×ˢ (univ ×ˢ univ))
    (hV_cd : ContDiff ℝ 1 V) (hV_lip : ∀ x y, ‖V x - V y‖ ≤ K_V * ‖x - y‖)
    (hV_eq : ∀ q ∈ ball q₀ r₀, V q = charField H q)
    {init : ℝ × Euc n → CharState n} {U_init : Set (ℝ × Euc n)} (hU_init : IsOpen U_init)
    (hinit_cd : ContDiffOn ℝ 1 init U_init) {ε c_val t₀ : ℝ} {w₀ dw : Euc n}
    (hw₀_mem : (ε, w₀) ∈ U_init) (hH_init : ∀ w, (ε, w) ∈ U_init → H (init (ε, w)) = c_val)
    (hball : ∀ τ ∈ uIcc (0 : ℝ) t₀,
      ODE.nonautFlow (fun _ ↦ V) (-T) T 0 (init (ε, w₀)) τ ∈ ball q₀ r₀)
    (hIoo : ∀ τ ∈ uIcc (0 : ℝ) t₀, τ ∈ Ioo (-T) T)
    (hinit_br :
      let ds₀ := fderiv ℝ (fun w ↦ init (ε, w)) w₀ dw
      ds₀.2.1 - ⟪(init (ε, w₀)).2.2, ds₀.1⟫ = 0) :
    let Φ : ℝ × CharState n → CharState n := fun p ↦ ODE.nonautFlow (fun _ ↦ V) (-T) T 0 p.2 p.1
    let ds₀ := fderiv ℝ (fun w ↦ init (ε, w)) w₀ dw
    (fderiv ℝ (fun y ↦ Φ (t₀, y)) (init (ε, w₀)) ds₀).2.1 =
      ⟪(Φ (t₀, init (ε, w₀))).2.2, (fderiv ℝ (fun y ↦ Φ (t₀, y)) (init (ε, w₀)) ds₀).1⟫ := by
  intro Φ ds₀
  obtain ⟨hΦ_cd, hΦ_fd, hΦ_var⟩ := autFlow_contDiffOn_and_variational hT hV_cd hV_lip
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hF_cont : ContinuousOn (uncurry (fun _ : ℝ ↦ V)) (Icc (-T) T ×ˢ univ) :=
    (hV_cd.continuous.comp continuous_snd).continuousOn
  have hF_lip : ∀ τ ∈ Icc (-T) T, ∀ x y, ‖V x - V y‖ ≤ K_V * ‖x - y‖ := fun _ _ ↦ hV_lip
  have hOpenU : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  set s₀ : CharState n := init (ε, w₀)
  have hinit_diff : DifferentiableAt ℝ (fun w ↦ init (ε, w)) w₀ :=
    ((hinit_cd.differentiableOn one_ne_zero (ε, w₀) hw₀_mem).differentiableAt
      (hU_init.mem_nhds hw₀_mem)).comp w₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) ε w₀).differentiableAt
  let q_c : ℝ → CharState n := fun s ↦ Φ (s, s₀)
  let w_c : ℝ → CharState n := fun s ↦ fderiv ℝ (fun y ↦ Φ (s, y)) s₀ ds₀
  let u_br : ℝ → ℝ := fun s ↦ (w_c s).2.1 - ⟪(q_c s).2.2, (w_c s).1⟫
  have hu_br0 : u_br 0 = 0 := by
    have hq0 : q_c 0 = s₀ := ODE.nonautFlow_init (fun _ ↦ V) h0T s₀
    have hw0 : w_c 0 = ds₀ := by
      have hid : (fun y : CharState n ↦ Φ (0, y)) = id :=
        funext fun y ↦ ODE.nonautFlow_init (fun _ ↦ V) h0T y
      simp [w_c, hid]
    simpa [u_br, hq0, hw0] using hinit_br
  have hH_var_zero : ∀ s ∈ uIcc 0 t₀, fderiv ℝ H (q_c s) (w_c s) = 0 := by
    intro s hs
    have h_near : ∀ᶠ w in 𝓝 w₀, H (Φ (s, init (ε, w))) = c_val := by
      have huIcc_s : ∀ τ ∈ uIcc (0 : ℝ) s, τ ∈ uIcc (0 : ℝ) t₀ := fun τ hτ ↦ by
        rw [mem_uIcc] at hs hτ ⊢
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hτ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h3, h4.trans h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨h1.trans h3, h4⟩
      have hΦ_uIcc : ContinuousOn (fun τ : ℝ ↦ Φ (τ, s₀)) (uIcc 0 s) :=
        hΦ_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun τ hτ ↦ ⟨hIoo τ (huIcc_s τ hτ), mem_univ _⟩
      have h_dist_cont : ContinuousOn (fun τ : ℝ ↦ dist (Φ (τ, s₀)) q₀) (uIcc 0 s) :=
        continuous_dist.comp_continuousOn (hΦ_uIcc.prodMk continuousOn_const)
      obtain ⟨τ_max, hτ_max_mem, hτ_max⟩ :=
        isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩ h_dist_cont
      have hgap : 0 < r₀ - dist (Φ (τ_max, s₀)) q₀ :=
        sub_pos.mpr (Metric.mem_ball.mp (hball τ_max (huIcc_s τ_max hτ_max_mem)))
      have hIoo_sub : ∀ τ ∈ uIcc (0 : ℝ) s, τ ∈ Ioo (-T) T := fun τ hτ ↦ hIoo τ (huIcc_s τ hτ)
      set δ_init : ℝ := (r₀ - dist (Φ (τ_max, s₀)) q₀) / Real.exp (max K_V 0 * T)
      have hδ_init : 0 < δ_init := by positivity
      have hU_nhds : {w : Euc n | (ε, w) ∈ U_init} ∈ 𝓝 w₀ :=
        (hU_init.preimage (continuous_const.prodMk continuous_id)).mem_nhds hw₀_mem
      filter_upwards [hU_nhds, hinit_diff.continuousAt.eventually (Metric.ball_mem_nhds s₀ hδ_init)]
        with w hwU hw_ball
      have hball_w : ∀ τ ∈ uIcc 0 s, Φ (τ, init (ε, w)) ∈ ball q₀ r₀ := fun τ hτ ↦ by
        have hτIoo := hIoo_sub τ hτ
        have hτ_abs : |τ - 0| ≤ T := by rw [sub_zero, abs_le]; exact ⟨hτIoo.1.le, hτIoo.2.le⟩
        have hlip' : ∀ τ' ∈ Icc (-T) T, ∀ x y, ‖V x - V y‖ ≤ max K_V 0 * ‖x - y‖ :=
          fun _ _ x y ↦ (hV_lip x y).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        have hdist_flow := ODE.dist_nonautFlow_self_le h0T (Ioo_subset_Icc_self hτIoo)
          hF_cont hlip' (init (ε, w)) s₀
        have hexp_le : Real.exp (max K_V 0 * |τ - 0|) ≤ Real.exp (max K_V 0 * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_abs (le_max_right _ _))
        have hlt : dist (Φ (τ, init (ε, w))) (Φ (τ, s₀)) < r₀ - dist (Φ (τ_max, s₀)) q₀ :=
          (hdist_flow.trans (mul_le_mul_of_nonneg_left hexp_le dist_nonneg)).trans_lt
            ((mul_lt_mul_of_pos_right (Metric.mem_ball.mp hw_ball) (Real.exp_pos _)).trans_eq
              (div_mul_cancel₀ _ (Real.exp_pos _).ne'))
        have hmax_le : dist (Φ (τ, s₀)) q₀ ≤ dist (Φ (τ_max, s₀)) q₀ := hτ_max hτ
        rw [Metric.mem_ball]; exact (dist_triangle _ (Φ (τ, s₀)) _).trans_lt (by linarith)
      exact (hamiltonian_const_along_flow hU hH hT hball_r₀ hV_cd hV_lip hV_eq hΦ_cd
        hball_w hIoo_sub).trans (hH_init w hwU)
    have hdiff_s : DifferentiableAt ℝ (fun y : CharState n ↦ Φ (s, y)) s₀ := by
      have hΦs : ContDiffAt ℝ 1 (fun y : CharState n ↦ Φ (s, y)) s₀ :=
        (hΦ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hIoo s hs, mem_univ _⟩)).comp
          s₀ (contDiffAt_const.prodMk contDiffAt_id)
      exact hΦs.differentiableAt one_ne_zero
    have hH_d : DifferentiableAt ℝ H (q_c s) :=
      (hH.differentiableOn (by norm_num) (q_c s) (hball_r₀ (hball s hs))).differentiableAt
        (hOpenU.mem_nhds (hball_r₀ (hball s hs)))
    have hcomp_init : HasFDerivAt (fun w : Euc n ↦ Φ (s, init (ε, w)))
        ((fderiv ℝ (fun y ↦ Φ (s, y)) s₀).comp (fderiv ℝ (fun w ↦ init (ε, w)) w₀)) w₀ :=
      show HasFDerivAt ((fun y : CharState n ↦ Φ (s, y)) ∘ fun w : Euc n ↦ init (ε, w)) _ w₀ from
        hdiff_s.hasFDerivAt.comp w₀ hinit_diff.hasFDerivAt
    have hchain := hH_d.hasFDerivAt.comp w₀ hcomp_init
    have hconst_d : HasFDerivAt (fun w : Euc n ↦ H (Φ (s, init (ε, w)))) 0 w₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) c_val w₀).congr_of_eventuallyEq h_near
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
      congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L dw) (hchain.unique hconst_d)
  have hcont_w : ContinuousOn w_c (uIcc 0 t₀) := by
    have hDΦ : ContinuousOn (fun s ↦ fderiv ℝ Φ (s, s₀) (0, ds₀)) (Ioo (-T) T) :=
      ((hΦ_cd.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) le_rfl).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).clm_apply
        continuousOn_const
    refine (hDΦ.mono fun s hs ↦ hIoo s hs).congr fun s hs ↦ ?_
    have hfd : fderiv ℝ Φ (s, s₀) =
        (ContinuousLinearMap.toSpanSingleton ℝ (V (Φ (s, s₀)))).coprod
          (fderiv ℝ (fun y ↦ Φ (s, y)) s₀) := (hΦ_fd (s, s₀) ⟨hIoo s hs, mem_univ _⟩).fderiv
    dsimp only
    rw [hfd]
    simp [w_c]
  have hcont_q : ContinuousOn q_c (uIcc 0 t₀) :=
    hΦ_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hIoo s hs, mem_univ _⟩
  have hcont_u : ContinuousOn u_br (uIcc 0 t₀) :=
    ((continuous_fst.comp continuous_snd).comp_continuousOn hcont_w).sub
      (((continuous_snd.comp continuous_snd).comp_continuousOn hcont_q).inner
        (continuous_fst.comp_continuousOn hcont_w))
  have hderiv_u : ∀ s ∈ Ioo (min 0 t₀) (max 0 t₀),
      HasDerivAt u_br ((-derivZ H (q_c s)) * u_br s) s := fun s hs ↦ by
    have hs_u : s ∈ uIcc 0 t₀ := Ioo_subset_Icc_self hs
    have hs_ball : q_c s ∈ ball q₀ r₀ := hball s hs_u
    have hq_d : HasDerivAt q_c (charField H (q_c s)) s := by
      rw [← hV_eq (q_c s) hs_ball]
      exact ODE.hasDerivAt_nonautFlow h0T hF_cont hF_lip s₀ (hIoo s hs_u)
    have hw_d : HasDerivAt w_c (fderiv ℝ (charField H) (q_c s) (w_c s)) s := by
      have hV_eq_nhds : V =ᶠ[𝓝 (q_c s)] charField H :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hs_ball) fun y hy ↦ hV_eq y hy
      rw [← hV_eq_nhds.fderiv_eq]
      exact hΦ_var s₀ ds₀ s (hIoo s hs_u)
    have hbr := hasDerivAt_lagrangeBracket hU hH (hball_r₀ hs_ball) hq_d hw_d
    rwa [hH_var_zero s hs_u, add_zero] at hbr
  obtain ⟨_, hZ_cd, _, _⟩ := contDiffOn_charField hU hH
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hZ_cd.continuousOn.neg.comp hcont_q fun s hs ↦ hball_r₀ (hball s hs))
  have hu0 : u_br t₀ = 0 := eq_zero_of_hasDerivAt_mul (a := min 0 t₀) (b := max 0 t₀) (M := M)
    ⟨min_le_left _ _, le_max_left _ _⟩ hcont_u hu_br0 hderiv_u
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s (Ioo_subset_Icc_self hs))
    ⟨min_le_right _ _, le_max_right _ _⟩
  exact sub_eq_zero.mp hu0

/-- **Implicit boundary momentum solver**: given `H`, `φ`, unit direction `e₀`, projection `P_H`,
and parameter `lam`, solves
`H(P_H y, φ(P_H y) - ε + (lam/2)‖P_H y‖², P_H(∇φ(P_H y)) + lam P_H y + ν e₀) = H(0, φ 0 - ε, ∇φ 0)`
for a `C¹` function `ν(ε, y)` near `(0, 0)` with `ν(ε, 0) = ⟪e₀, ∇φ 0⟫`. -/
private lemma exists_boundary_momentum {U : Set (Euc n)} (hU : IsOpen U) (h0 : (0 : Euc n) ∈ U)
    {H : CharState n → ℝ} (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {φ : Euc n → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {e₀ : Euc n} (he₀_norm : ‖e₀‖ = 1) (lam : ℝ)
    (hp₀_pos : 0 < ‖gradP H (0, φ 0, gradient φ 0)‖)
    (hp₀_eq : gradP H (0, φ 0, gradient φ 0) = ‖gradP H (0, φ 0, gradient φ 0)‖ • e₀) :
    let P_H : Euc n →L[ℝ] Euc n :=
      ContinuousLinearMap.id ℝ (Euc n) - (innerSL ℝ e₀).smulRight e₀
    let initState : ℝ × Euc n → ℝ → CharState n := fun p ν ↦
      (P_H p.2, φ (P_H p.2) - p.1 + (lam / 2) * ‖P_H p.2‖ ^ 2,
        P_H (gradient φ (P_H p.2)) + lam • P_H p.2 + ν • e₀)
    ∃ (ν : ℝ × Euc n → ℝ) (U_init : Set (ℝ × Euc n)),
      IsOpen U_init ∧ ((0 : ℝ), (0 : Euc n)) ∈ U_init ∧
      (∀ p ∈ U_init, P_H p.2 ∈ U) ∧
      ContDiffOn ℝ 1 ν U_init ∧
      ContDiffOn ℝ 1 (fun p ↦ initState p (ν p)) U_init ∧
      (∀ p ∈ U_init, H (initState p (ν p)) = H (0, φ 0 - p.1, gradient φ 0)) ∧
      (∀ᶠ ε : ℝ in 𝓝 0, ν (ε, 0) = ⟪e₀, gradient φ 0⟫ ∧
        initState (ε, 0) (ν (ε, 0)) = (0, φ 0 - ε, gradient φ 0)) := by
  intro P_H initState
  set ξ₀ : Euc n := gradient φ 0
  set q₀ : CharState n := (0, φ 0, ξ₀)
  set p₀ : Euc n := gradP H q₀
  set ν₀ : ℝ := ⟪e₀, ξ₀⟫
  have hOpenU : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hH_diff0 : DifferentiableAt ℝ H q₀ :=
    (hH.differentiableOn (by norm_num) q₀ ⟨h0, mem_univ _, mem_univ _⟩).differentiableAt
      (hOpenU.mem_nhds ⟨h0, mem_univ _, mem_univ _⟩)
  have hgradφ_cdOn : ContDiffOn ℝ 1 (gradient φ) U :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hU (by norm_num))
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hp₀_e₀ : ⟪p₀, e₀⟫ = ‖p₀‖ := by
    conv_lhs => rw [hp₀_eq]
    rw [real_inner_smul_left, he₀_inner, mul_one]
  have hinit0 : ∀ ε : ℝ, initState (ε, 0) ν₀ = (0, φ 0 - ε, ξ₀) := fun ε ↦ by
    have hξ0 : P_H ξ₀ + ν₀ • e₀ = ξ₀ := by simp [P_H, ν₀]
    simp [initState, map_zero, ξ₀, hξ0]
  let eqF : (ℝ × Euc n) × ℝ → ℝ := fun p ↦ H (initState p.1 p.2) - H (0, φ 0 - p.1.1, ξ₀)
  have heqF0 : ∀ ε : ℝ, eqF ((ε, 0), ν₀) = 0 := fun ε ↦ by simp [eqF, hinit0 ε]
  let W_eq : Set ((ℝ × Euc n) × ℝ) := {p | P_H p.1.2 ∈ U}
  have hW_eq_open : IsOpen W_eq :=
    hU.preimage (P_H.continuous.comp (continuous_snd.comp continuous_fst))
  have h0_W_eq : ((0, (0 : Euc n)), ν₀) ∈ W_eq := by simp [W_eq, h0]
  have hinitState_cd : ContDiffOn ℝ 1 (fun p : (ℝ × Euc n) × ℝ ↦ initState p.1 p.2) W_eq := by
    have hPH_cd : ContDiff ℝ 1 (fun p : (ℝ × Euc n) × ℝ ↦ P_H p.1.2) :=
      P_H.contDiff.comp (contDiff_snd.comp contDiff_fst)
    have hz1 : ContDiffOn ℝ 1 (fun p : (ℝ × Euc n) × ℝ ↦ φ (P_H p.1.2)) W_eq :=
      (hφ.of_le (by norm_num)).comp hPH_cd.contDiffOn fun _ hp ↦ hp
    have hp1 : ContDiffOn ℝ 1 (fun p : (ℝ × Euc n) × ℝ ↦ P_H (gradient φ (P_H p.1.2))) W_eq :=
      P_H.contDiff.comp_contDiffOn (hgradφ_cdOn.comp hPH_cd.contDiffOn fun _ hp ↦ hp)
    exact hPH_cd.contDiffOn.prodMk
      (((hz1.sub (contDiff_fst.comp contDiff_fst).contDiffOn).add
        (contDiffOn_const.mul (hPH_cd.norm_sq ℝ).contDiffOn)).prodMk
        ((hp1.add ((contDiff_const (c := lam)).smul hPH_cd).contDiffOn).add
          (contDiff_snd.smul (contDiff_const (c := e₀))).contDiffOn))
  have heqF_cd : ContDiffOn ℝ 1 eqF W_eq :=
    ((hH.of_le (by norm_num)).comp hinitState_cd fun _ hp ↦ ⟨hp, mem_univ _, mem_univ _⟩).sub
      ((hH.of_le (by norm_num)).comp
        (contDiff_const.prodMk ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).prodMk
          contDiff_const)).contDiffOn fun _ _ ↦ ⟨h0, mem_univ _, mem_univ _⟩)
  have heqF_inv : (fderiv ℝ eqF ((0, (0 : Euc n)), ν₀) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × Euc n) ℝ).IsInvertible := by
    have hdiff_eqF := (heqF_cd.differentiableOn one_ne_zero _ h0_W_eq).differentiableAt
      (hW_eq_open.mem_nhds h0_W_eq)
    have hslice : HasFDerivAt (fun ν : ℝ ↦ eqF ((0, (0 : Euc n)), ν))
        (‖p₀‖ • ContinuousLinearMap.id ℝ ℝ) ν₀ := by
      have hmap : HasFDerivAt (fun ν : ℝ ↦ initState (0, 0) ν)
          (ContinuousLinearMap.toSpanSingleton ℝ ((0 : Euc n), (0 : ℝ), e₀)) ν₀ := by
        have h2' : HasFDerivAt (fun ν : ℝ ↦
            P_H (gradient φ (P_H 0)) + lam • P_H 0 + ν • e₀)
            (ContinuousLinearMap.toSpanSingleton ℝ e₀) ν₀ :=
          (((hasFDerivAt_id (𝕜 := ℝ) ν₀).smul_const e₀).const_add _).congr_fderiv
            (by ext; simp [ContinuousLinearMap.toSpanSingleton_apply])
        have hcomb := (hasFDerivAt_const (P_H 0) ν₀).prodMk
          ((hasFDerivAt_const (φ (P_H 0) - 0 + lam / 2 * ‖P_H 0‖ ^ 2) ν₀).prodMk h2')
        exact hcomb.congr_fderiv (by ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply])
      have hH_at : HasFDerivAt H (fderiv ℝ H q₀) (initState (0, 0) ν₀) := by
        simpa [hinit0 0, q₀] using hH_diff0.hasFDerivAt
      refine ((hH_at.comp ν₀ hmap).sub_const (H (0, φ 0 - 0, ξ₀))).congr_fderiv ?_
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [fderiv_charState_apply hH_diff0]; simp [p₀, hp₀_e₀]
    rw [← TauCeti.fderiv_slice_right hdiff_eqF, hslice.fderiv]
    exact ⟨ContinuousLinearEquiv.equivOfInverse (‖p₀‖ • ContinuousLinearMap.id ℝ ℝ)
      (‖p₀‖⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun r ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hp₀_pos.ne', one_mul])
      (fun r ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hp₀_pos.ne', one_mul]), rfl⟩
  obtain ⟨U_ν, hU_ν_open, h0_U_ν, hν_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction heqF_cd hW_eq_open h0_W_eq
      one_ne_zero heqF_inv
  set ν : ℝ × Euc n → ℝ :=
    (heqF_cd.contDiffAt (hW_eq_open.mem_nhds h0_W_eq)).implicitFunction one_ne_zero heqF_inv
  have hν_sol : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Euc n)), eqF (p, ν p) = 0 := by
    simpa only [heqF0 0] using
      (heqF_cd.contDiffAt (hW_eq_open.mem_nhds h0_W_eq)).eventually_apply_implicitFunction
        one_ne_zero heqF_inv
  have hν_uniq : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : Euc n)), ν₀), eqF p = 0 ↔ ν p.1 = p.2 := by
    simpa only [heqF0 0] using
      (heqF_cd.contDiffAt (hW_eq_open.mem_nhds h0_W_eq)).eventually_apply_eq_iff_implicitFunction
        one_ne_zero heqF_inv
  obtain ⟨O_ν, hO_ν_sub, hO_ν_open, h0_O_ν⟩ := _root_.mem_nhds_iff.mp hν_sol
  let U_init : Set (ℝ × Euc n) := (U_ν ∩ O_ν) ∩ {p | P_H p.2 ∈ U}
  refine ⟨ν, U_init,
    (hU_ν_open.inter hO_ν_open).inter (hU.preimage (P_H.continuous.comp continuous_snd)),
    ⟨⟨h0_U_ν, h0_O_ν⟩, by simp [h0]⟩, fun p hp ↦ hp.2,
    hν_cd.mono (inter_subset_left.trans inter_subset_left),
    hinitState_cd.comp (contDiffOn_id.prodMk
      (hν_cd.mono (inter_subset_left.trans inter_subset_left))) fun p hp ↦ hp.2,
    fun p hp ↦ sub_eq_zero.mp (hO_ν_sub hp.1.2), ?_⟩
  have hcont : ContinuousAt (fun ε : ℝ ↦ ((ε, (0 : Euc n)), ν₀)) 0 := by fun_prop
  filter_upwards [hcont.eventually hν_uniq] with ε hε
  have hνε : ν (ε, 0) = ν₀ := hε.mp (heqF0 ε)
  exact ⟨hνε, by rw [hνε, hinit0 ε]⟩

/-- **Characteristic coordinate inversion**: given the `C¹` initial state map `init` on `U_init`
and the cutoff flow `Φ` on `(-T, T) × CharState n`, inverts
`G(ε, w) := (Φ(⟪e₀, w⟫, init(ε, w))).1 = x` near `(0, 0)` to obtain a `C¹` coordinate map `W(ε, x)`
with `W(ε, 0) = 0` and `W(0, u) = u` on `e₀⊥`. -/
private lemma exists_characteristic_inverse {H : CharState n → ℝ}
    {V : CharState n → CharState n} {q₀ : CharState n} {r₀ T K_V : ℝ}
    (hr₀ : 0 < r₀) (hT : 0 < T) (hV_cd : ContDiff ℝ 1 V)
    (hV_lip : ∀ x y, ‖V x - V y‖ ≤ K_V * ‖x - y‖) (hV_eq : ∀ q ∈ ball q₀ r₀, V q = charField H q)
    {e₀ : Euc n} (he₀_norm : ‖e₀‖ = 1) (hp₀_pos : 0 < ‖gradP H q₀‖)
    (hp₀_eq : gradP H q₀ = ‖gradP H q₀‖ • e₀)
    {init : ℝ × Euc n → CharState n} {U_init : Set (ℝ × Euc n)} (hU_init : IsOpen U_init)
    (h0_U_init : ((0 : ℝ), (0 : Euc n)) ∈ U_init) (hinit_cd : ContDiffOn ℝ 1 init U_init)
    (hinit_fst : ∀ p, (init p).1 = p.2 - ⟪e₀, p.2⟫ • e₀)
    (hinit_zero : init (0, 0) = q₀)
    (hinit_axis : ∀ᶠ ε : ℝ in 𝓝 0, (init (ε, 0)).1 = 0) :
    let Φ : ℝ × CharState n → CharState n := fun p ↦ ODE.nonautFlow (fun _ ↦ V) (-T) T 0 p.2 p.1
    let G : ℝ × Euc n → Euc n := fun p ↦ (Φ (⟪e₀, p.2⟫, init p)).1
    ∃ (W : ℝ × Euc n → Euc n) (U_W : Set (ℝ × Euc n)),
      IsOpen U_W ∧ ((0 : ℝ), (0 : Euc n)) ∈ U_W ∧ ContDiffOn ℝ 1 W U_W ∧
      W (0, 0) = 0 ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Euc n)), G (p.1, W p) = p.2) ∧
      (∀ᶠ ε : ℝ in 𝓝 0, W (ε, 0) = 0) ∧
      (∀ᶠ u : Euc n in 𝓝 0, ⟪e₀, u⟫ = 0 → W (0, u) = u) := by
  intro Φ G
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  obtain ⟨hΦ_cd, hΦ_fd, _⟩ := autFlow_contDiffOn_and_variational hT hV_cd hV_lip
  set P_H : Euc n →L[ℝ] Euc n :=
    ContinuousLinearMap.id ℝ (Euc n) - (innerSL ℝ e₀).smulRight e₀
  let W_G : Set (ℝ × Euc n) := U_init ∩ {p | ⟪e₀, p.2⟫ ∈ Ioo (-T) T}
  have hW_G_open : IsOpen W_G :=
    hU_init.inter (isOpen_Ioo.preimage ((innerSL ℝ e₀).continuous.comp continuous_snd))
  have h0_W_G : ((0 : ℝ), (0 : Euc n)) ∈ W_G := ⟨h0_U_init, by simp [hT]⟩
  have hΦ_init_cd : ContDiffOn ℝ 1 (fun p : ℝ × Euc n ↦ Φ (⟪e₀, p.2⟫, init p)) W_G :=
    hΦ_cd.comp (((innerSL ℝ e₀).contDiff.comp contDiff_snd).contDiffOn.prodMk
      (hinit_cd.mono inter_subset_left)) fun p hp ↦ ⟨hp.2, mem_univ _⟩
  have hG_cd : ContDiffOn ℝ 1 G W_G := contDiff_fst.comp_contDiffOn hΦ_init_cd
  have hG_inv :
      (fderiv ℝ G (0, (0 : Euc n)) ∘L ContinuousLinearMap.inr ℝ ℝ (Euc n)).IsInvertible := by
    have hdiff_G := (hG_cd.differentiableOn one_ne_zero _ h0_W_G).differentiableAt
      (hW_G_open.mem_nhds h0_W_G)
    have hdiff_init : DifferentiableAt ℝ (fun w : Euc n ↦ init (0, w)) 0 :=
      ((hinit_cd.differentiableOn one_ne_zero _ h0_U_init).differentiableAt
        (hU_init.mem_nhds h0_U_init)).comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : Euc n)).differentiableAt
    have hΦ_at0 : HasFDerivAt Φ
        ((ContinuousLinearMap.toSpanSingleton ℝ (V q₀)).coprod
          (ContinuousLinearMap.id ℝ (CharState n))) (0, q₀) := by
      have h := hΦ_fd (0, q₀) ⟨⟨by linarith, hT⟩, mem_univ _⟩
      have hΦ0 : Φ (0, q₀) = q₀ := ODE.nonautFlow_init (fun _ ↦ V) h0T q₀
      have hD2 : fderiv ℝ (fun y : CharState n ↦ Φ (0, y)) q₀ =
          ContinuousLinearMap.id ℝ (CharState n) := by
        have hid : (fun y : CharState n ↦ Φ (0, y)) = id :=
          funext fun y ↦ ODE.nonautFlow_init (fun _ ↦ V) h0T y
        rw [hid, fderiv_id]
      change HasFDerivAt Φ
        ((ContinuousLinearMap.toSpanSingleton ℝ (V (Φ (0, q₀)))).coprod
          (fderiv ℝ (fun y ↦ Φ (0, y)) q₀)) (0, q₀) at h
      rwa [hΦ0, hD2] at h
    have hG_slice_fd : HasFDerivAt (fun w : Euc n ↦ G (0, w))
        ((ContinuousLinearMap.fst ℝ (Euc n) (ℝ × Euc n)).comp
          (((ContinuousLinearMap.toSpanSingleton ℝ (V q₀)).coprod
              (ContinuousLinearMap.id ℝ (CharState n))).comp
            ((innerSL ℝ e₀).prod (fderiv ℝ (fun w ↦ init (0, w)) 0)))) 0 := by
      have h0_eq : (⟪e₀, (0 : Euc n)⟫, init (0, 0)) = (0, q₀) := by simp [hinit_zero]
      have h1 := (h0_eq.symm ▸ hΦ_at0).comp 0
        ((innerSL ℝ e₀).hasFDerivAt.prodMk hdiff_init.hasFDerivAt)
      exact (ContinuousLinearMap.fst ℝ (Euc n) (ℝ × Euc n)).hasFDerivAt.comp 0 h1
    have hV_q0 : (V q₀).1 = gradP H q₀ := by rw [hV_eq q₀ (mem_ball_self hr₀)]; rfl
    have hinit1_fd : fderiv ℝ (fun w : Euc n ↦ (init (0, w)).1) 0 = P_H := by
      rw [show (fun w : Euc n ↦ (init (0, w)).1) = P_H from
        funext fun w ↦ by simp [hinit_fst (0, w), P_H]]; exact P_H.fderiv
    have hcomp_eq : fderiv ℝ G (0, (0 : Euc n)) ∘L ContinuousLinearMap.inr ℝ ℝ (Euc n) =
        P_H + (‖gradP H q₀‖ • innerSL ℝ e₀).smulRight e₀ := by
      rw [← TauCeti.fderiv_slice_right hdiff_G, hG_slice_fd.fderiv]; ext w
      have hfst_init : (fderiv ℝ (fun w ↦ init (0, w)) 0 w).1 = P_H w := by
        have h := ((ContinuousLinearMap.fst ℝ (Euc n) (ℝ × Euc n)).hasFDerivAt.comp 0
          hdiff_init.hasFDerivAt).fderiv
        simpa using (congrArg (fun L : Euc n →L[ℝ] Euc n ↦ L w) (hinit1_fd.symm.trans h)).symm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, Prod.fst_add, Prod.smul_fst, hV_q0, hfst_init,
        add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      conv_lhs => rw [hp₀_eq]; rw [smul_smul, mul_comm, add_comm]
    rw [hcomp_eq]; exact isInvertible_proj_add_smul_rankOne he₀_norm hp₀_pos.ne'
  let G_eq : (ℝ × Euc n) × Euc n → Euc n := fun p ↦ G (p.1.1, p.2) - p.1.2
  let W_Geq : Set ((ℝ × Euc n) × Euc n) := {p | (p.1.1, p.2) ∈ W_G}
  have hW_Geq_open : IsOpen W_Geq :=
    hW_G_open.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h0_W_Geq : (((0 : ℝ), (0 : Euc n)), (0 : Euc n)) ∈ W_Geq := h0_W_G
  have hG_eq_cd : ContDiffOn ℝ 1 G_eq W_Geq :=
    (hG_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ hp).sub (contDiff_snd.comp contDiff_fst).contDiffOn
  have hG_eq_inv : (fderiv ℝ G_eq ((0, (0 : Euc n)), (0 : Euc n)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × Euc n) (Euc n)).IsInvertible := by
    have hdiff_Geq := (hG_eq_cd.differentiableOn one_ne_zero _ h0_W_Geq).differentiableAt
      (hW_Geq_open.mem_nhds h0_W_Geq)
    have hdiff_G := (hG_cd.differentiableOn one_ne_zero _ h0_W_G).differentiableAt
      (hW_G_open.mem_nhds h0_W_G)
    have hslice_eq : (fun w : Euc n ↦ G_eq ((0, (0 : Euc n)), w)) = fun w ↦ G (0, w) := by
      ext w; simp [G_eq]
    rw [← TauCeti.fderiv_slice_right hdiff_Geq, hslice_eq, TauCeti.fderiv_slice_right hdiff_G]
    exact hG_inv
  obtain ⟨U_W, hU_W_open, h0_U_W, hW_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_eq_cd hW_Geq_open h0_W_Geq
      one_ne_zero hG_eq_inv
  set W : ℝ × Euc n → Euc n :=
    (hG_eq_cd.contDiffAt (hW_Geq_open.mem_nhds h0_W_Geq)).implicitFunction one_ne_zero hG_eq_inv
  have h0val : G_eq ((0, (0 : Euc n)), 0) = 0 := by
    simp [G_eq, G, Φ, ODE.nonautFlow_init (fun _ ↦ V) h0T, hinit_fst]
  have hW_sol : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Euc n)), G (p.1, W p) = p.2 := by
    filter_upwards [(hG_eq_cd.contDiffAt
      (hW_Geq_open.mem_nhds h0_W_Geq)).eventually_apply_implicitFunction
      one_ne_zero hG_eq_inv] with p hp
    rw [h0val] at hp; exact sub_eq_zero.mp hp
  have hW_uniq : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : Euc n)), (0 : Euc n)),
      G (p.1.1, p.2) = p.1.2 ↔ W p.1 = p.2 := by
    filter_upwards [(hG_eq_cd.contDiffAt
      (hW_Geq_open.mem_nhds h0_W_Geq)).eventually_apply_eq_iff_implicitFunction
      one_ne_zero hG_eq_inv] with p hp
    simpa [h0val, G_eq, sub_eq_zero] using hp
  refine ⟨W, U_W, hU_W_open, h0_U_W, hW_cd,
    (hG_eq_cd.contDiffAt (hW_Geq_open.mem_nhds h0_W_Geq)).implicitFunction_apply_self
      one_ne_zero hG_eq_inv, hW_sol, ?_, ?_⟩
  · have hcont : ContinuousAt (fun ε : ℝ ↦ ((ε, (0 : Euc n)), (0 : Euc n))) 0 := by fun_prop
    filter_upwards [hcont.eventually hW_uniq, hinit_axis] with ε hε h0ε
    exact hε.mp (by simp [G, Φ, ODE.nonautFlow_init (fun _ ↦ V) h0T, h0ε])
  · have hcont : ContinuousAt (fun u : Euc n ↦ (((0 : ℝ), u), u)) 0 := by fun_prop
    filter_upwards [hcont.eventually hW_uniq] with u hu horth
    exact hu.mp (by simp [G, Φ, horth, ODE.nonautFlow_init (fun _ ↦ V) h0T, hinit_fst])

/-- **Strict Hessian gap at `ε = 0`** via Schur complement: if `Ψ 0` solves the Hamilton–Jacobi
PDE near `0` with gradient `P_sol(0, ·)`, agrees with `φ` up to first order at `0`, and on the
hyperplane `e₀⊥` satisfies `P_sol(0, u) = P_H(∇φ u) + lam • u + ν(0, u) • e₀` with
`lam = 2 * b₀² / a₀ + a₀`, then `D²(Ψ 0 - φ)(0)(v, v) ≥ (a₀ / 2) * ‖v‖²` for all `v`. -/
private lemma hessian_gap_at_zero {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U) (h0 : (0 : Euc n) ∈ U)
    {H : CharState n → ℝ} (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {φ : Euc n → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {e₀ : Euc n} (he₀_norm : ‖e₀‖ = 1)
    {p₀ : Euc n} (hp₀_def : p₀ = gradP H (0, φ 0, gradient φ 0))
    (hp₀_pos : 0 < ‖p₀‖) (hp₀_eq : p₀ = ‖p₀‖ • e₀)
    {a₀ b₀ lam R_tmp : ℝ} (ha₀ : 0 < a₀) (hR_tmp : 0 < R_tmp)
    (ha₀_def : a₀ = -fderiv ℝ (fun x ↦ H (x, φ x, gradient φ x)) 0 e₀ / ‖p₀‖)
    (hb₀_def : b₀ = ‖fderiv ℝ (fun x ↦ H (x, φ x, gradient φ x)) 0‖ / ‖p₀‖)
    (hlam_def : lam = 2 * b₀ ^ 2 / a₀ + a₀)
    {Ψ0 : Euc n → ℝ} {P0 : Euc n → Euc n} {ν0 : Euc n → ℝ}
    (hP0_diff : DifferentiableAt ℝ P0 0) (hν0_diff : DifferentiableAt ℝ ν0 0)
    (hΨ0_0 : Ψ0 0 = φ 0) (hP0_0 : P0 0 = gradient φ 0)
    (hHJ0 : ∀ x ∈ ball (0 : Euc n) R_tmp,
      H (x, Ψ0 x, P0 x) = H (0, φ 0, gradient φ 0) ∧
      HasFDerivAt Ψ0 (InnerProductSpace.toDual ℝ (Euc n) (P0 x)) x)
    (hray : ∀ u : Euc n, ⟪e₀, u⟫ = 0 → ∀ᶠ t : ℝ in 𝓝 0,
      P0 (t • u) =
        (ContinuousLinearMap.id ℝ (Euc n) - (innerSL ℝ e₀).smulRight e₀) (gradient φ (t • u)) +
        lam • (t • u) + ν0 (t • u) • e₀) :
    ∀ v : Euc n, (a₀ / 2) * ‖v‖ ^ 2 ≤ fderiv ℝ (fun x ↦ fderiv ℝ Ψ0 x - fderiv ℝ φ x) 0 v v := by
  set ξ₀ : Euc n := gradient φ 0
  set q₀ : CharState n := (0, φ 0, ξ₀)
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  set P_H : Euc n →L[ℝ] Euc n :=
    ContinuousLinearMap.id ℝ (Euc n) - (innerSL ℝ e₀).smulRight e₀
  have hPH_apply : ∀ w : Euc n, P_H w = w - ⟪e₀, w⟫ • e₀ := fun w ↦ by simp [P_H]
  have hPH_orth : ∀ w : Euc n, ⟪e₀, P_H w⟫ = 0 := fun w ↦ by
    rw [hPH_apply, inner_sub_right, real_inner_smul_right, he₀_inner, mul_one, sub_self]
  have hPH_symm : ∀ u v : Euc n, ⟪P_H u, v⟫ = ⟪u, P_H v⟫ := fun u v ↦ by
    simp only [hPH_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm e₀ u]; ring
  have hpyth : ∀ v : Euc n, ‖v‖ ^ 2 = ‖P_H v‖ ^ 2 + ⟪e₀, v⟫ ^ 2 := fun v ↦ by
    have hv : v = P_H v + ⟪e₀, v⟫ • e₀ := by rw [hPH_apply]; abel
    have horth : ⟪P_H v, ⟪e₀, v⟫ • e₀⟫ = 0 := by
      have h0' : ⟪P_H v, e₀⟫ = 0 := by rw [real_inner_comm]; exact hPH_orth v
      rw [real_inner_smul_right, h0', mul_zero]
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, he₀_norm,
      mul_one, sq_abs]
  have hOpenU : IsOpen (U ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (Euc n)))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hH_diff0 : DifferentiableAt ℝ H q₀ :=
    (hH.differentiableOn (by norm_num) q₀ ⟨h0, mem_univ _, mem_univ _⟩).differentiableAt
      (hOpenU.mem_nhds ⟨h0, mem_univ _, mem_univ _⟩)
  have hgradφ_diff0 : DifferentiableAt ℝ (gradient φ) 0 :=
    ((InnerProductSpace.toDual ℝ (Euc n)).symm.contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hU (by norm_num))).contDiffAt (hU.mem_nhds h0)
      |>.differentiableAt one_ne_zero
  have hφ_diff0 : DifferentiableAt ℝ φ 0 :=
    ((hφ.contDiffAt (hU.mem_nhds h0)).of_le (by norm_num)).differentiableAt one_ne_zero
  let g : Euc n → ℝ := fun x ↦ H (x, φ x, gradient φ x)
  have hg_fderiv0 : ∀ v : Euc n, fderiv ℝ g 0 v =
      ⟪gradX H q₀, v⟫ + derivZ H q₀ * ⟪ξ₀, v⟫ + ⟪p₀, fderiv ℝ (gradient φ) 0 v⟫ := fun v ↦ by
    have hcomp : HasFDerivAt g ((fderiv ℝ H q₀).comp
        ((ContinuousLinearMap.id ℝ (Euc n)).prod
          ((fderiv ℝ φ 0).prod (fderiv ℝ (gradient φ) 0)))) 0 :=
      hH_diff0.hasFDerivAt.comp 0
        ((hasFDerivAt_id 0).prodMk (hφ_diff0.hasFDerivAt.prodMk hgradφ_diff0.hasFDerivAt))
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderiv_charState_apply hH_diff0, hp₀_def,
      show fderiv ℝ φ 0 v = ⟪ξ₀, v⟫ by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]]
  let B : Euc n →L[ℝ] Euc n := fderiv ℝ P0 0 - fderiv ℝ (gradient φ) 0
  have hgrad_Ψ0 : ∀ᶠ x in 𝓝 (0 : Euc n), gradient Ψ0 x = P0 x := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_tmp)] with x hx
    rw [gradient, (hHJ0 x hx).2.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hB_eq : ∀ v : Euc n,
      fderiv ℝ (fun x ↦ fderiv ℝ Ψ0 x - fderiv ℝ φ x) 0 v v = ⟪B v, v⟫ := fun v ↦ by
    let L : Euc n →L[ℝ] StrongDual ℝ (Euc n) :=
      (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearEquiv.toContinuousLinearMap
    have hev : (fun x : Euc n ↦ fderiv ℝ Ψ0 x - fderiv ℝ φ x) =ᶠ[𝓝 0]
        (fun x : Euc n ↦ L (P0 x - gradient φ x)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_tmp)] with x hx
      rw [(hHJ0 x hx).2.fderiv, map_sub]
      exact congrArg (L (P0 x) - ·) (toDual_gradient (f := φ) (x := x)).symm
    have hLB : HasFDerivAt (fun x : Euc n ↦ L (P0 x - gradient φ x)) (L.comp B) 0 :=
      L.hasFDerivAt.comp 0 (hP0_diff.hasFDerivAt.sub hgradφ_diff0.hasFDerivAt)
    rw [hev.fderiv_eq, hLB.fderiv]; rfl
  have hB_symm : (B : Euc n →ₗ[ℝ] Euc n).IsSymmetric := by
    have hS1 := TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR_tmp)) fun x hx ↦
        (hHJ0 x hx).2.differentiableAt)
      (hP0_diff.hasFDerivAt.congr_of_eventuallyEq hgrad_Ψ0)
    have hS2 := TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Filter.eventually_of_mem (hU.mem_nhds h0) fun y hy ↦
        (hφ.differentiableOn (by norm_num) y hy).differentiableAt (hU.mem_nhds hy))
      hgradφ_diff0.hasFDerivAt
    intro u w
    change ⟪fderiv ℝ P0 0 u - fderiv ℝ (gradient φ) 0 u, w⟫ =
      ⟪u, fderiv ℝ P0 0 w - fderiv ℝ (gradient φ) 0 w⟫
    have h1 : ⟪fderiv ℝ P0 0 u, w⟫ = ⟪u, fderiv ℝ P0 0 w⟫ := hS1 u w
    have h2 : ⟪fderiv ℝ (gradient φ) 0 u, w⟫ = ⟪u, fderiv ℝ (gradient φ) 0 w⟫ := hS2 u w
    rw [inner_sub_left, inner_sub_right, h1, h2]
  have hB_e₀ : ∀ v : Euc n, ⟪B v, e₀⟫ = -fderiv ℝ g 0 v / ‖p₀‖ := fun v ↦ by
    have hHJ_ev : (fun x : Euc n ↦ H (x, Ψ0 x, P0 x)) =ᶠ[𝓝 0] (fun _ : Euc n ↦ H (0, φ 0, ξ₀)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR_tmp))
        fun x hx ↦ (hHJ0 x hx).1
    have hΨ0_fd : HasFDerivAt Ψ0 (fderiv ℝ φ 0) 0 := by
      have h := (hHJ0 0 (mem_ball_self hR_tmp)).2; rwa [hP0_0, toDual_gradient] at h
    have hH_at : HasFDerivAt H (fderiv ℝ H q₀) (0, Ψ0 0, P0 0) := by
      rw [show ((0 : Euc n), Ψ0 0, P0 0) = q₀ by simp [hΨ0_0, hP0_0, q₀, ξ₀]]
      exact hH_diff0.hasFDerivAt
    have hchain : HasFDerivAt (fun x : Euc n ↦ H (x, Ψ0 x, P0 x))
        ((fderiv ℝ H q₀).comp ((ContinuousLinearMap.id ℝ (Euc n)).prod
          ((fderiv ℝ φ 0).prod (fderiv ℝ P0 0)))) 0 :=
      show HasFDerivAt (H ∘ fun x : Euc n ↦ (x, Ψ0 x, P0 x)) _ 0 from
        hH_at.comp 0 ((hasFDerivAt_id 0).prodMk (hΨ0_fd.prodMk hP0_diff.hasFDerivAt))
    have hzero_fd : HasFDerivAt (fun x : Euc n ↦ H (x, Ψ0 x, P0 x)) 0 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (H (0, φ 0, ξ₀)) (0 : Euc n)).congr_of_eventuallyEq hHJ_ev
    have heq0 := congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L v) (hchain.unique hzero_fd)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at heq0
    rw [fderiv_charState_apply hH_diff0, ← hp₀_def] at heq0
    have hφv : fderiv ℝ φ 0 v = ⟪ξ₀, v⟫ := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
    have hpB : ⟪p₀, B v⟫ = -fderiv ℝ g 0 v := by
      change ⟪p₀, fderiv ℝ P0 0 v - fderiv ℝ (gradient φ) 0 v⟫ = _
      rw [inner_sub_right, hg_fderiv0 v]; rw [hφv] at heq0
      change ⟪gradX H q₀, v⟫ + derivZ H q₀ * ⟪ξ₀, v⟫ + ⟪p₀, fderiv ℝ P0 0 v⟫ = 0 at heq0; linarith
    have hcomm : ⟪B v, e₀⟫ = ⟪e₀, B v⟫ := real_inner_comm _ _
    have heq_p : ⟪p₀, B v⟫ = ‖p₀‖ * ⟪e₀, B v⟫ := by
      conv_lhs => rw [hp₀_eq]
      rw [real_inner_smul_left]
    rw [hcomm, eq_div_iff hp₀_pos.ne']; linarith
  have hB_tan : ∀ u : Euc n, ⟪e₀, u⟫ = 0 → ⟪B u, u⟫ = lam * ‖u‖ ^ 2 := fun u hu ↦ by
    have hPu : P_H u = u := by rw [hPH_apply, hu, zero_smul, sub_zero]
    have hline : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hP_ray_d : HasDerivAt (fun t : ℝ ↦ P0 (t • u)) (fderiv ℝ P0 0 u) 0 := by
      have hP0_at : HasFDerivAt P0 (fderiv ℝ P0 0) ((0 : ℝ) • u) := by
        simpa only [zero_smul] using hP0_diff.hasFDerivAt
      exact hP0_at.comp_hasDerivAt 0 hline
    have hν_ray_d : DifferentiableAt ℝ (fun t : ℝ ↦ ν0 (t • u)) 0 :=
      (show DifferentiableAt ℝ ν0 ((0 : ℝ) • u) by simpa only [zero_smul] using hν0_diff).comp 0
        (by fun_prop)
    have hrhs_d : HasDerivAt
        (fun t : ℝ ↦ P_H (gradient φ (t • u)) + lam • (t • u) + ν0 (t • u) • e₀)
        (P_H (fderiv ℝ (gradient φ) 0 u) + lam • u + deriv (fun t : ℝ ↦ ν0 (t • u)) 0 • e₀) 0 := by
      have hgf_line : HasDerivAt (gradient φ ∘ fun t : ℝ ↦ t • u) (fderiv ℝ (gradient φ) 0 u) 0 :=
        (show HasFDerivAt (gradient φ) _ ((0 : ℝ) • u) by
          simpa only [zero_smul] using hgradφ_diff0.hasFDerivAt).comp_hasDerivAt 0 hline
      have h1 : HasDerivAt (fun t : ℝ ↦ P_H (gradient φ (t • u)))
          (P_H (fderiv ℝ (gradient φ) 0 u)) 0 := P_H.hasFDerivAt.comp_hasDerivAt 0 hgf_line
      exact (h1.add (hline.const_smul lam)).add (hν_ray_d.hasDerivAt.smul_const e₀)
    have hderiv_eq := (hrhs_d.congr_of_eventuallyEq (hray u hu)).unique hP_ray_d |>.symm
    change ⟪fderiv ℝ P0 0 u - fderiv ℝ (gradient φ) 0 u, u⟫ = _
    rw [hderiv_eq, inner_sub_left, inner_add_left, inner_add_left,
      hPH_symm (fderiv ℝ (gradient φ) 0 u) u, hPu, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu, mul_zero, add_zero]; ring
  intro v; rw [hB_eq v]
  set u : Euc n := P_H v; set s : ℝ := ⟪e₀, v⟫
  have hv_dec : v = u + s • e₀ := by
    have := hPH_apply v; change u = v - s • e₀ at this; rw [this]; abel
  have hB_exp : ⟪B v, v⟫ = ⟪B u, u⟫ + 2 * s * ⟪B u, e₀⟫ + s ^ 2 * ⟪B e₀, e₀⟫ := by
    have hsym_eu : ⟪B e₀, u⟫ = ⟪B u, e₀⟫ := by
      have h1 : ⟪B e₀, u⟫ = ⟪e₀, B u⟫ := hB_symm e₀ u; rw [h1, real_inner_comm]
    have h1 : ⟪B (u + s • e₀), u + s • e₀⟫ =
        ⟪B u, u⟫ + ⟪B u, s • e₀⟫ + (⟪s • B e₀, u⟫ + ⟪s • B e₀, s • e₀⟫) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right]
    have h2 : ⟪B u, s • e₀⟫ = s * ⟪B u, e₀⟫ := real_inner_smul_right _ _ _
    have h3 : ⟪s • B e₀, u⟫ = s * ⟪B u, e₀⟫ := by rw [real_inner_smul_left, hsym_eu]
    have h4 : ⟪s • B e₀, s • e₀⟫ = s ^ 2 * ⟪B e₀, e₀⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hv_dec, h1, h2, h3, h4]; ring
  have hBue_abs : |⟪B u, e₀⟫| ≤ b₀ * ‖u‖ := by
    rw [hB_e₀ u, abs_div, abs_neg, abs_of_pos hp₀_pos]
    calc |fderiv ℝ g 0 u| / ‖p₀‖ ≤ (‖fderiv ℝ g 0‖ * ‖u‖) / ‖p₀‖ :=
          div_le_div_of_nonneg_right ((fderiv ℝ g 0).le_opNorm u) hp₀_pos.le
      _ = b₀ * ‖u‖ := by rw [hb₀_def]; ring
  have hcross : -2 * b₀ * ‖u‖ * |s| ≤ 2 * s * ⟪B u, e₀⟫ := by
    have h1 : |2 * s * ⟪B u, e₀⟫| ≤ 2 * b₀ * ‖u‖ * |s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |s| * |⟪B u, e₀⟫| ≤ 2 * |s| * (b₀ * ‖u‖) := by gcongr
        _ = 2 * b₀ * ‖u‖ * |s| := by ring
    linarith [neg_abs_le (2 * s * ⟪B u, e₀⟫)]
  have hschur := schur_quadratic_bound (a := a₀) (b := b₀) (x := ‖u‖) (y := s) ha₀
  rw [abs_of_nonneg (norm_nonneg u)] at hschur
  rw [hB_exp, hB_tan u (hPH_orth v), hB_e₀ e₀, ← ha₀_def, hlam_def, hpyth v]
  change (a₀ / 2) * (‖u‖ ^ 2 + s ^ 2) ≤ _; linarith [hschur, hcross]

end CharacteristicHelpers

/-! ### 3. Main Theorem: Euclidean Crandall Hamilton–Jacobi Family -/

/-- **Euclidean Crandall Hamilton–Jacobi family (Method of Characteristics)**:
Given a `C²` Hamiltonian `H : E × ℝ × E → ℝ` and a `C²` function `φ : E → ℝ` on an open
neighborhood `U` of `0` in `E = EuclideanSpace ℝ (Fin n)` with `closedBall 0 R₁ ⊆ U` (`0 < R₁`),
if the Euclidean Aronsson operator is strictly positive at `0`,
`0 < -fderiv ℝ (fun x ↦ H (x, φ x, gradient φ x)) 0 (gradient (fun ξ ↦ H (0, φ 0, ξ)) (∇φ 0))`,
then there exist `0 < R₂ < R₁`, `ε₁ > 0`, `μ > 0`, and a family `Ψ : ℝ → E → ℝ` that is jointly
continuous on `[0, ε₁] × ball 0 R₂`, spatially `C²` with jointly continuous first and second
spatial derivatives, satisfies `Ψ ε 0 = φ 0 - ε`, `fderiv ℝ (Ψ ε) 0 = fderiv ℝ φ 0`, a uniform
strict Hessian gap `4 * μ * ‖v‖ ^ 2 ≤ D²(Ψ ε - φ)(0)(v, v)`, and solves the Hamilton–Jacobi
equation `H (x, Ψ ε x, gradient (Ψ ε) x) = H (0, φ 0 - ε, gradient φ 0)` on `ball 0 R₂`. -/
theorem exists_crandall_hj_family {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hBR₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ ⊆ U)
    {H : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiffOn ℝ 2 H (U ×ˢ (univ ×ˢ univ)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hA : 0 < -fderiv ℝ (fun x ↦ H (x, φ x, gradient φ x)) 0
      (gradient (fun ξ ↦ H (0, φ 0, ξ)) (gradient φ 0))) :
    ∃ (R₂ ε₁ μ : ℝ) (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      0 < R₂ ∧ R₂ < R₁ ∧ 0 < ε₁ ∧ 0 < μ ∧
      ContinuousOn (uncurry Ψ) (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
      (∀ ε ∈ Icc 0 ε₁, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₂)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (Ψ p.1) p.2)
        (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ p.1) x) p.2)
        (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
      (∀ ε ∈ Icc 0 ε₁, Ψ ε 0 = φ 0 - ε) ∧
      (∀ ε ∈ Icc 0 ε₁, fderiv ℝ (Ψ ε) 0 = fderiv ℝ φ 0) ∧
      (∀ ε ∈ Icc 0 ε₁, ∀ v : EuclideanSpace ℝ (Fin n),
        4 * μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x - fderiv ℝ φ x) 0 v v) ∧
      (∀ ε ∈ Icc 0 ε₁, ∀ x ∈ ball 0 R₂,
        H (x, Ψ ε x, gradient (Ψ ε) x) = H (0, φ 0 - ε, gradient φ 0)) := by
  set z₀ : ℝ := φ 0
  set ξ₀ : Euc n := gradient φ 0
  set q₀ : CharState n := (0, z₀, ξ₀)
  set p₀ : Euc n := gradP H q₀
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0p; have hA' : 0 < -fderiv ℝ (fun x ↦ H (x, φ x, gradient φ x)) 0 p₀ := hA
    rw [h0p, map_zero, neg_zero] at hA'; exact lt_irrefl 0 hA'
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀_ne
  set e₀ : Euc n := ‖p₀‖⁻¹ • p₀
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp₀_pos.ne']
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hp₀_eq : p₀ = ‖p₀‖ • e₀ := by simp [e₀, smul_smul, mul_inv_cancel₀ hp₀_pos.ne']
  set P_H : Euc n →L[ℝ] Euc n :=
    ContinuousLinearMap.id ℝ (Euc n) - (innerSL ℝ e₀).smulRight e₀
  have hPH_apply : ∀ w : Euc n, P_H w = w - ⟪e₀, w⟫ • e₀ := fun w ↦ by simp [P_H]
  have hPH_orth : ∀ w : Euc n, ⟪e₀, P_H w⟫ = 0 := fun w ↦ by
    rw [hPH_apply, inner_sub_right, real_inner_smul_right, he₀_inner, mul_one, sub_self]
  have hPH_self : ∀ w : Euc n, P_H (P_H w) = P_H w := fun w ↦ by
    rw [hPH_apply (P_H w), hPH_orth w, zero_smul, sub_zero]
  have hPH_symm : ∀ u v : Euc n, ⟪P_H u, v⟫ = ⟪u, P_H v⟫ := fun u v ↦ by
    simp only [hPH_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm e₀ u]; ring
  let g : Euc n → ℝ := fun x ↦ H (x, φ x, gradient φ x)
  set a₀ : ℝ := -fderiv ℝ g 0 e₀ / ‖p₀‖
  have ha₀ : 0 < a₀ := by
    have heq : fderiv ℝ g 0 p₀ = ‖p₀‖ * fderiv ℝ g 0 e₀ := by
      conv_lhs => rw [hp₀_eq]; rw [map_smul, smul_eq_mul]
    have hAg : 0 < -fderiv ℝ g 0 p₀ := hA
    exact div_pos ((mul_pos_iff_of_pos_left hp₀_pos).mp (by linarith)) hp₀_pos
  set b₀ : ℝ := ‖fderiv ℝ g 0‖ / ‖p₀‖
  set lam : ℝ := 2 * b₀ ^ 2 / a₀ + a₀
  have h0_mem : (0 : Euc n) ∈ U := hBR₁ (mem_closedBall_self hR₁.le)
  obtain ⟨V, r₀, K_V, hr₀, hball_r₀, hV_cd, hV_lip, hV_eq⟩ :=
    exists_cutoff_charField hU hH (q₀ := q₀) h0_mem
  set T : ℝ := 1
  have hT : 0 < T := one_pos
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  let Φ : ℝ × CharState n → CharState n := fun p ↦ ODE.nonautFlow (fun _ ↦ V) (-T) T 0 p.2 p.1
  obtain ⟨hΦ_cd, hΦ_fd, _⟩ := autFlow_contDiffOn_and_variational hT hV_cd hV_lip
  obtain ⟨ν, U_init, hU_init_open, h0_U_init, hU_init_U, hν_cd, hinit_cd, hinit_H, hν_axis⟩ :=
    exists_boundary_momentum hU h0 hH hφ he₀_norm lam hp₀_pos hp₀_eq
  let init : ℝ × Euc n → CharState n := fun p ↦
    (P_H p.2, φ (P_H p.2) - p.1 + (lam / 2) * ‖P_H p.2‖ ^ 2,
      P_H (gradient φ (P_H p.2)) + lam • P_H p.2 + ν p • e₀)
  have hinit_zero : init (0, 0) = q₀ := (hν_axis.self_of_nhds).2.trans (by simp [q₀, z₀, ξ₀])
  obtain ⟨W, U_W, hU_W_open, h0_U_W, hW_cd, hW0, hW_sol, hW_axis, hW_hyperplane⟩ :=
    exists_characteristic_inverse hr₀ hT hV_cd hV_lip hV_eq he₀_norm hp₀_pos hp₀_eq
      hU_init_open h0_U_init hinit_cd (fun p ↦ hPH_apply p.2) hinit_zero
      (hν_axis.mono fun ε hε ↦ by rw [hε.2])
  let W_G : Set (ℝ × Euc n) := U_init ∩ {p | ⟪e₀, p.2⟫ ∈ Ioo (-T) T}
  have hW_G_open : IsOpen W_G :=
    hU_init_open.inter (isOpen_Ioo.preimage ((innerSL ℝ e₀).continuous.comp continuous_snd))
  have hstay : ∀ᶠ p : ℝ × Euc n in 𝓝 (0, 0), p ∈ W_G ∧
      (∀ s ∈ uIcc (0 : ℝ) ⟪e₀, p.2⟫, Φ (s, init p) ∈ ball q₀ r₀) ∧
      (∀ s ∈ uIcc (0 : ℝ) ⟪e₀, p.2⟫, s ∈ Ioo (-T) T) := by
    have h0q₀_mem : ((0 : ℝ), q₀) ∈ Ioo (-T) T ×ˢ (univ : Set (CharState n)) :=
      ⟨⟨by linarith, hT⟩, mem_univ _⟩
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (hΦ_cd.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds h0q₀_mem)) r₀ hr₀
    have hinit_cont0 : ContinuousAt init (0, 0) :=
      hinit_cd.continuousOn.continuousAt (hU_init_open.mem_nhds h0_U_init)
    have h_init_δ : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Euc n)), dist (init p) q₀ < δ := by
      filter_upwards [hinit_cont0.eventually (Metric.ball_mem_nhds (init (0, 0)) hδ)] with p hp
      simpa [Metric.mem_ball, hinit_zero] using hp
    have h_t_δ : ∀ᶠ p : ℝ × Euc n in 𝓝 (0, 0), |⟪e₀, p.2⟫| < min δ T := by
      have hcont : ContinuousAt (fun p : ℝ × Euc n ↦ |⟪e₀, p.2⟫|) (0, 0) := by fun_prop
      exact hcont.eventually (Iio_mem_nhds (by simpa using lt_min hδ hT))
    filter_upwards [hW_G_open.mem_nhds ⟨h0_U_init, by simp [hT]⟩, h_init_δ, h_t_δ]
      with p hpW hpinit hpt
    have habs : ∀ s ∈ uIcc (0 : ℝ) ⟪e₀, p.2⟫, |s| ≤ |⟪e₀, p.2⟫| := fun s hs ↦ by
      rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    refine ⟨hpW, fun s hs ↦ ?_,
      fun s hs ↦ abs_lt.mp ((habs s hs).trans_lt (hpt.trans_le (min_le_right _ _)))⟩
    have hdist : dist (s, init p) (0, q₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ((habs s hs).trans_lt (hpt.trans_le (min_le_left _ _))) hpinit
    simpa [Metric.mem_ball, Φ, ODE.nonautFlow_init (fun _ ↦ V) h0T] using hδ_ball hdist
  have hmap_W_cont0 : ContinuousAt (fun p : ℝ × Euc n ↦ (p.1, W p)) (0, 0) :=
    continuousAt_fst.prodMk (hW_cd.continuousOn.continuousAt (hU_W_open.mem_nhds h0_U_W))
  have hmap_W0 : ((0 : ℝ), W (0, 0)) = (0, 0) := by simp [hW0]
  have hgood_p : ∀ᶠ p : ℝ × Euc n in 𝓝 (0, 0),
      p ∈ U_W ∧ (Φ (⟪e₀, W p⟫, init (p.1, W p))).1 = p.2 ∧ (p.1, W p) ∈ W_G ∧
      (∀ s ∈ uIcc (0 : ℝ) ⟪e₀, W p⟫, Φ (s, init (p.1, W p)) ∈ ball q₀ r₀) ∧
      (∀ s ∈ uIcc (0 : ℝ) ⟪e₀, W p⟫, s ∈ Ioo (-T) T) := by
    filter_upwards [hU_W_open.mem_nhds h0_U_W, hW_sol,
      hmap_W_cont0.eventually (hmap_W0.symm ▸ hstay)] with p hpU hpG hpst
    exact ⟨hpU, hpG, hpst.1, hpst.2.1, hpst.2.2⟩
  obtain ⟨δ₀, hδ₀, hδ₀_good⟩ := Metric.eventually_nhds_iff.mp hgood_p
  obtain ⟨δ_ax, hδ_ax, hδ_ax_good⟩ := Metric.eventually_nhds_iff.mp (hν_axis.and hW_axis)
  let Q : ℝ × Euc n → CharState n := fun p ↦ Φ (⟪e₀, W p⟫, init (p.1, W p))
  let Ψ : ℝ → Euc n → ℝ := fun ε x ↦ (Q (ε, x)).2.1
  let P_sol : ℝ × Euc n → Euc n := fun p ↦ (Q p).2.2
  set ε_tmp : ℝ := min (δ₀ / 3) (δ_ax / 3)
  have hε_tmp : 0 < ε_tmp := by positivity
  set R_tmp : ℝ := min (δ₀ / 2) (R₁ / 2)
  have hR_tmp : 0 < R_tmp := by positivity
  have hR_tmp_lt : R_tmp < R₁ := (min_le_right _ _).trans_lt (half_lt_self hR₁)
  let Dom : Set (ℝ × Euc n) := Ioo (-ε_tmp) (2 * ε_tmp) ×ˢ ball (0 : Euc n) R_tmp
  have hDom_open : IsOpen Dom := isOpen_Ioo.prod isOpen_ball
  have hDom_sub : ∀ p ∈ Dom, dist p (0, (0 : Euc n)) < δ₀ := fun p hp ↦ by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
    have hb : ‖p.2‖ < R_tmp := by simpa [Metric.mem_ball] using hp.2
    exact max_lt (abs_lt.mpr ⟨by linarith [hp.1.1, min_le_left (δ₀ / 3) (δ_ax / 3)],
      by linarith [hp.1.2, min_le_left (δ₀ / 3) (δ_ax / 3)]⟩)
      (by linarith [min_le_left (δ₀ / 2) (R₁ / 2)])
  have hDom_ax : ∀ ε ∈ Ioo (-ε_tmp) (2 * ε_tmp), dist ε 0 < δ_ax := fun ε hε ↦ by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hε.1, min_le_right (δ₀ / 3) (δ_ax / 3)],
      by linarith [hε.2, min_le_right (δ₀ / 3) (δ_ax / 3)]⟩
  have hQ_cd : ContDiffOn ℝ 1 Q Dom :=
    (hΦ_cd.comp (((innerSL ℝ e₀).contDiff.comp contDiff_snd).contDiffOn.prodMk
      (hinit_cd.mono inter_subset_left)) fun p hp ↦ ⟨hp.2, mem_univ _⟩).comp
      (contDiffOn_fst.prodMk (hW_cd.mono fun p hp ↦ (hδ₀_good (hDom_sub p hp)).1))
      fun p hp ↦ (hδ₀_good (hDom_sub p hp)).2.2.1
  have hP_sol_cd : ContDiffOn ℝ 1 P_sol Dom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hQ_cd
  have hHJ_and_grad : ∀ p ∈ Dom,
      H (p.2, Ψ p.1 p.2, P_sol p) = H (0, φ 0 - p.1, ξ₀) ∧
      HasFDerivAt (Ψ p.1) (InnerProductSpace.toDual ℝ (Euc n) (P_sol p)) p.2 := by
    intro p hp
    obtain ⟨hpU, hpG, hpWG, hpball, hpIoo⟩ := hδ₀_good (hDom_sub p hp)
    set w₀ : Euc n := W p
    set t₀ : ℝ := ⟪e₀, w₀⟫
    set s₀ : CharState n := init (p.1, w₀)
    have hHJ : H (p.2, Ψ p.1 p.2, P_sol p) = H (0, φ 0 - p.1, ξ₀) := by
      have hQ_split : (p.2, Ψ p.1 p.2, P_sol p) = Q p := Prod.ext hpG.symm (Prod.ext rfl rfl)
      rw [hQ_split]
      exact (hamiltonian_const_along_flow hU hH hT hball_r₀ hV_cd hV_lip hV_eq hΦ_cd
        hpball hpIoo).trans (hinit_H (p.1, w₀) hpWG.1)
    refine ⟨hHJ, ?_⟩
    have hW_diff : DifferentiableAt ℝ (fun x ↦ W (p.1, x)) p.2 :=
      ((hW_cd.differentiableOn one_ne_zero p hpU).differentiableAt
        (hU_W_open.mem_nhds hpU)).comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
    have hinit_diff : DifferentiableAt ℝ (fun w ↦ init (p.1, w)) w₀ :=
      ((hinit_cd.differentiableOn one_ne_zero (p.1, w₀) hpWG.1).differentiableAt
        (hU_init_open.mem_nhds hpWG.1)).comp w₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 w₀).differentiableAt
    have hpair_fd : HasFDerivAt (fun x : Euc n ↦ (⟪e₀, W (p.1, x)⟫, init (p.1, W (p.1, x))))
        (((innerSL ℝ e₀).comp (fderiv ℝ (fun x ↦ W (p.1, x)) p.2)).prod
          ((fderiv ℝ (fun w ↦ init (p.1, w)) w₀).comp (fderiv ℝ (fun x ↦ W (p.1, x)) p.2))) p.2 :=
      ((innerSL ℝ e₀).hasFDerivAt.comp p.2 hW_diff.hasFDerivAt).prodMk
        (hinit_diff.hasFDerivAt.comp p.2 hW_diff.hasFDerivAt)
    have hΦ_at_p : HasFDerivAt Φ
        ((ContinuousLinearMap.toSpanSingleton ℝ (V (Q p))).coprod
          (fderiv ℝ (fun y ↦ Φ (t₀, y)) s₀)) (t₀, s₀) :=
      hΦ_fd (t₀, s₀) ⟨hpWG.2, mem_univ _⟩
    have hQ_slice_fd : HasFDerivAt (fun x ↦ Q (p.1, x))
        (((ContinuousLinearMap.toSpanSingleton ℝ (V (Q p))).coprod
            (fderiv ℝ (fun y ↦ Φ (t₀, y)) s₀)).comp
          (((innerSL ℝ e₀).comp (fderiv ℝ (fun x ↦ W (p.1, x)) p.2)).prod
            ((fderiv ℝ (fun w ↦ init (p.1, w)) w₀).comp
              (fderiv ℝ (fun x ↦ W (p.1, x)) p.2)))) p.2 :=
      show HasFDerivAt (Φ ∘ fun x : Euc n ↦ (⟪e₀, W (p.1, x)⟫, init (p.1, W (p.1, x)))) _ p.2 from
        hΦ_at_p.comp p.2 hpair_fd
    have hΨ_slice_fd :=
      ((ContinuousLinearMap.fst ℝ ℝ (Euc n)).comp
        (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n))).hasFDerivAt.comp p.2 hQ_slice_fd
    refine hΨ_slice_fd.congr_fderiv ?_
    ext v
    set dw : Euc n := fderiv ℝ (fun x ↦ W (p.1, x)) p.2 v
    set ds₀ : CharState n := fderiv ℝ (fun w ↦ init (p.1, w)) w₀ dw
    have hv_eq : v = ⟪e₀, dw⟫ • (V (Q p)).1 + (fderiv ℝ (fun y ↦ Φ (t₀, y)) s₀ ds₀).1 := by
      have hG_id : (fun x ↦ (Q (p.1, x)).1) =ᶠ[𝓝 p.2] id :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hp.2) fun x hx ↦
          (hδ₀_good (hDom_sub (p.1, x) ⟨hp.1, hx⟩)).2.1
      have h1 := (((ContinuousLinearMap.fst ℝ (Euc n) (ℝ × Euc n)).hasFDerivAt.comp p.2
        hQ_slice_fd).congr_of_eventuallyEq hG_id.symm).unique (hasFDerivAt_id p.2)
      simpa [dw, ds₀] using congrArg (fun L : Euc n →L[ℝ] Euc n ↦ L v) h1.symm
    have hinit_br : ds₀.2.1 - ⟪s₀.2.2, ds₀.1⟫ = 0 := by
      have hPHw₀_U : P_H w₀ ∈ U := hU_init_U (p.1, w₀) hpWG.1
      have hφ_d := (hφ.differentiableOn (by norm_num) (P_H w₀) hPHw₀_U).differentiableAt
        (hU.mem_nhds hPHw₀_U)
      have hψ0_d : HasFDerivAt (fun w : Euc n ↦ φ (P_H w) - p.1 + (lam / 2) * ‖P_H w‖ ^ 2)
          ((fderiv ℝ φ (P_H w₀)).comp P_H + (lam • innerSL ℝ (P_H w₀)).comp P_H) w₀ := by
        have h2 : HasFDerivAt (fun y : Euc n ↦ (lam / 2) * ‖y‖ ^ 2)
            (lam • innerSL ℝ (P_H w₀)) (P_H w₀) :=
          ((TauCeti.hasGradientAt_mul_norm_sq_add lam 0 (P_H w₀)).hasFDerivAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext u; simp)
        exact ((hφ_d.hasFDerivAt.comp w₀ P_H.hasFDerivAt).sub_const p.1).add
          (h2.comp w₀ P_H.hasFDerivAt)
      have hds1 : ds₀.1 = P_H dw :=
        congrArg (fun L : Euc n →L[ℝ] Euc n ↦ L dw)
          (((ContinuousLinearMap.fst ℝ (Euc n) (ℝ × Euc n)).hasFDerivAt.comp w₀
            hinit_diff.hasFDerivAt).unique P_H.hasFDerivAt)
      have hds21 : ds₀.2.1 = ⟪gradient φ (P_H w₀), P_H dw⟫ + lam * ⟪P_H w₀, P_H dw⟫ := by
        let π21 : CharState n →L[ℝ] ℝ :=
          (ContinuousLinearMap.fst ℝ ℝ (Euc n)).comp (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × Euc n))
        have hval := congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L dw)
          ((π21.hasFDerivAt.comp w₀ hinit_diff.hasFDerivAt).unique hψ0_d)
        simp only [π21, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', add_apply, smul_apply, innerSL_apply_apply,
          smul_eq_mul] at hval
        have hgr : fderiv ℝ φ (P_H w₀) (P_H dw) = ⟪gradient φ (P_H w₀), P_H dw⟫ := by
          rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
        rw [hval, hgr]
      have hPH_in : ⟪P_H (gradient φ (P_H w₀)), P_H dw⟫ = ⟪gradient φ (P_H w₀), P_H dw⟫ := by
        rw [hPH_symm, hPH_self]
      have hs0p : s₀.2.2 = P_H (gradient φ (P_H w₀)) + lam • P_H w₀ + ν (p.1, w₀) • e₀ := rfl
      rw [hds1, hds21, hs0p]
      simp only [inner_add_left, real_inner_smul_left, hPH_in, hPH_orth dw, mul_zero, add_zero]
      ring
    have hu_eval := lagrangeBracket_eq_zero_at_time hU hH hT hball_r₀ hV_cd hV_lip hV_eq
      hU_init_open hinit_cd (ε := p.1) (c_val := H (0, φ 0 - p.1, ξ₀)) hpWG.1
      (fun w hw ↦ hinit_H (p.1, w) hw) hpball hpIoo hinit_br
    have hV21 : (V (Q p)).2.1 = ⟪P_sol p, (V (Q p)).1⟫ := by
      rw [hV_eq (Q p) (hpball t₀ right_mem_uIcc)]; rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    change ⟪e₀, dw⟫ * (V (Q p)).2.1 + (fderiv ℝ (fun y ↦ Φ (t₀, y)) s₀ ds₀).2.1 = ⟪P_sol p, v⟫
    rw [hv_eq, hV21, hu_eval, inner_add_right, real_inner_smul_right]
  have hΨ_val0 : ∀ ε ∈ Ioo (-ε_tmp) (2 * ε_tmp), Ψ ε 0 = φ 0 - ε := fun ε hε ↦ by
    have hax := hδ_ax_good (hDom_ax ε hε)
    have hinit_ε : init (ε, 0) = (0, φ 0 - ε, ξ₀) := hax.1.2
    simp [Ψ, Q, hax.2, Φ, ODE.nonautFlow_init (fun _ ↦ V) h0T, hinit_ε]
  have hP_val0 : ∀ ε ∈ Ioo (-ε_tmp) (2 * ε_tmp), P_sol (ε, 0) = ξ₀ := fun ε hε ↦ by
    have hax := hδ_ax_good (hDom_ax ε hε)
    have hinit_ε : init (ε, 0) = (0, φ 0 - ε, ξ₀) := hax.1.2
    simp [P_sol, Q, hax.2, Φ, ODE.nonautFlow_init (fun _ ↦ V) h0T, hinit_ε]
  have hΨ_fd0 : ∀ ε ∈ Ioo (-ε_tmp) (2 * ε_tmp), fderiv ℝ (Ψ ε) 0 = fderiv ℝ φ 0 := fun ε hε ↦ by
    rw [(hHJ_and_grad (ε, 0) ⟨hε, mem_ball_self hR_tmp⟩).2.fderiv, hP_val0 ε hε, toDual_gradient]
  have hHess0 : ∀ v : Euc n,
      (a₀ / 2) * ‖v‖ ^ 2 ≤ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x - fderiv ℝ φ x) 0 v v := by
    have h0_Dom : ((0 : ℝ), (0 : Euc n)) ∈ Dom :=
      ⟨⟨by linarith, by linarith⟩, mem_ball_self hR_tmp⟩
    refine hessian_gap_at_zero hU h0 hH hφ he₀_norm rfl hp₀_pos hp₀_eq ha₀ hR_tmp rfl rfl rfl
      (P0 := fun x ↦ P_sol (0, x)) (ν0 := fun x ↦ ν (0, x))
      (((hP_sol_cd.differentiableOn one_ne_zero _ h0_Dom).differentiableAt
        (hDom_open.mem_nhds h0_Dom)).comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : Euc n)).differentiableAt)
      (((hν_cd.differentiableOn one_ne_zero _ h0_U_init).differentiableAt
        (hU_init_open.mem_nhds h0_U_init)).comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : Euc n)).differentiableAt)
      (by simpa using hΨ_val0 0 ⟨by linarith, by linarith⟩)
      (hP_val0 0 ⟨by linarith, by linarith⟩)
      (fun x hx ↦ by simpa using hHJ_and_grad (0, x) ⟨⟨by linarith, by linarith⟩, hx⟩)
      (fun u hu ↦ by
        have hPu : P_H u = u := by rw [hPH_apply, hu, zero_smul, sub_zero]
        have hcont_ray : ContinuousAt (fun t : ℝ ↦ t • u) 0 := by fun_prop
        filter_upwards [hcont_ray.eventually ((zero_smul ℝ u).symm ▸ hW_hyperplane)] with t ht
        have ht_orth : ⟪e₀, t • u⟫ = 0 := by rw [real_inner_smul_right, hu, mul_zero]
        have htP : P_H (t • u) = t • u := by rw [map_smul, hPu]
        change P_sol (0, t • u) = P_H (gradient φ (t • u)) + lam • (t • u) + ν (0, t • u) • e₀
        simp only [P_sol, Q, ht ht_orth, ht_orth, Φ, ODE.nonautFlow_init (fun _ ↦ V) h0T, init,
          htP])
  set μ : ℝ := a₀ / 16
  have hμ : 0 < μ := by positivity
  have hCD_tmp := contDiffOn_two_and_joint_continuous hε_tmp hDom_open hP_sol_cd
    (fun ε hε x hx ↦ (hHJ_and_grad (ε, x) ⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, hx⟩).2)
  have hHess_cont0 : ContinuousWithinAt (fun ε : ℝ ↦ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x) 0)
      (Icc 0 ε_tmp) 0 :=
    (hCD_tmp.2.2.comp (continuousOn_id.prodMk continuousOn_const)
      fun ε hε ↦ ⟨hε, mem_ball_self hR_tmp⟩) 0 ⟨le_rfl, hε_tmp.le⟩
  obtain ⟨δ_H, hδ_H, hδ_H_bound⟩ := Metric.continuousWithinAt_iff.mp hHess_cont0 (a₀ / 4)
    (by positivity)
  set ε₁ : ℝ := min ε_tmp (δ_H / 2)
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁_le : ε₁ ≤ ε_tmp := min_le_left _ _
  have hIcc_sub : Icc 0 ε₁ ×ˢ ball (0 : Euc n) R_tmp ⊆ Icc 0 ε_tmp ×ˢ ball (0 : Euc n) R_tmp :=
    prod_mono (Icc_subset_Icc_right hε₁_le) subset_rfl
  have hIcc_Dom : Icc 0 ε₁ ×ˢ ball (0 : Euc n) R_tmp ⊆ Dom := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2, hε₁_le]⟩, hp.2⟩
  refine ⟨R_tmp, ε₁, μ, Ψ, hR_tmp, hR_tmp_lt, hε₁, hμ,
    ((continuous_fst.comp continuous_snd).comp_continuousOn hQ_cd.continuousOn).mono hIcc_Dom,
    fun ε hε ↦ hCD_tmp.1 ε ⟨hε.1, hε.2.trans hε₁_le⟩,
    hCD_tmp.2.1.mono hIcc_sub, hCD_tmp.2.2.mono hIcc_sub,
    fun ε hε ↦ hΨ_val0 ε ⟨by linarith [hε.1], by linarith [hε.2, hε₁_le]⟩,
    fun ε hε ↦ hΨ_fd0 ε ⟨by linarith [hε.1], by linarith [hε.2, hε₁_le]⟩, ?_, ?_⟩
  · intro ε hε v
    have hε_in : ε ∈ Icc 0 ε_tmp := ⟨hε.1, hε.2.trans hε₁_le⟩
    have hnorm_diff :
        ‖fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x) 0 - fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x) 0‖ ≤
          a₀ / 4 := by
      have hdist_ε : dist ε 0 < δ_H := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
        exact hε.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_H))
      rw [← dist_eq_norm]; exact (hδ_H_bound hε_in hdist_ε).le
    have hD2_diff : ∀ ε' ∈ Icc 0 ε_tmp,
        fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε') x - fderiv ℝ φ x) 0 =
          fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε') x) 0 - fderiv ℝ (fun x ↦ fderiv ℝ φ x) 0 :=
      fun ε' hε' ↦ fderiv_sub
        (((hCD_tmp.1 ε' hε').fderiv_of_isOpen isOpen_ball (by norm_num)).differentiableOn
          one_ne_zero 0 (mem_ball_self hR_tmp) |>.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self hR_tmp)))
        ((hφ.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero 0 h0
          |>.differentiableAt (hU.mem_nhds h0))
    have hsub_eval :
        |fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x - fderiv ℝ φ x) 0 v v -
          fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x - fderiv ℝ φ x) 0 v v| ≤ (a₀ / 4) * ‖v‖ ^ 2 := by
      have hident : fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x - fderiv ℝ φ x) 0 v v -
            fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x - fderiv ℝ φ x) 0 v v =
          (fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x) 0 - fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x) 0) v v := by
        rw [hD2_diff ε hε_in, hD2_diff 0 ⟨le_rfl, hε_tmp.le⟩]; simp only [sub_apply]; ring
      rw [hident, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x) 0 - fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x) 0) v v‖
          ≤ ‖(fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x) 0 - fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x) 0) v‖ *
              ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x) 0 - fderiv ℝ (fun x ↦ fderiv ℝ (Ψ 0) x) 0‖ *
              ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ ≤ ((a₀ / 4) * ‖v‖) * ‖v‖ := by gcongr
        _ = (a₀ / 4) * ‖v‖ ^ 2 := by ring
    have h0_lb := hHess0 v
    have habs := abs_sub_le_iff.mp hsub_eval
    have h4μ : 4 * μ = a₀ / 4 := by simp [μ]; ring
    rw [h4μ]; linarith [habs.2]
  · intro ε hε x hx
    have hp := hHJ_and_grad (ε, x) (hIcc_Dom ⟨hε, hx⟩)
    have hgrad_eq : gradient (Ψ ε) x = P_sol (ε, x) := by
      rw [gradient, hp.2.fderiv, LinearIsometryEquiv.symm_apply_apply]
    rw [hgrad_eq]
    exact hp.1

end Papers.arxiv_2202_14008
