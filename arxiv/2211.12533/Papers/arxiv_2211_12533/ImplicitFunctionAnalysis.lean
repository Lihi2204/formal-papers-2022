module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Molinarolo, "Existence of
   solutions for a singularly perturbed nonlinear non-autonomous transmission problem",
   arXiv:2211.12533, https://arxiv.org/abs/2211.12533. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12533.LimitingSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Section 7: Application of the Real-Analytic Implicit Function Theorem

This module formalizes Section 7 (`\label{applicationIFT}`) of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`), proving real analyticity of the nonlinear boundary integral operator
`M = (M₁, M₂, M₃)`, invertibility of its partial Fréchet differential at `(0, q₀)`, and existence
and local graph-uniqueness of the real-analytic density family `(Φ^o, Φ^i, Z, Ψ^i)`.

## Main declarations

* `Papers.arxiv_2211_12533.fderiv_snd_nemytskiiC1HolderOp_apply`,
  `Papers.arxiv_2211_12533.fderiv_snd_nemytskiiHolderOnHolder_apply`:
  Remark 7.3 (`differenzialeN_H`, `d_vN_Hformula`).
* `Papers.arxiv_2211_12533.taylorRemFOp`,
  `Papers.arxiv_2211_12533.analyticOnNhd_taylorRemFOp`:
  Lemma 7.4 (`Fana`).
* `Papers.arxiv_2211_12533.integralSystemMap`,
  `Papers.arxiv_2211_12533.integralSystemMap_eq_zero_iff`:
  operator `M` and Proposition 7.1 (`Me=0`), assuming `HasRealAnalyticNemytskii` so that `M` maps
  into the Hölder target spaces (see `README.md#formalization-notes`).
* `Papers.arxiv_2211_12533.analyticOnNhd_integralSystemMap`:
  Proposition 7.5 (`Mana`).
* `Papers.arxiv_2211_12533.integralSystemMap_zero_iff_and_existsUnique`:
  Proposition 7.6 (`M0=0`).
* `Papers.arxiv_2211_12533.partialFDerivIntegralSystemMapZeroCLE`:
  Lemma 7.7 (`dMiso`).
* `Papers.arxiv_2211_12533.exists_analyticOnNhd_implicitDensities`,
  `Papers.arxiv_2211_12533.implicitRadius`, `Papers.arxiv_2211_12533.implicitDensities`:
  Theorem 7.8 (`ThmM`).

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`, lines 658–914):
  Proposition 7.1 (`Me=0`), Definition 7.2 (`\mathcal{N}_H`), Remark 7.3 (`differenzialeN_H`),
  Lemma 7.4 (`Fana`), Proposition 7.5 (`Mana`), Proposition 7.6 (`M0=0`), Lemma 7.7 (`dMiso`),
  and Theorem 7.8 (`ThmM`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section Remark7_3

/-- Target Banach space `C^{1,α}(∂Ωo) × C^{1,α}(∂Ωi) × C^{0,α}(∂Ωi)` of `M = (M₁, M₂, M₃)`. -/
abbrev IntegralSystemTarget {n : ℕ} (α : ℝ≥0)
    (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi × TauCeti.HolderSpace α (frontier Ωi) ℝ

theorem analyticAt_clm_apply {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : X → E →L[ℝ] F} {u : X → E} {x : X}
    (hT : AnalyticAt ℝ T x) (hu : AnalyticAt ℝ u x) :
    AnalyticAt ℝ (fun y ↦ T y (u y)) x :=
  (((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (T x, u x)).comp
    (x := x) (hT.prod hu)).congr (Eventually.of_forall fun _ ↦ rfl)

theorem analyticAt_smul_fun {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : X → ℝ} {u : X → E} {x : X}
    (hc : AnalyticAt ℝ c x) (hu : AnalyticAt ℝ u x) :
    AnalyticAt ℝ (fun y ↦ c y • u y) x :=
  (((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).analyticAt_bilinear (c x, u x)).comp
    (x := x) (hc.prod hu)).congr (Eventually.of_forall fun _ ↦ rfl)

theorem analyticAt_add_fun {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {x : X} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y ↦ f y + g y) x :=
  (hf.add hg).congr (Eventually.of_forall fun y ↦ Pi.add_apply f g y)

theorem analyticAt_sub_fun {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {x : X} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y ↦ f y - g y) x :=
  (hf.sub hg).congr (Eventually.of_forall fun y ↦ Pi.sub_apply f g y)

theorem analyticAt_mul_fun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y ↦ f y * g y) x :=
  (hf.mul hg).congr (Eventually.of_forall fun y ↦ Pi.mul_apply f g y)

theorem analyticAt_pow_fun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x) (m : ℕ) :
    AnalyticAt ℝ (fun y ↦ f y ^ m) x :=
  (hf.pow m).congr (Eventually.of_forall fun y ↦ Pi.pow_apply f m y)

/-- **Remark 7.3 (`C^{1,α}` case)** (`\label{differenzialeN_H}`, `\eqref{d_vN_Hformula}`):
For `𝒩_H` real analytic on `(-ε₀, ε₀) × C^{1,α}(∂Ωi)`, its partial Fréchet differential in `v`
satisfies `(d_v 𝒩_H(ε, v) · w)(t) = (∂_ζ H)(ε, t, v(t)) * w(t)`. -/
theorem fderiv_snd_nemytskiiC1HolderOp_apply {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasC1HolderNemytskii α ε₀ Ωi H) {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀)
    (v w : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    fderiv ℝ (nemytskiiC1HolderOp hH) (ε, v) (0, w) t = partialZeta H ε t.1 (v t) * w t := by
  let NH := nemytskiiC1HolderOp hH
  have hNH := analyticOnNhd_nemytskiiC1HolderOp hH (ε, v) ⟨hε, Set.mem_univ v⟩
  have hdiff_line : ∀ u : BoundaryC1Holder α Ωi,
      HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s * u t))
        ((fderiv ℝ NH (ε, v) (0, u)) t) 0 := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (ε, v + s • u)) (0, u) 0 :=
      (hasDerivAt_const 0 ε).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v |>.congr_deriv (one_smul ℝ u))
    have hNH0 : HasFDerivAt NH (fderiv ℝ NH (ε, v)) (ε, v + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact hNH.differentiableAt.hasFDerivAt
    have h2 := hNH0.comp_hasDerivAt 0 h1
    have h3 := ((BoundaryC1Holder.evalCLM t).hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv
      (BoundaryC1Holder.evalCLM_apply t _)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply, NH]
    rw [BoundaryC1Holder.evalCLM_apply, nemytskiiC1HolderOp_apply hH hε,
      BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, smul_eq_mul]
  let c1 : BoundaryC1Holder α Ωi := BoundaryC1Holder.constCLM 1
  have hz_diff : HasDerivAt (fun z : ℝ ↦ H ε t.1 z) ((fderiv ℝ NH (ε, v) (0, c1)) t) (v t) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s))
        ((fderiv ℝ NH (ε, v) (0, c1)) t) 0 :=
      (hdiff_line c1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [c1]; rw [BoundaryC1Holder.constCLM_apply, mul_one])
    have h1_at : HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s))
        ((fderiv ℝ NH (ε, v) (0, c1)) t) (id (v t) - v t) := by
      dsimp only [id_eq]; rw [sub_self]; exact h1
    have htr := HasDerivAt.comp (h := fun x ↦ id x - v t) (v t) h1_at
      ((hasDerivAt_id (v t)).sub_const (v t))
    exact (htr.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_apply, id_eq]
      exact congrArg (H ε t.1) (by ring))).congr_deriv (mul_one _)
  have hpz : partialZeta H ε t.1 (v t) = (fderiv ℝ NH (ε, v) (0, c1)) t := by
    rw [partialZeta_def]; exact hz_diff.deriv
  have hw_scalar : HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s * w t))
      (partialZeta H ε t.1 (v t) * w t) 0 := by
    rw [hpz]
    have hlin : HasDerivAt (fun s : ℝ ↦ v t + s * w t) (w t) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (w t)).const_add (v t)).congr_deriv (one_mul (w t))
    have hz_at : HasDerivAt (fun z : ℝ ↦ H ε t.1 z)
        ((fderiv ℝ NH (ε, v) (0, c1)) t) (v t + (0 : ℝ) * w t) := by
      rw [zero_mul, add_zero]; exact hz_diff
    exact hz_at.comp 0 hlin
  exact (hdiff_line w).unique hw_scalar

/-- Partial Fréchet derivative of `nemytskiiC1HolderOp` with respect to `ε`. -/
theorem fderiv_fst_nemytskiiC1HolderOp_apply {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasC1HolderNemytskii α ε₀ Ωi H) {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀)
    (v : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    fderiv ℝ (nemytskiiC1HolderOp hH) (ε, v) (1, 0) t = partialEps H ε t.1 (v t) := by
  let NH := nemytskiiC1HolderOp hH
  have hNH := analyticOnNhd_nemytskiiC1HolderOp hH (ε, v) ⟨hε, Set.mem_univ v⟩
  have h1 : HasDerivAt (fun r : ℝ ↦ (r, v)) (1, 0) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε v)
  have h2 := hNH.differentiableAt.hasFDerivAt.comp_hasDerivAt ε h1
  have h3 := (BoundaryC1Holder.evalCLM t).hasFDerivAt.comp_hasDerivAt ε h2
  have hev : (fun r : ℝ ↦ H r t.1 (v t)) =ᶠ[𝓝 ε]
      fun r ↦ BoundaryC1Holder.evalCLM t (NH (r, v)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with r hr
    rw [BoundaryC1Holder.evalCLM_apply]
    exact (nemytskiiC1HolderOp_apply hH hr v t).symm
  rw [partialEps_def, ← BoundaryC1Holder.evalCLM_apply t]
  exact (h3.congr_of_eventuallyEq hev).deriv.symm

/-- Real analyticity of a Nemytskii operator on `(-ε₀, ε₀) × C^{0,α}(∂Ωi) → C^{0,α}(∂Ωi)`. -/
def HasHolderOnHolderNemytskii {n : ℕ} (α : ℝ≥0) (ε₀ : ℝ)
    (Ωi : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∃ NH : ℝ × TauCeti.HolderSpace α (frontier Ωi) ℝ → TauCeti.HolderSpace α (frontier Ωi) ℝ,
    AnalyticOnNhd ℝ NH (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) ∧
    ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ v : TauCeti.HolderSpace α (frontier Ωi) ℝ, ∀ t : frontier Ωi,
      NH (ε, v) t = H ε t.1 (v t)

/-- **Remark 7.3 (`C^{0,α}` case)** (`\label{differenzialeN_H}`, `main.tex:699–700`):
For `NH` real analytic from `(-ε₀, ε₀) × C^{0,α}(∂Ωi)` to `C^{0,α}(∂Ωi)`,
`(d_v NH(ε, v) · w)(t) = (∂_ζ H)(ε, t, v(t)) * w(t)`. -/
theorem fderiv_snd_nemytskiiHolderOnHolder_apply {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {NH : ℝ × TauCeti.HolderSpace α (frontier Ωi) ℝ → TauCeti.HolderSpace α (frontier Ωi) ℝ}
    (hNH_ana : AnalyticOnNhd ℝ NH (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ))
    (hNH_val : ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ v : TauCeti.HolderSpace α (frontier Ωi) ℝ,
      ∀ t : frontier Ωi, NH (ε, v) t = H ε t.1 (v t))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀)
    (v w : TauCeti.HolderSpace α (frontier Ωi) ℝ) (t : frontier Ωi) :
    fderiv ℝ NH (ε, v) (0, w) t = partialZeta H ε t.1 (v t) * w t := by
  have hNH := hNH_ana (ε, v) ⟨hε, Set.mem_univ v⟩
  have hdiff_line : ∀ u : TauCeti.HolderSpace α (frontier Ωi) ℝ,
      HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s * u t))
        ((fderiv ℝ NH (ε, v) (0, u)) t) 0 := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (ε, v + s • u)) (0, u) 0 :=
      (hasDerivAt_const 0 ε).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v |>.congr_deriv (one_smul ℝ u))
    have hNH0 : HasFDerivAt NH (fderiv ℝ NH (ε, v)) (ε, v + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact hNH.differentiableAt.hasFDerivAt
    have h2 := hNH0.comp_hasDerivAt 0 h1
    have h3 := ((TauCeti.HolderSpace.evalCLM (α := α) (Y := ℝ) t).hasFDerivAt.comp_hasDerivAt
      0 h2).congr_deriv (TauCeti.HolderSpace.evalCLM_apply t _)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [TauCeti.HolderSpace.evalCLM_apply, hNH_val ε hε,
      TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul]
  let c1 : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    TauCeti.HolderSpace.constL (α := α) (X := frontier Ωi) (1 : ℝ)
  have hc1_val : c1 t = 1 := by simp [c1, TauCeti.HolderSpace.constL_apply]
  have hz_diff : HasDerivAt (fun z : ℝ ↦ H ε t.1 z) ((fderiv ℝ NH (ε, v) (0, c1)) t) (v t) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s))
        ((fderiv ℝ NH (ε, v) (0, c1)) t) 0 :=
      (hdiff_line c1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only; rw [hc1_val, mul_one])
    have h1_at : HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s))
        ((fderiv ℝ NH (ε, v) (0, c1)) t) (id (v t) - v t) := by
      dsimp only [id_eq]; rw [sub_self]; exact h1
    have htr := HasDerivAt.comp (h := fun x ↦ id x - v t) (v t) h1_at
      ((hasDerivAt_id (v t)).sub_const (v t))
    exact (htr.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_apply, id_eq]
      exact congrArg (H ε t.1) (by ring))).congr_deriv (mul_one _)
  have hpz : partialZeta H ε t.1 (v t) = (fderiv ℝ NH (ε, v) (0, c1)) t := by
    rw [partialZeta_def]; exact hz_diff.deriv
  have hw_scalar : HasDerivAt (fun s : ℝ ↦ H ε t.1 (v t + s * w t))
      (partialZeta H ε t.1 (v t) * w t) 0 := by
    rw [hpz]
    have hlin : HasDerivAt (fun s : ℝ ↦ v t + s * w t) (w t) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (w t)).const_add (v t)).congr_deriv (one_mul (w t))
    have hz_at : HasDerivAt (fun z : ℝ ↦ H ε t.1 z)
        ((fderiv ℝ NH (ε, v) (0, c1)) t) (v t + (0 : ℝ) * w t) := by
      rw [zero_mul, add_zero]; exact hz_diff
    exact hz_at.comp 0 hlin
  exact (hdiff_line w).unique hw_scalar

/-- Spatial `C^{1,α}(∂Ωi)` representative of `t ↦ (∂_ε F)(0, t, ζ^i)` supplied automatically by
`\eqref{realanalhp}` (`HasRealAnalyticNemytskii`). -/
def partialEpsZeroBoundaryOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) (ζi : ℝ) : BoundaryC1Holder α Ωi :=
  fderiv ℝ (nemytskiiOpF hra) (0, BoundaryC1Holder.constCLM ζi) (1, 0)

@[simp]
theorem partialEpsZeroBoundaryOp_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) (ζi : ℝ) (t : frontier Ωi) :
    partialEpsZeroBoundaryOp hra ζi t = partialEps F 0 t.1 ζi := by
  dsimp only [partialEpsZeroBoundaryOp]
  let v₀ : BoundaryC1Holder α Ωi := BoundaryC1Holder.constCLM ζi
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    ⟨neg_lt_zero.mpr (criticalRadius_pos hdom), criticalRadius_pos hdom⟩
  have hNF := analyticOnNhd_nemytskiiOpF hra (0, v₀) ⟨h0, Set.mem_univ v₀⟩
  have h1 : HasDerivAt (fun r : ℝ ↦ (r, v₀)) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 v₀)
  have h2 := hNF.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 := (BoundaryC1Holder.evalCLM t).hasFDerivAt.comp_hasDerivAt 0 h2
  have hev : (fun r : ℝ ↦ F r t.1 ζi) =ᶠ[𝓝 0]
      fun r ↦ BoundaryC1Holder.evalCLM t (nemytskiiOpF hra (r, v₀)) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with r hr
    dsimp only [v₀]
    rw [BoundaryC1Holder.evalCLM_apply, nemytskiiOpF_apply hra hr,
      BoundaryC1Holder.constCLM_apply]
  rw [partialEps_def, ← BoundaryC1Holder.evalCLM_apply t]
  exact (h3.congr_of_eventuallyEq hev).deriv.symm

end Remark7_3

section Lemma7_4

private lemma iteratedDeriv_two_line_F {n : ℕ} {ε₀ : ℝ} {Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hF : HasC2BoundaryData ε₀ Ωi F)
    (a b : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-ε₀) ε₀)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ frontier Ωi) :
    iteratedDeriv 2 (fun s ↦ F s t (a + s * b)) r =
      partialEps2 F r t (a + r * b) + 2 * b * partialEpsZeta F r t (a + r * b) +
        b ^ 2 * partialZeta2 F r t (a + r * b) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ F p.1 t p.2
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) := hasC2BoundaryData_iff.mp hF t ht
  have hopen : IsOpen (Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  let γ : ℝ → ℝ × ℝ := fun s ↦ (s, a + s * b)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (1, b) s := fun s ↦ by
    have hd := (hasDerivAt_id s).prodMk (((hasDerivAt_id s).mul_const b).const_add a)
    rw [one_mul] at hd
    exact hd
  have hf10 : ∀ s ∈ Set.Ioo (-ε₀) ε₀, ∀ z : ℝ,
      partialEps F s t z = fderiv ℝ g (s, z) (1, 0) := fun s hs z ↦ by
    have hmem : (s, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hs, Set.mem_univ z⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    rw [partialEps_def]
    exact (hdiff.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))).deriv
  have hf01 : ∀ s ∈ Set.Ioo (-ε₀) ε₀, ∀ z : ℝ,
      partialZeta F s t z = fderiv ℝ g (s, z) (0, 1) := fun s hs z ↦ by
    have hmem : (s, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hs, Set.mem_univ z⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    rw [partialZeta_def]
    exact (hdiff.comp_hasDerivAt z ((hasDerivAt_const z s).prodMk (hasDerivAt_id z))).deriv
  have hderiv1 : ∀ s ∈ Set.Ioo (-ε₀) ε₀,
      deriv (fun u ↦ F u t (a + u * b)) s = fderiv ℝ g (γ s) (1, b) := fun s hs ↦ by
    have hmem : γ s ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hs, Set.mem_univ _⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    exact (hdiff.comp_hasDerivAt s (hγ_deriv s)).deriv
  let z : ℝ := a + r * b
  have hmem : (r, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ z⟩
  have hg_at : ContDiffAt ℝ 2 g (r, z) := hg_cd.contDiffAt (hopen.mem_nhds hmem)
  have hG_diff : DifferentiableAt ℝ (fderiv ℝ g) (r, z) :=
    (hg_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ g) (r, z) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ g) (r, z) (1, 0) (0, 1) :=
    (hg_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hev_pe : (fun s ↦ partialEps F s t z) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ g (s, z) (1, 0) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hf10 s hs z
  have hpe2 : partialEps2 F r t z = fderiv ℝ (fderiv ℝ g) (r, z) (1, 0) (1, 0) := by
    rw [partialEps2_def, hev_pe.deriv_eq]
    have hd1 := hG_diff.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt r hd1).deriv
  have hev_pz : (fun s ↦ partialZeta F s t z) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ g (s, z) (0, 1) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hf01 s hs z
  have hpez : partialEpsZeta F r t z = fderiv ℝ (fderiv ℝ g) (r, z) (1, 0) (0, 1) := by
    rw [partialEpsZeta_def, hev_pz.deriv_eq]
    have hd1 := hG_diff.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt r hd1).deriv
  have hpz_all : (fun w ↦ partialZeta F r t w) = fun w ↦ fderiv ℝ g (r, w) (0, 1) :=
    funext fun w ↦ hf01 r hr w
  have hpz2 : partialZeta2 F r t z = fderiv ℝ (fderiv ℝ g) (r, z) (0, 1) (0, 1) := by
    rw [partialZeta2_def, hpz_all]
    have hd1 := hG_diff.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt z hd1).deriv
  have hev_dh : deriv (fun u ↦ F u t (a + u * b)) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ g (γ s) (1, b) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hderiv1 s hs
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev_dh.deriv_eq]
  have hd_γG := hG_diff.hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)
  have hd_all := ((ContinuousLinearMap.apply ℝ ℝ (1, b)).hasFDerivAt.comp_hasDerivAt
    r hd_γG).deriv
  change deriv (⇑(ContinuousLinearMap.apply ℝ ℝ (1, b)) ∘ fderiv ℝ g ∘ γ) r = _
  rw [hd_all]
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsplit : ((1 : ℝ), b) = (1, 0) + b • (0, 1) := by ext <;> simp
  rw [hsplit]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hsymm, ← hpe2, ← hpez, ← hpz2]
  ring

/-- Operator `(\epsilon, \psi^i) \mapsto \tilde{F}(\epsilon, \cdot, \zeta^i,
(1/2 I + W_{\partial\Omega^i})[\psi^i](\cdot))` of Lemma 7.4 (`\label{Fana}`). -/
def taylorRemFOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) (ζi : ℝ)
    (p : ℝ × BoundaryC1Holder α Ωi) : BoundaryC1Holder α Ωi :=
  let EN := ℝ × BoundaryC1Holder α Ωi
  let b := doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn p.2
  let A_pair : EN → (EN →L[ℝ] EN →L[ℝ] BoundaryC1Holder α Ωi) :=
    fun h ↦ fderiv ℝ (fderiv ℝ (nemytskiiOpF hra)) (h.1, BoundaryC1Holder.constCLM ζi + h.2)
  let I_pair := ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • A_pair (τ • (p.1, p.1 • b))
  I_pair (1, b) (1, b)

/-- **Lemma 7.4** (`\label{Fana}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, `taylorRemFOp` is real analytic
from `(-ε₀, ε₀) × C^{1,α}(∂Ωi)` to `C^{1,α}(∂Ωi)` and evaluates pointwise to
`\tilde{F}(ε, t, ζ^i, (1/2 I + W_{∂Ωi})[ψ^i](t))`. -/
theorem analyticOnNhd_taylorRemFOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (_hζ : HasZeroOrderMatch hdom fo F ζi)
    (_hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    AnalyticOnNhd ℝ (taylorRemFOp hdom hra ζi)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) ×ˢ Set.univ) := by
  let ε₀ := criticalRadius Ωo Ωi
  let EN := ℝ × BoundaryC1Holder α Ωi
  let U : Set EN := Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ
  have hNF2 : AnalyticOnNhd ℝ (fun q : EN ↦ fderiv ℝ (fderiv ℝ (nemytskiiOpF hra)) q) U :=
    ((analyticOnNhd_nemytskiiOpF hra).fderiv).fderiv
  have hshift : AnalyticOnNhd ℝ (fun h : EN ↦ (h.1, BoundaryC1Holder.constCLM ζi + h.2)) U :=
    fun _ _ ↦ analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
  let A_pair : EN → (EN →L[ℝ] EN →L[ℝ] BoundaryC1Holder α Ωi) :=
    fun h ↦ fderiv ℝ (fderiv ℝ (nemytskiiOpF hra)) (h.1, BoundaryC1Holder.constCLM ζi + h.2)
  have hA : AnalyticOnNhd ℝ A_pair U := hNF2.comp hshift fun h hh ↦ ⟨hh.1, Set.mem_univ _⟩
  have hstar : ∀ h ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • h ∈ U := fun h hh τ hτ ↦ by
    refine ⟨Set.mem_Ioo.mpr ?_, Set.mem_univ _⟩
    have hh1 := Set.mem_Ioo.mp hh.1
    change -ε₀ < τ * h.1 ∧ τ * h.1 < ε₀
    constructor <;> nlinarith [hh1.1, hh1.2, hτ.1, hτ.2]
  let I_pair : EN → (EN →L[ℝ] EN →L[ℝ] BoundaryC1Holder α Ωi) :=
    fun h ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • A_pair (τ • h)
  have hI : AnalyticOnNhd ℝ I_pair U := hA.setIntegral_Ioo_one_sub_smul hstar
  let bOp := (doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
    hdom.hΩi_ext_conn).toContinuousLinearMap
  have hb_ana : AnalyticOnNhd ℝ (fun p : EN ↦ bOp p.2) U :=
    fun _ _ ↦ (bOp.analyticAt _).comp analyticAt_snd
  have hh_map : AnalyticOnNhd ℝ (fun p : EN ↦ (p.1, p.1 • bOp p.2)) U := fun p hp ↦
    analyticAt_fst.prod
      (((ContinuousLinearMap.lsmul ℝ ℝ (E := BoundaryC1Holder α Ωi)).analyticAt_bilinear
        _).comp (analyticAt_fst.prod (hb_ana p hp)))
  have hI_comp : AnalyticOnNhd ℝ (fun p : EN ↦ I_pair (p.1, p.1 • bOp p.2)) U :=
    hI.comp hh_map fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
  have hdir : AnalyticOnNhd ℝ (fun p : EN ↦ ((1 : ℝ), bOp p.2)) U :=
    fun p hp ↦ analyticAt_const.prod (hb_ana p hp)
  have hev1 : AnalyticOnNhd ℝ (fun p : EN ↦ I_pair (p.1, p.1 • bOp p.2) (1, bOp p.2)) U :=
    fun p hp ↦ ((ContinuousLinearMap.id ℝ
      (EN →L[ℝ] EN →L[ℝ] BoundaryC1Holder α Ωi)).analyticAt_bilinear _).comp
      ((hI_comp p hp).prod (hdir p hp))
  exact fun p hp ↦ ((ContinuousLinearMap.id ℝ
    (EN →L[ℝ] BoundaryC1Holder α Ωi)).analyticAt_bilinear _).comp ((hev1 p hp).prod (hdir p hp))

theorem taylorRemFOp_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (ψi : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    taylorRemFOp hdom hra ζi (ε, ψi) t =
      taylorRemF F ε t.1 ζi
        ((2 : ℝ)⁻¹ * ψi t + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi t) := by
  let ε₀ := criticalRadius Ωo Ωi
  let EN := ℝ × BoundaryC1Holder α Ωi
  let U : Set EN := Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ
  let b := doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn ψi
  have hb_val : b t = (2 : ℝ)⁻¹ * ψi t +
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi t := by
    dsimp only [b]
    rw [doubleLayerHalfAddCLE_apply, BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
      smul_eq_mul]
  let A_pair : EN → (EN →L[ℝ] EN →L[ℝ] BoundaryC1Holder α Ωi) :=
    fun h ↦ fderiv ℝ (fderiv ℝ (nemytskiiOpF hra)) (h.1, BoundaryC1Holder.constCLM ζi + h.2)
  have hNF2 : AnalyticOnNhd ℝ (fun q : EN ↦ fderiv ℝ (fderiv ℝ (nemytskiiOpF hra)) q) U :=
    ((analyticOnNhd_nemytskiiOpF hra).fderiv).fderiv
  have hshift : AnalyticOnNhd ℝ (fun h : EN ↦ (h.1, BoundaryC1Holder.constCLM ζi + h.2)) U :=
    fun _ _ ↦ analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
  have hA : AnalyticOnNhd ℝ A_pair U := hNF2.comp hshift fun h hh ↦ ⟨hh.1, Set.mem_univ _⟩
  have hstar : ∀ h ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • h ∈ U := fun h hh τ hτ ↦ by
    refine ⟨Set.mem_Ioo.mpr ?_, Set.mem_univ _⟩
    have hh1 := Set.mem_Ioo.mp hh.1
    change -ε₀ < τ * h.1 ∧ τ * h.1 < ε₀
    constructor <;> nlinarith [hh1.1, hh1.2, hτ.1, hτ.2]
  have hf_int : IntegrableOn (fun τ : ℝ ↦ 1 - τ) (Set.Ioo 0 1) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mpr
      ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc)
  have hint : IntegrableOn (fun τ : ℝ ↦ (1 - τ) • A_pair (τ • (ε, ε • b))) (Set.Ioo 0 1) volume :=
    hA.integrableOn_smul_comp_line hstar hf_int ⟨hε, Set.mem_univ _⟩
  let evalT : (EN →L[ℝ] EN →L[ℝ] BoundaryC1Holder α Ωi) →L[ℝ] ℝ :=
    (BoundaryC1Holder.evalCLM t).comp
      ((ContinuousLinearMap.apply ℝ (BoundaryC1Holder α Ωi) (1, b)).comp
        (ContinuousLinearMap.apply ℝ (EN →L[ℝ] BoundaryC1Holder α Ωi) (1, b)))
  have hcomm := evalT.integral_comp_comm hint
  have hev_eq : BoundaryC1Holder.evalCLM t
      ((∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • A_pair (τ • (ε, ε • b))) (1, b) (1, b)) =
      evalT (∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • A_pair (τ • (ε, ε • b))) := rfl
  dsimp only [taylorRemFOp]
  rw [← BoundaryC1Holder.evalCLM_apply t, hev_eq, ← hcomm, ← hb_val,
    taylorRemF_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hs : τ * ε ∈ Set.Ioo (-ε₀) ε₀ := by
    constructor <;> nlinarith [hτ.1, hτ.2, hε.1, hε.2]
  let s := τ * ε
  let γ_B : ℝ → BoundaryC1Holder α Ωi :=
    fun r ↦ nemytskiiOpF hra (r, BoundaryC1Holder.constCLM ζi + r • b)
  have hℓ : ∀ r : ℝ, HasDerivAt
      (fun u : ℝ ↦ (u, BoundaryC1Holder.constCLM ζi + u • b)) (1, b) r := fun r ↦
    (hasDerivAt_id r).prodMk
      (((hasDerivAt_id r).smul_const b).const_add _ |>.congr_deriv (one_smul ℝ b))
  have hd1_B : ∀ r ∈ Set.Ioo (-ε₀) ε₀,
      HasDerivAt γ_B (fderiv ℝ (nemytskiiOpF hra)
        (r, BoundaryC1Holder.constCLM ζi + r • b) (1, b)) r := fun r hr ↦
    (analyticOnNhd_nemytskiiOpF hra _ ⟨hr, Set.mem_univ _⟩
      ).differentiableAt.hasFDerivAt.comp_hasDerivAt r (hℓ r)
  have hd2_B : HasDerivAt (deriv γ_B)
      (A_pair (s, s • b) (1, b) (1, b)) s := by
    have hev : (fun r ↦ fderiv ℝ (nemytskiiOpF hra)
        (r, BoundaryC1Holder.constCLM ζi + r • b) (1, b)) =ᶠ[𝓝 s] deriv γ_B :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ (hd1_B r hr).deriv.symm
    have hstep1 := ((analyticOnNhd_nemytskiiOpF hra).fderiv _
      ⟨hs, Set.mem_univ _⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hℓ s)
    have hstep2 := (ContinuousLinearMap.apply ℝ (BoundaryC1Holder α Ωi)
      (1, b)).hasFDerivAt.comp_hasDerivAt s hstep1
    exact hstep2.congr_of_eventuallyEq hev.symm
  have hd1_sc : ∀ r ∈ Set.Ioo (-ε₀) ε₀,
      deriv (fun u ↦ F u t.1 (ζi + u * b t)) r = BoundaryC1Holder.evalCLM t (deriv γ_B r) :=
    fun r hr ↦ by
      have hev_sc : (fun u ↦ F u t.1 (ζi + u * b t)) =ᶠ[𝓝 r]
          fun u ↦ BoundaryC1Holder.evalCLM t (γ_B u) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        dsimp only [γ_B]
        rw [BoundaryC1Holder.evalCLM_apply, nemytskiiOpF_apply hra hu,
          BoundaryC1Holder.add_apply, BoundaryC1Holder.constCLM_apply,
          BoundaryC1Holder.smul_apply, smul_eq_mul]
      rw [hev_sc.deriv_eq, (hd1_B r hr).deriv]
      exact ((BoundaryC1Holder.evalCLM t).hasFDerivAt.comp_hasDerivAt r (hd1_B r hr)).deriv
  have hd2_sc : iteratedDeriv 2 (fun u ↦ F u t.1 (ζi + u * b t)) s =
      (A_pair (s, s • b) (1, b) (1, b)) t := by
    have hev_d1 : deriv (fun u ↦ F u t.1 (ζi + u * b t)) =ᶠ[𝓝 s]
        fun r ↦ BoundaryC1Holder.evalCLM t (deriv γ_B r) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hd1_sc r hr
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev_d1.deriv_eq,
      ← BoundaryC1Holder.evalCLM_apply t]
    exact ((BoundaryC1Holder.evalCLM t).hasFDerivAt.comp_hasDerivAt s hd2_B).deriv
  have hid_eq := (hd2_sc.symm.trans (iteratedDeriv_two_line_F hF ζi (b t) hs t.2))
  rw [map_smul, smul_eq_mul]
  have htau_pt : τ • (ε, ε • b) = (s, s • b) := by
    ext <;> simp [s, smul_smul]
  dsimp only [evalT]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    BoundaryC1Holder.evalCLM_apply, htau_pt, hid_eq]

end Lemma7_4

section OperatorM

private lemma lipWith_inclusion_frontier_closure {n : ℕ} {Ωi : Set (EuclideanSpace ℝ (Fin n))} :
    LipschitzWith 1 (Set.inclusion (frontier_subset_closure : frontier Ωi ⊆ closure Ωi)) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [Subtype.dist_eq]

/-- Real-analytic map `ε ↦ (t ↦ ν_{Ωi}(t) · ∇ u^o(ε t))` into `C^{0,α}(∂Ωi)`. -/
def outerSolDilatedNormalDerivOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) (ε : ℝ) : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
  let u0 := (outerDirichletSol hdom fo).toClosureC1Holder.extZero
  let pull := dilationPullback α Ωi Ωo (fderiv ℝ u0) ε
  let gradFr := TauCeti.HolderSpace.compLipschitzL _
    (lipWith_inclusion_frontier_closure (Ωi := Ωi)) pull.valHolder
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂
    gradFr (c1OutwardNormalHolder hdom.hα_le_one hdom.hΩi)

theorem analyticOnNhd_outerSolDilatedNormalDerivOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    AnalyticOnNhd ℝ (outerSolDilatedNormalDerivOp hdom fo)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u0 := (outerDirichletSol hdom fo).toClosureC1Holder.extZero
  have hP : AnalyticOnNhd ℝ (dilationPullback α Ωi Ωo (fderiv ℝ u0))
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :=
    (analyticOnNhd_dilationPullback hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one
      hdom.hΩo.isOpen (analyticOnNhd_fderiv_outerDirichletSol hdom fo)).mono
      fun _ hr _ ht ↦ smul_mem_open_of_mem_Ioo hr ht
  let νH := c1OutwardNormalHolder hdom.hα_le_one hdom.hΩi
  let pairCLM : ClosureC1Holder α Ωi (E →L[ℝ] ℝ) →L[ℝ] TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compHolder₂.flip νH).comp
      ((TauCeti.HolderSpace.compLipschitzL _
        (lipWith_inclusion_frontier_closure (Ωi := Ωi))).comp ClosureC1Holder.valHolderCLM)
  exact fun ε hε ↦ ((pairCLM.analyticAt _).comp (hP ε hε)).congr
    (Eventually.of_forall fun r ↦ by
      dsimp only [outerSolDilatedNormalDerivOp, pairCLM, u0, νH, E, Function.comp_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ClosureC1Holder.valHolderCLM_apply])

theorem outerSolDilatedNormalDerivOp_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (t : frontier Ωi) :
    outerSolDilatedNormalDerivOp hdom fo ε t =
      (outerDirichletSol hdom fo).gradHolder
        ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) := by
  dsimp only [outerSolDilatedNormalDerivOp]
  rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
    TauCeti.HolderSpace.compLipschitzL_apply, ClosureC1Holder.valHolder_apply,
    dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one hdom.hΩo.isOpen
      (analyticOnNhd_fderiv_outerDirichletSol hdom fo)
      (fun _ hw ↦ smul_mem_open_of_mem_Ioo hε hw),
    c1OutwardNormalHolder_apply,
    fderiv_outerDirichletSol_eq_gradHolder hdom fo
      (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))]

/-- Nonlinear boundary integral operator `M = (M₁, M₂, M₃)` (`main.tex:660–676`). -/
def integralSystemMap {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (p : ℝ × DensityQuadruple α Ωo Ωi) : IntegralSystemTarget α Ωo Ωi :=
  let ε := p.1
  let φo := p.2.1
  let φi := p.2.2.1
  let ζ := p.2.2.2.1
  let ψi := p.2.2.2.2
  let L₀ := (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩
  let gradBdry := BoundaryC1Holder.ofClosureC1HolderCLM hdom.hΩi
    (dilationPullback α Ωi Set.univ L₀ 1)
  let bψ := doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn ψi
  let M₁ : BoundaryC1Holder α Ωo :=
    doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo hdom.hΩo_ext_conn φo +
      ε ^ (n - 1) • rescaledDoubleLayerOutBoundaryOp hdom.hn_pos hdom.hΩo hdom.hΩi ε
        φi.toBoundaryC1Holder.valHolder +
      (ε ^ (n - 2) * ζ) •
        laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩo hdom.h0_notMem_frontier_Ωo
  let M₂ : BoundaryC1Holder α Ωi :=
    gradBdry + ε • taylorRemOuterSolOp hdom fo ε +
      innerBoundaryRepCLM hdom (φi, ζ) +
      rescaledDoubleLayerInBoundaryOp hdom.hn_pos hdom.hΩi hdom.hΩo ε φo -
      partialEpsZeroBoundaryOp hra ζi -
      (zeroOrderMatchConst hζ) • bψ -
      ε • taylorRemFOp hdom hra ζi (ε, ψi)
  let M₃ : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    outerSolDilatedNormalDerivOp hdom fo ε +
      rescaledDoubleLayerInNormalDerivOp hdom.hn_pos hdom.hΩi hdom.hΩo ε φo +
      doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi φi.toBoundaryC1Holder +
      ζ • laplaceFundamentalSolutionNormalDerivHolder hdom.hΩi hdom.h0_notMem_frontier_Ωi -
      HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi) -
      nemytskiiOpG hra (ε, ε • bψ + BoundaryC1Holder.constCLM ζi)
  (M₁, M₂, M₃)

/-- **Proposition 7.1** (`\label{Me=0}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, for every
`ε ∈ (-ε₀, ε₀)` (in particular `ε ∈ (0, ε₀)`), `(φ^o, φ^i, ζ, ψ^i)` solves
`\eqref{equivsol3}`–`\eqref{equivsol2}` if and only if `M[ε, φ^o, φ^i, ζ, ψ^i] = 0`. -/
theorem integralSystemMap_eq_zero_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (q : DensityQuadruple α Ωo Ωi) :
    integralSystemMap hdom hζ hra (ε, q) = 0 ↔ IsIntegralSystemSol hdom F G fo ζi ε hε q := by
  have hOut_mem := rescaledOutBoundary_mem_of_mem_Ioo hdom hε
  have hIn_mem := rescaledIn_mem_of_mem_Ioo hdom hε
  rw [isIntegralSystemSol_iff]
  dsimp only [integralSystemMap]
  rw [Prod.mk_eq_zero, Prod.mk_eq_zero]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [BoundaryC1Holder.ext_iff]
    refine forall_congr' fun x ↦ ?_
    simp only [BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
      BoundaryC1Holder.zero_apply, doubleLayerHalfAddCLE_apply,
      rescaledDoubleLayerOutBoundaryOp_apply hdom.hn_pos hdom.hΩo hdom.hΩi hOut_mem,
      BoundaryC1Holder.valHolder_apply, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
      laplaceFundamentalSolutionBoundaryC1Holder_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  · rw [BoundaryC1Holder.ext_iff]
    refine forall_congr' fun t ↦ ?_
    have ht_o := smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2)
    have hgradBdry : BoundaryC1Holder.ofClosureC1HolderCLM hdom.hΩi
        (dilationPullback α Ωi Set.univ
          ((outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩) 1) t =
        (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 := by
      rw [BoundaryC1Holder.ofClosureC1HolderCLM_apply,
        dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one isOpen_univ
          (((outerDirichletSol hdom fo).gradHolder _).analyticOnNhd Set.univ)
          (fun _ _ ↦ Set.mem_univ _),
        one_smul]
    have hdlp : doubleLayerPotential hdom.hn_pos Ωo (extFrontierFun Ωo fun w ↦ q.1 w) (ε • t.1) =
        doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
          ⟨ε • t.1, subset_closure ht_o⟩ :=
      (doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
        (z := ⟨ε • t.1, subset_closure ht_o⟩) ht_o).symm
    simp only [BoundaryC1Holder.sub_apply, BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
      BoundaryC1Holder.zero_apply, hgradBdry, innerBoundaryRepCLM_apply,
      rescaledDoubleLayerInBoundaryOp_apply hdom.hn_pos hdom.hΩi hdom.hΩo hIn_mem,
      hdlp, partialEpsZeroBoundaryOp_apply, doubleLayerHalfAddCLE_apply,
      ← partialZeta_zero_eq_zeroOrderMatchConst hζ t.2,
      taylorRemFOp_apply hdom hF hra hε q.2.2.2 t, smul_eq_mul]
    exact sub_eq_zero.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [TauCeti.HolderSpace.ext_iff]
    refine forall_congr' fun t ↦ ?_
    have ht_o := smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2)
    have hfderiv_uo : fderiv ℝ (doubleLayerPotential hdom.hn_pos Ωo
        (extFrontierFun Ωo fun w ↦ q.1 w)) (ε • t.1) =
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
          ⟨ε • t.1, subset_closure ht_o⟩ := by
      rw [HarmonicClosureC1Holder.gradHolder_eq]
      exact (ClosureC1Holder.hasFDerivAt_interior hdom.hΩo.isOpen
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).toClosureC1Holder ht_o
        fun x hx ↦ ((HarmonicClosureC1Holder.toClosureC1Holder_apply _
          ⟨x, subset_closure hx⟩).trans
          (doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            hx)).symm).fderiv
    simp only [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.add_apply,
      TauCeti.HolderSpace.smul_apply, TauCeti.HolderSpace.zero_apply,
      outerSolDilatedNormalDerivOp_apply hdom fo hε t,
      rescaledDoubleLayerInNormalDerivOp_apply hdom.hn_pos hdom.hΩi hdom.hΩo hIn_mem,
      hfderiv_uo, laplaceFundamentalSolutionNormalDerivHolder_apply,
      nemytskiiOpG_apply hra hε, BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
      BoundaryC1Holder.constCLM_apply, doubleLayerHalfAddCLE_apply, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Proposition 7.5** (`\label{Mana}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, `integralSystemMap` (`M`) is
real analytic on `(-ε₀, ε₀) × C^{1,α}(∂Ωo) × C^{1,α}_0(∂Ωi) × ℝ × C^{1,α}(∂Ωi)`. -/
theorem analyticOnNhd_integralSystemMap {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    AnalyticOnNhd ℝ (integralSystemMap hdom hζ hra)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) ×ˢ Set.univ) := by
  let Dom := ℝ × DensityQuadruple α Ωo Ωi
  let U : Set Dom := Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) ×ˢ Set.univ
  let prEps : Dom →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
  let prQ : Dom →L[ℝ] DensityQuadruple α Ωo Ωi := ContinuousLinearMap.snd ℝ _ _
  let prΦo : Dom →L[ℝ] BoundaryC1Holder α Ωo := (ContinuousLinearMap.fst ℝ _ _).comp prQ
  let prRest1 := (ContinuousLinearMap.snd ℝ _ _).comp prQ
  let prΦi : Dom →L[ℝ] BoundaryC1HolderZero α Ωi := (ContinuousLinearMap.fst ℝ _ _).comp prRest1
  let prRest2 := (ContinuousLinearMap.snd ℝ _ _).comp prRest1
  let prZ : Dom →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp prRest2
  let prΨi : Dom →L[ℝ] BoundaryC1Holder α Ωi := (ContinuousLinearMap.snd ℝ _ _).comp prRest2
  intro p hp
  have hOutB : AnalyticAt ℝ (rescaledDoubleLayerOutBoundaryOp (α₁ := α) (α₂ := α)
      hdom.hn_pos hdom.hΩo hdom.hΩi) p.1 :=
    analyticOnNhd_rescaledDoubleLayerOutBoundaryOp hdom.hn_pos hdom.hΩo hdom.hΩi p.1
      (rescaledOutBoundary_mem_of_mem_Ioo hdom hp.1)
  have hInB : AnalyticAt ℝ (rescaledDoubleLayerInBoundaryOp (α₁ := α) (α₂ := α)
      hdom.hn_pos hdom.hΩi hdom.hΩo) p.1 :=
    analyticOnNhd_rescaledDoubleLayerInBoundaryOp hdom.hn_pos hdom.hΩi hdom.hΩo p.1
      (rescaledIn_mem_of_mem_Ioo hdom hp.1)
  have hInN : AnalyticAt ℝ (rescaledDoubleLayerInNormalDerivOp (α₁ := α) (α₂ := α)
      hdom.hn_pos hdom.hΩi hdom.hΩo) p.1 :=
    analyticOnNhd_rescaledDoubleLayerInNormalDerivOp hdom.hn_pos hdom.hΩi hdom.hΩo p.1
      (rescaledIn_mem_of_mem_Ioo hdom hp.1)
  have hM1 : AnalyticAt ℝ (fun x : Dom ↦ (integralSystemMap hdom hζ hra x).1) p := by
    have ht1 : AnalyticAt ℝ (fun x : Dom ↦
        doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo hdom.hΩo_ext_conn (prΦo x)) p :=
      (((doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo
        hdom.hΩo_ext_conn).toContinuousLinearMap.comp prΦo).analyticAt p).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hφi_val : AnalyticAt ℝ (fun x : Dom ↦ (prΦi x).toBoundaryC1Holder.valHolder) p :=
      (((BoundaryC1Holder.valHolderCLM.comp
        BoundaryC1HolderZero.toBoundaryC1HolderCLM).comp prΦi).analyticAt p).congr
        (Eventually.of_forall fun x ↦ by
          simp only [ContinuousLinearMap.comp_apply, BoundaryC1Holder.valHolderCLM_apply,
            BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply])
    have hout_eval : AnalyticAt ℝ (fun x : Dom ↦
        rescaledDoubleLayerOutBoundaryOp hdom.hn_pos hdom.hΩo hdom.hΩi (prEps x)
          (prΦi x).toBoundaryC1Holder.valHolder) p :=
      analyticAt_clm_apply (hOutB.comp (x := p) (prEps.analyticAt p)) hφi_val
    have ht2 : AnalyticAt ℝ (fun x : Dom ↦ (prEps x) ^ (n - 1) •
        rescaledDoubleLayerOutBoundaryOp hdom.hn_pos hdom.hΩo hdom.hΩi (prEps x)
          (prΦi x).toBoundaryC1Holder.valHolder) p :=
      analyticAt_smul_fun (analyticAt_pow_fun (prEps.analyticAt p) (n - 1)) hout_eval
    have ht3 : AnalyticAt ℝ (fun x : Dom ↦ ((prEps x) ^ (n - 2) * prZ x) •
        laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩo hdom.h0_notMem_frontier_Ωo) p :=
      analyticAt_smul_fun
        (analyticAt_mul_fun (analyticAt_pow_fun (prEps.analyticAt p) (n - 2))
          (prZ.analyticAt p))
        analyticAt_const
    exact (analyticAt_add_fun (analyticAt_add_fun ht1 ht2) ht3).congr
      (Eventually.of_forall fun _ ↦ rfl)
  let bψ_clm : Dom →L[ℝ] BoundaryC1Holder α Ωi :=
    (doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hdom.hΩi_ext_conn).toContinuousLinearMap.comp prΨi
  have hM2 : AnalyticAt ℝ (fun x : Dom ↦ (integralSystemMap hdom hζ hra x).2.1) p := by
    have hu_tay : AnalyticAt ℝ (fun x : Dom ↦ prEps x • taylorRemOuterSolOp hdom fo (prEps x)) p :=
      analyticAt_smul_fun (prEps.analyticAt p)
        ((analyticOnNhd_taylorRemOuterSolOp hdom fo p.1 hp.1).comp (x := p) (prEps.analyticAt p))
    have hrep : AnalyticAt ℝ (fun x : Dom ↦ innerBoundaryRepCLM hdom (prΦi x, prZ x)) p :=
      (((innerBoundaryRepCLM hdom).comp (prΦi.prod prZ)).analyticAt p).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hin_eval : AnalyticAt ℝ (fun x : Dom ↦
        rescaledDoubleLayerInBoundaryOp hdom.hn_pos hdom.hΩi hdom.hΩo (prEps x) (prΦo x)) p :=
      analyticAt_clm_apply (hInB.comp (x := p) (prEps.analyticAt p)) (prΦo.analyticAt p)
    have hF_tay : AnalyticAt ℝ (fun x : Dom ↦
        prEps x • taylorRemFOp hdom hra ζi (prEps x, prΨi x)) p :=
      analyticAt_smul_fun (prEps.analyticAt p)
        (((analyticOnNhd_taylorRemFOp hdom hζ hF hra ((prEps.prod prΨi) p)
          ⟨hp.1, Set.mem_univ _⟩).comp (x := p) ((prEps.prod prΨi).analyticAt p)).congr
          (Eventually.of_forall fun _ ↦ rfl))
    have hb_term : AnalyticAt ℝ (fun x : Dom ↦
        (zeroOrderMatchConst hζ) •
          doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
            hdom.hΩi_ext_conn (prΨi x)) p :=
      (((zeroOrderMatchConst hζ) • bψ_clm).analyticAt p).congr
        (Eventually.of_forall fun _ ↦ rfl)
    exact (analyticAt_sub_fun
      (analyticAt_sub_fun
        (analyticAt_sub_fun
          (analyticAt_add_fun
            (analyticAt_add_fun
              (analyticAt_add_fun analyticAt_const hu_tay) hrep) hin_eval)
          analyticAt_const)
        hb_term) hF_tay).congr (Eventually.of_forall fun _ ↦ rfl)
  have hM3 : AnalyticAt ℝ (fun x : Dom ↦ (integralSystemMap hdom hζ hra x).2.2) p := by
    have hu_nd : AnalyticAt ℝ (fun x : Dom ↦ outerSolDilatedNormalDerivOp hdom fo (prEps x)) p :=
      (analyticOnNhd_outerSolDilatedNormalDerivOp hdom fo p.1 hp.1).comp (x := p)
        (prEps.analyticAt p)
    have hin_nd : AnalyticAt ℝ (fun x : Dom ↦
        rescaledDoubleLayerInNormalDerivOp hdom.hn_pos hdom.hΩi hdom.hΩo (prEps x) (prΦo x)) p :=
      analyticAt_clm_apply (hInN.comp (x := p) (prEps.analyticAt p)) (prΦo.analyticAt p)
    have hl1 : AnalyticAt ℝ (fun x : Dom ↦
        doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
          (prΦi x).toBoundaryC1Holder) p :=
      (((doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp
        (BoundaryC1HolderZero.toBoundaryC1HolderCLM.comp prΦi)).analyticAt p).congr
        (Eventually.of_forall fun x ↦ by
          simp only [ContinuousLinearMap.comp_apply,
            BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply])
    have hl2 : AnalyticAt ℝ (fun x : Dom ↦
        prZ x • laplaceFundamentalSolutionNormalDerivHolder hdom.hΩi
          hdom.h0_notMem_frontier_Ωi) p :=
      analyticAt_smul_fun (prZ.analyticAt p) analyticAt_const
    have hl3 : AnalyticAt ℝ (fun x : Dom ↦
        HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi (prΨi x))) p :=
      ((((HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi).comp
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi)).comp prΨi).analyticAt p).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hG_arg : AnalyticAt ℝ (fun x : Dom ↦
        (prEps x, prEps x • bψ_clm x + BoundaryC1Holder.constCLM ζi)) p :=
      (prEps.analyticAt p).prod
        (analyticAt_add_fun (analyticAt_smul_fun (prEps.analyticAt p) (bψ_clm.analyticAt p))
          analyticAt_const)
    have hG_term : AnalyticAt ℝ (fun x : Dom ↦
        nemytskiiOpG hra (prEps x, prEps x • bψ_clm x + BoundaryC1Holder.constCLM ζi)) p :=
      ((analyticOnNhd_nemytskiiOpG hra (p.1, p.1 • bψ_clm p + BoundaryC1Holder.constCLM ζi)
        ⟨hp.1, Set.mem_univ _⟩).comp (x := p) hG_arg).congr (Eventually.of_forall fun _ ↦ rfl)
    exact (analyticAt_sub_fun
      (analyticAt_sub_fun
        (analyticAt_add_fun
          (analyticAt_add_fun (analyticAt_add_fun hu_nd hin_nd) hl1) hl2) hl3)
      hG_term).congr (Eventually.of_forall fun _ ↦ rfl)
  exact (hM1.prod (hM2.prod hM3)).congr (Eventually.of_forall fun _ ↦ rfl)

end OperatorM

section Proposition7_6_to_Theorem7_8

/-- **Proposition 7.6** (`\label{M0=0}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, `M[0, q] = 0` is equivalent to
the limiting system `\eqref{limsys}` and possesses a unique solution `q₀`. -/
theorem integralSystemMap_zero_iff_and_existsUnique {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    (∀ q : DensityQuadruple α Ωo Ωi,
      integralSystemMap hdom hζ hra (0, q) = 0 ↔ IsLimitingSystemSol hdom F G fo ζi q) ∧
    ∃! q₀ : DensityQuadruple α Ωo Ωi, integralSystemMap hdom hζ hra (0, q₀) = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    zero_mem_Ioo_criticalRadius hdom
  have hiff : ∀ q : DensityQuadruple α Ωo Ωi,
      integralSystemMap hdom hζ hra (0, q) = 0 ↔ IsLimitingSystemSol hdom F G fo ζi q :=
    fun q ↦ (integralSystemMap_eq_zero_iff hdom hζ hF hra h0_mem q).trans
      (isIntegralSystemSol_zero_iff_isLimitingSystemSol hdom F G fo ζi q)
  have hF_eps : ∃ f₁ : BoundaryC1Holder α Ωi, ∀ t : frontier Ωi, f₁ t = partialEps F 0 t.1 ζi :=
    ⟨partialEpsZeroBoundaryOp hra ζi, partialEpsZeroBoundaryOp_apply hra ζi⟩
  have hG_zero : ∃ g₀ : TauCeti.HolderSpace α (frontier Ωi) ℝ,
      ∀ t : frontier Ωi, g₀ t = G 0 t.1 ζi :=
    ⟨nemytskiiOpG hra (0, BoundaryC1Holder.constCLM ζi), fun t ↦ by
      rw [nemytskiiOpG_apply hra h0_mem, BoundaryC1Holder.constCLM_apply]⟩
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_limitingSystemSol hdom hζ hF hF_eps hG_zero
  exact ⟨hiff, q₀, (hiff q₀).mpr hq₀, fun q hq ↦ huniq q ((hiff q).mp hq)⟩

/-- Unique limiting solution `(φ^o_0, φ^i_0, ζ_0, ψ^i_0)` of Proposition 7.6. -/
def limitingDensityQuadruple {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) : DensityQuadruple α Ωo Ωi :=
  (integralSystemMap_zero_iff_and_existsUnique hdom hζ hF hra).2.choose

theorem integralSystemMap_zero_limitingDensityQuadruple {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    integralSystemMap hdom hζ hra (0, limitingDensityQuadruple hdom hζ hF hra) = 0 :=
  (integralSystemMap_zero_iff_and_existsUnique hdom hζ hF hra).2.choose_spec.1

theorem isLimitingSystemSol_limitingDensityQuadruple {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    IsLimitingSystemSol hdom F G fo ζi (limitingDensityQuadruple hdom hζ hF hra) :=
  ((integralSystemMap_zero_iff_and_existsUnique hdom hζ hF hra).1 _).mp
    (integralSystemMap_zero_limitingDensityQuadruple hdom hζ hF hra)

/-- Explicit continuous linear operator equal to `∂_q M[0, q₀]` in Lemma 7.7 (`\label{dMiso}`). -/
def partialZeroLinearOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) :
    DensityQuadruple α Ωo Ωi →L[ℝ] IntegralSystemTarget α Ωo Ωi :=
  let prΦo : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωo := ContinuousLinearMap.fst ℝ _ _
  let prR1 := ContinuousLinearMap.snd ℝ (BoundaryC1Holder α Ωo) _
  let prΦi : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1HolderZero α Ωi :=
    (ContinuousLinearMap.fst ℝ _ _).comp prR1
  let prR2 := (ContinuousLinearMap.snd ℝ _ _).comp prR1
  let prZ : DensityQuadruple α Ωo Ωi →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp prR2
  let prΨi : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωi :=
    (ContinuousLinearMap.snd ℝ _ _).comp prR2
  let L₁ : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωo :=
    (doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo
      hdom.hΩo_ext_conn).toContinuousLinearMap.comp prΦo
  let evalZeroO : BoundaryC1Holder α Ωo →L[ℝ] BoundaryC1Holder α Ωi :=
    BoundaryC1Holder.constCLM.comp
      ((ClosureC1Holder.evalCLM ⟨0, subset_closure hdom.h0_mem_Ωo⟩).comp
        (HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo)))
  let L₂ : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωi :=
    (innerBoundaryRepCLM hdom).comp (prΦi.prod prZ) + evalZeroO.comp prΦo -
      (zeroOrderMatchConst hζ) •
        ((doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
          hdom.hΩi_ext_conn).toContinuousLinearMap.comp prΨi)
  let L₃ : DensityQuadruple α Ωo Ωi →L[ℝ] TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    (doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp
      (BoundaryC1HolderZero.toBoundaryC1HolderCLM.comp prΦi) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (laplaceFundamentalSolutionNormalDerivHolder hdom.hΩi hdom.h0_notMem_frontier_Ωi)).comp
        prZ -
      ((HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi).comp
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi)).comp prΨi
  L₁.prod (L₂.prod L₃)

theorem partialFDeriv_integralSystemMap_zero_eq {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (q₀ : DensityQuadruple α Ωo Ωi) :
    (fderiv ℝ (integralSystemMap hdom hζ hra) (0, q₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (DensityQuadruple α Ωo Ωi)) =
      partialZeroLinearOp hdom hζ := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    zero_mem_Ioo_criticalRadius hdom
  have hp1 : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by have := hdom.hn; omega)
  have hp2 : (0 : ℝ) ^ (n - 2) = 0 := zero_pow (by have := hdom.hn; omega)
  let L₀ := (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩
  let C₀ : IntegralSystemTarget α Ωo Ωi :=
    (0,
     BoundaryC1Holder.ofClosureC1HolderCLM hdom.hΩi (dilationPullback α Ωi Set.univ L₀ 1) -
       partialEpsZeroBoundaryOp hra ζi,
     outerSolDilatedNormalDerivOp hdom fo 0 - nemytskiiOpG hra (0, BoundaryC1Holder.constCLM ζi))
  have hzero_affine : ∀ q : DensityQuadruple α Ωo Ωi,
      integralSystemMap hdom hζ hra (0, q) = C₀ + partialZeroLinearOp hdom hζ q := fun q ↦ by
    have hin0 : rescaledDoubleLayerInBoundaryOp hdom.hn_pos hdom.hΩi hdom.hΩo 0 q.1 =
        BoundaryC1Holder.constCLM
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            ⟨0, subset_closure hdom.h0_mem_Ωo⟩) := by
      rw [rescaledDoubleLayerInBoundaryOp_zero hdom.hn_pos hdom.hΩi hdom.hΩo
        hdom.h0_notMem_frontier_Ωo q.1,
        doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 hdom.h0_mem_Ωo]
    have hnd0 := rescaledDoubleLayerInNormalDerivOp_zero (α₂ := α) hdom.hn_pos hdom.hΩi hdom.hΩo
      hdom.h0_notMem_frontier_Ωo q.1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [integralSystemMap, partialZeroLinearOp, C₀]
      simp [hp1, hp2]
    · dsimp only [integralSystemMap, partialZeroLinearOp, C₀]
      rw [hin0]
      simp only [zero_smul, add_zero, sub_zero, Prod.snd_add, Prod.fst_add,
        ContinuousLinearMap.prod_apply, _root_.add_apply,
        _root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ClosureC1Holder.evalCLM_apply,
        HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
        HarmonicClosureC1Holder.toClosureC1Holder_apply]
      abel
    · dsimp only [integralSystemMap, partialZeroLinearOp, C₀]
      rw [hnd0]
      simp only [zero_smul, zero_add, add_zero, Prod.snd_add,
        ContinuousLinearMap.prod_apply, _root_.add_apply,
        _root_.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply]
      abel
  have hM_diff := (analyticOnNhd_integralSystemMap hdom hζ hF hra (0, q₀)
    ⟨h0_mem, Set.mem_univ q₀⟩).differentiableAt.hasFDerivAt
  refine ContinuousLinearMap.ext fun dq ↦ ?_
  have hM_diff0 : HasFDerivAt (integralSystemMap hdom hζ hra)
      (fderiv ℝ (integralSystemMap hdom hζ hra) (0, q₀)) (0, q₀ + (0 : ℝ) • dq) := by
    rw [zero_smul, add_zero]; exact hM_diff
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ integralSystemMap hdom hζ hra (0, q₀ + s • dq))
      ((fderiv ℝ (integralSystemMap hdom hζ hra) (0, q₀)) (0, dq)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), q₀ + s • dq)) (0, dq) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const dq).const_add q₀ |>.congr_deriv (one_smul ℝ dq))
    exact hM_diff0.comp_hasDerivAt 0 hlin
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ integralSystemMap hdom hζ hra (0, q₀ + s • dq))
      (partialZeroLinearOp hdom hζ dq) 0 := by
    have heq : (fun s : ℝ ↦ integralSystemMap hdom hζ hra (0, q₀ + s • dq)) =
        fun s : ℝ ↦ (C₀ + partialZeroLinearOp hdom hζ q₀) +
          s • partialZeroLinearOp hdom hζ dq := by
      funext s
      rw [hzero_affine, map_add, map_smul, add_assoc]
    rw [heq]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (partialZeroLinearOp hdom hζ dq)).const_add _
      ).congr_deriv (one_smul ℝ _)
  change (fderiv ℝ (integralSystemMap hdom hζ hra) (0, q₀)) (0, dq) =
    partialZeroLinearOp hdom hζ dq
  exact hd_lhs.unique hd_rhs

private lemma partialZeroLinearOp_bijective {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) :
    Function.Bijective (partialZeroLinearOp hdom hζ) := by
  let halfO := doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo hdom.hΩo_ext_conn
  let halfI := doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn
  let lam := zeroOrderMatchConst hζ
  have hlam := zeroOrderMatchConst_pos hζ
  have haux_iff : ∀ (q : DensityQuadruple α Ωo Ωi) (rhs : IntegralSystemTarget α Ωo Ωi),
      partialZeroLinearOp hdom hζ q = rhs ↔
        halfO q.1 = rhs.1 ∧
        IsExteriorAuxTransmissionSol hdom lam
          (rhs.2.1 - BoundaryC1Holder.constCLM
            (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
              ⟨0, subset_closure hdom.h0_mem_Ωo⟩))
          rhs.2.2
          (doubleLayerExterior hdom q.2.1.toBoundaryC1Holder +
            q.2.2.1 • fundamentalSolutionExterior hdom)
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2).toClosureC1Holder := by
    intro q rhs
    let vM := doubleLayerExterior hdom q.2.1.toBoundaryC1Holder +
      q.2.2.1 • fundamentalSolutionExterior hdom
    let vPH := doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2
    have hvM_harm : HarmonicOnNhd vM (closure Ωi)ᶜ := fun x hx ↦ by
      have hev : (vM : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun y ↦
          doubleLayerPotential hdom.hn_pos Ωi
            (extFrontierFun Ωi fun z ↦ q.2.1.toBoundaryC1Holder z) y +
          q.2.2.1 * laplaceFundamentalSolution n y := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
          doubleLayerExterior_apply_compl_closure hdom _ hy,
          fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hy (subset_closure ho))]
      exact (harmonicAt_congr_nhds hev.symm).mp
        ((doubleLayer_harmonicOnNhd hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder x
          (fun hf ↦ hx (frontier_subset_closure hf))).add
          ((harmonicAt_laplaceFundamentalSolution n
            (by rintro rfl; exact hx (subset_closure hdom.h0_mem_Ωi))).const_smul))
    have hvP_harm : HarmonicOnNhd vPH.toClosureC1Holder.extZero Ωi := by
      have h := vPH.harmonicOnNhd_extZero
      rwa [hdom.hΩi.isOpen.interior_eq] at h
    have hvM_lim : Tendsto vM (cocompact _) (𝓝 0) := by
      obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      have h1 := (doubleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        q.2.1.toBoundaryC1Holder).tendsto_zero hdom.hn
      have h2 : Tendsto (fun x ↦ q.2.2.1 * laplaceFundamentalSolution n x)
          (cocompact _) (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_laplaceFundamentalSolution_atTop hdom.hn).const_mul q.2.2.1
      have h12 : Tendsto
          (fun x ↦ doubleLayerPotential hdom.hn_pos Ωi
              (extFrontierFun Ωi fun w ↦ q.2.1.toBoundaryC1Holder w) x +
            q.2.2.1 * laplaceFundamentalSolution n x)
          (cocompact _) (𝓝 0) := by
        simpa using h1.add h2
      refine h12.congr' ?_
      filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
        (eventually_ge_atTop (max R₀ 0 + 1))] with x hx
      have hxc : x ∈ (closure Ωi)ᶜ := fun hm ↦ by
        have := mem_closedBall_zero_iff.mp (closure_minimal hR₀ isClosed_closedBall hm)
        linarith [le_max_left R₀ 0]
      rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
        doubleLayerExterior_apply_compl_closure hdom _ hxc,
        fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hxc (subset_closure ho))]
    rw [isExteriorAuxTransmissionSol_iff]
    dsimp only [partialZeroLinearOp]
    rw [Prod.ext_iff, Prod.ext_iff]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨hvM_harm, hvP_harm, fun t ↦ ?_, fun t ↦ ?_, hvM_lim⟩
      · have ht2 := congrArg (fun φ : BoundaryC1Holder α Ωi ↦ φ t) h2
        simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply,
          _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          BoundaryC1Holder.sub_apply, BoundaryC1Holder.add_apply,
          BoundaryC1Holder.smul_apply, BoundaryC1Holder.constCLM_apply,
          ClosureC1Holder.evalCLM_apply, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
          HarmonicClosureC1Holder.toClosureC1Holder_apply, innerBoundaryRepCLM_apply,
          doubleLayerHalfAddCLE_apply, smul_eq_mul] at ht2
        dsimp only [lam]
        rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
          doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
          fundamentalSolutionExterior_apply_compl hdom
            (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2),
          HarmonicClosureC1Holder.toClosureC1Holder_apply,
          doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t.2,
          Subtype.coe_eta, BoundaryC1Holder.sub_apply, BoundaryC1Holder.constCLM_apply]
        linarith
      · have ht3 := congrArg (fun φ : TauCeti.HolderSpace α (frontier Ωi) ℝ ↦ φ t) h3
        simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply,
          _root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
          TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.add_apply,
          TauCeti.HolderSpace.smul_apply,
          laplaceFundamentalSolutionNormalDerivHolder_apply, smul_eq_mul] at ht3
        rw [ExteriorC1Holder.normalDeriv_add, ExteriorC1Holder.normalDeriv_smul,
          TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
          normalDeriv_doubleLayerExterior, normalDeriv_fundamentalSolutionExterior,
          ← HarmonicClosureC1Holder.gradHolder_eq,
          ← HarmonicClosureC1Holder.normalDerivCLM_apply hdom.hΩi]
        exact ht3
    · rintro ⟨_, _, hv, hn, _⟩
      refine ⟨?_, ?_⟩
      · ext t
        have hvt := hv t
        dsimp only [lam] at hvt
        rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
          doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
          fundamentalSolutionExterior_apply_compl hdom
            (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2),
          HarmonicClosureC1Holder.toClosureC1Holder_apply,
          doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t.2,
          Subtype.coe_eta, BoundaryC1Holder.sub_apply, BoundaryC1Holder.constCLM_apply] at hvt
        simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply,
          _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          BoundaryC1Holder.sub_apply, BoundaryC1Holder.add_apply,
          BoundaryC1Holder.smul_apply, BoundaryC1Holder.constCLM_apply,
          ClosureC1Holder.evalCLM_apply, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
          HarmonicClosureC1Holder.toClosureC1Holder_apply, innerBoundaryRepCLM_apply,
          doubleLayerHalfAddCLE_apply, smul_eq_mul]
        linarith
      · ext t
        have hnt := hn t
        rw [ExteriorC1Holder.normalDeriv_add, ExteriorC1Holder.normalDeriv_smul,
          TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
          normalDeriv_doubleLayerExterior, normalDeriv_fundamentalSolutionExterior,
          ← HarmonicClosureC1Holder.gradHolder_eq,
          ← HarmonicClosureC1Holder.normalDerivCLM_apply hdom.hΩi]
          at hnt
        simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply,
          _root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
          TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.add_apply,
          TauCeti.HolderSpace.smul_apply,
          laplaceFundamentalSolutionNormalDerivHolder_apply, smul_eq_mul]
        exact hnt
  constructor
  · intro q₁ q₂ heq
    obtain ⟨ho₁, haux₁⟩ := (haux_iff q₁ (partialZeroLinearOp hdom hζ q₂)).mp heq
    obtain ⟨ho₂, haux₂⟩ := (haux_iff q₂ (partialZeroLinearOp hdom hζ q₂)).mp rfl
    have hq1_eq : q₁.1 = q₂.1 := halfO.injective (ho₁.trans ho₂.symm)
    rw [hq1_eq] at haux₁
    obtain ⟨hvM_eq, hvP_eq⟩ := exteriorAuxTransmission_unique hdom hlam haux₁ haux₂
    have hvPH : doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q₁.2.2.2 =
        doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q₂.2.2.2 :=
      HarmonicClosureC1Holder.toClosureC1Holder_injective hvP_eq
    have hψ_eq : q₁.2.2.2 = q₂.2.2.2 := halfI.injective (by
      have htr := congrArg (HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi) hvPH
      rwa [boundaryTrace_doubleLayerPlusCLM, boundaryTrace_doubleLayerPlusCLM,
        ← doubleLayerHalfAddCLE_apply hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn,
        ← doubleLayerHalfAddCLE_apply hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn]
        at htr)
    have hp_eq : (q₁.2.1, q₁.2.2.1) = (q₂.2.1, q₂.2.2.1) :=
      (innerBoundaryRepCLE hdom).injective (by
        ext t
        have hvt := congrArg (fun u : ExteriorC1Holder α Ωi ↦ u t.1) hvM_eq
        simp only [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
          doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
          fundamentalSolutionExterior_apply_compl hdom
            (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2)]
          at hvt
        rw [innerBoundaryRepCLE_apply, innerBoundaryRepCLE_apply]
        exact hvt)
    rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
    dsimp only at hq1_eq hψ_eq hp_eq
    rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
    subst hq1_eq hψ_eq
    rfl
  · intro rhs
    let φo := halfO.symm rhs.1
    obtain ⟨⟨vM, vP⟩, haux, _⟩ := existsUnique_exteriorAuxTransmission hdom hlam
      (rhs.2.1 - BoundaryC1Holder.constCLM
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo φo
          ⟨0, subset_closure hdom.h0_mem_Ωo⟩))
      rhs.2.2
    have haux' := (isExteriorAuxTransmissionSol_iff hdom lam _ _ vM vP).mp haux
    obtain ⟨⟨φi, ζ⟩, hvM_eq, _⟩ :=
      exterior_eq_doubleLayer_add_fundamentalSolution hdom vM haux'.1 haux'.2.2.2.2
    let vPH : HarmonicClosureC1Holder α Ωi :=
      HarmonicClosureC1Holder.mkOfHarmonic vP
        (harmonicOnNhd_interior_of_open hdom.hΩi.isOpen haux'.2.1)
    let ψi := halfI.symm (HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi vPH)
    have hvP_eq : vP =
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi).toClosureC1Holder := by
      have hH : vPH = doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi := by
        apply boundaryTraceCLM_injective hdom.hΩi
        rw [boundaryTrace_doubleLayerPlusCLM,
          ← doubleLayerHalfAddCLE_apply hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn]
        exact (halfI.apply_symm_apply _).symm
      exact (HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic vP _).symm.trans
        (congrArg HarmonicClosureC1Holder.toClosureC1Holder hH)
    refine ⟨(φo, φi, ζ, ψi), (haux_iff (φo, φi, ζ, ψi) rhs).mpr ⟨halfO.apply_symm_apply _, ?_⟩⟩
    dsimp only
    rwa [← hvM_eq, ← hvP_eq]

/-- **Lemma 7.7** (`\label{dMiso}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, the partial Fréchet
differential `∂_{(φ^o, φ^i, ζ, ψ^i)} M[0, q₀]` is a topological linear isomorphism. -/
def partialFDerivIntegralSystemMapZeroCLE {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (q₀ : DensityQuadruple α Ωo Ωi) :
    DensityQuadruple α Ωo Ωi ≃L[ℝ] IntegralSystemTarget α Ωo Ωi :=
  let T := (fderiv ℝ (integralSystemMap hdom hζ hra) (0, q₀)).comp
    (ContinuousLinearMap.inr ℝ ℝ (DensityQuadruple α Ωo Ωi))
  have hbij_T : Function.Bijective T := by
    dsimp only [T]
    rw [partialFDeriv_integralSystemMap_zero_eq hdom hζ hF hra q₀]
    exact partialZeroLinearOp_bijective hdom hζ
  ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hbij_T.1) (LinearMap.range_eq_top.mpr hbij_T.2)

/-- **Theorem 7.8** (`\label{ThmM}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, there exist `ε' ∈ (0, ε₀)`, an
open neighborhood `U₀` of `q₀ = limitingDensityQuadruple`, and a real-analytic map
`Ψ : ℝ → DensityQuadruple α Ωo Ωi` on `(-ε', ε')` into `U₀` such that the zero-set of `M` in
`(-ε', ε') × U₀` coincides with the graph of `Ψ` on `(-ε', ε')`, and `Ψ 0 = q₀`. -/
theorem exists_analyticOnNhd_implicitDensities {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    let q₀ := limitingDensityQuadruple hdom hζ hF hra
    ∃ (ε' : ℝ) (U₀ : Set (DensityQuadruple α Ωo Ωi))
      (Ψ : ℝ → DensityQuadruple α Ωo Ωi),
      ε' ∈ Set.Ioo 0 (criticalRadius Ωo Ωi) ∧
      IsOpen U₀ ∧ q₀ ∈ U₀ ∧
      (∀ ε ∈ Set.Ioo (-ε') ε', Ψ ε ∈ U₀) ∧
      AnalyticOnNhd ℝ Ψ (Set.Ioo (-ε') ε') ∧
      (∀ ε ∈ Set.Ioo (-ε') ε', ∀ q ∈ U₀,
        integralSystemMap hdom hζ hra (ε, q) = 0 ↔ q = Ψ ε) ∧
      Ψ 0 = q₀ := by
  intro q₀
  let ε₀ := criticalRadius Ωo Ωi
  have hε₀_pos := criticalRadius_pos hdom
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩
  let M := integralSystemMap hdom hζ hra
  have hM_ana : AnalyticAt ℝ M (0, q₀) :=
    analyticOnNhd_integralSystemMap hdom hζ hF hra (0, q₀) ⟨h0_mem, Set.mem_univ q₀⟩
  have hM_strict : HasStrictFDerivAt M (fderiv ℝ M (0, q₀)) (0, q₀) := hM_ana.hasStrictFDerivAt
  have hM0 : M (0, q₀) = 0 := integralSystemMap_zero_limitingDensityQuadruple hdom hζ hF hra
  let cle_q := partialFDerivIntegralSystemMapZeroCLE hdom hζ hF hra q₀
  have hinv : ((fderiv ℝ M (0, q₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (DensityQuadruple α Ωo Ωi))).IsInvertible := by
    have heq : (cle_q : DensityQuadruple α Ωo Ωi →L[ℝ] IntegralSystemTarget α Ωo Ωi) =
        (fderiv ℝ M (0, q₀)).comp (ContinuousLinearMap.inr ℝ ℝ _) := rfl
    rw [← heq]
    exact ContinuousLinearMap.isInvertible_equiv
  let Ψ := hM_strict.implicitFunctionOfProdDomain hinv
  have hΨ_eq_joint : Ψ = fun z ↦ hM_strict.jointImplicitFunctionOfProdDomain hinv (z, M (0, q₀)) :=
    hM_strict.implicitFunctionOfProdDomain_eq_jointImplicitFunctionOfProdDomain hinv
  have hjoint_ana : AnalyticAt ℝ (hM_strict.jointImplicitFunctionOfProdDomain hinv)
      (0, M (0, q₀)) :=
    hM_strict.analyticAt_jointImplicitFunctionOfProdDomain hinv hM_ana
  have hΨ_ana_at_0 : AnalyticAt ℝ Ψ 0 := by
    rw [hΨ_eq_joint]
    have hpair : AnalyticAt ℝ (fun z : ℝ ↦ (z, M (0, q₀))) 0 :=
      (analyticAt_id (𝕜 := ℝ)).prod analyticAt_const
    exact (hjoint_ana.comp (x := (0 : ℝ)) hpair).congr (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨δ₁, hδ₁_pos, hball_ana⟩ :=
    Metric.isOpen_iff.mp (isOpen_analyticAt ℝ Ψ) 0 hΨ_ana_at_0
  have hev_iff := hM_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  rw [hM0, nhds_prod_eq, Filter.eventually_prod_iff] at hev_iff
  obtain ⟨A, hA_nhds, B, hB_nhds, hAB_iff⟩ := hev_iff
  obtain ⟨δ₂, hδ₂_pos, hball_A⟩ := Metric.mem_nhds_iff.mp hA_nhds
  obtain ⟨U₀, hU₀_sub, hU₀_open, hq₀_U₀⟩ := _root_.mem_nhds_iff.mp hB_nhds
  have hΨ0 : Ψ 0 = q₀ := by
    rw [hΨ_eq_joint]
    exact hM_strict.jointImplicitFunctionOfProdDomain_apply_self hinv
  have htend := hM_strict.tendsto_implicitFunctionOfProdDomain hinv
  obtain ⟨δ₃, hδ₃_pos, hball_U₀⟩ :=
    Metric.mem_nhds_iff.mp (htend (hU₀_open.mem_nhds hq₀_U₀))
  let ε' : ℝ := min (min (ε₀ / 2) δ₁) (min δ₂ δ₃)
  have hε'_pos : 0 < ε' :=
    lt_min (lt_min (half_pos hε₀_pos) hδ₁_pos) (lt_min hδ₂_pos hδ₃_pos)
  have hε'_lt : ε' < ε₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀_pos)
  have hIoo_ball : ∀ {r : ℝ} {ε : ℝ}, ε ∈ Set.Ioo (-ε') ε' → ε' ≤ r → ε ∈ Metric.ball (0 : ℝ) r :=
    fun {r ε} hε hle ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hε).trans_le hle
  refine ⟨ε', U₀, Ψ, ⟨hε'_pos, hε'_lt⟩, hU₀_open, hq₀_U₀, ?_, ?_, ?_, hΨ0⟩
  · intro ε hε
    exact hball_U₀ (hIoo_ball hε ((min_le_right _ _).trans (min_le_right _ _)))
  · intro ε hε
    exact hball_ana (hIoo_ball hε ((min_le_left _ _).trans (min_le_right _ _)))
  · intro ε hε q hq
    have hA_ε : A ε := hball_A (hIoo_ball hε ((min_le_right _ _).trans (min_le_left _ _)))
    exact (hAB_iff hA_ε (hU₀_sub hq)).trans eq_comm

/-- Canonical positive radius `ε' ∈ (0, ε₀)` extracted from Theorem 7.8. -/
def implicitRadius {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) : ℝ :=
  (exists_analyticOnNhd_implicitDensities hdom hζ hF hra).choose

/-- Canonical real-analytic density map `(Φ^o, Φ^i, Z, Ψ^i) : ℝ → DensityQuadruple α Ωo Ωi`
extracted from Theorem 7.8. -/
def implicitDensities {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) : ℝ → DensityQuadruple α Ωo Ωi :=
  (exists_analyticOnNhd_implicitDensities hdom hζ hF hra).choose_spec.choose_spec.choose

theorem implicitRadius_pos {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    0 < implicitRadius hdom hζ hF hra :=
  (exists_analyticOnNhd_implicitDensities hdom hζ hF hra
    ).choose_spec.choose_spec.choose_spec.1.1

theorem implicitRadius_lt {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    implicitRadius hdom hζ hF hra < criticalRadius Ωo Ωi :=
  (exists_analyticOnNhd_implicitDensities hdom hζ hF hra
    ).choose_spec.choose_spec.choose_spec.1.2

theorem analyticOnNhd_implicitDensities {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    AnalyticOnNhd ℝ (implicitDensities hdom hζ hF hra)
      (Set.Ioo (-(implicitRadius hdom hζ hF hra)) (implicitRadius hdom hζ hF hra)) :=
  (exists_analyticOnNhd_implicitDensities hdom hζ hF hra
    ).choose_spec.choose_spec.choose_spec.2.2.2.2.1

theorem integralSystemMap_implicitDensities_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(implicitRadius hdom hζ hF hra))
      (implicitRadius hdom hζ hF hra)) :
    integralSystemMap hdom hζ hra (ε, implicitDensities hdom hζ hF hra ε) = 0 := by
  have hspec := (exists_analyticOnNhd_implicitDensities hdom hζ hF hra
    ).choose_spec.choose_spec.choose_spec
  exact (hspec.2.2.2.2.2.1 ε hε _ (hspec.2.2.2.1 ε hε)).mpr rfl

@[simp]
theorem implicitDensities_zero {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    implicitDensities hdom hζ hF hra 0 = limitingDensityQuadruple hdom hζ hF hra :=
  (exists_analyticOnNhd_implicitDensities hdom hζ hF hra
    ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2

end Proposition7_6_to_Theorem7_8

end Papers.arxiv_2211_12533

end
