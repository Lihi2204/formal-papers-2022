module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08634.GeneralNetworks
public import Papers.arxiv_2203_08634.Models

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Initial Value Problem Well-Posedness for QIF and Theta Neuron Networks

Formalizes global initial value problem (IVP) existence and uniqueness for the all-to-all coupled
theta-neuron network (`IsThetaNetworkSol`) and local IVP existence and uniqueness for both the
all-to-all coupled quadratic integrate-and-fire (QIF) network (`IsQIFNetworkSol`, `eq:newNetw`)
and the sparse QIF network (`IsSparseQIFNetworkSol`, `eq:SparseNetw`) from Sections 2 and 5 of
Avitabile, Desroches, and Ermentrout (`arXiv:2203.08634v1`), together with unconditional
`V_i = tan (θ_i / 2)` correspondence and explicit non-equilibrium solution witnesses.

## Main declarations

- `Papers.«arxiv-2203.08634».existsUnique_isThetaNetworkSol_univ` and
  `Papers.«arxiv-2203.08634».isThetaNetworkSol_synaptic_nonneg`: global existence and uniqueness on
  `Set.univ` of solutions `(θ, s)` to the theta-neuron network IVP and synaptic nonnegativity /
  positivity preservation.
- `Papers.«arxiv-2203.08634».exists_qifNetworkSol_eq_tan_half_theta`: unconditional existence of a
  positive open interval `(t₀ - δ, t₀ + δ)` on which the QIF network IVP admits a solution
  `V i t = Real.tan (θ i t / 2)` induced by a global theta-neuron solution `(θ, s)`.
- `Papers.«arxiv-2203.08634».existsUnique_isQIFNetworkSol_local`,
  `Papers.«arxiv-2203.08634».isQIFNetworkSol_synaptic_nonneg`, and
  `Papers.«arxiv-2203.08634».existsUnique_isQIFNetworkSol_postReset`: local existence and
  uniqueness on `(t₀ - δ, t₀ + δ)`, synaptic nonnegativity / positivity preservation, and unique
  post-reset local continuation with strict synaptic positivity for the QIF network (`eq:newNetw`).
- `Papers.«arxiv-2203.08634».exists_sparseQIFNetworkSol_eq_tan_half_theta` and
  `Papers.«arxiv-2203.08634».existsUnique_isSparseQIFNetworkSol_local`: unconditional
  `V_i = tan (θ_i / 2)` correspondence and local IVP existence and uniqueness on `(t₀ - δ, t₀ + δ)`
  for the sparse QIF network (`eq:SparseNetw`).
- `Papers.«arxiv-2203.08634».exists_nonEquilibrium_thetaNetworkSol`,
  `Papers.«arxiv-2203.08634».exists_nonEquilibrium_qifNetworkSol`, and
  `Papers.«arxiv-2203.08634».exists_nonEquilibrium_sparseQIFNetworkSol`: explicit non-constant
  solution witnesses for all three network formulations.

## Source correspondence

- `ade_excitability.tex` lines 310–340 (`eq:newNetw`, footnote 1): all-to-all coupled QIF network
  and theta-neuron equivalence under `V_i = tan (θ_i / 2)`.
- `ade_excitability.tex` lines 1101–1131 (`eq:SparseNetw`): sparse QIF network ODE.
-/

namespace Papers.arxiv_2203_08634

open Real

public section

noncomputable section

/-! ## Synaptic Exponential Decay ODE -/

private def synapticDecay (τ_s t₀ s₀ t : ℝ) : ℝ :=
  s₀ * Real.exp (-(t - t₀) / τ_s)

private theorem synapticDecay_self (τ_s t₀ s₀ : ℝ) :
    synapticDecay τ_s t₀ s₀ t₀ = s₀ := by
  rw [synapticDecay, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]

private theorem hasDerivAt_synapticDecay (τ_s t₀ s₀ t : ℝ) :
    HasDerivAt (synapticDecay τ_s t₀ s₀) (-(synapticDecay τ_s t₀ s₀ t) / τ_s) t := by
  have h1 : HasDerivAt (fun u ↦ -(u - t₀) / τ_s) (-1 / τ_s) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).neg.div_const τ_s
  have h2 : HasDerivAt (synapticDecay τ_s t₀ s₀)
      (s₀ * (Real.exp (-(t - t₀) / τ_s) * (-1 / τ_s))) t :=
    ((Real.hasDerivAt_exp _).comp t h1).const_mul s₀
  have hring : s₀ * (Real.exp (-(t - t₀) / τ_s) * (-1 / τ_s)) =
      -(synapticDecay τ_s t₀ s₀ t) / τ_s := by
    rw [synapticDecay]
    ring
  rwa [hring] at h2

private theorem eqOn_synapticDecay_of_hasDerivAt {τ_s t₀ s₀ : ℝ} {S : Set ℝ}
    (hS : IsPreconnected S) (ht₀ : t₀ ∈ S) {s' : ℝ → ℝ} (hs₀ : s' t₀ = s₀)
    (hds : ∀ t ∈ S, HasDerivAt s' (-(s' t) / τ_s) t) :
    Set.EqOn s' (synapticDecay τ_s t₀ s₀) S := by
  let g : ℝ → ℝ := fun t ↦ s' t * Real.exp ((t - t₀) / τ_s)
  have hdg : ∀ t ∈ S, HasDerivWithinAt g 0 S t := by
    intro t ht
    have h1 : HasDerivAt (fun u ↦ (u - t₀) / τ_s) (1 / τ_s) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).div_const τ_s
    have h2 : HasDerivAt (fun u ↦ Real.exp ((u - t₀) / τ_s))
        (Real.exp ((t - t₀) / τ_s) * (1 / τ_s)) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have hmul := (hds t ht).mul h2
    have hzero : (-(s' t) / τ_s) * Real.exp ((t - t₀) / τ_s) +
        s' t * (Real.exp ((t - t₀) / τ_s) * (1 / τ_s)) = 0 := by
      ring
    rw [hzero] at hmul
    exact hmul.hasDerivWithinAt
  intro t ht
  have hconst : g t = g t₀ := hS.eq_of_hasDerivWithinAt_zero hdg ht ht₀
  have hg0 : g t₀ = s₀ := by simp [g, hs₀]
  have hprod : s' t * Real.exp ((t - t₀) / τ_s) = s₀ := hconst.trans hg0
  calc
    s' t = s' t * (Real.exp ((t - t₀) / τ_s) * Real.exp (-(t - t₀) / τ_s)) := by
      rw [← Real.exp_add]
      have hexp0 : (t - t₀) / τ_s + -(t - t₀) / τ_s = 0 := by ring
      rw [hexp0, Real.exp_zero, mul_one]
    _ = (s' t * Real.exp ((t - t₀) / τ_s)) * Real.exp (-(t - t₀) / τ_s) := by ring
    _ = synapticDecay τ_s t₀ s₀ t := by rw [hprod]; rfl

/-! ## Decoupled Theta-Neuron Scalar ODE and Global Well-Posedness -/

private theorem continuous_synapticDecay (τ_s t₀ s₀ : ℝ) :
    Continuous (synapticDecay τ_s t₀ s₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_synapticDecay τ_s t₀ s₀ t).continuousAt

private def genThetaDrive {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    (synInput : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  slowForcing A ε t + η i + synInput i t

private def genThetaRHS {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    (synInput : Fin N → ℝ → ℝ) (i : Fin N) (t x : ℝ) : ℝ :=
  1 - Real.cos x + (1 + Real.cos x) * genThetaDrive A ε η synInput i t

private def genThetaLip {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    (synInput : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  |genThetaDrive A ε η synInput i t| + 1

private theorem continuous_genThetaDrive {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    {synInput : Fin N → ℝ → ℝ} (hsyn : ∀ i, Continuous (synInput i)) (i : Fin N) :
    Continuous (genThetaDrive A ε η synInput i) := by
  have hf : Continuous (slowForcing A ε) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul A
  exact (hf.add continuous_const).add (hsyn i)

private theorem continuous_genThetaRHS {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    {synInput : Fin N → ℝ → ℝ} (hsyn : ∀ i, Continuous (synInput i))
    (i : Fin N) (x : ℝ) :
    Continuous (fun t ↦ genThetaRHS A ε η synInput i t x) :=
  continuous_const.add (continuous_const.mul (continuous_genThetaDrive A ε η hsyn i))

private theorem continuous_genThetaLip {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    {synInput : Fin N → ℝ → ℝ} (hsyn : ∀ i, Continuous (synInput i)) (i : Fin N) :
    Continuous (genThetaLip A ε η synInput i) :=
  (continuous_genThetaDrive A ε η hsyn i).abs.add continuous_const

private theorem norm_genThetaRHS_sub_le {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    (synInput : Fin N → ℝ → ℝ) (i : Fin N) (t x y : ℝ) :
    ‖genThetaRHS A ε η synInput i t x - genThetaRHS A ε η synInput i t y‖ ≤
      genThetaLip A ε η synInput i t * ‖x - y‖ := by
  have hdiff : genThetaRHS A ε η synInput i t x - genThetaRHS A ε η synInput i t y =
      (Real.cos x - Real.cos y) * (genThetaDrive A ε η synInput i t - 1) := by
    simp only [genThetaRHS]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul]
  have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul x y
  have hdr : |genThetaDrive A ε η synInput i t - 1| ≤ genThetaLip A ε η synInput i t := by
    simpa [genThetaLip, sub_eq_add_neg] using
      abs_add_le (genThetaDrive A ε η synInput i t) (-1 : ℝ)
  calc
    |Real.cos x - Real.cos y| * |genThetaDrive A ε η synInput i t - 1|
      ≤ |x - y| * genThetaLip A ε η synInput i t :=
        mul_le_mul hcos hdr (abs_nonneg _) (abs_nonneg _)
    _ = genThetaLip A ε η synInput i t * |x - y| := mul_comm _ _

private def allToAllSynInput {N : ℕ} (J τ_s : ℝ) (t₀ : ℝ) (s₀ : Fin N → ℝ)
    (_ : Fin N) (t : ℝ) : ℝ :=
  (J / (N : ℝ)) * ∑ j : Fin N, synapticDecay τ_s t₀ (s₀ j) t

private theorem continuous_allToAllSynInput {N : ℕ} (J τ_s : ℝ) (t₀ : ℝ) (s₀ : Fin N → ℝ)
    (i : Fin N) : Continuous (allToAllSynInput J τ_s t₀ s₀ i) := by
  unfold allToAllSynInput synapticDecay
  fun_prop

private def thetaDrive {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  slowForcing A ε t + η i + (J / (N : ℝ)) * ∑ j : Fin N, synapticDecay τ_s t₀ (s₀ j) t

private def thetaRHS {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) (t x : ℝ) : ℝ :=
  1 - Real.cos x + (1 + Real.cos x) * thetaDrive J τ_s A ε η t₀ s₀ i t

private def thetaLip {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  |thetaDrive J τ_s A ε η t₀ s₀ i t| + 1

private theorem continuous_thetaDrive {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) :
    Continuous (thetaDrive J τ_s A ε η t₀ s₀ i) :=
  continuous_genThetaDrive A ε η (continuous_allToAllSynInput J τ_s t₀ s₀) i

private theorem continuous_thetaRHS {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    Continuous (fun t ↦ thetaRHS J τ_s A ε η t₀ s₀ i t x) :=
  continuous_genThetaRHS A ε η (continuous_allToAllSynInput J τ_s t₀ s₀) i x

private theorem continuous_thetaLip {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) :
    Continuous (thetaLip J τ_s A ε η t₀ s₀ i) :=
  continuous_genThetaLip A ε η (continuous_allToAllSynInput J τ_s t₀ s₀) i

private theorem norm_thetaRHS_sub_le {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) (t x y : ℝ) :
    ‖thetaRHS J τ_s A ε η t₀ s₀ i t x - thetaRHS J τ_s A ε η t₀ s₀ i t y‖ ≤
      thetaLip J τ_s A ε η t₀ s₀ i t * ‖x - y‖ :=
  norm_genThetaRHS_sub_le A ε η (allToAllSynInput J τ_s t₀ s₀) i t x y

private theorem existsUnique_scalar_global_ode {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hL : Continuous L) (hf_cont : ∀ x : ℝ, Continuous (fun t ↦ f t x))
    (hf_lip : ∀ t x y : ℝ, ‖f t x - f t y‖ ≤ L t * ‖x - y‖) (t₀ x₀ : ℝ) :
    ∃ x : ℝ → ℝ,
      x t₀ = x₀ ∧
      (∀ t : ℝ, HasDerivAt x (f t (x t)) t) ∧
      ∀ y : ℝ → ℝ, y t₀ = x₀ → (∀ t : ℝ, HasDerivAt y (f t (y t)) t) → ∀ t : ℝ, y t = x t := by
  let fPlus : ℝ → ℝ → ℝ := fun τ u ↦ f (t₀ + τ) u
  let LPlus : ℝ → ℝ := fun τ ↦ L (t₀ + τ)
  obtain ⟨xPlus, hxPlus, huniqPlus⟩ := ODE.existsUnique_isGlobalODESolutionIci (f := fPlus) (L :=
    LPlus)
    (hL.comp (continuous_const.add continuous_id)).continuousOn
    (fun u ↦ ((hf_cont u).comp (continuous_const.add continuous_id)).continuousOn)
    (fun τ _ u v ↦ hf_lip (t₀ + τ) u v) x₀
  let fMinus : ℝ → ℝ → ℝ := fun τ u ↦ -f (t₀ - τ) u
  let LMinus : ℝ → ℝ := fun τ ↦ L (t₀ - τ)
  obtain ⟨xMinus, hxMinus, huniqMinus⟩ :=
    ODE.existsUnique_isGlobalODESolutionIci (f := fMinus) (L := LMinus)
      (hL.comp (continuous_const.sub continuous_id)).continuousOn
      (fun u ↦ ((hf_cont u).comp (continuous_const.sub continuous_id)).neg.continuousOn)
      (fun τ _ u v ↦ by
        rw [show fMinus τ u - fMinus τ v = -(f (t₀ - τ) u - f (t₀ - τ) v) by
          dsimp only [fMinus]; ring, norm_neg]
        exact hf_lip (t₀ - τ) u v) x₀
  let x : ℝ → ℝ := fun t ↦ if t₀ ≤ t then xPlus (t - t₀) else xMinus (t₀ - t)
  have hx_ge : ∀ t : ℝ, t₀ ≤ t → x t = xPlus (t - t₀) :=
    fun t ht ↦ by dsimp only [x]; split_ifs; rfl
  have hx_le : ∀ t : ℝ, t ≤ t₀ → x t = xMinus (t₀ - t) := fun t ht ↦ by
    dsimp only [x]; split_ifs with h
    · obtain rfl := le_antisymm h ht; rw [sub_self, hxPlus.apply_zero, hxMinus.apply_zero]
    · rfl
  have hx₀ : x t₀ = x₀ := by rw [hx_ge t₀ le_rfl, sub_self, hxPlus.apply_zero]
  refine ⟨x, hx₀, fun t ↦ ?_, fun y hy₀ hdy t ↦ ?_⟩
  · rcases lt_trichotomy t t₀ with ht | rfl | ht
    · have hcomp : HasDerivAt (fun u ↦ xMinus (t₀ - u))
          (fMinus (t₀ - t) (xMinus (t₀ - t)) * (-1)) t :=
        (hxMinus.hasDerivAt (sub_pos.mpr ht)).comp t (by simpa using (hasDerivAt_id t).const_sub t₀)
      rw [show fMinus (t₀ - t) (xMinus (t₀ - t)) * (-1) = f t (x t) by
        dsimp only [fMinus]; rw [sub_sub_cancel, hx_le t ht.le]; ring] at hcomp
      exact hcomp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds ht) fun u hu ↦ hx_le u (LT.lt.le hu))
    · have hcompR := HasDerivWithinAt.comp (h := fun u ↦ u - t) t
        (by simpa only [sub_self] using hxPlus.hasDerivWithinAt_Ici le_rfl)
        (by simpa using ((hasDerivAt_id t).sub_const t).hasDerivWithinAt (s := Set.Ici t))
        (fun _ hu ↦ sub_nonneg.mpr hu)
      rw [show fPlus 0 (xPlus 0) * 1 = f t (x t) by
        dsimp only [fPlus]; rw [add_zero, hxPlus.apply_zero, hx₀, mul_one]] at hcompR
      have hcompL := HasDerivWithinAt.comp (h := fun u ↦ t - u) t
        (by simpa only [sub_self] using hxMinus.hasDerivWithinAt_Ici le_rfl)
        (by simpa using ((hasDerivAt_id t).const_sub t).hasDerivWithinAt (s := Set.Iic t))
        (fun _ hu ↦ sub_nonneg.mpr hu)
      rw [show fMinus 0 (xMinus 0) * (-1) = f t (x t) by
        dsimp only [fMinus]; rw [sub_zero, hxMinus.apply_zero, hx₀]; ring] at hcompL
      have hunion := (hcompR.congr hx_ge (hx_ge t le_rfl)).union
        (hcompL.congr hx_le (hx_le t le_rfl))
      rw [Set.Ici_union_Iic] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hcomp : HasDerivAt (fun u ↦ xPlus (u - t₀))
          (fPlus (t - t₀) (xPlus (t - t₀)) * 1) t :=
        (hxPlus.hasDerivAt (sub_pos.mpr ht)).comp t (by simpa using (hasDerivAt_id t).sub_const t₀)
      rw [show fPlus (t - t₀) (xPlus (t - t₀)) * 1 = f t (x t) by
        dsimp only [fPlus]; rw [add_sub_cancel, hx_ge t ht.le, mul_one]] at hcomp
      exact hcomp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ hx_ge u (LT.lt.le hu))
  · have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun u ↦ (hdy u).continuousAt
    rcases le_total t₀ t with ht | ht
    · have hyPlus : ODE.IsGlobalODESolutionIci fPlus x₀ (fun τ ↦ y (t₀ + τ)) :=
        ⟨(hy_cont.comp (continuous_const.add continuous_id)).continuousOn, by simp [hy₀],
          fun τ _ ↦ by
            have hcomp : HasDerivAt (fun σ ↦ y (t₀ + σ)) (f (t₀ + τ) (y (t₀ + τ)) * 1) τ :=
              (hdy (t₀ + τ)).comp τ (by simpa using (hasDerivAt_id τ).const_add t₀)
            rw [mul_one] at hcomp; exact hcomp.hasDerivWithinAt⟩
      simpa [hx_ge t ht, add_sub_cancel] using huniqPlus _ hyPlus (sub_nonneg.mpr ht)
    · have hyMinus : ODE.IsGlobalODESolutionIci fMinus x₀ (fun τ ↦ y (t₀ - τ)) :=
        ⟨(hy_cont.comp (continuous_const.sub continuous_id)).continuousOn, by simp [hy₀],
          fun τ _ ↦ by
            have hcomp : HasDerivAt (fun σ ↦ y (t₀ - σ)) (f (t₀ - τ) (y (t₀ - τ)) * (-1)) τ :=
              (hdy (t₀ - τ)).comp τ (by simpa using (hasDerivAt_id τ).const_sub t₀)
            rw [show f (t₀ - τ) (y (t₀ - τ)) * (-1) = fMinus τ (y (t₀ - τ)) by
              dsimp only [fMinus]; ring] at hcomp
            exact hcomp.hasDerivWithinAt⟩
      simpa [hx_le t ht, sub_sub_cancel] using huniqMinus _ hyMinus (sub_nonneg.mpr ht)

/-- **Global IVP existence and uniqueness for the theta-neuron network**: for any coupling `J`,
synaptic time constant `τ_s`, forcing parameters `A, ε`, intrinsic drives `η`, initial time `t₀`,
and initial state `(θ₀, s₀)`, there exists a unique global solution `(θ, s)` on `Set.univ`. -/
theorem existsUnique_isThetaNetworkSol_univ {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (θ₀ s₀ : Fin N → ℝ) :
    ∃ θ s : Fin N → ℝ → ℝ,
      (∀ i, θ i t₀ = θ₀ i ∧ s i t₀ = s₀ i) ∧
      IsThetaNetworkSol J τ_s A ε η θ s Set.univ ∧
      ∀ θ' s' : Fin N → ℝ → ℝ,
        (∀ i, θ' i t₀ = θ₀ i ∧ s' i t₀ = s₀ i) →
        IsThetaNetworkSol J τ_s A ε η θ' s' Set.univ →
        ∀ t i, θ' i t = θ i t ∧ s' i t = s i t := by
  let s : Fin N → ℝ → ℝ := fun i ↦ synapticDecay τ_s t₀ (s₀ i)
  have hex : ∀ i : Fin N, ∃ x : ℝ → ℝ,
      x t₀ = θ₀ i ∧
      (∀ t : ℝ, HasDerivAt x (thetaRHS J τ_s A ε η t₀ s₀ i t (x t)) t) ∧
      ∀ y : ℝ → ℝ, y t₀ = θ₀ i →
        (∀ t : ℝ, HasDerivAt y (thetaRHS J τ_s A ε η t₀ s₀ i t (y t)) t) →
        ∀ t : ℝ, y t = x t := fun i ↦
    existsUnique_scalar_global_ode (continuous_thetaLip J τ_s A ε η t₀ s₀ i)
      (continuous_thetaRHS J τ_s A ε η t₀ s₀ i)
      (norm_thetaRHS_sub_le J τ_s A ε η t₀ s₀ i) t₀ (θ₀ i)
  choose θ hθ_init hθ_deriv hθ_uniq using hex
  refine ⟨θ, s, fun i ↦ ⟨hθ_init i, synapticDecay_self τ_s t₀ (s₀ i)⟩, ?_, ?_⟩
  · rw [isThetaNetworkSol_iff]
    intro t _ i
    exact ⟨hθ_deriv i t, hasDerivAt_synapticDecay τ_s t₀ (s₀ i) t⟩
  · intro θ' s' hinit' hsol' t i
    rw [isThetaNetworkSol_iff] at hsol'
    have hs_eq : ∀ j : Fin N, ∀ u : ℝ, s' j u = s j u := fun j u ↦
      eqOn_synapticDecay_of_hasDerivAt isPreconnected_univ trivial (hinit' j).2
        (fun v hv ↦ (hsol' v hv j).2) trivial
    refine ⟨hθ_uniq i (θ' i) (hinit' i).1 (fun u ↦ ?_) t, hs_eq i t⟩
    have hd := (hsol' u trivial i).1
    convert hd using 1
    simp only [thetaRHS, thetaDrive]
    have hsum : ∑ j : Fin N, synapticDecay τ_s t₀ (s₀ j) u = ∑ j : Fin N, s' j u :=
      Finset.sum_congr rfl fun j _ ↦ (hs_eq j u).symm
    rw [hsum]

/-- **Synaptic nonnegativity and positivity for the theta-neuron network**: along any global
solution `(θ, s)` on `Set.univ` with initial condition `(θ₀, s₀)` at `t₀`, each synaptic variable
`s i t = s₀ i * exp (-(t - t₀) / τ_s)` preserves nonnegativity (`0 ≤ s₀ i → ∀ t, 0 ≤ s i t`) and
strict positivity (`0 < s₀ i → ∀ t, 0 < s i t`). -/
theorem isThetaNetworkSol_synaptic_nonneg {N : ℕ} {J τ_s A ε : ℝ} {η : Fin N → ℝ}
    {θ s : Fin N → ℝ → ℝ} {t₀ : ℝ} {θ₀ s₀ : Fin N → ℝ}
    (hsol : IsThetaNetworkSol J τ_s A ε η θ s Set.univ)
    (hinit : ∀ i, θ i t₀ = θ₀ i ∧ s i t₀ = s₀ i) :
    (∀ i, 0 ≤ s₀ i → ∀ t, 0 ≤ s i t) ∧ (∀ i, 0 < s₀ i → ∀ t, 0 < s i t) := by
  rw [isThetaNetworkSol_iff] at hsol
  have hs_eq : ∀ i t, s i t = synapticDecay τ_s t₀ (s₀ i) t := fun i t ↦
    eqOn_synapticDecay_of_hasDerivAt isPreconnected_univ trivial (hinit i).2
      (fun v hv ↦ (hsol v hv i).2) trivial
  refine ⟨fun i hs₀ t ↦ ?_, fun i hs₀ t ↦ ?_⟩
  · rw [hs_eq i t, synapticDecay]
    exact mul_nonneg hs₀ (Real.exp_pos _).le
  · rw [hs_eq i t, synapticDecay]
    exact mul_pos hs₀ (Real.exp_pos _)

/-! ## Local IVP Existence and Uniqueness for the QIF Network -/

private theorem two_mul_inv_one_add_sq_eq_thetaRHS (x U : ℝ) :
    2 * (1 / (1 + x ^ 2) * (x ^ 2 + U)) =
      1 - Real.cos (2 * Real.arctan x) + (1 + Real.cos (2 * Real.arctan x)) * U := by
  set α := Real.arctan x
  have hc : Real.cos α ≠ 0 := (Real.cos_arctan_pos x).ne'
  have htan : Real.sin α / Real.cos α = x := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hdenom : 1 + x ^ 2 = 1 / Real.cos α ^ 2 := by
    rw [← htan]
    field_simp [hc]
    linear_combination hsc
  rw [hdenom, Real.cos_two_mul', ← htan]
  field_simp [hc]
  linear_combination (1 + U) * hsc

private theorem exists_genTheta_qif_ivp_data {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    {synInput : Fin N → ℝ → ℝ} (hsyn : ∀ i, Continuous (synInput i))
    (t₀ : ℝ) (V₀ : Fin N → ℝ) :
    ∃ δ > (0 : ℝ), ∃ θ V : Fin N → ℝ → ℝ,
      (∀ i, θ i t₀ = 2 * Real.arctan (V₀ i)) ∧
      (∀ i, V i t₀ = V₀ i) ∧
      (∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (θ i) (genThetaRHS A ε η synInput i t (θ i t)) t) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i : Fin N,
        HasDerivAt (V i) ((V i t) ^ 2 + genThetaDrive A ε η synInput i t) t) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i : Fin N, Real.cos (θ i t / 2) ≠ 0) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V i t = Real.tan (θ i t / 2) := by
  let θ₀ : Fin N → ℝ := fun i ↦ 2 * Real.arctan (V₀ i)
  choose θ hθ_init hθ_deriv _ using fun i ↦ existsUnique_scalar_global_ode
    (continuous_genThetaLip A ε η hsyn i)
    (continuous_genThetaRHS A ε η hsyn i)
    (norm_genThetaRHS_sub_le A ε η synInput i) t₀ (θ₀ i)
  have hθ_cont : ∀ i : Fin N, Continuous (θ i) := fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv i t).continuousAt
  let U : Set ℝ := ⋂ i : Fin N, (fun t ↦ Real.cos (θ i t / 2)) ⁻¹' {0}ᶜ
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_compl_singleton.preimage (Real.continuous_cos.comp ((hθ_cont i).div_const 2))
  have ht₀_U : t₀ ∈ U := Set.mem_iInter.mpr fun i ↦ by
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hθ_init i, θ₀]
    rw [show 2 * Real.arctan (V₀ i) / 2 = Real.arctan (V₀ i) by ring]
    exact (Real.cos_arctan_pos (V₀ i)).ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀_U
  have hcos : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i : Fin N, Real.cos (θ i t / 2) ≠ 0 :=
    fun t ht i ↦ by
    rw [← Real.ball_eq_Ioo] at ht
    exact Set.mem_iInter.mp (hball ht) i
  let V : Fin N → ℝ → ℝ := fun i t ↦ Real.tan (θ i t / 2)
  refine ⟨δ, hδ, θ, V, hθ_init, fun i ↦ by simp [V, hθ_init i, θ₀], fun t i ↦ hθ_deriv i t,
    fun t ht i ↦ ?_, hcos, fun _ _ _ ↦ rfl⟩
  have hhalf : HasDerivAt (fun u ↦ θ i u / 2) (genThetaRHS A ε η synInput i t (θ i t) / 2) t := by
    simpa [div_eq_mul_inv] using (hθ_deriv i t).div_const 2
  have htan : HasDerivAt (V i)
      ((1 / Real.cos (θ i t / 2) ^ 2) * (genThetaRHS A ε η synInput i t (θ i t) / 2)) t := by
    simpa [V, Function.comp_def] using (Real.hasDerivAt_tan (hcos t ht i)).comp t hhalf
  convert htan using 1
  dsimp only [V, genThetaRHS]
  set α := θ i t / 2
  rw [show θ i t = 2 * α by ring, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
  have hc : Real.cos α ≠ 0 := hcos t ht i
  have hsin_cos : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  field_simp [hc]
  linear_combination (1 + genThetaDrive A ε η synInput i t) * hsin_cos

private theorem isThetaNetworkSol_mono {N : ℕ} {J τ_s A ε : ℝ} {η : Fin N → ℝ}
    {θ s : Fin N → ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hθ : IsThetaNetworkSol J τ_s A ε η θ s T) :
    IsThetaNetworkSol J τ_s A ε η θ s S := by
  rw [isThetaNetworkSol_iff] at hθ ⊢
  exact fun t ht ↦ hθ t (hST ht)

private theorem exists_theta_qif_ivp_data {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (V₀ s₀ : Fin N → ℝ) :
    ∃ δ > (0 : ℝ), ∃ θ V : Fin N → ℝ → ℝ,
      let s : Fin N → ℝ → ℝ := fun i ↦ synapticDecay τ_s t₀ (s₀ i)
      (∀ i, θ i t₀ = 2 * Real.arctan (V₀ i)) ∧
      (∀ i, V i t₀ = V₀ i ∧ s i t₀ = s₀ i) ∧
      IsThetaNetworkSol J τ_s A ε η θ s Set.univ ∧
      IsQIFNetworkSol J τ_s A ε η V s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V i t = Real.tan (θ i t / 2) := by
  obtain ⟨δ, hδ, θ, _, hθ_init, _, hθ_deriv, _, hcos, _⟩ :=
    exists_genTheta_qif_ivp_data A ε η (continuous_allToAllSynInput J τ_s t₀ s₀) t₀ V₀
  let s : Fin N → ℝ → ℝ := fun i ↦ synapticDecay τ_s t₀ (s₀ i)
  let V : Fin N → ℝ → ℝ := fun i t ↦ Real.tan (θ i t / 2)
  have hθ_sol : IsThetaNetworkSol J τ_s A ε η θ s Set.univ := by
    rw [isThetaNetworkSol_iff]
    intro t _ i
    exact ⟨hθ_deriv t i, hasDerivAt_synapticDecay τ_s t₀ (s₀ i) t⟩
  refine ⟨δ, hδ, θ, V, hθ_init, fun i ↦ ⟨?_, synapticDecay_self τ_s t₀ (s₀ i)⟩, hθ_sol,
    isQIFNetworkSol_of_theta (isThetaNetworkSol_mono (Set.subset_univ _) hθ_sol) hcos,
    fun _ _ _ ↦ rfl⟩
  simp [V, hθ_init i]

/-- **Unconditional `V_i = tan (θ_i / 2)` IVP correspondence**: for any parameters and initial data
`(V₀, s₀)`, there exist `δ > 0`, a global theta-neuron solution `(θ, s)` on `Set.univ`, and a local
QIF network solution `V` on `(t₀ - δ, t₀ + δ)` satisfying `V i t = Real.tan (θ i t / 2)`. -/
theorem exists_qifNetworkSol_eq_tan_half_theta {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (V₀ s₀ : Fin N → ℝ) :
    ∃ δ > (0 : ℝ), ∃ θ V s : Fin N → ℝ → ℝ,
      (∀ i, V i t₀ = V₀ i ∧ s i t₀ = s₀ i) ∧
      IsThetaNetworkSol J τ_s A ε η θ s Set.univ ∧
      IsQIFNetworkSol J τ_s A ε η V s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V i t = Real.tan (θ i t / 2) := by
  obtain ⟨δ, hδ, θ, V, _, hinit, hθ, hV, htan⟩ :=
    exists_theta_qif_ivp_data J τ_s A ε η t₀ V₀ s₀
  exact ⟨δ, hδ, θ, V, _, hinit, hθ, hV, htan⟩

/-- **Local IVP existence and uniqueness for the QIF network**: for any parameters and initial
data `(V₀, s₀)`, there exists `δ > 0` such that the QIF network ODE (`eq:newNetw`) admits a unique
solution `(V, s)` on the open interval `(t₀ - δ, t₀ + δ)`. -/
theorem existsUnique_isQIFNetworkSol_local {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (t₀ : ℝ) (V₀ s₀ : Fin N → ℝ) :
    ∃ δ > (0 : ℝ), ∃ V s : Fin N → ℝ → ℝ,
      (∀ i, V i t₀ = V₀ i ∧ s i t₀ = s₀ i) ∧
      IsQIFNetworkSol J τ_s A ε η V s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ V' s' : Fin N → ℝ → ℝ,
        (∀ i, V' i t₀ = V₀ i ∧ s' i t₀ = s₀ i) →
        IsQIFNetworkSol J τ_s A ε η V' s' (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V' i t = V i t ∧ s' i t = s i t := by
  obtain ⟨δ, hδ, θ, V, hθ_init, hinit, hθ_sol, hV_sol, htan⟩ :=
    exists_theta_qif_ivp_data J τ_s A ε η t₀ V₀ s₀
  let s : Fin N → ℝ → ℝ := fun i ↦ synapticDecay τ_s t₀ (s₀ i)
  refine ⟨δ, hδ, V, s, hinit, hV_sol, ?_⟩
  intro V' s' hinit' hsol' t ht i
  rw [isQIFNetworkSol_iff] at hsol'
  rw [isThetaNetworkSol_iff] at hθ_sol
  have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hs_eq : ∀ j : Fin N, ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ), s' j u = s j u := fun j u hu ↦
    eqOn_synapticDecay_of_hasDerivAt isPreconnected_Ioo ht₀_mem (hinit' j).2
      (fun v hv ↦ (hsol' v hv j).2) hu
  refine ⟨?_, hs_eq i t ht⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).exists_bound_of_continuousOn
    (continuous_thetaLip J τ_s A ε η t₀ s₀ i).continuousOn
  let K := Real.toNNReal (max C 0)
  have hK : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      LipschitzOnWith K (thetaRHS J τ_s A ε η t₀ s₀ i u) Set.univ := fun u hu ↦
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hLu : thetaLip J τ_s A ε η t₀ s₀ i u ≤ (K : ℝ) := by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]
        have habs : |thetaLip J τ_s A ε η t₀ s₀ i u| ≤ C := by
          simpa [Real.norm_eq_abs] using hC u (Set.Ioo_subset_Icc_self hu)
        exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
      exact (norm_thetaRHS_sub_le J τ_s A ε η t₀ s₀ i u x y).trans
        (mul_le_mul_of_nonneg_right hLu (norm_nonneg _))
  let θ' : ℝ → ℝ := fun u ↦ 2 * Real.arctan (V' i u)
  have hθ'_deriv : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt θ' (thetaRHS J τ_s A ε η t₀ s₀ i u (θ' u)) u := fun u hu ↦ by
    have hdV := (hsol' u hu i).1
    have hcomp : HasDerivAt θ'
        (2 * (1 / (1 + V' i u ^ 2) *
          (V' i u ^ 2 + η i + slowForcing A ε u + (J / (N : ℝ)) * ∑ j : Fin N, s' j u))) u := by
      simpa [θ', Function.comp_def] using ((Real.hasDerivAt_arctan (V' i u)).comp u hdV).const_mul 2
    convert hcomp using 1
    have hsum : ∑ j : Fin N, s' j u = ∑ j : Fin N, s j u :=
      Finset.sum_congr rfl fun j _ ↦ hs_eq j u hu
    rw [hsum]
    simpa [θ', thetaRHS, thetaDrive, s, add_assoc, add_left_comm, add_comm] using
      (two_mul_inv_one_add_sq_eq_thetaRHS (V' i u) (thetaDrive J τ_s A ε η t₀ s₀ i u)).symm
  have hθ_deriv : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (θ i) (thetaRHS J τ_s A ε η t₀ s₀ i u (θ i u)) u := fun u _ ↦ by
    simpa [thetaRHS, thetaDrive, s] using (hθ_sol u trivial i).1
  have hθ_eq := ODE_solution_unique_of_mem_Ioo hK ht₀_mem
    (fun u hu ↦ ⟨hθ'_deriv u hu, trivial⟩)
    (fun u hu ↦ ⟨hθ_deriv u hu, trivial⟩)
    (by simp [θ', (hinit' i).1, hθ_init i]) ht
  rw [htan t ht i, ← hθ_eq]
  simp [θ', Real.tan_arctan]

/-- **Synaptic nonnegativity and positivity for the QIF network**: along any local solution `(V, s)`
on `Set.Ioo (t₀ - δ) (t₀ + δ)` with `0 < δ` and initial synaptic state `∀ i, s i t₀ = s₀ i`, each
synaptic variable preserves nonnegativity (`0 ≤ s₀ i → ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), 0 ≤ s i t`)
and strict positivity (`0 < s₀ i → ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), 0 < s i t`). -/
theorem isQIFNetworkSol_synaptic_nonneg {N : ℕ} {J τ_s A ε : ℝ} {η : Fin N → ℝ}
    {V s : Fin N → ℝ → ℝ} {t₀ δ : ℝ} {s₀ : Fin N → ℝ}
    (hδ : 0 < δ)
    (hsol : IsQIFNetworkSol J τ_s A ε η V s (Set.Ioo (t₀ - δ) (t₀ + δ)))
    (hinit : ∀ i, s i t₀ = s₀ i) :
    (∀ i, 0 ≤ s₀ i → ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), 0 ≤ s i t) ∧
    (∀ i, 0 < s₀ i → ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), 0 < s i t) := by
  have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  rw [isQIFNetworkSol_iff] at hsol
  have hs_eq : ∀ i, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), s i t = synapticDecay τ_s t₀ (s₀ i) t :=
    fun i t ht ↦ eqOn_synapticDecay_of_hasDerivAt isPreconnected_Ioo ht₀_mem (hinit i)
      (fun v hv ↦ (hsol v hv i).2) ht
  refine ⟨fun i hs₀ t ht ↦ ?_, fun i hs₀ t ht ↦ ?_⟩
  · rw [hs_eq i t ht, synapticDecay]
    exact mul_nonneg hs₀ (Real.exp_pos _).le
  · rw [hs_eq i t ht, synapticDecay]
    exact mul_pos hs₀ (Real.exp_pos _)

/-- **Post-reset local IVP well-posedness and strict synaptic positivity for the QIF network**:
given `0 < N`, non-negative pre-spike synaptic variables `∀ j, 0 ≤ s_pre j`, and reset state
`(V_post, s_post) := qifSpikeReset V_r i₀ V_pre s_pre` at reset time `t_r`, there exist `δ > 0`
and a unique local solution `(V, s)` on `Set.Ioo (t_r - δ) (t_r + δ)` satisfying the post-reset
initial state, `V i₀ t_r = V_r`, unit total synaptic jump `∑ j, s j t_r = (∑ j, s_pre j) + 1`,
and strict synaptic positivity `∀ t ∈ Set.Ioo (t_r - δ) (t_r + δ), ∀ j, 0 < s j t`. -/
theorem existsUnique_isQIFNetworkSol_postReset {N : ℕ} (hN : 0 < N) (J τ_s A ε V_r : ℝ)
    (i₀ : Fin N) (η V_pre s_pre : Fin N → ℝ) (hs_pre : ∀ j, 0 ≤ s_pre j) (t_r : ℝ) :
    let (V_post, s_post) := qifSpikeReset V_r i₀ V_pre s_pre
    ∃ δ > (0 : ℝ), ∃ V s : Fin N → ℝ → ℝ,
      (∀ i, V i t_r = V_post i ∧ s i t_r = s_post i) ∧
      V i₀ t_r = V_r ∧
      (∑ j : Fin N, s j t_r = (∑ j : Fin N, s_pre j) + 1) ∧
      (∀ t ∈ Set.Ioo (t_r - δ) (t_r + δ), ∀ j : Fin N, 0 < s j t) ∧
      IsQIFNetworkSol J τ_s A ε η V s (Set.Ioo (t_r - δ) (t_r + δ)) ∧
      ∀ V' s' : Fin N → ℝ → ℝ,
        (∀ i, V' i t_r = V_post i ∧ s' i t_r = s_post i) →
        IsQIFNetworkSol J τ_s A ε η V' s' (Set.Ioo (t_r - δ) (t_r + δ)) →
        ∀ t ∈ Set.Ioo (t_r - δ) (t_r + δ), ∀ i, V' i t = V i t ∧ s' i t = s i t := by
  dsimp only
  obtain ⟨δ, hδ, V, s, hinit, hsol, huniq⟩ := existsUnique_isQIFNetworkSol_local J τ_s A ε η t_r
    (qifSpikeReset V_r i₀ V_pre s_pre).1 (qifSpikeReset V_r i₀ V_pre s_pre).2
  refine ⟨δ, hδ, V, s, hinit, ?_, ?_, ?_, hsol, huniq⟩
  · simpa [qifSpikeReset_fst] using (hinit i₀).1
  · calc
      ∑ j : Fin N, s j t_r = ∑ j : Fin N, (qifSpikeReset V_r i₀ V_pre s_pre).2 j :=
        Finset.sum_congr rfl fun j _ ↦ (hinit j).2
      _ = (∑ j : Fin N, s_pre j) + 1 := sum_qifSpikeReset_snd hN V_r i₀ V_pre s_pre
  · have hs_post_pos : ∀ j : Fin N, 0 < (qifSpikeReset V_r i₀ V_pre s_pre).2 j := fun j ↦ by
      rw [qifSpikeReset_snd]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      positivity [hs_pre j]
    exact fun t ht j ↦
      (isQIFNetworkSol_synaptic_nonneg hδ hsol fun k ↦ (hinit k).2).2 j (hs_post_pos j) t ht

/-! ## Non-Equilibrium Witnesses -/

private theorem exists_mem_Ioo_ne_of_hasDerivAt_ne_zero {f : ℝ → ℝ} {f' δ : ℝ}
    (hδ : 0 < δ) (hf : HasDerivAt f f' 0) (hf' : f' ≠ 0) :
    ∃ t ∈ Set.Ioo (-δ) δ, f t ≠ f 0 := by
  by_contra! hconst
  have h0 : HasDerivAt f 0 0 :=
    (hasDerivAt_const 0 (f 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hδ) hconst)
  exact hf' (hf.unique h0)

/-- **Non-equilibrium theta-neuron network witness**: there exist network parameters with `1 < N`
and a global solution `(θ, s)` on `Set.univ` whose angular and synaptic coordinates are both
non-constant. -/
theorem exists_nonEquilibrium_thetaNetworkSol :
    ∃ (N : ℕ) (J τ_s A ε : ℝ) (η : Fin N → ℝ) (θ s : Fin N → ℝ → ℝ),
      1 < N ∧
      IsThetaNetworkSol J τ_s A ε η θ s Set.univ ∧
      ∃ i : Fin N, (∃ t : ℝ, θ i t ≠ θ i 0) ∧ (∃ t : ℝ, s i t ≠ s i 0) := by
  let η : Fin 2 → ℝ := fun _ ↦ 0
  let θ₀ : Fin 2 → ℝ := fun _ ↦ 0
  let s₀ : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨θ, s, hinit, hsol, _⟩ :=
    existsUnique_isThetaNetworkSol_univ 15 1 1 1 η 0 θ₀ s₀
  have h0 := (isThetaNetworkSol_iff 15 1 1 1 η θ s Set.univ).mp hsol 0 trivial 0
  refine ⟨2, 15, 1, 1, 1, η, θ, s, by decide, hsol, 0, ?_, ?_⟩
  · have hdθ' : HasDerivAt (θ 0) 30 0 := by
      convert h0.1 using 1
      simp [η, θ₀, s₀, (hinit 0).1, (hinit 0).2, (hinit 1).2, Fin.sum_univ_two]
      norm_num
    obtain ⟨t, _, ht⟩ := exists_mem_Ioo_ne_of_hasDerivAt_ne_zero one_pos hdθ' (by norm_num)
    exact ⟨t, ht⟩
  · have hds' : HasDerivAt (s 0) (-1) 0 := by
      convert h0.2 using 1
      simp [s₀, (hinit 0).2]
    obtain ⟨t, _, ht⟩ := exists_mem_Ioo_ne_of_hasDerivAt_ne_zero one_pos hds' (by norm_num)
    exact ⟨t, ht⟩

/-- **Non-equilibrium QIF network witness**: there exist network parameters with `1 < N`, `δ > 0`,
and a local QIF solution `(V, s)` on `Set.Ioo (-δ) δ` whose membrane potential and synaptic
coordinates are both non-constant on `Set.Ioo (-δ) δ`. -/
theorem exists_nonEquilibrium_qifNetworkSol :
    ∃ (N : ℕ) (J τ_s A ε : ℝ) (η : Fin N → ℝ) (δ : ℝ) (V s : Fin N → ℝ → ℝ),
      1 < N ∧ 0 < δ ∧
      IsQIFNetworkSol J τ_s A ε η V s (Set.Ioo (-δ) δ) ∧
      ∃ i : Fin N,
        (∃ t ∈ Set.Ioo (-δ) δ, V i t ≠ V i 0) ∧
        (∃ t ∈ Set.Ioo (-δ) δ, s i t ≠ s i 0) := by
  let η : Fin 2 → ℝ := fun _ ↦ 0
  let V₀ : Fin 2 → ℝ := fun _ ↦ 0
  let s₀ : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨δ, hδ, V, s, hinit, hsol, _⟩ :=
    existsUnique_isQIFNetworkSol_local 15 1 1 1 η 0 V₀ s₀
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hsol' : IsQIFNetworkSol 15 1 1 1 η V s (Set.Ioo (-δ) δ) := by
    simpa only [zero_sub, zero_add] using hsol
  have h0 := (isQIFNetworkSol_iff 15 1 1 1 η V s (Set.Ioo (-δ) δ)).mp hsol' 0 hmem0 0
  have hdV' : HasDerivAt (V 0) 15 0 := by
    convert h0.1 using 1
    simp [η, V₀, s₀, (hinit 0).1, (hinit 0).2, (hinit 1).2, Fin.sum_univ_two]
    norm_num
  have hds' : HasDerivAt (s 0) (-1) 0 := by
    convert h0.2 using 1
    simp [s₀, (hinit 0).2]
  refine ⟨2, 15, 1, 1, 1, η, δ, V, s, by decide, hδ, hsol', 0,
    exists_mem_Ioo_ne_of_hasDerivAt_ne_zero hδ hdV' (by norm_num),
    exists_mem_Ioo_ne_of_hasDerivAt_ne_zero hδ hds' (by norm_num)⟩

/-! ## Local IVP Existence and Uniqueness for the Sparse QIF Network -/

private def sparseSynInput {N : ℕ} (M : ℕ) (J τ_s : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  (J / ((N : ℝ) * Real.sqrt M)) * ∑ j : Fin N, W i j * synapticDecay τ_s t₀ (s₀ j) t

private theorem continuous_sparseSynInput {N : ℕ} (M : ℕ) (J τ_s : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (t₀ : ℝ) (s₀ : Fin N → ℝ) (i : Fin N) :
    Continuous (sparseSynInput M J τ_s W t₀ s₀ i) := by
  unfold sparseSynInput synapticDecay
  fun_prop

private theorem eq_of_genTheta_qif_ivp_local {N : ℕ} (A ε : ℝ) (η : Fin N → ℝ)
    {synInput : Fin N → ℝ → ℝ} (hsyn : ∀ i, Continuous (synInput i))
    {t₀ δ : ℝ} (hδ : 0 < δ) {V₀ : Fin N → ℝ} {θ V V' : Fin N → ℝ → ℝ}
    (hθ_init : ∀ i, θ i t₀ = 2 * Real.arctan (V₀ i))
    (hV'_init : ∀ i, V' i t₀ = V₀ i)
    (htan : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V i t = Real.tan (θ i t / 2))
    (hθ_deriv : ∀ t : ℝ, ∀ i : Fin N,
      HasDerivAt (θ i) (genThetaRHS A ε η synInput i t (θ i t)) t)
    (hV'_deriv : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i : Fin N,
      HasDerivAt (V' i) ((V' i t) ^ 2 + genThetaDrive A ε η synInput i t) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ)) (i : Fin N) :
    V' i t = V i t := by
  have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).exists_bound_of_continuousOn
    (continuous_genThetaLip A ε η hsyn i).continuousOn
  let K := Real.toNNReal (max C 0)
  have hK : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      LipschitzOnWith K (genThetaRHS A ε η synInput i u) Set.univ := fun u hu ↦
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hLu : genThetaLip A ε η synInput i u ≤ (K : ℝ) := by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]
        have habs : |genThetaLip A ε η synInput i u| ≤ C := by
          simpa [Real.norm_eq_abs] using hC u (Set.Ioo_subset_Icc_self hu)
        exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
      exact (norm_genThetaRHS_sub_le A ε η synInput i u x y).trans
        (mul_le_mul_of_nonneg_right hLu (norm_nonneg _))
  let θ' : ℝ → ℝ := fun u ↦ 2 * Real.arctan (V' i u)
  have hθ'_deriv : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt θ' (genThetaRHS A ε η synInput i u (θ' u)) u := fun u hu ↦ by
    have hcomp : HasDerivAt θ'
        (2 * (1 / (1 + V' i u ^ 2) * ((V' i u) ^ 2 + genThetaDrive A ε η synInput i u))) u := by
      simpa [θ', Function.comp_def] using
        ((Real.hasDerivAt_arctan (V' i u)).comp u (hV'_deriv u hu i)).const_mul 2
    convert hcomp using 1
    simpa [θ', genThetaRHS] using
      (two_mul_inv_one_add_sq_eq_thetaRHS (V' i u) (genThetaDrive A ε η synInput i u)).symm
  rw [htan t ht i, ← ODE_solution_unique_of_mem_Ioo hK ht₀_mem
    (fun u hu ↦ ⟨hθ'_deriv u hu, trivial⟩) (fun u _ ↦ ⟨hθ_deriv u i, trivial⟩)
    (by simp [θ', hV'_init i, hθ_init i]) ht]
  simp [θ', Real.tan_arctan]

/-- **Unconditional `V_i = tan (θ_i / 2)` IVP correspondence for the sparse QIF network**: for
any parameters, connectivity matrix `W`, and initial data `(V₀, s₀)`, there exist `δ > 0`, a
global sparse theta-neuron solution `(θ, s)` on `Set.univ`, and a local sparse QIF network
solution `V` on `(t₀ - δ, t₀ + δ)` satisfying `V i t = Real.tan (θ i t / 2)`. -/
theorem exists_sparseQIFNetworkSol_eq_tan_half_theta {N : ℕ} (M : ℕ) (J τ_s A ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) (t₀ : ℝ) (V₀ s₀ : Fin N → ℝ) :
    ∃ δ > (0 : ℝ), ∃ θ V s : Fin N → ℝ → ℝ,
      (∀ i, V i t₀ = V₀ i ∧ s i t₀ = s₀ i) ∧
      (∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (θ i)
          (1 - Real.cos (θ i t) + (1 + Real.cos (θ i t)) *
            (slowForcing (A * Real.sqrt M) ε t + η i +
              (J / ((N : ℝ) * Real.sqrt M)) * ∑ j : Fin N, W i j * s j t)) t ∧
        HasDerivAt (s i) (-(s i t) / τ_s) t) ∧
      IsSparseQIFNetworkSol M J τ_s A ε W η V s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V i t = Real.tan (θ i t / 2) := by
  obtain ⟨δ, hδ, θ, V, _, hV_init, hθ_deriv, hV_deriv, _, htan⟩ :=
    exists_genTheta_qif_ivp_data (A * Real.sqrt M) ε η
      (continuous_sparseSynInput M J τ_s W t₀ s₀) t₀ V₀
  let s : Fin N → ℝ → ℝ := fun i ↦ synapticDecay τ_s t₀ (s₀ i)
  refine ⟨δ, hδ, θ, V, s, fun i ↦ ⟨hV_init i, synapticDecay_self τ_s t₀ (s₀ i)⟩,
    fun t i ↦ ⟨?_, hasDerivAt_synapticDecay τ_s t₀ (s₀ i) t⟩, ?_, htan⟩
  · simpa [genThetaRHS, genThetaDrive, sparseSynInput, s] using hθ_deriv t i
  · rw [isSparseQIFNetworkSol_iff]
    refine fun t ht i ↦ ⟨?_, hasDerivAt_synapticDecay τ_s t₀ (s₀ i) t⟩
    convert hV_deriv t ht i using 1; simp only [genThetaDrive, sparseSynInput, s]; ring

/-- **Local IVP existence and uniqueness for the sparse QIF network**: for any parameters,
connectivity matrix `W`, and initial data `(V₀, s₀)`, there exists `δ > 0` such that the sparse
QIF network ODE (`eq:SparseNetw`) admits a unique solution `(V, s)` on `(t₀ - δ, t₀ + δ)`. -/
theorem existsUnique_isSparseQIFNetworkSol_local {N : ℕ} (M : ℕ) (J τ_s A ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) (t₀ : ℝ) (V₀ s₀ : Fin N → ℝ) :
    ∃ δ > (0 : ℝ), ∃ V s : Fin N → ℝ → ℝ,
      (∀ i, V i t₀ = V₀ i ∧ s i t₀ = s₀ i) ∧
      IsSparseQIFNetworkSol M J τ_s A ε W η V s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ V' s' : Fin N → ℝ → ℝ,
        (∀ i, V' i t₀ = V₀ i ∧ s' i t₀ = s₀ i) →
        IsSparseQIFNetworkSol M J τ_s A ε W η V' s' (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ i, V' i t = V i t ∧ s' i t = s i t := by
  obtain ⟨δ, hδ, θ, V, hθ_init, hV_init, hθ_deriv, hV_deriv, _, htan⟩ :=
    exists_genTheta_qif_ivp_data (A * Real.sqrt M) ε η
      (continuous_sparseSynInput M J τ_s W t₀ s₀) t₀ V₀
  let s : Fin N → ℝ → ℝ := fun i ↦ synapticDecay τ_s t₀ (s₀ i)
  refine ⟨δ, hδ, V, s, fun i ↦ ⟨hV_init i, synapticDecay_self τ_s t₀ (s₀ i)⟩, ?_, ?_⟩
  · rw [isSparseQIFNetworkSol_iff]
    refine fun t ht i ↦ ⟨?_, hasDerivAt_synapticDecay τ_s t₀ (s₀ i) t⟩
    convert hV_deriv t ht i using 1; simp only [genThetaDrive, sparseSynInput, s]; ring
  · intro V' s' hinit' hsol' t ht i
    rw [isSparseQIFNetworkSol_iff] at hsol'
    have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have hs_eq : ∀ j : Fin N, ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ), s' j u = s j u := fun j u hu ↦
      eqOn_synapticDecay_of_hasDerivAt isPreconnected_Ioo ht₀_mem (hinit' j).2
        (fun v hv ↦ (hsol' v hv j).2) hu
    refine ⟨eq_of_genTheta_qif_ivp_local (A * Real.sqrt M) ε η
      (continuous_sparseSynInput M J τ_s W t₀ s₀) hδ hθ_init
      (fun j ↦ (hinit' j).1) htan hθ_deriv (fun u hu j ↦ ?_) ht i, hs_eq i t ht⟩
    convert (hsol' u hu j).1 using 1
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hs_eq k u hu]]
    simp only [genThetaDrive, sparseSynInput, s]; ring

/-- Non-degenerate witness (`N = 2`, `M = 1`) showing `IsBinarySparseAdjacency` is inhabited
with non-trivial binary connectivity and bounded integer row sums. -/
theorem exists_binarySparseAdjacency_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2 → ℝ),
      IsBinarySparseAdjacency 1 W k ∧ W 0 0 = 1 ∧ W 0 1 = 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0
  let k : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨W, k, (isBinarySparseAdjacency_iff 1 W k).mpr ⟨?_, ?_⟩, by simp [W], by simp [W]⟩
  · intro _ j
    fin_cases j <;> simp [W]
  · intro i
    have hk : sparseDegree 1 (k i) = 1 := by
      rw [sparseDegree_apply]
      split_ifs with h
      · exact Int.floor_one
      · exact absurd ⟨zero_le_one, by norm_num⟩ h
    rw [hk]
    simp [W]

/-- **Non-equilibrium sparse QIF network witness**: there exist network parameters with `1 < N`,
`0 < M`, a binary sparse connectivity matrix `W` satisfying `IsBinarySparseAdjacency M W k`,
`δ > 0`, and a local sparse QIF solution `(V, s)` on `Set.Ioo (-δ) δ` whose membrane potential and
synaptic coordinates are both non-constant on `Set.Ioo (-δ) δ`. -/
theorem exists_nonEquilibrium_sparseQIFNetworkSol :
    ∃ (N M : ℕ) (J τ_s A ε : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (k η : Fin N → ℝ)
      (δ : ℝ) (V s : Fin N → ℝ → ℝ),
      1 < N ∧ 0 < M ∧ 0 < δ ∧
      IsBinarySparseAdjacency M W k ∧
      IsSparseQIFNetworkSol M J τ_s A ε W η V s (Set.Ioo (-δ) δ) ∧
      ∃ i : Fin N,
        (∃ t ∈ Set.Ioo (-δ) δ, V i t ≠ V i 0) ∧
        (∃ t ∈ Set.Ioo (-δ) δ, s i t ≠ s i 0) := by
  obtain ⟨W, k, hW, hW00, hW01⟩ := exists_binarySparseAdjacency_witness
  obtain ⟨δ, hδ, V, s, hinit, hsol, _⟩ :=
    existsUnique_isSparseQIFNetworkSol_local (N := 2) 1 15 1 1 1 W (fun _ ↦ 0) 0 (fun _ ↦ 0)
      (fun _ ↦ 1)
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hsol' : IsSparseQIFNetworkSol 1 15 1 1 1 W (fun _ ↦ 0) V s (Set.Ioo (-δ) δ) := by
    simpa only [zero_sub, zero_add] using hsol
  have h0 := (isSparseQIFNetworkSol_iff 1 15 1 1 1 W (fun _ ↦ 0) V s
    (Set.Ioo (-δ) δ)).mp hsol' 0 hmem0 0
  have hdV' : HasDerivAt (V 0) (15 / 2) 0 := by
    convert h0.1 using 1
    simp [(hinit 0).1, (hinit 0).2, (hinit 1).2, Fin.sum_univ_two, hW00, hW01]
  have hds' : HasDerivAt (s 0) (-1) 0 := by
    convert h0.2 using 1; simp [(hinit 0).2]
  refine ⟨2, 1, 15, 1, 1, 1, W, k, fun _ ↦ 0, δ, V, s, by decide, one_pos, hδ, hW, hsol', 0,
    exists_mem_Ioo_ne_of_hasDerivAt_ne_zero hδ hdV' (by norm_num),
    exists_mem_Ioo_ne_of_hasDerivAt_ne_zero hδ hds' (by norm_num)⟩

end

end

end Papers.arxiv_2203_08634
