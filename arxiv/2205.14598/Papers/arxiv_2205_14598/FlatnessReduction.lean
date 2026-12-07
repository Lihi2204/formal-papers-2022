module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Joseph Baader, Philipp Althaus,
   André Bardow, Manuel Dahmen, "Demand Response for Flat Nonlinear MIMO Processes using Dynamic
   Ramping Constraints", arXiv:2205.14598, https://arxiv.org/abs/2205.14598, DOI:
   https://doi.org/10.1016/j.compchemeng.2023.108171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_14598.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat Nonlinear MIMO Processes, Operating-Strategy Reduction, and Joint Ramping Envelopes

Formalization of flat MIMO process properties, input-Jacobian injectivity, transformed integrator
chains, differential-independence Condition `(5c)` and rank obstructions, Faà di Bruno
operating-strategy order reduction, monotone/antitone row-bound inversion, and convex/concave joint
ramping envelopes for Baader et al. (`arXiv:2205.14598v3`), proved under standard Lean axioms.

## Main declarations

- **Flat MIMO processes & integrator chains**: `IsFlatMIMOProcessOn.isFlatBacktransformationOn`,
  `IsFlatMIMOProcessOn.forwardFlat_reconstructed`, `IsFlatMIMOProcessOn.fderiv_u_injective`,
  `IsFlatMIMOProcessOn.solves_ode_of_flatOutput`, `IsFlatMIMOProcessOn.flatOutput_diffIndependent`,
  `finrank_transformedStateSpace`, `transformedStateVec_solves_integratorChains`,
  `hasDerivAt_rampingStateVec`, `rampingStateVec_solves_integratorChain`,
  `flatOutputJet_no_diffRelation`, `differential_independence_rank_obstruction`.
- **Operating strategy & Faà di Bruno reduction**: `IsNominalStrategy.iteratedDeriv_comp_eq_zero`,
  `IsNominalStrategy.operatingStrategyStateJet_const`,
  `IsNominalStrategy.operatingStrategyJet_const`, `operatingStrategyJet_one`,
  `operatingStrategyJet_two`, `operatingStrategyStateJet_eq_integratorChainState`,
  `operatingStrategyJet_eq_jetVector`, `reducedStateMap_eq_flat`, `reducedInputMap_eq_flat`,
  `drcStateLower`, `drcStateUpper`, `drcTopBound`, `reducedTraj_solves_nonlinearMIMO_and_boxBounds`.
- **Row-bound inversion & joint envelopes**: `rowBound_inversion_mono`, `rowBound_inversion_anti`,
  `jointLowerEnvelope`, `jointUpperEnvelope`, `mem_jointEnvelope_iff`,
  `convexOn_jointLowerEnvelope`, `concaveOn_jointUpperEnvelope`, `convex_jointEnvelopeRegion`,
  `isConservativeBound_jointEnvelope`, `flatMIMO_nominalStrategy_reduction_example`.

## Source correspondence

- `ms.tex`: Section 3.1 (`ll. 286–356`, Eqs. `(4)`–`(8)`),
  Section 3.2.2 (`ll. 423–452`), and Section 3.2.3 (`ll. 453–513`, Eqs. `(9)`–`(10)`).
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set
open scoped Topology ContDiff

/-! ### Flat MIMO processes, input rank, integrator chains, and differential independence -/

section FlatMIMOProcesses

variable {n m α κ β ζ : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ}
  {φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ}
  {ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ}
  {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ}
  {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))}

/-- Extraction of `Dynamics.IsFlatBacktransformationOn` from `IsFlatMIMOProcessOn`. -/
theorem IsFlatMIMOProcessOn.isFlatBacktransformationOn
    (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D) : Dynamics.IsFlatBacktransformationOn β ζ f ψ₁ ψ₂ D :=
  (isFlatMIMOProcessOn_def f φ ψ₁ ψ₂ D ▸ hsys).1

/-- Forward-flatness consistency along smooth trajectories reconstructed from `(ξ, ρ)`. -/
theorem IsFlatMIMOProcessOn.forwardFlat_reconstructed
    (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D) {ξ : Fin m → ℝ → ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hξ : ∀ k, ContDiff ℝ (β + α : ℕ) (ξ k)) (hρ : ContDiff ℝ (max ζ κ + α : ℕ) ρ)
    (hD : ∀ t ∈ s, (fun k ↦ Dynamics.jetVector β (ξ k) t, Dynamics.jetVector ζ ρ t) ∈ D) :
    IsForwardFlatMapOn α κ φ
      (fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β (ξ k) t)
        (Dynamics.integratorChainState ζ ρ t))
      (fun t ↦ ψ₂ (fun k ↦ Dynamics.jetVector β (ξ k) t) (Dynamics.jetVector ζ ρ t)) ρ ξ s :=
  (isFlatMIMOProcessOn_def f φ ψ₁ ψ₂ D ▸ hsys).2.1 ξ ρ s hξ hρ hD

/-- Full input column rank `m` on `Fin m → ℝ` implies injectivity of input `fderiv`. -/
theorem IsFlatMIMOProcessOn.fderiv_u_injective (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D)
    {Y : Fin m → Fin (β + 1) → ℝ} {R : Fin (ζ + 1) → ℝ} (hYR : (Y, R) ∈ D) :
    Function.Injective
      (fderiv ℝ (fun u ↦ f (ψ₁ (fun k ↦ Fin.init (Y k)) (Fin.init R)) u (R 0)) (ψ₂ Y R)) := by
  let L := (fderiv ℝ (fun u ↦ f (ψ₁ (fun k ↦ Fin.init (Y k)) (Fin.init R)) u (R 0))
    (ψ₂ Y R)).toLinearMap
  have hrank : Module.finrank ℝ (LinearMap.range L) = m :=
    ((isFlatMIMOProcessOn_def f φ ψ₁ ψ₂ D ▸ hsys).2.2 Y R hYR).2
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrank, Module.finrank_fin_fun] at hrn
  have hinj : Function.Injective L :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact fun _ _ hv ↦ hinj hv

/-- Any `C^β` flat output `ξ` and `C^ζ` rate `ρ` staying in `D` reconstruct an ODE solution. -/
theorem IsFlatMIMOProcessOn.solves_ode_of_flatOutput
    (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D) {ξ : Fin m → ℝ → ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hξ : ∀ k, ∀ t ∈ s, ContDiffAt ℝ β (ξ k) t) (hρ : ∀ t ∈ s, ContDiffAt ℝ ζ ρ t)
    (hD : ∀ t ∈ s, (fun k ↦ Dynamics.jetVector β (ξ k) t, Dynamics.jetVector ζ ρ t) ∈ D) :
    Dynamics.IsControlledODESolOn f
      (fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β (ξ k) t)
        (Dynamics.integratorChainState ζ ρ t))
      (fun t ↦ ψ₂ (fun k ↦ Dynamics.jetVector β (ξ k) t) (Dynamics.jetVector ζ ρ t)) ρ s :=
  Dynamics.isControlledODESolOn_of_flatBacktransformation hsys.isFlatBacktransformationOn hξ hρ hD

private noncomputable def jetPoly (d : ℕ) (t₀ : ℝ) (w : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (w j / (j.1.factorial : ℝ)) * (t - t₀) ^ j.1
private lemma contDiff_jetPoly (d : ℕ) (t₀ : ℝ) (w : Fin (d + 1) → ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (jetPoly d t₀ w) :=
  ContDiff.sum fun (j : Fin (d + 1)) _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j.1)
private lemma jetVector_jetPoly (d : ℕ) (t₀ : ℝ) (w : Fin (d + 1) → ℝ) :
    Dynamics.jetVector d (jetPoly d t₀ w) t₀ = w := by
  ext i; rw [Dynamics.jetVector_apply, show jetPoly d t₀ w = ∑ j : Fin (d + 1),
    fun t ↦ (w j / (j.1.factorial : ℝ)) * (t - t₀) ^ j.1 by ext t; simp [jetPoly]]
  rw [iteratedDeriv_sum fun j _ ↦ (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).pow j.1)).contDiffAt]
  have hterm (j : Fin (d + 1)) :
      iteratedDeriv i.1 (fun t : ℝ ↦ (w j / (j.1.factorial : ℝ)) * (t - t₀) ^ j.1) t₀ =
        if j = i then w i else 0 := by
    rw [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_sub_const (n := i.1) (f := fun x : ℝ ↦ x ^ j.1) (s := t₀)) t₀,
      sub_self, iteratedDeriv_pow]
    split_ifs with hji
    · subst hji; simp [Nat.descFactorial_self, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]
  simp [hterm]

/-- **Condition `(5c)` flat-output differential independence (`ms.tex:315–322`)**: around any
interior jet point `(Y₀, R₀) ∈ interior D`, any map `μ` vanishing on all flat-output jets
`(fun k ↦ Dynamics.jetVector β (ξ k) t₀)` realized by local controlled ODE trajectories of `f`
vanishes on a neighborhood of `Y₀` (`μ =ᶠ[𝓝 Y₀] 0`) and has `fderiv ℝ μ Y₀ = 0`. -/
theorem IsFlatMIMOProcessOn.flatOutput_diffIndependent {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D)
    {Y₀ : Fin m → Fin (β + 1) → ℝ} {R₀ : Fin (ζ + 1) → ℝ} (hD₀ : (Y₀, R₀) ∈ interior D)
    (t₀ : ℝ) {μ : (Fin m → Fin (β + 1) → ℝ) → G}
    (hrel : ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (ρ : ℝ → ℝ) (ξ : Fin m → ℝ → ℝ) (s : Set ℝ),
      t₀ ∈ interior s → Dynamics.IsControlledODESolOn f x u ρ s →
      IsForwardFlatMapOn α κ φ x u ρ ξ s → μ (fun k ↦ Dynamics.jetVector β (ξ k) t₀) = 0) :
    μ =ᶠ[𝓝 Y₀] 0 ∧ fderiv ℝ μ Y₀ = 0 := by
  have hev : μ =ᶠ[𝓝 Y₀] (0 : (Fin m → Fin (β + 1) → ℝ) → G) := by
    have hU : (fun Y ↦ (Y, R₀)) ⁻¹' interior D ∈ 𝓝 Y₀ :=
      (isOpen_interior.preimage (continuous_id.prodMk continuous_const)).mem_nhds hD₀
    filter_upwards [hU] with Y hY
    let ξ : Fin m → ℝ → ℝ := fun k ↦ jetPoly β t₀ (Y k); let ρ : ℝ → ℝ := jetPoly ζ t₀ R₀
    let J : ℝ → (Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ) :=
      fun t ↦ (fun k ↦ Dynamics.jetVector β (ξ k) t, Dynamics.jetVector ζ ρ t)
    have hJ_cont : Continuous J := by
      rw [show J = fun t ↦ (fun k i ↦ iteratedDeriv i.1 (ξ k) t, fun j ↦ iteratedDeriv j.1 ρ t)
        by ext t <;> simp [J]]
      exact (continuous_pi fun (k : Fin m) ↦ continuous_pi fun (i : Fin (β + 1)) ↦
        (contDiff_jetPoly β t₀ (Y k) (k := (i.1 : ℕ))).continuous_iteratedDeriv i.1 le_rfl).prodMk
        (continuous_pi fun (j : Fin (ζ + 1)) ↦
          (contDiff_jetPoly ζ t₀ R₀ (k := (j.1 : ℕ))).continuous_iteratedDeriv j.1 le_rfl)
    have hs_open : IsOpen (J ⁻¹' interior D) := isOpen_interior.preimage hJ_cont
    have ht₀ : t₀ ∈ J ⁻¹' interior D := by
      simpa only [Set.mem_preimage, J, ξ, ρ, jetVector_jetPoly] using hY
    have hsub : ∀ t ∈ J ⁻¹' interior D, J t ∈ D := fun _ ht ↦ interior_subset ht
    have hode := hsys.solves_ode_of_flatOutput (ξ := ξ) (ρ := ρ) (s := J ⁻¹' interior D)
      (fun k _ _ ↦ (contDiff_jetPoly β t₀ (Y k)).contDiffAt)
      (fun _ _ ↦ (contDiff_jetPoly ζ t₀ R₀).contDiffAt) hsub
    have hff := hsys.forwardFlat_reconstructed (ξ := ξ) (ρ := ρ) (s := J ⁻¹' interior D)
      (fun k ↦ contDiff_jetPoly β t₀ (Y k)) (contDiff_jetPoly ζ t₀ R₀) hsub
    simpa only [Pi.zero_apply, ξ, jetVector_jetPoly] using
      hrel _ _ ρ ξ (J ⁻¹' interior D) (hs_open.interior_eq.symm ▸ ht₀) hode hff
  exact ⟨hev, by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : G)⟩
end FlatMIMOProcesses

private lemma hasDerivAt_iteratedDeriv_pt {k n : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ n g t) (hk : k < n) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k g) t := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt).comp t
      (hg.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hk))
  simpa only [← iteratedDeriv_succ] using hd.hasDerivAt

/-- Dimension of transformed MIMO state space `(k : Fin m) → Fin (β k) → ℝ` equals `∑ k, β k`. -/
theorem finrank_transformedStateSpace {m : ℕ} (β : Fin m → ℕ) :
    Module.finrank ℝ ((k : Fin m) → Fin (β k) → ℝ) = ∑ k : Fin m, β k := by
  simp [Module.finrank_pi_fintype]

/-- Smooth flat-output channels with `ξ k^{(β k)} = v t k` drive `m` decoupled integrator chains. -/
theorem transformedStateVec_solves_integratorChains {m : ℕ} {β : Fin m → ℕ}
    {ξ : Fin m → ℝ → ℝ} {v : ℝ → Fin m → ℝ} {s : Set ℝ}
    (hξ : ∀ k, ∀ t ∈ s, ContDiffAt ℝ (β k) (ξ k) t)
    (hv : ∀ k, ∀ t ∈ s, iteratedDeriv (β k) (ξ k) t = v t k) :
    (∀ k : Fin m, Dynamics.IsIntegratorChainTrajOn (β k)
      (fun t ↦ transformedStateVec β ξ t k) (fun t ↦ v t k) s) ∧
      Module.finrank ℝ ((k : Fin m) → Fin (β k) → ℝ) = ∑ k : Fin m, β k := by
  refine ⟨fun k ↦ ?_, finrank_transformedStateSpace β⟩
  rw [show (fun t ↦ transformedStateVec β ξ t k) = fun t ↦ Dynamics.mimoIntegratorState β ξ t k
    from funext fun t ↦ transformedStateVec_def β ξ t k]
  exact Dynamics.isIntegratorChainTrajOn_mimoIntegratorState hξ hv k

private lemma rampingStateDeriv_eq_if (d : ℕ) (ρ : ℝ → ℝ) (ν : ℝ) (t : ℝ) :
    rampingStateDeriv d ρ ν t = fun i : Fin (d + 1) ↦
      if h : i.1 + 1 < d + 1 then rampingStateVec (d + 1) ρ t ⟨i.1 + 1, h⟩ else ν := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i; rw [rampingStateDeriv_castSucc]
  split_ifs with h <;> [simp [Fin.val_castSucc]; simp [Fin.val_castSucc] at h]
/-- Pointwise derivative `HasDerivAt (rampingStateVec (d + 1) ρ) (rampingStateDeriv d ρ (ν t) t) t`
for any `C^{d+1}` production rate `ρ` with `ρ^{(d+1)}(t) = ν(t)`. -/
theorem hasDerivAt_rampingStateVec {d : ℕ} {ρ ν : ℝ → ℝ} {t : ℝ}
    (hρ : ContDiffAt ℝ (d + 1) ρ t) (hν : iteratedDeriv (d + 1) ρ t = ν t) :
    HasDerivAt (rampingStateVec (d + 1) ρ) (rampingStateDeriv d ρ (ν t) t) t := by
  rw [hasDerivAt_pi]; intro i; rw [rampingStateDeriv_eq_if]; dsimp only
  rw [show (fun τ ↦ rampingStateVec (d + 1) ρ τ i) = iteratedDeriv i.1 ρ
    from funext fun τ ↦ rampingStateVec_apply (d + 1) ρ τ i]
  have hhd := hasDerivAt_iteratedDeriv_pt hρ i.isLt
  split_ifs with hi
  · simpa only [rampingStateVec_apply] using hhd
  · rwa [show i.1 + 1 = d + 1 by omega, hν] at hhd
/-- On `s`, any `C^{d+1}` production rate `ρ` with `ρ^{(d+1)} = ν` generates both an order-`(d + 1)`
integrator-chain trajectory and time derivative `rampingStateDeriv d ρ (ν t) t`. -/
theorem rampingStateVec_solves_integratorChain {d : ℕ} {ρ ν : ℝ → ℝ} {s : Set ℝ}
    (hρ : ∀ t ∈ s, ContDiffAt ℝ (d + 1) ρ t) (hν : ∀ t ∈ s, iteratedDeriv (d + 1) ρ t = ν t) :
    Dynamics.IsIntegratorChainTrajOn (d + 1) (rampingStateVec (d + 1) ρ) ν s ∧
      ∀ t ∈ s, HasDerivAt (rampingStateVec (d + 1) ρ) (rampingStateDeriv d ρ (ν t) t) t := by
  refine ⟨?_, fun t ht ↦ hasDerivAt_rampingStateVec (hρ t ht) (hν t ht)⟩
  rw [show rampingStateVec (d + 1) ρ = Dynamics.integratorChainState (d + 1) ρ
    from funext fun t ↦ rampingStateVec_def (d + 1) ρ t]
  exact Dynamics.isIntegratorChainTrajOn_integratorChainState hρ hν
/-- No differentiable relation `μ(ξ, ..., ξ^{(β)}) = 0` on prolonged flat-output jet space has
nonzero Fréchet derivative at a jet point `p₀`. -/
theorem flatOutputJet_no_diffRelation {m β δ ζ : ℕ} (hβδ : β ≤ δ)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : (Fin m → Fin (β + 1) → ℝ) → G}
    (p₀ : (Fin m → Fin (δ + 1) → ℝ) × (Fin (ζ + 1) → ℝ))
    (hrel : (μ ∘ fun p k ↦ Dynamics.jetTrunc hβδ (p.1 k)) =ᶠ[𝓝 p₀] (fun _ ↦ (0 : G)))
    (hμ : DifferentiableAt ℝ μ (fun k ↦ Dynamics.jetTrunc hβδ (p₀.1 k))) :
    fderiv ℝ μ (fun k ↦ Dynamics.jetTrunc hβδ (p₀.1 k)) = 0 := by
  let Φ : (Fin m → Fin (δ + 1) → ℝ) × (Fin (ζ + 1) → ℝ) → Fin m → Fin (β + 1) → ℝ :=
    fun p k ↦ Dynamics.jetTrunc hβδ (p.1 k)
  let L : ((Fin m → Fin (δ + 1) → ℝ) × (Fin (ζ + 1) → ℝ)) →L[ℝ] (Fin m → Fin (β + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hβδ)⟩).comp
      ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ _ _))
  have hΦ : Φ = L := by ext p k i; simp [Φ, L, Dynamics.jetTrunc_apply]
  have hΦ_diff : DifferentiableAt ℝ Φ p₀ := by rw [hΦ]; exact L.differentiableAt
  have hsurj : Function.Surjective (fderiv ℝ Φ p₀) := by
    rw [hΦ, L.fderiv]; intro y
    refine ⟨(fun k i ↦ if h : i.1 < β + 1 then y k ⟨i.1, h⟩ else 0, 0), ?_⟩
    ext k i; dsimp [L]; split_ifs with h <;> [rfl; exact absurd i.isLt h]
  by_contra hne; exact Dynamics.not_fderiv_surjective_of_relation_ne_zero hrel hΦ_diff hμ hne hsurj
/-- Prolonged jet-dimension rank obstruction: if `Φ` locally factors through `K` of dimension at
most `m * (β + s + 1) - (β + s + 1 - k)` (`0 < m`, `(m - 1) * β + k ≤ s`), then `fderiv ℝ Φ z₀` is
nonsurjective and `Φ` has no differentiable local right-inverse. -/
theorem differential_independence_rank_obstruction
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [Module.Finite ℝ K]
    {m β k s : ℕ} (hm : 0 < m) (hord : (m - 1) * β + k ≤ s)
    {Φ : E → (Fin m → Fin (s + 1) → ℝ)} {h : E → K} {g : K → (Fin m → Fin (s + 1) → ℝ)} {z₀ : E}
    (hfac : Φ =ᶠ[𝓝 z₀] g ∘ h) (hh : DifferentiableAt ℝ h z₀) (hg : DifferentiableAt ℝ g (h z₀))
    (hK : Module.finrank ℝ K ≤ m * (β + s + 1) - (β + s + 1 - k)) :
    ¬ Function.Surjective (fderiv ℝ Φ z₀) ∧ ∀ Ψ : (Fin m → Fin (s + 1) → ℝ) → E,
      Ψ (Φ z₀) = z₀ → DifferentiableAt ℝ Ψ (Φ z₀) → ¬ (Φ ∘ Ψ =ᶠ[𝓝 (Φ z₀)] id) := by
  have hnsurj := Dynamics.not_fderiv_surjective_jet_of_order_bound hm hord hfac hh hg hK
  refine ⟨hnsurj, fun Ψ hΨ₀ hΨ hrinv ↦ hnsurj ?_⟩
  have hΦ_diff : DifferentiableAt ℝ Φ z₀ := (hg.comp z₀ hh).congr_of_eventuallyEq hfac
  have hf := fderiv_comp (Φ z₀) (hΨ₀ ▸ hΦ_diff) hΨ; rw [hΨ₀] at hf
  have hcomp : (fderiv ℝ Φ z₀).comp (fderiv ℝ Ψ (Φ z₀)) =
      ContinuousLinearMap.id ℝ (Fin m → Fin (s + 1) → ℝ) := by rw [← hf, hrinv.fderiv_eq, fderiv_id]
  exact fun w ↦ ⟨fderiv ℝ Ψ (Φ z₀) w, by simpa using DFunLike.congr_fun hcomp w⟩
/-! ### Operating strategy `ξ = π(ρ)` and Faà di Bruno order reduction -/
/-- Constant nominal channels `k.1 < l` have vanishing `i`-th time derivatives for `1 ≤ i`. -/
theorem IsNominalStrategy.iteratedDeriv_comp_eq_zero {m l d : ℕ}
    {ξNom : Fin m → ℝ} {π : Fin m → ℝ → ℝ} (hπ : IsNominalStrategy l d ξNom π)
    {k : Fin m} (hk : k.1 < l) {i : ℕ} (hi : 1 ≤ i) (ρ : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv i ((π k) ∘ ρ) t = 0 := by
  have hconst : (π k) ∘ ρ = fun _ ↦ ξNom k := by
    ext τ; simp [(isNominalStrategy_iff.mp hπ).2.1 k hk]
  rw [hconst, iteratedDeriv_const]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)
private lemma faaDiBrunoJet_const_eq_zero {i : ℕ} (hi : i ≠ 0) (c₀ x : ℝ) (r : Fin (i + 1) → ℝ) :
    Dynamics.faaDiBrunoJet i (Dynamics.jetVector i (fun _ ↦ c₀) x) r = 0 := by
  rw [Dynamics.faaDiBrunoJet_def]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  obtain ⟨m₀, -⟩ := c.cover ⟨0, Nat.pos_of_ne_zero hi⟩
  have hc_pos : 0 < c.length := Nat.lt_of_le_of_lt (Nat.zero_le m₀.1) m₀.isLt
  have hp0 : Dynamics.jetVector i (fun _ : ℝ ↦ c₀) x ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ =
      0 := by simp [Dynamics.jetVector_apply, iteratedDeriv_const, hc_pos.ne']
  rw [hp0, zero_mul]

/-- On constant channels `k.1 < l`, `operatingStrategyStateJet` is `ξNom k` at `0` and `0` above. -/
theorem IsNominalStrategy.operatingStrategyStateJet_const {m l d β ζ : ℕ}
    {ξNom : Fin m → ℝ} {π : Fin m → ℝ → ℝ} (hπ : IsNominalStrategy l d ξNom π)
    {k : Fin m} (hk : k.1 < l) (φ : Fin (max β ζ) → ℝ) (i : Fin β) :
    operatingStrategyStateJet β ζ π φ k i = if i.1 = 0 then ξNom k else 0 := by
  rw [operatingStrategyStateJet_apply, (isNominalStrategy_iff.mp hπ).2.1 k hk]
  split_ifs with hi
  · obtain ⟨_, _⟩ := i; dsimp only at hi; subst hi
    rw [Dynamics.faaDiBrunoJet_zero, Dynamics.jetVector_zero_apply]
  · exact faaDiBrunoJet_const_eq_zero hi (ξNom k) _ _

/-- On constant channels `k.1 < l`, `operatingStrategyJet` is `ξNom k` at `0` and `0` above. -/
theorem IsNominalStrategy.operatingStrategyJet_const {m l d γ δ : ℕ} (hγδ : γ ≤ δ)
    {ξNom : Fin m → ℝ} {π : Fin m → ℝ → ℝ} (hπ : IsNominalStrategy l d ξNom π)
    {k : Fin m} (hk : k.1 < l) (r : Fin (δ + 1) → ℝ) (i : Fin (γ + 1)) :
    operatingStrategyJet γ δ hγδ π r k i = if i.1 = 0 then ξNom k else 0 := by
  rw [operatingStrategyJet_apply, (isNominalStrategy_iff.mp hπ).2.1 k hk]
  split_ifs with hi
  · obtain rfl : i = 0 := Fin.ext hi
    change Dynamics.faaDiBrunoJet 0 (Dynamics.jetVector 0 (fun _ ↦ ξNom k) (r 0))
      (Dynamics.jetTrunc (Nat.zero_le δ) r) = ξNom k
    rw [Dynamics.faaDiBrunoJet_zero, Dynamics.jetVector_zero_apply]
  · exact faaDiBrunoJet_const_eq_zero hi (ξNom k) _ _

/-- First-order Faà di Bruno total differential: `Y_k^{(1)} = π_k'(r_0) r_1`. -/
theorem operatingStrategyJet_one {m γ δ : ℕ} (hγ : 1 ≤ γ) (hγδ : γ ≤ δ)
    (π : Fin m → ℝ → ℝ) (r : Fin (δ + 1) → ℝ) (k : Fin m) :
    operatingStrategyJet γ δ hγδ π r k ⟨1, Nat.lt_succ_of_le hγ⟩ =
      deriv (π k) (r 0) * r ⟨1, Nat.lt_succ_of_le (le_trans hγ hγδ)⟩ := by
  simp only [operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_one, Dynamics.jetVector_apply,
    Dynamics.jetTrunc_apply, Fin.val_one, iteratedDeriv_one]

/-- Second-order Faà di Bruno total differential: `Y_k^{(2)} = π_k''(r_0) r_1^2 + π_k'(r_0) r_2`. -/
theorem operatingStrategyJet_two {m γ δ : ℕ} (hγ : 2 ≤ γ) (hγδ : γ ≤ δ)
    (π : Fin m → ℝ → ℝ) (r : Fin (δ + 1) → ℝ) (k : Fin m) :
    operatingStrategyJet γ δ hγδ π r k ⟨2, Nat.lt_succ_of_le hγ⟩ =
      iteratedDeriv 2 (π k) (r 0) * r ⟨1, Nat.lt_succ_of_le (le_trans (by omega) hγδ)⟩ ^ 2 +
        deriv (π k) (r 0) * r ⟨2, Nat.lt_succ_of_le (le_trans hγ hγδ)⟩ := by
  simp only [operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_two, Dynamics.jetVector_apply,
    Dynamics.jetTrunc_apply, Fin.val_one, Fin.val_two, iteratedDeriv_one]

private lemma snoc_rampingStateVec_eq_jetVector {δ : ℕ} {ρ : ℝ → ℝ} {ν₀ : ℝ} {t : ℝ}
    (hν : iteratedDeriv δ ρ t = ν₀) :
    Fin.snoc (rampingStateVec δ ρ t) ν₀ = Dynamics.jetVector δ ρ t := by
  ext j; refine Fin.lastCases (by rw [Fin.snoc_last]; simp [hν])
    (fun _ ↦ by simp [Fin.val_castSucc]) j

/-- `operatingStrategyStateJet` on `rampingStateVec (max β ζ) ρ t` equals `integratorChainState`. -/
theorem operatingStrategyStateJet_eq_integratorChainState {m β ζ : ℕ} {π : Fin m → ℝ → ℝ}
    {ρ : ℝ → ℝ} {t : ℝ} {k : Fin m} (hπ : ContDiffAt ℝ β (π k) (ρ t)) (hρ : ContDiffAt ℝ β ρ t) :
    operatingStrategyStateJet β ζ π (rampingStateVec (max β ζ) ρ t) k =
      Dynamics.integratorChainState β ((π k) ∘ ρ) t := by
  ext i; rw [operatingStrategyStateJet_apply, Dynamics.integratorChainState_apply]
  have h0_eq : rampingStateVec (max β ζ) ρ t
      ⟨0, lt_of_le_of_lt (Nat.zero_le i.1) (lt_of_lt_of_le i.2 (le_max_left β ζ))⟩ = ρ t := by simp
  have hr_eq : (fun j : Fin (i.1 + 1) ↦ rampingStateVec (max β ζ) ρ t
      ⟨j.1, lt_of_lt_of_le j.2 (lt_of_lt_of_le i.2 (le_max_left β ζ))⟩) =
      Dynamics.jetVector i.1 ρ t := by ext j; simp
  rw [h0_eq, hr_eq, ← Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet
    (hπ.of_le (Nat.cast_le.mpr i.2.le)) (hρ.of_le (Nat.cast_le.mpr i.2.le))]

/-- When `ρ^{(max β ζ)} t = ν t`, `operatingStrategyJet` recovers `jetVector β ((π k) ∘ ρ) t`. -/
theorem operatingStrategyJet_eq_jetVector {m β ζ : ℕ} {π : Fin m → ℝ → ℝ} {ρ ν : ℝ → ℝ} {t : ℝ}
    {k : Fin m} (hπ : ContDiffAt ℝ β (π k) (ρ t)) (hρ : ContDiffAt ℝ β ρ t)
    (hν : iteratedDeriv (max β ζ) ρ t = ν t) :
    operatingStrategyJet β (max β ζ) (le_max_left β ζ) π
        (Fin.snoc (rampingStateVec (max β ζ) ρ t) (ν t)) k =
      Dynamics.jetVector β ((π k) ∘ ρ) t := by
  rw [snoc_rampingStateVec_eq_jetVector hν]; ext i
  simp only [operatingStrategyJet_apply, Dynamics.jetVector_apply, Fin.val_zero, iteratedDeriv_zero]
  have htr : Dynamics.jetTrunc (Nat.le_trans (Nat.le_of_lt_succ i.2) (le_max_left β ζ))
      (Dynamics.jetVector (max β ζ) ρ t) = Dynamics.jetVector i.1 ρ t := by ext j; simp
  rw [htr, ← Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet
    (hπ.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)))
    (hρ.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)))]

/-- `reducedStateMap` on `rampingStateVec (max β ζ) ρ t` equals `ψ₁` along `ξ_k = π_k ∘ ρ`. -/
theorem reducedStateMap_eq_flat {n m β ζ : ℕ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ} {π : Fin m → ℝ → ℝ} {ρ : ℝ → ℝ} {t : ℝ}
    (hπ : ∀ k, ContDiffAt ℝ β (π k) (ρ t)) (hρ : ContDiffAt ℝ β ρ t) :
    reducedStateMap β ζ ψ₁ π (rampingStateVec (max β ζ) ρ t) =
      ψ₁ (fun k ↦ Dynamics.integratorChainState β ((π k) ∘ ρ) t)
        (Dynamics.integratorChainState ζ ρ t) := by
  rw [reducedStateMap_def]
  have hY : operatingStrategyStateJet β ζ π (rampingStateVec (max β ζ) ρ t) =
      fun k ↦ Dynamics.integratorChainState β ((π k) ∘ ρ) t :=
    funext fun k ↦ operatingStrategyStateJet_eq_integratorChainState (hπ k) hρ
  have hR : (fun j : Fin ζ ↦ rampingStateVec (max β ζ) ρ t
      ⟨j.1, lt_of_lt_of_le j.2 (le_max_right β ζ)⟩) = Dynamics.integratorChainState ζ ρ t := by
    ext j; simp
  rw [hY, hR]

/-- `reducedInputMap` with `ρ^{(max β ζ)} t = ν t` equals `ψ₂` along `ξ_k = π_k ∘ ρ`. -/
theorem reducedInputMap_eq_flat {m β ζ : ℕ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ} {π : Fin m → ℝ → ℝ}
    {ρ ν : ℝ → ℝ} {t : ℝ} (hπ : ∀ k, ContDiffAt ℝ β (π k) (ρ t)) (hρ : ContDiffAt ℝ β ρ t)
    (hν : iteratedDeriv (max β ζ) ρ t = ν t) :
    reducedInputMap β ζ ψ₂ π (rampingStateVec (max β ζ) ρ t) (ν t) =
      ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t) (Dynamics.jetVector ζ ρ t) := by
  rw [reducedInputMap_def]
  have hY : operatingStrategyJet β (max β ζ) (le_max_left β ζ) π
      (Fin.snoc (rampingStateVec (max β ζ) ρ t) (ν t)) =
      fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t :=
    funext fun k ↦ operatingStrategyJet_eq_jetVector (hπ k) hρ hν
  have hR : Dynamics.jetTrunc (le_max_right β ζ)
      (Fin.snoc (rampingStateVec (max β ζ) ρ t) (ν t)) = Dynamics.jetVector ζ ρ t := by
    rw [snoc_rampingStateVec_eq_jetVector hν]; ext j; simp
  rw [hY, hR]

/-- State-space lower bound `Fin δ → (Fin δ → ℝ) → ℝ` induced by `ρMin` and `rampMin`. -/
def drcStateLower (δ : ℕ) (ρMin : ℝ)
    (rampMin : (k : Fin δ) → (Fin (k.1 + 1) → ℝ) → ℝ) (γ : Fin δ) (φ : Fin δ → ℝ) : ℝ :=
  if h0 : γ.1 = 0 then ρMin
  else rampMin ⟨γ.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h0) γ.2.le⟩ (fun j ↦ φ ⟨j.1, by omega⟩)
@[simp, grind =] theorem drcStateLower_apply (δ : ℕ) (ρMin : ℝ)
    (rampMin : (k : Fin δ) → (Fin (k.1 + 1) → ℝ) → ℝ) (γ : Fin δ) (φ : Fin δ → ℝ) :
    drcStateLower δ ρMin rampMin γ φ = if h0 : γ.1 = 0 then ρMin
      else rampMin ⟨γ.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h0) γ.2.le⟩
        (fun j ↦ φ ⟨j.1, by omega⟩) := by rfl
/-- State-space upper bound `Fin δ → (Fin δ → ℝ) → ℝ` induced by `ρMax` and `rampMax`. -/
def drcStateUpper (δ : ℕ) (ρMax : ℝ)
    (rampMax : (k : Fin δ) → (Fin (k.1 + 1) → ℝ) → ℝ) (γ : Fin δ) (φ : Fin δ → ℝ) : ℝ :=
  if h0 : γ.1 = 0 then ρMax
  else rampMax ⟨γ.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h0) γ.2.le⟩ (fun j ↦ φ ⟨j.1, by omega⟩)
@[simp, grind =] theorem drcStateUpper_apply (δ : ℕ) (ρMax : ℝ)
    (rampMax : (k : Fin δ) → (Fin (k.1 + 1) → ℝ) → ℝ) (γ : Fin δ) (φ : Fin δ → ℝ) :
    drcStateUpper δ ρMax rampMax γ φ = if h0 : γ.1 = 0 then ρMax
      else rampMax ⟨γ.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h0) γ.2.le⟩
        (fun j ↦ φ ⟨j.1, by omega⟩) := by rfl
/-- Extraction of the highest-order ramping bound `(Fin δ → ℝ) → ℝ` (`k = δ - 1`) for `1 ≤ δ`. -/
def drcTopBound {δ : ℕ} (hδ : 1 ≤ δ)
    (rampBound : (k : Fin δ) → (Fin (k.1 + 1) → ℝ) → ℝ) (φ : Fin δ → ℝ) : ℝ :=
  rampBound ⟨δ - 1, Nat.sub_lt hδ zero_lt_one⟩ (fun j ↦ φ ⟨j.1, by omega⟩)
@[simp, grind =] theorem drcTopBound_apply {δ : ℕ} (hδ : 1 ≤ δ)
    (rampBound : (k : Fin δ) → (Fin (k.1 + 1) → ℝ) → ℝ) (φ : Fin δ → ℝ) :
    drcTopBound hδ rampBound φ =
      rampBound ⟨δ - 1, Nat.sub_lt hδ zero_lt_one⟩ (fun j ↦ φ ⟨j.1, by omega⟩) := by rfl

/-- **Operating-strategy order-reduction soundness**: conservative ramping bounds on `(ρ, ν)` lift
via `reducedStateMap` and `reducedInputMap` to an exact ODE solution satisfying forward flatness,
nominal channel specifications `ξ_k = ξNom k` (`k < l`), and state/input box bounds on `T`. -/
theorem reducedTraj_solves_nonlinearMIMO_and_boxBounds {n m l α κ β ζ : ℕ} (hδ : 1 ≤ max β ζ)
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))}
    (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D)
    {ξNom : Fin m → ℝ} {π : Fin m → ℝ → ℝ} (hπ : IsNominalStrategy l (max β ζ + α) ξNom π)
    {ρMin ρMax : ℝ} {rampMin rampMax : (k : Fin (max β ζ)) → (Fin (k.1 + 1) → ℝ) → ℝ}
    {νLo νHi : (Fin (max β ζ) → ℝ) → ℝ} {xMin xMax : Fin n → ℝ} {uMin uMax : Fin m → ℝ}
    {ρ ν : ℝ → ℝ} {T : Set ℝ} (hρ : ContDiff ℝ (max (max β ζ) κ + α : ℕ) ρ)
    (hD : ∀ t ∈ T, (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t, Dynamics.jetVector ζ ρ t) ∈ D)
    (hcons : IsConservativeBound (drcTopBound hδ rampMin) (drcTopBound hδ rampMax) νLo νHi
      (drcFeasibleStateSet (max β ζ) (drcStateLower (max β ζ) ρMin rampMin)
        (drcStateUpper (max β ζ) ρMax rampMax)))
    (hx_box : ∀ φ₀ ∈ drcFeasibleStateSet (max β ζ) (drcStateLower (max β ζ) ρMin rampMin)
        (drcStateUpper (max β ζ) ρMax rampMax),
      ∀ i : Fin n, reducedStateMap β ζ ψ₁ π φ₀ i ∈ Set.Icc (xMin i) (xMax i))
    (hu_box : ∀ φ₀ ∈ drcFeasibleStateSet (max β ζ) (drcStateLower (max β ζ) ρMin rampMin)
        (drcStateUpper (max β ζ) ρMax rampMax), ∀ ν₀ ∈ Set.Icc (νLo φ₀) (νHi φ₀),
      ∀ j : Fin m, reducedInputMap β ζ ψ₂ π φ₀ ν₀ j ∈ Set.Icc (uMin j) (uMax j))
    (hdrc : IsDynamicRamping (max β ζ) rampMin rampMax ρ ν T)
    (hρ_box : ∀ t ∈ T, ρ t ∈ Set.Icc ρMin ρMax) (hν_nhds : iteratedDeriv (max β ζ) ρ =ᶠ[𝓝ˢ T] ν) :
    let x := fun t ↦ reducedStateMap β ζ ψ₁ π (rampingStateVec (max β ζ) ρ t)
    let u := fun t ↦ reducedInputMap β ζ ψ₂ π (rampingStateVec (max β ζ) ρ t) (ν t)
    Dynamics.IsControlledODESolOn f x u ρ T ∧
      IsForwardFlatMapOn α κ φ x u ρ (fun k ↦ (π k) ∘ ρ) T ∧
      (∀ k : Fin m, k.1 < l → ∀ t ∈ T, ((π k) ∘ ρ) t = ξNom k) ∧
      Dynamics.IsBoxConstrainedOn xMin xMax x T ∧ Dynamics.IsBoxConstrainedOn uMin uMax u T := by
  intro x u
  let δ := max β ζ
  let S := drcFeasibleStateSet δ (drcStateLower δ ρMin rampMin) (drcStateUpper δ ρMax rampMax)
  have hπ_cd := (isNominalStrategy_iff.mp hπ).2.2
  have hρ_δa := hρ.of_le (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left δ κ) α))
  have hρ_β := hρ_δa.of_le (Nat.cast_le.mpr (le_trans (le_max_left β ζ) (Nat.le_add_right δ α)))
  have hρ_ζ := hρ_δa.of_le (Nat.cast_le.mpr (le_trans (le_max_right β ζ) (Nat.le_add_right δ α)))
  have hπ_β : ∀ k, ContDiff ℝ (β : ℕ) (π k) := fun k ↦
    (hπ_cd k).of_le (Nat.cast_le.mpr (le_trans (le_max_left β ζ) (Nat.le_add_right δ α)))
  have hξ_βa : ∀ k, ContDiff ℝ (β + α : ℕ) ((π k) ∘ ρ) := fun k ↦
    ((hπ_cd k).comp hρ_δa).of_le (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left β ζ) α))
  have hρ_ζκa :=
    hρ.of_le (Nat.cast_le.mpr (Nat.add_le_add_right (max_le_max (le_max_right β ζ) le_rfl) α))
  have hx_eq : x = fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β ((π k) ∘ ρ) t)
      (Dynamics.integratorChainState ζ ρ t) :=
    funext fun t ↦ reducedStateMap_eq_flat (fun k ↦ (hπ_β k).contDiffAt) hρ_β.contDiffAt
  have hu_pt : ∀ t, iteratedDeriv δ ρ t = ν t →
      u t = ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t) (Dynamics.jetVector ζ ρ t) :=
    fun t hνt ↦ reducedInputMap_eq_flat (fun k ↦ (hπ_β k).contDiffAt) hρ_β.contDiffAt hνt
  have hφ_S : ∀ t ∈ T, rampingStateVec δ ρ t ∈ S := fun t ht ↦ by
    rw [mem_drcFeasibleStateSet_iff]; intro γ
    simp only [drcStateLower_apply, drcStateUpper_apply]; split_ifs with h0
    · simpa [rampingStateVec_apply, h0] using hρ_box t ht
    · have hk := ((isDynamicRamping_iff.mp hdrc) t ht).2.2
        ⟨γ.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h0) γ.2.le⟩
      have heq_arg : (fun j : Fin ((γ.1 - 1) + 1) ↦ rampingStateVec δ ρ t ⟨j.1, by omega⟩) =
          Dynamics.integratorChainState ((γ.1 - 1) + 1) ρ t := by ext j; simp
      rw [heq_arg]; simpa only [rampingStateVec_apply, show (γ.1 - 1) + 1 = γ.1 by omega] using hk
  have hν_true : ∀ t ∈ T, ν t ∈
      Set.Icc (νLo (rampingStateVec δ ρ t)) (νHi (rampingStateVec δ ρ t)) := fun t ht ↦ by
    obtain ⟨-, hνt, hramp⟩ := (isDynamicRamping_iff.mp hdrc) t ht
    let k_top : Fin δ := ⟨δ - 1, Nat.sub_lt hδ zero_lt_one⟩
    have hk := hramp k_top
    have hν_c : ν t ∈ Set.Icc (drcTopBound hδ rampMin (rampingStateVec δ ρ t))
        (drcTopBound hδ rampMax (rampingStateVec δ ρ t)) := by
      have heq_arg : (fun j : Fin ((δ - 1) + 1) ↦ rampingStateVec δ ρ t ⟨j.1, by omega⟩) =
          Dynamics.integratorChainState ((δ - 1) + 1) ρ t := by ext j; simp
      rw [drcTopBound_apply, drcTopBound_apply, heq_arg]
      rwa [show iteratedDeriv (k_top.1 + 1) ρ t = ν t by
        dsimp only [k_top, δ]; rw [Nat.sub_add_cancel hδ]; exact hνt] at hk
    exact hcons.subset_Icc (hφ_S t ht) hν_c
  have hode_flat := hsys.solves_ode_of_flatOutput (ξ := fun k ↦ (π k) ∘ ρ)
    (fun k _ _ ↦ ((hπ_β k).comp hρ_β).contDiffAt) (fun _ _ ↦ hρ_ζ.contDiffAt) hD
  have hode : Dynamics.IsControlledODESolOn f x u ρ T :=
    Dynamics.isControlledODESolOn_iff.mpr fun t ht ↦ by
      have h := Dynamics.isControlledODESolOn_iff.mp hode_flat t ht
      rwa [← congrFun hx_eq t, ← hx_eq, ← hu_pt t ((isDynamicRamping_iff.mp hdrc t ht).2.1)] at h
  have hff_flat := hsys.forwardFlat_reconstructed hξ_βa hρ_ζκa hD
  have hff : IsForwardFlatMapOn α κ φ x u ρ (fun k ↦ (π k) ∘ ρ) T := by
    rw [isForwardFlatMapOn_iff] at hff_flat ⊢; intro t ht k
    have h := hff_flat t ht k; rw [← congrFun hx_eq t] at h
    have hu_nhds : u =ᶠ[𝓝 t] fun τ ↦
        ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) τ) (Dynamics.jetVector ζ ρ τ) := by
      filter_upwards [hν_nhds.filter_mono (nhds_le_nhdsSet ht)] with τ hτ using hu_pt τ hτ
    have hjet_u : (fun j ↦ Dynamics.jetVector α (fun τ ↦ u τ j) t) = fun j ↦ Dynamics.jetVector α
        (fun τ ↦ ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) τ) (Dynamics.jetVector ζ ρ τ) j) t :=
      by ext j i; rw [Dynamics.jetVector_apply, Dynamics.jetVector_apply]
         exact (hu_nhds.fun_comp (fun w ↦ w j)).iteratedDeriv_eq i.1
    rwa [← hjet_u] at h
  exact ⟨hode, hff, fun k hk _ _ ↦ by simp [(isNominalStrategy_iff.mp hπ).2.1 k hk],
    Dynamics.isBoxConstrainedOn_iff.mpr fun t ht i ↦ hx_box _ (hφ_S t ht) i,
    Dynamics.isBoxConstrainedOn_iff.mpr fun t ht j ↦ hu_box _ (hφ_S t ht) (ν t) (hν_true t ht) j⟩

/-! ### Row-bound inversion, convex/concave joint envelopes, and nonlinear MIMO instantiation -/

/-- **Monotone row-bound inversion**: if `v ↦ ψRow z v k` is strictly monotone on `s` and inverted
at `lo k, hi k` by `θ z`, then `ψRow z w k ∈ [lo k, hi k] ↔ w ∈ [θ z (lo k), θ z (hi k)]`. -/
theorem rowBound_inversion_mono {γ d : ℕ}
    (ψRow : (Fin γ → ℝ) → ℝ → Fin d → ℝ) (θ : (Fin γ → ℝ) → ℝ → ℝ)
    {z : Fin γ → ℝ} {s : Set ℝ} {lo hi : Fin d → ℝ} {k : Fin d} {w : ℝ}
    (hg : StrictMonoOn (fun v ↦ ψRow z v k) s) (hw : w ∈ s)
    (hlo : θ z (lo k) ∈ s) (hhi : θ z (hi k) ∈ s)
    (hglo : ψRow z (θ z (lo k)) k = lo k) (hghi : ψRow z (θ z (hi k)) k = hi k) :
    ψRow z w k ∈ Set.Icc (lo k) (hi k) ↔ w ∈ Set.Icc (θ z (lo k)) (θ z (hi k)) := by
  have h1 : ψRow z (θ z (lo k)) k ≤ ψRow z w k ↔ θ z (lo k) ≤ w :=
    ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge h (hg hw hlo hlt),
      fun h ↦ h.eq_or_lt.elim (fun e ↦ by rw [e]) fun hlt ↦ (hg hlo hw hlt).le⟩
  have h2 : ψRow z w k ≤ ψRow z (θ z (hi k)) k ↔ w ≤ θ z (hi k) :=
    ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge h (hg hhi hw hlt),
      fun h ↦ h.eq_or_lt.elim (fun e ↦ by rw [e]) fun hlt ↦ (hg hw hhi hlt).le⟩
  rw [hglo] at h1; rw [hghi] at h2; exact and_congr h1 h2

/-- **Antitone row-bound inversion**: if `v ↦ ψRow z v k` is strictly antitone on `s` and inverted
at `lo k, hi k` by `θ z`, then `ψRow z w k ∈ [lo k, hi k] ↔ w ∈ [θ z (hi k), θ z (lo k)]`. -/
theorem rowBound_inversion_anti {γ d : ℕ}
    (ψRow : (Fin γ → ℝ) → ℝ → Fin d → ℝ) (θ : (Fin γ → ℝ) → ℝ → ℝ)
    {z : Fin γ → ℝ} {s : Set ℝ} {lo hi : Fin d → ℝ} {k : Fin d} {w : ℝ}
    (hg : StrictAntiOn (fun v ↦ ψRow z v k) s) (hw : w ∈ s)
    (hlo : θ z (lo k) ∈ s) (hhi : θ z (hi k) ∈ s)
    (hglo : ψRow z (θ z (lo k)) k = lo k) (hghi : ψRow z (θ z (hi k)) k = hi k) :
    ψRow z w k ∈ Set.Icc (lo k) (hi k) ↔ w ∈ Set.Icc (θ z (hi k)) (θ z (lo k)) := by
  have h1 : ψRow z (θ z (lo k)) k ≤ ψRow z w k ↔ w ≤ θ z (lo k) :=
    ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge h (hg hlo hw hlt),
      fun h ↦ h.eq_or_lt.elim (fun e ↦ by rw [e]) fun hlt ↦ (hg hw hlo hlt).le⟩
  have h2 : ψRow z w k ≤ ψRow z (θ z (hi k)) k ↔ θ z (hi k) ≤ w :=
    ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge h (hg hw hhi hlt),
      fun h ↦ h.eq_or_lt.elim (fun e ↦ by rw [e]) fun hlt ↦ (hg hhi hw hlt).le⟩
  rw [hglo] at h1; rw [hghi] at h2; simp only [Set.mem_Icc, h1, h2, and_comm]

/-- Joint lower ramping envelope `sup'_{j ∈ K} l_j(z)` across a nonempty finite set `K`. -/
def jointLowerEnvelope {E ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (l : ι → E → ℝ) (z : E) : ℝ := K.sup' hK fun j ↦ l j z
@[simp, grind =] theorem jointLowerEnvelope_apply {E ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (l : ι → E → ℝ) (z : E) : jointLowerEnvelope K hK l z = K.sup' hK fun j ↦ l j z := by rfl

/-- Joint upper ramping envelope `inf'_{j ∈ K} u_j(z)` across a nonempty finite set `K`. -/
def jointUpperEnvelope {E ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (u : ι → E → ℝ) (z : E) : ℝ := K.inf' hK fun j ↦ u j z
@[simp, grind =] theorem jointUpperEnvelope_apply {E ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (u : ι → E → ℝ) (z : E) : jointUpperEnvelope K hK u z = K.inf' hK fun j ↦ u j z := by rfl

/-- Simultaneous satisfaction of `K` interval bounds equals membership in the joint envelope. -/
theorem mem_jointEnvelope_iff {E ι : Type*} {K : Finset ι} (hK : K.Nonempty)
    {l u : ι → E → ℝ} {z : E} {ν : ℝ} : (∀ j ∈ K, ν ∈ Set.Icc (l j z) (u j z)) ↔
      ν ∈ Set.Icc (jointLowerEnvelope K hK l z) (jointUpperEnvelope K hK u z) := by
  simp only [Set.mem_Icc, jointLowerEnvelope_apply, jointUpperEnvelope_apply, Finset.sup'_le_iff,
    Finset.le_inf'_iff]
  exact ⟨fun h ↦ ⟨fun j hj ↦ (h j hj).1, fun j hj ↦ (h j hj).2⟩,
    fun ⟨hl, hu⟩ j hj ↦ ⟨hl j hj, hu j hj⟩⟩

/-- Pointwise supremum `jointLowerEnvelope K hK l` of convex lower bounds is convex on `S`. -/
theorem convexOn_jointLowerEnvelope {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {K : Finset ι} (hK : K.Nonempty) {l : ι → E → ℝ} (hl : ∀ j ∈ K, ConvexOn ℝ S (l j)) :
    ConvexOn ℝ S (jointLowerEnvelope K hK l) := by
  obtain ⟨j₀, hj₀⟩ := id hK; refine ⟨(hl j₀ hj₀).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [jointLowerEnvelope_apply, jointLowerEnvelope_apply, jointLowerEnvelope_apply,
    smul_eq_mul, smul_eq_mul, Finset.sup'_le_iff]; intro j hj
  have hlj := (hl j hj).2 hx hy ha hb hab; simp only [smul_eq_mul] at hlj
  exact hlj.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ l i x) hj) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ l i y) hj) hb))

/-- Pointwise infimum `jointUpperEnvelope K hK u` of concave upper bounds is concave on `S`. -/
theorem concaveOn_jointUpperEnvelope {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {K : Finset ι} (hK : K.Nonempty) {u : ι → E → ℝ} (hu : ∀ j ∈ K, ConcaveOn ℝ S (u j)) :
    ConcaveOn ℝ S (jointUpperEnvelope K hK u) := by
  obtain ⟨j₀, hj₀⟩ := id hK; refine ⟨(hu j₀ hj₀).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [jointUpperEnvelope_apply, jointUpperEnvelope_apply, jointUpperEnvelope_apply,
    smul_eq_mul, smul_eq_mul, Finset.le_inf'_iff]; intro j hj
  have huj := (hu j hj).2 hx hy ha hb hab; simp only [smul_eq_mul] at huj
  exact (add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun i ↦ u i x) hj) ha)
    (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun i ↦ u i y) hj) hb)).trans huj

/-- For convex lower bounds `l` and concave upper bounds `u` on `S`, the joint region is convex. -/
theorem convex_jointEnvelopeRegion {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {K : Finset ι} (hK : K.Nonempty) {l u : ι → E → ℝ}
    (hl : ∀ j ∈ K, ConvexOn ℝ S (l j)) (hu : ∀ j ∈ K, ConcaveOn ℝ S (u j)) :
    Convex ℝ {p : E × ℝ | p.1 ∈ S ∧ ∀ j ∈ K, p.2 ∈ Set.Icc (l j p.1) (u j p.1)} := by
  have hconv_l := convexOn_jointLowerEnvelope hK hl
  have hconc_u := concaveOn_jointUpperEnvelope hK hu
  intro ⟨z₁, ν₁⟩ ⟨hz₁, h₁⟩ ⟨z₂, ν₂⟩ ⟨hz₂, h₂⟩ a b ha hb hab
  refine ⟨hconv_l.1 hz₁ hz₂ ha hb hab, ?_⟩; rw [mem_jointEnvelope_iff hK] at h₁ h₂ ⊢
  have hl_ineq := hconv_l.2 hz₁ hz₂ ha hb hab; have hu_ineq := hconc_u.2 hz₁ hz₂ ha hb hab
  simp only [smul_eq_mul] at hl_ineq hu_ineq
  exact ⟨hl_ineq.trans (add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha)
      (mul_le_mul_of_nonneg_left h₂.1 hb)),
    (add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha)
      (mul_le_mul_of_nonneg_left h₂.2 hb)).trans hu_ineq⟩

/-- Pointwise conservativeness of individual channel bounds transfers to their joint envelopes. -/
theorem isConservativeBound_jointEnvelope {E ι : Type*} {S : Set E} {K : Finset ι} (hK : K.Nonempty)
    {l_c u_c l u : ι → E → ℝ} (hc : ∀ j ∈ K, IsConservativeBound (l_c j) (u_c j) (l j) (u j) S) :
    IsConservativeBound (jointLowerEnvelope K hK l_c) (jointUpperEnvelope K hK u_c)
      (jointLowerEnvelope K hK l) (jointUpperEnvelope K hK u) S :=
  isConservativeBound_iff.mpr fun z hz ↦ by
    simp only [jointLowerEnvelope_apply, jointUpperEnvelope_apply]
    exact ⟨Finset.sup'_le hK _ fun j hj ↦ ((isConservativeBound_iff.mp (hc j hj)) z hz).1.trans
        (Finset.le_sup' (fun i ↦ l_c i z) hj),
      Finset.le_inf' hK _ fun j hj ↦ (Finset.inf'_le (fun i ↦ u_c i z) hj).trans
        ((isConservativeBound_iff.mp (hc j hj)) z hz).2⟩

private lemma deriv_sq_real (r : ℝ) : deriv (fun s : ℝ ↦ s ^ 2) r = 2 * r :=
  (((hasDerivAt_id' r).pow 2).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_sq_real (r : ℝ) : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) r = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s
    from funext deriv_sq_real]
  exact (((hasDerivAt_id' r).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv

/-- Explicit joint-hypothesis witness for `reducedTraj_solves_nonlinearMIMO_and_boxBounds` exposing
nonemptiness of `drcFeasibleStateSet`, `IsConservativeBound (drcTopBound ...)`,
`IsDynamicRamping`, `hν_nhds`, and the feasible-set box conditions. -/
theorem flatMIMO_nominalStrategy_drc_joint_witness :
    let f : (Fin 3 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ :=
      fun x u r ↦ ![x 1 + r, u 0 - x 1, x 1 ^ 2 + u 1]
    let φ : (Fin 3 → ℝ) → (Fin 2 → Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ _ ↦ ![x 2, x 0]
    let ψ₁ : (Fin 2 → Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 3 → ℝ :=
      fun Y R ↦ ![Y 1 0, Y 1 1 - R 0, Y 0 0]
    let ψ₂ : (Fin 2 → Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun Y R ↦ ![Y 1 2 - R 1 + (Y 1 1 - R 0), Y 0 1 - (Y 1 1 - R 0) ^ 2]
    let π : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r ^ 2]
    let ρ : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    let ν : ℝ → ℝ := fun _ ↦ 2
    let rampMin : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → ℝ := fun
      | ⟨0, _⟩, _ => 0 | ⟨1, _⟩, _ => -1
    let rampMax : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → ℝ := fun
      | ⟨0, _⟩, _ => 2 | ⟨1, _⟩, _ => 4
    let g : (Fin 2 → ℝ) → ℝ := fun z ↦ 2 * z 1 ^ 2 - z 1 + (2 * z 1 - 1) * z 0
    let νLo : (Fin 2 → ℝ) → ℝ := fun z ↦ (-10 - g z) / (2 * z 0)
    let νHi : (Fin 2 → ℝ) → ℝ := fun z ↦ (30 - g z) / (2 * z 0)
    let S := drcFeasibleStateSet 2 (drcStateLower 2 1 rampMin) (drcStateUpper 2 2 rampMax)
    let x := fun t ↦ reducedStateMap 2 1 ψ₁ π (rampingStateVec 2 ρ t)
    let u := fun t ↦ reducedInputMap 2 1 ψ₂ π (rampingStateVec 2 ρ t) (ν t)
    IsFlatMIMOProcessOn (α := 0) (κ := 0) (β := 2) (ζ := 1) f φ ψ₁ ψ₂ Set.univ ∧
      IsNominalStrategy 1 2 ![1, 0] π ∧ rampingStateVec 2 ρ 0 ∈ S ∧
      IsConservativeBound (drcTopBound (δ := 2) (by decide) rampMin)
        (drcTopBound (δ := 2) (by decide) rampMax) νLo νHi S ∧
      (∀ z ∈ S, ∀ i : Fin 3,
        reducedStateMap 2 1 ψ₁ π z i ∈ Set.Icc (![1, -2, 0] i) (![4, 6, 2] i)) ∧
      (∀ z ∈ S, ∀ ν₀ ∈ Set.Icc (νLo z) (νHi z), ∀ j : Fin 2,
        reducedInputMap 2 1 ψ₂ π z ν₀ j ∈ Set.Icc (![-10, -36] j) (![30, 0] j)) ∧
      IsDynamicRamping 2 rampMin rampMax ρ ν (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ Set.Icc 1 2) ∧
      (iteratedDeriv 2 ρ =ᶠ[𝓝ˢ (Set.Icc 0 1)] ν) ∧
      Dynamics.IsControlledODESolOn f x u ρ (Set.Icc 0 1) ∧
      IsForwardFlatMapOn 0 0 φ x u ρ (fun k ↦ (π k) ∘ ρ) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((π 0) ∘ ρ) t = 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, -2, 0] ![4, 6, 2] x (Set.Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![-10, -36] ![30, 0] u (Set.Icc 0 1) := by
  intro f φ ψ₁ ψ₂ π ρ ν rampMin rampMax g νLo νHi S x u
  have hsys : IsFlatMIMOProcessOn (α := 0) (κ := 0) (β := 2) (ζ := 1) f φ ψ₁ ψ₂ Set.univ := by
    rw [isFlatMIMOProcessOn_def]
    let fst := ContinuousLinearMap.fst ℝ (Fin 2 → Fin 2 → ℝ) (Fin 1 → ℝ)
    let snd := ContinuousLinearMap.snd ℝ (Fin 2 → Fin 2 → ℝ) (Fin 1 → ℝ)
    let p (k i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) i).comp
      ((ContinuousLinearMap.proj (R := ℝ) k).comp fst)
    let L : ((Fin 2 → Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
      ![p 1 0, p 1 1 - (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp snd, p 0 0]
    have hL : Function.uncurry ψ₁ = L := by ext q i; fin_cases i <;> rfl
    have hflat : Dynamics.IsFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ := by
      rw [Dynamics.isFlatBacktransformationOn_iff]; intro Y R _; rw [hL]
      refine ⟨L.differentiableAt, ?_⟩; rw [L.fderiv]; ext i; fin_cases i
      · change Y 1 1 = (Y 1 1 - R 0) + R 0; ring
      · change Y 1 2 - R 1 = (Y 1 2 - R 1 + (Y 1 1 - R 0)) - (Y 1 1 - R 0); ring
      · change Y 0 1 = (Y 1 1 - R 0) ^ 2 + (Y 0 1 - (Y 1 1 - R 0) ^ 2); ring
    refine ⟨hflat, fun _ _ _ _ _ _ ↦ isForwardFlatMapOn_iff.mpr fun _ _ k ↦ by
      fin_cases k <;> simp [φ, ψ₁], fun Y R _ ↦ ?_⟩
    let x₀ := ψ₁ (fun k ↦ Fin.init (Y k)) (Fin.init R); let u₀ := ψ₂ Y R
    let Bu : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
      ![0, ContinuousLinearMap.proj (R := ℝ) 0, ContinuousLinearMap.proj (R := ℝ) 1]
    have hfu : HasFDerivAt (fun u : Fin 2 → ℝ ↦ f x₀ u (R 0)) Bu u₀ := by
      refine hasFDerivAt_pi.mpr fun i : Fin 3 ↦ ?_; fin_cases i
      · simpa [f, Bu] using (hasFDerivAt_const (𝕜 := ℝ) (x₀ 1 + R 0) u₀)
      · simpa [f, Bu] using
          ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := u₀)).sub_const (x₀ 1)
      · simpa [f, Bu] using
          ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt
            (x := u₀)).const_add (x₀ 1 ^ 2)
    have hinj : Function.Injective Bu.toLinearMap := fun v₁ v₂ hv ↦ by
      ext j; fin_cases j <;> [exact congrFun hv 1; exact congrFun hv 2]
    exact ⟨hfu.differentiableAt,
      by rw [hfu.fderiv, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]⟩
  have hnom : IsNominalStrategy 1 2 ![1, 0] π := isNominalStrategy_iff.mpr
    ⟨by decide, fun k hk ↦ by fin_cases k <;> [rfl; (dsimp at hk; omega)],
      fun k ↦ by fin_cases k <;> [exact contDiff_const; exact contDiff_id.pow 2]⟩
  have hρ_cd : ContDiff ℝ (max (max 2 1) 0 + 0 : ℕ) ρ := (contDiff_id.pow 2).add contDiff_const
  have hd_ρ : deriv ρ = fun τ ↦ 2 * τ :=
    funext fun τ ↦ (((hasDerivAt_id' τ).pow 2).add_const (1 : ℝ) |>.congr_deriv (by ring)).deriv
  have hν_all : ∀ t, iteratedDeriv 2 ρ t = ν t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ρ]
    exact (((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
  have hS_b : ∀ z ∈ S, (1 ≤ z 0 ∧ z 0 ≤ 2) ∧ (0 ≤ z 1 ∧ z 1 ≤ 2) := fun z hz ↦ by
    rw [mem_drcFeasibleStateSet_iff] at hz; exact ⟨by simpa using hz 0, by simpa using hz 1⟩
  have hδ : 1 ≤ max 2 1 := by decide
  have hcons : IsConservativeBound (drcTopBound hδ rampMin) (drcTopBound hδ rampMax)
      νLo νHi S := isConservativeBound_iff.mpr fun (z : Fin 2 → ℝ) hz ↦ by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hS_b z hz; have h2z0 : 0 < 2 * z 0 := by linarith
    change νLo z ≤ -1 ∧ 4 ≤ νHi z; dsimp only [νLo, νHi]; rw [div_le_iff₀ h2z0, le_div_iff₀ h2z0]
    exact ⟨by dsimp [g]; nlinarith, by dsimp [g]; nlinarith⟩
  have hx_box : ∀ z ∈ S, ∀ i : Fin 3,
      reducedStateMap 2 1 ψ₁ π z i ∈ Set.Icc (![1, -2, 0] i) (![4, 6, 2] i) := fun z hz i ↦ by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hS_b z hz; rw [reducedStateMap_def]; fin_cases i
    · simp only [ψ₁, Fin.zero_eta, Matrix.cons_val_zero, operatingStrategyStateJet_apply,
        Fin.val_zero, Dynamics.faaDiBrunoJet_zero, Dynamics.jetVector_zero_apply]
      change (z 0) ^ 2 ∈ Set.Icc 1 4; exact ⟨by nlinarith, by nlinarith⟩
    · simp only [ψ₁, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        operatingStrategyStateJet_apply, Fin.val_one, Dynamics.faaDiBrunoJet_one,
        Dynamics.jetVector_apply, iteratedDeriv_one]
      change deriv (fun s : ℝ ↦ s ^ 2) (z 0) * z 1 - z 0 ∈ Set.Icc (-2) 6
      rw [deriv_sq_real]; exact ⟨by nlinarith, by nlinarith⟩
    · change operatingStrategyStateJet 2 1 π z 0 0 ∈ Set.Icc 0 2
      rw [hnom.operatingStrategyStateJet_const (β := 2) (ζ := 1) (k := 0) (by decide) z 0]; norm_num
  have hu_box : ∀ z ∈ S, ∀ ν₀ ∈ Set.Icc (νLo z) (νHi z), ∀ j : Fin 2,
      reducedInputMap 2 1 ψ₂ π z ν₀ j ∈ Set.Icc (![-10, -36] j) (![30, 0] j) :=
    fun z hz ν₀ hν₀ j ↦ by
      obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hS_b z hz
      have hs : Fin.snoc (α := fun _ ↦ ℝ) (n := max 2 1) z ν₀ = ![z 0, z 1, ν₀] := by
        ext (i : Fin 3); fin_cases i <;> rfl
      have ht0 : Dynamics.jetTrunc (le_max_right 2 1) ![z 0, z 1, ν₀] 0 = z 0 := by
        simp [Dynamics.jetTrunc_apply]
      have ht1 : Dynamics.jetTrunc (le_max_right 2 1) ![z 0, z 1, ν₀] 1 = z 1 := by
        simp [Dynamics.jetTrunc_apply]
      have h1_1 : operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) π ![z 0, z 1, ν₀] 1 1 =
          2 * z 0 * z 1 := by
        have := operatingStrategyJet_one (m := 2) (γ := 2) (δ := max 2 1) (by decide)
          (le_max_left 2 1) π ![z 0, z 1, ν₀] 1
        simp only [Fin.mk_one] at this; rw [this]
        change deriv (fun s : ℝ ↦ s ^ 2) (z 0) * z 1 = 2 * z 0 * z 1; rw [deriv_sq_real]
      have h1_2 : operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) π ![z 0, z 1, ν₀] 1 2 =
          2 * z 1 ^ 2 + 2 * z 0 * ν₀ := by
        have := operatingStrategyJet_two (m := 2) (γ := 2) (δ := max 2 1) (by decide)
          (le_max_left 2 1) π ![z 0, z 1, ν₀] 1
        change operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) π ![z 0, z 1, ν₀] 1 2 = _ at this
        rw [this]; change iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) (z 0) * z 1 ^ 2 +
          deriv (fun s : ℝ ↦ s ^ 2) (z 0) * ν₀ = 2 * z 1 ^ 2 + 2 * z 0 * ν₀
        rw [iteratedDeriv_two_sq_real, deriv_sq_real]
      have h0_1 : operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) π ![z 0, z 1, ν₀] 0 1 = 0 := by
        rw [hnom.operatingStrategyJet_const (le_max_left 2 1) (k := 0) (by decide)]; simp
      rw [reducedInputMap_def, hs]; fin_cases j
      · simp only [ψ₂, Fin.zero_eta, Matrix.cons_val_zero]; rw [h1_2, h1_1, ht1, ht0]
        let ψR : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ v ↦ ![2 * z 0 * v + g z]
        let θ : (Fin 1 → ℝ) → ℝ → ℝ := fun _ u₀ ↦ (u₀ - g z) / (2 * z 0)
        have hmono : StrictMonoOn (fun v ↦ ψR ![0] v 0) Set.univ := fun _ _ _ _ h ↦ by
          dsimp [ψR]; nlinarith
        have hrow := (rowBound_inversion_mono ψR θ (z := ![0]) (s := Set.univ) (lo := ![-10])
          (hi := ![30]) (k := 0) (w := ν₀) hmono (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
          (by dsimp [ψR, θ]; field_simp; ring) (by dsimp [ψR, θ]; field_simp; ring)).mpr
          (by simpa [θ, νLo, νHi] using hν₀)
        have hrow' : 2 * z 0 * ν₀ + g z ∈ Set.Icc (-10) 30 := by simpa [ψR] using hrow
        rwa [show 2 * z 1 ^ 2 + 2 * z 0 * ν₀ - z 1 + (2 * z 0 * z 1 - z 0) = 2 * z 0 * ν₀ + g z by
          dsimp only [g]; ring]
      · simp only [ψ₂, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h0_1, h1_1, ht0]
        have hx1 : -2 ≤ 2 * z 0 * z 1 - z 0 ∧ 2 * z 0 * z 1 - z 0 ≤ 6 :=
          ⟨by nlinarith, by nlinarith⟩
        exact ⟨by nlinarith [hx1.1, hx1.2], by nlinarith [hx1.1, hx1.2]⟩
  have hdrc : IsDynamicRamping 2 rampMin rampMax ρ ν (Set.Icc 0 1) :=
    isDynamicRamping_iff.mpr fun t ⟨_, _⟩ ↦
      ⟨fun k ↦ (hasDerivAt_iteratedDeriv_pt hρ_cd.contDiffAt k.isLt).differentiableAt,
        hν_all t, fun k ↦ by
          fin_cases k <;> [
            (change iteratedDeriv 1 ρ t ∈ Set.Icc 0 2; rw [iteratedDeriv_one, hd_ρ];
             exact ⟨by linarith, by linarith⟩);
            (change iteratedDeriv 2 ρ t ∈ Set.Icc (-1) 4; rw [hν_all t]; dsimp [ν]; norm_num)]⟩
  have hρ_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ Set.Icc 1 2 := fun t ⟨_, _⟩ ↦
    ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩
  have hS0 : rampingStateVec 2 ρ 0 ∈ S := by
    rw [mem_drcFeasibleStateSet_iff]; intro γ; fin_cases γ
    · simpa [rampingStateVec_apply, drcStateLower_apply, drcStateUpper_apply] using
        hρ_box 0 ⟨le_rfl, zero_le_one⟩
    · simp only [Fin.mk_one, drcStateLower_apply, drcStateUpper_apply, rampingStateVec_apply,
        Fin.val_one, one_ne_zero, ↓reduceDIte, Nat.add_one_sub_one, iteratedDeriv_one, Set.mem_Icc]
      rw [hd_ρ]; dsimp [rampMin, rampMax]; norm_num
  have hν_nhds : iteratedDeriv 2 ρ =ᶠ[𝓝ˢ (Set.Icc 0 1)] ν := Filter.Eventually.of_forall hν_all
  have hmain := reducedTraj_solves_nonlinearMIMO_and_boxBounds hδ hsys hnom hρ_cd
    (fun _ _ ↦ Set.mem_univ _) hcons hx_box hu_box hdrc hρ_box hν_nhds
  exact ⟨hsys, hnom, hS0, hcons, hx_box, hu_box, hdrc, hρ_box, hν_nhds,
    hmain.1, hmain.2.1, hmain.2.2.1 0 (by decide), hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- Joint instantiation of `reducedTraj_solves_nonlinearMIMO_and_boxBounds` and
`rowBound_inversion_mono` on a 3-state, 2-input nonlinear flat MIMO process (`β = 2, ζ = 1,
δ = 2`) under a nominal operating strategy (`l = 1 < m = 2`, `ξ₀ = 1`, `ξ₁(ρ) = ρ^2`). -/
theorem flatMIMO_nominalStrategy_reduction_example :
    let f : (Fin 3 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ :=
      fun x u r ↦ ![x 1 + r, u 0 - x 1, x 1 ^ 2 + u 1]
    let φ : (Fin 3 → ℝ) → (Fin 2 → Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ _ ↦ ![x 2, x 0]
    let ψ₁ : (Fin 2 → Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 3 → ℝ :=
      fun Y R ↦ ![Y 1 0, Y 1 1 - R 0, Y 0 0]
    let ψ₂ : (Fin 2 → Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun Y R ↦ ![Y 1 2 - R 1 + (Y 1 1 - R 0), Y 0 1 - (Y 1 1 - R 0) ^ 2]
    let π : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r ^ 2]
    let ρ : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    let ν : ℝ → ℝ := fun _ ↦ 2
    let x := fun t ↦ reducedStateMap 2 1 ψ₁ π (rampingStateVec 2 ρ t)
    let u := fun t ↦ reducedInputMap 2 1 ψ₂ π (rampingStateVec 2 ρ t) (ν t)
    IsFlatMIMOProcessOn (α := 0) (κ := 0) (β := 2) (ζ := 1) f φ ψ₁ ψ₂ Set.univ ∧
      IsNominalStrategy 1 2 ![1, 0] π ∧ Dynamics.IsControlledODESolOn f x u ρ (Set.Icc 0 1) ∧
      IsForwardFlatMapOn 0 0 φ x u ρ (fun k ↦ (π k) ∘ ρ) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((π 0) ∘ ρ) t = 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, -2, 0] ![4, 6, 2] x (Set.Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![-10, -36] ![30, 0] u (Set.Icc 0 1) :=
  let h := flatMIMO_nominalStrategy_drc_joint_witness
  ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### General active-order DRC reduction (`δ` potentially smaller than `max β ζ`) -/

section ActiveOrderReduction

/-- Reduced state map `x = ψ₁(φ)` at active free-channel order `βFree` and rate order `ζFree`,
setting constant-channel (`k < l`) derivatives to `(ξNom k, 0, ...)` and higher unused slots to `0`.
-/
noncomputable def reducedStateMapOfOrders {n m : ℕ} (β ζ βFree ζFree l : ℕ)
    (ξNom : Fin m → ℝ) (ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max βFree ζFree) → ℝ) : Fin n → ℝ :=
  ψ₁
    (fun k i ↦
      if k.1 < l then (if i.1 = 0 then ξNom k else 0)
      else if h : i.1 < βFree then operatingStrategyStateJet βFree ζFree π φ k ⟨i.1, h⟩
      else 0)
    (fun j ↦
      if h : j.1 < ζFree then φ ⟨j.1, lt_of_lt_of_le h (le_max_right βFree ζFree)⟩
      else 0)

/-- Reduced input map `u = ψ₂(φ, ν)` at active free-channel order `βFree` and rate order `ζFree`
with `δ = max βFree ζFree`. -/
noncomputable def reducedInputMapOfOrders {m : ℕ} (β ζ βFree ζFree l : ℕ)
    (ξNom : Fin m → ℝ) (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max βFree ζFree) → ℝ) (ν : ℝ) : Fin m → ℝ :=
  ψ₂
    (fun k i ↦
      if k.1 < l then (if i.1 = 0 then ξNom k else 0)
      else if h : i.1 < βFree + 1 then
        operatingStrategyJet βFree (max βFree ζFree) (le_max_left βFree ζFree) π
          (Fin.snoc (α := fun _ ↦ ℝ) φ ν) k ⟨i.1, h⟩
      else 0)
    (fun j ↦
      if h : j.1 < ζFree + 1 then
        Fin.snoc (α := fun _ ↦ ℝ) φ ν
          ⟨j.1, lt_of_lt_of_le h (Nat.succ_le_succ (le_max_right βFree ζFree))⟩
      else 0)

/-- **General active-order operating-strategy reduction (`ms.tex:447–457`)**: when constant nominal
channels `k < l` annihilate higher derivatives and `(ψ₁, ψ₂)` depend on free channels `l ≤ k`
and `ρ` only up to orders `(βFree, ζFree)` (`βFree ≤ β`, `ζFree ≤ ζ`), the DRC order reduces to
`δ = max βFree ζFree` (potentially strictly smaller than `max β ζ`). -/
theorem reducedTraj_of_activeOrders_solves_nonlinearMIMO_and_boxBounds
    {n m l α κ β ζ βFree ζFree : ℕ} (hβ : βFree ≤ β) (_hζ : ζFree ≤ ζ)
    (hδ : 1 ≤ max βFree ζFree)
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))}
    (hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D)
    {ξNom : Fin m → ℝ} {π : Fin m → ℝ → ℝ}
    (hπ : IsNominalStrategy l (max β (max βFree ζFree) + α) ξNom π)
    (hψ₁_inv : ∀ Y₁ Y₂ R₁ R₂,
      (∀ k : Fin m, (k.1 < l → ∀ i : Fin β, Y₁ k i = Y₂ k i) ∧
        (l ≤ k.1 → ∀ i : Fin β, i.1 < βFree → Y₁ k i = Y₂ k i)) →
      (∀ j : Fin ζ, j.1 < ζFree → R₁ j = R₂ j) → ψ₁ Y₁ R₁ = ψ₁ Y₂ R₂)
    (hψ₂_inv : ∀ Y₁ Y₂ R₁ R₂,
      (∀ k : Fin m, (k.1 < l → ∀ i : Fin (β + 1), Y₁ k i = Y₂ k i) ∧
        (l ≤ k.1 → ∀ i : Fin (β + 1), i.1 ≤ βFree → Y₁ k i = Y₂ k i)) →
      (∀ j : Fin (ζ + 1), j.1 ≤ ζFree → R₁ j = R₂ j) → ψ₂ Y₁ R₁ = ψ₂ Y₂ R₂)
    {ρMin ρMax : ℝ} {rampMin rampMax : (k : Fin (max βFree ζFree)) → (Fin (k.1 + 1) → ℝ) → ℝ}
    {νLo νHi : (Fin (max βFree ζFree) → ℝ) → ℝ} {xMin xMax : Fin n → ℝ} {uMin uMax : Fin m → ℝ}
    {ρ ν : ℝ → ℝ} {T : Set ℝ}
    (hρ : ContDiff ℝ (max (max β ζ) (max (max βFree ζFree) κ) + α : ℕ) ρ)
    (hD : ∀ t ∈ T, (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t, Dynamics.jetVector ζ ρ t) ∈ D)
    (hcons : IsConservativeBound (drcTopBound hδ rampMin) (drcTopBound hδ rampMax) νLo νHi
      (drcFeasibleStateSet (max βFree ζFree) (drcStateLower (max βFree ζFree) ρMin rampMin)
        (drcStateUpper (max βFree ζFree) ρMax rampMax)))
    (hx_box : ∀ φ₀ ∈ drcFeasibleStateSet (max βFree ζFree)
        (drcStateLower (max βFree ζFree) ρMin rampMin)
        (drcStateUpper (max βFree ζFree) ρMax rampMax),
      ∀ i : Fin n, reducedStateMapOfOrders β ζ βFree ζFree l ξNom ψ₁ π φ₀ i ∈
        Set.Icc (xMin i) (xMax i))
    (hu_box : ∀ φ₀ ∈ drcFeasibleStateSet (max βFree ζFree)
        (drcStateLower (max βFree ζFree) ρMin rampMin)
        (drcStateUpper (max βFree ζFree) ρMax rampMax),
      ∀ ν₀ ∈ Set.Icc (νLo φ₀) (νHi φ₀),
      ∀ j : Fin m, reducedInputMapOfOrders β ζ βFree ζFree l ξNom ψ₂ π φ₀ ν₀ j ∈
        Set.Icc (uMin j) (uMax j))
    (hdrc : IsDynamicRamping (max βFree ζFree) rampMin rampMax ρ ν T)
    (hρ_box : ∀ t ∈ T, ρ t ∈ Set.Icc ρMin ρMax)
    (hν_nhds : iteratedDeriv (max βFree ζFree) ρ =ᶠ[𝓝ˢ T] ν) :
    let δ := max βFree ζFree
    let x := fun t ↦ reducedStateMapOfOrders β ζ βFree ζFree l ξNom ψ₁ π (rampingStateVec δ ρ t)
    let u := fun t ↦ reducedInputMapOfOrders β ζ βFree ζFree l ξNom ψ₂ π
      (rampingStateVec δ ρ t) (ν t)
    Dynamics.IsControlledODESolOn f x u ρ T ∧
      IsForwardFlatMapOn α κ φ x u ρ (fun k ↦ (π k) ∘ ρ) T ∧
      (∀ k : Fin m, k.1 < l → ∀ t ∈ T, ((π k) ∘ ρ) t = ξNom k) ∧
      Dynamics.IsBoxConstrainedOn xMin xMax x T ∧ Dynamics.IsBoxConstrainedOn uMin uMax u T := by
  intro δ x u
  have hπ_cd := (isNominalStrategy_iff.mp hπ).2.2
  have hρ_βδa : ContDiff ℝ (max β δ + α : ℕ) ρ :=
    hρ.of_le (Nat.cast_le.mpr (Nat.add_le_add_right
      (max_le (le_trans (le_max_left β ζ) (le_max_left _ _))
        (le_trans (le_max_left δ κ) (le_max_right _ _))) α))
  have hρ_β : ContDiff ℝ (β : ℕ) ρ :=
    hρ_βδa.of_le (Nat.cast_le.mpr (le_trans (le_max_left β δ) (Nat.le_add_right _ α)))
  have hρ_ζ : ContDiff ℝ (ζ : ℕ) ρ :=
    hρ.of_le (Nat.cast_le.mpr (le_trans (le_trans (le_max_right β ζ) (le_max_left _ _))
      (Nat.le_add_right _ α)))
  have hρ_βFree : ContDiff ℝ (βFree : ℕ) ρ :=
    hρ_β.of_le (Nat.cast_le.mpr hβ)
  have hπ_β : ∀ k, ContDiff ℝ (β : ℕ) (π k) := fun k ↦
    (hπ_cd k).of_le (Nat.cast_le.mpr (le_trans (le_max_left β δ) (Nat.le_add_right _ α)))
  have hπ_βFree : ∀ k, ContDiff ℝ (βFree : ℕ) (π k) := fun k ↦
    (hπ_β k).of_le (Nat.cast_le.mpr hβ)
  have hξ_βa : ∀ k, ContDiff ℝ (β + α : ℕ) ((π k) ∘ ρ) := fun k ↦
    ((hπ_cd k).comp hρ_βδa).of_le (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left β δ) α))
  have hρ_ζκa : ContDiff ℝ (max ζ κ + α : ℕ) ρ :=
    hρ.of_le (Nat.cast_le.mpr (Nat.add_le_add_right
      (max_le (le_trans (le_max_right β ζ) (le_max_left _ _))
        (le_trans (le_max_right δ κ) (le_max_right _ _))) α))
  have hx_eq : x = fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β ((π k) ∘ ρ) t)
      (Dynamics.integratorChainState ζ ρ t) := by
    ext t; refine congrFun (hψ₁_inv _ _ _ _ (fun k ↦ ⟨fun hkl i ↦ ?_, fun _ i hi ↦ ?_⟩)
      (fun j hj ↦ ?_)) _
    · simp only [hkl, ↓reduceIte, Dynamics.integratorChainState_apply]
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · simp only [hi0, ↓reduceIte, iteratedDeriv_zero, Function.comp_apply]
        rw [(isNominalStrategy_iff.mp hπ).2.1 k hkl]
      · simp only [hi0, ↓reduceIte]; exact (hπ.iteratedDeriv_comp_eq_zero hkl
          (Nat.one_le_iff_ne_zero.mpr hi0) ρ t).symm
    · simp only [not_lt.mpr (by assumption : l ≤ k.1), ↓reduceIte, hi, ↓reduceDIte]
      have hst := operatingStrategyStateJet_eq_integratorChainState (ζ := ζFree)
        ((hπ_βFree k).contDiffAt (x := ρ t)) (hρ_βFree.contDiffAt (x := t))
      have hval := congrFun hst ⟨i.1, hi⟩
      simpa [Dynamics.integratorChainState_apply] using hval
    · simp only [hj, ↓reduceDIte, rampingStateVec_apply, Dynamics.integratorChainState_apply]
  have hu_pt : ∀ t, iteratedDeriv δ ρ t = ν t →
      u t = ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t) (Dynamics.jetVector ζ ρ t) := by
    intro t hνt; dsimp only [u, reducedInputMapOfOrders]
    refine hψ₂_inv _ _ _ _ (fun k ↦ ⟨fun hkl i ↦ ?_, fun hlk i hi ↦ ?_⟩) (fun j hj ↦ ?_)
    · simp only [hkl, ↓reduceIte, Dynamics.jetVector_apply]
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · simp only [hi0, ↓reduceIte, iteratedDeriv_zero, Function.comp_apply]
        rw [(isNominalStrategy_iff.mp hπ).2.1 k hkl]
      · simp only [hi0, ↓reduceIte]; exact (hπ.iteratedDeriv_comp_eq_zero hkl
          (Nat.one_le_iff_ne_zero.mpr hi0) ρ t).symm
    · have hi_lt : i.1 < βFree + 1 := Nat.lt_succ_of_le hi
      simp only [not_lt.mpr hlk, ↓reduceIte, hi_lt, ↓reduceDIte]
      have hjt := operatingStrategyJet_eq_jetVector (β := βFree) (ζ := ζFree)
        ((hπ_βFree k).contDiffAt (x := ρ t)) (hρ_βFree.contDiffAt (x := t)) hνt
      have hval := congrFun hjt ⟨i.1, hi_lt⟩
      dsimp only [δ]; simpa [Dynamics.jetVector_apply] using hval
    · have hj_lt : j.1 < ζFree + 1 := Nat.lt_succ_of_le hj
      simp only [hj_lt, ↓reduceDIte, Dynamics.jetVector_apply]
      rw [snoc_rampingStateVec_eq_jetVector hνt, Dynamics.jetVector_apply]
  let S := drcFeasibleStateSet δ (drcStateLower δ ρMin rampMin) (drcStateUpper δ ρMax rampMax)
  have hφ_S : ∀ t ∈ T, rampingStateVec δ ρ t ∈ S := fun t ht ↦ by
    rw [mem_drcFeasibleStateSet_iff]; intro γ
    simp only [drcStateLower_apply, drcStateUpper_apply]; split_ifs with h0
    · simpa [rampingStateVec_apply, h0] using hρ_box t ht
    · have hk := ((isDynamicRamping_iff.mp hdrc) t ht).2.2
        ⟨γ.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h0) γ.2.le⟩
      have heq_arg : (fun j : Fin ((γ.1 - 1) + 1) ↦ rampingStateVec δ ρ t ⟨j.1, by omega⟩) =
          Dynamics.integratorChainState ((γ.1 - 1) + 1) ρ t := by ext j; simp
      rw [heq_arg]; simpa only [rampingStateVec_apply, show (γ.1 - 1) + 1 = γ.1 by omega] using hk
  have hν_true : ∀ t ∈ T, ν t ∈
      Set.Icc (νLo (rampingStateVec δ ρ t)) (νHi (rampingStateVec δ ρ t)) := fun t ht ↦ by
    obtain ⟨-, hνt, hramp⟩ := (isDynamicRamping_iff.mp hdrc) t ht
    let k_top : Fin δ := ⟨δ - 1, Nat.sub_lt hδ zero_lt_one⟩
    have hk := hramp k_top
    have hν_c : ν t ∈ Set.Icc (drcTopBound hδ rampMin (rampingStateVec δ ρ t))
        (drcTopBound hδ rampMax (rampingStateVec δ ρ t)) := by
      have heq_arg : (fun j : Fin ((δ - 1) + 1) ↦ rampingStateVec δ ρ t ⟨j.1, by omega⟩) =
          Dynamics.integratorChainState ((δ - 1) + 1) ρ t := by ext j; simp
      rw [drcTopBound_apply, drcTopBound_apply, heq_arg]
      rwa [show iteratedDeriv (k_top.1 + 1) ρ t = ν t by
        dsimp only [k_top, δ]; rw [Nat.sub_add_cancel hδ]; exact hνt] at hk
    exact hcons.subset_Icc (hφ_S t ht) hν_c
  have hode_flat := hsys.solves_ode_of_flatOutput (ξ := fun k ↦ (π k) ∘ ρ)
    (fun k _ _ ↦ ((hπ_β k).comp hρ_β).contDiffAt) (fun _ _ ↦ hρ_ζ.contDiffAt) hD
  have hode : Dynamics.IsControlledODESolOn f x u ρ T :=
    Dynamics.isControlledODESolOn_iff.mpr fun t ht ↦ by
      have h := Dynamics.isControlledODESolOn_iff.mp hode_flat t ht
      rwa [← congrFun hx_eq t, ← hx_eq, ← hu_pt t ((isDynamicRamping_iff.mp hdrc t ht).2.1)] at h
  have hff_flat := hsys.forwardFlat_reconstructed hξ_βa hρ_ζκa hD
  have hff : IsForwardFlatMapOn α κ φ x u ρ (fun k ↦ (π k) ∘ ρ) T := by
    rw [isForwardFlatMapOn_iff] at hff_flat ⊢; intro t ht k
    have h := hff_flat t ht k; rw [← congrFun hx_eq t] at h
    have hu_nhds : u =ᶠ[𝓝 t] fun τ ↦
        ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) τ) (Dynamics.jetVector ζ ρ τ) := by
      filter_upwards [hν_nhds.filter_mono (nhds_le_nhdsSet ht)] with τ hτ using hu_pt τ hτ
    have hjet_u : (fun j ↦ Dynamics.jetVector α (fun τ ↦ u τ j) t) = fun j ↦ Dynamics.jetVector α
        (fun τ ↦ ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) τ) (Dynamics.jetVector ζ ρ τ) j) t :=
      by ext j i; rw [Dynamics.jetVector_apply, Dynamics.jetVector_apply]
         exact (hu_nhds.fun_comp (fun w ↦ w j)).iteratedDeriv_eq i.1
    rwa [← hjet_u] at h
  exact ⟨hode, hff, fun k hk _ _ ↦ by simp [(isNominalStrategy_iff.mp hπ).2.1 k hk],
    Dynamics.isBoxConstrainedOn_iff.mpr fun t ht i ↦ hx_box _ (hφ_S t ht) i,
    Dynamics.isBoxConstrainedOn_iff.mpr fun t ht j ↦ hu_box _ (hφ_S t ht) (ν t) (hν_true t ht) j⟩

/-- Explicit joint-hypothesis witness for
`reducedTraj_of_activeOrders_solves_nonlinearMIMO_and_boxBounds` exposing `hψ₁_inv`, `hψ₂_inv`,
nonemptiness of `drcFeasibleStateSet`, `IsConservativeBound`, `IsDynamicRamping`, `hν_nhds`,
and the feasible-set box conditions. -/
theorem flatMIMO_strictOrderDrop_drc_joint_witness :
    let f : (Fin 5 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 5 → ℝ :=
      fun x u _ ↦ ![x 1, x 2, u 0, x 4, x 3 ^ 2 + u 1]
    let φ : (Fin 5 → ℝ) → (Fin 2 → Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ _ ↦ ![x 0, x 3]
    let ψ₁ : (Fin 2 → Fin 3 → ℝ) → (Fin 0 → ℝ) → Fin 5 → ℝ :=
      fun Y _ ↦ ![Y 0 0, Y 0 1, Y 0 2, Y 1 0, Y 1 1]
    let ψ₂ : (Fin 2 → Fin 4 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ :=
      fun Y _ ↦ ![Y 0 3, Y 1 2 - Y 1 0 ^ 2]
    let ξNom : Fin 2 → ℝ := ![1, 0]; let π : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ 2 * r]
    let ρ : ℝ → ℝ := fun t ↦ 1 + t ^ 2 / 2; let ν : ℝ → ℝ := fun _ ↦ 1
    let rampMin : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → ℝ := fun
      | ⟨0, _⟩, _ => 0 | ⟨1, _⟩, _ => 0
    let rampMax : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → ℝ := fun
      | ⟨0, _⟩, _ => 1 | ⟨1, _⟩, _ => 2
    let νLo : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let νHi : (Fin 2 → ℝ) → ℝ := fun _ ↦ 2
    let S := drcFeasibleStateSet 2 (drcStateLower 2 1 rampMin) (drcStateUpper 2 (3 / 2) rampMax)
    let x := fun t ↦ reducedStateMapOfOrders 3 0 2 0 1 ξNom ψ₁ π (rampingStateVec 2 ρ t)
    let u := fun t ↦ reducedInputMapOfOrders 3 0 2 0 1 ξNom ψ₂ π (rampingStateVec 2 ρ t) (ν t)
    (2 : ℕ) < max 3 0 ∧ IsFlatMIMOProcessOn f φ ψ₁ ψ₂ Set.univ ∧
      IsNominalStrategy 1 (max 3 2 + 0) ξNom π ∧
      (∀ Y₁ Y₂ R₁ R₂,
        (∀ k : Fin 2, (k.1 < 1 → ∀ i : Fin 3, Y₁ k i = Y₂ k i) ∧
          (1 ≤ k.1 → ∀ i : Fin 3, i.1 < 2 → Y₁ k i = Y₂ k i)) →
        (∀ j : Fin 0, j.1 < 0 → R₁ j = R₂ j) → ψ₁ Y₁ R₁ = ψ₁ Y₂ R₂) ∧
      (∀ Y₁ Y₂ R₁ R₂,
        (∀ k : Fin 2, (k.1 < 1 → ∀ i : Fin 4, Y₁ k i = Y₂ k i) ∧
          (1 ≤ k.1 → ∀ i : Fin 4, i.1 ≤ 2 → Y₁ k i = Y₂ k i)) →
        (∀ j : Fin 1, j.1 ≤ 0 → R₁ j = R₂ j) → ψ₂ Y₁ R₁ = ψ₂ Y₂ R₂) ∧
      rampingStateVec 2 ρ 0 ∈ S ∧
      IsConservativeBound (drcTopBound (δ := 2) (by decide) rampMin)
        (drcTopBound (δ := 2) (by decide) rampMax) νLo νHi S ∧
      (∀ φ₀ ∈ S, ∀ i : Fin 5,
        reducedStateMapOfOrders 3 0 2 0 1 ξNom ψ₁ π φ₀ i ∈
          Set.Icc (![1, 0, 0, 2, 0] i) (![1, 0, 0, 3, 2] i)) ∧
      (∀ φ₀ ∈ S, ∀ ν₀ ∈ Set.Icc (νLo φ₀) (νHi φ₀), ∀ j : Fin 2,
        reducedInputMapOfOrders 3 0 2 0 1 ξNom ψ₂ π φ₀ ν₀ j ∈
          Set.Icc (![0, -16] j) (![0, 0] j)) ∧
      IsDynamicRamping 2 rampMin rampMax ρ ν (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ Set.Icc 1 (3 / 2)) ∧
      (iteratedDeriv 2 ρ =ᶠ[𝓝ˢ (Set.Icc 0 1)] ν) ∧
      Dynamics.IsControlledODESolOn f x u ρ (Set.Icc 0 1) ∧
      IsForwardFlatMapOn 0 0 φ x u ρ (fun k ↦ (π k) ∘ ρ) (Set.Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, 0, 0, 2, 0] ![1, 0, 0, 3, 2] x (Set.Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![0, -16] ![0, 0] u (Set.Icc 0 1) := by
  intro f φ ψ₁ ψ₂ ξNom π ρ ν rampMin rampMax νLo νHi S x u
  have hsys : IsFlatMIMOProcessOn f φ ψ₁ ψ₂ Set.univ := by
    rw [isFlatMIMOProcessOn_def]
    let L1 : ((Fin 2 → Fin 3 → ℝ) × (Fin 0 → ℝ)) →L[ℝ] (Fin 5 → ℝ) :=
      let fst := ContinuousLinearMap.fst ℝ (Fin 2 → Fin 3 → ℝ) (Fin 0 → ℝ)
      let p (a : Fin 2) (b : Fin 3) :=
        (ContinuousLinearMap.proj (R := ℝ) b).comp ((ContinuousLinearMap.proj (R := ℝ) a).comp fst)
      ContinuousLinearMap.pi ![p 0 0, p 0 1, p 0 2, p 1 0, p 1 1]
    have hL1 : Function.uncurry ψ₁ = L1 := by ext q i; fin_cases i <;> rfl
    have hflat : Dynamics.IsFlatBacktransformationOn 3 0 f ψ₁ ψ₂ Set.univ := by
      rw [Dynamics.isFlatBacktransformationOn_iff]; intro Y R _
      rw [hL1]; refine ⟨L1.differentiableAt, ?_⟩; rw [L1.fderiv]; ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [L1, f, ψ₁, ψ₂, Fin.tail, Fin.init]
    refine ⟨hflat, fun _ _ _ _ _ _ ↦ isForwardFlatMapOn_iff.mpr fun _ _ k ↦ by
      fin_cases k <;> simp [φ, ψ₁], fun Y R _ ↦ ?_⟩
    let x₀ := ψ₁ (fun k ↦ Fin.init (Y k)) (Fin.init R)
    let u₀ := ψ₂ Y R
    let q (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
    let Lu : (Fin 2 → ℝ) →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi ![0, 0, q 0, 0, q 1]
    have hfu : HasFDerivAt (fun u : Fin 2 → ℝ ↦ f x₀ u (R 0)) Lu u₀ := by
      refine hasFDerivAt_pi.mpr fun i : Fin 5 ↦ ?_; fin_cases i
      · simpa [f, Lu] using hasFDerivAt_const (x₀ 1) u₀
      · simpa [f, Lu] using hasFDerivAt_const (x₀ 2) u₀
      · simpa [f, Lu, q] using hasFDerivAt_apply (0 : Fin 2) u₀
      · simpa [f, Lu] using hasFDerivAt_const (x₀ 4) u₀
      · simpa [f, Lu, q] using (hasFDerivAt_apply (1 : Fin 2) u₀).const_add (x₀ 3 ^ 2)
    have hinj : Function.Injective Lu.toLinearMap := fun v₁ v₂ hv ↦ by
      ext j; fin_cases j
      · exact congrFun hv 2
      · exact congrFun hv 4
    exact ⟨hfu.differentiableAt,
      by rw [hfu.fderiv, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]⟩
  have hnom : IsNominalStrategy 1 (max 3 2 + 0) ξNom π :=
    isNominalStrategy_iff.mpr ⟨by decide, fun k hk ↦ by fin_cases k <;> [rfl; contradiction],
      fun k ↦ by fin_cases k <;> [exact contDiff_const; exact contDiff_const.mul contDiff_id]⟩
  have hψ₁_inv : ∀ Y₁ Y₂ R₁ R₂,
      (∀ k : Fin 2, (k.1 < 1 → ∀ i : Fin 3, Y₁ k i = Y₂ k i) ∧
        (1 ≤ k.1 → ∀ i : Fin 3, i.1 < 2 → Y₁ k i = Y₂ k i)) →
      (∀ j : Fin 0, j.1 < 0 → R₁ j = R₂ j) → ψ₁ Y₁ R₁ = ψ₁ Y₂ R₂ := by
    intro Y₁ Y₂ _ _ hY _; ext i; fin_cases i
    · exact (hY 0).1 (by decide) 0
    · exact (hY 0).1 (by decide) 1
    · exact (hY 0).1 (by decide) 2
    · exact (hY 1).2 (by decide) 0 (by decide)
    · exact (hY 1).2 (by decide) 1 (by decide)
  have hψ₂_inv : ∀ Y₁ Y₂ R₁ R₂,
      (∀ k : Fin 2, (k.1 < 1 → ∀ i : Fin 4, Y₁ k i = Y₂ k i) ∧
        (1 ≤ k.1 → ∀ i : Fin 4, i.1 ≤ 2 → Y₁ k i = Y₂ k i)) →
      (∀ j : Fin 1, j.1 ≤ 0 → R₁ j = R₂ j) → ψ₂ Y₁ R₁ = ψ₂ Y₂ R₂ := by
    intro Y₁ Y₂ _ _ hY _; ext i; fin_cases i
    · exact (hY 0).1 (by decide) 3
    · have h2 := (hY 1).2 (by decide) 2 (by decide)
      have h0 := (hY 1).2 (by decide) 0 (by decide)
      dsimp [ψ₂]; rw [h2, h0]
  have hS_b : ∀ z ∈ S, (1 ≤ z 0 ∧ z 0 ≤ 3 / 2) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) := fun z hz ↦ by
    rw [mem_drcFeasibleStateSet_iff] at hz; exact ⟨hz 0, hz 1⟩
  have hρ_cd : ContDiff ℝ (max (max 3 0) (max (max 2 0) 0) + 0 : ℕ) ρ :=
    contDiff_const.add ((contDiff_id.pow 2).div_const 2)
  have hd_ρ : deriv ρ = fun t ↦ t := funext fun t ↦
    (((hasDerivAt_id' t).pow 2 |>.div_const 2 |>.const_add (1 : ℝ)).congr_deriv (by ring)).deriv
  have hν_all : ∀ t, iteratedDeriv 2 ρ t = ν t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ρ]; exact (hasDerivAt_id' t).deriv
  have hπ1_d1 : ∀ r : ℝ, deriv (π 1) r = 2 := fun r ↦ by
    change deriv (fun s : ℝ ↦ 2 * s) r = 2
    exact (((hasDerivAt_id' r).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
  have hπ1_d2 : ∀ r : ℝ, iteratedDeriv 2 (π 1) r = 0 := fun r ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hπ1_d1]; exact deriv_const _ _
  have hx_box : ∀ φ₀ ∈ S, ∀ i : Fin 5,
      reducedStateMapOfOrders 3 0 2 0 1 ξNom ψ₁ π φ₀ i ∈
        Set.Icc (![1, 0, 0, 2, 0] i) (![1, 0, 0, 3, 2] i) := by
    intro φ₀ hφ₀ i; obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ := hS_b φ₀ hφ₀
    have h1_0 : operatingStrategyStateJet 2 0 π φ₀ 1 0 = 2 * φ₀ 0 := by
      simp [operatingStrategyStateJet_apply, π]
    have h1_1 : operatingStrategyStateJet 2 0 π φ₀ 1 1 = 2 * φ₀ 1 := by
      simp only [operatingStrategyStateJet_apply, Fin.val_one, Dynamics.faaDiBrunoJet_one,
        Dynamics.jetVector_apply, iteratedDeriv_one, hπ1_d1]
      rfl
    fin_cases i
    · simp [reducedStateMapOfOrders, ψ₁, ξNom]
    · simp [reducedStateMapOfOrders, ψ₁, ξNom]
    · simp [reducedStateMapOfOrders, ψ₁, ξNom]
    · change operatingStrategyStateJet 2 0 π φ₀ 1 0 ∈ Set.Icc 2 3
      rw [h1_0, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
    · change operatingStrategyStateJet 2 0 π φ₀ 1 1 ∈ Set.Icc 0 2
      rw [h1_1, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
  have hu_box : ∀ φ₀ ∈ S, ∀ ν₀ ∈ Set.Icc (νLo φ₀) (νHi φ₀), ∀ j : Fin 2,
      reducedInputMapOfOrders 3 0 2 0 1 ξNom ψ₂ π φ₀ ν₀ j ∈
        Set.Icc (![0, -16] j) (![0, 0] j) := by
    intro φ₀ hφ₀ ν₀ hν₀ j; obtain ⟨⟨h0l, h0u⟩, _⟩ := hS_b φ₀ hφ₀
    have h1_0 : operatingStrategyJet 2 (max 2 0) (le_max_left 2 0) π
        (Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀) 1 0 = 2 * φ₀ 0 := by
      rw [operatingStrategyJet_apply]
      erw [Dynamics.faaDiBrunoJet_zero, Dynamics.jetVector_zero_apply]
      rw [show (0 : Fin (max 2 0 + 1)) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]; rfl
    have h1_2 : operatingStrategyJet 2 (max 2 0) (le_max_left 2 0) π
        (Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀) 1 2 = 2 * ν₀ := by
      have := operatingStrategyJet_two (m := 2) (γ := 2) (δ := max 2 0) (by decide)
        (le_max_left 2 0) π (Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀) 1
      change operatingStrategyJet 2 (max 2 0) (le_max_left 2 0) π
        (Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀) 1 2 = _ at this
      have hs2 : Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀ ⟨2, by omega⟩ = ν₀ := by
        trans Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀ (Fin.last 2)
        · rfl
        · exact Fin.snoc_last _ _
      rw [this, hπ1_d2, hπ1_d1, hs2]; ring
    fin_cases j
    · simp [reducedInputMapOfOrders, ψ₂]
    · change operatingStrategyJet 2 (max 2 0) (le_max_left 2 0) π
          (Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀) 1 2 -
          (operatingStrategyJet 2 (max 2 0) (le_max_left 2 0) π
            (Fin.snoc (α := fun _ ↦ ℝ) φ₀ ν₀) 1 0) ^ 2 ∈ Set.Icc (-16) 0
      rw [h1_2, h1_0, Set.mem_Icc]
      dsimp [νLo, νHi] at hν₀
      exact ⟨by nlinarith [h0l, h0u, hν₀.1], by nlinarith [h0l, h0u, hν₀.2]⟩
  have hdrc : IsDynamicRamping 2 rampMin rampMax ρ ν (Set.Icc 0 1) :=
    isDynamicRamping_iff.mpr fun t ⟨ht0, ht1⟩ ↦
      ⟨fun k ↦ (hasDerivAt_iteratedDeriv_pt hρ_cd.contDiffAt
          (lt_of_lt_of_le k.isLt (by decide))).differentiableAt,
        hν_all t, fun k ↦ by
          fin_cases k <;> [
            (change iteratedDeriv 1 ρ t ∈ Set.Icc 0 1; rw [iteratedDeriv_one, hd_ρ];
             exact ⟨ht0, ht1⟩);
            (change iteratedDeriv 2 ρ t ∈ Set.Icc 0 2; rw [hν_all t]; dsimp [ν]; norm_num)]⟩
  have hρ_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ Set.Icc 1 (3 / 2) := fun t ⟨_, _⟩ ↦
    ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩
  have hS0 : rampingStateVec 2 ρ 0 ∈ S := by
    rw [mem_drcFeasibleStateSet_iff]; intro γ; fin_cases γ
    · simpa [rampingStateVec_apply, drcStateLower_apply, drcStateUpper_apply] using
        hρ_box 0 ⟨le_rfl, zero_le_one⟩
    · simp only [Fin.mk_one, drcStateLower_apply, drcStateUpper_apply, rampingStateVec_apply,
        Fin.val_one, one_ne_zero, ↓reduceDIte, Nat.add_one_sub_one, iteratedDeriv_one, Set.mem_Icc]
      rw [hd_ρ]; dsimp [rampMin, rampMax]; norm_num
  have hcons : IsConservativeBound (drcTopBound (δ := 2) (by decide) rampMin)
      (drcTopBound (δ := 2) (by decide) rampMax) νLo νHi S :=
    isConservativeBound_iff.mpr fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hν_nhds : iteratedDeriv 2 ρ =ᶠ[𝓝ˢ (Set.Icc 0 1)] ν := Filter.Eventually.of_forall hν_all
  have hmain := reducedTraj_of_activeOrders_solves_nonlinearMIMO_and_boxBounds
    (β := 3) (ζ := 0) (βFree := 2) (ζFree := 0) (by decide) (by decide) (by decide)
    hsys hnom hψ₁_inv hψ₂_inv hρ_cd (fun _ _ ↦ Set.mem_univ _) hcons hx_box hu_box
    hdrc hρ_box hν_nhds
  exact ⟨by decide, hsys, hnom, hψ₁_inv, hψ₂_inv, hS0, hcons, hx_box, hu_box, hdrc,
    hρ_box, hν_nhds, hmain.1, hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- Concrete strict-order-drop witness (`β = 3, ζ = 0`, `l = 1`, `βFree = 2, ζFree = 0`,
`δ = 2 < 3 = max β ζ`): holding `ξ₀ = x₀` constant drops the DRC order from `3` to `2` via
`reducedTraj_of_activeOrders_solves_nonlinearMIMO_and_boxBounds`. -/
theorem flatMIMO_strictOrderDrop_example :
    let f : (Fin 5 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 5 → ℝ :=
      fun x u _ ↦ ![x 1, x 2, u 0, x 4, x 3 ^ 2 + u 1]
    let φ : (Fin 5 → ℝ) → (Fin 2 → Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ _ ↦ ![x 0, x 3]
    let ψ₁ : (Fin 2 → Fin 3 → ℝ) → (Fin 0 → ℝ) → Fin 5 → ℝ :=
      fun Y _ ↦ ![Y 0 0, Y 0 1, Y 0 2, Y 1 0, Y 1 1]
    let ψ₂ : (Fin 2 → Fin 4 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ :=
      fun Y _ ↦ ![Y 0 3, Y 1 2 - Y 1 0 ^ 2]
    let ξNom : Fin 2 → ℝ := ![1, 0]; let π : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ 2 * r]
    let ρ : ℝ → ℝ := fun t ↦ 1 + t ^ 2 / 2; let ν : ℝ → ℝ := fun _ ↦ 1
    let x := fun t ↦ reducedStateMapOfOrders 3 0 2 0 1 ξNom ψ₁ π (rampingStateVec 2 ρ t)
    let u := fun t ↦ reducedInputMapOfOrders 3 0 2 0 1 ξNom ψ₂ π (rampingStateVec 2 ρ t) (ν t)
    (2 : ℕ) < max 3 0 ∧ IsFlatMIMOProcessOn f φ ψ₁ ψ₂ Set.univ ∧
      IsNominalStrategy 1 (max 3 2 + 0) ξNom π ∧
      Dynamics.IsControlledODESolOn f x u ρ (Set.Icc 0 1) ∧
      IsForwardFlatMapOn 0 0 φ x u ρ (fun k ↦ (π k) ∘ ρ) (Set.Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, 0, 0, 2, 0] ![1, 0, 0, 3, 2] x (Set.Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![0, -16] ![0, 0] u (Set.Icc 0 1) :=
  let h := flatMIMO_strictOrderDrop_drc_joint_witness
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end ActiveOrderReduction
end Papers.arxiv_2205_14598
end
