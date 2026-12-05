module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v1), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09442.Defs
public import Mathlib.Algebra.Lie.Sl2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ermakov–Lewis Invariants, Conformal Noether Charges, and `sl₂(ℝ)` Symmetry

Section 3 of Etera R. Livine's *"Quantum Uncertainty as an Intrinsic Clock"*
(`arXiv:2212.09442v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_09442

open Filter Set MeasureTheory PaperLib
open scoped Topology

/-! ### 1. Ermakov–Lewis Invariant and Synchronized Harmonic Oscillator Energy -/

/-- Symmetric Wronskian form of `ODE.ermakovInvariant`. -/
theorem ermakovInvariant_eq_paper (Ω : ℝ) (q η : ℝ → ℝ) (t : ℝ) :
    ODE.ermakovInvariant (Ω ^ 2) q (deriv q) η (deriv η) t =
      (η t * deriv q t - deriv η t * q t) ^ 2 + Ω ^ 2 * (q t) ^ 2 / (η t) ^ 2 := by
  rw [ODE.ermakovInvariant_apply]; ring

/-- Zero derivative of `ODE.ermakovInvariant` along Hill and Ermakov–Pinney solutions. -/
theorem hasDerivAt_ermakovInvariant_of_sol {ω q η : ℝ → ℝ} {Ω : ℝ} {I : Set ℝ}
    (hq : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q I)
    (hη : ODE.IsErmakovSolOn (fun s ↦ ω s ^ 2) (Ω ^ 2) η I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (ODE.ermakovInvariant (Ω ^ 2) q (deriv q) η (deriv η)) 0 t :=
  ODE.hasDerivAt_ermakovInvariant_eq_zero hq hη ht

/-- Constancy of `ODE.ermakovInvariant` along solutions on an order-connected set `I`. -/
theorem ermakovInvariant_const_of_sol {I : Set ℝ} (hI : I.OrdConnected) {ω q η : ℝ → ℝ} {Ω : ℝ}
    (hq : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q I)
    (hη : ODE.IsErmakovSolOn (fun s ↦ ω s ^ 2) (Ω ^ 2) η I) {t t₀ : ℝ} (ht : t ∈ I)
    (ht₀ : t₀ ∈ I) : ODE.ermakovInvariant (Ω ^ 2) q (deriv q) η (deriv η) t =
      ODE.ermakovInvariant (Ω ^ 2) q (deriv q) η (deriv η) t₀ :=
  ODE.ermakovInvariant_eq_of_isErmakovSolOn hI hq hη ht ht₀

/-- Strict derivative `(η t) ^ (-2 : ℤ)` of the synchronizing clock `synchroClock η t₀`. -/
theorem hasStrictDerivAt_synchroClock {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {η : ℝ → ℝ} (hηc : ContinuousOn η I) (hηpos : ∀ s ∈ I, 0 < η s) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) : HasStrictDerivAt (synchroClock η t₀) ((η t) ^ (-2 : ℤ)) t := by
  have hcf : ContinuousOn (fun s ↦ (η s) ^ (-2 : ℤ)) I :=
    ((hηc.pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hηpos s hs).ne').congr
      fun s _ ↦ by rw [zpow_neg, zpow_ofNat]; rfl
  have hint : IntervalIntegrable (fun s ↦ (η s) ^ (-2 : ℤ)) volume t₀ t :=
    (hcf.mono (hIc.uIcc_subset ht₀ ht)).intervalIntegrable
  simpa only [synchroClock_def] using intervalIntegral.integral_hasStrictDerivAt_right hint
    (hcf.stronglyMeasurableAtFilter hI t ht) (hcf.continuousAt (hI.mem_nhds ht))

/-- Strict monotonicity of the synchronizing clock `synchroClock η t₀` on `I`. -/
theorem strictMonoOn_synchroClock {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {η : ℝ → ℝ} (hηc : ContinuousOn η I) (hηpos : ∀ s ∈ I, 0 < η s) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    StrictMonoOn (synchroClock η t₀) I :=
  strictMonoOn_of_hasDerivWithinAt_pos hIc.convex
    (fun _ ht ↦ (hasStrictDerivAt_synchroClock hI hIc hηc hηpos ht₀
      ht).hasDerivAt.continuousAt.continuousWithinAt)
    (fun _ ht ↦ (hasStrictDerivAt_synchroClock hI hIc hηc hηpos ht₀
      (interior_subset ht)).hasDerivAt.hasDerivWithinAt)
    (fun _ ht ↦ zpow_pos (hηpos _ (interior_subset ht)) (-2))

/-- Derivative of the synchronized coordinate `Q(τ(s)) = q(s) / η(s)` with respect to `τ`. -/
theorem hasDerivAt_synchroPos {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {η q Q : ℝ → ℝ}
    (hηc : ContinuousOn η I) (hηpos : ∀ s ∈ I, 0 < η s) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hηd : DifferentiableAt ℝ η t) (hqd : DifferentiableAt ℝ q t)
    (hQ : ∀ s ∈ I, Q (synchroClock η t₀ s) = q s / η s) :
    HasDerivAt Q (η t * deriv q t - deriv η t * q t) (synchroClock η t₀ t) := by
  let τ := synchroClock η t₀
  have hτ := hasStrictDerivAt_synchroClock hI hIc hηc hηpos ht₀ ht
  have hη_ne : η t ≠ 0 := (hηpos t ht).ne'; have hτ'_ne := zpow_ne_zero (-2) hη_ne
  let τ_inv := hτ.localInverse τ ((η t) ^ (-2 : ℤ)) t hτ'_ne
  have hτ_inv := hτ.to_localInverse hτ'_ne
  have hτ_inv_at : τ_inv (τ t) = t := (hτ.eventually_left_inverse hτ'_ne).self_of_nhds
  have ht_inv : τ_inv (τ t) ∈ I := by rw [hτ_inv_at]; exact ht
  have hev : Q =ᶠ[𝓝 (τ t)] fun y ↦ q (τ_inv y) / η (τ_inv y) := by
    filter_upwards [hτ.eventually_right_inverse hτ'_ne,
      hτ_inv.hasDerivAt.continuousAt.eventually_mem (hI.mem_nhds ht_inv)] with y hy hyI
    exact (congrArg Q hy).symm.trans (hQ _ hyI)
  refine (((show HasDerivAt (fun s ↦ q s / η s) _ (τ_inv (τ t)) by
    rw [hτ_inv_at]; exact hqd.hasDerivAt.div hηd.hasDerivAt hη_ne).comp (τ t)
    hτ_inv.hasDerivAt).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [zpow_neg, zpow_ofNat, inv_inv]; field_simp [hη_ne]

/-- Synchronized velocity `∂_τ Q` equals the Wronskian `η(t) * q'(t) - η'(t) * q(t)`. -/
theorem deriv_synchroPos_eq_wronskian {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {η q Q : ℝ → ℝ} (hηc : ContinuousOn η I) (hηpos : ∀ s ∈ I, 0 < η s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hηd : DifferentiableAt ℝ η t) (hqd : DifferentiableAt ℝ q t)
    (hQ : ∀ s ∈ I, Q (synchroClock η t₀ s) = q s / η s) :
    deriv Q (synchroClock η t₀ t) = TauCeti.scalarWronskian η (deriv η) q (deriv q) t := by
  rw [(hasDerivAt_synchroPos hI hIc hηc hηpos ht₀ ht hηd hqd hQ).deriv,
    TauCeti.scalarWronskian_apply]

/-- The Ermakov–Lewis invariant equals the synchronized harmonic oscillator energy
`(∂_τ Q)^2 + Ω^2 * Q^2`. -/
theorem ermakovInvariant_eq_synchroEnergy {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (Ω : ℝ) {η q Q : ℝ → ℝ} (hηc : ContinuousOn η I) (hηpos : ∀ s ∈ I, 0 < η s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hηd : DifferentiableAt ℝ η t) (hqd : DifferentiableAt ℝ q t)
    (hQ : ∀ s ∈ I, Q (synchroClock η t₀ s) = q s / η s) :
    (deriv Q (synchroClock η t₀ t)) ^ 2 + Ω ^ 2 * (Q (synchroClock η t₀ t)) ^ 2 =
      ODE.ermakovInvariant (Ω ^ 2) q (deriv q) η (deriv η) t := by
  rw [(hasDerivAt_synchroPos hI hIc hηc hηpos ht₀ ht hηd hqd hQ).deriv, hQ t ht,
    ermakovInvariant_eq_paper]; ring

/-! ### 2. Linear Wronskians, Pinney Superposition, and Erratum 2 -/

/-- Zero derivative of the Wronskian of two solutions of `q'' + ω^2 q = 0`. -/
theorem hasDerivAt_wronskian_of_sol {ω qₐ q : ℝ → ℝ} {I : Set ℝ}
    (hₐ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) qₐ I)
    (hq : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (TauCeti.scalarWronskian qₐ (deriv qₐ) q (deriv q)) 0 t :=
  ODE.hasDerivAt_scalarWronskian_of_isHillLinearSolOn hₐ hq ht

/-- Constancy of the Wronskian of two Hill solutions on an order-connected set `I`. -/
theorem wronskian_const_of_sol {I : Set ℝ} (hI : I.OrdConnected) {ω qₐ q : ℝ → ℝ}
    (hₐ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) qₐ I)
    (hq : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q I) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    TauCeti.scalarWronskian qₐ (deriv qₐ) q (deriv q) t =
      TauCeti.scalarWronskian qₐ (deriv qₐ) q (deriv q) t₀ :=
  ODE.scalarWronskian_eq_of_isHillLinearSolOn hI hₐ hq ht ht₀

/-- Phase-space linear Wronskian observable `W_a(q, p) = qₐ * (p / m) - qₐ' * q` on `ℝ × ℝ`. -/
noncomputable def phaseWronskian (qₐ qₐ' m : ℝ) (z : ℝ × ℝ) : ℝ := qₐ * (z.2 / m) - qₐ' * z.1
/-- Definitional unfolding of `phaseWronskian`. -/
theorem phaseWronskian_def (qₐ qₐ' m : ℝ) :
    phaseWronskian qₐ qₐ' m = fun z : ℝ × ℝ ↦ qₐ * (z.2 / m) - qₐ' * z.1 := by rfl
/-- Pointwise evaluation of `phaseWronskian`. -/
@[simp] theorem phaseWronskian_apply (qₐ qₐ' m : ℝ) (z : ℝ × ℝ) :
    phaseWronskian qₐ qₐ' m z = qₐ * (z.2 / m) - qₐ' * z.1 := by rfl

private lemma hasFDerivAt_poly (a b c d e : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ a * w.1 ^ 2 + b * w.2 ^ 2 + c * w.1 * w.2 + d * w.1 + e * w.2)
      ((innerSL ℝ (2 * a * z.1 + c * z.2 + d)).coprod
        (innerSL ℝ (2 * b * z.2 + c * z.1 + e))) z := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  refine ((((((hx.pow 2).const_mul a).fun_add ((hy.pow 2).const_mul b)).fun_add
    ((hx.const_mul c).mul hy)).fun_add (hx.const_mul d)).fun_add
      (hy.const_mul e)).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
    simp [smul_eq_mul, Nat.cast_ofNat]; ring)
private lemma poissonBracket_poly (a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w : ℝ × ℝ ↦ a₁ * w.1 ^ 2 + b₁ * w.2 ^ 2 + c₁ * w.1 * w.2 + d₁ * w.1 + e₁ * w.2)
        (fun w : ℝ × ℝ ↦ a₂ * w.1 ^ 2 + b₂ * w.2 ^ 2 + c₂ * w.1 * w.2 + d₂ * w.1 + e₂ * w.2) z =
      (2 * a₁ * z.1 + c₁ * z.2 + d₁) * (2 * b₂ * z.2 + c₂ * z.1 + e₂) -
        (2 * b₁ * z.2 + c₁ * z.1 + e₁) * (2 * a₂ * z.1 + c₂ * z.2 + d₂) := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_poly _ _ _ _ _ z)
    (hasFDerivAt_poly _ _ _ _ _ z)]
  simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma fst_poly_eq : (fun w : ℝ × ℝ ↦ w.1) = fun w : ℝ × ℝ ↦
    0 * w.1 ^ 2 + 0 * w.2 ^ 2 + 0 * w.1 * w.2 + 1 * w.1 + 0 * w.2 := by ext; ring
private lemma pw_poly_eq (qₐ qₐ' m : ℝ) : phaseWronskian qₐ qₐ' m =
    fun w : ℝ × ℝ ↦ 0 * w.1 ^ 2 + 0 * w.2 ^ 2 + 0 * w.1 * w.2 + (-qₐ') * w.1 + (qₐ / m) * w.2 :=
  funext fun _ ↦ by simp only [phaseWronskian_apply]; ring

/-- The Poisson bracket `{q, W_a} = qₐ / m`. -/
theorem poissonBracket_fst_phaseWronskian (qₐ qₐ' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w ↦ w.1) (phaseWronskian qₐ qₐ' m) z = qₐ / m := by
  rw [fst_poly_eq, pw_poly_eq, poissonBracket_poly]; ring

/-- Pinney's superposition `η = √(a q₁² + 2 c q₁ q₂ + b q₂²)` solves the Ermakov–Pinney ODE with
coupling `(a * b - c ^ 2) * W ^ 2` on `I`. -/
theorem isErmakovSolOn_pinneySuperposition {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {ω q₁ q₂ : ℝ → ℝ} (h₁ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₁ I)
    (h₂ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₂ I) {a b c : ℝ}
    (hpos : ∀ s ∈ I, 0 < ODE.ermakovQuadForm a c b q₁ q₂ s) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ODE.IsErmakovSolOn (fun s ↦ ω s ^ 2)
        ((a * b - c ^ 2) * (TauCeti.scalarWronskian q₁ (deriv q₁) q₂ (deriv q₂) t₀) ^ 2)
        (ODE.ermakovSuperposition a c b q₁ q₂) I := by
  refine ODE.isErmakovSolOn_ermakovSuperposition hI h₁ h₂ hpos fun s hs ↦ ?_
  rw [← TauCeti.scalarWronskian_deriv_apply q₁ q₂ s, wronskian_const_of_sol hIc h₁ h₂ hs ht₀]

/-- Sharp superposition decomposition of the Ermakov–Lewis invariant:
`ODE.ermakovInvariant ((a * b - c ^ 2) * W ^ 2) q q' η η' t = a W₁² + b W₂² + 2 c W₁ W₂`. -/
theorem ermakovInvariant_ermakovSuperposition_eq {a b c : ℝ} {q₁ q₂ q : ℝ → ℝ} {t : ℝ}
    (h₁ : DifferentiableAt ℝ q₁ t) (h₂ : DifferentiableAt ℝ q₂ t)
    (hpos : 0 < ODE.ermakovQuadForm a c b q₁ q₂ t) :
    let η := ODE.ermakovSuperposition a c b q₁ q₂
    let W := TauCeti.scalarWronskian q₁ (deriv q₁) q₂ (deriv q₂) t
    let W₁ := TauCeti.scalarWronskian q₁ (deriv q₁) q (deriv q) t
    let W₂ := TauCeti.scalarWronskian q₂ (deriv q₂) q (deriv q) t
    ODE.ermakovInvariant ((a * b - c ^ 2) * W ^ 2) q (deriv q) η (deriv η) t =
      a * W₁ ^ 2 + b * W₂ ^ 2 + 2 * c * W₁ * W₂ := by
  intro η W W₁ W₂
  have hη_sq : ODE.ermakovSuperposition a c b q₁ q₂ t ^ 2 = ODE.ermakovQuadForm a c b q₁ q₂ t := by
    rw [ODE.ermakovSuperposition_apply, Real.sq_sqrt hpos.le]
  have hη_ne : ODE.ermakovSuperposition a c b q₁ q₂ t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [η]; rw [ODE.ermakovInvariant_apply, ODE.deriv_ermakovSuperposition h₁ h₂ hpos]
  field_simp [hη_ne]; rw [hη_sq, ODE.ermakovQuadForm_apply]
  dsimp only [W, W₁, W₂]; simp only [TauCeti.scalarWronskian_apply]; ring

private lemma free_basis_isHillLinearSol :
    ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) (fun _ ↦ (1 : ℝ)) Set.univ ∧
      ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) (id : ℝ → ℝ) Set.univ ∧
      TauCeti.scalarWronskian (fun _ ↦ (1 : ℝ)) (deriv fun _ ↦ (1 : ℝ)) id (deriv id) 0 = 1 :=
  ⟨fun _ _ ↦ by simp [deriv_const], fun _ _ ↦ by simp [deriv_id', differentiableAt_id, deriv_const],
    by simp [TauCeti.scalarWronskian_apply, deriv_id']⟩

/-- Non-vacuity witness showing the Erratum 2 data satisfy all hypotheses globally. -/
theorem erratum_ermakov_superposition_invariant_witness_valid :
    let q₁ : ℝ → ℝ := fun _ ↦ 1; let q₂ : ℝ → ℝ := id; let q : ℝ → ℝ := fun t ↦ 1 + t
    let a : ℝ := 1; let b : ℝ := 1; let c : ℝ := 1 / 2
    let η := ODE.ermakovSuperposition a c b q₁ q₂
    let W := TauCeti.scalarWronskian q₁ (deriv q₁) q₂ (deriv q₂) 0
    ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) q₁ Set.univ ∧
      ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) q₂ Set.univ ∧
      ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) q Set.univ ∧
      (∀ t : ℝ, 0 < ODE.ermakovQuadForm a c b q₁ q₂ t) ∧
      ODE.IsErmakovSolOn (fun _ ↦ (0 : ℝ) ^ 2) ((a * b - c ^ 2) * W ^ 2) η Set.univ ∧ W ≠ 0 := by
  intro q₁ q₂ q a b c η W
  obtain ⟨hq₁, hq₂, hW⟩ := free_basis_isHillLinearSol
  have hq : ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) q Set.univ := fun t _ ↦ by
    have hd : deriv q = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp [q]
    exact ⟨(differentiableAt_const (1 : ℝ)).add differentiableAt_id,
      by rw [hd]; exact differentiableAt_const 1, by rw [hd, deriv_const]; ring⟩
  have hpos : ∀ t : ℝ, 0 < ODE.ermakovQuadForm a c b q₁ q₂ t := fun t ↦ by
    rw [ODE.ermakovQuadForm_apply]; dsimp only [q₁, q₂, a, b, c]
    nlinarith [sq_nonneg (t + 1 / 2)]
  exact ⟨hq₁, hq₂, hq, hpos, isErmakovSolOn_pinneySuperposition isOpen_univ ordConnected_univ
    hq₁ hq₂ (fun s _ ↦ hpos s) (mem_univ 0), by dsimp only [W]; rw [hW]; exact one_ne_zero⟩

/-- Erratum 2 counterexample refuting the missing factor `2` in `a W₁² + b W₂² + c W₁ W₂`. -/
theorem erratum_ermakov_superposition_invariant_counterexample :
    let q₁ : ℝ → ℝ := fun _ ↦ 1; let q₂ : ℝ → ℝ := id; let q : ℝ → ℝ := fun t ↦ 1 + t
    let a : ℝ := 1; let b : ℝ := 1; let c : ℝ := 1 / 2
    let η := ODE.ermakovSuperposition a c b q₁ q₂
    let W := TauCeti.scalarWronskian q₁ (deriv q₁) q₂ (deriv q₂) 0
    let W₁ := TauCeti.scalarWronskian q₁ (deriv q₁) q (deriv q) 0
    let W₂ := TauCeti.scalarWronskian q₂ (deriv q₂) q (deriv q) 0
    ODE.ermakovInvariant ((a * b - c ^ 2) * W ^ 2) q (deriv q) η (deriv η) 0 ≠
      a * W₁ ^ 2 + b * W₂ ^ 2 + c * W₁ * W₂ := by
  intro q₁ q₂ q a b c η W W₁ W₂
  have hsharp : ODE.ermakovInvariant ((a * b - c ^ 2) * W ^ 2) q (deriv q) η (deriv η) 0 =
      a * W₁ ^ 2 + b * W₂ ^ 2 + 2 * c * W₁ * W₂ :=
    ermakovInvariant_ermakovSuperposition_eq (differentiableAt_const (1 : ℝ)) differentiableAt_id
      (by rw [ODE.ermakovQuadForm_apply]; norm_num [q₁, q₂, a, b, c])
  rw [hsharp]; simp [W₁, W₂, TauCeti.scalarWronskian_apply, q₁, q₂, q, a, b, c]; norm_num

/-! ### 3. Conformal Variations, Noether Variation, and Conserved Charges -/

private lemma pw_sq_eq (qₐ qₐ' m : ℝ) : (fun w : ℝ × ℝ ↦ phaseWronskian qₐ qₐ' m w ^ 2) =
    fun w ↦ qₐ' ^ 2 * w.1 ^ 2 + (qₐ / m) ^ 2 * w.2 ^ 2 +
      (-(2 * qₐ' * (qₐ / m))) * w.1 * w.2 + 0 * w.1 + 0 * w.2 :=
  funext fun _ ↦ by simp only [phaseWronskian_apply]; ring
private lemma pw_mul_eq (q₁ q₁' q₂ q₂' m : ℝ) :
    (fun w : ℝ × ℝ ↦ phaseWronskian q₁ q₁' m w * phaseWronskian q₂ q₂' m w) =
    fun w ↦ (q₁' * q₂') * w.1 ^ 2 + ((q₁ / m) * (q₂ / m)) * w.2 ^ 2 +
      (-(q₁' * (q₂ / m) + q₂' * (q₁ / m))) * w.1 * w.2 + 0 * w.1 + 0 * w.2 :=
  funext fun _ ↦ by simp only [phaseWronskian_apply]; ring

/-- The Poisson bracket `{q, Wₐ²} = (2 / m) * (qₐ² * (p / m) - qₐ * qₐ' * q)`. -/
theorem poissonBracket_fst_phaseWronskian_sq (qₐ qₐ' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket (fun w ↦ w.1)
        (fun w ↦ phaseWronskian qₐ qₐ' m w ^ 2) z =
      (2 / m) * (qₐ ^ 2 * (z.2 / m) - qₐ * qₐ' * z.1) := by
  rw [fst_poly_eq, pw_sq_eq, poissonBracket_poly]; ring

/-- The Poisson bracket `{q, W₁ W₂} = (1 / m) * (2 q₁ q₂ (p / m) - (q₁' q₂ + q₁ q₂') q)`. -/
theorem poissonBracket_fst_phaseWronskian_mul (q₁ q₁' q₂ q₂' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket (fun w ↦ w.1)
        (fun w ↦ phaseWronskian q₁ q₁' m w * phaseWronskian q₂ q₂' m w) z =
      (1 / m) * (2 * q₁ * q₂ * (z.2 / m) - (q₁' * q₂ + q₁ * q₂') * z.1) := by
  rw [fst_poly_eq, pw_mul_eq, poissonBracket_poly]; ring

/-- On `(q(t), m * q'(t))`, `{q, Wₐ²} = (2 / m) * conformalVariation (qₐ^2) q t`. -/
theorem poissonBracket_fst_phaseWronskian_sq_eq_conformalVariation {m : ℝ} (hm : m ≠ 0)
    {qₐ q : ℝ → ℝ} {t : ℝ} (hₐ : DifferentiableAt ℝ qₐ t) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket (fun w ↦ w.1)
        (fun w ↦ phaseWronskian (qₐ t) (deriv qₐ t) m w ^ 2) (q t, m * deriv q t) =
      (2 / m) * conformalVariation (fun s ↦ qₐ s ^ 2) q t := by
  rw [poissonBracket_fst_phaseWronskian_sq, conformalVariation_apply,
    show deriv (fun s ↦ qₐ s ^ 2) t = 2 * qₐ t * deriv qₐ t by
      simpa [Nat.cast_ofNat] using (hₐ.hasDerivAt.fun_pow 2).deriv]
  field_simp [hm]

/-- On `(q(t), m * q'(t))`, `{q, W₁ W₂} = (2 / m) * conformalVariation (q₁ * q₂) q t`. -/
theorem poissonBracket_fst_phaseWronskian_mul_eq_conformalVariation {m : ℝ} (hm : m ≠ 0)
    {q₁ q₂ q : ℝ → ℝ} {t : ℝ} (h₁ : DifferentiableAt ℝ q₁ t) (h₂ : DifferentiableAt ℝ q₂ t) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket (fun w ↦ w.1)
        (fun w ↦ phaseWronskian (q₁ t) (deriv q₁ t) m w *
          phaseWronskian (q₂ t) (deriv q₂ t) m w) (q t, m * deriv q t) =
      (2 / m) * conformalVariation (fun s ↦ q₁ s * q₂ s) q t := by
  rw [poissonBracket_fst_phaseWronskian_mul, conformalVariation_apply,
    show deriv (fun s ↦ q₁ s * q₂ s) t = deriv q₁ t * q₂ t + q₁ t * deriv q₂ t from
      (h₁.hasDerivAt.mul h₂.hasDerivAt).deriv]
  field_simp [hm]

private lemma hasDerivAt_zero_of_ev_slope {F L : ℝ → ℝ} {v : ℝ}
    (heq : (fun ε : ℝ ↦ ε⁻¹ • (F (0 + ε) - F 0)) =ᶠ[𝓝[≠] 0] L) (hLc : ContinuousAt L 0)
    (hL0 : L 0 = v) : HasDerivAt F v 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact (show Tendsto L (𝓝[≠] 0) (𝓝 v) by
    simpa [hL0] using hLc.continuousWithinAt.tendsto).congr' heq.symm

/-- Infinitesimal time reparametrization derivative `-conformalVariation X q t` at `ε = 0`. -/
theorem hasDerivAt_reparamPos_of_localInverse {X q : ℝ → ℝ} {t : ℝ} (hX : ContDiffAt ℝ 1 X t)
    (hq : DifferentiableAt ℝ q t) {f_inv : ℝ → ℝ → ℝ} (hf0 : f_inv 0 t = t)
    (hfc : ContinuousAt (fun ε ↦ f_inv ε t) 0)
    (hf_right : ∀ᶠ ε in 𝓝 0, f_inv ε t + ε * X (f_inv ε t) = t) :
    HasDerivAt (fun ε ↦ reparamPos (fun s ↦ s + ε * X s) (f_inv ε) q t)
      (-conformalVariation X q t) 0 := by
  let g : ℝ → ℝ := fun ε ↦ f_inv ε t; have hg0 : g 0 = t := hf0
  obtain ⟨_, u, hu, _, hf'⟩ := contDiffAt_one_iff.mp hX
  have hX_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ X s := by
    filter_upwards [hu] with s hs; exact (hf' s hs).differentiableAt
  have hg_deriv : HasDerivAt g (-X t) 0 := by
    refine hasDerivAt_zero_of_ev_slope ?_
      (continuousAt_neg.comp ((show ContinuousAt X (g 0) by
        rw [hg0]; exact (hX.differentiableAt one_ne_zero).continuousAt).comp hfc)) (by simp [hg0])
    filter_upwards [eventually_mem_nhdsWithin, hf_right.filter_mono nhdsWithin_le_nhds] with
      ε hε0 hε
    have hsub : g (0 + ε) - g 0 = -(ε * X (g ε)) := by simp only [zero_add]; linarith [hg0]
    rw [smul_eq_mul, hsub, mul_neg, inv_mul_cancel_left₀ hε0]; rfl
  have hX'_cont : ContinuousAt (deriv X) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      (hX.continuousAt_fderiv one_ne_zero)
  have hjac : HasDerivAt (fun ε ↦ 1 + ε * deriv X (g ε)) (deriv X t) 0 := by
    refine hasDerivAt_zero_of_ev_slope ?_
      ((show ContinuousAt (deriv X) (g 0) by rw [hg0]; exact hX'_cont).comp hfc) (by simp [hg0])
    filter_upwards [eventually_mem_nhdsWithin] with ε hε0
    simp [zero_add, smul_eq_mul, inv_mul_cancel_left₀ hε0]
  have hsqrt := (hjac.sqrt (by norm_num)).congr_deriv
    (show _ = (1 / 2 : ℝ) * deriv X t by norm_num; ring)
  have hqg := (show HasDerivAt q (deriv q t) (g 0) by
    rw [hg0]; exact hq.hasDerivAt).comp 0 hg_deriv
  refine ((hsqrt.mul hqg).congr_deriv (by
    simp only [Function.comp_apply, hg0, zero_mul, add_zero, Real.sqrt_one,
      conformalVariation_apply]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hfc.tendsto (by rw [hf0]; exact hX_ev)] with ε hε
  have hd : deriv (fun s ↦ s + ε * X s) (g ε) = 1 + ε * deriv X (g ε) :=
    ((hasDerivAt_id (g ε)).add (hε.hasDerivAt.const_mul ε)).deriv
  rw [reparamPos_apply]; dsimp only [g] at hd ⊢; rw [hd]; rfl

/-- Existence of a local inverse family for `s ↦ s + ε * X s` realizing `-conformalVariation`. -/
theorem exists_localInverse_reparamPos_hasDerivAt {X q : ℝ → ℝ} {t : ℝ} (hX : ContDiffAt ℝ 1 X t)
    (hq : DifferentiableAt ℝ q t) :
    ∃ f_inv : ℝ → ℝ → ℝ, (∀ᶠ p : ℝ × ℝ in 𝓝 (0, t),
        f_inv p.1 (p.2 + p.1 * X p.2) = p.2 ∧ f_inv p.1 p.2 + p.1 * X (f_inv p.1 p.2) = p.2) ∧
      f_inv 0 t = t ∧ HasDerivAt (fun ε ↦ reparamPos (fun s ↦ s + ε * X s) (f_inv ε) q t)
        (-conformalVariation X q t) 0 := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + p.1 * X p.2)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1, v.2 + X t * v.1), invFun := fun v ↦ (v.1, v.2 - X t * v.1)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hfst := hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, t))
  have hsnd0 := hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, t))
  have hX_comp := (hX.hasStrictDerivAt_deriv one_ne_zero).hasStrictFDerivAt.comp (0, t) hsnd0
  have hΦ : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, t) :=
    (hfst.prodMk (hsnd0.add (hfst.mul hX_comp))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [L, smul_eq_mul])
  let Ψ := hΦ.localInverse Φ L (0, t)
  let f_inv : ℝ → ℝ → ℝ := fun ε s ↦ (Ψ (ε, s)).2
  have hright : ∀ᶠ y in 𝓝 (0, t), Φ (Ψ y) = y := by simpa [Φ] using hΦ.eventually_right_inverse
  have hf0 : f_inv 0 t = t := congrArg Prod.snd (by simpa [Φ] using hΦ.localInverse_apply_image)
  have hpair : ContinuousAt (fun ε : ℝ ↦ (ε, t)) 0 := continuousAt_id.prodMk continuousAt_const
  have hΨc : ContinuousAt Ψ (0, t) := by simpa [Φ] using hΦ.localInverse_continuousAt
  have hfc : ContinuousAt (fun ε ↦ f_inv ε t) 0 := continuousAt_snd.comp (hΨc.comp_of_eq hpair rfl)
  have hf_right_ev : ∀ᶠ ε in 𝓝 0, f_inv ε t + ε * X (f_inv ε t) = t := by
    filter_upwards [hpair.tendsto hright] with ε hε
    have ⟨h1, h2⟩ := Prod.ext_iff.mp hε; dsimp only [Φ, f_inv] at h1 h2 ⊢; rwa [h1] at h2
  refine ⟨f_inv, ?_, hf0, hasDerivAt_reparamPos_of_localInverse hX hq hf0 hfc hf_right_ev⟩
  filter_upwards [hΦ.eventually_left_inverse, hright] with p hpl hpr
  have ⟨hpr1, hpr2⟩ := Prod.ext_iff.mp hpr; dsimp only [Φ] at hpr1 hpr2
  exact ⟨congrArg Prod.snd hpl, by dsimp only [f_inv]; rwa [hpr1] at hpr2⟩

/-- Variational derivative `δ_X L_ω` of `harmonicLagrangian` along `conformalVariation X q`. -/
noncomputable def harmonicLagrangianVar (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * deriv q t * deriv (conformalVariation X q) t - m * (ω t) ^ 2 * q t * conformalVariation X q t
/-- Definitional unfolding of `harmonicLagrangianVar`. -/
theorem harmonicLagrangianVar_def (m : ℝ) (ω X q : ℝ → ℝ) :
    harmonicLagrangianVar m ω X q = fun t ↦ m * deriv q t * deriv (conformalVariation X q) t -
      m * (ω t) ^ 2 * q t * conformalVariation X q t := by rfl
/-- Pointwise evaluation of `harmonicLagrangianVar`. -/
@[simp] theorem harmonicLagrangianVar_apply (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) :
    harmonicLagrangianVar m ω X q t = m * deriv q t * deriv (conformalVariation X q) t -
      m * (ω t) ^ 2 * q t * conformalVariation X q t := by rfl

/-- `harmonicLagrangianVar` equals the Fréchet derivative of `harmonicLagrangian`. -/
theorem harmonicLagrangianVar_eq_fderiv (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ harmonicLagrangian m ω t z.1 z.2) (q t, deriv q t)
        (conformalVariation X q t, deriv (conformalVariation X q) t) =
      harmonicLagrangianVar m ω X q t := by
  have heq : (fun z : ℝ × ℝ ↦ harmonicLagrangian m ω t z.1 z.2) =
      fun z ↦ (-((1 / 2 : ℝ) * m * (ω t) ^ 2)) * z.1 ^ 2 + ((1 / 2 : ℝ) * m) * z.2 ^ 2 +
        0 * z.1 * z.2 + 0 * z.1 + 0 * z.2 :=
    funext fun _ ↦ by rw [harmonicLagrangian_apply]; ring
  rw [heq, (hasFDerivAt_poly _ _ _ _ _ _).fderiv, harmonicLagrangianVar_apply]
  simp [RCLike.inner_apply]; ring

private lemma hasDerivAt_conformalVariation {X q : ℝ → ℝ} {t : ℝ} (hX : DifferentiableAt ℝ X t)
    (hX' : DifferentiableAt ℝ (deriv X) t) (hq : DifferentiableAt ℝ q t)
    (hq' : DifferentiableAt ℝ (deriv q) t) : HasDerivAt (conformalVariation X q)
      ((1 / 2 : ℝ) * deriv X t * deriv q t + X t * deriv (deriv q) t -
        (1 / 2 : ℝ) * deriv (deriv X) t * q t) t := by
  rw [conformalVariation_def]
  exact ((hX.hasDerivAt.mul hq'.hasDerivAt).sub
    ((hX'.hasDerivAt.const_mul (1 / 2 : ℝ)).mul hq.hasDerivAt)).congr_deriv (by ring)

private lemma hasDerivAt_noetherBoundaryK (m : ℝ) {ω X q : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hX'' : DifferentiableAt ℝ (deriv (deriv X)) t)
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t)
    (hω : DifferentiableAt ℝ ω t) : HasDerivAt (noetherBoundaryK m ω X q)
      ((m / 2) * (deriv X t * deriv q t ^ 2 + 2 * X t * deriv q t * deriv (deriv q) t -
        (1 / 2 : ℝ) * deriv (deriv (deriv X)) t * q t ^ 2 - deriv (deriv X) t * q t * deriv q t -
        (2 * ω t * deriv ω t * X t * q t ^ 2 + ω t ^ 2 * deriv X t * q t ^ 2 +
          2 * ω t ^ 2 * X t * q t * deriv q t))) t := by
  rw [noetherBoundaryK_def]
  have ht1 := hX.hasDerivAt.mul (hq'.hasDerivAt.fun_pow 2)
  have ht2 := (hX''.hasDerivAt.const_mul (1 / 2 : ℝ)).mul (hq.hasDerivAt.fun_pow 2)
  have ht3 := ((hω.hasDerivAt.fun_pow 2).mul hX.hasDerivAt).mul (hq.hasDerivAt.fun_pow 2)
  refine (((ht1.sub ht2).sub ht3).const_mul (m / 2)).congr_deriv ?_
  simp only [Pi.mul_apply, Nat.cast_ofNat]; ring

/-- Fundamental Noether variational identity
`δ_X L_ω = d/dt K_X + (m/4) q² (X''' + 4 ω² X' + 4 ω ω' X)`. -/
theorem harmonicLagrangianVar_eq_deriv_noetherBoundaryK_add (m : ℝ) {ω X q : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hX' : DifferentiableAt ℝ (deriv X) t)
    (hX'' : DifferentiableAt ℝ (deriv (deriv X)) t) (hq : DifferentiableAt ℝ q t)
    (hq' : DifferentiableAt ℝ (deriv q) t) (hω : DifferentiableAt ℝ ω t) :
    harmonicLagrangianVar m ω X q t = deriv (noetherBoundaryK m ω X q) t + (m / 4) * (q t) ^ 2 *
      (iteratedDeriv 3 X t + 4 * (ω t) ^ 2 * deriv X t + 4 * ω t * deriv ω t * X t) := by
  have hid3 : iteratedDeriv 3 X t = deriv (deriv (deriv X)) t := by simp [iteratedDeriv_succ]
  rw [harmonicLagrangianVar_apply, conformalVariation_apply,
    (hasDerivAt_noetherBoundaryK m hX hX'' hq hq' hω).deriv,
    (hasDerivAt_conformalVariation hX hX' hq hq').deriv, hid3]; ring

private lemma hasDerivAt_deriv_mul_hill {I : Set ℝ} (hI : IsOpen I) {ω q₁ q₂ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ I) (h₁ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₁ I)
    (h₂ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₂ I) :
    HasDerivAt (fun u ↦ q₁ u * q₂ u) (deriv q₁ t * q₂ t + q₁ t * deriv q₂ t) t ∧
    HasDerivAt (deriv (fun u ↦ q₁ u * q₂ u))
      (-2 * (ω t) ^ 2 * q₁ t * q₂ t + 2 * deriv q₁ t * deriv q₂ t) t := by
  have hd1 : ∀ s ∈ I, HasDerivAt (fun u ↦ q₁ u * q₂ u) (deriv q₁ s * q₂ s + q₁ s * deriv q₂ s) s :=
    fun s hs ↦ (h₁ s hs).1.hasDerivAt.mul (h₂ s hs).1.hasDerivAt
  have hev1 : deriv (fun u ↦ q₁ u * q₂ u) =ᶠ[𝓝 t]
      fun s ↦ deriv q₁ s * q₂ s + q₁ s * deriv q₂ s := by
    filter_upwards [hI.mem_nhds ht] with s hs; exact (hd1 s hs).deriv
  have hsum := ((h₁ t ht).2.1.hasDerivAt.mul (h₂ t ht).1.hasDerivAt).add
    ((h₁ t ht).1.hasDerivAt.mul (h₂ t ht).2.1.hasDerivAt)
  refine ⟨hd1 t ht, (hsum.congr_of_eventuallyEq hev1).congr_deriv ?_⟩
  rw [h₁.deriv_deriv_eq ht, h₂.deriv_deriv_eq ht]; ring

/-- Any product `q₁ * q₂` of Hill solutions solves the 3rd-order conformal symmetry ODE. -/
theorem conformalSymmetryODE_mul {I : Set ℝ} (hI : IsOpen I) {ω q₁ q₂ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ I) (hω : DifferentiableAt ℝ ω t)
    (h₁ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₁ I)
    (h₂ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₂ I) : let X : ℝ → ℝ := fun s ↦ q₁ s * q₂ s
    iteratedDeriv 3 X t + 4 * (ω t) ^ 2 * deriv X t + 4 * ω t * deriv ω t * X t = 0 := by
  intro X
  have hev2 : deriv (deriv X) =ᶠ[𝓝 t]
      fun s ↦ -2 * (ω s) ^ 2 * q₁ s * q₂ s + 2 * deriv q₁ s * deriv q₂ s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (hasDerivAt_deriv_mul_hill hI hs h₁ h₂).2.deriv
  have htA := (((hω.hasDerivAt.fun_pow 2).const_mul (-2 : ℝ)).mul (h₁ t ht).1.hasDerivAt).mul
    (h₂ t ht).1.hasDerivAt
  have htB := ((h₁ t ht).2.1.hasDerivAt.const_mul (2 : ℝ)).mul (h₂ t ht).2.1.hasDerivAt
  have hd3 := ((htA.add htB).congr_of_eventuallyEq hev2).deriv
  rw [show iteratedDeriv 3 X t = deriv (deriv (deriv X)) t by simp [iteratedDeriv_succ],
    hd3, (hasDerivAt_deriv_mul_hill hI ht h₁ h₂).1.deriv, h₁.deriv_deriv_eq ht,
    h₂.deriv_deriv_eq ht]
  dsimp only [X]; simp only [Pi.mul_apply, Nat.cast_ofNat]; ring

/-- Any square `qₐ ^ 2` of a Hill solution solves the 3rd-order conformal symmetry ODE. -/
theorem conformalSymmetryODE_sq {I : Set ℝ} (hI : IsOpen I) {ω qₐ : ℝ → ℝ} {t : ℝ} (ht : t ∈ I)
    (hω : DifferentiableAt ℝ ω t) (hₐ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) qₐ I) :
    let X : ℝ → ℝ := fun s ↦ qₐ s ^ 2
    iteratedDeriv 3 X t + 4 * (ω t) ^ 2 * deriv X t + 4 * ω t * deriv ω t * X t = 0 := by
  have hsq : (fun s ↦ qₐ s ^ 2) = fun s ↦ qₐ s * qₐ s := funext fun _ ↦ sq _
  simpa only [hsq, sq] using conformalSymmetryODE_mul hI ht hω hₐ hₐ

/-- Conformal Noether charge `Q_X(t) = m * q'(t) * δ_X q(t) - K_X(t)`. -/
noncomputable def noetherCharge (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * deriv q t * conformalVariation X q t - noetherBoundaryK m ω X q t
/-- Definitional unfolding of `noetherCharge`. -/
theorem noetherCharge_def (m : ℝ) (ω X q : ℝ → ℝ) :
    noetherCharge m ω X q = fun t ↦ m * deriv q t * conformalVariation X q t -
      noetherBoundaryK m ω X q t := by rfl
/-- Pointwise evaluation of `noetherCharge`. -/
@[simp] theorem noetherCharge_apply (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) :
    noetherCharge m ω X q t = m * deriv q t * conformalVariation X q t -
      noetherBoundaryK m ω X q t := by rfl

/-- Derivative of `noetherCharge` along an on-shell trajectory `q'' + ω^2 q = 0`. -/
theorem hasDerivAt_noetherCharge (m : ℝ) {ω X q : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hq : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q I) (hX : DifferentiableAt ℝ X t)
    (hX' : DifferentiableAt ℝ (deriv X) t) (hX'' : DifferentiableAt ℝ (deriv (deriv X)) t)
    (hω : DifferentiableAt ℝ ω t) : HasDerivAt (noetherCharge m ω X q) ((m / 4) * (q t) ^ 2 *
      (iteratedDeriv 3 X t + 4 * (ω t) ^ 2 * deriv X t + 4 * ω t * deriv ω t * X t)) t := by
  have hK := hasDerivAt_noetherBoundaryK m hX hX'' (hq t ht).1 (hq t ht).2.1 hω
  have hsub := harmonicLagrangianVar_eq_deriv_noetherBoundaryK_add m hX hX' hX''
    (hq t ht).1 (hq t ht).2.1 hω
  have hp : HasDerivAt (fun s ↦ m * deriv q s * conformalVariation X q s)
      (harmonicLagrangianVar m ω X q t) t :=
    (((hq t ht).2.1.hasDerivAt.const_mul m).mul (hasDerivAt_conformalVariation hX hX'
      (hq t ht).1 (hq t ht).2.1).differentiableAt.hasDerivAt).congr_deriv
      (by rw [hq.deriv_deriv_eq ht, harmonicLagrangianVar_apply]; ring)
  rw [noetherCharge_def]; refine (hp.sub hK).congr_deriv ?_; rw [hK.deriv] at hsub; linarith

/-- Conservation of `noetherCharge` when `X` solves the 3rd-order conformal symmetry ODE. -/
theorem hasDerivAt_noetherCharge_zero (m : ℝ) {ω X q : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hq : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q I) (hX : DifferentiableAt ℝ X t)
    (hX' : DifferentiableAt ℝ (deriv X) t) (hX'' : DifferentiableAt ℝ (deriv (deriv X)) t)
    (hω : DifferentiableAt ℝ ω t)
    (hsym : iteratedDeriv 3 X t + 4 * (ω t) ^ 2 * deriv X t + 4 * ω t * deriv ω t * X t = 0) :
    HasDerivAt (noetherCharge m ω X q) 0 t := by
  simpa only [hsym, mul_zero] using hasDerivAt_noetherCharge m ht hq hX hX' hX'' hω

/-- For `X = q₁ * q₂` with Hill solutions `q₁, q₂`, `noetherCharge` equals `(m / 2) * W₁ * W₂`. -/
theorem noetherCharge_mul_eq_wronskian_mul {I : Set ℝ} (hI : IsOpen I) (m : ℝ)
    {ω q₁ q₂ q : ℝ → ℝ} {t : ℝ} (ht : t ∈ I)
    (h₁ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₁ I)
    (h₂ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) q₂ I) :
    noetherCharge m ω (fun s ↦ q₁ s * q₂ s) q t = (m / 2) * TauCeti.scalarWronskian q₁ (deriv q₁)
      q (deriv q) t * TauCeti.scalarWronskian q₂ (deriv q₂) q (deriv q) t := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_mul_hill hI ht h₁ h₂
  rw [noetherCharge_apply, conformalVariation_apply, noetherBoundaryK_apply, hd1.deriv, hd2.deriv,
    TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply]; ring

/-- For `X = qₐ ^ 2` with Hill solution `qₐ`, `noetherCharge` equals `(m / 2) * Wₐ ^ 2`. -/
theorem noetherCharge_sq_eq_wronskian_sq {I : Set ℝ} (hI : IsOpen I) (m : ℝ) {ω qₐ q : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ I) (hₐ : ODE.IsHillLinearSolOn (fun s ↦ ω s ^ 2) qₐ I) :
    noetherCharge m ω (fun s ↦ qₐ s ^ 2) q t =
      (m / 2) * (TauCeti.scalarWronskian qₐ (deriv qₐ) q (deriv q) t) ^ 2 := by
  have hsq : (fun s ↦ qₐ s ^ 2) = fun s ↦ qₐ s * qₐ s := funext fun _ ↦ sq _
  rw [hsq, noetherCharge_mul_eq_wronskian_mul hI m ht hₐ hₐ]; ring

/-! ### 4. Canonical Wronskian Poisson Brackets and `sl₂(ℝ)` Lie Algebra -/

/-- Canonical Poisson bracket `{W₁, W₂} = (q₁ * q₂' - q₁' * q₂) / m`. -/
theorem poissonBracket_phaseWronskian (q₁ q₁' q₂ q₂' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (phaseWronskian q₁ q₁' m) (phaseWronskian q₂ q₂' m) z = (q₁ * q₂' - q₁' * q₂) / m := by
  rw [pw_poly_eq, pw_poly_eq, poissonBracket_poly]; ring

/-- Poisson bracket `{W₁ * W₂, W₁²} = -(2 * W / m) * W₁²`. -/
theorem poissonBracket_phaseWronskian_mul_sq_left (q₁ q₁' q₂ q₂' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w ↦ phaseWronskian q₁ q₁' m w * phaseWronskian q₂ q₂' m w)
        (fun w ↦ phaseWronskian q₁ q₁' m w ^ 2) z =
      -(2 * (q₁ * q₂' - q₁' * q₂) / m) * (phaseWronskian q₁ q₁' m z) ^ 2 := by
  rw [pw_mul_eq, pw_sq_eq, poissonBracket_poly]; simp only [phaseWronskian_apply]; ring

/-- Poisson bracket `{W₁ * W₂, W₂²} = (2 * W / m) * W₂²`. -/
theorem poissonBracket_phaseWronskian_mul_sq_right (q₁ q₁' q₂ q₂' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w ↦ phaseWronskian q₁ q₁' m w * phaseWronskian q₂ q₂' m w)
        (fun w ↦ phaseWronskian q₂ q₂' m w ^ 2) z =
      (2 * (q₁ * q₂' - q₁' * q₂) / m) * (phaseWronskian q₂ q₂' m z) ^ 2 := by
  rw [pw_mul_eq, pw_sq_eq, poissonBracket_poly]; simp only [phaseWronskian_apply]; ring

/-- Poisson bracket `{W₁², W₂²} = 2 * (2 * W / m) * (W₁ * W₂)`. -/
theorem poissonBracket_phaseWronskian_sq_sq (q₁ q₁' q₂ q₂' m : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket (fun w ↦ phaseWronskian q₁ q₁' m w ^ 2)
        (fun w ↦ phaseWronskian q₂ q₂' m w ^ 2) z = 2 * (2 * (q₁ * q₂' - q₁' * q₂) / m) *
          (phaseWronskian q₁ q₁' m z * phaseWronskian q₂ q₂' m z) := by
  rw [pw_sq_eq, pw_sq_eq, poissonBracket_poly]; simp only [phaseWronskian_apply]; ring

private lemma poissonBracket_quad_eval (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w : ℝ × ℝ ↦ a₁ * w.1 ^ 2 + b₁ * w.2 ^ 2 + c₁ * w.1 * w.2)
        (fun w : ℝ × ℝ ↦ a₂ * w.1 ^ 2 + b₂ * w.2 ^ 2 + c₂ * w.1 * w.2) z =
      (2 * a₁ * c₂ - 2 * c₁ * a₂) * z.1 ^ 2 + (2 * c₁ * b₂ - 2 * b₁ * c₂) * z.2 ^ 2 +
        (4 * a₁ * b₂ - 4 * b₁ * a₂) * z.1 * z.2 := by
  have h := poissonBracket_poly a₁ b₁ c₁ 0 0 a₂ b₂ c₂ 0 0 z
  simp only [zero_mul, add_zero] at h; rw [h]; ring

/-- Homogeneous quadratic phase-space observables on `(ℝ × ℝ, TauCeti.stdSymplecticForm)`
equipped with the canonical symplectic Poisson bracket. -/
structure QuadPhaseFunc where
  /-- Underlying phase-space observable function on `ℝ × ℝ`. -/
  toFun : ℝ × ℝ → ℝ
  /-- Witness that the observable is a homogeneous quadratic polynomial in `(q, p)`. -/
  exists_coeffs : ∃ a b c : ℝ, toFun = fun z ↦ a * z.1 ^ 2 + b * z.2 ^ 2 + c * z.1 * z.2

/-- `FunLike` instance viewing `QuadPhaseFunc` as functions on `ℝ × ℝ`. -/
instance : FunLike QuadPhaseFunc (ℝ × ℝ) ℝ where
  coe F := F.toFun
  coe_injective := fun F G h ↦ by cases F; cases G; simpa using h

/-- Extensionality for `QuadPhaseFunc`. -/
@[ext] theorem QuadPhaseFunc.ext {F G : QuadPhaseFunc} (h : ∀ z : ℝ × ℝ, F z = G z) : F = G :=
  DFunLike.ext F G h

/-- Zero observable in `QuadPhaseFunc`. -/
instance : Zero QuadPhaseFunc where zero := ⟨0, 0, 0, 0, by ext z; simp⟩
/-- Addition of quadratic observables in `QuadPhaseFunc`. -/
instance : Add QuadPhaseFunc where
  add F G := ⟨F.toFun + G.toFun, let ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs
    let ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by ext z; simp [hF, hG]; ring⟩⟩
/-- Negation of quadratic observables in `QuadPhaseFunc`. -/
instance : Neg QuadPhaseFunc where
  neg F := ⟨-F.toFun,
    let ⟨a, b, c, hF⟩ := F.exists_coeffs; ⟨-a, -b, -c, by ext z; simp [hF]; ring⟩⟩
/-- Subtraction of quadratic observables in `QuadPhaseFunc`. -/
instance : Sub QuadPhaseFunc where
  sub F G := ⟨F.toFun - G.toFun, let ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs
    let ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    ⟨a₁ - a₂, b₁ - b₂, c₁ - c₂, by ext z; simp [hF, hG]; ring⟩⟩
/-- Real scalar multiplication on `QuadPhaseFunc`. -/
instance : SMul ℝ QuadPhaseFunc where
  smul r F := ⟨r • F.toFun,
    let ⟨a, b, c, hF⟩ := F.exists_coeffs; ⟨r * a, r * b, r * c, by ext z; simp [hF]; ring⟩⟩

/-- Evaluation of zero in `QuadPhaseFunc`. -/
@[simp] theorem QuadPhaseFunc.zero_apply (z : ℝ × ℝ) : (0 : QuadPhaseFunc) z = 0 := by rfl
/-- Evaluation of addition in `QuadPhaseFunc`. -/
@[simp] theorem QuadPhaseFunc.add_apply (F G : QuadPhaseFunc) (z : ℝ × ℝ) :
    (F + G) z = F z + G z := by rfl
/-- Evaluation of negation in `QuadPhaseFunc`. -/
@[simp] theorem QuadPhaseFunc.neg_apply (F : QuadPhaseFunc) (z : ℝ × ℝ) : (-F) z = -F z := by rfl
/-- Evaluation of subtraction in `QuadPhaseFunc`. -/
@[simp] theorem QuadPhaseFunc.sub_apply (F G : QuadPhaseFunc) (z : ℝ × ℝ) :
    (F - G) z = F z - G z := by rfl
/-- Evaluation of scalar multiplication in `QuadPhaseFunc`. -/
@[simp] theorem QuadPhaseFunc.smul_apply (r : ℝ) (F : QuadPhaseFunc) (z : ℝ × ℝ) :
    (r • F) z = r * F z := by rfl

/-- Additive commutative group structure on `QuadPhaseFunc`. -/
instance : AddCommGroup QuadPhaseFunc :=
  { add_assoc := fun _ _ _ ↦ by ext z; simp [add_assoc],
    zero_add := fun _ ↦ by ext z; simp, add_zero := fun _ ↦ by ext z; simp,
    nsmul := nsmulRec, zsmul := zsmulRec, neg_add_cancel := fun _ ↦ by ext z; simp,
    add_comm := fun _ _ ↦ by ext z; simp [add_comm],
    sub_eq_add_neg := fun _ _ ↦ by ext z; simp [sub_eq_add_neg] }
/-- Real module structure on `QuadPhaseFunc`. -/
instance : Module ℝ QuadPhaseFunc :=
  { one_smul := fun _ ↦ by ext z; simp, mul_smul := fun _ _ _ ↦ by ext z; simp [mul_assoc],
    smul_zero := fun _ ↦ by ext z; simp, smul_add := fun _ _ _ ↦ by ext z; simp [mul_add],
    add_smul := fun _ _ _ ↦ by ext z; simp [add_mul], zero_smul := fun _ ↦ by ext z; simp }

/-- Poisson bracket instance on `QuadPhaseFunc`. -/
noncomputable instance : Bracket QuadPhaseFunc QuadPhaseFunc where
  bracket F G := ⟨(TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket F G, by
    obtain ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs; obtain ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    refine ⟨2 * a₁ * c₂ - 2 * c₁ * a₂, 2 * c₁ * b₂ - 2 * b₁ * c₂, 4 * a₁ * b₂ - 4 * b₁ * a₂, ?_⟩
    ext z; change (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket F.toFun G.toFun z = _
    rw [hF, hG]; exact poissonBracket_quad_eval a₁ b₁ c₁ a₂ b₂ c₂ z⟩

/-- The Lie bracket in `QuadPhaseFunc` is the canonical symplectic Poisson bracket. -/
@[simp] theorem QuadPhaseFunc.lie_apply (F G : QuadPhaseFunc) (z : ℝ × ℝ) :
    ⁅F, G⁆ z = (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket F G z := by rfl

private lemma quadPhaseFunc_bracket_eq {u v : QuadPhaseFunc} {a b c a' b' c' : ℝ}
    (hu : u.toFun = fun w : ℝ × ℝ ↦ a * w.1 ^ 2 + b * w.2 ^ 2 + c * w.1 * w.2)
    (hv : v.toFun = fun w : ℝ × ℝ ↦ a' * w.1 ^ 2 + b' * w.2 ^ 2 + c' * w.1 * w.2) :
    ⁅u, v⁆.toFun = fun w : ℝ × ℝ ↦ (2 * a * c' - 2 * c * a') * w.1 ^ 2 +
      (2 * c * b' - 2 * b * c') * w.2 ^ 2 + (4 * a * b' - 4 * b * a') * w.1 * w.2 := by
  ext w; change (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket u.toFun v.toFun w = _
  rw [hu, hv]; exact poissonBracket_quad_eval a b c a' b' c' w

private lemma lieRing_quad_aux (F G H : QuadPhaseFunc) :
    ⁅F + G, H⁆ = ⁅F, H⁆ + ⁅G, H⁆ ∧ ⁅F, G + H⁆ = ⁅F, G⁆ + ⁅F, H⁆ ∧
      ⁅F, ⁅G, H⁆⁆ = ⁅⁅F, G⁆, H⁆ + ⁅G, ⁅F, H⁆⁆ := by
  obtain ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs; obtain ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
  obtain ⟨a₃, b₃, c₃, hH⟩ := H.exists_coeffs
  have hFG : (F + G).toFun = fun w : ℝ × ℝ ↦ (a₁ + a₂) * w.1 ^ 2 + (b₁ + b₂) * w.2 ^ 2 +
      (c₁ + c₂) * w.1 * w.2 := by ext w; change F.toFun w + G.toFun w = _; rw [hF, hG]; ring
  have hGH : (G + H).toFun = fun w : ℝ × ℝ ↦ (a₂ + a₃) * w.1 ^ 2 + (b₂ + b₃) * w.2 ^ 2 +
      (c₂ + c₃) * w.1 * w.2 := by ext w; change G.toFun w + H.toFun w = _; rw [hG, hH]; ring
  refine ⟨?_, ?_, ?_⟩ <;> ext z
  · change ⁅F + G, H⁆.toFun z = ⁅F, H⁆.toFun z + ⁅G, H⁆.toFun z
    rw [quadPhaseFunc_bracket_eq hFG hH, quadPhaseFunc_bracket_eq hF hH,
      quadPhaseFunc_bracket_eq hG hH]; ring
  · change ⁅F, G + H⁆.toFun z = ⁅F, G⁆.toFun z + ⁅F, H⁆.toFun z
    rw [quadPhaseFunc_bracket_eq hF hGH, quadPhaseFunc_bracket_eq hF hG,
      quadPhaseFunc_bracket_eq hF hH]; ring
  · change ⁅F, ⁅G, H⁆⁆.toFun z = ⁅⁅F, G⁆, H⁆.toFun z + ⁅G, ⁅F, H⁆⁆.toFun z
    rw [quadPhaseFunc_bracket_eq hF (quadPhaseFunc_bracket_eq hG hH),
      quadPhaseFunc_bracket_eq (quadPhaseFunc_bracket_eq hF hG) hH,
      quadPhaseFunc_bracket_eq hG (quadPhaseFunc_bracket_eq hF hH)]; ring

/-- Lie ring structure on `QuadPhaseFunc`. -/
noncomputable instance : LieRing QuadPhaseFunc where
  add_lie F G H := by exact (lieRing_quad_aux F G H).1
  lie_add F G H := by exact (lieRing_quad_aux F G H).2.1
  lie_self F := by ext z; simp [TauCeti.SymplecticForm.poissonBracket_self]
  leibniz_lie F G H := by exact (lieRing_quad_aux F G H).2.2

/-- Real Lie algebra structure on `QuadPhaseFunc`. -/
noncomputable instance : LieAlgebra ℝ QuadPhaseFunc where
  lie_smul r F G := by
    ext z; exact TauCeti.SymplecticForm.poissonBracket_const_mul_right _ F.toFun r G.toFun z

/-- The squared linear Wronskian `Wₐ²` realized in `QuadPhaseFunc`. -/
noncomputable def phaseWronskianSqQuad (qₐ qₐ' m : ℝ) : QuadPhaseFunc :=
  ⟨fun z ↦ phaseWronskian qₐ qₐ' m z ^ 2, ⟨qₐ' ^ 2, (qₐ / m) ^ 2, -(2 * qₐ' * (qₐ / m)),
    by ext z; rw [phaseWronskian_apply]; ring⟩⟩
/-- Pointwise evaluation of `phaseWronskianSqQuad`. -/
@[simp] theorem phaseWronskianSqQuad_apply (qₐ qₐ' m : ℝ) (z : ℝ × ℝ) :
    phaseWronskianSqQuad qₐ qₐ' m z = phaseWronskian qₐ qₐ' m z ^ 2 := by rfl

/-- The product of linear Wronskians `W₁ * W₂` realized in `QuadPhaseFunc`. -/
noncomputable def phaseWronskianProdQuad (q₁ q₁' q₂ q₂' m : ℝ) : QuadPhaseFunc :=
  ⟨fun z ↦ phaseWronskian q₁ q₁' m z * phaseWronskian q₂ q₂' m z,
    ⟨q₁' * q₂', (q₁ / m) * (q₂ / m), -(q₁' * (q₂ / m) + q₂' * (q₁ / m)),
      by ext z; simp only [phaseWronskian_apply]; ring⟩⟩
/-- Pointwise evaluation of `phaseWronskianProdQuad`. -/
@[simp] theorem phaseWronskianProdQuad_apply (q₁ q₁' q₂ q₂' m : ℝ) (z : ℝ × ℝ) :
    phaseWronskianProdQuad q₁ q₁' q₂ q₂' m z =
      phaseWronskian q₁ q₁' m z * phaseWronskian q₂ q₂' m z := by rfl

private lemma quad_bracket_smul (r s : ℝ) (F G : QuadPhaseFunc) (z : ℝ × ℝ) :
    ⁅r • F, s • G⁆ z = r * s * (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket F G z := by
  change (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket (fun w ↦ r * F w)
    (fun w ↦ s * G w) z = _
  rw [TauCeti.SymplecticForm.poissonBracket_const_mul_left,
    TauCeti.SymplecticForm.poissonBracket_const_mul_right]; ring

/-- Rescaled quadratic Wronskians form an `IsSl2Triple` in `QuadPhaseFunc` when `m ≠ 0` and
`W ≠ 0`. -/
theorem isSl2Triple_phaseWronskian {q₁ q₁' q₂ q₂' m : ℝ} (hm : m ≠ 0)
    (hW : q₁ * q₂' - q₁' * q₂ ≠ 0) :
    let W := q₁ * q₂' - q₁' * q₂
    IsSl2Triple
      ((m / W) • phaseWronskianProdQuad q₁ q₁' q₂ q₂' m)
      (-(m / (2 * W)) • phaseWronskianSqQuad q₂ q₂' m)
      ((m / (2 * W)) • phaseWronskianSqQuad q₁ q₁' m) := by
  intro W
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hh
    have hz (z : ℝ × ℝ) : (q₁ * (z.2 / m) - q₁' * z.1) * (q₂ * (z.2 / m) - q₂' * z.1) = 0 :=
      (mul_eq_zero.mp <| by simpa using DFunLike.congr_fun hh z).resolve_left (div_ne_zero hm hW)
    have h10 := hz (1, 0); have h0m := hz (0, m); have h1m := hz (1, m)
    simp only [zero_div, mul_zero, zero_sub, mul_one, div_self hm, sub_zero] at h10 h0m h1m
    have hWsq : W ^ 2 = 0 := by
      rw [show W ^ 2 = (q₁ * q₂' + q₁' * q₂) ^ 2 - 4 * (q₁ * q₂) * (q₁' * q₂') by
        dsimp only [W]; ring, show q₁ * q₂' + q₁' * q₂ = 0 by linarith, h0m,
        show q₁' * q₂' = 0 by linarith]; norm_num
    exact hW (sq_eq_zero_iff.mp hWsq)
  · ext z; rw [quad_bracket_smul]
    change _ * (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
      (fun w ↦ phaseWronskian q₂ q₂' m w ^ 2) (fun w ↦ phaseWronskian q₁ q₁' m w ^ 2) z = _
    rw [← TauCeti.SymplecticForm.neg_poissonBracket, poissonBracket_phaseWronskian_sq_sq]
    simp only [QuadPhaseFunc.smul_apply, phaseWronskianProdQuad_apply, W]; field_simp [hm, hW]
  · ext z; rw [two_smul, quad_bracket_smul]
    change _ * (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
      (fun w ↦ phaseWronskian q₁ q₁' m w * phaseWronskian q₂ q₂' m w)
      (fun w ↦ phaseWronskian q₂ q₂' m w ^ 2) z = _
    rw [poissonBracket_phaseWronskian_mul_sq_right]; simp only [QuadPhaseFunc.add_apply,
      QuadPhaseFunc.smul_apply, phaseWronskianSqQuad_apply, W]; field_simp [hm, hW]; ring
  · ext z; rw [two_smul, quad_bracket_smul]
    change _ * (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
      (fun w ↦ phaseWronskian q₁ q₁' m w * phaseWronskian q₂ q₂' m w)
      (fun w ↦ phaseWronskian q₁ q₁' m w ^ 2) z = _
    rw [poissonBracket_phaseWronskian_mul_sq_left]; simp only [QuadPhaseFunc.neg_apply,
      QuadPhaseFunc.add_apply, QuadPhaseFunc.smul_apply, phaseWronskianSqQuad_apply, W]
    field_simp [hm, hW]; ring

/-- Non-vacuity witness for `isSl2Triple_phaseWronskian` on `ω = 0, q₁ = 1, q₂ = id, m = 1`. -/
theorem isSl2Triple_phaseWronskian_free_witness :
    let q₁ : ℝ → ℝ := fun _ ↦ 1; let q₂ : ℝ → ℝ := id
    let W := TauCeti.scalarWronskian q₁ (deriv q₁) q₂ (deriv q₂) 0
    ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) q₁ Set.univ ∧
      ODE.IsHillLinearSolOn (fun _ ↦ (0 : ℝ) ^ 2) q₂ Set.univ ∧ W = 1 ∧
      IsSl2Triple
        ((1 / W) • phaseWronskianProdQuad (q₁ 0) (deriv q₁ 0) (q₂ 0) (deriv q₂ 0) 1)
        (-(1 / (2 * W)) • phaseWronskianSqQuad (q₂ 0) (deriv q₂ 0) 1)
        ((1 / (2 * W)) • phaseWronskianSqQuad (q₁ 0) (deriv q₁ 0) 1) := by
  intro q₁ q₂ W; obtain ⟨hq₁, hq₂, hW⟩ := free_basis_isHillLinearSol
  refine ⟨hq₁, hq₂, hW, ?_⟩
  simpa only [W, TauCeti.scalarWronskian_apply] using isSl2Triple_phaseWronskian
    (q₁ := q₁ 0) (q₁' := deriv q₁ 0) (q₂ := q₂ 0) (q₂' := deriv q₂ 0) (m := 1)
    one_ne_zero (by simp [q₁, q₂, deriv_id'])

end Papers.arxiv_2212_09442
