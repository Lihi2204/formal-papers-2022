module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic
public import Papers.arxiv_2202_05634.FiniteSpeed
public import Papers.arxiv_2202_05634.SobolevBridge

import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMaximal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Maximal `H²` Cauchy Well-Posedness for Relaxed Compressible Navier–Stokes

Formalizes Lemma 2.1 of Johannes Bärlin, *Blow-up of solutions to
relaxed compressible Navier–Stokes equations in divergence form* (`arXiv:2202.05634v1`), under
standard Lean axioms via Friedrichs symmetrization and the Kato–Majda quasilinear symmetric
hyperbolic well-posedness and continuation theorem
(`TauCeti.katoMajda_quasilinear_symmetricHyperbolic`).

## Main declarations

* `IsH2SolOn`, `isH2SolOn_iff`: classical `H²(ℝ)` solution predicate on `[0, T) × ℝ`.
* `IsH2SolOn.isC1BoundedSolOn`: embedding of `H²` solutions into `C¹_b` solutions (`FiniteSpeed`).
* `stateDomain`, `mem_stateDomain_iff`, `relaxedA0`, `relaxedA1`, `relaxedF`,
  `isSmoothQuasilinearSymmetricHyperbolic_relaxed`: complexified Friedrichs symmetrized quasilinear
  symmetric hyperbolic system on `𝒪 = {w : Fin 3 → ℂ | 0 < ρ_bar + (w 0).re}`.
* `cauchy_maximal_h2_solution`: existence, uniqueness, and maximality of the `H²` Cauchy solution
  on a maximal time interval `[0, T)` (`T ∈ (0, ∞]`).

## Source correspondence

* `main.tex`, lines 157–174:
  `IsH2SolOn`, `cauchy_maximal_h2_solution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_05634

open Filter MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace Matrix SchwartzMap Topology
  ZeroAtInfty

private abbrev Coord1 := TauCeti.CoordinateSpace 1
private abbrev W2R := TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2
private abbrev W1R := TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2

private lemma hfinR2 : Module.finrank ℝ ℝ < 2 * 2 := by simp
private lemma hfinR1 : Module.finrank ℝ ℝ < 2 * 1 := by simp
private lemma hfinC2 : Module.finrank ℝ Coord1 < 2 * (2 : ℝ) := by
  rw [finrank_euclideanSpace_fin]; norm_num
private lemma hfinC1 : Module.finrank ℝ Coord1 < 2 * (1 : ℝ) := by
  rw [finrank_euclideanSpace_fin]; norm_num
private lemma hfinC2Sub1 : Module.finrank ℝ Coord1 < 2 * ((2 : ℝ) - 1) := by
  rw [finrank_euclideanSpace_fin]; norm_num

private abbrev toZB2 : H^{2}(Coord1, ℂ) →L[ℂ] C₀(Coord1, ℂ) :=
  BesselPotentialSpace.toZeroAtInftyCLM hfinC2
private abbrev toZB1 : H^{1}(Coord1, ℂ) →L[ℂ] C₀(Coord1, ℂ) :=
  BesselPotentialSpace.toZeroAtInftyCLM hfinC1
private abbrev toZB2Sub1 : H^{(2 : ℝ) - 1}(Coord1, ℂ) →L[ℂ] C₀(Coord1, ℂ) :=
  BesselPotentialSpace.toZeroAtInftyCLM hfinC2Sub1
private abbrev cast2Sub1To1 : H^{(2 : ℝ) - 1}(Coord1, ℂ) →L[ℂ] H^{1}(Coord1, ℂ) :=
  BesselPotentialSpace.inclusion (by norm_num)
private abbrev cast1To2Sub1 : H^{1}(Coord1, ℂ) →L[ℂ] H^{(2 : ℝ) - 1}(Coord1, ℂ) :=
  BesselPotentialSpace.inclusion (by norm_num)

/-! ### `H²` solution predicate and `C¹_b` bridge -/

/-- Classical `H²` solution `(ρ, u, S)` of the relaxed compressible Navier–Stokes system on
`[0, T) × ℝ` with `(ρ - ρ_bar, u, S) ∈ C⁰([0, T), H²(ℝ)) ∩ C¹([0, T), H¹(ℝ))` and strictly
positive density `ρ > 0`. -/
structure IsH2SolOn (γ τ ρ_bar : ℝ) (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ) : Prop where
  pos_T : (0 : WithTop ℝ) < T
  rho_c0_h2 : MemC0H2 T (fun t x ↦ ρ t x - ρ_bar)
  rho_c1_h1 : MemC1H1 T (fun t x ↦ ρ t x - ρ_bar)
  u_c0_h2 : MemC0H2 T u
  u_c1_h1 : MemC1H1 T u
  S_c0_h2 : MemC0H2 T S
  S_c1_h1 : MemC1H1 T S
  rho_pos : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ, 0 < ρ t x
  mass_eq : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
    timeDerivWithin (TauCeti.quasilinearTimeDom T) ρ t x +
      spaceDeriv (fun s y ↦ ρ s y * u s y) t x = 0
  momentum_eq : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
    ρ t x * timeDerivWithin (TauCeti.quasilinearTimeDom T) u t x +
      ρ t x * u t x * spaceDeriv u t x +
      spaceDeriv (fun s y ↦ ρ s y ^ γ) t x = spaceDeriv S t x
  relax_eq : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
    τ * ρ t x * (timeDerivWithin (TauCeti.quasilinearTimeDom T) S t x +
      u t x * spaceDeriv S t x) - spaceDeriv u t x = -S t x

/-- Definitional characterization of `IsH2SolOn`. -/
@[grind =] theorem isH2SolOn_iff (γ τ ρ_bar : ℝ) (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ) :
    IsH2SolOn γ τ ρ_bar T ρ u S ↔
      (0 : WithTop ℝ) < T ∧
      MemC0H2 T (fun t x ↦ ρ t x - ρ_bar) ∧
      MemC1H1 T (fun t x ↦ ρ t x - ρ_bar) ∧
      MemC0H2 T u ∧ MemC1H1 T u ∧ MemC0H2 T S ∧ MemC1H1 T S ∧
      (∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ, 0 < ρ t x) ∧
      (∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
        timeDerivWithin (TauCeti.quasilinearTimeDom T) ρ t x +
          spaceDeriv (fun s y ↦ ρ s y * u s y) t x = 0) ∧
      (∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
        ρ t x * timeDerivWithin (TauCeti.quasilinearTimeDom T) u t x +
          ρ t x * u t x * spaceDeriv u t x +
          spaceDeriv (fun s y ↦ ρ s y ^ γ) t x = spaceDeriv S t x) ∧
      (∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
        τ * ρ t x * (timeDerivWithin (TauCeti.quasilinearTimeDom T) S t x +
          u t x * spaceDeriv S t x) - spaceDeriv u t x = -S t x) :=
  ⟨fun h ↦ ⟨h.pos_T, h.rho_c0_h2, h.rho_c1_h1, h.u_c0_h2, h.u_c1_h1, h.S_c0_h2, h.S_c1_h1,
      h.rho_pos, h.mass_eq, h.momentum_eq, h.relax_eq⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

private lemma uniqueDiffOn_timeDom {T : WithTop ℝ} :
    UniqueDiffOn ℝ (TauCeti.quasilinearTimeDom T) := by
  cases T with
  | top =>
    rw [show TauCeti.quasilinearTimeDom ⊤ = Set.Ici (0 : ℝ) by
      ext t; simp [TauCeti.mem_quasilinearTimeDom_iff]]
    exact uniqueDiffOn_Ici 0
  | coe T₀ =>
    rw [show TauCeti.quasilinearTimeDom (T₀ : WithTop ℝ) = Set.Ico (0 : ℝ) T₀ by
      ext t; simp [TauCeti.mem_quasilinearTimeDom_iff]]
    exact uniqueDiffOn_Ico 0 T₀

private lemma derivWithin_sub_const_eq {D : Set ℝ} {f : ℝ → ℝ} {c t : ℝ}
    (hud : UniqueDiffWithinAt ℝ D t) :
    derivWithin (fun s ↦ f s - c) D t = derivWithin f D t := by
  by_cases hd : DifferentiableWithinAt ℝ f D t
  · exact (hd.hasDerivWithinAt.sub_const c).derivWithin hud
  · have hnd : ¬ DifferentiableWithinAt ℝ (fun s ↦ f s - c) D t := fun h ↦
      hd (by simpa [sub_add_cancel] using h.add_const c)
    rw [derivWithin_zero_of_not_differentiableWithinAt hd,
      derivWithin_zero_of_not_differentiableWithinAt hnd]

/-- Every `H²` solution is a classical `C¹_b` solution on `[0, T) × ℝ`. -/
theorem IsH2SolOn.isC1BoundedSolOn {γ τ ρ_bar : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (h : IsH2SolOn γ τ ρ_bar T ρ u S) : IsC1BoundedSolOn γ τ T ρ u S := by
  have hdom : TauCeti.quasilinearTimeDom T = {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} :=
    TauCeti.quasilinearTimeDom_def T
  obtain ⟨hρ_cd, hρ_bd⟩ := contDiffOn_and_bounded_of_memC0H2_memC1H1 h.rho_c0_h2 h.rho_c1_h1
  obtain ⟨hu_cd, hu_bd⟩ := contDiffOn_and_bounded_of_memC0H2_memC1H1 h.u_c0_h2 h.u_c1_h1
  obtain ⟨hS_cd, hS_bd⟩ := contDiffOn_and_bounded_of_memC0H2_memC1H1 h.S_c0_h2 h.S_c1_h1
  rw [hdom] at hρ_cd hu_cd hS_cd
  refine ⟨h.pos_T, ?_, hu_cd, hS_cd, hdom ▸ h.rho_pos, ?_, hdom ▸ h.mass_eq, hdom ▸ h.momentum_eq,
    hdom ▸ h.relax_eq⟩
  · have heq : Function.uncurry ρ = fun p ↦ Function.uncurry (fun t x ↦ ρ t x - ρ_bar) p + ρ_bar :=
      funext fun ⟨t, x⟩ ↦ by simp [Function.uncurry]
    rw [heq]
    exact hρ_cd.add contDiffOn_const
  · intro t₀ ht₀
    have ht₀' : t₀ ∈ TauCeti.quasilinearTimeDom T := hdom.symm ▸ ht₀
    obtain ⟨Mρ, hMρ, hρ_le⟩ := hρ_bd t₀ ht₀'
    obtain ⟨Mu, hMu, hu_le⟩ := hu_bd t₀ ht₀'
    obtain ⟨MS, hMS, hS_le⟩ := hS_bd t₀ ht₀'
    let M : ℝ := max (Mρ + |ρ_bar|) (max Mu MS)
    refine ⟨M, le_trans (add_nonneg hMρ (abs_nonneg _)) (le_max_left _ _), fun s hs x ↦ ?_⟩
    have hs_dom : s ∈ TauCeti.quasilinearTimeDom T :=
      TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht₀.2⟩
    obtain ⟨hρ0, hρt, hρx⟩ := hρ_le s hs x
    obtain ⟨hu0, hut, hux⟩ := hu_le s hs x
    obtain ⟨hS0, hSt, hSx⟩ := hS_le s hs x
    have hMρ_le : Mρ ≤ M :=
      (le_add_of_nonneg_right (abs_nonneg ρ_bar)).trans (le_max_left _ _)
    have hMu_le : Mu ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hMS_le : MS ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hρ_abs : |ρ s x| ≤ M := by
      calc |ρ s x| = |(ρ s x - ρ_bar) + ρ_bar| := by ring_nf
        _ ≤ |ρ s x - ρ_bar| + |ρ_bar| := abs_add_le _ _
        _ ≤ Mρ + |ρ_bar| := by linarith
        _ ≤ M := le_max_left _ _
    have hρt_eq : timeDerivWithin (TauCeti.quasilinearTimeDom T) ρ s x =
        derivWithin (fun r ↦ ρ r x - ρ_bar) (TauCeti.quasilinearTimeDom T) s :=
      (derivWithin_sub_const_eq (uniqueDiffOn_timeDom s hs_dom)).symm
    have hρx_eq : spaceDeriv ρ s x = deriv (fun y ↦ ρ s y - ρ_bar) x :=
      (deriv_sub_const ρ_bar).symm
    refine ⟨hρ_abs, hu0.trans hMu_le, hS0.trans hMS_le, ?_, ?_, ?_, ?_,
      hux.trans hMu_le, hSx.trans hMS_le⟩
    · rw [← hdom, hρt_eq]; exact hρt.trans hMρ_le
    · rw [← hdom, timeDerivWithin_def]; exact hut.trans hMu_le
    · rw [← hdom, timeDerivWithin_def]; exact hSt.trans hMS_le
    · rw [hρx_eq]; exact hρx.trans hMρ_le

/-! ### Complexified Friedrichs symmetrized quasilinear hyperbolic system -/

/-- Open complex state domain `𝒪 = {w : Fin 3 → ℂ | 0 < ρ_bar + (w 0).re}`. -/
@[expose, nolint defsWithUnderscore]
def stateDomain (ρ_bar : ℝ) : Set (Fin 3 → ℂ) := {w | 0 < ρ_bar + (w 0).re}

/-- Membership characterization for `stateDomain`. -/
@[simp, grind =] theorem mem_stateDomain_iff (ρ_bar : ℝ) (w : Fin 3 → ℂ) :
    w ∈ stateDomain ρ_bar ↔ 0 < ρ_bar + (w 0).re := Iff.rfl

/-- Complexified Friedrichs symmetrized time-derivative matrix `𝒜₀(w)`. -/
@[expose, nolint defsWithUnderscore]
def relaxedA0 (γ τ ρ_bar : ℝ) (w : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (symmetrizedA0 γ τ (ρ_bar + (w 0).re)).map Complex.ofReal

/-- Complexified Friedrichs symmetrized spatial flux matrix `𝒜₁(w)`. -/
@[expose, nolint defsWithUnderscore]
def relaxedA1 (γ τ ρ_bar : ℝ) (_ : Fin 1) (w : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (symmetrizedA1 γ τ (ρ_bar + (w 0).re) (w 1).re).map Complex.ofReal

/-- Complexified linear relaxation reaction term `ℱ(w) = (0, 0, -w₂)`. -/
@[expose, nolint defsWithUnderscore]
def relaxedF (w : Fin 3 → ℂ) : Fin 3 → ℂ := ![0, 0, -(w 2)]

private lemma isHermitian_map_ofReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (hA.apply i j)

private lemma contDiffOn_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun w ↦ (f w : ℂ)) s :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

/-- The complexified Friedrichs symmetrized relaxed compressible Navier–Stokes system is a smooth
quasilinear symmetric hyperbolic system on `stateDomain ρ_bar`. -/
theorem isSmoothQuasilinearSymmetricHyperbolic_relaxed {γ τ ρ_bar : ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    TauCeti.IsSmoothQuasilinearSymmetricHyperbolic (stateDomain ρ_bar)
      (relaxedA0 γ τ ρ_bar) (relaxedA1 γ τ ρ_bar) relaxedF := by
  rw [TauCeti.isSmoothQuasilinearSymmetricHyperbolic_iff]
  have hρ_fn : ContDiff ℝ ∞ (fun w : Fin 3 → ℂ ↦ ρ_bar + (w 0).re) :=
    contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℂ) 0))
  have hu_fn : ContDiff ℝ ∞ (fun w : Fin 3 → ℂ ↦ (w 1).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℂ) 1)
  have hpow : ∀ p : ℝ, ContDiffOn ℝ ∞ (fun w : Fin 3 → ℂ ↦ (ρ_bar + (w 0).re) ^ p)
      (stateDomain ρ_bar) := fun p ↦
    hρ_fn.contDiffOn.rpow_const_of_ne fun w hw ↦ (mem_stateDomain_iff ρ_bar w |>.mp hw).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_Ioi.preimage hρ_fn.continuous
  · simp [mem_stateDomain_iff, hρ]
  · intro α β
    rcases fin3_cases α with rfl | rfl | rfl <;> rcases fin3_cases β with rfl | rfl | rfl <;>
      simp only [relaxedA0, Matrix.map_apply, symmetrizedA0_apply, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.isValue, Fin.reduceEq, Complex.ofReal_zero]
    · exact contDiffOn_ofReal_comp (contDiffOn_const.mul (hpow (γ - 2)))
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_ofReal_comp hρ_fn.contDiffOn
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_ofReal_comp (contDiffOn_const.mul hρ_fn.contDiffOn)
  · intro _ α β
    rcases fin3_cases α with rfl | rfl | rfl <;> rcases fin3_cases β with rfl | rfl | rfl <;>
      simp only [relaxedA1, Matrix.map_apply, symmetrizedA1_apply, Fin.isValue,
        Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one]
    · exact contDiffOn_ofReal_comp ((contDiffOn_const.mul (hpow (γ - 2))).mul hu_fn.contDiffOn)
    · exact contDiffOn_ofReal_comp (contDiffOn_const.mul (hpow (γ - 1)))
    · exact contDiffOn_const
    · exact contDiffOn_ofReal_comp (contDiffOn_const.mul (hpow (γ - 1)))
    · exact contDiffOn_ofReal_comp (hρ_fn.contDiffOn.mul hu_fn.contDiffOn)
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_ofReal_comp
        ((contDiffOn_const.mul hρ_fn.contDiffOn).mul hu_fn.contDiffOn)
  · refine contDiffOn_pi.mpr fun i ↦ ?_
    rcases fin3_cases i with rfl | rfl | rfl
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℂ) 2).neg.contDiffOn
  · ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [relaxedF]
  · intro w hw
    refine ⟨isHermitian_map_ofReal (symmetrizedA0_isSymm γ τ _),
      fun _ ↦ isHermitian_map_ofReal (symmetrizedA1_isSymm γ τ _ _), fun v hv ↦ ?_⟩
    set r : ℝ := ρ_bar + (w 0).re
    have hr : 0 < r := hw
    have hterm : ∀ (a : ℝ) (z : ℂ), (star z * ((a : ℂ) * z)).re = a * ‖z‖ ^ 2 := fun a z ↦ by
      rw [show star z * ((a : ℂ) * z) = (a : ℂ) * (starRingEnd ℂ z * z) by simp; ring,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hquad : (dotProduct (star v) ((relaxedA0 γ τ ρ_bar w).mulVec v)).re =
        γ * r ^ (γ - 2) * ‖v 0‖ ^ 2 + r * ‖v 1‖ ^ 2 + τ * r * ‖v 2‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, relaxedA0, Matrix.map_apply,
        symmetrizedA0_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.ofReal_zero, zero_mul, add_zero, zero_add, Pi.star_apply, Complex.add_re]
      rw [hterm, hterm, hterm]
    rw [hquad]
    have h0 : 0 < γ * r ^ (γ - 2) := mul_pos (by linarith) (Real.rpow_pos_of_pos hr _)
    have h2 : 0 < τ * r := mul_pos hτ hr
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hni : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    rcases fin3_cases i with rfl | rfl | rfl
    · linarith [mul_pos h0 hni, mul_nonneg hr.le (sq_nonneg ‖v 1‖),
        mul_nonneg h2.le (sq_nonneg ‖v 2‖)]
    · linarith [mul_nonneg h0.le (sq_nonneg ‖v 0‖), mul_pos hr hni,
        mul_nonneg h2.le (sq_nonneg ‖v 2‖)]
    · linarith [mul_nonneg h0.le (sq_nonneg ‖v 0‖), mul_nonneg hr.le (sq_nonneg ‖v 1‖),
        mul_pos h2 hni]

/-! ### Private Bessel-potential and Sobolev bridge helpers -/

private lemma toZB2_eq_toZB1 (z : H^{2}(Coord1, ℂ)) (y : Coord1) :
    toZB2 z y = toZB1 (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z) y := by
  have h1 := BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC1
    (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z)
  rw [BesselPotentialSpace.inclusion_inclusion] at h1
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure Coord1) (toZB2 z).continuous
    (toZB1 (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z)).continuous).mp
    ((BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC2 z).symm.trans h1)) y

private lemma toZB2Sub1_eq_toZB1 (z : H^{(2 : ℝ) - 1}(Coord1, ℂ)) (y : Coord1) :
    toZB2Sub1 z y = toZB1 (cast2Sub1To1 z) y := by
  have h1 := BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC1 (cast2Sub1To1 z)
  rw [BesselPotentialSpace.inclusion_inclusion] at h1
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure Coord1) (toZB2Sub1 z).continuous
    (toZB1 (cast2Sub1To1 z)).continuous).mp
    ((BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC2Sub1 z).symm.trans h1)) y

private lemma toZB2_wkp2ToBesselL (w : W2R) (y : Coord1) :
    toZB2 (wkp2ToBesselL w) y =
      (TauCeti.Wkp.toZeroAtInfty hfinR2 w (coordOneEquiv.symm y) : ℂ) := by
  have h := sobolevVectorRep_wkp2ToBesselL w (coordOneEquiv.symm y)
  simpa only [TauCeti.sobolevVectorRep_apply, LinearIsometryEquiv.apply_symm_apply] using h

private lemma toZB1_wkp1ToBesselL (w₁ : W1R) (y : Coord1) :
    toZB1 (wkp1ToBesselL w₁) y =
      (TauCeti.Wkp.toZeroAtInfty hfinR1 w₁ (coordOneEquiv.symm y) : ℂ) := by
  have hre : (toZB1 (wkp1ToBesselL w₁) y).re =
      TauCeti.Wkp.toZeroAtInfty hfinR1 w₁ (coordOneEquiv.symm y) := by
    have h := toZeroAtInfty_bessel1ToWkpL (wkp1ToBesselL w₁) (coordOneEquiv.symm y)
    rw [bessel1ToWkpL_wkp1ToBesselL, LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm
  have him : (toZB1 (wkp1ToBesselL w₁) y).im = 0 := by
    let f : H^{1}(Coord1, ℂ) → ℝ := fun z ↦ (toZB1 (wkp1ToBesselL (bessel1ToWkpL z)) y).im
    have hf_cont : Continuous f :=
      Complex.continuous_im.comp ((BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
        ((ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp toZB1.continuous).comp
          (wkp1ToBesselL.continuous.comp bessel1ToWkpL.continuous)))
    have hf_eq : f = fun _ ↦ (0 : ℝ) :=
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := Coord1) (F := ℂ) (p := 2) 1
        ENNReal.ofNat_ne_top).equalizer hf_cont continuous_const <| funext fun φ ↦ by
        let z₂ := SchwartzMap.toBesselPotentialSpaceCLM (E := Coord1) (F := ℂ) 2 2 φ
        dsimp only [Function.comp_apply, f]
        rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (by norm_num : (1 : ℝ) ≤ 2),
          ← h2ToH1L_bessel2ToWkpL z₂, ← inclusion_wkp2ToBesselL, ← toZB2_eq_toZB1,
          toZB2_wkp2ToBesselL, Complex.ofReal_im]
    have hval := congrFun hf_eq (wkp1ToBesselL w₁)
    dsimp only [f] at hval
    rwa [bessel1ToWkpL_wkp1ToBesselL] at hval
  exact Complex.ext hre him

private lemma toZeroAtInfty_h2ToH1L_apply (w : W2R) (x : ℝ) :
    TauCeti.Wkp.toZeroAtInfty hfinR1 (TauCeti.h2ToH1L w) x =
      TauCeti.Wkp.toZeroAtInfty hfinR2 w x := by
  have h1 := toZeroAtInfty_bessel1ToWkpL (wkp1ToBesselL (TauCeti.h2ToH1L w)) x
  rw [bessel1ToWkpL_wkp1ToBesselL, ← inclusion_wkp2ToBesselL] at h1
  rw [h1, ← toZB2_eq_toZB1, toZB2_wkp2ToBesselL, LinearIsometryEquiv.symm_apply_apply,
    Complex.ofReal_re]

private lemma isQuasilinearSol_mono {d M : ℕ} {T₁ T₂ : WithTop ℝ} {s : ℝ}
    {𝒪 : Set (Fin M → ℂ)} {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    {U₀ : Fin M → H^{s}(TauCeti.CoordinateSpace d, ℂ)}
    {U : ℝ → Fin M → H^{s}(TauCeti.CoordinateSpace d, ℂ)}
    (hsol : TauCeti.IsQuasilinearSymmetricHyperbolicSolution T₁ s 𝒪 𝒜₀ 𝒜 ℱ U₀ U)
    (hT₂_pos : (0 : WithTop ℝ) < T₂) (hT₂_le : T₂ ≤ T₁) :
    TauCeti.IsQuasilinearSymmetricHyperbolicSolution T₂ s 𝒪 𝒜₀ 𝒜 ℱ U₀ U := by
  have hsub : TauCeti.quasilinearTimeDom T₂ ⊆ TauCeti.quasilinearTimeDom T₁ := fun t ht ↦ by
    rw [TauCeti.mem_quasilinearTimeDom_iff] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hT₂_le⟩
  rw [TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff] at hsol ⊢
  obtain ⟨hs, dtU, _, hUc, hdtUc, hderiv, hU0, hC1, hpt, hpde⟩ := hsol
  exact ⟨hs, dtU, hT₂_pos, hUc.mono hsub, hdtUc.mono hsub,
    fun t ht α ↦ (hderiv t (hsub ht) α).mono hsub, hU0,
    hC1.mono (Set.prod_mono hsub Subset.rfl),
    fun t ht y ↦ ⟨(hpt t (hsub ht) y).1, (hpt t (hsub ht) y).2.1,
      fun α ↦ ((hpt t (hsub ht) y).2.2 α).mono hsub⟩,
    fun t ht y α ↦ hpde t (hsub ht) y α⟩

/-! ### Extracting `IsH2SolOn` from a Kato–Majda solution -/

private lemma hasDerivAt_re_comp_coordOne {g : Coord1 → ℂ} {x : ℝ}
    (hg : DifferentiableAt ℝ g (coordOneEquiv x)) :
    HasDerivAt (fun r ↦ (g (coordOneEquiv r)).re)
      (fderiv ℝ g (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re x := by
  have h1 : HasFDerivAt (fun y ↦ (g y).re)
      (Complex.reCLM.comp (fderiv ℝ g (coordOneEquiv x))) (coordOneEquiv x) :=
    Complex.reCLM.hasFDerivAt.comp (coordOneEquiv x) hg.hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ ↦ coordOneEquiv r) (EuclideanSpace.single 0 (1 : ℝ)) x := by
    have hd := coordOneEquiv.toContinuousLinearMap.hasFDerivAt (x := x) |>.hasDerivAt
    exact hd
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using
    h1.comp_hasDerivAt x h2

private lemma isH2SolOn_of_katoMajda {γ τ ρ_bar : ℝ} (hγ : 1 < γ)
    {T : WithTop ℝ} {U₀ : Fin 3 → H^{2}(Coord1, ℂ)}
    {U : ℝ → Fin 3 → H^{2}(Coord1, ℂ)}
    (hU : TauCeti.IsQuasilinearSymmetricHyperbolicSolution T 2 (stateDomain ρ_bar)
      (relaxedA0 γ τ ρ_bar) (relaxedA1 γ τ ρ_bar) relaxedF U₀ U) :
    let ρ : ℝ → ℝ → ℝ := fun t x ↦
      ρ_bar + (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 0).re
    let u : ℝ → ℝ → ℝ := fun t x ↦
      (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 1).re
    let S : ℝ → ℝ → ℝ := fun t x ↦
      (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 2).re
    IsH2SolOn γ τ ρ_bar T ρ u S := by
  intro ρ u S
  rw [TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff] at hU
  obtain ⟨_, dtU, hTpos, hUc, hdtUc, hderiv, _, _, hpt, hpde⟩ := hU
  have hcomp : ∀ α : Fin 3,
      MemC0H2 T (fun t x ↦ (TauCeti.sobolevVectorRep (by norm_num) (U t)
        (coordOneEquiv x) α).re) ∧
      MemC1H1 T (fun t x ↦ (TauCeti.sobolevVectorRep (by norm_num) (U t)
        (coordOneEquiv x) α).re) := fun α ↦ by
    have hUα : ContinuousOn (fun t ↦ U t α) (TauCeti.quasilinearTimeDom T) :=
      (continuous_apply α).comp_continuousOn hUc
    have hdtα : ContinuousOn (fun t ↦ cast2Sub1To1 (dtU t α)) (TauCeti.quasilinearTimeDom T) :=
      cast2Sub1To1.continuous.comp_continuousOn ((continuous_apply α).comp_continuousOn hdtUc)
    have hdα : ∀ t ∈ TauCeti.quasilinearTimeDom T,
        HasDerivWithinAt (fun r ↦ BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (U r α)) (cast2Sub1To1 (dtU t α)) (TauCeti.quasilinearTimeDom T) t := fun t ht ↦ by
      have heq : (fun r ↦ BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) (U r α)) =
          fun r ↦ cast2Sub1To1 (BesselPotentialSpace.inclusion (sub_le_self 2 zero_le_one)
            (U r α)) := funext fun r ↦ by simp [BesselPotentialSpace.inclusion_inclusion]
      rw [heq]
      exact (cast2Sub1To1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht α)
    simpa only [TauCeti.sobolevVectorRep_apply] using
      memC0H2_and_memC1H1_of_besselCurve (fun t ↦ U t α) (fun t ↦ cast2Sub1To1 (dtU t α))
        hUα hdtα hdα
  have hρ_sub : (fun t x ↦ ρ t x - ρ_bar) =
      fun t x ↦ (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 0).re :=
    funext fun t ↦ funext fun x ↦ add_sub_cancel_left ρ_bar _
  have hρ_pos : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ, 0 < ρ t x :=
    fun t ht x ↦ (hpt t ht (coordOneEquiv x)).1
  have hdt_re : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ (x : ℝ) (α : Fin 3),
      (TauCeti.sobolevVectorRep (by norm_num) (dtU t) (coordOneEquiv x) α).re =
        derivWithin (fun r ↦ (TauCeti.sobolevVectorRep (by norm_num) (U r)
          (coordOneEquiv x) α).re) (TauCeti.quasilinearTimeDom T) t := fun t ht x α ↦ by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      ((hpt t ht (coordOneEquiv x)).2.2 α)
    exact (hd.derivWithin (uniqueDiffOn_timeDom t ht)).symm
  have hρt_eq : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
      (TauCeti.sobolevVectorRep (by norm_num) (dtU t) (coordOneEquiv x) 0).re =
        timeDerivWithin (TauCeti.quasilinearTimeDom T) ρ t x := fun t ht x ↦ by
    rw [hdt_re t ht x 0, timeDerivWithin_def,
      ← derivWithin_sub_const_eq (uniqueDiffOn_timeDom t ht) (f := fun r ↦ ρ r x) (c := ρ_bar)]
    congr 1; ext r; simp [ρ]
  have hdx_hasDeriv : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ (x : ℝ) (β : Fin 3),
      HasDerivAt (fun y ↦ (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv y) β).re)
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y β)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re x := fun t ht x β ↦
    hasDerivAt_re_comp_coordOne ((differentiableAt_pi.mp (hpt t ht (coordOneEquiv x)).2.1) β)
  have hpde_re : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ (x : ℝ) (α : Fin 3),
      (∑ β : Fin 3, symmetrizedA0 γ τ (ρ t x) α β *
        (TauCeti.sobolevVectorRep (by norm_num) (dtU t) (coordOneEquiv x) β).re) +
      (∑ β : Fin 3, symmetrizedA1 γ τ (ρ t x) (u t x) α β *
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y β)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re) =
      (relaxedF (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x)) α).re := by
    intro t ht x α
    have h := congrArg Complex.re (hpde t ht (coordOneEquiv x) α)
    simp only [Fin.sum_univ_one, Complex.add_re, Complex.re_sum, relaxedA0, relaxedA1,
      Matrix.map_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at h
    exact h
  refine ⟨hTpos, hρ_sub ▸ (hcomp 0).1, hρ_sub ▸ (hcomp 0).2, (hcomp 1).1, (hcomp 1).2,
    (hcomp 2).1, (hcomp 2).2, hρ_pos, ?_, ?_, ?_⟩
  · intro t ht x
    have h0 := hpde_re t ht x 0
    simp only [Fin.sum_univ_three, symmetrizedA0_apply, symmetrizedA1_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero, zero_mul, add_zero, relaxedF,
      Complex.zero_re] at h0
    have hdρ : HasDerivAt (fun y ↦ ρ t y)
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y 0)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re x :=
      (hdx_hasDeriv t ht x 0).const_add ρ_bar
    have hdu : HasDerivAt (fun y ↦ u t y)
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y 1)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re x :=
      hdx_hasDeriv t ht x 1
    have hprod : spaceDeriv (fun s y ↦ ρ s y * u s y) t x =
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y 0)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re * u t x +
        ρ t x * (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y 1)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re := (hdρ.mul hdu).deriv
    have hrpow : ρ t x ^ (γ - 1) = ρ t x ^ (γ - 2) * ρ t x := by
      rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add (hρ_pos t ht x), Real.rpow_one]
    have hfac : (γ * ρ t x ^ (γ - 2)) *
        (timeDerivWithin (TauCeti.quasilinearTimeDom T) ρ t x +
          spaceDeriv (fun s y ↦ ρ s y * u s y) t x) = 0 := by
      rw [← hρt_eq t ht x, hprod]
      linear_combination h0 - γ * (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num)
        (U t) y 1) (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re * hrpow
    have hcoeff : γ * ρ t x ^ (γ - 2) ≠ 0 :=
      (mul_pos (by linarith) (Real.rpow_pos_of_pos (hρ_pos t ht x) _)).ne'
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff
  · intro t ht x
    have h1 := hpde_re t ht x 1
    simp only [Fin.sum_univ_three, symmetrizedA0_apply, symmetrizedA1_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_add,
      add_zero, relaxedF, Complex.zero_re] at h1
    have hdρ : HasDerivAt (fun y ↦ ρ t y)
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y 0)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re x :=
      (hdx_hasDeriv t ht x 0).const_add ρ_bar
    have hpow : spaceDeriv (fun s y ↦ ρ s y ^ γ) t x = γ * ρ t x ^ (γ - 1) *
        (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by norm_num) (U t) y 0)
          (coordOneEquiv x) (EuclideanSpace.single 0 (1 : ℝ))).re := by
      simpa [spaceDeriv_def, Function.comp_def, mul_assoc] using
        ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (hρ_pos t ht x).ne')).comp x hdρ).deriv
    rw [timeDerivWithin_def, ← hdt_re t ht x 1, spaceDeriv_def, (hdx_hasDeriv t ht x 1).deriv,
      hpow, spaceDeriv_def, (hdx_hasDeriv t ht x 2).deriv]
    linarith
  · intro t ht x
    have h2 := hpde_re t ht x 2
    simp only [Fin.sum_univ_three, symmetrizedA0_apply, symmetrizedA1_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      zero_mul, zero_add, relaxedF, Complex.neg_re] at h2
    rw [timeDerivWithin_def, ← hdt_re t ht x 2, spaceDeriv_def, (hdx_hasDeriv t ht x 2).deriv,
      spaceDeriv_def, (hdx_hasDeriv t ht x 1).deriv]
    linarith

/-! ### Lifting an arbitrary `IsH2SolOn` to a Kato–Majda solution -/

private def evalH1CLM (x : ℝ) : W1R →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.Wkp.toZeroAtInfty hfinR1 (u : TauCeti.Wkp volume ⊤ 2 1) x
      map_add' := fun u v ↦ by
        exact congrFun (congrArg DFunLike.coe
          ((TauCeti.Wkp.toZeroAtInfty hfinR1).map_add
            (u : TauCeti.Wkp volume ⊤ 2 1) (v : TauCeti.Wkp volume ⊤ 2 1))) x
      map_smul' := fun c u ↦ by
        exact congrFun (congrArg DFunLike.coe
          ((TauCeti.Wkp.toZeroAtInfty hfinR1).map_smul c (u : TauCeti.Wkp volume ⊤ 2 1))) x }
    ‖(TauCeti.Wkp.toZeroAtInfty hfinR1 : TauCeti.Wkp volume ⊤ 2 1 →L[ℝ] C₀(ℝ, ℝ))‖ fun u ↦ by
      have h1 := BoundedContinuousFunction.norm_coe_le_norm
        (TauCeti.Wkp.toZeroAtInfty hfinR1 (u : TauCeti.Wkp volume ⊤ 2 1)).toBCF x
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
      exact h1.trans
        ((TauCeti.Wkp.toZeroAtInfty hfinR1 : TauCeti.Wkp volume ⊤ 2 1 →L[ℝ] C₀(ℝ, ℝ)).le_opNorm
          (u : TauCeti.Wkp volume ⊤ 2 1))

private lemma hasDerivWithinAt_of_memC1H1 {T : WithTop ℝ} {f : ℝ → ℝ → ℝ}
    {w₁ dt₁ : ℝ → W1R}
    (hderiv : ∀ t ∈ TauCeti.quasilinearTimeDom T,
      HasDerivWithinAt w₁ (dt₁ t) (TauCeti.quasilinearTimeDom T) t)
    (heq : ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
      TauCeti.Wkp.toZeroAtInfty hfinR1 (w₁ t) x = f t x)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) (x : ℝ) :
    HasDerivWithinAt (fun r ↦ f r x) (TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁ t) x)
      (TauCeti.quasilinearTimeDom T) t :=
  ((evalH1CLM x).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).congr
    (fun r hr ↦ (heq r hr x).symm) (heq t ht x).symm

private lemma hasFDerivAt_ofReal_comp_coordSymm {g : ℝ → ℝ} {y : Coord1}
    (hg : DifferentiableAt ℝ g (coordOneEquiv.symm y)) :
    HasFDerivAt (fun z : Coord1 ↦ (g (coordOneEquiv.symm z) : ℂ))
      ((Complex.ofRealCLM.comp (fderiv ℝ g (coordOneEquiv.symm y))).comp
        coordOneEquiv.symm.toContinuousLinearMap) y :=
  (Complex.ofRealCLM.hasFDerivAt.comp (coordOneEquiv.symm y) hg.hasFDerivAt).comp y
    coordOneEquiv.symm.toContinuousLinearMap.hasFDerivAt

private lemma fderiv_ofReal_comp_coordSymm_single {g : ℝ → ℝ} {y : Coord1}
    (hg : DifferentiableAt ℝ g (coordOneEquiv.symm y)) :
    fderiv ℝ (fun z : Coord1 ↦ (g (coordOneEquiv.symm z) : ℂ)) y
        (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.ofReal (deriv g (coordOneEquiv.symm y)) := by
  have h1 : coordOneEquiv.symm.toContinuousLinearMap (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    change coordOneEquiv.symm (EuclideanSpace.single 0 (1 : ℝ)) = 1
    simp [coordOneEquiv_symm_apply]
  rw [(hasFDerivAt_ofReal_comp_coordSymm hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, h1]
  rw [hg.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private lemma lift_isH2SolOn {γ τ ρ_bar : ℝ}
    {T' : WithTop ℝ} {ρ' u' S' : ℝ → ℝ → ℝ}
    {wρ₀ wu₀ wS₀ : W2R}
    (hwρ₀ : ∀ x, TauCeti.Wkp.toZeroAtInfty hfinR2 wρ₀ x = ρ' 0 x - ρ_bar)
    (hwu₀ : ∀ x, TauCeti.Wkp.toZeroAtInfty hfinR2 wu₀ x = u' 0 x)
    (hwS₀ : ∀ x, TauCeti.Wkp.toZeroAtInfty hfinR2 wS₀ x = S' 0 x)
    (hsol : IsH2SolOn γ τ ρ_bar T' ρ' u' S') :
    ∃ V : ℝ → Fin 3 → H^{2}(Coord1, ℂ),
      TauCeti.IsQuasilinearSymmetricHyperbolicSolution T' 2 (stateDomain ρ_bar)
        (relaxedA0 γ τ ρ_bar) (relaxedA1 γ τ ρ_bar) relaxedF
        ![wkp2ToBesselL wρ₀, wkp2ToBesselL wu₀, wkp2ToBesselL wS₀] V ∧
      (∀ t ∈ TauCeti.quasilinearTimeDom T', ∀ y : Coord1,
        TauCeti.sobolevVectorRep (by norm_num) (V t) y =
          ![(ρ' t (coordOneEquiv.symm y) - ρ_bar : ℂ),
            (u' t (coordOneEquiv.symm y) : ℂ),
            (S' t (coordOneEquiv.symm y) : ℂ)]) := by
  obtain ⟨w₂ρ, hw₂ρ_c, hw₂ρ_eq⟩ := hsol.rho_c0_h2
  obtain ⟨w₁ρ, dt₁ρ, _, hdt₁ρ_c, hw₁ρ_d, hw₁ρ_eq⟩ := hsol.rho_c1_h1
  obtain ⟨w₂u, hw₂u_c, hw₂u_eq⟩ := hsol.u_c0_h2
  obtain ⟨w₁u, dt₁u, _, hdt₁u_c, hw₁u_d, hw₁u_eq⟩ := hsol.u_c1_h1
  obtain ⟨w₂S, hw₂S_c, hw₂S_eq⟩ := hsol.S_c0_h2
  obtain ⟨w₁S, dt₁S, _, hdt₁S_c, hw₁S_d, hw₁S_eq⟩ := hsol.S_c1_h1
  let dom : Set ℝ := TauCeti.quasilinearTimeDom T'
  have hcomp_ρ : ∀ t ∈ dom, TauCeti.h2ToH1L (w₂ρ t) = w₁ρ t := fun t ht ↦
    TauCeti.Wkp.toZeroAtInfty_injective hfinR1 <| ZeroAtInftyContinuousMap.ext fun x ↦
      (toZeroAtInfty_h2ToH1L_apply (w₂ρ t) x).trans ((hw₂ρ_eq t ht x).trans (hw₁ρ_eq t ht x).symm)
  have hcomp_u : ∀ t ∈ dom, TauCeti.h2ToH1L (w₂u t) = w₁u t := fun t ht ↦
    TauCeti.Wkp.toZeroAtInfty_injective hfinR1 <| ZeroAtInftyContinuousMap.ext fun x ↦
      (toZeroAtInfty_h2ToH1L_apply (w₂u t) x).trans ((hw₂u_eq t ht x).trans (hw₁u_eq t ht x).symm)
  have hcomp_S : ∀ t ∈ dom, TauCeti.h2ToH1L (w₂S t) = w₁S t := fun t ht ↦
    TauCeti.Wkp.toZeroAtInfty_injective hfinR1 <| ZeroAtInftyContinuousMap.ext fun x ↦
      (toZeroAtInfty_h2ToH1L_apply (w₂S t) x).trans ((hw₂S_eq t ht x).trans (hw₁S_eq t ht x).symm)
  let V : ℝ → Fin 3 → H^{2}(Coord1, ℂ) :=
    fun t ↦ ![wkp2ToBesselL (w₂ρ t), wkp2ToBesselL (w₂u t), wkp2ToBesselL (w₂S t)]
  let dtV : ℝ → Fin 3 → H^{(2 : ℝ) - 1}(Coord1, ℂ) :=
    fun t ↦ ![cast1To2Sub1 (wkp1ToBesselL (dt₁ρ t)),
      cast1To2Sub1 (wkp1ToBesselL (dt₁u t)),
      cast1To2Sub1 (wkp1ToBesselL (dt₁S t))]
  have hrepV : ∀ t ∈ dom, ∀ y : Coord1,
      TauCeti.sobolevVectorRep (by norm_num) (V t) y =
        ![(ρ' t (coordOneEquiv.symm y) - ρ_bar : ℂ),
          (u' t (coordOneEquiv.symm y) : ℂ),
          (S' t (coordOneEquiv.symm y) : ℂ)] := fun t ht y ↦ by
    ext α; rcases fin3_cases α with rfl | rfl | rfl
    · simpa [V, TauCeti.sobolevVectorRep_apply, hw₂ρ_eq t ht] using toZB2_wkp2ToBesselL (w₂ρ t) y
    · simpa [V, TauCeti.sobolevVectorRep_apply, hw₂u_eq t ht] using toZB2_wkp2ToBesselL (w₂u t) y
    · simpa [V, TauCeti.sobolevVectorRep_apply, hw₂S_eq t ht] using toZB2_wkp2ToBesselL (w₂S t) y
  have hrep_dtV : ∀ t ∈ dom, ∀ y : Coord1,
      TauCeti.sobolevVectorRep (by norm_num) (dtV t) y =
        ![(TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁ρ t) (coordOneEquiv.symm y) : ℂ),
          (TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁u t) (coordOneEquiv.symm y) : ℂ),
          (TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁S t) (coordOneEquiv.symm y) : ℂ)] := fun t _ y ↦ by
    ext α; rcases fin3_cases α with rfl | rfl | rfl
    · simpa [dtV, TauCeti.sobolevVectorRep_apply, toZB2Sub1_eq_toZB1,
        BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self] using
        toZB1_wkp1ToBesselL (dt₁ρ t) y
    · simpa [dtV, TauCeti.sobolevVectorRep_apply, toZB2Sub1_eq_toZB1,
        BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self] using
        toZB1_wkp1ToBesselL (dt₁u t) y
    · simpa [dtV, TauCeti.sobolevVectorRep_apply, toZB2Sub1_eq_toZB1,
        BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self] using
        toZB1_wkp1ToBesselL (dt₁S t) y
  have hρ_diff : ∀ t ∈ dom, Differentiable ℝ (fun x ↦ ρ' t x) := fun t ht ↦ by
    have hmem : MemH2 (fun x ↦ ρ' t x - ρ_bar) := ⟨w₂ρ t, hw₂ρ_eq t ht⟩
    exact (contDiff_one_of_memH2_sub_const hmem).differentiable one_ne_zero
  have hu_diff : ∀ t ∈ dom, Differentiable ℝ (fun x ↦ u' t x) := fun t ht ↦
    (MemH2.contDiff_one ⟨w₂u t, hw₂u_eq t ht⟩).differentiable one_ne_zero
  have hS_diff : ∀ t ∈ dom, Differentiable ℝ (fun x ↦ S' t x) := fun t ht ↦
    (MemH2.contDiff_one ⟨w₂S t, hw₂S_eq t ht⟩).differentiable one_ne_zero
  have hdt_ρ_val : ∀ t ∈ dom, ∀ x,
      TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁ρ t) x = timeDerivWithin dom ρ' t x := fun t ht x ↦ by
    have hd := hasDerivWithinAt_of_memC1H1 hw₁ρ_d hw₁ρ_eq ht x
    rw [timeDerivWithin_def, ← derivWithin_sub_const_eq (uniqueDiffOn_timeDom t ht) (c := ρ_bar)]
    exact (hd.derivWithin (uniqueDiffOn_timeDom t ht)).symm
  have hdt_u_val : ∀ t ∈ dom, ∀ x,
      TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁u t) x = timeDerivWithin dom u' t x := fun t ht x ↦
    ((hasDerivWithinAt_of_memC1H1 hw₁u_d hw₁u_eq ht x).derivWithin
      (uniqueDiffOn_timeDom t ht)).symm
  have hdt_S_val : ∀ t ∈ dom, ∀ x,
      TauCeti.Wkp.toZeroAtInfty hfinR1 (dt₁S t) x = timeDerivWithin dom S' t x := fun t ht x ↦
    ((hasDerivWithinAt_of_memC1H1 hw₁S_d hw₁S_eq ht x).derivWithin
      (uniqueDiffOn_timeDom t ht)).symm
  have hV_c1 := hsol.isC1BoundedSolOn
  refine ⟨V, (TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff).mpr
    ⟨by norm_num, dtV, hsol.pos_T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrepV⟩
  · refine continuousOn_pi.mpr fun α ↦ ?_
    rcases fin3_cases α with rfl | rfl | rfl
    · exact wkp2ToBesselL.continuous.comp_continuousOn hw₂ρ_c
    · exact wkp2ToBesselL.continuous.comp_continuousOn hw₂u_c
    · exact wkp2ToBesselL.continuous.comp_continuousOn hw₂S_c
  · refine continuousOn_pi.mpr fun α ↦ ?_
    rcases fin3_cases α with rfl | rfl | rfl
    · exact (cast1To2Sub1.continuous.comp wkp1ToBesselL.continuous).comp_continuousOn hdt₁ρ_c
    · exact (cast1To2Sub1.continuous.comp wkp1ToBesselL.continuous).comp_continuousOn hdt₁u_c
    · exact (cast1To2Sub1.continuous.comp wkp1ToBesselL.continuous).comp_continuousOn hdt₁S_c
  · intro t ht α
    let L : W1R →L[ℝ] H^{(2 : ℝ) - 1}(Coord1, ℂ) :=
      (cast1To2Sub1.restrictScalars ℝ).comp wkp1ToBesselL
    have hL_eq : ∀ w : W2R,
        BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) - 1 ≤ 2) (wkp2ToBesselL w) =
          L (TauCeti.h2ToH1L w) := fun w ↦ by
      change BesselPotentialSpace.inclusion (by norm_num) (wkp2ToBesselL w) =
        BesselPotentialSpace.inclusion (by norm_num) (wkp1ToBesselL (TauCeti.h2ToH1L w))
      rw [← inclusion_wkp2ToBesselL w, BesselPotentialSpace.inclusion_inclusion]
    rcases fin3_cases α with rfl | rfl | rfl
    · refine (L.hasFDerivAt.comp_hasDerivWithinAt t (hw₁ρ_d t ht)).congr (fun r hr ↦ ?_) ?_
      · simp only [V, Function.comp_apply, Matrix.cons_val_zero, ← hcomp_ρ r hr]
        exact hL_eq (w₂ρ r)
      · simp only [V, Function.comp_apply, Matrix.cons_val_zero, ← hcomp_ρ t ht]
        exact hL_eq (w₂ρ t)
    · refine (L.hasFDerivAt.comp_hasDerivWithinAt t (hw₁u_d t ht)).congr (fun r hr ↦ ?_) ?_
      · simp only [V, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← hcomp_u r hr]
        exact hL_eq (w₂u r)
      · simp only [V, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← hcomp_u t ht]
        exact hL_eq (w₂u t)
    · refine (L.hasFDerivAt.comp_hasDerivWithinAt t (hw₁S_d t ht)).congr (fun r hr ↦ ?_) ?_
      · simp only [V, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, ← hcomp_S r hr]
        exact hL_eq (w₂S r)
      · simp only [V, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, ← hcomp_S t ht]
        exact hL_eq (w₂S t)
  · have h0 : (0 : ℝ) ∈ dom := TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨le_rfl, hsol.pos_T⟩
    funext α; rcases fin3_cases α with rfl | rfl | rfl <;>
      simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg wkp2ToBesselL (TauCeti.Wkp.toZeroAtInfty_injective hfinR2
        (ZeroAtInftyContinuousMap.ext fun x ↦ by first
          | exact (hw₂ρ_eq 0 h0 x).trans (hwρ₀ x).symm
          | exact (hw₂u_eq 0 h0 x).trans (hwu₀ x).symm
          | exact (hw₂S_eq 0 h0 x).trans (hwS₀ x).symm))
  · have hdom' : dom = {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T'} := TauCeti.quasilinearTimeDom_def T'
    have hmap : ContDiff ℝ 1 (fun p : ℝ × Coord1 ↦ (p.1, coordOneEquiv.symm p.2)) :=
      contDiff_fst.prodMk (coordOneEquiv.symm.toContinuousLinearMap.contDiff.comp contDiff_snd)
    have hmaps : MapsTo (fun p : ℝ × Coord1 ↦ (p.1, coordOneEquiv.symm p.2))
        (dom ×ˢ Set.univ) ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T'} ×ˢ Set.univ) :=
      fun p hp ↦ ⟨hdom' ▸ hp.1, trivial⟩
    refine contDiffOn_pi.mpr fun α ↦ ?_
    rcases fin3_cases α with rfl | rfl | rfl
    · refine (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hV_c1.rho_c1.sub (contDiffOn_const (c := ρ_bar))).comp hmap.contDiffOn hmaps))).congr
          fun p hp ↦ ?_
      change TauCeti.sobolevVectorRep (by norm_num) (V p.1) p.2 0 = _
      rw [hrepV p.1 hp.1 p.2]; simp [Function.uncurry]
    · refine (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hV_c1.u_c1.comp hmap.contDiffOn hmaps)).congr fun p hp ↦ ?_
      change TauCeti.sobolevVectorRep (by norm_num) (V p.1) p.2 1 = _
      rw [hrepV p.1 hp.1 p.2]; simp [Function.uncurry]
    · refine (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hV_c1.S_c1.comp hmap.contDiffOn hmaps)).congr fun p hp ↦ ?_
      change TauCeti.sobolevVectorRep (by norm_num) (V p.1) p.2 2 = _
      rw [hrepV p.1 hp.1 p.2]; simp [Function.uncurry]
  · intro t ht y
    have hV_y := hrepV t ht y
    refine ⟨by rw [hV_y]; simp [mem_stateDomain_iff, hsol.rho_pos t ht], ?_, ?_⟩
    · refine differentiableAt_pi.mpr fun α ↦ ?_
      rcases fin3_cases α with rfl | rfl | rfl
      · have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 0) =
            fun z ↦ ((ρ' t (coordOneEquiv.symm z) - ρ_bar : ℝ) : ℂ) :=
          funext fun z ↦ by rw [hrepV t ht z]; simp [Complex.ofReal_sub]
        rw [heq]
        exact (hasFDerivAt_ofReal_comp_coordSymm
          ((hρ_diff t ht (coordOneEquiv.symm y)).sub_const ρ_bar)).differentiableAt
      · have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 1) =
            fun z ↦ (u' t (coordOneEquiv.symm z) : ℂ) :=
          funext fun z ↦ by rw [hrepV t ht z]; simp
        rw [heq]
        exact (hasFDerivAt_ofReal_comp_coordSymm
          (hu_diff t ht (coordOneEquiv.symm y))).differentiableAt
      · have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 2) =
            fun z ↦ (S' t (coordOneEquiv.symm z) : ℂ) :=
          funext fun z ↦ by rw [hrepV t ht z]; simp
        rw [heq]
        exact (hasFDerivAt_ofReal_comp_coordSymm
          (hS_diff t ht (coordOneEquiv.symm y))).differentiableAt
    · intro α
      rw [hrep_dtV t ht y]
      rcases fin3_cases α with rfl | rfl | rfl
      · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
            (hasDerivWithinAt_of_memC1H1 hw₁ρ_d hw₁ρ_eq ht (coordOneEquiv.symm y))).congr_deriv
            (by simp)).congr
          (fun r hr ↦ by rw [hrepV r hr y]; simp [Complex.ofReal_sub])
          (by rw [hrepV t ht y]; simp [Complex.ofReal_sub])
      · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
            (hasDerivWithinAt_of_memC1H1 hw₁u_d hw₁u_eq ht (coordOneEquiv.symm y))).congr_deriv
            (by simp)).congr
          (fun r hr ↦ by rw [hrepV r hr y]; simp) (by rw [hrepV t ht y]; simp)
      · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
            (hasDerivWithinAt_of_memC1H1 hw₁S_d hw₁S_eq ht (coordOneEquiv.symm y))).congr_deriv
            (by simp)).congr
          (fun r hr ↦ by rw [hrepV r hr y]; simp) (by rw [hrepV t ht y]; simp)
  · intro t ht y α
    set x : ℝ := coordOneEquiv.symm y with hx_def
    have hfd0 : fderiv ℝ (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 0) y
        (EuclideanSpace.single 0 (1 : ℝ)) = Complex.ofReal (spaceDeriv ρ' t x) := by
      have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 0) =
          fun z ↦ ((ρ' t (coordOneEquiv.symm z) - ρ_bar : ℝ) : ℂ) :=
        funext fun z ↦ by rw [hrepV t ht z]; simp [Complex.ofReal_sub]
      rw [heq, fderiv_ofReal_comp_coordSymm_single
        ((hρ_diff t ht x).sub_const ρ_bar), deriv_sub_const, spaceDeriv_def]
    have hfd1 : fderiv ℝ (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 1) y
        (EuclideanSpace.single 0 (1 : ℝ)) = Complex.ofReal (spaceDeriv u' t x) := by
      have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 1) =
          fun z ↦ (u' t (coordOneEquiv.symm z) : ℂ) :=
        funext fun z ↦ by rw [hrepV t ht z]; simp
      rw [heq, fderiv_ofReal_comp_coordSymm_single (hu_diff t ht x), spaceDeriv_def]
    have hfd2 : fderiv ℝ (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 2) y
        (EuclideanSpace.single 0 (1 : ℝ)) = Complex.ofReal (spaceDeriv S' t x) := by
      have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 2) =
          fun z ↦ (S' t (coordOneEquiv.symm z) : ℂ) :=
        funext fun z ↦ by rw [hrepV t ht z]; simp
      rw [heq, fderiv_ofReal_comp_coordSymm_single (hS_diff t ht x), spaceDeriv_def]
    have hprod : spaceDeriv (fun s z ↦ ρ' s z * u' s z) t x =
        spaceDeriv ρ' t x * u' t x + ρ' t x * spaceDeriv u' t x :=
      ((hρ_diff t ht x).hasDerivAt.mul (hu_diff t ht x).hasDerivAt).deriv
    have hpow : spaceDeriv (fun s z ↦ ρ' s z ^ γ) t x =
        γ * ρ' t x ^ (γ - 1) * spaceDeriv ρ' t x := by
      simpa [spaceDeriv_def, Function.comp_def, mul_assoc] using
        ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (hsol.rho_pos t ht x).ne')).comp x
          (hρ_diff t ht x).hasDerivAt).deriv
    have hrpow : ρ' t x ^ (γ - 1) = ρ' t x ^ (γ - 2) * ρ' t x := by
      rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add (hsol.rho_pos t ht x), Real.rpow_one]
    rw [hrepV t ht y, hrep_dtV t ht y, ← hx_def]
    rcases fin3_cases α with rfl | rfl | rfl
    · simp only [Fin.sum_univ_one, Fin.sum_univ_three, hdt_ρ_val t ht x, hfd0, hfd1,
        relaxedA0, relaxedA1, relaxedF, Matrix.map_apply, symmetrizedA0_apply, symmetrizedA1_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.sub_re,
        Complex.ofReal_re, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      rw [← Complex.ofReal_zero]; congr 1
      have hm := hsol.mass_eq t ht x
      rw [hprod] at hm
      linear_combination (γ * ρ' t x ^ (γ - 2)) * hm +
        γ * spaceDeriv u' t x * hrpow
    · simp only [Fin.sum_univ_one, Fin.sum_univ_three, hdt_u_val t ht x, hfd0, hfd1, hfd2,
        relaxedA0, relaxedA1, relaxedF, Matrix.map_apply, symmetrizedA0_apply, symmetrizedA1_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.sub_re,
        Complex.ofReal_re, add_sub_cancel, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      rw [← Complex.ofReal_zero]; congr 1
      have hmom := hsol.momentum_eq t ht x
      rw [hpow] at hmom
      linarith
    · simp only [Fin.sum_univ_one, Fin.sum_univ_three, hdt_S_val t ht x, hfd1, hfd2,
        relaxedA0, relaxedA1, relaxedF, Matrix.map_apply, symmetrizedA0_apply, symmetrizedA1_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.sub_re,
        Complex.ofReal_re, add_sub_cancel, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg]
      congr 1
      linarith [hsol.relax_eq t ht x]

private lemma norm_fderiv_sobolevVectorRep_le {M : ℝ} (hM : 0 ≤ M)
    {g : Coord1 → Fin 3 → ℂ} {y : Coord1}
    (hg : DifferentiableAt ℝ g y)
    (hbd : ∀ α : Fin 3,
      ‖fderiv ℝ (fun z ↦ g z α) y (EuclideanSpace.single 0 (1 : ℝ))‖ ≤ M) :
    ‖fderiv ℝ g y‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  have hv_eq : v = (v 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i; simp
  have hv_norm : |v 0| = ‖v‖ := by
    simpa only [coordOneEquiv_symm_apply, Real.norm_eq_abs] using coordOneEquiv.symm.norm_map v
  have hsingle : ‖fderiv ℝ g y (EuclideanSpace.single 0 (1 : ℝ))‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun α ↦ ?_
    have hproj : HasFDerivAt (fun z ↦ g z α)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) α).comp (fderiv ℝ g y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) α).hasFDerivAt.comp y
        hg.hasFDerivAt
    have hcomp : fderiv ℝ g y (EuclideanSpace.single 0 (1 : ℝ)) α =
        fderiv ℝ (fun z ↦ g z α) y (EuclideanSpace.single 0 (1 : ℝ)) := by
      rw [hproj.fderiv]; rfl
    rw [hcomp]
    exact hbd α
  calc ‖fderiv ℝ g y v‖
      = ‖(v 0) • fderiv ℝ g y (EuclideanSpace.single 0 (1 : ℝ))‖ := by
          conv_lhs => rw [hv_eq]
          rw [map_smul]
    _ = |v 0| * ‖fderiv ℝ g y (EuclideanSpace.single 0 (1 : ℝ))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ = ‖v‖ * ‖fderiv ℝ g y (EuclideanSpace.single 0 (1 : ℝ))‖ := by rw [hv_norm]
    _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left hsingle (norm_nonneg v)
    _ = M * ‖v‖ := mul_comm _ _

/-! ### Main Theorem: Lemma 2.1 -/

/-- **Lemma 2.1 (`arXiv:2202.05634v1`)**: Maximal `H²(ℝ)` Cauchy well-posedness for the
one-dimensional relaxed compressible Navier–Stokes equations in divergence form. Given
`γ > 1`, `τ > 0`, `ρ_bar > 0`, and initial data `(ρ₀, u₀, S₀)` with `(ρ₀ - ρ_bar, u₀, S₀) ∈ H²(ℝ)`
and `ρ₀ > 0` everywhere, there exist a maximal time `T ∈ (0, ∞]` and a unique solution `(ρ, u, S)`
in `C⁰([0, T), H²(ℝ)) ∩ C¹([0, T), H¹(ℝ))` with `ρ > 0` and `(ρ(0), u(0), S(0)) = (ρ₀, u₀, S₀)`. -/
theorem cauchy_maximal_h2_solution {γ τ ρ_bar : ℝ} (hγ : 1 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar)
    {ρ₀ u₀ S₀ : ℝ → ℝ}
    (hρ₀_h2 : MemH2 (fun x ↦ ρ₀ x - ρ_bar)) (hu₀_h2 : MemH2 u₀) (hS₀_h2 : MemH2 S₀)
    (hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x) :
    ∃ (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ),
      IsH2SolOn γ τ ρ_bar T ρ u S ∧
      (∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = u₀ x ∧ S 0 x = S₀ x) ∧
      (∀ (T' : WithTop ℝ) (ρ' u' S' : ℝ → ℝ → ℝ),
        IsH2SolOn γ τ ρ_bar T' ρ' u' S' →
        (∀ x : ℝ, ρ' 0 x = ρ₀ x ∧ u' 0 x = u₀ x ∧ S' 0 x = S₀ x) →
        T' ≤ T ∧
          ∀ t ∈ TauCeti.quasilinearTimeDom T', ∀ x : ℝ,
            ρ' t x = ρ t x ∧ u' t x = u t x ∧ S' t x = S t x) := by
  obtain ⟨wρ₀, hwρ₀⟩ := hρ₀_h2
  obtain ⟨wu₀, hwu₀⟩ := hu₀_h2
  obtain ⟨wS₀, hwS₀⟩ := hS₀_h2
  have hkm_eq : ∀ (W : Fin 3 → H^{2}(Coord1, ℂ)) (y : Coord1),
      TauCeti.kmRep (by norm_num : ((1 : ℕ) : ℝ) / 2 < (2 : ℝ)) W y =
        TauCeti.sobolevVectorRep (by norm_num : ((1 : ℕ) : ℝ) / 2 < (2 : ℝ)) W y :=
    fun W y ↦ funext fun α ↦ by rw [TauCeti.kmRep_apply, TauCeti.sobolevVectorRep_apply]
  let U₀ : Fin 3 → H^{2}(Coord1, ℂ) := ![wkp2ToBesselL wρ₀, wkp2ToBesselL wu₀, wkp2ToBesselL wS₀]
  have hU₀_mem : ∀ y : Coord1,
      TauCeti.kmRep (by norm_num : ((1 : ℕ) : ℝ) / 2 < (2 : ℝ)) U₀ y ∈ stateDomain ρ_bar := by
    intro y
    simp only [mem_stateDomain_iff, TauCeti.kmRep_apply, U₀, Matrix.cons_val_zero]
    rw [toZB2_wkp2ToBesselL, Complex.ofReal_re, hwρ₀, add_sub_cancel]
    exact hρ₀_pos (coordOneEquiv.symm y)
  obtain ⟨K₀, hK₀, hK₀_sub, hU₀_K₀⟩ := TauCeti.km_compact_range_on_Icc
    (𝒪 := stateDomain ρ_bar) (by simp [mem_stateDomain_iff, hρ])
    (by norm_num : ((1 : ℕ) : ℝ) / 2 < (2 : ℝ)) le_rfl
    (U := fun _ : ℝ ↦ U₀) continuousOn_const (fun _ _ y ↦ hU₀_mem y)
  obtain ⟨T, U, hTpos, hU_sol, hU_uniq, hU_crit⟩ :=
    TauCeti.katoMajda_quasilinear_symmetricHyperbolic
      (isSmoothQuasilinearSymmetricHyperbolic_relaxed hγ hτ hρ)
      (by norm_num : ((1 : ℕ) : ℝ) / 2 + 1 < (2 : ℝ))
      U₀ hK₀ hK₀_sub (fun y ↦ hkm_eq U₀ y ▸ hU₀_K₀ 0 (left_mem_Icc.mpr le_rfl) y)
  let ρ : ℝ → ℝ → ℝ := fun t x ↦
    ρ_bar + (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 0).re
  let u : ℝ → ℝ → ℝ := fun t x ↦
    (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 1).re
  let S : ℝ → ℝ → ℝ := fun t x ↦
    (TauCeti.sobolevVectorRep (by norm_num) (U t) (coordOneEquiv x) 2).re
  have hU0 : U 0 = U₀ := by
    obtain ⟨_, _, _, _, _, _, h0, _, _, _⟩ :=
      (TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff).mp hU_sol
    exact h0
  refine ⟨T, ρ, u, S, isH2SolOn_of_katoMajda hγ hU_sol, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · simp only [ρ, hU0, U₀, TauCeti.sobolevVectorRep_apply, Matrix.cons_val_zero]
      rw [toZB2_wkp2ToBesselL, LinearIsometryEquiv.symm_apply_apply, Complex.ofReal_re, hwρ₀,
        add_sub_cancel]
    · simp only [u, hU0, U₀, TauCeti.sobolevVectorRep_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [toZB2_wkp2ToBesselL, LinearIsometryEquiv.symm_apply_apply, Complex.ofReal_re, hwu₀]
    · simp only [S, hU0, U₀, TauCeti.sobolevVectorRep_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [toZB2_wkp2ToBesselL, LinearIsometryEquiv.symm_apply_apply, Complex.ofReal_re, hwS₀]
  · intro T' ρ' u' S' hsol' hinit'
    obtain ⟨V, hV_sol, hV_rep⟩ := lift_isH2SolOn
      (fun x ↦ by rw [(hinit' x).1]; exact hwρ₀ x)
      (fun x ↦ by rw [(hinit' x).2.1]; exact hwu₀ x)
      (fun x ↦ by rw [(hinit' x).2.2]; exact hwS₀ x)
      hsol'
    have hT'_le : T' ≤ T := by
      by_contra hnot
      have hlt : T < T' := lt_of_not_ge hnot
      cases T with
      | top => exact not_top_lt hlt
      | coe T₀ =>
        have hT₀_pos : 0 < T₀ := WithTop.coe_lt_coe.mp hTpos
        have hV_eq_U : ∀ t ∈ Set.Ico 0 T₀, V t = U t :=
          hU_uniq T₀ hT₀_pos le_rfl V
            (isQuasilinearSol_mono hV_sol (WithTop.coe_lt_coe.mpr hT₀_pos) hlt.le)
        have hdom_eq : TauCeti.quasilinearTimeDom (T₀ : WithTop ℝ) = Set.Ico 0 T₀ := by
          ext t; simp [TauCeti.mem_quasilinearTimeDom_iff]
        have hIcc_sub : Set.Icc 0 T₀ ⊆ TauCeti.quasilinearTimeDom T' := fun t ht ↦
          TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt hlt⟩
        rcases hU_crit with htop | hEsc | hGrad
        · exact WithTop.coe_ne_top htop
        · obtain ⟨_, _, _, hVc, _, _, _, _, hVpt, _⟩ :=
            (TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff).mp hV_sol
          obtain ⟨K, hK, hK_sub, hV_K⟩ := TauCeti.km_compact_range_on_Icc
            (𝒪 := stateDomain ρ_bar) (by simp [mem_stateDomain_iff, hρ])
            (by norm_num : ((1 : ℕ) : ℝ) / 2 < (2 : ℝ)) hT₀_pos.le
            (hVc.mono hIcc_sub) (fun t ht y ↦ hkm_eq (V t) y ▸ (hVpt t (hIcc_sub ht) y).1)
          obtain ⟨t, ht, y, hy⟩ := hEsc K hK hK_sub
          have ht_ico : t ∈ Set.Ico 0 T₀ := hdom_eq ▸ ht
          exact hy (by rw [← hV_eq_U t ht_ico, ← hkm_eq]; exact hV_K t ⟨ht_ico.1, ht_ico.2.le⟩ y)
        · obtain ⟨M, hM_nn, hM_bd⟩ := hsol'.isC1BoundedSolOn.c1_bounded T₀ ⟨hT₀_pos.le, hlt⟩
          obtain ⟨_, _, _, _, _, _, _, _, hVpt, _⟩ :=
            (TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff).mp hV_sol
          obtain ⟨t, ht, y, hy⟩ := hGrad M
          have ht_ico : t ∈ Set.Ico 0 T₀ := hdom_eq ▸ ht
          have ht_icc : t ∈ Set.Icc 0 T₀ := ⟨ht_ico.1, ht_ico.2.le⟩
          have ht_dom' : t ∈ TauCeti.quasilinearTimeDom T' := hIcc_sub ht_icc
          have hρ_d : DifferentiableAt ℝ (fun z ↦ ρ' t z) (coordOneEquiv.symm y) := by
            obtain ⟨w, _, hw⟩ := hsol'.rho_c0_h2
            exact (contDiff_one_of_memH2_sub_const ⟨w t, hw t ht_dom'⟩).differentiable one_ne_zero _
          have hu_d : DifferentiableAt ℝ (fun z ↦ u' t z) (coordOneEquiv.symm y) := by
            obtain ⟨w, _, hw⟩ := hsol'.u_c0_h2
            exact (MemH2.contDiff_one ⟨w t, hw t ht_dom'⟩).differentiable one_ne_zero _
          have hS_d : DifferentiableAt ℝ (fun z ↦ S' t z) (coordOneEquiv.symm y) := by
            obtain ⟨w, _, hw⟩ := hsol'.S_c0_h2
            exact (MemH2.contDiff_one ⟨w t, hw t ht_dom'⟩).differentiable one_ne_zero _
          have hle : ‖fderiv ℝ (TauCeti.sobolevVectorRep (by norm_num) (V t)) y‖ ≤ M := by
            refine norm_fderiv_sobolevVectorRep_le hM_nn (hVpt t ht_dom' y).2.1 fun α ↦ ?_
            obtain ⟨_, _, _, _, _, _, hρx, hux, hSx⟩ := hM_bd t ht_icc (coordOneEquiv.symm y)
            rcases fin3_cases α with rfl | rfl | rfl
            · have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 0) =
                  fun z ↦ ((ρ' t (coordOneEquiv.symm z) - ρ_bar : ℝ) : ℂ) :=
                funext fun z ↦ by rw [hV_rep t ht_dom' z]; simp [Complex.ofReal_sub]
              rw [heq, fderiv_ofReal_comp_coordSymm_single (hρ_d.sub_const ρ_bar),
                deriv_sub_const, Complex.norm_real, Real.norm_eq_abs]
              exact hρx
            · have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 1) =
                  fun z ↦ (u' t (coordOneEquiv.symm z) : ℂ) :=
                funext fun z ↦ by rw [hV_rep t ht_dom' z]; simp
              rw [heq, fderiv_ofReal_comp_coordSymm_single hu_d, Complex.norm_real,
                Real.norm_eq_abs]
              exact hux
            · have heq : (fun z ↦ TauCeti.sobolevVectorRep (by norm_num) (V t) z 2) =
                  fun z ↦ (S' t (coordOneEquiv.symm z) : ℂ) :=
                funext fun z ↦ by rw [hV_rep t ht_dom' z]; simp
              rw [heq, fderiv_ofReal_comp_coordSymm_single hS_d, Complex.norm_real,
                Real.norm_eq_abs]
              exact hSx
          rw [← hV_eq_U t ht_ico] at hy
          exact not_lt_of_ge hle hy
    refine ⟨hT'_le, fun t ht x ↦ ?_⟩
    have ht_mem := TauCeti.mem_quasilinearTimeDom_iff.mp ht
    have hV_eq_U_t : V t = U t := by
      cases T' with
      | top =>
        have hpos : 0 < t + 1 := by linarith [ht_mem.1]
        exact hU_uniq (t + 1) hpos (le_trans le_top hT'_le) V
          (isQuasilinearSol_mono hV_sol (WithTop.coe_lt_coe.mpr hpos) le_top) t
          ⟨ht_mem.1, by linarith⟩
      | coe T₁ =>
        have hT₁_pos : 0 < T₁ := WithTop.coe_lt_coe.mp hsol'.pos_T
        exact hU_uniq T₁ hT₁_pos hT'_le V hV_sol t ⟨ht_mem.1, WithTop.coe_lt_coe.mp ht_mem.2⟩
    have hpt_eq := fun α ↦ congrArg (fun z : ℂ ↦ z.re)
      (congrFun (congrArg (fun W ↦ TauCeti.sobolevVectorRep (by norm_num) W (coordOneEquiv x))
        hV_eq_U_t) α)
    have h0 := hpt_eq 0
    have h1 := hpt_eq 1
    have h2 := hpt_eq 2
    simp only [hV_rep t ht (coordOneEquiv x), LinearIsometryEquiv.symm_apply_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Complex.sub_re, Complex.ofReal_re] at h0 h1 h2
    refine ⟨?_, h1, h2⟩
    dsimp only [ρ]; linarith

end Papers.arxiv_2202_05634
