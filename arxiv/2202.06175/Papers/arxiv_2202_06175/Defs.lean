module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Classical
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.ClassicalLogDeriv
public import PaperLib.Topology.Surface.KleinBottle.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.VectorMeasure.Operations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Flat Torus Double Covers, Klein Bottle Vortex Phase Spaces, and Classical Theta Bridges

Foundational geometric, measure-theoretic, and complex-analytic definitions for point-vortex
dynamics on the Klein bottle (`main.tex`, Sections 1 and 2.1):

1. **Flat rectangular tori and Klein bottle double covers**:
   - `Torus` ($\mathbb{R}/2\pi\mathbb{Z} \times \mathbb{R}/\pi\mathbb{Z}$), area $2\pi^2$
     (`torusArea_eq`), orientation-reversing involutions `muTorus` ($\mu(z) = \bar{z} + \pi$) and
     `muAltTorus` ($\mu'(z) = -\bar{z} + i\pi/2$), and explicit `IsDoubleCover` covering maps
     `kleinDoubleCover`, `altKleinDoubleCover` onto `TauCeti.KleinBottle`.
2. **Vortex phase spaces $\widetilde{M}^N \setminus \widetilde{\Delta}$ and theta zero loci**:
   - `NonCollidingKleinCover`, `KleinPhaseSpace`, and the exact equivalence
     `nonCollidingKleinComplex_iff_theta` bridging collision avoidance on the double cover to
     nonvanishing of $\theta_1((z_i - z_j)/2, i/2)$ and $\theta_2((z_i - \bar{z}_j)/2, i/2)$.
3. **Section 1 vorticity measures, twisted Green/Robin reductions, and momentum maps**:
   - `torusVortexVorticity` and `kleinCoverVorticity` with total vorticity zero; `twistedGreen`,
     `twistedRobin`, `doubleCoverHamiltonian`, and `momentumMap` / `kleinMomentum`.
4. **Section 2.1 theta bridges and holomorphic log-norm calculus**:
   - Conjugation symmetries for general $\tau \in \mathbb{H}$, Jacobi imaginary transforms at
     $\tau = i/2$ and $\tau = 2i$, and `hasDerivAt_log_norm_comp`.

## Main declarations

- `Torus`, `coordToTorus`, `torusArea_eq`
- `muTorus`, `kleinDoubleCover`, `isDoubleCover_kleinDoubleCover`
- `muAltTorus`, `altKleinDoubleCover`, `isDoubleCover_altKleinDoubleCover`
- `KleinPhaseSpace`, `NonCollidingKleinComplex`, `nonCollidingKleinComplex_iff_theta`
- `torusVortexVorticity_univ`, `kleinCoverVorticity_univ`
- `twistedGreen`, `twistedRobin`, `doubleCoverHamiltonian_flip_inv`, `kleinMomentum`
- `thetaOne_conj`, `thetaTwo_conj`, `deriv_thetaOne_conj_of_re_eq_zero`,
  `deriv_thetaTwo_conj_of_re_eq_zero`, `logDeriv_thetaOne_conj_of_re_eq_zero`,
  `logDeriv_thetaTwo_conj_of_re_eq_zero`, `hasDerivAt_log_norm_comp`

## Source correspondence

- `main.tex` (`arXiv:2202.06175`):
  - Section 1 (`\label{eq: Ham of the double cover}`, `\label{eq: twisted Green}`,
    `\label{eq: twisted Robin}`, momentum map descent, compact/double-cover zero total vorticity).
  - Section 2.1 (`\label{def: theta functions}`, `\label{eq: Jac th element props}`,
    `\label{eq: more properties of thetas}`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Modular Parameters and Rectangular Torus Double Covers -/

/-- The modular parameter $\tau = i/2 \in \mathbb{H}$ corresponding to nome $q = e^{-\pi/2}$. -/
def tauHalf : ℍ := UpperHalfPlane.imagAxis (1 / 2) (by norm_num)

/-- Definitional unfolding of `tauHalf`. -/
theorem tauHalf_def : tauHalf = UpperHalfPlane.imagAxis (1 / 2) (by norm_num) := rfl

@[simp, grind =]
theorem coe_tauHalf : (tauHalf : ℂ) = Complex.I * (1 / 2 : ℝ) := rfl

theorem re_tauHalf : (tauHalf : ℂ).re = 0 := UpperHalfPlane.re_imagAxis _ _

/-- The modular parameter $\tau = 2i \in \mathbb{H}$ corresponding to nome $q = e^{-2\pi}$. -/
def tauTwo : ℍ := UpperHalfPlane.imagAxis 2 (by norm_num)

/-- Definitional unfolding of `tauTwo`. -/
theorem tauTwo_def : tauTwo = UpperHalfPlane.imagAxis 2 (by norm_num) := rfl

@[simp, grind =]
theorem coe_tauTwo : (tauTwo : ℂ) = Complex.I * (2 : ℝ) := rfl

theorem re_tauTwo : (tauTwo : ℂ).re = 0 := UpperHalfPlane.re_imagAxis _ _

/-- The nome $e^{i\pi (i/2)} = e^{-\pi/2}$ at `tauHalf`. -/
theorem exp_tauHalf_eq :
    cexp ((π : ℂ) * Complex.I * (tauHalf : ℂ)) = (Real.exp (-π / 2) : ℂ) := by
  have hexp : (π : ℂ) * Complex.I * (tauHalf : ℂ) = ((-π / 2 : ℝ) : ℂ) := by
    rw [coe_tauHalf]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexp, Complex.ofReal_exp]

/-- The nome $e^{i\pi (2i)} = e^{-2\pi}$ at `tauTwo`. -/
theorem exp_tauTwo_eq :
    cexp ((π : ℂ) * Complex.I * (tauTwo : ℂ)) = (Real.exp (-2 * π) : ℂ) := by
  have hexp : (π : ℂ) * Complex.I * (tauTwo : ℂ) = ((-2 * π : ℝ) : ℂ) := by
    rw [coe_tauTwo]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexp, Complex.ofReal_exp]

/-- The $2\pi$-by-$\pi$ flat rectangular torus $\mathbb{R}/2\pi\mathbb{Z} \times
\mathbb{R}/\pi\mathbb{Z}$ serving as the orientation double cover of the $\pi$-by-$\pi$
Klein bottle. -/
abbrev Torus : Type := AddCircle (2 * π) × AddCircle π

/-- Quotient projection from planar complex coordinates $z = x + i y \in \mathbb{C}$ to
`Torus`. -/
def coordToTorus (z : ℂ) : Torus :=
  ((z.re : AddCircle (2 * π)), (z.im : AddCircle π))

/-- Definitional unfolding of `coordToTorus`. -/
theorem coordToTorus_def (z : ℂ) :
    coordToTorus z = ((z.re : AddCircle (2 * π)), (z.im : AddCircle π)) := rfl

@[grind =]
theorem coordToTorus_apply (z : ℂ) :
    coordToTorus z = ((z.re : AddCircle (2 * π)), (z.im : AddCircle π)) := rfl

@[simp, grind =]
theorem coordToTorus_add (z w : ℂ) :
    coordToTorus (z + w) = coordToTorus z + coordToTorus w := by
  ext <;> simp [coordToTorus_apply]

@[simp, grind =]
theorem coordToTorus_sub (z w : ℂ) :
    coordToTorus (z - w) = coordToTorus z - coordToTorus w := by
  ext <;> simp [coordToTorus_apply]

/-- Two complex numbers project to the same point of `Torus` if and only if they differ by
an element of the rectangular lattice $2\pi\mathbb{Z} + i\pi\mathbb{Z}$. -/
theorem coordToTorus_eq_iff (z w : ℂ) :
    coordToTorus z = coordToTorus w ↔
      ∃ m n : ℤ, z - w = 2 * (π : ℂ) * m + Complex.I * ((π : ℂ) * n) := by
  rw [coordToTorus_def, coordToTorus_def, Prod.mk.injEq,
    ← sub_eq_zero (a := (z.re : AddCircle (2 * π))),
    ← sub_eq_zero (a := (z.im : AddCircle π)),
    ← AddCircle.coe_sub, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simp [← hm]; ring
    · simp [← hn]; ring
  · rintro ⟨m, n, h⟩
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
    · have hre := congrArg Complex.re h
      rw [Complex.sub_re, Complex.add_re,
        show (2 * (π : ℂ) * (m : ℂ)).re = (m : ℝ) * (2 * π) by simp; ring,
        show (Complex.I * ((π : ℂ) * (n : ℂ))).re = 0 by simp] at hre
      linarith
    · have him := congrArg Complex.im h
      rw [Complex.sub_im, Complex.add_im,
        show (2 * (π : ℂ) * (m : ℂ)).im = 0 by simp,
        show (Complex.I * ((π : ℂ) * (n : ℂ))).im = (n : ℝ) * π by simp; ring] at him
      linarith

section Measure

local instance instFactZeroLtTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactZeroLtPi : Fact (0 < π) := ⟨Real.pi_pos⟩

/-- Total Haar area of the $2\pi$-by-$\pi$ flat torus equals $2\pi^2$. -/
theorem torusArea_eq :
    (MeasureTheory.volume (Set.univ : Set Torus)).toReal = 2 * π ^ 2 := by
  rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    AddCircle.measure_univ, AddCircle.measure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

end Measure

/-- The square-model orientation-reversing involution on $\mathbb{C}$, $\mu(z) = \bar{z} + \pi$. -/
def muComplex (z : ℂ) : ℂ := star z + π

/-- Definitional unfolding of `muComplex`. -/
theorem muComplex_def (z : ℂ) : muComplex z = star z + π := rfl

@[grind =]
theorem muComplex_apply (z : ℂ) : muComplex z = star z + π := rfl

@[simp, grind =]
theorem muComplex_re (z : ℂ) : (muComplex z).re = z.re + π := by
  simp [muComplex_apply]

@[simp, grind =]
theorem muComplex_im (z : ℂ) : (muComplex z).im = -z.im := by
  simp [muComplex_apply]

theorem coordToTorus_muComplex_muComplex (z : ℂ) :
    coordToTorus (muComplex (muComplex z)) = coordToTorus z := by
  rw [coordToTorus_eq_iff]
  refine ⟨1, 0, Complex.ext ?_ ?_⟩
  · simp [muComplex_apply]; ring
  · simp [muComplex_apply]

/-- The square-model deck involution $\mu : (x, y) \mapsto (x + \pi, -y)$ on `Torus`. -/
def muTorus : Torus ≃ₜ Torus where
  toFun p := (p.1 + (π : AddCircle (2 * π)), -p.2)
  invFun p := (p.1 + (π : AddCircle (2 * π)), -p.2)
  left_inv p := by
    ext
    · dsimp only
      have h2 : (π : AddCircle (2 * π)) + (π : AddCircle (2 * π)) = 0 := by
        rw [← AddCircle.coe_add, show π + π = 2 * π by ring, AddCircle.coe_period]
      rw [add_assoc, h2, add_zero]
    · simp
  right_inv p := by
    ext
    · dsimp only
      have h2 : (π : AddCircle (2 * π)) + (π : AddCircle (2 * π)) = 0 := by
        rw [← AddCircle.coe_add, show π + π = 2 * π by ring, AddCircle.coe_period]
      rw [add_assoc, h2, add_zero]
    · simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd.neg
  continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd.neg

/-- Definitional unfolding of `muTorus`. -/
theorem muTorus_def (p : Torus) :
    muTorus p = (p.1 + (π : AddCircle (2 * π)), -p.2) := rfl

@[grind =]
theorem muTorus_apply (p : Torus) :
    muTorus p = (p.1 + (π : AddCircle (2 * π)), -p.2) := rfl

@[simp, grind =]
theorem muTorus_symm : muTorus.symm = muTorus := rfl

@[simp, grind =]
theorem muTorus_coordToTorus (z : ℂ) :
    muTorus (coordToTorus z) = coordToTorus (muComplex z) := by
  ext <;> simp [muTorus_apply, coordToTorus_apply, muComplex_apply]

theorem muTorus_involutive : Function.Involutive muTorus := muTorus.left_inv

theorem muTorus_ne_self (p : Torus) : muTorus p ≠ p := by
  intro h
  have h1 := congrArg Prod.fst h
  rw [muTorus_apply, add_eq_left, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := h1
  rw [zsmul_eq_mul] at hk
  have hk2 : (2 * k : ℤ) = 1 := by
    have hmul : ((2 * k : ℤ) : ℝ) * π = 1 * π := by push_cast; linarith
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
  omega

/-- The alternative $2\pi$-by-$\pi/2$ Klein-bottle involution on $\mathbb{C}$,
$\mu'(z) = -\bar{z} + i\pi/2$. -/
def muAltComplex (z : ℂ) : ℂ := -star z + Complex.I * ((π / 2 : ℝ) : ℂ)

/-- Definitional unfolding of `muAltComplex`. -/
theorem muAltComplex_def (z : ℂ) :
    muAltComplex z = -star z + Complex.I * ((π / 2 : ℝ) : ℂ) := rfl

@[grind =]
theorem muAltComplex_apply (z : ℂ) :
    muAltComplex z = -star z + Complex.I * ((π / 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem muAltComplex_re (z : ℂ) : (muAltComplex z).re = -z.re := by
  simp [muAltComplex_apply]

@[simp, grind =]
theorem muAltComplex_im (z : ℂ) : (muAltComplex z).im = z.im + π / 2 := by
  simp [muAltComplex_apply]

/-- The alternative Klein-bottle deck involution $\mu' : (x, y) \mapsto (-x, y + \pi/2)$ on
`Torus`. -/
def muAltTorus : Torus ≃ₜ Torus where
  toFun p := (-p.1, p.2 + ((π / 2 : ℝ) : AddCircle π))
  invFun p := (-p.1, p.2 + ((π / 2 : ℝ) : AddCircle π))
  left_inv p := by
    ext
    · simp
    · dsimp only
      have h2 : ((π / 2 : ℝ) : AddCircle π) + ((π / 2 : ℝ) : AddCircle π) = 0 := by
        rw [← AddCircle.coe_add, show π / 2 + π / 2 = π by ring, AddCircle.coe_period]
      rw [add_assoc, h2, add_zero]
  right_inv p := by
    ext
    · simp
    · dsimp only
      have h2 : ((π / 2 : ℝ) : AddCircle π) + ((π / 2 : ℝ) : AddCircle π) = 0 := by
        rw [← AddCircle.coe_add, show π / 2 + π / 2 = π by ring, AddCircle.coe_period]
      rw [add_assoc, h2, add_zero]
  continuous_toFun := continuous_fst.neg.prodMk (continuous_snd.add continuous_const)
  continuous_invFun := continuous_fst.neg.prodMk (continuous_snd.add continuous_const)

/-- Definitional unfolding of `muAltTorus`. -/
theorem muAltTorus_def (p : Torus) :
    muAltTorus p = (-p.1, p.2 + ((π / 2 : ℝ) : AddCircle π)) := rfl

@[grind =]
theorem muAltTorus_apply (p : Torus) :
    muAltTorus p = (-p.1, p.2 + ((π / 2 : ℝ) : AddCircle π)) := rfl

@[simp, grind =]
theorem muAltTorus_symm : muAltTorus.symm = muAltTorus := rfl

@[simp, grind =]
theorem muAltTorus_coordToTorus (z : ℂ) :
    muAltTorus (coordToTorus z) = coordToTorus (muAltComplex z) := by
  ext <;> simp [muAltTorus_apply, coordToTorus_apply, muAltComplex_apply]

theorem muAltTorus_involutive : Function.Involutive muAltTorus := muAltTorus.left_inv

theorem muAltTorus_ne_self (p : Torus) : muAltTorus p ≠ p := by
  intro h
  have h2 := congrArg Prod.snd h
  rw [muAltTorus_apply, add_eq_left, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨k, hk⟩ := h2
  rw [zsmul_eq_mul] at hk
  have hk2 : (2 * k : ℤ) = 1 := by
    have hmul : ((2 * k : ℤ) : ℝ) * π = 1 * π := by push_cast; linarith
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
  omega

/-- Canonical homeomorphism `Torus ≃ₜ Circle × UnitAddCircle` identifying the $y$-circle with
`Circle` and the $x$-circle with `UnitAddCircle`, intertwining `muTorus` with the mapping-torus
deck involution of `TauCeti.KleinBottle.torusDoubleCover`. -/
def torusToUnitTorus : Torus ≃ₜ Circle × UnitAddCircle :=
  ((AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero).prodCongr
    (AddCircle.homeomorphCircle Real.pi_ne_zero)).trans
    (Homeomorph.prodComm UnitAddCircle Circle)

/-- Definitional unfolding of `torusToUnitTorus`. -/
theorem torusToUnitTorus_def :
    torusToUnitTorus =
      ((AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero).prodCongr
        (AddCircle.homeomorphCircle Real.pi_ne_zero)).trans
        (Homeomorph.prodComm UnitAddCircle Circle) := rfl

@[grind =]
theorem torusToUnitTorus_apply (p : Torus) :
    torusToUnitTorus p =
      (AddCircle.homeomorphCircle Real.pi_ne_zero p.2,
        AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero p.1) := rfl

@[simp, grind =]
theorem torusToUnitTorus_muTorus (p : Torus) :
    torusToUnitTorus (muTorus p) =
      TauCeti.MappingTorus.involutiveDeckHomeomorph TauCeti.circleInvHomeomorph
        (torusToUnitTorus p) := by
  rcases p with ⟨x, y⟩
  obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨ry, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [muTorus_apply, torusToUnitTorus_apply, torusToUnitTorus_apply,
    TauCeti.MappingTorus.involutiveDeckHomeomorph_apply]
  apply Prod.ext
  · change AddCircle.homeomorphCircle Real.pi_ne_zero (-ry : AddCircle π) =
      TauCeti.circleInvHomeomorph (AddCircle.homeomorphCircle Real.pi_ne_zero (ry : AddCircle π))
    rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      TauCeti.circleInvHomeomorph_apply, AddCircle.toCircle_neg]
  · change AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero
        ((rx : AddCircle (2 * π)) + (π : AddCircle (2 * π))) =
      AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero
        (rx : AddCircle (2 * π)) + ((1 / 2 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add, AddCircle.homeomorphAddCircle_apply_mk,
      AddCircle.homeomorphAddCircle_apply_mk, ← AddCircle.coe_add]
    congr 1
    field_simp [Real.pi_ne_zero]

/-- The two-sheeted covering map `Torus → TauCeti.KleinBottle` corresponding to the square model
of Section 1 and Section 2.3 ($\mu(z) = \bar{z} + \pi$). -/
def kleinDoubleCover : C(Torus, TauCeti.KleinBottle) :=
  TauCeti.KleinBottle.torusDoubleCover.comp ⟨torusToUnitTorus, torusToUnitTorus.continuous⟩

/-- Definitional unfolding of `kleinDoubleCover`. -/
theorem kleinDoubleCover_def :
    kleinDoubleCover =
      TauCeti.KleinBottle.torusDoubleCover.comp
        ⟨torusToUnitTorus, torusToUnitTorus.continuous⟩ := rfl

theorem isDoubleCover_kleinDoubleCover : IsDoubleCover kleinDoubleCover := by
  rw [show (kleinDoubleCover : Torus → TauCeti.KleinBottle) =
      TauCeti.KleinBottle.torusDoubleCover ∘ torusToUnitTorus from rfl]
  exact TauCeti.KleinBottle.isDoubleCover_torusDoubleCover.comp_homeomorph torusToUnitTorus

@[simp, grind =]
theorem kleinDoubleCover_muTorus (p : Torus) :
    kleinDoubleCover (muTorus p) = kleinDoubleCover p := by
  have h1 : kleinDoubleCover (muTorus p) =
      TauCeti.KleinBottle.torusDoubleCover (torusToUnitTorus (muTorus p)) := rfl
  have h2 : kleinDoubleCover p =
      TauCeti.KleinBottle.torusDoubleCover (torusToUnitTorus p) := rfl
  rw [h1, h2, torusToUnitTorus_muTorus, TauCeti.KleinBottle.torusDoubleCover_def]
  exact TauCeti.MappingTorus.involutiveProductCover_involutiveDeckHomeomorph
    TauCeti.circleInvHomeomorph TauCeti.circleInvHomeomorph_involutive _

theorem kleinDoubleCover_eq_iff (p q : Torus) :
    kleinDoubleCover p = kleinDoubleCover q ↔ p = q ∨ p = muTorus q := by
  have hswap : (isDoubleCover_kleinDoubleCover).sheetSwapHomeomorph = muTorus := by
    apply Homeomorph.ext
    intro r
    symm
    rw [IsDoubleCover.sheetSwapHomeomorph_apply, IsDoubleCover.eq_sheetSwapFun_iff]
    exact ⟨kleinDoubleCover_muTorus r, muTorus_ne_self r⟩
  have hiff := (isDoubleCover_kleinDoubleCover).proj_eq_iff_eq_or_eq_sheetSwapFun
    (e := q) (e' := p)
  have hq : (isDoubleCover_kleinDoubleCover).sheetSwapFun q = muTorus q := by
    rw [← IsDoubleCover.sheetSwapHomeomorph_apply, hswap]
  simpa only [hq] using hiff

/-- Alternative homeomorphism `Torus ≃ₜ Circle × UnitAddCircle` identifying the $x$-circle with
`Circle` and the $y$-circle with `UnitAddCircle`, intertwining `muAltTorus` with the mapping-torus
deck involution of `TauCeti.KleinBottle.torusDoubleCover`. -/
def altTorusToUnitTorus : Torus ≃ₜ Circle × UnitAddCircle :=
  (AddCircle.homeomorphCircle Real.two_pi_pos.ne').prodCongr
    (AddCircle.homeomorphAddCircle π 1 Real.pi_ne_zero one_ne_zero)

/-- Definitional unfolding of `altTorusToUnitTorus`. -/
theorem altTorusToUnitTorus_def :
    altTorusToUnitTorus =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').prodCongr
        (AddCircle.homeomorphAddCircle π 1 Real.pi_ne_zero one_ne_zero) := rfl

@[grind =]
theorem altTorusToUnitTorus_apply (p : Torus) :
    altTorusToUnitTorus p =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne' p.1,
        AddCircle.homeomorphAddCircle π 1 Real.pi_ne_zero one_ne_zero p.2) := rfl

@[simp, grind =]
theorem altTorusToUnitTorus_muAltTorus (p : Torus) :
    altTorusToUnitTorus (muAltTorus p) =
      TauCeti.MappingTorus.involutiveDeckHomeomorph TauCeti.circleInvHomeomorph
        (altTorusToUnitTorus p) := by
  rcases p with ⟨x, y⟩
  obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨ry, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [muAltTorus_apply, altTorusToUnitTorus_apply, altTorusToUnitTorus_apply,
    TauCeti.MappingTorus.involutiveDeckHomeomorph_apply]
  apply Prod.ext
  · change AddCircle.homeomorphCircle Real.two_pi_pos.ne' (-rx : AddCircle (2 * π)) =
      TauCeti.circleInvHomeomorph
        (AddCircle.homeomorphCircle Real.two_pi_pos.ne' (rx : AddCircle (2 * π)))
    rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      TauCeti.circleInvHomeomorph_apply, AddCircle.toCircle_neg]
  · change AddCircle.homeomorphAddCircle π 1 Real.pi_ne_zero one_ne_zero
        ((ry : AddCircle π) + ((π / 2 : ℝ) : AddCircle π)) =
      AddCircle.homeomorphAddCircle π 1 Real.pi_ne_zero one_ne_zero (ry : AddCircle π) +
        ((1 / 2 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add, AddCircle.homeomorphAddCircle_apply_mk,
      AddCircle.homeomorphAddCircle_apply_mk, ← AddCircle.coe_add]
    congr 1
    field_simp [Real.pi_ne_zero]

/-- The alternative two-sheeted covering map `Torus → TauCeti.KleinBottle` corresponding to the
$2\pi$-by-$\pi/2$ Klein bottle model of Section 2.3 ($\mu'(z) = -\bar{z} + i\pi/2$). -/
def altKleinDoubleCover : C(Torus, TauCeti.KleinBottle) :=
  TauCeti.KleinBottle.torusDoubleCover.comp ⟨altTorusToUnitTorus, altTorusToUnitTorus.continuous⟩

/-- Definitional unfolding of `altKleinDoubleCover`. -/
theorem altKleinDoubleCover_def :
    altKleinDoubleCover =
      TauCeti.KleinBottle.torusDoubleCover.comp
        ⟨altTorusToUnitTorus, altTorusToUnitTorus.continuous⟩ := rfl

theorem isDoubleCover_altKleinDoubleCover : IsDoubleCover altKleinDoubleCover := by
  rw [show (altKleinDoubleCover : Torus → TauCeti.KleinBottle) =
      TauCeti.KleinBottle.torusDoubleCover ∘ altTorusToUnitTorus from rfl]
  exact TauCeti.KleinBottle.isDoubleCover_torusDoubleCover.comp_homeomorph altTorusToUnitTorus

@[simp, grind =]
theorem altKleinDoubleCover_muAltTorus (p : Torus) :
    altKleinDoubleCover (muAltTorus p) = altKleinDoubleCover p := by
  have h1 : altKleinDoubleCover (muAltTorus p) =
      TauCeti.KleinBottle.torusDoubleCover (altTorusToUnitTorus (muAltTorus p)) := rfl
  have h2 : altKleinDoubleCover p =
      TauCeti.KleinBottle.torusDoubleCover (altTorusToUnitTorus p) := rfl
  rw [h1, h2, altTorusToUnitTorus_muAltTorus, TauCeti.KleinBottle.torusDoubleCover_def]
  exact TauCeti.MappingTorus.involutiveProductCover_involutiveDeckHomeomorph
    TauCeti.circleInvHomeomorph TauCeti.circleInvHomeomorph_involutive _

theorem altKleinDoubleCover_eq_iff (p q : Torus) :
    altKleinDoubleCover p = altKleinDoubleCover q ↔ p = q ∨ p = muAltTorus q := by
  have hswap : (isDoubleCover_altKleinDoubleCover).sheetSwapHomeomorph = muAltTorus := by
    apply Homeomorph.ext
    intro r
    symm
    rw [IsDoubleCover.sheetSwapHomeomorph_apply, IsDoubleCover.eq_sheetSwapFun_iff]
    exact ⟨altKleinDoubleCover_muAltTorus r, muAltTorus_ne_self r⟩
  have hiff := (isDoubleCover_altKleinDoubleCover).proj_eq_iff_eq_or_eq_sheetSwapFun
    (e := q) (e' := p)
  have hq : (isDoubleCover_altKleinDoubleCover).sheetSwapFun q = muAltTorus q := by
    rw [← IsDoubleCover.sheetSwapHomeomorph_apply, hswap]
  simpa only [hq] using hiff

/-! ### 2. Vortex Phase Spaces $\widetilde{M}^N \setminus \widetilde{\Delta}$ and Theta Zeros -/

/-- Collision-avoidance predicate on the torus `Torus`: pairwise distinct torus coordinates. -/
def NonCollidingTorus {N : ℕ} (p : Fin N → Torus) : Prop :=
  ∀ i j : Fin N, i ≠ j → p i ≠ p j

theorem nonCollidingTorus_iff {N : ℕ} (p : Fin N → Torus) :
    NonCollidingTorus p ↔ ∀ i j : Fin N, i ≠ j → p i ≠ p j := Iff.rfl

/-- Collision-avoidance predicate on the Klein bottle double cover (`\widetilde{\Delta}` in
Section 1): no two distinct vortices lie at the same point or project to the same point on the
Klein bottle. -/
def NonCollidingKleinCover {N : ℕ} (p : Fin N → Torus) : Prop :=
  ∀ i j : Fin N, i ≠ j → kleinDoubleCover (p i) ≠ kleinDoubleCover (p j)

theorem nonCollidingKleinCover_iff {N : ℕ} (p : Fin N → Torus) :
    NonCollidingKleinCover p ↔
      ∀ i j : Fin N, i ≠ j → p i ≠ p j ∧ p i ≠ muTorus (p j) := by
  refine forall₃_congr fun i j _ ↦ ?_
  rw [ne_eq, ne_eq, ne_eq, kleinDoubleCover_eq_iff, not_or]

/-- The $N$-vortex phase space $\widetilde{M}^N \setminus \widetilde{\Delta}$ over the
$2\pi$-by-$\pi$ torus double cover of the Klein bottle. -/
def KleinPhaseSpace (N : ℕ) : Type :=
  {p : Fin N → Torus // NonCollidingKleinCover p}

/-- The $N$-vortex configuration space $M^N \setminus \Delta$ on `TauCeti.KleinBottle`. -/
def KleinBottleConfig (N : ℕ) : Type :=
  {q : Fin N → TauCeti.KleinBottle // Function.Injective q}

/-- Continuous projection $\widetilde{M}^N \setminus \widetilde{\Delta} \to M^N \setminus \Delta$
descending configurations from the torus double cover to `TauCeti.KleinBottle`. -/
def kleinPhaseSpaceProj {N : ℕ} (p : KleinPhaseSpace N) : KleinBottleConfig N :=
  ⟨fun i ↦ kleinDoubleCover (p.1 i), fun i j hij ↦ by
    by_contra hne
    exact p.2 i j hne hij⟩

theorem kleinPhaseSpaceProj_apply {N : ℕ} (p : KleinPhaseSpace N) (i : Fin N) :
    (kleinPhaseSpaceProj p).1 i = kleinDoubleCover (p.1 i) := rfl

/-- Complex-coordinate non-collision on the $2\pi$-by-$\pi$ torus. -/
def NonCollidingTorusComplex {N : ℕ} (z : Fin N → ℂ) : Prop :=
  NonCollidingTorus (fun i ↦ coordToTorus (z i))

theorem nonCollidingTorusComplex_iff {N : ℕ} (z : Fin N → ℂ) :
    NonCollidingTorusComplex z ↔
      ∀ i j : Fin N, i ≠ j → coordToTorus (z i) ≠ coordToTorus (z j) := Iff.rfl

/-- Complex-coordinate non-collision on the Klein bottle double cover (avoiding
$\widetilde{\Delta}$). -/
def NonCollidingKleinComplex {N : ℕ} (z : Fin N → ℂ) : Prop :=
  NonCollidingKleinCover (fun i ↦ coordToTorus (z i))

theorem nonCollidingKleinComplex_iff {N : ℕ} (z : Fin N → ℂ) :
    NonCollidingKleinComplex z ↔
      ∀ i j : Fin N, i ≠ j →
        coordToTorus (z i) ≠ coordToTorus (z j) ∧
          coordToTorus (z i) ≠ muTorus (coordToTorus (z j)) := by
  simp only [NonCollidingKleinComplex, nonCollidingKleinCover_iff]

/-- Exact characterization of torus collision avoidance via nonvanishing of
$\theta_1((z_i - z_j)/2, i/2)$. -/
theorem nonCollidingTorusComplex_iff_thetaOne {N : ℕ} (z : Fin N → ℂ) :
    NonCollidingTorusComplex z ↔
      ∀ i j : Fin N, i ≠ j → tauHalf.thetaOne ((z i - z j) / 2) ≠ 0 := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine forall₃_congr fun i j _ ↦ not_congr ?_
  rw [coordToTorus_eq_iff, UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, coe_tauHalf]
  constructor
  · rintro ⟨m, n, hmn⟩
    refine ⟨n, m, ?_⟩
    calc (n : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (m : ℂ)
        = (2 * (π : ℂ) * (m : ℂ) + Complex.I * ((π : ℂ) * (n : ℂ))) / (2 * (π : ℂ)) := by
          push_cast; field_simp [hpi0]; ring
      _ = ((z i - z j) / 2) / (π : ℂ) := by rw [← hmn]; ring
  · rintro ⟨m, n, hmn⟩
    refine ⟨n, m, ?_⟩
    have hmul : z i - z j = 2 * (π : ℂ) * (((z i - z j) / 2) / (π : ℂ)) := by
      field_simp [hpi0]
    rw [hmul, ← hmn]
    push_cast
    ring

/-- Vertical-lattice nonvanishing characterization of torus collision avoidance via
$\theta_1(i(z_i - z_j), 2i)$. -/
theorem nonCollidingTorusComplex_iff_thetaOne_vert {N : ℕ} (z : Fin N → ℂ) :
    NonCollidingTorusComplex z ↔
      ∀ i j : Fin N, i ≠ j → tauTwo.thetaOne (Complex.I * (z i - z j)) ≠ 0 := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine forall₃_congr fun i j _ ↦ not_congr ?_
  rw [coordToTorus_eq_iff, UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, coe_tauTwo]
  constructor
  · rintro ⟨m, n, hmn⟩
    refine ⟨m, -n, ?_⟩
    calc (m : ℂ) * (Complex.I * (2 : ℝ)) + ((-n : ℤ) : ℂ)
        = Complex.I * (2 * (π : ℂ) * (m : ℂ) + Complex.I * ((π : ℂ) * (n : ℂ))) / (π : ℂ) := by
          push_cast; field_simp [hpi0]; ring_nf; rw [Complex.I_sq]; ring
      _ = Complex.I * (z i - z j) / (π : ℂ) := by rw [← hmn]
  · rintro ⟨m, n, hmn⟩
    refine ⟨m, -n, ?_⟩
    have hmul : z i - z j = -Complex.I * (π : ℂ) * (Complex.I * (z i - z j) / (π : ℂ)) := by
      field_simp [hpi0]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hmul, ← hmn]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Exact characterization of the Klein bottle phase space $\widetilde{M}^N \setminus
\widetilde{\Delta}$ via nonvanishing of $\theta_1((z_i - z_j)/2, i/2)$ and
$\theta_2((z_i - \bar{z}_j)/2, i/2)$. -/
theorem nonCollidingKleinComplex_iff_theta {N : ℕ} (z : Fin N → ℂ) :
    NonCollidingKleinComplex z ↔
      ∀ i j : Fin N, i ≠ j →
        tauHalf.thetaOne ((z i - z j) / 2) ≠ 0 ∧
          tauHalf.thetaTwo ((z i - star (z j)) / 2) ≠ 0 := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [nonCollidingKleinComplex_iff]
  refine forall₃_congr fun i j _ ↦ and_congr ?_ ?_
  · rw [not_iff_not, coordToTorus_eq_iff, UpperHalfPlane.thetaOne_eq_zero_iff,
      PeriodPair.mem_lattice]
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, coe_tauHalf]
    constructor
    · rintro ⟨m, n, hmn⟩
      refine ⟨n, m, ?_⟩
      calc (n : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (m : ℂ)
          = (2 * (π : ℂ) * (m : ℂ) + Complex.I * ((π : ℂ) * (n : ℂ))) / (2 * (π : ℂ)) := by
            push_cast; field_simp [hpi0]; ring
        _ = ((z i - z j) / 2) / (π : ℂ) := by rw [← hmn]; ring
    · rintro ⟨m, n, hmn⟩
      refine ⟨n, m, ?_⟩
      have hmul : z i - z j = 2 * (π : ℂ) * (((z i - z j) / 2) / (π : ℂ)) := by
        field_simp [hpi0]
      rw [hmul, ← hmn]
      push_cast
      ring
  · rw [not_iff_not, muTorus_coordToTorus, coordToTorus_eq_iff, UpperHalfPlane.thetaTwo_eq_zero_iff,
      PeriodPair.mem_lattice]
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, coe_tauHalf,
      muComplex_def]
    constructor
    · rintro ⟨m, n, hmn⟩
      refine ⟨n, m + 1, ?_⟩
      calc (n : ℂ) * (Complex.I * (1 / 2 : ℝ)) + ((m + 1 : ℤ) : ℂ)
          = (2 * (π : ℂ) * (m : ℂ) + Complex.I * ((π : ℂ) * (n : ℂ)) + 2 * (π : ℂ)) /
              (2 * (π : ℂ)) := by push_cast; field_simp [hpi0]; ring
        _ = (z i - (star (z j) + (π : ℂ)) + 2 * (π : ℂ)) / (2 * (π : ℂ)) := by rw [← hmn]
        _ = (((z i - star (z j)) / 2) + (π : ℂ) / 2) / (π : ℂ) := by ring
    · rintro ⟨m, n, hmn⟩
      refine ⟨n - 1, m, ?_⟩
      have hmul : z i - (star (z j) + (π : ℂ)) =
          2 * (π : ℂ) * ((((z i - star (z j)) / 2) + (π : ℂ) / 2) / (π : ℂ) - 1) := by
        field_simp [hpi0]; ring
      rw [hmul, ← hmn]
      push_cast
      ring

theorem nonCollidingKleinComplex_xShift {N : ℕ} {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (θ : ℝ) :
    NonCollidingKleinComplex (fun i ↦ z i + θ) := by
  rw [nonCollidingKleinComplex_iff_theta] at hz ⊢
  intro i j hij
  obtain ⟨h1, h2⟩ := hz i j hij
  have hs1 : ((z i + (θ : ℂ)) - (z j + (θ : ℂ))) / 2 = (z i - z j) / 2 := by ring
  have hs2 : ((z i + (θ : ℂ)) - star (z j + (θ : ℂ))) / 2 = (z i - star (z j)) / 2 := by
    simp only [map_add, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hs1, hs2]
  exact ⟨h1, h2⟩

theorem nonCollidingKleinComplex_yShift {N : ℕ} {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (k : Fin N) (m : ℤ) :
    NonCollidingKleinComplex (Function.update z k (z k + Complex.I * ((π : ℂ) * (m : ℂ)))) := by
  rw [nonCollidingKleinComplex_iff] at hz ⊢
  have him : coordToTorus (z k + Complex.I * ((π : ℂ) * (m : ℂ))) = coordToTorus (z k) := by
    rw [coordToTorus_eq_iff]
    exact ⟨0, m, by ring⟩
  intro i j hij
  by_cases hik : i = k <;> by_cases hjk : j = k
  · exact absurd (hik.trans hjk.symm) hij
  · subst hik
    simp only [Function.update_self, Function.update_of_ne hjk, him]
    exact hz i j hij
  · subst hjk
    simp only [Function.update_of_ne hik, Function.update_self, him]
    exact hz i j hij
  · simp only [Function.update_of_ne hik, Function.update_of_ne hjk]
    exact hz i j hij

/-! ### 3. Section 1 Vorticity Measures, Double-Cover Reduction, and Momentum Map -/

section VorticityMeasure

local instance instFactZeroLtTwoPi' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactZeroLtPi' : Fact (0 < π) := ⟨Real.pi_pos⟩

/-- Compact-torus single-vortex signed vorticity measure $\omega = \Gamma(\delta_{x_0} - 1/A)$
with $A = 2\pi^2$ (Section 1). -/
def torusVortexVorticity (Γ : ℝ) (p : Torus) : SignedMeasure Torus :=
  VectorMeasure.dirac p Γ -
    (Γ / (2 * π ^ 2)) • (MeasureTheory.volume : Measure Torus).toSignedMeasure

/-- Definitional unfolding of `torusVortexVorticity`. -/
theorem torusVortexVorticity_def (Γ : ℝ) (p : Torus) :
    torusVortexVorticity Γ p =
      VectorMeasure.dirac p Γ -
        (Γ / (2 * π ^ 2)) • (MeasureTheory.volume : Measure Torus).toSignedMeasure := rfl

/-- On the compact torus double cover of area $2\pi^2$, the single-vortex vorticity measure
$\omega = \Gamma(\delta_{x_0} - 1/A)$ has zero total vorticity $\int_{\widetilde{M}} \omega = 0$. -/
theorem torusVortexVorticity_univ (Γ : ℝ) (p : Torus) :
    torusVortexVorticity Γ p Set.univ = 0 := by
  rw [torusVortexVorticity_def, _root_.sub_apply, _root_.smul_apply,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ p),
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    measureReal_def, torusArea_eq, smul_eq_mul,
    div_mul_cancel₀ _ (by positivity : (2 * π ^ 2 : ℝ) ≠ 0), sub_self]

end VorticityMeasure

/-- Double-cover signed vorticity measure $\omega = \Gamma\delta_{x'} - \Gamma\delta_{\mu(x')}$
associated to a point vortex of twisted strength $\Gamma$ at `kleinDoubleCover p` (Section 1). -/
def kleinCoverVorticity (Γ : ℝ) (p : Torus) : SignedMeasure Torus :=
  VectorMeasure.dirac p Γ - VectorMeasure.dirac (muTorus p) Γ

/-- Definitional unfolding of `kleinCoverVorticity`. -/
theorem kleinCoverVorticity_def (Γ : ℝ) (p : Torus) :
    kleinCoverVorticity Γ p =
      VectorMeasure.dirac p Γ - VectorMeasure.dirac (muTorus p) Γ := rfl

/-- Sheet-swap equivariance: replacing $p$ by $\mu(p)$ and $\Gamma$ by $-\Gamma$ leaves the
covering vorticity measure unchanged. -/
theorem kleinCoverVorticity_muTorus (Γ : ℝ) (p : Torus) :
    kleinCoverVorticity (-Γ) (muTorus p) = kleinCoverVorticity Γ p := by
  ext s hs
  rw [kleinCoverVorticity_def, kleinCoverVorticity_def, _root_.sub_apply,
    _root_.sub_apply, muTorus_involutive p]
  by_cases hp : p ∈ s <;> by_cases hmp : muTorus p ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs hmp, VectorMeasure.dirac_apply_of_mem hs hp,
      VectorMeasure.dirac_apply_of_mem hs hp, VectorMeasure.dirac_apply_of_mem hs hmp]
    ring
  · rw [VectorMeasure.dirac_apply_of_notMem hmp, VectorMeasure.dirac_apply_of_mem hs hp,
      VectorMeasure.dirac_apply_of_mem hs hp, VectorMeasure.dirac_apply_of_notMem hmp]
    ring
  · rw [VectorMeasure.dirac_apply_of_mem hs hmp, VectorMeasure.dirac_apply_of_notMem hp,
      VectorMeasure.dirac_apply_of_notMem hp, VectorMeasure.dirac_apply_of_mem hs hmp]
    ring
  · rw [VectorMeasure.dirac_apply_of_notMem hmp, VectorMeasure.dirac_apply_of_notMem hp,
      VectorMeasure.dirac_apply_of_notMem hp, VectorMeasure.dirac_apply_of_notMem hmp]

/-- Zero total vorticity of the covering vortex pair:
$\int_{\widetilde{M}} (\Gamma\delta_{x'} - \Gamma\delta_{x''}) = 0$. -/
theorem kleinCoverVorticity_univ (Γ : ℝ) (p : Torus) :
    kleinCoverVorticity Γ p Set.univ = 0 := by
  rw [kleinCoverVorticity_def, _root_.sub_apply,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ p),
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ (muTorus p)), sub_self]

/-- Twisted Green's function $G_M(x, y) = \widetilde{G}(x', y') - \widetilde{G}(x', \tau(y'))$
on a double cover with involution $\tau$ (Eq. (1.2)). -/
def twistedGreen {X : Type*} (Gtilde : X → X → ℝ) (τ : X → X) (x y : X) : ℝ :=
  Gtilde x y - Gtilde x (τ y)

/-- Definitional unfolding of `twistedGreen`. -/
theorem twistedGreen_def {X : Type*} (Gtilde : X → X → ℝ) (τ : X → X) (x y : X) :
    twistedGreen Gtilde τ x y = Gtilde x y - Gtilde x (τ y) := rfl

/-- Regular Robin function $R_M(x) = \widetilde{R}(x') - \widetilde{G}(x', \tau(x'))$ on a
double cover with involution $\tau$ (Eq. (1.3)). -/
def twistedRobin {X : Type*} (Gtilde : X → X → ℝ) (Rtilde : X → ℝ) (τ : X → X) (x : X) : ℝ :=
  Rtilde x - Gtilde x (τ x)

/-- Definitional unfolding of `twistedRobin`. -/
theorem twistedRobin_def {X : Type*} (Gtilde : X → X → ℝ) (Rtilde : X → ℝ) (τ : X → X)
    (x : X) :
    twistedRobin Gtilde Rtilde τ x = Rtilde x - Gtilde x (τ x) := rfl

/-- Intrinsic Hamiltonian on a double cover,
$\mathcal{H} = -\sum_{i<j}\Gamma_i\Gamma_j G_M(x_i, x_j) - \frac{1}{2}\sum_j \Gamma_j^2 R_M(x_j)$
(Eq. (1.1)). -/
def doubleCoverHamiltonian {X : Type*} (Gtilde : X → X → ℝ) (Rtilde : X → ℝ) (τ : X → X)
    {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X) : ℝ :=
  -(∑ i : Fin N, ∑ j : Fin N, if i < j then Γ i * Γ j * twistedGreen Gtilde τ (p i) (p j) else 0) -
    (1 / 2 : ℝ) * ∑ j : Fin N, (Γ j) ^ 2 * twistedRobin Gtilde Rtilde τ (p j)

/-- Definitional unfolding of `doubleCoverHamiltonian`. -/
theorem doubleCoverHamiltonian_def {X : Type*} (Gtilde : X → X → ℝ) (Rtilde : X → ℝ)
    (τ : X → X) {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X) :
    doubleCoverHamiltonian Gtilde Rtilde τ Γ p =
      -(∑ i : Fin N, ∑ j : Fin N,
          if i < j then Γ i * Γ j * twistedGreen Gtilde τ (p i) (p j) else 0) -
        (1 / 2 : ℝ) * ∑ j : Fin N, (Γ j) ^ 2 * twistedRobin Gtilde Rtilde τ (p j) := rfl

theorem twistedGreen_invol_right {X : Type*} {Gtilde : X → X → ℝ} {τ : X → X}
    (hτ : Function.Involutive τ) (x y : X) :
    twistedGreen Gtilde τ x (τ y) = -twistedGreen Gtilde τ x y := by
  rw [twistedGreen_def, twistedGreen_def, hτ y]
  ring

theorem twistedGreen_invol_left {X : Type*} {Gtilde : X → X → ℝ} {τ : X → X}
    (hτ : Function.Involutive τ)
    (hinv : ∀ a b, Gtilde (τ a) (τ b) = Gtilde a b) (x y : X) :
    twistedGreen Gtilde τ (τ x) y = -twistedGreen Gtilde τ x y := by
  rw [twistedGreen_def, twistedGreen_def]
  have h1 : Gtilde (τ x) y = Gtilde x (τ y) := by
    calc Gtilde (τ x) y = Gtilde (τ x) (τ (τ y)) := by rw [hτ y]
      _ = Gtilde x (τ y) := hinv x (τ y)
  have h2 : Gtilde (τ x) (τ y) = Gtilde x y := hinv x y
  rw [h1, h2]
  ring

theorem twistedRobin_invol {X : Type*} {Gtilde : X → X → ℝ} {Rtilde : X → ℝ} {τ : X → X}
    (hτ : Function.Involutive τ) (hsymm : ∀ a b, Gtilde a b = Gtilde b a)
    (hR : ∀ a, Rtilde (τ a) = Rtilde a) (x : X) :
    twistedRobin Gtilde Rtilde τ (τ x) = twistedRobin Gtilde Rtilde τ x := by
  rw [twistedRobin_def, twistedRobin_def, hR x, hτ x, hsymm (τ x) x]

/-- Descent of the double-cover Hamiltonian (Eq. (1.1)): flipping vortex `k` via
`(p k ↦ τ (p k), Γ k ↦ -Γ k)` leaves `doubleCoverHamiltonian` invariant whenever `τ` is an
involutive symmetry of `Gtilde` and `Rtilde`. -/
theorem doubleCoverHamiltonian_flip_inv {X : Type*} {Gtilde : X → X → ℝ} {Rtilde : X → ℝ}
    {τ : X → X} (hτ : Function.Involutive τ) (hsymm : ∀ a b, Gtilde a b = Gtilde b a)
    (hinv : ∀ a b, Gtilde (τ a) (τ b) = Gtilde a b) (hR : ∀ a, Rtilde (τ a) = Rtilde a)
    {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X) (k : Fin N) :
    doubleCoverHamiltonian Gtilde Rtilde τ (Function.update Γ k (-Γ k))
        (Function.update p k (τ (p k))) =
      doubleCoverHamiltonian Gtilde Rtilde τ Γ p := by
  rw [doubleCoverHamiltonian_def, doubleCoverHamiltonian_def]
  have h1 :
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          Function.update Γ k (-Γ k) i * Function.update Γ k (-Γ k) j *
            twistedGreen Gtilde τ (Function.update p k (τ (p k)) i)
              (Function.update p k (τ (p k)) j)
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i < j then Γ i * Γ j * twistedGreen Gtilde τ (p i) (p j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · by_cases hik : i = k <;> by_cases hjk : j = k
      · exact absurd (hik.trans hjk.symm) hij.ne
      · subst hik
        simp [Function.update_of_ne hjk, twistedGreen_invol_left hτ hinv]
      · subst hjk
        simp [Function.update_of_ne hik, twistedGreen_invol_right hτ]
      · simp [Function.update_of_ne hik, Function.update_of_ne hjk]
    · rfl
  have h2 :
      (∑ j : Fin N,
        (Function.update Γ k (-Γ k) j) ^ 2 *
          twistedRobin Gtilde Rtilde τ (Function.update p k (τ (p k)) j)) =
      ∑ j : Fin N, (Γ j) ^ 2 * twistedRobin Gtilde Rtilde τ (p j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp [twistedRobin_invol hτ hsymm hR]
    · simp [Function.update_of_ne hjk]
  rw [h1, h2]

/-- General double-cover momentum map $\Phi(z_1, \dots, z_N) = \sum_j \Gamma_j \psi(z_j)$
(Section 1). -/
def momentumMap {X M : Type*} [AddCommMonoid M] [Module ℝ M] (ψ : X → M)
    {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X) : M :=
  ∑ j : Fin N, Γ j • ψ (p j)

/-- Definitional unfolding of `momentumMap`. -/
theorem momentumMap_def {X M : Type*} [AddCommMonoid M] [Module ℝ M] (ψ : X → M)
    {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X) :
    momentumMap ψ Γ p = ∑ j : Fin N, Γ j • ψ (p j) := rfl

theorem momentumMap_flip_inv {X M : Type*} [AddCommGroup M] [Module ℝ M] {ψ : X → M}
    {τ : X → X} (hψ : ∀ x, ψ (τ x) = -ψ x) {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X)
    (k : Fin N) :
    momentumMap ψ (Function.update Γ k (-Γ k)) (Function.update p k (τ (p k))) =
      momentumMap ψ Γ p := by
  rw [momentumMap_def, momentumMap_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [hψ]
  · simp [Function.update_of_ne hjk]

/-- The Klein-bottle $S^1$-momentum $C = \sum_{j=1}^N \Gamma_j y_j$ on complex coordinates
(Section 1 and Section 4). -/
def kleinMomentum {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  momentumMap Complex.im Γ z

/-- Definitional unfolding of `kleinMomentum`. -/
theorem kleinMomentum_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    kleinMomentum Γ z = ∑ j : Fin N, Γ j * (z j).im := rfl

theorem kleinMomentum_xShift {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (θ : ℝ) :
    kleinMomentum Γ (fun j ↦ z j + θ) = kleinMomentum Γ z := by
  simp [kleinMomentum_def]

theorem kleinMomentum_mu_single {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) :
    kleinMomentum (Function.update Γ k (-Γ k)) (Function.update z k (muComplex (z k))) =
      kleinMomentum Γ z :=
  momentumMap_flip_inv muComplex_im Γ z k

/-! ### 4. Section 2.1 Classical Theta Bridges and Log-Norm Derivative Calculus -/

/-- Upper half-plane conjugation $\tau \mapsto -\bar{\tau}$ sending the nome
$q = e^{i\pi\tau}$ to $\bar{q} = e^{i\pi(-\bar{\tau})}$. -/
def conjTau (τ : ℍ) : ℍ :=
  ⟨-star (τ : ℂ), by simp [τ.im_pos]⟩

/-- Definitional unfolding of `conjTau`. -/
theorem conjTau_def (τ : ℍ) : (conjTau τ : ℂ) = -star (τ : ℂ) := rfl

@[simp, grind =]
theorem coe_conjTau (τ : ℍ) : (conjTau τ : ℂ) = -star (τ : ℂ) := rfl

theorem conjTau_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) : conjTau τ = τ := by
  apply UpperHalfPlane.ext
  rw [coe_conjTau, Complex.ext_iff]
  refine ⟨?_, by simp⟩
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
  linarith

/-- General conjugation symmetry $\theta_1(\bar{z}, \bar{q}) = \overline{\theta_1(z, q)}$
for arbitrary $\tau \in \mathbb{H}$ (Eq. (2.1)). -/
theorem thetaOne_conj (τ : ℍ) (z : ℂ) :
    (conjTau τ).thetaOne (star z) = star (τ.thetaOne z) := by
  have hsum := (UpperHalfPlane.hasSum_thetaOne_nat_sin τ z).map (starRingEnd ℂ) (by fun_prop)
  have heq : (conjTau τ).thetaOne (star z) =
      2 * ∑' n : ℕ, (-1 : ℂ) ^ n *
        cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (conjTau τ : ℂ)) *
          Complex.sin ((2 * (n : ℂ) + 1) * star z) :=
    UpperHalfPlane.thetaOne_eq_two_mul_tsum_sin (conjTau τ) (star z)
  rw [heq, Complex.star_def, ← tsum_mul_left, ← (hsum.congr_fun fun n ↦ ?_).tsum_eq]
  simp only [Function.comp_apply, map_mul, map_ofNat, map_pow, map_neg, map_one,
    ← Complex.exp_conj, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  have h1 : (π : ℂ) * -Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * starRingEnd ℂ (τ : ℂ) =
      (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (conjTau τ : ℂ) := by
    rw [coe_conjTau, Complex.star_def]
    ring
  rw [h1, ← Complex.sin_conj, map_mul, map_add, map_mul, map_ofNat, map_natCast, map_one]

/-- General conjugation symmetry $\theta_2(\bar{z}, \bar{q}) = \overline{\theta_2(z, q)}$
for arbitrary $\tau \in \mathbb{H}$ (Eq. (2.1)). -/
theorem thetaTwo_conj (τ : ℍ) (z : ℂ) :
    (conjTau τ).thetaTwo (star z) = star (τ.thetaTwo z) := by
  rw [UpperHalfPlane.thetaTwo_def, UpperHalfPlane.thetaTwo_def,
    show star z + (π : ℂ) / 2 = star (z + (π : ℂ) / 2) by simp, thetaOne_conj]

/-- Helper differentiating $w \mapsto \overline{f(\bar{w})}$ for a complex-differentiable
function $f$. -/
theorem hasDerivAt_star_comp_star {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' (star z)) :
    HasDerivAt (fun w : ℂ ↦ star (f (star w))) (star f') z := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hcomp : Tendsto (fun w : ℂ ↦ ‖star w - star z‖⁻¹ *
      ‖f (star w) - f (star z) - (star w - star z) • f'‖) (𝓝 z) (𝓝 0) :=
    hf.comp continuous_star.continuousAt
  refine hcomp.congr fun w ↦ ?_
  have hnorm1 : ‖star w - star z‖ = ‖w - z‖ := by
    rw [← star_sub, norm_star]
  have hnorm2 : ‖f (star w) - f (star z) - (star w - star z) • f'‖ =
      ‖star (f (star w)) - star (f (star z)) - (w - z) • star f'‖ := by
    rw [← norm_star]
    congr 1
    simp only [smul_eq_mul, star_sub, star_mul, star_star]
    ring
  rw [hnorm1, hnorm2]

theorem deriv_thetaOne_conj (τ : ℍ) (z : ℂ) :
    deriv (conjTau τ).thetaOne (star z) = star (deriv τ.thetaOne z) := by
  have hfun : (fun w : ℂ ↦ star ((conjTau τ).thetaOne (star w))) = τ.thetaOne :=
    funext fun w ↦ by rw [thetaOne_conj, star_star]
  have h1 : HasDerivAt (fun w : ℂ ↦ star ((conjTau τ).thetaOne (star w)))
      (star (deriv (conjTau τ).thetaOne (star z))) z :=
    hasDerivAt_star_comp_star
      (UpperHalfPlane.differentiable_thetaOne (conjTau τ) (star z)).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ ↦ star ((conjTau τ).thetaOne (star w)))
      (deriv τ.thetaOne z) z := by
    rw [hfun]
    exact (UpperHalfPlane.differentiable_thetaOne τ z).hasDerivAt
  have heq := h1.unique h2
  simpa only [star_star] using congrArg star heq

theorem deriv_thetaTwo_conj (τ : ℍ) (z : ℂ) :
    deriv (conjTau τ).thetaTwo (star z) = star (deriv τ.thetaTwo z) := by
  have hfun : (fun w : ℂ ↦ star ((conjTau τ).thetaTwo (star w))) = τ.thetaTwo :=
    funext fun w ↦ by rw [thetaTwo_conj, star_star]
  have h1 : HasDerivAt (fun w : ℂ ↦ star ((conjTau τ).thetaTwo (star w)))
      (star (deriv (conjTau τ).thetaTwo (star z))) z :=
    hasDerivAt_star_comp_star
      (UpperHalfPlane.differentiable_thetaTwo (conjTau τ) (star z)).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ ↦ star ((conjTau τ).thetaTwo (star w)))
      (deriv τ.thetaTwo z) z := by
    rw [hfun]
    exact (UpperHalfPlane.differentiable_thetaTwo τ z).hasDerivAt
  have heq := h1.unique h2
  simpa only [star_star] using congrArg star heq

theorem deriv_thetaOne_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    deriv τ.thetaOne (star z) = star (deriv τ.thetaOne z) := by
  simpa only [conjTau_of_re_eq_zero hτ] using deriv_thetaOne_conj τ z

theorem deriv_thetaTwo_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    deriv τ.thetaTwo (star z) = star (deriv τ.thetaTwo z) := by
  simpa only [conjTau_of_re_eq_zero hτ] using deriv_thetaTwo_conj τ z

theorem logDeriv_thetaOne_conj (τ : ℍ) (z : ℂ) :
    logDeriv (conjTau τ).thetaOne (star z) = star (logDeriv τ.thetaOne z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_thetaOne_conj, thetaOne_conj]
  simp only [Complex.star_def, map_div₀]

theorem logDeriv_thetaTwo_conj (τ : ℍ) (z : ℂ) :
    logDeriv (conjTau τ).thetaTwo (star z) = star (logDeriv τ.thetaTwo z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_thetaTwo_conj, thetaTwo_conj]
  simp only [Complex.star_def, map_div₀]

theorem logDeriv_thetaOne_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    logDeriv τ.thetaOne (star z) = star (logDeriv τ.thetaOne z) := by
  simpa only [conjTau_of_re_eq_zero hτ] using logDeriv_thetaOne_conj τ z

theorem logDeriv_thetaTwo_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    logDeriv τ.thetaTwo (star z) = star (logDeriv τ.thetaTwo z) := by
  simpa only [conjTau_of_re_eq_zero hτ] using logDeriv_thetaTwo_conj τ z

/-- Jacobi's imaginary transformation at $\lambda = 2$:
$2^{-1/2} e^{z^2/(2\pi)} \theta_1(z/2, i/2) = -i \theta_1(iz, 2i)$. -/
theorem thetaOne_imag_transform_two (z : ℂ) :
    (Real.sqrt 2 : ℂ)⁻¹ * cexp (z ^ 2 / (2 * (π : ℂ))) * tauHalf.thetaOne (z / 2) =
      -Complex.I * tauTwo.thetaOne (Complex.I * z) := by
  have h := UpperHalfPlane.thetaOne_imag_transform (lam := 2) (by norm_num) z
  have hhalf : UpperHalfPlane.imagAxis (2 : ℝ)⁻¹ (inv_pos.mpr (by norm_num)) = tauHalf := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_imagAxis, tauHalf_def]
  have htwo : UpperHalfPlane.imagAxis (2 : ℝ) (by norm_num) = tauTwo := rfl
  rw [hhalf, htwo, show ((2 : ℝ) : ℂ)⁻¹ * z = z / 2 by push_cast; ring,
    show z ^ 2 / ((π : ℂ) * ((2 : ℝ) : ℂ)) = z ^ 2 / (2 * (π : ℂ)) by push_cast; ring] at h
  exact h

/-- Jacobi's imaginary transformation at $\lambda = 1/2$:
$\sqrt{2} e^{2 z^2 / \pi} \theta_1(2z, 2i) = -i \theta_1(iz, i/2)$. -/
theorem thetaOne_imag_transform_half (z : ℂ) :
    (Real.sqrt (1 / 2 : ℝ) : ℂ)⁻¹ * cexp (2 * z ^ 2 / (π : ℂ)) * tauTwo.thetaOne (2 * z) =
      -Complex.I * tauHalf.thetaOne (Complex.I * z) := by
  have h := UpperHalfPlane.thetaOne_imag_transform (lam := 1 / 2) (by norm_num) z
  have htwo : UpperHalfPlane.imagAxis (1 / 2 : ℝ)⁻¹ (inv_pos.mpr (by norm_num)) = tauTwo := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_imagAxis, tauTwo_def]
  have hhalf : UpperHalfPlane.imagAxis (1 / 2 : ℝ) (by norm_num) = tauHalf := rfl
  rw [htwo, hhalf, show ((1 / 2 : ℝ) : ℂ)⁻¹ * z = 2 * z by push_cast; ring,
    show z ^ 2 / ((π : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 2 * z ^ 2 / (π : ℂ) by push_cast; ring] at h
  exact h

/-- Logarithmic-norm derivative formula along a differentiable real curve $\gamma : \mathbb{R} \to
\mathbb{C}$ composed with a complex-differentiable function $f$ away from zeros:
$\frac{\mathrm{d}}{\mathrm{d}t}\log\|f(\gamma(t))\| =
\mathrm{Re}\!\left(\frac{f'(\gamma(t))}{f(\gamma(t))}\gamma'(t)\right)$. -/
theorem hasDerivAt_log_norm_comp {f : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (γ t)) (hf0 : f (γ t) ≠ 0) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s : ℝ ↦ Real.log ‖f (γ s)‖) ((logDeriv f (γ t) * v).re) t := by
  have hfn : (fun s : ℝ ↦ Real.log ‖f (γ s)‖) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (f (γ s))) := by
    ext s
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
    ring
  rw [hfn]
  have hfg : HasDerivAt (fun s : ℝ ↦ f (γ s)) (deriv f (γ t) * v) t :=
    hf.hasDerivAt.comp t hγ
  have hre : HasDerivAt (fun s : ℝ ↦ (f (γ s)).re) (deriv f (γ t) * v).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfg
  have him : HasDerivAt (fun s : ℝ ↦ (f (γ s)).im) (deriv f (γ t) * v).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hfg
  have hnsq_eq : (fun s : ℝ ↦ Complex.normSq (f (γ s))) =
      fun s : ℝ ↦ (f (γ s)).re * (f (γ s)).re + (f (γ s)).im * (f (γ s)).im := by
    ext s; simp [Complex.normSq_apply]
  have hnsq : HasDerivAt (fun s : ℝ ↦ Complex.normSq (f (γ s)))
      (2 * (f (γ t)).re * (deriv f (γ t) * v).re +
        2 * (f (γ t)).im * (deriv f (γ t) * v).im) t := by
    rw [hnsq_eq]
    exact ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)
  have hpos : Complex.normSq (f (γ t)) ≠ 0 := (Complex.normSq_pos.mpr hf0).ne'
  have hlog := (hnsq.log hpos).const_mul (1 / 2 : ℝ)
  refine hlog.congr_deriv ?_
  rw [logDeriv_apply]
  have hmul : (deriv f (γ t) / f (γ t) * v).re =
      ((deriv f (γ t) * v).re * (f (γ t)).re + (deriv f (γ t) * v).im * (f (γ t)).im) /
        Complex.normSq (f (γ t)) := by
    rw [show deriv f (γ t) / f (γ t) * v =
        ((deriv f (γ t) * v) * starRingEnd ℂ (f (γ t))) /
          ((Complex.normSq (f (γ t)) : ℝ) : ℂ) by
        rw [div_eq_mul_inv, Complex.inv_def, Complex.ofReal_inv]; ring,
      Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hmul]
  field_simp [hpos]

theorem hasDerivAt_log_norm_add_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ}
    (hf0 : f z ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + Complex.I * (z.im : ℂ))‖)
      (logDeriv f z).re z.re := by
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hγ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + Complex.I * (z.im : ℂ)) 1 z.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const (Complex.I * (z.im : ℂ))
  have hf_at : DifferentiableAt ℂ f ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
    rw [hz]; exact hf z
  have h := hasDerivAt_log_norm_comp (γ := fun x : ℝ ↦ (x : ℂ) + Complex.I * (z.im : ℂ))
    hf_at (by rwa [hz]) hγ
  simpa only [hz, mul_one] using h

theorem hasDerivAt_log_norm_add_I_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ}
    (hf0 : f z ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log ‖f ((z.re : ℂ) + Complex.I * (y : ℂ))‖)
      (-(logDeriv f z).im) z.im := by
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hγ : HasDerivAt (fun y : ℝ ↦ (z.re : ℂ) + Complex.I * (y : ℂ)) Complex.I z.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := z.im)).const_mul Complex.I).const_add
      (z.re : ℂ)
  have hf_at : DifferentiableAt ℂ f ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
    rw [hz]; exact hf z
  have h := hasDerivAt_log_norm_comp (γ := fun y : ℝ ↦ (z.re : ℂ) + Complex.I * (y : ℂ))
    hf_at (by rwa [hz]) hγ
  simpa only [hz, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] using h

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

private lemma ne_coordToTorus_of_im_eq {a b : ℂ} {s : ℝ}
    (hs : s = 1 / 4 ∨ s = -1 / 4) (him : a.im - b.im = s * π) :
    coordToTorus a ≠ coordToTorus b := by
  intro heq
  rw [coordToTorus_eq_iff] at heq
  obtain ⟨m, n, hmn⟩ := heq
  have him2 := congrArg Complex.im hmn
  rw [Complex.sub_im, Complex.add_im,
    show (2 * (π : ℂ) * (m : ℂ)).im = 0 by simp,
    show (Complex.I * ((π : ℂ) * (n : ℂ))).im = (n : ℝ) * π by simp; ring] at him2
  have hn : s * π = (n : ℝ) * π := by linarith
  have hns : (4 * n : ℤ) = 1 ∨ (4 * n : ℤ) = -1 := by
    rcases hs with rfl | rfl
    · left
      have hmul : ((4 * n : ℤ) : ℝ) * π = 1 * π := by push_cast; linarith
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
    · right
      have hmul : ((4 * n : ℤ) : ℝ) * π = -1 * π := by push_cast; linarith
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
  omega

/-- Non-vacuity witness: two distinct non-colliding vortices at $z_0 = 0$ and
$z_1 = \pi/2 + i\pi/4$ avoid $\widetilde{\Delta}$ and therefore inhabit `KleinPhaseSpace 2`. -/
theorem nonCollidingKleinComplex_two_witness :
    NonCollidingKleinComplex ![0, (π / 2 : ℝ) + Complex.I * (π / 4 : ℝ)] := by
  rw [nonCollidingKleinComplex_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · constructor
    · exact ne_coordToTorus_of_im_eq (Or.inr rfl) (by simp; ring)
    · rw [muTorus_coordToTorus]
      exact ne_coordToTorus_of_im_eq (Or.inl rfl) (by simp; ring)
  · constructor
    · exact ne_coordToTorus_of_im_eq (Or.inl rfl) (by simp; ring)
    · rw [muTorus_coordToTorus]
      exact ne_coordToTorus_of_im_eq (Or.inl rfl) (by simp; ring)

end Papers.arxiv_2202_06175

end
