module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2202_05675.MechKinkMulti
public import Papers.arxiv_2202_05675.MechKinkOne

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Mech-Oscillon Late-Time Decay Asymptotics and Higher-`N` Multi-Cluster Decompositions

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the small-amplitude late-time decay regime of symmetric `N = 2` mech-oscillons and the
multi-cluster decompositions of `N ≥ 3` mech-fields into topological kinks, anti-kinks, and
mech-oscillons from Sections IV.A–IV.B and Section V of Filip Blaschke and Ondřej Nicolas
Karpíšek, *"Mechanization of scalar field theory in 1+1 dimensions"* (`arXiv:2202.05675v1`):

1. **Asymptotic decay regime of `N = 2` mech-oscillons (`MechOscillonAsymptoticODE`)**:
   effective Lagrangian `mechOscillonAsymptoticLag`, conserved `mechOscillonAsymptoticEnergy`,
   scaling Noether charge `mechOscillonAsymptoticCb`, exact `φ⁴` exponential-coordinate
   decompositions, Bogomolny bound `E_asymp ≥ (1 / 2) √(mSq / 3) |C_b|`, exact ray solution
   `a(t) = a₀ - √(mSq / 3) t`, `b(t) = b₀ + 2 √(mSq / 3) t`, and general-orbit late-time decay
   (`mechOscillonAsymptotic_general_tendsto`) via exact complex oscillator linearization.
2. **Higher-`N` (`N ≥ 3`) multi-cluster decompositions and vacuum decoupling**:
   interior-joint additive splitting, vacuum-segment cluster decoupling (Lagrangian, energy,
   momentum, Euler–Lagrange equations, and two-segment plateau `φ`-force vanishing), plus
   `N = 3` (`K K̄` pair, boosted `x`-EOMs, single-segment plateau normal force), `N = 4`
   (`K` + oscillon + `K̄`), `N = 6` (twin oscillons), and `N = 7` (`2 K K̄`).
## Source correspondence
- `master2.tex` (`arXiv:2202.05675v1`), lines 714–828.

## Formalization Notes
- For `N = 3` (`v_L = v_R = -1`, `φ = ![1, 1]`), fixing `φ_1 = φ_2 = 1` decouples the Lagrangian,
  energy, momentum, and all four `x_i` Euler–Lagrange equations into a free `N = 1` kink and
  anti-kink; in unconstrained `(x, φ)` coordinates at finite width `w`, the normal plateau force
  at `φ_1 = 1` is `-((1 - (-1)) / (2 * w)) * (1 - v^2) ≠ 0`
  (`mechJointForcePhi_N3_kink_antikink`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675
noncomputable section
open Filter Set Topology

/-! ### 1. Asymptotic Decay Regime of `N = 2` Mech-Oscillons -/

section OscillonAsymptotics

/-- Asymptotic small-amplitude effective Lagrangian
`(1 / 6) * exp(2 a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2 - mSq)` for a symmetric `N = 2`
mech-oscillon in exponential coordinates `R = exp b`, `A = exp a` (`mSq = V''(v)`). -/
def mechOscillonAsymptoticLag (mSq a b adot bdot : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.exp (2 * a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2 - mSq)

/-- Definitional unfolding lemma for `mechOscillonAsymptoticLag`. -/
theorem mechOscillonAsymptoticLag_def (mSq a b adot bdot : ℝ) :
    mechOscillonAsymptoticLag mSq a b adot bdot =
      (1 / 6 : ℝ) * Real.exp (2 * a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2 - mSq) := rfl

/-- Asymptotic conserved energy
`(1 / 6) * exp(2 a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2 + mSq)` of the small-amplitude
symmetric `N = 2` mech-oscillon decay regime. -/
def mechOscillonAsymptoticEnergy (mSq a b adot bdot : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.exp (2 * a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2 + mSq)

/-- Definitional unfolding lemma for `mechOscillonAsymptoticEnergy`. -/
theorem mechOscillonAsymptoticEnergy_def (mSq a b adot bdot : ℝ) :
    mechOscillonAsymptoticEnergy mSq a b adot bdot =
      (1 / 6 : ℝ) * Real.exp (2 * a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2 + mSq) := rfl

/-- Conserved scaling Noether charge `C_b = exp(2 a + b) * bdot` of
`MechOscillonAsymptoticODE`. -/
def mechOscillonAsymptoticCb (a b bdot : ℝ) : ℝ := Real.exp (2 * a + b) * bdot

/-- Definitional unfolding lemma for `mechOscillonAsymptoticCb`. -/
theorem mechOscillonAsymptoticCb_def (a b bdot : ℝ) :
    mechOscillonAsymptoticCb a b bdot = Real.exp (2 * a + b) * bdot := rfl

/-- Asymptotic decay ODE system for a symmetric `N = 2` mech-oscillon in exponential coordinates
`R(t) = exp(b(t))`, `A(t) = exp(a(t))` around a vacuum of curvature `mSq`:
`a'' = (b')^2 - (a')^2 - mSq` and `b'' = -2 a' b' - (b')^2`. -/
def MechOscillonAsymptoticODE (mSq : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt a (deriv a t) t ∧ HasDerivAt b (deriv b t) t ∧
    HasDerivAt (deriv a) (deriv b t ^ 2 - deriv a t ^ 2 - mSq) t ∧
    HasDerivAt (deriv b) (-2 * deriv a t * deriv b t - deriv b t ^ 2) t

/-- Definitional unfolding lemma for `MechOscillonAsymptoticODE`. -/
theorem MechOscillonAsymptoticODE_def (mSq : ℝ) (a b : ℝ → ℝ) :
    MechOscillonAsymptoticODE mSq a b =
      ∀ t : ℝ, HasDerivAt a (deriv a t) t ∧ HasDerivAt b (deriv b t) t ∧
        HasDerivAt (deriv a) (deriv b t ^ 2 - deriv a t ^ 2 - mSq) t ∧
        HasDerivAt (deriv b) (-2 * deriv a t * deriv b t - deriv b t ^ 2) t := rfl

/-- Logical equivalence unfolding `MechOscillonAsymptoticODE`. -/
@[simp] theorem MechOscillonAsymptoticODE_iff (mSq : ℝ) (a b : ℝ → ℝ) :
    MechOscillonAsymptoticODE mSq a b ↔
      ∀ t : ℝ, HasDerivAt a (deriv a t) t ∧ HasDerivAt b (deriv b t) t ∧
        HasDerivAt (deriv a) (deriv b t ^ 2 - deriv a t ^ 2 - mSq) t ∧
        HasDerivAt (deriv b) (-2 * deriv a t * deriv b t - deriv b t ^ 2) t := Iff.rfl

/-- Constructor for `MechOscillonAsymptoticODE` from explicit first-derivative witnesses. -/
theorem MechOscillonAsymptoticODE.of_hasDerivAt {mSq : ℝ} {a b da db : ℝ → ℝ}
    (ha : ∀ t : ℝ, HasDerivAt a (da t) t) (hb : ∀ t : ℝ, HasDerivAt b (db t) t)
    (hda : ∀ t : ℝ, HasDerivAt da (db t ^ 2 - da t ^ 2 - mSq) t)
    (hdb : ∀ t : ℝ, HasDerivAt db (-2 * da t * db t - db t ^ 2) t) :
    MechOscillonAsymptoticODE mSq a b := fun t ↦ by
  rw [funext fun s ↦ (ha s).deriv, funext fun s ↦ (hb s).deriv]; exact ⟨ha t, hb t, hda t, hdb t⟩

private lemma mechComponents_N2_symm_phi4_exp_eq (a b adot bdot : ℝ) :
    let R := Real.exp b; let Rdot := bdot * Real.exp b
    let A := Real.exp a; let Adot := adot * Real.exp a
    mechKineticEnergy (-1) (-1) ![-R / 2, 0, R / 2] ![-Rdot / 2, 0, Rdot / 2] ![-1 + A] ![Adot] =
        (1 / 6 : ℝ) * Real.exp (2 * a + b) * (adot ^ 2 + adot * bdot + bdot ^ 2) ∧
      mechGradientEnergy (-1) (-1) ![-R / 2, 0, R / 2] ![-1 + A] +
          mechPotentialEnergy phi4Potential phi4Primitive (-1) (-1)
            ![-R / 2, 0, R / 2] ![-1 + A] =
        (2 / 3 : ℝ) * Real.exp (2 * a + b) + 2 * Real.exp (2 * a - b) -
          (1 / 2 : ℝ) * Real.exp (3 * a + b) + (1 / 10 : ℝ) * Real.exp (4 * a + b) := by
  intro R Rdot A Adot; have hR : R ≠ 0 := (Real.exp_pos b).ne'
  have hA : A ≠ 0 := (Real.exp_pos a).ne'
  have hw0 : segWidth ![-R / 2, 0, R / 2] (0 : Fin 2) = R / 2 := by rw [segWidth_def]; dsimp; ring
  have hw1 : segWidth ![-R / 2, 0, R / 2] (1 : Fin 2) = R / 2 := by rw [segWidth_def]; dsimp; ring
  have hj00 : jointPhi 2 (-1) (-1) ![-1 + A] (0 : Fin 2).castSucc = -1 :=
    jointPhi_zero 2 (-1) (-1) ![-1 + A]
  have hj01 : jointPhi 2 (-1) (-1) ![-1 + A] (0 : Fin 2).succ = -1 + A := by
    simpa using jointPhi_interior (N := 2) (-1) (-1) ![-1 + A] (0 : Fin 1)
  have hj10 : jointPhi 2 (-1) (-1) ![-1 + A] (1 : Fin 2).castSucc = -1 + A := hj01
  have hj11 : jointPhi 2 (-1) (-1) ![-1 + A] (1 : Fin 2).succ = -1 :=
    jointPhi_last (N := 2) (by omega) (-1) (-1) ![-1 + A]
  have hpd00 : jointPhiDot 2 ![Adot] (0 : Fin 2).castSucc = 0 := jointPhiDot_zero 2 ![Adot]
  have hpd01 : jointPhiDot 2 ![Adot] (0 : Fin 2).succ = Adot := by
    rw [jointPhiDot_def]; simpa using jointPhi_interior (N := 2) 0 0 ![Adot] (0 : Fin 1)
  have hpd10 : jointPhiDot 2 ![Adot] (1 : Fin 2).castSucc = Adot := hpd01
  have hpd11 : jointPhiDot 2 ![Adot] (1 : Fin 2).succ = 0 :=
    jointPhiDot_last (N := 2) (by omega) ![Adot]
  have hk0 : segSlope (-1) (-1) ![-R / 2, 0, R / 2] ![-1 + A] 0 = 2 * A / R := by
    rw [segSlope_def, segJump_def, hj01, hj00, hw0]; field_simp [hR]; ring
  have hk1 : segSlope (-1) (-1) ![-R / 2, 0, R / 2] ![-1 + A] 1 = -(2 * A / R) := by
    rw [segSlope_def, segJump_def, hj11, hj10, hw1]; field_simp [hR]; ring
  have hp0 : potentialSlopeAvg phi4Potential phi4Primitive (-1) (-1 + A) =
      2 * A ^ 2 / 3 - A ^ 3 / 2 + A ^ 4 / 10 := by
    rw [potentialSlopeAvg_of_ne _ _ (by intro h; apply hA; linarith),
      phi4Primitive_def, phi4Primitive_def, show (-1 + A) - (-1) = A by ring]
    field_simp [hA]; ring
  have hp1 : potentialSlopeAvg phi4Potential phi4Primitive (-1 + A) (-1) =
      2 * A ^ 2 / 3 - A ^ 3 / 2 + A ^ 4 / 10 := by
    rw [potentialSlopeAvg_of_ne _ _ (by intro h; apply hA; linarith),
      phi4Primitive_def, phi4Primitive_def, show (-1 : ℝ) - (-1 + A) = -A by ring]
    field_simp [hA]; ring
  have h2a : Real.exp (2 * a) = A ^ 2 := by
    rw [show 2 * a = a + a by ring, Real.exp_add]; dsimp [A]; ring
  have hexp2ab : Real.exp (2 * a + b) = A ^ 2 * R := by rw [Real.exp_add, h2a]
  have hexp2a_sub_b : Real.exp (2 * a - b) = A ^ 2 / R := by rw [Real.exp_sub, h2a]
  have hexp3ab : Real.exp (3 * a + b) = A ^ 3 * R := by
    rw [show 3 * a + b = (2 * a + a) + b by ring, Real.exp_add, Real.exp_add, h2a]
    dsimp [A, R]; ring
  have hexp4ab : Real.exp (4 * a + b) = A ^ 4 * R := by
    rw [show 4 * a + b = (2 * a + 2 * a) + b by ring, Real.exp_add, Real.exp_add, h2a]
    dsimp [R]; ring
  refine ⟨?_, ?_⟩
  · rw [mechKineticEnergy_eq_traceForm, Fin.sum_univ_two, segVelTraceA_def, segVelTraceB_def,
      segVelTraceA_def, segVelTraceB_def, hw0, hw1, hpd00, hpd01, hpd10, hpd11, hk0, hk1, hexp2ab]
    dsimp [A, R, Adot, Rdot] at *; field_simp [hR]; ring
  · rw [mechGradientEnergy_def, mechPotentialEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hw0, hw1, hj00, hj01, hj10, hj11, hk0, hk1, hp0, hp1,
      hexp2ab, hexp2a_sub_b, hexp3ab, hexp4ab]
    dsimp [A, R] at *; field_simp [hR]; ring

/-- Exact decomposition of the symmetric `N = 2` `φ⁴` mech-oscillon Lagrangian around `v = -1`
in exponential coordinates `x = ![-e^b / 2, 0, e^b / 2]`, `φ = ![-1 + e^a]`. -/
theorem mechLagrangian_N2_symm_phi4_exp_eq (a b adot bdot : ℝ) :
    let R := Real.exp b; let Rdot := bdot * Real.exp b
    let A := Real.exp a; let Adot := adot * Real.exp a
    mechLagrangian phi4Potential phi4Primitive (-1) (-1)
        ![-R / 2, 0, R / 2] ![-Rdot / 2, 0, Rdot / 2] ![-1 + A] ![Adot] =
      mechOscillonAsymptoticLag (iteratedDeriv 2 phi4Potential (-1)) a b adot bdot -
        2 * Real.exp (2 * a - b) + (1 / 2 : ℝ) * Real.exp (3 * a + b) -
        (1 / 10 : ℝ) * Real.exp (4 * a + b) := by
  intro R Rdot A Adot; obtain ⟨hT, hGP⟩ := mechComponents_N2_symm_phi4_exp_eq a b adot bdot
  rw [mechLagrangian_def, iteratedDeriv_two_phi4Potential_neg_one, mechOscillonAsymptoticLag_def]
  linarith

/-- Exact decomposition of the symmetric `N = 2` `φ⁴` mech-oscillon energy around `v = -1`
in exponential coordinates `x = ![-e^b / 2, 0, e^b / 2]`, `φ = ![-1 + e^a]`. -/
theorem mechEnergy_N2_symm_phi4_exp_eq (a b adot bdot : ℝ) :
    let R := Real.exp b; let Rdot := bdot * Real.exp b
    let A := Real.exp a; let Adot := adot * Real.exp a
    mechEnergy phi4Potential phi4Primitive (-1) (-1)
        ![-R / 2, 0, R / 2] ![-Rdot / 2, 0, Rdot / 2] ![-1 + A] ![Adot] =
      mechOscillonAsymptoticEnergy (iteratedDeriv 2 phi4Potential (-1)) a b adot bdot +
        2 * Real.exp (2 * a - b) + (1 / 10 : ℝ) * Real.exp (4 * a + b) -
        (1 / 2 : ℝ) * Real.exp (3 * a + b) := by
  intro R Rdot A Adot; obtain ⟨hT, hGP⟩ := mechComponents_N2_symm_phi4_exp_eq a b adot bdot
  rw [mechEnergy_def, iteratedDeriv_two_phi4Potential_neg_one, mechOscillonAsymptoticEnergy_def]
  linarith

/-- **First integral `C_b` of `MechOscillonAsymptoticODE`**: along any solution `(a, b)`,
`t ↦ exp(2 a(t) + b(t)) * b'(t)` has zero derivative and equals its initial value at `t = 0`. -/
theorem mechOscillonAsymptotic_conserved_Cb {mSq : ℝ} {a b : ℝ → ℝ}
    (hode : MechOscillonAsymptoticODE mSq a b) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ mechOscillonAsymptoticCb (a s) (b s) (deriv b s)) 0 t) ∧
    (∀ t : ℝ, mechOscillonAsymptoticCb (a t) (b t) (deriv b t) =
      mechOscillonAsymptoticCb (a 0) (b 0) (deriv b 0)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ mechOscillonAsymptoticCb (a s) (b s) (deriv b s)) 0 t :=
    fun t ↦ by
      obtain ⟨ha, hb, _, hdb⟩ := hode t; simp_rw [mechOscillonAsymptoticCb_def]
      exact (((ha.const_mul 2).add hb).exp.mul hdb).congr_deriv (by ring)
  exact ⟨hd, fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0⟩

/-- **Conservation of asymptotic energy `E_asymp` along `MechOscillonAsymptoticODE`**:
`t ↦ (1 / 6) * exp(2 a(t) + b(t)) * (a'(t)^2 + a'(t) b'(t) + b'(t)^2 + mSq)` has zero derivative
and equals its initial value at `t = 0`. -/
theorem mechOscillonAsymptotic_conserved_energy {mSq : ℝ} {a b : ℝ → ℝ}
    (hode : MechOscillonAsymptoticODE mSq a b) :
    (∀ t : ℝ, HasDerivAt
      (fun s ↦ mechOscillonAsymptoticEnergy mSq (a s) (b s) (deriv a s) (deriv b s)) 0 t) ∧
    (∀ t : ℝ, mechOscillonAsymptoticEnergy mSq (a t) (b t) (deriv a t) (deriv b t) =
      mechOscillonAsymptoticEnergy mSq (a 0) (b 0) (deriv a 0) (deriv b 0)) := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun s ↦ mechOscillonAsymptoticEnergy mSq (a s) (b s) (deriv a s) (deriv b s)) 0 t :=
    fun t ↦ by
      obtain ⟨ha, hb, hda, hdb⟩ := hode t; simp_rw [mechOscillonAsymptoticEnergy_def]
      exact ((((ha.const_mul 2).add hb).exp.const_mul (1 / 6 : ℝ)).mul
        ((((hda.pow 2).add (hda.mul hdb)).add (hdb.pow 2)).add_const mSq)).congr_deriv
        (by dsimp; ring)
  exact ⟨hd, fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0⟩

/-- Universal positivity and Bogomolny lower bound on `mechOscillonAsymptoticEnergy`: for
`0 ≤ mSq`, `E_asymp ≥ (1 / 2) * √(mSq / 3) * |C_b| ≥ 0`. -/
theorem mechOscillonAsymptoticEnergy_ge_Cb {mSq : ℝ} (hm : 0 ≤ mSq) (a b adot bdot : ℝ) :
    (1 / 2 : ℝ) * Real.sqrt (mSq / 3) * |mechOscillonAsymptoticCb a b bdot| ≤
      mechOscillonAsymptoticEnergy mSq a b adot bdot := by
  rw [mechOscillonAsymptoticEnergy_def, mechOscillonAsymptoticCb_def, abs_mul,
    abs_of_pos (Real.exp_pos (2 * a + b))]
  have hquad : 3 * Real.sqrt (mSq / 3) * |bdot| ≤ adot ^ 2 + adot * bdot + bdot ^ 2 + mSq := by
    nlinarith [sq_nonneg (adot + bdot / 2), sq_nonneg (|bdot| / 2 - Real.sqrt (mSq / 3)),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ mSq / 3), sq_abs bdot]
  nlinarith [Real.exp_pos (2 * a + b)]

/-- Exact asymptotic ray trajectory `a(t) = a₀ - √(mSq / 3) * t` for `N = 2` decay. -/
def mechOscillonAsymptoticRayA (mSq a₀ t : ℝ) : ℝ := a₀ - Real.sqrt (mSq / 3) * t

/-- Definitional unfolding lemma for `mechOscillonAsymptoticRayA`. -/
theorem mechOscillonAsymptoticRayA_def (mSq a₀ t : ℝ) :
    mechOscillonAsymptoticRayA mSq a₀ t = a₀ - Real.sqrt (mSq / 3) * t := rfl

/-- Exact asymptotic ray trajectory `b(t) = b₀ + 2 * √(mSq / 3) * t` for `N = 2` decay. -/
def mechOscillonAsymptoticRayB (mSq b₀ t : ℝ) : ℝ := b₀ + 2 * Real.sqrt (mSq / 3) * t

/-- Definitional unfolding lemma for `mechOscillonAsymptoticRayB`. -/
theorem mechOscillonAsymptoticRayB_def (mSq b₀ t : ℝ) :
    mechOscillonAsymptoticRayB mSq b₀ t = b₀ + 2 * Real.sqrt (mSq / 3) * t := rfl

/-- **Exact asymptotic ray theorem**: for `0 ≤ mSq` and any initial offsets `(a₀, b₀)`,
`a(t) = a₀ - √(mSq / 3) * t` and `b(t) = b₀ + 2 * √(mSq / 3) * t` solve
`MechOscillonAsymptoticODE`, preserve `b(t) + 2 * a(t) = b₀ + 2 * a₀` identically, and satisfy
`a(t) / t → -√(mSq / 3)` and `b(t) / t → 2 * √(mSq / 3)` as `t → +∞`. -/
theorem mechOscillonAsymptoticRay_solves_and_tendsto {mSq : ℝ} (hm : 0 ≤ mSq) (a₀ b₀ : ℝ) :
    let γ := Real.sqrt (mSq / 3)
    MechOscillonAsymptoticODE mSq
      (mechOscillonAsymptoticRayA mSq a₀) (mechOscillonAsymptoticRayB mSq b₀) ∧
    (∀ t : ℝ, mechOscillonAsymptoticRayB mSq b₀ t + 2 * mechOscillonAsymptoticRayA mSq a₀ t =
      b₀ + 2 * a₀) ∧
    Tendsto (fun t : ℝ ↦ mechOscillonAsymptoticRayA mSq a₀ t / t) atTop (𝓝 (-γ)) ∧
    Tendsto (fun t : ℝ ↦ mechOscillonAsymptoticRayB mSq b₀ t / t) atTop (𝓝 (2 * γ)) := by
  intro γ; have hγ2 : γ ^ 2 = mSq / 3 := Real.sq_sqrt (by positivity)
  have ha : ∀ t : ℝ, HasDerivAt (mechOscillonAsymptoticRayA mSq a₀) (-γ) t := fun t ↦ by
    rw [funext (mechOscillonAsymptoticRayA_def mSq a₀)]
    exact ((hasDerivAt_const t a₀).sub ((hasDerivAt_id t).const_mul γ)).congr_deriv (by ring)
  have hb : ∀ t : ℝ, HasDerivAt (mechOscillonAsymptoticRayB mSq b₀) (2 * γ) t := fun t ↦ by
    rw [funext (mechOscillonAsymptoticRayB_def mSq b₀)]
    exact ((hasDerivAt_const t b₀).add ((hasDerivAt_id t).const_mul (2 * γ))).congr_deriv
      (by ring)
  have hlin_lim : ∀ c slope : ℝ, Tendsto (fun t : ℝ ↦ (c + slope * t) / t) atTop (𝓝 slope) :=
    fun c slope ↦ by
      have h0 := (tendsto_inv_atTop_zero.const_mul c).add_const slope
      rw [mul_zero, zero_add] at h0
      exact h0.congr' (by filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht; field_simp [ht])
  refine ⟨MechOscillonAsymptoticODE.of_hasDerivAt ha hb
      (fun t ↦ (hasDerivAt_const t (-γ)).congr_deriv (by linear_combination -3 * hγ2))
      (fun t ↦ (hasDerivAt_const t (2 * γ)).congr_deriv (by ring)),
    fun t ↦ by rw [mechOscillonAsymptoticRayA_def, mechOscillonAsymptoticRayB_def]; ring,
    (hlin_lim a₀ (-γ)).congr fun t ↦ by rw [mechOscillonAsymptoticRayA_def]; ring,
    hlin_lim b₀ (2 * γ)⟩

/-- Specialization of `√(V''(v) / 3)` to `phi4Potential` at `v = -1`: `√(4 / 3) = 2 / √3`. -/
theorem mechOscillonAsymptoticRate_phi4 :
    Real.sqrt (iteratedDeriv 2 phi4Potential (-1) / 3) = 2 / Real.sqrt 3 := by
  rw [iteratedDeriv_two_phi4Potential_neg_one, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t :=
  (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt t hf

private lemma hasDerivAt_cexp_linear (α β : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (α + β * (s : ℂ)))
      (β * Complex.exp (α + β * (t : ℂ))) t :=
  ((Complex.hasDerivAt_exp (α + β * (t : ℂ))).scomp t
    (((hasDerivAt_const t α).add
      ((hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul β)).congr_deriv
      (by ring : 0 + β * 1 = β))).congr_deriv (by simp [smul_eq_mul])

private lemma tendsto_div_atTop_of_abs_sub_le {f : ℝ → ℝ} {slope M : ℝ}
    (hbound : ∀ t : ℝ, |f t - slope * t| ≤ M) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 slope) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul |M|))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, show f t / t - slope = (f t - slope * t) / t by field_simp [ht.ne'],
    abs_div, abs_of_pos ht, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((hbound t).trans (le_abs_self M)) (inv_nonneg.mpr ht.le)

/-- **General-orbit late-time decay theorem for `MechOscillonAsymptoticODE`**:
for `0 < mSq`, let `γ = √(mSq / 3)`. Every solution `(a, b)` of `MechOscillonAsymptoticODE`
with expanding initial width `0 < deriv b 0` satisfies:
1. `b(t) - 2 * γ * t`, `a(t) + γ * t`, and `b(t) + 2 * a(t)` are globally bounded on `ℝ`,
2. `a(t) / t → -√(mSq / 3)` and `b(t) / t → 2 * √(mSq / 3)` as `t → +∞`,
3. `(b(t) + 2 * a(t)) / t → 0` as `t → +∞`,
4. `exp(a(t)) → 0` and `exp(b(t)) → +∞` as `t → +∞`. -/
theorem mechOscillonAsymptotic_general_tendsto {mSq : ℝ} (hm : 0 < mSq) {a b : ℝ → ℝ}
    (hode : MechOscillonAsymptoticODE mSq a b) (hb0 : 0 < deriv b 0) :
    let γ := Real.sqrt (mSq / 3)
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      |b t - 2 * γ * t| ≤ M ∧ |a t + γ * t| ≤ M ∧ |b t + 2 * a t| ≤ M) ∧
    Tendsto (fun t : ℝ ↦ a t / t) atTop (𝓝 (-γ)) ∧
    Tendsto (fun t : ℝ ↦ b t / t) atTop (𝓝 (2 * γ)) ∧
    Tendsto (fun t : ℝ ↦ (b t + 2 * a t) / t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ Real.exp (a t)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ Real.exp (b t)) atTop atTop := by
  intro γ; let m : ℝ := Real.sqrt mSq; have hm_pos : 0 < m := Real.sqrt_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hm_sq : m ^ 2 = mSq := Real.sq_sqrt hm.le
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u : ℝ → ℝ := fun t ↦ Real.exp (a t + b t / 2)
  let du : ℝ → ℝ := fun t ↦ (deriv a t + deriv b t / 2) * u t
  let φ : ℝ → ℝ := fun t ↦ (Real.sqrt 3 / 2) * b t
  let dφ : ℝ → ℝ := fun t ↦ (Real.sqrt 3 / 2) * deriv b t
  let eφ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (φ t : ℂ))
  let z : ℝ → ℂ := fun t ↦ (u t : ℂ) * eφ t
  let dz : ℝ → ℂ := fun t ↦ ((du t : ℂ) + Complex.I * (u t : ℂ) * (dφ t : ℂ)) * eφ t
  have hu : ∀ t : ℝ, HasDerivAt u (du t) t := fun t ↦
    ((hode t).1.add ((hode t).2.1.div_const 2)).exp.congr_deriv (by dsimp [u, du]; ring)
  have hdu : ∀ t : ℝ, HasDerivAt du (((3 / 4 : ℝ) * deriv b t ^ 2 - mSq) * u t) t := fun t ↦
    (((hode t).2.2.1.add ((hode t).2.2.2.div_const 2)).mul (hu t)).congr_deriv
      (by dsimp [du]; ring)
  have hφ : ∀ t : ℝ, HasDerivAt φ (dφ t) t := fun t ↦ (hode t).2.1.const_mul (Real.sqrt 3 / 2)
  have hdφ : ∀ t : ℝ, HasDerivAt dφ (-2 * (deriv a t + deriv b t / 2) * dφ t) t := fun t ↦
    ((hode t).2.2.2.const_mul (Real.sqrt 3 / 2)).congr_deriv (by dsimp [dφ]; ring)
  have heφ : ∀ t : ℝ, HasDerivAt eφ (Complex.I * (dφ t : ℂ) * eφ t) t := fun t ↦
    ((Complex.hasDerivAt_exp (Complex.I * (φ t : ℂ))).scomp t
      ((hasDerivAt_ofReal_comp (hφ t)).const_mul Complex.I)).congr_deriv
      (by simp [eφ, smul_eq_mul, mul_comm, mul_left_comm])
  have hz : ∀ t : ℝ, HasDerivAt z (dz t) t := fun t ↦
    ((hasDerivAt_ofReal_comp (hu t)).mul (heφ t)).congr_deriv (by dsimp [z, dz]; ring)
  have hdz : ∀ t : ℝ, HasDerivAt dz (-(mSq : ℂ) * z t) t := fun t ↦ by
    have hW := (hasDerivAt_ofReal_comp (hdu t)).add
      (((hasDerivAt_ofReal_comp (hu t)).const_mul Complex.I).mul (hasDerivAt_ofReal_comp (hdφ t)))
    refine (hW.mul (heφ t)).congr_deriv ?_
    have hdφ_sq : (dφ t : ℂ) ^ 2 = (3 / 4 : ℂ) * ((deriv b t : ℝ) : ℂ) ^ 2 := by
      have hr : dφ t ^ 2 = (3 / 4 : ℝ) * deriv b t ^ 2 := by
        dsimp [dφ]; linear_combination (1 / 4 : ℝ) * deriv b t ^ 2 * hsqrt3_sq
      have hrC := congrArg Complex.ofReal hr; push_cast at hrC; exact hrC
    have hdu_def :
        (du t : ℂ) = (((deriv a t : ℝ) : ℂ) + ((deriv b t : ℝ) : ℂ) / 2) * (u t : ℂ) := by
      dsimp [du]; push_cast; ring
    dsimp [z]; push_cast; rw [hdu_def]
    linear_combination -(u t : ℂ) * eφ t * hdφ_sq +
      (u t : ℂ) * (dφ t : ℂ) ^ 2 * eφ t * Complex.I_sq
  let A_plus : ℂ := (1 / 2 : ℂ) * (z 0 - Complex.I * (dz 0 / (m : ℂ)))
  let A_minus : ℂ := (1 / 2 : ℂ) * (z 0 + Complex.I * (dz 0 / (m : ℂ)))
  have hz_sol : ∀ t : ℝ, z t = A_plus * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) +
      A_minus * Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) := by
    have hwron : ∀ (μ : ℂ), μ ^ 2 = -(mSq : ℂ) → ∀ t : ℝ,
        dz t + μ * z t = (dz 0 + μ * z 0) * Complex.exp (μ * (t : ℂ)) := fun μ hμ t ↦ by
      let f : ℝ → ℂ := fun s ↦ (dz s + μ * z s) * Complex.exp (0 + (-μ) * (s : ℂ))
      have hf : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
        have hdz_add : HasDerivAt (fun τ ↦ dz τ + μ * z τ) _ s := (hdz s).add ((hz s).const_mul μ)
        exact (hdz_add.mul (hasDerivAt_cexp_linear 0 (-μ) s)).congr_deriv
          (by linear_combination -z s * Complex.exp (0 + (-μ) * (s : ℂ)) * hμ)
      have hc := is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
        (fun s ↦ (hf s).deriv) t 0
      dsimp [f] at hc; simp only [mul_zero, zero_add, Complex.exp_zero, mul_one] at hc
      have hinv : Complex.exp ((-μ) * (t : ℂ)) * Complex.exp (μ * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, show (-μ) * (t : ℂ) + μ * (t : ℂ) = 0 by ring, Complex.exp_zero]
      linear_combination Complex.exp (μ * (t : ℂ)) * hc - (dz t + μ * z t) * hinv
    have hmC : (m : ℂ) ^ 2 = (mSq : ℂ) := by exact_mod_cast hm_sq
    intro t; have hIm : (Complex.I * (m : ℂ)) ^ 2 = -(mSq : ℂ) := by
      linear_combination (m : ℂ) ^ 2 * Complex.I_sq - hmC
    have he1 := hwron (Complex.I * m) hIm t
    have he2 := hwron (-Complex.I * m) (by linear_combination hIm) t
    have hAp_m : (m : ℂ) * A_plus = (1 / 2 : ℂ) * ((m : ℂ) * z 0 - Complex.I * dz 0) := by
      dsimp only [A_plus]; field_simp [hm_ne]
    have hAm_m : (m : ℂ) * A_minus = (1 / 2 : ℂ) * ((m : ℂ) * z 0 + Complex.I * dz 0) := by
      dsimp only [A_minus]; field_simp [hm_ne]
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hm_ne) ?_
    linear_combination he1 - he2 -
      2 * Complex.I * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) * hAp_m -
      2 * Complex.I * Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * hAm_m +
      (dz 0 * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) -
        dz 0 * Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ))) * Complex.I_sq
  have hnorm_eφ : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun _ ↦ by simp
  have hA_diff : ‖A_minus‖ < ‖A_plus‖ := by
    let pC : ℂ := ((u 0 + u 0 * dφ 0 / m : ℝ) : ℂ) - Complex.I * ((du 0 / m : ℝ) : ℂ)
    let mC : ℂ := ((u 0 - u 0 * dφ 0 / m : ℝ) : ℂ) + Complex.I * ((du 0 / m : ℝ) : ℂ)
    have hAp : A_plus = ((1 / 2 : ℝ) : ℂ) * pC * eφ 0 := by
      dsimp [A_plus, pC, z, dz]; push_cast; field_simp [hm_ne]
      linear_combination -(u 0 : ℂ) * (dφ 0 : ℂ) * eφ 0 * Complex.I_sq
    have hAm : A_minus = ((1 / 2 : ℝ) : ℂ) * mC * eφ 0 := by
      dsimp [A_minus, mC, z, dz]; push_cast; field_simp [hm_ne]
      linear_combination (u 0 : ℂ) * (dφ 0 : ℂ) * eφ 0 * Complex.I_sq
    have hh : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
    have hnm : ‖A_minus‖ = (1 / 2 : ℝ) * ‖mC‖ := by
      rw [hAm, norm_mul, hnorm_eφ (φ 0), mul_one, norm_mul, hh]
    have hnp : ‖A_plus‖ = (1 / 2 : ℝ) * ‖pC‖ := by
      rw [hAp, norm_mul, hnorm_eφ (φ 0), mul_one, norm_mul, hh]
    have hsq_lt : ‖A_minus‖ ^ 2 < ‖A_plus‖ ^ 2 := by
      rw [hnm, hnp, mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [pC, mC, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add]
      nlinarith [mul_pos (Real.exp_pos (a 0 + b 0 / 2)) (div_pos (mul_pos
        (Real.exp_pos (a 0 + b 0 / 2)) (mul_pos (div_pos hsqrt3_pos two_pos) hb0)) hm_pos)]
    nlinarith [norm_nonneg A_minus, norm_nonneg A_plus]
  have hAp_pos : 0 < ‖A_plus‖ := lt_of_le_of_lt (norm_nonneg A_minus) hA_diff
  have hAp_ne : A_plus ≠ 0 := norm_ne_zero_iff.mp hAp_pos.ne'
  let q : ℂ := A_minus / A_plus
  have hq_lt : ‖q‖ < 1 := by dsimp [q]; rw [norm_div]; exact (div_lt_one hAp_pos).mpr hA_diff
  let w : ℝ → ℂ := fun t ↦ 1 + q * Complex.exp (0 + (-2 * Complex.I * (m : ℂ)) * (t : ℂ))
  have hw_norm_term : ∀ t : ℝ,
      ‖q * Complex.exp (0 + (-2 * Complex.I * (m : ℂ)) * (t : ℂ))‖ = ‖q‖ := fun t ↦ by
    rw [norm_mul, show Complex.exp (0 + (-2 * Complex.I * (m : ℂ)) * (t : ℂ)) =
        Complex.exp (Complex.I * ((-2 * m * t : ℝ) : ℂ)) by congr 1; push_cast; ring,
      hnorm_eφ (-2 * m * t), mul_one]
  have hw_slit : ∀ t : ℝ, w t ∈ Complex.slitPlane := fun t ↦ by
    rw [Complex.slitPlane_eq_union]; refine Or.inl ?_
    have habs := (Complex.abs_re_le_norm _).trans_eq (hw_norm_term t)
    have hre : (w t).re = 1 + (q * Complex.exp (0 + (-2 * Complex.I * (m : ℂ)) * (t : ℂ))).re :=
      by simp [w]
    dsimp; linarith [(abs_le.mp habs).1]
  have hw_deriv : ∀ t : ℝ, HasDerivAt w _ t := fun t ↦
    ((hasDerivAt_cexp_linear 0 (-2 * Complex.I * (m : ℂ)) t).const_mul q).const_add 1
  let Θ : ℝ → ℂ := fun t ↦ ((a t + b t / 2 : ℝ) : ℂ) + Complex.I * (φ t : ℂ)
  let Ψ : ℝ → ℂ := fun t ↦ Complex.log A_plus + Complex.I * (m : ℂ) * (t : ℂ) + Complex.log (w t)
  have hexp_Θ : ∀ t : ℝ, Complex.exp (Θ t) = z t := fun t ↦ by
    dsimp [Θ, z, u, eφ]; rw [Complex.exp_add, ← Complex.ofReal_exp]
  have hexp_Ψ : ∀ t : ℝ, Complex.exp (Ψ t) = z t := fun t ↦ by
    dsimp [Ψ]; rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hAp_ne,
      Complex.exp_log (Complex.slitPlane_ne_zero (hw_slit t)), hz_sol t]
    dsimp [w, q]; rw [mul_add, mul_one, zero_add]
    have hexp_split : Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
        (A_minus / A_plus * Complex.exp ((-2 * Complex.I * (m : ℂ)) * (t : ℂ))) =
        A_minus / A_plus * Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) := by
      rw [show Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
            (A_minus / A_plus * Complex.exp ((-2 * Complex.I * (m : ℂ)) * (t : ℂ))) =
          A_minus / A_plus * (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
            Complex.exp ((-2 * Complex.I * (m : ℂ)) * (t : ℂ))) by ring, ← Complex.exp_add]
      congr 2; ring
    rw [mul_assoc A_plus, hexp_split, ← mul_assoc, mul_div_cancel₀ _ hAp_ne]
  have hΘ_sub_Ψ_const : ∀ t : ℝ, Θ t - Ψ t = Θ 0 - Ψ 0 := by
    have hexp_one : ∀ s : ℝ, Complex.exp (Θ s - Ψ s) = 1 := fun s ↦ by
      rw [Complex.exp_sub, hexp_Θ s, hexp_Ψ s, div_self (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.exp_ne_zero _))]
    have hdiff_zero : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Θ s - Ψ s) 0 t := fun t ↦ by
      have hsub := ((hasDerivAt_ofReal_comp ((hode t).1.add ((hode t).2.1.div_const 2))).add
        ((hasDerivAt_ofReal_comp (hφ t)).const_mul Complex.I)).sub
        (((hasDerivAt_const t (Complex.log A_plus)).add
          ((hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul (Complex.I * (m : ℂ)))).add
          ((Complex.hasDerivAt_log (hw_slit t)).scomp t (hw_deriv t)))
      have hexp_d1 := (Complex.hasDerivAt_exp (Θ t - Ψ t)).scomp t hsub
      have hexp_d0 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Θ s - Ψ s)) 0 t := by
        simp_rw [hexp_one]; exact hasDerivAt_const t 1
      have huq := hexp_d1.unique hexp_d0
      rw [hexp_one t, smul_eq_mul, mul_one] at huq
      exact huq ▸ hsub
    exact fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hdiff_zero s).differentiableAt)
      (fun s ↦ (hdiff_zero s).deriv) t 0
  have hγ_eq : m / Real.sqrt 3 = γ := by dsimp [m, γ]; rw [Real.sqrt_div hm.le]
  have hb_bound : ∀ t : ℝ, |b t - 2 * γ * t| ≤ |b 0| + 4 * Real.pi / Real.sqrt 3 := fun t ↦ by
    have him := congrArg Complex.im (hΘ_sub_Ψ_const t)
    simp only [Θ, φ, Ψ, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.log_im, mul_zero, one_mul,
      zero_add, add_zero] at him
    have hb_expr : b t - 2 * γ * t =
        b 0 + (2 / Real.sqrt 3) * (Complex.arg (w t) - Complex.arg (w 0)) := by
      rw [← hγ_eq]; field_simp [hsqrt3_pos.ne'] at him ⊢; linarith
    have harg : |Complex.arg (w t) - Complex.arg (w 0)| ≤ 2 * Real.pi := by
      linarith [abs_sub (Complex.arg (w t)) (Complex.arg (w 0)),
        Complex.abs_arg_le_pi (w t), Complex.abs_arg_le_pi (w 0)]
    have hmul_abs : |(2 / Real.sqrt 3) * (Complex.arg (w t) - Complex.arg (w 0))| =
        (2 / Real.sqrt 3) * |Complex.arg (w t) - Complex.arg (w 0)| := by
      rw [abs_mul, abs_of_pos (div_pos two_pos hsqrt3_pos)]
    have hmul_le : (2 / Real.sqrt 3) * |Complex.arg (w t) - Complex.arg (w 0)| ≤
        4 * Real.pi / Real.sqrt 3 := by
      rw [show 4 * Real.pi / Real.sqrt 3 = (2 / Real.sqrt 3) * (2 * Real.pi) by ring]
      exact mul_le_mul_of_nonneg_left harg (by positivity)
    rw [hb_expr]
    linarith [abs_add_le (b 0) ((2 / Real.sqrt 3) * (Complex.arg (w t) - Complex.arg (w 0)))]
  let L_max : ℝ := |Real.log (1 - ‖q‖)| + |Real.log (1 + ‖q‖)|
  have hw_log_bound : ∀ t : ℝ, |Real.log ‖w t‖| ≤ L_max := fun t ↦ by
    have habs := (Complex.abs_re_le_norm _).trans_eq (hw_norm_term t)
    have hlow : 1 - ‖q‖ ≤ ‖w t‖ := by
      have hre : (w t).re = 1 + (q * Complex.exp (0 + (-2 * Complex.I * (m : ℂ)) * (t : ℂ))).re :=
        by simp [w]
      linarith [Complex.re_le_norm (w t), (abs_le.mp habs).1]
    have hhigh : ‖w t‖ ≤ 1 + ‖q‖ :=
      (norm_add_le (1 : ℂ) _).trans_eq (by rw [norm_one, hw_norm_term t])
    have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq_lt
    have hlo := Real.log_le_log h1q_pos hlow
    have hhi := Real.log_le_log (lt_of_lt_of_le h1q_pos hlow) hhigh
    rw [abs_le]; dsimp [L_max]
    exact ⟨by linarith [neg_abs_le (Real.log (1 - ‖q‖)), abs_nonneg (Real.log (1 + ‖q‖))],
      by linarith [le_abs_self (Real.log (1 + ‖q‖)), abs_nonneg (Real.log (1 - ‖q‖))]⟩
  have h2ab_bound : ∀ t : ℝ, |b t + 2 * a t| ≤ |b 0 + 2 * a 0| + 4 * L_max := fun t ↦ by
    have hre := congrArg Complex.re (hΘ_sub_Ψ_const t)
    simp only [Θ, Ψ, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.log_re, zero_mul, mul_zero,
      sub_zero, add_zero] at hre
    have hexpr : b t + 2 * a t = (b 0 + 2 * a 0) + 2 * (Real.log ‖w t‖ - Real.log ‖w 0‖) := by
      linarith
    have h2abs : |2 * (Real.log ‖w t‖ - Real.log ‖w 0‖)| =
        2 * |Real.log ‖w t‖ - Real.log ‖w 0‖| := by rw [abs_mul, abs_of_pos two_pos]
    rw [hexpr]; linarith [abs_add_le (b 0 + 2 * a 0) (2 * (Real.log ‖w t‖ - Real.log ‖w 0‖)),
      abs_sub (Real.log ‖w t‖) (Real.log ‖w 0‖), hw_log_bound t, hw_log_bound 0]
  let M : ℝ := (|b 0| + 4 * Real.pi / Real.sqrt 3) + (|b 0 + 2 * a 0| + 4 * L_max)
  have hM_nonneg : 0 ≤ M := by dsimp [M, L_max]; positivity
  have hall_bounds : ∀ t : ℝ,
      |b t - 2 * γ * t| ≤ M ∧ |a t + γ * t| ≤ M ∧ |b t + 2 * a t| ≤ M := fun t ↦ by
    have h1 := hb_bound t; have h2 := h2ab_bound t
    have hMb : 0 ≤ |b 0| + 4 * Real.pi / Real.sqrt 3 := by positivity
    have hMu : 0 ≤ |b 0 + 2 * a 0| + 4 * L_max := by dsimp [L_max]; positivity
    have ha_b : |a t + γ * t| ≤ M := by
      rw [show a t + γ * t = (1 / 2 : ℝ) * ((b t + 2 * a t) - (b t - 2 * γ * t)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      dsimp [M]; linarith [abs_sub (b t + 2 * a t) (b t - 2 * γ * t)]
    exact ⟨by dsimp [M]; linarith, ha_b, by dsimp [M]; linarith⟩
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos hm (by norm_num))
  have ha_atBot : Tendsto a atTop atBot :=
    tendsto_atBot_mono (f := fun t : ℝ ↦ M - γ * t)
      (fun t ↦ by linarith [(abs_le.mp (hall_bounds t).2.1).2])
      ((tendsto_atBot_add_const_left atTop M
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos))).congr
        fun _ ↦ by simp; ring)
  have hb_atTop : Tendsto b atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℝ ↦ 2 * γ * t - M)
      (fun t ↦ by linarith [(abs_le.mp (hall_bounds t).1).1])
      (tendsto_atTop_add_const_right atTop (-M)
        (Filter.tendsto_id.const_mul_atTop (mul_pos two_pos hγ_pos)))
  exact ⟨⟨M, hM_nonneg, hall_bounds⟩,
    tendsto_div_atTop_of_abs_sub_le (M := M) fun t ↦ by
      simpa [sub_neg_eq_add] using (hall_bounds t).2.1,
    tendsto_div_atTop_of_abs_sub_le (M := M) fun t ↦ (hall_bounds t).1,
    tendsto_div_atTop_of_abs_sub_le (M := M) fun t ↦ by simpa using (hall_bounds t).2.2,
    Real.tendsto_exp_atBot.comp ha_atBot, Real.tendsto_exp_atTop.comp hb_atTop⟩

end OscillonAsymptotics

/-! ### 2. Higher-`N` (`N ≥ 3`) Multi-Cluster Decompositions and Vacuum Decoupling -/

section MultiClusterDecoupling

private lemma sum_fin_add {M K : ℕ} (f : Fin (M + K) → ℝ) :
    (∑ a : Fin (M + K), f a) =
      (∑ a : Fin M, f ⟨a.1, by omega⟩) + (∑ b : Fin K, f ⟨M + b.1, by omega⟩) := by
  induction K with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [← Equiv.sum_comp (finCongr rfl : Fin M ≃ Fin (M + 0))]; rfl
  | succ k ih =>
      let e : Fin ((M + k) + 1) ≃ Fin (M + (k + 1)) := finCongr (Nat.add_assoc M k 1)
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc,
        ih (fun a ↦ f (e a.castSucc)), Fin.sum_univ_castSucc, add_assoc]; rfl

private lemma jointPhi_split_left {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (vL vR v_mid : ℝ) (φ : Fin (N_L + N_R - 1) → ℝ)
    (hφ_mid : φ ⟨N_L - 1, by omega⟩ = v_mid) (i : Fin (N_L + 1)) :
    jointPhi (N_L + N_R) vL vR φ ⟨i.1, by omega⟩ =
      jointPhi N_L vL v_mid (fun b : Fin (N_L - 1) ↦ φ ⟨b.1, by omega⟩) i := by
  rcases i with ⟨iv, isLt⟩
  by_cases hi0 : iv = 0
  · subst hi0; change jointPhi (N_L + N_R) vL vR φ 0 = jointPhi N_L vL v_mid _ 0
    rw [jointPhi_zero, jointPhi_zero]
  · by_cases hiL : iv < N_L
    · let bL : Fin (N_L - 1) := ⟨iv - 1, by omega⟩
      let b : Fin (N_L + N_R - 1) := ⟨iv - 1, by omega⟩
      rw [show (⟨iv, by omega⟩ : Fin (N_L + N_R + 1)) = ⟨b.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [b]; omega),
        show (⟨iv, isLt⟩ : Fin (N_L + 1)) = ⟨bL.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [bL]; omega), jointPhi_interior, jointPhi_interior]
    · let b_mid : Fin (N_L + N_R - 1) := ⟨N_L - 1, by omega⟩
      rw [show (⟨iv, by omega⟩ : Fin (N_L + N_R + 1)) = ⟨b_mid.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [b_mid]; omega),
        show (⟨iv, isLt⟩ : Fin (N_L + 1)) = ⟨N_L, Nat.lt_succ_self N_L⟩ from
          Fin.ext (by dsimp; omega),
        jointPhi_interior, jointPhi_last hL, hφ_mid]

private lemma jointPhi_split_right {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (vL vR v_mid : ℝ) (φ : Fin (N_L + N_R - 1) → ℝ)
    (hφ_mid : φ ⟨N_L - 1, by omega⟩ = v_mid) (i : Fin (N_R + 1)) :
    jointPhi (N_L + N_R) vL vR φ ⟨N_L + i.1, by omega⟩ =
      jointPhi N_R v_mid vR (fun b : Fin (N_R - 1) ↦ φ ⟨N_L + b.1, by omega⟩) i := by
  rcases i with ⟨iv, isLt⟩
  by_cases hi0 : iv = 0
  · subst hi0; let b_mid : Fin (N_L + N_R - 1) := ⟨N_L - 1, by omega⟩
    rw [show (⟨N_L + 0, by omega⟩ : Fin (N_L + N_R + 1)) = ⟨b_mid.1 + 1, by omega⟩ from
        Fin.ext (by dsimp [b_mid]; omega),
      show (⟨0, isLt⟩ : Fin (N_R + 1)) = 0 from rfl, jointPhi_interior, jointPhi_zero, hφ_mid]
  · by_cases hiR : iv < N_R
    · let bR : Fin (N_R - 1) := ⟨iv - 1, by omega⟩
      let b : Fin (N_L + N_R - 1) := ⟨N_L + (iv - 1), by omega⟩
      rw [show (⟨N_L + iv, by omega⟩ : Fin (N_L + N_R + 1)) = ⟨b.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [b]; omega),
        show (⟨iv, isLt⟩ : Fin (N_R + 1)) = ⟨bR.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [bR]; omega), jointPhi_interior, jointPhi_interior]
    · rw [show (⟨N_L + iv, by omega⟩ : Fin (N_L + N_R + 1)) =
          ⟨N_L + N_R, Nat.lt_succ_self (N_L + N_R)⟩ from Fin.ext (by dsimp; omega),
        show (⟨iv, isLt⟩ : Fin (N_R + 1)) = ⟨N_R, Nat.lt_succ_self N_R⟩ from
          Fin.ext (by dsimp; omega),
        jointPhi_last (by omega : 1 ≤ N_L + N_R), jointPhi_last hR]

private lemma jointPhiDot_split_left {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (phidot : Fin (N_L + N_R - 1) → ℝ)
    (hpd_mid : phidot ⟨N_L - 1, by omega⟩ = 0) (i : Fin (N_L + 1)) :
    jointPhiDot (N_L + N_R) phidot ⟨i.1, by omega⟩ =
      jointPhiDot N_L (fun b : Fin (N_L - 1) ↦ phidot ⟨b.1, by omega⟩) i := by
  rw [jointPhiDot_def, jointPhiDot_def]; exact jointPhi_split_left hL hR 0 0 0 phidot hpd_mid i

private lemma jointPhiDot_split_right {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (phidot : Fin (N_L + N_R - 1) → ℝ)
    (hpd_mid : phidot ⟨N_L - 1, by omega⟩ = 0) (i : Fin (N_R + 1)) :
    jointPhiDot (N_L + N_R) phidot ⟨N_L + i.1, by omega⟩ =
      jointPhiDot N_R (fun b : Fin (N_R - 1) ↦ phidot ⟨N_L + b.1, by omega⟩) i := by
  rw [jointPhiDot_def, jointPhiDot_def]; exact jointPhi_split_right hL hR 0 0 0 phidot hpd_mid i

private lemma mechComponents_joint_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ)
    (x xdot : Fin (N_L + N_R + 1) → ℝ) (φ phidot : Fin (N_L + N_R - 1) → ℝ)
    (hφ_mid : φ ⟨N_L - 1, by omega⟩ = v_mid) (hpd_mid : phidot ⟨N_L - 1, by omega⟩ = 0) :
    let xL : Fin (N_L + 1) → ℝ := fun i ↦ x ⟨i.1, by omega⟩
    let xdotL : Fin (N_L + 1) → ℝ := fun i ↦ xdot ⟨i.1, by omega⟩
    let φL : Fin (N_L - 1) → ℝ := fun b ↦ φ ⟨b.1, by omega⟩
    let pdL : Fin (N_L - 1) → ℝ := fun b ↦ phidot ⟨b.1, by omega⟩
    let xR : Fin (N_R + 1) → ℝ := fun i ↦ x ⟨N_L + i.1, by omega⟩
    let xdotR : Fin (N_R + 1) → ℝ := fun i ↦ xdot ⟨N_L + i.1, by omega⟩
    let φR : Fin (N_R - 1) → ℝ := fun b ↦ φ ⟨N_L + b.1, by omega⟩
    let pdR : Fin (N_R - 1) → ℝ := fun b ↦ phidot ⟨N_L + b.1, by omega⟩
    mechKineticEnergy vL vR x xdot φ phidot =
        mechKineticEnergy vL v_mid xL xdotL φL pdL + mechKineticEnergy v_mid vR xR xdotR φR pdR ∧
      mechGradientEnergy vL vR x φ =
        mechGradientEnergy vL v_mid xL φL + mechGradientEnergy v_mid vR xR φR ∧
      mechPotentialEnergy V Vcal vL vR x φ =
        mechPotentialEnergy V Vcal vL v_mid xL φL + mechPotentialEnergy V Vcal v_mid vR xR φR ∧
      mechMomentum vL vR x xdot φ phidot =
        mechMomentum vL v_mid xL xdotL φL pdL + mechMomentum v_mid vR xR xdotR φR pdR := by
  intro xL xdotL φL pdL xR xdotR φR pdR
  have hcL : ∀ a : Fin N_L, (⟨a.1, by omega⟩ : Fin (N_L + N_R)).castSucc =
      ⟨a.castSucc.1, by omega⟩ := fun _ ↦ rfl
  have hsL : ∀ a : Fin N_L, (⟨a.1, by omega⟩ : Fin (N_L + N_R)).succ =
      ⟨a.succ.1, by omega⟩ := fun _ ↦ rfl
  have hcR : ∀ b : Fin N_R, (⟨N_L + b.1, by omega⟩ : Fin (N_L + N_R)).castSucc =
      ⟨N_L + b.castSucc.1, by omega⟩ := fun _ ↦ rfl
  have hsR : ∀ b : Fin N_R, (⟨N_L + b.1, by omega⟩ : Fin (N_L + N_R)).succ =
      ⟨N_L + b.succ.1, by omega⟩ := fun _ ↦ Fin.ext (by simp; omega)
  have hwL : ∀ a : Fin N_L, segWidth x ⟨a.1, by omega⟩ = segWidth xL a := fun _ ↦ rfl
  have hwR : ∀ b : Fin N_R, segWidth x ⟨N_L + b.1, by omega⟩ = segWidth xR b := fun b ↦ by
    rw [segWidth_def, segWidth_def, hsR b, hcR b]
  have hjL : ∀ a : Fin N_L, segJump vL vR φ ⟨a.1, by omega⟩ = segJump vL v_mid φL a := fun a ↦ by
    rw [segJump_def, segJump_def, hcL a, hsL a,
      jointPhi_split_left hL hR vL vR v_mid φ hφ_mid a.succ,
      jointPhi_split_left hL hR vL vR v_mid φ hφ_mid a.castSucc]
  have hjR : ∀ b : Fin N_R, segJump vL vR φ ⟨N_L + b.1, by omega⟩ = segJump v_mid vR φR b :=
    fun b ↦ by rw [segJump_def, segJump_def, hcR b, hsR b,
      jointPhi_split_right hL hR vL vR v_mid φ hφ_mid b.succ,
      jointPhi_split_right hL hR vL vR v_mid φ hφ_mid b.castSucc]
  have hkL : ∀ a : Fin N_L, segSlope vL vR x φ ⟨a.1, by omega⟩ = segSlope vL v_mid xL φL a :=
    fun a ↦ by rw [segSlope_def, segSlope_def, hjL a, hwL a]
  have hkR : ∀ b : Fin N_R,
      segSlope vL vR x φ ⟨N_L + b.1, by omega⟩ = segSlope v_mid vR xR φR b :=
    fun b ↦ by rw [segSlope_def, segSlope_def, hjR b, hwR b]
  have hAL : ∀ a : Fin N_L, segVelTraceA vL vR x xdot φ phidot ⟨a.1, by omega⟩ =
      segVelTraceA vL v_mid xL xdotL φL pdL a := fun a ↦ by
    rw [segVelTraceA_def, segVelTraceA_def, hkL a, hsL a,
      jointPhiDot_split_left hL hR phidot hpd_mid a.succ]
  have hBL : ∀ a : Fin N_L, segVelTraceB vL vR x xdot φ phidot ⟨a.1, by omega⟩ =
      segVelTraceB vL v_mid xL xdotL φL pdL a := fun a ↦ by
    rw [segVelTraceB_def, segVelTraceB_def, hkL a, hcL a,
      jointPhiDot_split_left hL hR phidot hpd_mid a.castSucc]
  have hAR : ∀ b : Fin N_R, segVelTraceA vL vR x xdot φ phidot ⟨N_L + b.1, by omega⟩ =
      segVelTraceA v_mid vR xR xdotR φR pdR b := fun b ↦ by
    rw [segVelTraceA_def, segVelTraceA_def, hkR b, hsR b,
      jointPhiDot_split_right hL hR phidot hpd_mid b.succ]
  have hBR : ∀ b : Fin N_R, segVelTraceB vL vR x xdot φ phidot ⟨N_L + b.1, by omega⟩ =
      segVelTraceB v_mid vR xR xdotR φR pdR b := fun b ↦ by
    rw [segVelTraceB_def, segVelTraceB_def, hkR b, hcR b,
      jointPhiDot_split_right hL hR phidot hpd_mid b.castSucc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mechKineticEnergy_eq_traceForm, mechKineticEnergy_eq_traceForm,
      mechKineticEnergy_eq_traceForm, sum_fin_add]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ by rw [hwL, hAL, hBL])
      (Finset.sum_congr rfl fun b _ ↦ by rw [hwR, hAR, hBR])
  · rw [mechGradientEnergy_def, mechGradientEnergy_def, mechGradientEnergy_def, sum_fin_add,
      mul_add]
    exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun a _ ↦ by rw [hkL, hwL]))
      (congrArg _ (Finset.sum_congr rfl fun b _ ↦ by rw [hkR, hwR]))
  · rw [mechPotentialEnergy_def, mechPotentialEnergy_def, mechPotentialEnergy_def, sum_fin_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ ↦ by
        rw [hwL, hcL, hsL, jointPhi_split_left hL hR vL vR v_mid φ hφ_mid a.castSucc,
          jointPhi_split_left hL hR vL vR v_mid φ hφ_mid a.succ])
      (Finset.sum_congr rfl fun b _ ↦ by
        rw [hwR, hcR, hsR, jointPhi_split_right hL hR vL vR v_mid φ hφ_mid b.castSucc,
          jointPhi_split_right hL hR vL vR v_mid φ hφ_mid b.succ])
  · rw [mechMomentum_def, mechMomentum_def, mechMomentum_def, sum_fin_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ ↦ by
        rw [mechSegMomentum_def, mechSegMomentum_def, segAvgVel_def, segAvgVel_def,
          hjL, hAL, hBL])
      (Finset.sum_congr rfl fun b _ ↦ by
        rw [mechSegMomentum_def, mechSegMomentum_def, segAvgVel_def, segAvgVel_def,
          hjR, hAR, hBR])

/-- **Interior-joint additive splitting of `mechLagrangian`**: whenever an `(N_L + N_R)`-segment
configuration (`1 ≤ N_L`, `1 ≤ N_R`) has interior joint `N_L` pinned at `v_mid` with zero field
velocity, `mechLagrangian` splits into the sum of the `N_L`-segment left subsystem `(vL → v_mid)`
and the `N_R`-segment right subsystem `(v_mid → vR)`. -/
theorem mechLagrangian_joint_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ)
    (x xdot : Fin (N_L + N_R + 1) → ℝ) (φ phidot : Fin (N_L + N_R - 1) → ℝ)
    (hφ_mid : φ ⟨N_L - 1, by omega⟩ = v_mid) (hpd_mid : phidot ⟨N_L - 1, by omega⟩ = 0) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      mechLagrangian V Vcal vL v_mid (fun i : Fin (N_L + 1) ↦ x ⟨i.1, by omega⟩)
        (fun i ↦ xdot ⟨i.1, by omega⟩) (fun b ↦ φ ⟨b.1, by omega⟩)
        (fun b ↦ phidot ⟨b.1, by omega⟩) +
      mechLagrangian V Vcal v_mid vR (fun i : Fin (N_R + 1) ↦ x ⟨N_L + i.1, by omega⟩)
        (fun i ↦ xdot ⟨N_L + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + b.1, by omega⟩)
        (fun b ↦ phidot ⟨N_L + b.1, by omega⟩) := by
  obtain ⟨hK, hG, hP, _⟩ :=
    mechComponents_joint_split hL hR V Vcal vL vR v_mid x xdot φ phidot hφ_mid hpd_mid
  rw [mechLagrangian_def, mechLagrangian_def, mechLagrangian_def, hK, hG, hP]; ring

/-- **Interior-joint additive splitting of `mechEnergy` and `mechMomentum`**. -/
theorem mechEnergy_momentum_joint_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ)
    (x xdot : Fin (N_L + N_R + 1) → ℝ) (φ phidot : Fin (N_L + N_R - 1) → ℝ)
    (hφ_mid : φ ⟨N_L - 1, by omega⟩ = v_mid) (hpd_mid : phidot ⟨N_L - 1, by omega⟩ = 0) :
    mechEnergy V Vcal vL vR x xdot φ phidot =
      mechEnergy V Vcal vL v_mid (fun i : Fin (N_L + 1) ↦ x ⟨i.1, by omega⟩)
        (fun i ↦ xdot ⟨i.1, by omega⟩) (fun b ↦ φ ⟨b.1, by omega⟩)
        (fun b ↦ phidot ⟨b.1, by omega⟩) +
      mechEnergy V Vcal v_mid vR (fun i : Fin (N_R + 1) ↦ x ⟨N_L + i.1, by omega⟩)
        (fun i ↦ xdot ⟨N_L + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + b.1, by omega⟩)
        (fun b ↦ phidot ⟨N_L + b.1, by omega⟩) ∧
    mechMomentum vL vR x xdot φ phidot =
      mechMomentum vL v_mid (fun i : Fin (N_L + 1) ↦ x ⟨i.1, by omega⟩)
        (fun i ↦ xdot ⟨i.1, by omega⟩) (fun b ↦ φ ⟨b.1, by omega⟩)
        (fun b ↦ phidot ⟨b.1, by omega⟩) +
      mechMomentum v_mid vR (fun i : Fin (N_R + 1) ↦ x ⟨N_L + i.1, by omega⟩)
        (fun i ↦ xdot ⟨N_L + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + b.1, by omega⟩)
        (fun b ↦ phidot ⟨N_L + b.1, by omega⟩) := by
  obtain ⟨hK, hG, hP, hM⟩ :=
    mechComponents_joint_split hL hR V Vcal vL vR v_mid x xdot φ phidot hφ_mid hpd_mid
  exact ⟨by rw [mechEnergy_def, mechEnergy_def, mechEnergy_def, hK, hG, hP]; ring, hM⟩

private lemma mechEnergy_momentum_N1_vacuum_zero (V Vcal : ℝ → ℝ) {v₀ : ℝ} (hv₀ : V v₀ = 0)
    (x xdot : Fin 2 → ℝ) (φ phidot : Fin 0 → ℝ) :
    mechEnergy V Vcal v₀ v₀ x xdot φ phidot = 0 ∧ mechMomentum v₀ v₀ x xdot φ phidot = 0 := by
  obtain ⟨hK, hG, hP, hM⟩ :=
    mechLagrangian_vacuum_segment_zero (N := 1) V Vcal v₀ v₀ x xdot φ phidot 0
      (jointPhi_zero 1 v₀ v₀ φ) (jointPhi_last le_rfl v₀ v₀ φ)
      (jointPhiDot_zero 1 phidot) (jointPhiDot_last le_rfl phidot) hv₀
  refine ⟨?_, by rw [mechMomentum_def, Fin.sum_univ_one, hM]⟩
  rw [mechEnergy_def, mechKineticEnergy_def, mechGradientEnergy_def, mechPotentialEnergy_def,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]; linarith

/-- **Multi-cluster vacuum-segment splitting of `mechLagrangian`**: in `(N_L + 1 + N_R)` segments
(`1 ≤ N_L`, `1 ≤ N_R`), when the connecting middle segment `[x_{N_L}, x_{N_L + 1}]` lies at a
vacuum `v_mid` (`V v_mid = 0`) with zero joint field velocities, `mechLagrangian` splits into
the position-disjoint `N_L`-segment left cluster `(vL → v_mid)` on `x_0 .. x_{N_L}` plus the
`N_R`-segment right cluster `(v_mid → vR)` on `x_{N_L + 1} .. x_{N_L + 1 + N_R}`. -/
theorem mechLagrangian_vacuum_cluster_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ) (hv_mid : V v_mid = 0)
    (x xdot : Fin (N_L + 1 + N_R + 1) → ℝ) (φ phidot : Fin (N_L + 1 + N_R - 1) → ℝ)
    (hφ_midL : φ ⟨N_L - 1, by omega⟩ = v_mid) (hφ_midR : φ ⟨N_L, by omega⟩ = v_mid)
    (hpd_midL : phidot ⟨N_L - 1, by omega⟩ = 0) (hpd_midR : phidot ⟨N_L, by omega⟩ = 0) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      mechLagrangian V Vcal vL v_mid (fun i : Fin (N_L + 1) ↦ x ⟨i.1, by omega⟩)
        (fun i ↦ xdot ⟨i.1, by omega⟩) (fun b ↦ φ ⟨b.1, by omega⟩)
        (fun b ↦ phidot ⟨b.1, by omega⟩) +
      mechLagrangian V Vcal v_mid vR (fun i : Fin (N_R + 1) ↦ x ⟨N_L + 1 + i.1, by omega⟩)
        (fun i ↦ xdot ⟨N_L + 1 + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + 1 + b.1, by omega⟩)
        (fun b ↦ phidot ⟨N_L + 1 + b.1, by omega⟩) := by
  rw [mechLagrangian_joint_split (N_L := N_L + 1) (N_R := N_R) (by omega) hR
      V Vcal vL vR v_mid x xdot φ phidot hφ_midR hpd_midR,
    mechLagrangian_eject_right hL V Vcal vL v_mid hv_mid
      (fun i : Fin ((N_L + 1) + 1) ↦ x ⟨i.1, by omega⟩) (fun i ↦ xdot ⟨i.1, by omega⟩)
      (fun b ↦ φ ⟨b.1, by omega⟩) (fun b ↦ phidot ⟨b.1, by omega⟩) hφ_midL hpd_midL]; rfl

/-- **Multi-cluster vacuum-segment splitting of `mechEnergy`** across a vacuum segment
`[x_{N_L}, x_{N_L + 1}]`. -/
theorem mechEnergy_vacuum_cluster_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ) (hv_mid : V v_mid = 0)
    (x xdot : Fin (N_L + 1 + N_R + 1) → ℝ) (φ phidot : Fin (N_L + 1 + N_R - 1) → ℝ)
    (hφ_midL : φ ⟨N_L - 1, by omega⟩ = v_mid) (hφ_midR : φ ⟨N_L, by omega⟩ = v_mid)
    (hpd_midL : phidot ⟨N_L - 1, by omega⟩ = 0) (hpd_midR : phidot ⟨N_L, by omega⟩ = 0) :
    mechEnergy V Vcal vL vR x xdot φ phidot =
      mechEnergy V Vcal vL v_mid (fun i : Fin (N_L + 1) ↦ x ⟨i.1, by omega⟩)
        (fun i ↦ xdot ⟨i.1, by omega⟩) (fun b ↦ φ ⟨b.1, by omega⟩)
        (fun b ↦ phidot ⟨b.1, by omega⟩) +
      mechEnergy V Vcal v_mid vR (fun i : Fin (N_R + 1) ↦ x ⟨N_L + 1 + i.1, by omega⟩)
        (fun i ↦ xdot ⟨N_L + 1 + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + 1 + b.1, by omega⟩)
        (fun b ↦ phidot ⟨N_L + 1 + b.1, by omega⟩) := by
  rw [(mechEnergy_momentum_joint_split (N_L := N_L + 1) (N_R := N_R) (by omega) hR
      V Vcal vL vR v_mid x xdot φ phidot hφ_midR hpd_midR).1,
    (mechEnergy_momentum_joint_split (N_L := N_L) (N_R := 1) hL le_rfl V Vcal vL v_mid v_mid
      (fun i : Fin (N_L + 1 + 1) ↦ x ⟨i.1, by omega⟩) (fun i ↦ xdot ⟨i.1, by omega⟩)
      (fun b ↦ φ ⟨b.1, by omega⟩) (fun b ↦ phidot ⟨b.1, by omega⟩) hφ_midL hpd_midL).1,
    (mechEnergy_momentum_N1_vacuum_zero V Vcal hv_mid (fun i ↦ x ⟨N_L + i.1, by omega⟩)
      (fun i ↦ xdot ⟨N_L + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + b.1, by omega⟩)
      (fun b ↦ phidot ⟨N_L + b.1, by omega⟩)).1, add_zero]

/-- **Multi-cluster vacuum-segment splitting of `mechMomentum`** across a vacuum segment
`[x_{N_L}, x_{N_L + 1}]`. -/
theorem mechMomentum_vacuum_cluster_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ) (hv_mid : V v_mid = 0)
    (x xdot : Fin (N_L + 1 + N_R + 1) → ℝ) (φ phidot : Fin (N_L + 1 + N_R - 1) → ℝ)
    (hφ_midL : φ ⟨N_L - 1, by omega⟩ = v_mid) (hφ_midR : φ ⟨N_L, by omega⟩ = v_mid)
    (hpd_midL : phidot ⟨N_L - 1, by omega⟩ = 0) (hpd_midR : phidot ⟨N_L, by omega⟩ = 0) :
    mechMomentum vL vR x xdot φ phidot =
      mechMomentum vL v_mid (fun i : Fin (N_L + 1) ↦ x ⟨i.1, by omega⟩)
        (fun i ↦ xdot ⟨i.1, by omega⟩) (fun b ↦ φ ⟨b.1, by omega⟩)
        (fun b ↦ phidot ⟨b.1, by omega⟩) +
      mechMomentum v_mid vR (fun i : Fin (N_R + 1) ↦ x ⟨N_L + 1 + i.1, by omega⟩)
        (fun i ↦ xdot ⟨N_L + 1 + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + 1 + b.1, by omega⟩)
        (fun b ↦ phidot ⟨N_L + 1 + b.1, by omega⟩) := by
  rw [(mechEnergy_momentum_joint_split (N_L := N_L + 1) (N_R := N_R) (by omega) hR
      V Vcal vL vR v_mid x xdot φ phidot hφ_midR hpd_midR).2,
    (mechEnergy_momentum_joint_split (N_L := N_L) (N_R := 1) hL le_rfl V Vcal vL v_mid v_mid
      (fun i : Fin (N_L + 1 + 1) ↦ x ⟨i.1, by omega⟩) (fun i ↦ xdot ⟨i.1, by omega⟩)
      (fun b ↦ φ ⟨b.1, by omega⟩) (fun b ↦ phidot ⟨b.1, by omega⟩) hφ_midL hpd_midL).2,
    (mechEnergy_momentum_N1_vacuum_zero V Vcal hv_mid (fun i ↦ x ⟨N_L + i.1, by omega⟩)
      (fun i ↦ xdot ⟨N_L + i.1, by omega⟩) (fun b ↦ φ ⟨N_L + b.1, by omega⟩)
      (fun b ↦ phidot ⟨N_L + b.1, by omega⟩)).2, add_zero]

private lemma update_prefix {M K : ℕ} (f : Fin M → ℝ) (i : Fin K) (hK : K ≤ M) (u : ℝ) :
    (fun j : Fin K ↦ Function.update f ⟨i.1, by omega⟩ u ⟨j.1, by omega⟩) =
      Function.update (fun j : Fin K ↦ f ⟨j.1, by omega⟩) i u := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj, show (⟨j.1, by omega⟩ : Fin M) ≠ ⟨i.1, by omega⟩ from
      fun h ↦ hj (Fin.ext ((@Fin.ext_iff M _ _).mp h))]

private lemma update_prefix_disjoint {M R : ℕ} (f : Fin M → ℝ) (idx offset : ℕ)
    (hidx : idx < offset) (hoff : offset + R ≤ M) (u : ℝ) :
    (fun j : Fin R ↦ Function.update f ⟨idx, by omega⟩ u ⟨offset + j.1, by omega⟩) =
      fun j : Fin R ↦ f ⟨offset + j.1, by omega⟩ := by
  ext j; simp [show (⟨offset + j.1, by omega⟩ : Fin M) ≠ ⟨idx, by omega⟩ from fun h ↦ by
    have hv := (@Fin.ext_iff M _ _).mp h; dsimp at hv; omega]

private lemma update_suffix {M K : ℕ} (f : Fin M → ℝ) (offset : ℕ) (i : Fin K)
    (hoff : offset + K ≤ M) (u : ℝ) :
    (fun j : Fin K ↦ Function.update f ⟨offset + i.1, by omega⟩ u ⟨offset + j.1, by omega⟩) =
      Function.update (fun j : Fin K ↦ f ⟨offset + j.1, by omega⟩) i u := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj, show (⟨offset + j.1, by omega⟩ : Fin M) ≠ ⟨offset + i.1, by omega⟩ from fun h ↦ by
      apply hj; ext; have hv := (@Fin.ext_iff M _ _).mp h; dsimp at hv; omega]

private lemma update_suffix_disjoint {M L : ℕ} (f : Fin M → ℝ) (idx : ℕ)
    (hL : L ≤ idx) (hidx : idx < M) (u : ℝ) :
    (fun j : Fin L ↦ Function.update f ⟨idx, hidx⟩ u ⟨j.1, by omega⟩) =
      fun j : Fin L ↦ f ⟨j.1, by omega⟩ := by
  ext j; simp [show (⟨j.1, by omega⟩ : Fin M) ≠ ⟨idx, hidx⟩ from fun h ↦ by
    have hv := (@Fin.ext_iff M _ _).mp h; dsimp at hv; omega]

/-- **Dynamical Euler–Lagrange decoupling across a vacuum segment**:
when the connecting segment `[x_{N_L}(t), x_{N_L + 1}(t)]` sits permanently on a vacuum `v_mid`
(`V v_mid = 0`), all `N_L + 1 + N_R + 1` position Euler–Lagrange equations and internal-cluster
field Euler–Lagrange equations (`b < N_L - 1` or `b > N_L`) of the `(N_L + 1 + N_R)`-segment
system hold iff the left `N_L`-segment cluster solves `MechEulerLagrange V Vcal vL v_mid`
and the right `N_R`-segment cluster solves `MechEulerLagrange V Vcal v_mid vR`. -/
theorem mechEulerLagrange_vacuum_cluster_split {N_L N_R : ℕ} (hL : 1 ≤ N_L) (hR : 1 ≤ N_R)
    (V Vcal : ℝ → ℝ) (vL vR v_mid : ℝ) (hv_mid : V v_mid = 0)
    (x : ℝ → Fin (N_L + 1 + N_R + 1) → ℝ) (φ : ℝ → Fin (N_L + 1 + N_R - 1) → ℝ)
    (hφ_midL : ∀ t : ℝ, φ t ⟨N_L - 1, by omega⟩ = v_mid)
    (hφ_midR : ∀ t : ℝ, φ t ⟨N_L, by omega⟩ = v_mid) :
    let xL : ℝ → Fin (N_L + 1) → ℝ := fun t i ↦ x t ⟨i.1, by omega⟩
    let φL : ℝ → Fin (N_L - 1) → ℝ := fun t b ↦ φ t ⟨b.1, by omega⟩
    let xR : ℝ → Fin (N_R + 1) → ℝ := fun t i ↦ x t ⟨N_L + 1 + i.1, by omega⟩
    let φR : ℝ → Fin (N_R - 1) → ℝ := fun t b ↦ φ t ⟨N_L + 1 + b.1, by omega⟩
    let xdot := fun s j ↦ deriv (fun τ ↦ x τ j) s; let phidot := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    ((∀ (t : ℝ) (i : Fin (N_L + 1 + N_R + 1)), HasDerivAt
          (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) i)
          (mechJointForceX V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) i) t) ∧
      (∀ (t : ℝ) (b : Fin (N_L + 1 + N_R - 1)), (b.1 < N_L - 1 ∨ N_L < b.1) → HasDerivAt
          (fun s ↦ mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) b)
          (mechJointForcePhi V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) b) t)) ↔
    (MechEulerLagrange V Vcal vL v_mid xL φL ∧ MechEulerLagrange V Vcal v_mid vR xR φR) := by
  intro xL φL xR φR xdot phidot
  let xdotL := fun s (j : Fin (N_L + 1)) ↦ deriv (fun τ ↦ xL τ j) s
  let pdL := fun s (b : Fin (N_L - 1)) ↦ deriv (fun τ ↦ φL τ b) s
  let xdotR := fun s (j : Fin (N_R + 1)) ↦ deriv (fun τ ↦ xR τ j) s
  let pdR := fun s (b : Fin (N_R - 1)) ↦ deriv (fun τ ↦ φR τ b) s
  have hpd_midL : ∀ s : ℝ, phidot s ⟨N_L - 1, by omega⟩ = 0 := fun s ↦ by
    dsimp [phidot]; simp_rw [hφ_midL, deriv_const]
  have hpd_midR : ∀ s : ℝ, phidot s ⟨N_L, by omega⟩ = 0 := fun s ↦ by
    dsimp [phidot]; simp_rw [hφ_midR, deriv_const]
  have hdL : ∀ {G F : ℝ → ℝ} {c u₀ : ℝ}, (∀ u, G u = F u + c) → deriv G u₀ = deriv F u₀ :=
    fun h ↦ by rw [funext h, deriv_add_const]
  have hdR : ∀ {G F : ℝ → ℝ} {c u₀ : ℝ}, (∀ u, G u = c + F u) → deriv G u₀ = deriv F u₀ :=
    fun h ↦ by rw [funext h, deriv_const_add]
  have hneF : ∀ {k m : ℕ} (hk : k < N_L + 1 + N_R - 1) (hm : m < N_L + 1 + N_R - 1),
      k ≠ m → (⟨k, hk⟩ : Fin (N_L + 1 + N_R - 1)) ≠ ⟨m, hm⟩ :=
    fun _ _ hne h ↦ hne ((@Fin.ext_iff (N_L + 1 + N_R - 1) _ _).mp h)
  have hsplit := mechLagrangian_vacuum_cluster_split hL hR V Vcal vL vR v_mid hv_mid
  have hmomX_L : ∀ (s : ℝ) (iL : Fin (N_L + 1)),
      mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨iL.1, by omega⟩ =
        mechJointMomentumX V Vcal vL v_mid (xL s) (xdotL s) (φL s) (pdL s) iL := fun s iL ↦ by
    rw [mechJointMomentumX_def, mechJointMomentumX_def]; exact hdL fun u ↦ by
      rw [hsplit _ _ _ _ (hφ_midL s) (hφ_midR s) (hpd_midL s) (hpd_midR s),
        update_prefix (xdot s) iL (by omega) u,
        update_prefix_disjoint (xdot s) iL.1 (N_L + 1) (by omega) (by omega) u]
  have hforceX_L : ∀ (s : ℝ) (iL : Fin (N_L + 1)),
      mechJointForceX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨iL.1, by omega⟩ =
        mechJointForceX V Vcal vL v_mid (xL s) (xdotL s) (φL s) (pdL s) iL := fun s iL ↦ by
    rw [mechJointForceX_def, mechJointForceX_def]; exact hdL fun u ↦ by
      rw [hsplit _ _ _ _ (hφ_midL s) (hφ_midR s) (hpd_midL s) (hpd_midR s),
        update_prefix (x s) iL (by omega) u,
        update_prefix_disjoint (x s) iL.1 (N_L + 1) (by omega) (by omega) u]
  have hmomX_R : ∀ (s : ℝ) (iR : Fin (N_R + 1)),
      mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N_L + 1 + iR.1, by omega⟩ =
        mechJointMomentumX V Vcal v_mid vR (xR s) (xdotR s) (φR s) (pdR s) iR := fun s iR ↦ by
    rw [mechJointMomentumX_def, mechJointMomentumX_def]; exact hdR fun u ↦ by
      rw [hsplit _ _ _ _ (hφ_midL s) (hφ_midR s) (hpd_midL s) (hpd_midR s),
        update_suffix_disjoint (xdot s) (N_L + 1 + iR.1) (by omega) (by omega) u,
        update_suffix (xdot s) (N_L + 1) iR (by omega) u]
  have hforceX_R : ∀ (s : ℝ) (iR : Fin (N_R + 1)),
      mechJointForceX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N_L + 1 + iR.1, by omega⟩ =
        mechJointForceX V Vcal v_mid vR (xR s) (xdotR s) (φR s) (pdR s) iR := fun s iR ↦ by
    rw [mechJointForceX_def, mechJointForceX_def]; exact hdR fun u ↦ by
      rw [hsplit _ _ _ _ (hφ_midL s) (hφ_midR s) (hpd_midL s) (hpd_midR s),
        update_suffix_disjoint (x s) (N_L + 1 + iR.1) (by omega) (by omega) u,
        update_suffix (x s) (N_L + 1) iR (by omega) u]
  have hmomPhi_L : ∀ (s : ℝ) (bL : Fin (N_L - 1)),
      mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨bL.1, by omega⟩ =
        mechJointMomentumPhi V Vcal vL v_mid (xL s) (xdotL s) (φL s) (pdL s) bL := fun s bL ↦ by
    rw [mechJointMomentumPhi_def, mechJointMomentumPhi_def]; exact hdL fun u ↦ by
      rw [hsplit _ _ _ _ (hφ_midL s) (hφ_midR s)
        (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hpd_midL s)
        (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hpd_midR s),
        update_prefix (phidot s) bL (by omega) u,
        update_prefix_disjoint (phidot s) bL.1 (N_L + 1) (by omega) (by omega) u]
  have hforcePhi_L : ∀ (s : ℝ) (bL : Fin (N_L - 1)),
      mechJointForcePhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨bL.1, by omega⟩ =
        mechJointForcePhi V Vcal vL v_mid (xL s) (xdotL s) (φL s) (pdL s) bL := fun s bL ↦ by
    rw [mechJointForcePhi_def, mechJointForcePhi_def]; exact hdL fun u ↦ by
      rw [hsplit _ _ _ _ (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hφ_midL s)
        (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hφ_midR s)
        (hpd_midL s) (hpd_midR s), update_prefix (φ s) bL (by omega) u,
        update_prefix_disjoint (φ s) bL.1 (N_L + 1) (by omega) (by omega) u]
  have hmomPhi_R : ∀ (s : ℝ) (bR : Fin (N_R - 1)),
      mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s)
          ⟨N_L + 1 + bR.1, by omega⟩ =
        mechJointMomentumPhi V Vcal v_mid vR (xR s) (xdotR s) (φR s) (pdR s) bR := fun s bR ↦ by
    rw [mechJointMomentumPhi_def, mechJointMomentumPhi_def]; exact hdR fun u ↦ by
      rw [hsplit _ _ _ _ (hφ_midL s) (hφ_midR s)
        (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hpd_midL s)
        (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hpd_midR s),
        update_suffix_disjoint (phidot s) (N_L + 1 + bR.1) (by omega) (by omega) u,
        update_suffix (phidot s) (N_L + 1) bR (by omega) u]
  have hforcePhi_R : ∀ (s : ℝ) (bR : Fin (N_R - 1)),
      mechJointForcePhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N_L + 1 + bR.1, by omega⟩ =
        mechJointForcePhi V Vcal v_mid vR (xR s) (xdotR s) (φR s) (pdR s) bR := fun s bR ↦ by
    rw [mechJointForcePhi_def, mechJointForcePhi_def]; exact hdR fun u ↦ by
      rw [hsplit _ _ _ _ (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hφ_midL s)
        (by rw [Function.update_of_ne (hneF _ _ (by omega))]; exact hφ_midR s)
        (hpd_midL s) (hpd_midR s),
        update_suffix_disjoint (φ s) (N_L + 1 + bR.1) (by omega) (by omega) u,
        update_suffix (φ s) (N_L + 1) bR (by omega) u]
  constructor
  · rintro ⟨hx_all, hφ_all⟩
    refine ⟨⟨fun t iL ↦ ?_, fun t bL ↦ ?_⟩, ⟨fun t iR ↦ ?_, fun t bR ↦ ?_⟩⟩
    · have h := hx_all t ⟨iL.1, by omega⟩; simp_rw [hmomX_L, hforceX_L] at h; exact h
    · have h := hφ_all t ⟨bL.1, by omega⟩ (Or.inl bL.isLt); simp_rw [hmomPhi_L, hforcePhi_L] at h
      exact h
    · have h := hx_all t ⟨N_L + 1 + iR.1, by omega⟩; simp_rw [hmomX_R, hforceX_R] at h; exact h
    · have h := hφ_all t ⟨N_L + 1 + bR.1, by omega⟩ (Or.inr (by dsimp; omega))
      simp_rw [hmomPhi_R, hforcePhi_R] at h; exact h
  · rintro ⟨⟨hxL_eom, hφL_eom⟩, ⟨hxR_eom, hφR_eom⟩⟩
    refine ⟨fun t i ↦ ?_, fun t b hb ↦ ?_⟩
    · by_cases hi : i.1 ≤ N_L
      · let iL : Fin (N_L + 1) := ⟨i.1, by omega⟩
        rw [(Fin.ext rfl : i = ⟨iL.1, by omega⟩)]; simp_rw [hmomX_L, hforceX_L]
        exact hxL_eom t iL
      · let iR : Fin (N_R + 1) := ⟨i.1 - (N_L + 1), by omega⟩
        rw [(Fin.ext (by dsimp [iR]; omega) : i = ⟨N_L + 1 + iR.1, by omega⟩)]
        simp_rw [hmomX_R, hforceX_R]; exact hxR_eom t iR
    · rcases hb with hbL | hbR
      · let bL : Fin (N_L - 1) := ⟨b.1, hbL⟩
        rw [(Fin.ext rfl : b = ⟨bL.1, by omega⟩)]; simp_rw [hmomPhi_L, hforcePhi_L]
        exact hφL_eom t bL
      · let bR : Fin (N_R - 1) := ⟨b.1 - (N_L + 1), by omega⟩
        rw [(Fin.ext (by dsimp [bR]; omega) : b = ⟨N_L + 1 + bR.1, by omega⟩)]
        simp_rw [hmomPhi_R, hforcePhi_R]; exact hφR_eom t bR

private lemma segLagPhiDeriv_eq_zero_of_flat {N : ℕ} (V : ℝ → ℝ) (vL vR v_mid : ℝ)
    (hdV : deriv V v_mid = 0) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ)
    (b : Fin (N - 1)) (a : Fin N)
    (hφ0 : jointPhi N vL vR φ a.castSucc = v_mid) (hφ1 : jointPhi N vL vR φ a.succ = v_mid)
    (hpd0 : jointPhiDot N phidot a.castSucc = 0) (hpd1 : jointPhiDot N phidot a.succ = 0) :
    segLagPhiDeriv V vL vR x xdot φ phidot b a = 0 := by
  have hj : segJump vL vR φ a = 0 := by rw [segJump_def, hφ1, hφ0, sub_self]
  rw [segLagPhiDeriv_def]; dsimp only; rw [hj, hφ0, hφ1, hpd0, hpd1]
  simp only [zero_div, zero_mul, sub_self, mul_zero, add_zero, hdV,
    intervalIntegral.integral_zero, ite_self]

private lemma segLagPhiDeriv_eq_zero_of_disjoint {N : ℕ} (V : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) (a : Fin N)
    (hs : a.succ ≠ ⟨b.1 + 1, by omega⟩) (hc : a.castSucc ≠ ⟨b.1 + 1, by omega⟩) :
    segLagPhiDeriv V vL vR x xdot φ phidot b a = 0 := by
  rw [segLagPhiDeriv_def]; dsimp only
  simp only [hs, hc, ↓reduceIte, sub_self, zero_div, zero_mul, neg_zero, mul_zero, add_zero]

/-- **Unconstrained vanishing of `φ`-momentum and `φ`-force inside a two-segment vacuum plateau**:
if interior joint `b` sits between two adjacent segments both lying on a critical point `v_mid`
(`deriv V v_mid = 0`) with zero joint field velocities, then both `mechJointMomentumPhi` and
`mechJointForcePhi` vanish identically at `b`. -/
theorem mechVacuumDoublePlateau_phi_zero {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    (vL vR v_mid : ℝ) (hdV : deriv V v_mid = 0)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1))
    (hφ0 : jointPhi N vL vR φ ⟨b.1, by omega⟩ = v_mid)
    (hφ1 : jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ = v_mid)
    (hφ2 : jointPhi N vL vR φ ⟨b.1 + 2, by omega⟩ = v_mid)
    (hpd0 : jointPhiDot N phidot ⟨b.1, by omega⟩ = 0)
    (hpd1 : jointPhiDot N phidot ⟨b.1 + 1, by omega⟩ = 0)
    (hpd2 : jointPhiDot N phidot ⟨b.1 + 2, by omega⟩ = 0) :
    mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b = 0 ∧
      mechJointForcePhi V Vcal vL vR x xdot φ phidot b = 0 := by
  let aL : Fin N := ⟨b.1, by omega⟩; let aR : Fin N := ⟨b.1 + 1, by omega⟩
  have hkL : segSlope vL vR x φ aL = 0 := by
    rw [segSlope_def, segJump_def, show aL.succ = ⟨b.1 + 1, by omega⟩ from rfl,
      show aL.castSucc = ⟨b.1, by omega⟩ from rfl, hφ1, hφ0, sub_self, zero_div]
  have hkR : segSlope vL vR x φ aR = 0 := by
    rw [segSlope_def, segJump_def, show aR.succ = ⟨b.1 + 2, by omega⟩ from rfl,
      show aR.castSucc = ⟨b.1 + 1, by omega⟩ from rfl, hφ2, hφ1, sub_self, zero_div]
  have hAL : segVelTraceA vL vR x xdot φ phidot aL = 0 := by
    rw [segVelTraceA_def, hkL, zero_mul, sub_zero]; exact hpd1
  have hBL : segVelTraceB vL vR x xdot φ phidot aL = 0 := by
    rw [segVelTraceB_def, hkL, zero_mul, sub_zero]; exact hpd0
  have hAR : segVelTraceA vL vR x xdot φ phidot aR = 0 := by
    rw [segVelTraceA_def, hkR, zero_mul, sub_zero]; exact hpd2
  have hBR : segVelTraceB vL vR x xdot φ phidot aR = 0 := by
    rw [segVelTraceB_def, hkR, zero_mul, sub_zero]; exact hpd1
  have ha_succ : ∀ {a : Fin N}, a.succ = ⟨b.1 + 1, by omega⟩ → a = aL :=
    fun h ↦ Fin.ext (Nat.succ.inj ((@Fin.ext_iff (N + 1) _ _).mp h))
  have ha_cast : ∀ {a : Fin N}, a.castSucc = ⟨b.1 + 1, by omega⟩ → a = aR :=
    fun h ↦ Fin.ext ((@Fin.ext_iff (N + 1) _ _).mp h)
  have haL_nc : ¬ (aL.castSucc = ⟨b.1 + 1, by omega⟩) := fun h ↦ by
    have hv := (@Fin.ext_iff (N + 1) _ _).mp h; change b.1 = b.1 + 1 at hv; omega
  refine ⟨?_, ?_⟩
  · rw [mechJointMomentumPhi_eq_sum]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hs : a.succ = ⟨b.1 + 1, by omega⟩
    · rcases ha_succ hs with rfl; simp only [hs, haL_nc, ↓reduceIte, hAL, hBL, mul_zero, add_zero]
    · by_cases hc : a.castSucc = ⟨b.1 + 1, by omega⟩
      · rcases ha_cast hc with rfl; simp only [hs, hc, ↓reduceIte, hAR, hBR, mul_zero, add_zero]
      · simp only [hs, hc, ↓reduceIte, zero_mul, add_zero, mul_zero]
  · rw [mechJointForcePhi_eq_sum hV_c1 hVcal vL vR hx]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hs : a.succ = ⟨b.1 + 1, by omega⟩
    · rcases ha_succ hs with rfl
      exact segLagPhiDeriv_eq_zero_of_flat V vL vR v_mid hdV x xdot φ phidot b aL
        hφ0 hφ1 hpd0 hpd1
    · by_cases hc : a.castSucc = ⟨b.1 + 1, by omega⟩
      · rcases ha_cast hc with rfl
        exact segLagPhiDeriv_eq_zero_of_flat V vL vR v_mid hdV x xdot φ phidot b aR
          hφ1 hφ2 hpd1 hpd2
      · exact segLagPhiDeriv_eq_zero_of_disjoint V vL vR x xdot φ phidot b a hs hc

/-- **`N = 3` vacuum-decoupled `K K̄` pair decomposition**: when `φ = ![v_mid, v_mid]`,
`phidot = 0`, and `V v_mid = 0`, the `N = 3` `mechLagrangian`, `mechEnergy`, and `mechMomentum`
on `(v, v)` split into an `N = 1` kink `(v → v_mid)` on `[x 0, x 1]` plus an `N = 1` anti-kink
`(v_mid → v)` on `[x 2, x 3]`. -/
theorem mechLagrangian_N3_kink_antikink_split (V Vcal : ℝ → ℝ) (v v_mid : ℝ)
    (hv_mid : V v_mid = 0) (x xdot : Fin 4 → ℝ) :
    let κ₁ := potentialSlopeAvg V Vcal v v_mid; let κ₂ := potentialSlopeAvg V Vcal v_mid v
    mechLagrangian V Vcal v v x xdot ![v_mid, v_mid] 0 =
      mechKinkOneLagrangian (v_mid - v) κ₁ (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) +
      mechKinkOneLagrangian (v - v_mid) κ₂ (x 3 - x 2) (xdot 3 - xdot 2) ((xdot 2 + xdot 3) / 2) ∧
    mechEnergy V Vcal v v x xdot ![v_mid, v_mid] 0 =
      mechKinkOneEnergy (v_mid - v) κ₁ (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) +
      mechKinkOneEnergy (v - v_mid) κ₂ (x 3 - x 2) (xdot 3 - xdot 2) ((xdot 2 + xdot 3) / 2) ∧
    mechMomentum v v x xdot ![v_mid, v_mid] 0 =
      mechKinkOneMomentum (v_mid - v) (x 1 - x 0) ((xdot 0 + xdot 1) / 2) +
      mechKinkOneMomentum (v - v_mid) (x 3 - x 2) ((xdot 2 + xdot 3) / 2) := by
  intro κ₁ κ₂
  have hL := mechLagrangian_vacuum_cluster_split (N_L := 1) (N_R := 1) le_rfl le_rfl
    V Vcal v v v_mid hv_mid x xdot ![v_mid, v_mid] 0 rfl rfl rfl rfl
  have hE := mechEnergy_vacuum_cluster_split (N_L := 1) (N_R := 1) le_rfl le_rfl
    V Vcal v v v_mid hv_mid x xdot ![v_mid, v_mid] 0 rfl rfl rfl rfl
  have hM := mechMomentum_vacuum_cluster_split (N_L := 1) (N_R := 1) le_rfl le_rfl
    V Vcal v v v_mid hv_mid x xdot ![v_mid, v_mid] 0 rfl rfl rfl rfl
  have h_emp : ∀ f : Fin 0 → ℝ, f = ![] := fun f ↦ Subsingleton.elim f ![]
  rw [h_emp (fun b ↦ (![v_mid, v_mid] : Fin 2 → ℝ) ⟨b.1, by omega⟩),
    h_emp (fun b ↦ (0 : Fin 2 → ℝ) ⟨b.1, by omega⟩),
    h_emp (fun b ↦ (![v_mid, v_mid] : Fin 2 → ℝ) ⟨1 + 1 + b.1, by omega⟩),
    h_emp (fun b ↦ (0 : Fin 2 → ℝ) ⟨1 + 1 + b.1, by omega⟩)] at hL hE hM
  rw [hL, hE, hM, mechLagrangian_N1_eq, mechLagrangian_N1_eq,
    mechEnergy_N1_eq, mechEnergy_N1_eq, mechMomentum_N1_eq, mechMomentum_N1_eq]
  exact ⟨rfl, rfl, rfl⟩

private lemma mul_integral_right_deriv_slopeAvg {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
    (φ₁ - φ₀) * (∫ s in (0 : ℝ)..1, s * deriv V (φ₀ + s * (φ₁ - φ₀))) =
      V φ₁ - potentialSlopeAvg V Vcal φ₀ φ₁ := by
  have hV_cont : Continuous V := hV_c1.continuous
  have hlin_cont : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀) := by fun_prop
  let P : ℝ → ℝ := fun s ↦ s * V (φ₀ + s * (φ₁ - φ₀))
  have hP : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt P
      (V (φ₀ + s * (φ₁ - φ₀)) + (φ₁ - φ₀) * (s * deriv V (φ₀ + s * (φ₁ - φ₀)))) s := fun s _ ↦
    ((hasDerivAt_id' s).mul ((hV_c1.differentiable one_ne_zero _).hasDerivAt.comp s
      (by simpa using ((hasDerivAt_id' s).mul_const (φ₁ - φ₀)).const_add φ₀))).congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ V (φ₀ + s * (φ₁ - φ₀))) MeasureTheory.volume 0 1 :=
    (hV_cont.comp hlin_cont).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (φ₁ - φ₀) * (s * deriv V (φ₀ + s * (φ₁ - φ₀)))) MeasureTheory.volume 0 1 :=
    ((continuous_id.mul (hV_c1.continuous_deriv_one.comp hlin_cont)).const_mul
      (φ₁ - φ₀)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    ← potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ φ₁] at hftc
  have hP1 : P 1 = V φ₁ := by dsimp [P]; rw [one_mul, one_mul, add_sub_cancel]
  have hP0 : P 0 = 0 := by dsimp [P]; ring
  linarith

/-- **Exact normal generalized momentum and force on the `N = 3` `K K̄` vacuum plateau**:
for a `C¹` potential with vacua `v < v_mid` (`V v_mid = 0`, `deriv V v_mid = 0`), when
`[x 0, x 1]` translates rigidly at velocity `v₁` (`|v₁| < 1`) with Lorentz-contracted width
`w₁ = R_K √(1 - v₁^2)` and `x 2 ≠ x 1`, `x 3 ≠ x 2`, `mechJointMomentumPhi` at `b = 0` equals
`-((v_mid - v) / 2) * v₁` while `mechJointForcePhi` at `b = 0` equals
`-((v_mid - v) / (2 * w₁)) * (1 - v₁ ^ 2) ≠ 0`. -/
theorem mechJointForcePhi_N3_kink_antikink {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {v v_mid : ℝ} (hv : v < v_mid) (hv_mid : V v_mid = 0) (hdV_mid : deriv V v_mid = 0)
    (hκ : 0 < potentialSlopeAvg V Vcal v v_mid) {v₁ : ℝ} (hv₁ : |v₁| < 1) {x xdot : Fin 4 → ℝ}
    (hw₁_eq : x 1 - x 0 =
      mechKinkStaticWidth v v_mid (potentialSlopeAvg V Vcal v v_mid) * Real.sqrt (1 - v₁ ^ 2))
    (hw_mid : x 2 - x 1 ≠ 0) (hw₂ : x 3 - x 2 ≠ 0) (hxd0 : xdot 0 = v₁) (hxd1 : xdot 1 = v₁) :
    let w₁ := x 1 - x 0
    mechJointMomentumPhi V Vcal v v x xdot ![v_mid, v_mid] 0 0 = -((v_mid - v) / 2) * v₁ ∧
    mechJointForcePhi V Vcal v v x xdot ![v_mid, v_mid] 0 0 =
      -((v_mid - v) / (2 * w₁)) * (1 - v₁ ^ 2) ∧
    mechJointForcePhi V Vcal v v x xdot ![v_mid, v_mid] 0 0 ≠ 0 := by
  intro w₁; let κ := potentialSlopeAvg V Vcal v v_mid; have hκ_ne : κ ≠ 0 := hκ.ne'
  have h1mv2 : 0 < 1 - v₁ ^ 2 := by nlinarith [abs_lt.mp hv₁]
  have hw₁_pos : 0 < w₁ := by
    dsimp [w₁]; rw [hw₁_eq]
    exact mul_pos (mechKinkStaticWidth_pos hv hκ) (Real.sqrt_pos.mpr h1mv2)
  have hw₁_ne : w₁ ≠ 0 := hw₁_pos.ne'; have hΔφ_ne : v_mid - v ≠ 0 := sub_ne_zero.mpr hv.ne'
  have hx_ne : ∀ a : Fin 3, segWidth x a ≠ 0 := fun a ↦ by
    fin_cases a
    · exact hw₁_ne
    · exact hw_mid
    · exact hw₂
  have hj00 : jointPhi 3 v v ![v_mid, v_mid] 0 = v := jointPhi_zero 3 v v _
  have hj01 : jointPhi 3 v v ![v_mid, v_mid] 1 = v_mid :=
    jointPhi_interior (N := 3) v v ![v_mid, v_mid] (0 : Fin 2)
  have hj02 : jointPhi 3 v v ![v_mid, v_mid] 2 = v_mid :=
    jointPhi_interior (N := 3) v v ![v_mid, v_mid] (1 : Fin 2)
  have hpd_all : ∀ j : Fin 4, jointPhiDot 3 0 j = 0 := fun j ↦ by
    rw [jointPhiDot_def, jointPhi_def]; split_ifs <;> rfl
  have hk0 : segSlope v v x ![v_mid, v_mid] 0 = (v_mid - v) / w₁ := by
    rw [segSlope_def, segJump_def, segWidth_def]
    change (jointPhi 3 v v _ 1 - jointPhi 3 v v _ 0) / w₁ = _; rw [hj01, hj00]
  have hk1 : segSlope v v x ![v_mid, v_mid] 1 = 0 := by
    rw [segSlope_def, segJump_def]
    change (jointPhi 3 v v _ 2 - jointPhi 3 v v _ 1) / _ = 0; rw [hj02, hj01, sub_self, zero_div]
  have hidx1 : ∀ p, (⟨(0 : Fin 2).1 + 1, p⟩ : Fin 4) = 1 := fun _ ↦ rfl
  have hc0_eq : (0 : Fin 3).castSucc = 0 := rfl; have hw0_def : segWidth x 0 = w₁ := rfl
  have hmom : mechJointMomentumPhi V Vcal v v x xdot ![v_mid, v_mid] 0 0 =
      -((v_mid - v) / 2) * v₁ := by
    rw [mechJointMomentumPhi_eq_sum, Fin.sum_univ_three]
    simp only [hidx1, (by decide : (0 : Fin 3).succ = 1), (by decide : (0 : Fin 3).castSucc ≠ 1),
      (by decide : (1 : Fin 3).succ ≠ 1), (by decide : (1 : Fin 3).castSucc = 1),
      (by decide : (2 : Fin 3).succ ≠ 1), (by decide : (2 : Fin 3).castSucc ≠ 1),
      ↓reduceIte, segVelTraceA_def, segVelTraceB_def, hpd_all, zero_sub, hk0, hk1,
      neg_zero, zero_mul, mul_zero, add_zero]
    rw [hw0_def, hc0_eq, hxd1, hxd0]; field_simp [hw₁_ne]; ring
  have hforce : mechJointForcePhi V Vcal v v x xdot ![v_mid, v_mid] 0 0 =
      -((v_mid - v) / (2 * w₁)) * (1 - v₁ ^ 2) := by
    rw [mechJointForcePhi_eq_sum hV_c1 hVcal v v hx_ne, Fin.sum_univ_three]
    have hseg2 := segLagPhiDeriv_eq_zero_of_disjoint V v v x xdot ![v_mid, v_mid] 0 0 2
      (by decide) (by decide)
    have hseg1 := segLagPhiDeriv_eq_zero_of_flat V v v v_mid hdV_mid x xdot ![v_mid, v_mid] 0 0 1
      hj01 hj02 (hpd_all _) (hpd_all _)
    have hseg0 : segLagPhiDeriv V v v x xdot ![v_mid, v_mid] 0 0 0 =
        -((v_mid - v) / w₁) * (1 - v₁ ^ 2) + (w₁ / (v_mid - v)) * κ := by
      rw [segLagPhiDeriv_def]; dsimp only
      have hj0 : segJump (N := 3) v v ![v_mid, v_mid] 0 = v_mid - v := by
        rw [segJump_def]; change jointPhi 3 v v _ 1 - jointPhi 3 v v _ 0 = _; rw [hj01, hj00]
      have hibp : ∫ s in (0 : ℝ)..1, s * deriv V (v + s * (v_mid - v)) = -κ / (v_mid - v) := by
        rw [eq_div_iff hΔφ_ne, mul_comm]
        have h := mul_integral_right_deriv_slopeAvg hV_c1 hVcal v v_mid
        rw [hv_mid] at h; dsimp [κ]; linarith
      simp only [hidx1, (by decide : ¬ (0 : Fin 3).castSucc = 1),
        (by decide : (0 : Fin 3).succ = 1), ↓reduceIte, hj0, hpd_all]
      rw [hc0_eq, hw0_def, hj00, hj01, hibp, hxd1, hxd0]; field_simp [hw₁_ne, hΔφ_ne]; ring
    rw [hseg0, hseg1, hseg2, add_zero, add_zero]
    have hw_sq : w₁ ^ 2 = ((v_mid - v) ^ 2 / (2 * κ)) * (1 - v₁ ^ 2) := by
      dsimp [w₁]; rw [hw₁_eq, mechKinkStaticWidth_def, mul_pow, div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt h1mv2.le]
    have hrel : (w₁ / (v_mid - v)) * κ = ((v_mid - v) / (2 * w₁)) * (1 - v₁ ^ 2) := by
      have hmul : 2 * w₁ ^ 2 * κ = (v_mid - v) ^ 2 * (1 - v₁ ^ 2) := by
        rw [hw_sq, show 2 * (((v_mid - v) ^ 2 / (2 * κ)) * (1 - v₁ ^ 2)) * κ =
          (v_mid - v) ^ 2 * (1 - v₁ ^ 2) * ((2 * κ) / (2 * κ)) by ring,
          div_self (mul_ne_zero two_ne_zero hκ_ne), mul_one]
      field_simp [hw₁_ne, hΔφ_ne]; linarith
    rw [hrel]; field_simp [hw₁_ne]; ring
  refine ⟨hmom, hforce, ?_⟩; rw [hforce]
  linarith [mul_pos (div_pos (sub_pos.mpr hv) (mul_pos two_pos hw₁_pos)) h1mv2]

/-- **`N = 3` moving `K K̄` pair satisfies all position Euler–Lagrange equations and relativistic
energy addition**: when `[x 0, x 1]` is a boosted `N = 1` kink `(v → v_mid)` of velocity `v₁`
(`|v₁| < 1`) and `[x 2, x 3]` is a boosted `N = 1` anti-kink `(v_mid → v)` of velocity `v₂`
(`|v₂| < 1`) with `φ(t) ≡ ![v_mid, v_mid]`, all four `x_i` Euler–Lagrange equations hold and the
total energy equals `m_K / √(1 - v₁^2) + m_K / √(1 - v₂^2)`. -/
theorem mechMovingKinkAntikink_N3_x_eom_and_energy (V Vcal : ℝ → ℝ)
    {v v_mid : ℝ} (hv : v < v_mid) (hv_mid : V v_mid = 0)
    (hκ : 0 < potentialSlopeAvg V Vcal v v_mid) {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1)
    (xL0 xR0 : ℝ) :
    let κ := potentialSlopeAvg V Vcal v v_mid
    let R_K := mechKinkStaticWidth v v_mid κ; let m_K := mechKinkStaticMass v v_mid κ
    let w₁ := R_K * Real.sqrt (1 - v₁ ^ 2); let w₂ := R_K * Real.sqrt (1 - v₂ ^ 2)
    let x : ℝ → Fin 4 → ℝ := fun t ↦ ![xL0 + v₁ * t - w₁ / 2, xL0 + v₁ * t + w₁ / 2,
      xR0 + v₂ * t - w₂ / 2, xR0 + v₂ * t + w₂ / 2]
    let φ : ℝ → Fin 2 → ℝ := fun _ ↦ ![v_mid, v_mid]
    let xdot := fun s j ↦ deriv (fun τ ↦ x τ j) s; let phidot := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    (∀ (t : ℝ) (i : Fin 4), HasDerivAt
      (fun s ↦ mechJointMomentumX V Vcal v v (x s) (xdot s) (φ s) (phidot s) i)
      (mechJointForceX V Vcal v v (x t) (xdot t) (φ t) (phidot t) i) t) ∧
    (∀ t : ℝ, mechEnergy V Vcal v v (x t) (xdot t) (φ t) (phidot t) =
      m_K / Real.sqrt (1 - v₁ ^ 2) + m_K / Real.sqrt (1 - v₂ ^ 2)) := by
  intro κ R_K m_K w₁ w₂ x φ xdot phidot; have hκ_ne : κ ≠ 0 := hκ.ne'
  have hκ_symm : potentialSlopeAvg V Vcal v_mid v = κ := by
    dsimp [κ]; rw [potentialSlopeAvg_of_ne V Vcal hv.ne, potentialSlopeAvg_of_ne V Vcal hv.ne']
    field_simp [sub_ne_zero.mpr hv.ne, sub_ne_zero.mpr hv.ne']; ring
  have hlin_add : ∀ x₀ vel c t : ℝ, deriv (fun τ : ℝ ↦ x₀ + vel * τ + c) t = vel :=
    fun x₀ vel c t ↦ (((((hasDerivAt_id' t).const_mul vel).const_add x₀).add_const c).congr_deriv
      (by ring)).deriv
  have hlin_sub : ∀ x₀ vel c t : ℝ, deriv (fun τ : ℝ ↦ x₀ + vel * τ - c) t = vel :=
    fun x₀ vel c t ↦ (((((hasDerivAt_id' t).const_mul vel).const_add x₀).sub_const c).congr_deriv
      (by ring)).deriv
  have heom_L : MechEulerLagrange V Vcal v v_mid
      (fun t (i : Fin 2) ↦ x t ⟨i.1, by omega⟩) (fun t (b : Fin 0) ↦ φ t ⟨b.1, by omega⟩) := by
    rw [show (fun t (i : Fin 2) ↦ x t ⟨i.1, by omega⟩) =
          fun t i ↦ if i = 0 then xL0 + v₁ * t - w₁ / 2 else xL0 + v₁ * t + w₁ / 2 by
        ext t i; fin_cases i <;> rfl,
      show (fun t (b : Fin 0) ↦ φ t ⟨b.1, by omega⟩) = fun _ ↦ ![] by ext t b; exact Fin.elim0 b]
    exact mechKinkMoving_is_eom V Vcal hv hκ xL0 hv₁
  let xR_fn : ℝ → Fin 2 → ℝ := fun t i ↦ x t ⟨1 + 1 + i.1, by omega⟩
  have hv₂_sq : 0 < 1 - v₂ ^ 2 := by nlinarith [abs_lt.mp hv₂]
  have hw₂_pos : 0 < w₂ := mul_pos (mechKinkStaticWidth_pos hv hκ) (Real.sqrt_pos.mpr hv₂_sq)
  have heom_R : MechEulerLagrange V Vcal v_mid v xR_fn
      (fun t (b : Fin 0) ↦ φ t ⟨1 + 1 + b.1, by omega⟩) := by
    rw [show (fun t (b : Fin 0) ↦ φ t ⟨1 + 1 + b.1, by omega⟩) = fun _ ↦ ![] by
      ext t b; exact Fin.elim0 b]
    have hxR_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ xR_fn t i) := fun i ↦ by
      fin_cases i
      · change Differentiable ℝ fun t : ℝ ↦ xR0 + v₂ * t - w₂ / 2; fun_prop
      · change Differentiable ℝ fun t : ℝ ↦ xR0 + v₂ * t + w₂ / 2; fun_prop
    have hxR_lt : ∀ t : ℝ, xR_fn t 0 < xR_fn t 1 := fun t ↦ by
      change xR0 + v₂ * t - w₂ / 2 < xR0 + v₂ * t + w₂ / 2; linarith
    refine (mechEulerLagrange_N1_iff V Vcal v_mid v hxR_diff hxR_lt).mpr ?_; dsimp only
    simp_rw [show ∀ s : ℝ, xR_fn s 1 - xR_fn s 0 = w₂ from fun s ↦ by
        change (xR0 + v₂ * s + w₂ / 2) - (xR0 + v₂ * s - w₂ / 2) = w₂; ring,
      show ∀ s : ℝ, (xR_fn s 0 + xR_fn s 1) / 2 = xR0 + v₂ * s + 0 from fun s ↦ by
        change ((xR0 + v₂ * s - w₂ / 2) + (xR0 + v₂ * s + w₂ / 2)) / 2 = xR0 + v₂ * s + 0; ring,
      deriv_const, hlin_add, mul_zero, zero_div, hκ_symm]
    refine ⟨fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_,
      fun t ↦ hasDerivAt_const t ((v - v_mid) ^ 2 * v₂ / w₂)⟩
    have hw₂_sq : w₂ ^ 2 = ((v_mid - v) ^ 2 / (2 * κ)) * (1 - v₂ ^ 2) := by
      dsimp only [w₂, R_K]; rw [mul_pow, mechKinkStaticWidth_def, div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hv₂_sq.le]
    rw [hw₂_sq]; field_simp [hκ_ne, sub_ne_zero.mpr hv.ne', hv₂_sq.ne']; ring
  refine ⟨((mechEulerLagrange_vacuum_cluster_split (N_L := 1) (N_R := 1) le_rfl le_rfl
    V Vcal v v v_mid hv_mid x φ (fun _ ↦ rfl) (fun _ ↦ rfl)).mpr ⟨heom_L, heom_R⟩).1, fun t ↦ ?_⟩
  rw [show phidot t = 0 from funext fun c ↦ deriv_const t _,
    (mechLagrangian_N3_kink_antikink_split V Vcal v v_mid hv_mid (x t) (xdot t)).2.1,
    show x t 1 - x t 0 = w₁ by
      change (xL0 + v₁ * t + w₁ / 2) - (xL0 + v₁ * t - w₁ / 2) = w₁; ring,
    show x t 3 - x t 2 = w₂ by
      change (xR0 + v₂ * t + w₂ / 2) - (xR0 + v₂ * t - w₂ / 2) = w₂; ring,
    show xdot t 0 = v₁ from hlin_sub xL0 v₁ (w₁ / 2) t,
    show xdot t 1 = v₁ from hlin_add xL0 v₁ (w₁ / 2) t,
    show xdot t 2 = v₂ from hlin_sub xR0 v₂ (w₂ / 2) t,
    show xdot t 3 = v₂ from hlin_add xR0 v₂ (w₂ / 2) t,
    hκ_symm, sub_self, sub_self, show (v₁ + v₁) / 2 = v₁ by ring, show (v₂ + v₂) / 2 = v₂ by ring]
  have hE_boost : ∀ {Δφ v₀ : ℝ}, Δφ ^ 2 = (v_mid - v) ^ 2 → |v₀| < 1 →
      mechKinkOneEnergy Δφ κ (R_K * Real.sqrt (1 - v₀ ^ 2)) 0 v₀ =
        m_K / Real.sqrt (1 - v₀ ^ 2) := fun {Δφ v₀} hΔ hv₀ ↦ by
    have hs2 : 0 < 1 - v₀ ^ 2 := by nlinarith [abs_lt.mp hv₀]
    have hR_ne : mechKinkStaticWidth v v_mid (potentialSlopeAvg V Vcal v v_mid) ≠ 0 :=
      (mechKinkStaticWidth_pos hv hκ).ne'
    have hs_ne : Real.sqrt (1 - v₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
    rw [mechKinkOneEnergy_def, hΔ,
      show κ * (R_K * Real.sqrt (1 - v₀ ^ 2)) = (κ * R_K) * Real.sqrt (1 - v₀ ^ 2) by ring]
    dsimp only [R_K, m_K, κ]
    rw [← mechKinkStaticMass_mul_width v v_mid hκ, kappa_mul_mechKinkStaticWidth v v_mid hκ]
    field_simp [hR_ne, hs_ne]; rw [Real.sq_sqrt hs2.le]; ring
  dsimp only [κ] at hE_boost ⊢; rw [hE_boost rfl hv₁, hE_boost (by ring) hv₂]

/-- **`N = 4` `K` + `N = 2` mech-oscillon + `K̄` cluster decomposition**: when `φ = ![v_mid,
v_mid + A, v_mid]` and `phidot = ![0, Adot, 0]`, the `N = 4` `mechLagrangian`, `mechEnergy`, and
`mechMomentum` split into an `N = 1` kink `(v → v_mid)` on `[x 0, x 1]`, a central `N = 2`
mech-oscillon `(v_mid → v_mid)` on `![x 1, x 2, x 3]` with amplitude `A`, and an `N = 1` anti-kink
`(v_mid → v)` on `[x 3, x 4]`. -/
theorem mechLagrangian_N4_kink_oscillon_antikink_split (V Vcal : ℝ → ℝ) (v v_mid A Adot : ℝ)
    (x xdot : Fin 5 → ℝ) :
    let κ₁ := potentialSlopeAvg V Vcal v v_mid; let κ₂ := potentialSlopeAvg V Vcal v_mid v
    mechLagrangian V Vcal v v x xdot ![v_mid, v_mid + A, v_mid] ![0, Adot, 0] =
      mechKinkOneLagrangian (v_mid - v) κ₁ (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) +
      mechLagrangian V Vcal v_mid v_mid ![x 1, x 2, x 3] ![xdot 1, xdot 2, xdot 3]
        ![v_mid + A] ![Adot] +
      mechKinkOneLagrangian (v - v_mid) κ₂ (x 4 - x 3) (xdot 4 - xdot 3) ((xdot 3 + xdot 4) / 2) ∧
    mechEnergy V Vcal v v x xdot ![v_mid, v_mid + A, v_mid] ![0, Adot, 0] =
      mechKinkOneEnergy (v_mid - v) κ₁ (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) +
      mechEnergy V Vcal v_mid v_mid ![x 1, x 2, x 3] ![xdot 1, xdot 2, xdot 3]
        ![v_mid + A] ![Adot] +
      mechKinkOneEnergy (v - v_mid) κ₂ (x 4 - x 3) (xdot 4 - xdot 3) ((xdot 3 + xdot 4) / 2) ∧
    mechMomentum v v x xdot ![v_mid, v_mid + A, v_mid] ![0, Adot, 0] =
      mechKinkOneMomentum (v_mid - v) (x 1 - x 0) ((xdot 0 + xdot 1) / 2) +
      mechMomentum v_mid v_mid ![x 1, x 2, x 3] ![xdot 1, xdot 2, xdot 3]
        ![v_mid + A] ![Adot] +
      mechKinkOneMomentum (v - v_mid) (x 4 - x 3) ((xdot 3 + xdot 4) / 2) := by
  intro κ₁ κ₂; let φ4 : Fin 3 → ℝ := ![v_mid, v_mid + A, v_mid]
  let pd4 : Fin 3 → ℝ := ![0, Adot, 0]
  have hL1 := mechLagrangian_joint_split (N_L := 1) (N_R := 3) le_rfl (by omega)
    V Vcal v v v_mid x xdot φ4 pd4 rfl rfl
  obtain ⟨hE1, hM1⟩ := mechEnergy_momentum_joint_split (N_L := 1) (N_R := 3) le_rfl (by omega)
    V Vcal v v v_mid x xdot φ4 pd4 rfl rfl
  let x3 (i : Fin 4) := x ⟨1 + i.1, by omega⟩; let xd3 (i : Fin 4) := xdot ⟨1 + i.1, by omega⟩
  let φ3 (b : Fin 2) := φ4 ⟨1 + b.1, by omega⟩; let pd3 (b : Fin 2) := pd4 ⟨1 + b.1, by omega⟩
  have hL2 := mechLagrangian_joint_split (N_L := 2) (N_R := 1) (by omega) le_rfl
    V Vcal v_mid v v_mid x3 xd3 φ3 pd3 rfl rfl
  obtain ⟨hE2, hM2⟩ := mechEnergy_momentum_joint_split (N_L := 2) (N_R := 1) (by omega) le_rfl
    V Vcal v_mid v v_mid x3 xd3 φ3 pd3 rfl rfl
  have h_emp : ∀ f : Fin 0 → ℝ, f = ![] := fun f ↦ Subsingleton.elim f ![]
  rw [hL1, hL2, hE1, hE2, hM1, hM2,
    h_emp (fun b : Fin 0 ↦ φ4 ⟨b.1, by omega⟩), h_emp (fun b : Fin 0 ↦ pd4 ⟨b.1, by omega⟩),
    h_emp (fun b : Fin 0 ↦ φ3 ⟨2 + b.1, by omega⟩),
    h_emp (fun b : Fin 0 ↦ pd3 ⟨2 + b.1, by omega⟩),
    show (fun i : Fin 3 ↦ x3 ⟨i.1, by omega⟩) = ![x 1, x 2, x 3] by ext i; fin_cases i <;> rfl,
    show (fun i : Fin 3 ↦ xd3 ⟨i.1, by omega⟩) = ![xdot 1, xdot 2, xdot 3] by
      ext i; fin_cases i <;> rfl,
    show (fun b : Fin 1 ↦ φ3 ⟨b.1, by omega⟩) = ![v_mid + A] by ext b; fin_cases b; rfl,
    show (fun b : Fin 1 ↦ pd3 ⟨b.1, by omega⟩) = ![Adot] by ext b; fin_cases b; rfl,
    show (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩) = ![x 0, x 1] by ext i; fin_cases i <;> rfl,
    show (fun i : Fin 2 ↦ xdot ⟨i.1, by omega⟩) = ![xdot 0, xdot 1] by ext i; fin_cases i <;> rfl,
    show (fun i : Fin 2 ↦ x3 ⟨2 + i.1, by omega⟩) = ![x 3, x 4] by ext i; fin_cases i <;> rfl,
    show (fun i : Fin 2 ↦ xd3 ⟨2 + i.1, by omega⟩) = ![xdot 3, xdot 4] by
      ext i; fin_cases i <;> rfl,
    mechLagrangian_N1_eq, mechLagrangian_N1_eq, mechEnergy_N1_eq, mechEnergy_N1_eq,
    mechMomentum_N1_eq, mechMomentum_N1_eq]
  dsimp only [κ₁, κ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact ⟨by ring, by ring, by ring⟩

/-- **`N = 6` twin vacuum-separated `N = 2` mech-oscillon decomposition**: when `V v = 0`,
`φ = ![v + A₁, v, v, v, v + A₂]`, and `phidot = ![Adot₁, 0, 0, 0, Adot₂]`, the `N = 6`
`mechLagrangian`, `mechEnergy`, and `mechMomentum` split into two decoupled `N = 2` mech-oscillons
on `![x 0, x 1, x 2]` and `![x 4, x 5, x 6]` (independent of the vacuum plateau joint `x 3`). -/
theorem mechLagrangian_N6_twin_oscillon_split (V Vcal : ℝ → ℝ) (v A₁ Adot₁ A₂ Adot₂ : ℝ)
    (hv : V v = 0) (x xdot : Fin 7 → ℝ) :
    mechLagrangian V Vcal v v x xdot ![v + A₁, v, v, v, v + A₂] ![Adot₁, 0, 0, 0, Adot₂] =
      mechLagrangian V Vcal v v ![x 0, x 1, x 2] ![xdot 0, xdot 1, xdot 2] ![v + A₁] ![Adot₁] +
      mechLagrangian V Vcal v v ![x 4, x 5, x 6] ![xdot 4, xdot 5, xdot 6] ![v + A₂] ![Adot₂] ∧
    mechEnergy V Vcal v v x xdot ![v + A₁, v, v, v, v + A₂] ![Adot₁, 0, 0, 0, Adot₂] =
      mechEnergy V Vcal v v ![x 0, x 1, x 2] ![xdot 0, xdot 1, xdot 2] ![v + A₁] ![Adot₁] +
      mechEnergy V Vcal v v ![x 4, x 5, x 6] ![xdot 4, xdot 5, xdot 6] ![v + A₂] ![Adot₂] ∧
    mechMomentum v v x xdot ![v + A₁, v, v, v, v + A₂] ![Adot₁, 0, 0, 0, Adot₂] =
      mechMomentum v v ![x 0, x 1, x 2] ![xdot 0, xdot 1, xdot 2] ![v + A₁] ![Adot₁] +
      mechMomentum v v ![x 4, x 5, x 6] ![xdot 4, xdot 5, xdot 6] ![v + A₂] ![Adot₂] := by
  let φ6 : Fin 5 → ℝ := ![v + A₁, v, v, v, v + A₂]
  let pd6 : Fin 5 → ℝ := ![Adot₁, 0, 0, 0, Adot₂]
  have hL1 := mechLagrangian_vacuum_cluster_split (N_L := 2) (N_R := 3) (by omega) (by omega)
    V Vcal v v v hv x xdot φ6 pd6 rfl rfl rfl rfl
  have hE1 := mechEnergy_vacuum_cluster_split (N_L := 2) (N_R := 3) (by omega) (by omega)
    V Vcal v v v hv x xdot φ6 pd6 rfl rfl rfl rfl
  have hM1 := mechMomentum_vacuum_cluster_split (N_L := 2) (N_R := 3) (by omega) (by omega)
    V Vcal v v v hv x xdot φ6 pd6 rfl rfl rfl rfl
  let xR (i : Fin 4) := x ⟨3 + i.1, by omega⟩; let xdR (i : Fin 4) := xdot ⟨3 + i.1, by omega⟩
  let φR (b : Fin 2) := φ6 ⟨3 + b.1, by omega⟩; let pdR (b : Fin 2) := pd6 ⟨3 + b.1, by omega⟩
  have hL2 := mechLagrangian_eject_left (N := 2) (by omega) V Vcal v v hv xR xdR φR pdR rfl rfl
  obtain ⟨hE2, hM2⟩ := mechEnergy_momentum_eject_left (N := 2) (by omega)
    V Vcal v v hv xR xdR φR pdR rfl rfl
  rw [hL1, hE1, hM1]
  change (mechLagrangian V Vcal v v _ _ _ _ + mechLagrangian V Vcal v v xR xdR φR pdR = _) ∧
    (mechEnergy V Vcal v v _ _ _ _ + mechEnergy V Vcal v v xR xdR φR pdR = _) ∧
    (mechMomentum v v _ _ _ _ + mechMomentum v v xR xdR φR pdR = _)
  rw [hL2, hE2, hM2,
    show (fun i : Fin 3 ↦ x ⟨i.1, by omega⟩) = ![x 0, x 1, x 2] by ext i; fin_cases i <;> rfl,
    show (fun i : Fin 3 ↦ xdot ⟨i.1, by omega⟩) = ![xdot 0, xdot 1, xdot 2] by
      ext i; fin_cases i <;> rfl,
    show (fun b : Fin 1 ↦ φ6 ⟨b.1, by omega⟩) = ![v + A₁] by ext b; fin_cases b; rfl,
    show (fun b : Fin 1 ↦ pd6 ⟨b.1, by omega⟩) = ![Adot₁] by ext b; fin_cases b; rfl,
    show Fin.tail xR = ![x 4, x 5, x 6] by ext i; fin_cases i <;> rfl,
    show Fin.tail xdR = ![xdot 4, xdot 5, xdot 6] by ext i; fin_cases i <;> rfl,
    show (fun b : Fin 1 ↦ φR ⟨b.1 + 1, by omega⟩) = ![v + A₂] by ext b; fin_cases b; rfl,
    show (fun b : Fin 1 ↦ pdR ⟨b.1 + 1, by omega⟩) = ![Adot₂] by ext b; fin_cases b; rfl]
  exact ⟨rfl, rfl, rfl⟩

/-- **`N = 7` vacuum-separated double `K K̄` pair decomposition**: when `V v = 0`, `V v_mid = 0`,
`φ = ![v_mid, v_mid, v, v, v_mid, v_mid]`, and `phidot = 0`, the `N = 7` `mechLagrangian`,
`mechEnergy`, and `mechMomentum` split into four decoupled `N = 1` kinks and anti-kinks on
`[x 0, x 1]`, `[x 2, x 3]`, `[x 4, x 5]`, and `[x 6, x 7]`. -/
theorem mechLagrangian_N7_double_pair_split (V Vcal : ℝ → ℝ) (v v_mid : ℝ)
    (hv : V v = 0) (hv_mid : V v_mid = 0) (x xdot : Fin 8 → ℝ) :
    let κ₁ := potentialSlopeAvg V Vcal v v_mid; let κ₂ := potentialSlopeAvg V Vcal v_mid v
    mechLagrangian V Vcal v v x xdot ![v_mid, v_mid, v, v, v_mid, v_mid] 0 =
      mechKinkOneLagrangian (v_mid - v) κ₁ (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) +
      mechKinkOneLagrangian (v - v_mid) κ₂ (x 3 - x 2) (xdot 3 - xdot 2) ((xdot 2 + xdot 3) / 2) +
      mechKinkOneLagrangian (v_mid - v) κ₁ (x 5 - x 4) (xdot 5 - xdot 4) ((xdot 4 + xdot 5) / 2) +
      mechKinkOneLagrangian (v - v_mid) κ₂ (x 7 - x 6) (xdot 7 - xdot 6) ((xdot 6 + xdot 7) / 2) ∧
    mechEnergy V Vcal v v x xdot ![v_mid, v_mid, v, v, v_mid, v_mid] 0 =
      mechKinkOneEnergy (v_mid - v) κ₁ (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) +
      mechKinkOneEnergy (v - v_mid) κ₂ (x 3 - x 2) (xdot 3 - xdot 2) ((xdot 2 + xdot 3) / 2) +
      mechKinkOneEnergy (v_mid - v) κ₁ (x 5 - x 4) (xdot 5 - xdot 4) ((xdot 4 + xdot 5) / 2) +
      mechKinkOneEnergy (v - v_mid) κ₂ (x 7 - x 6) (xdot 7 - xdot 6) ((xdot 6 + xdot 7) / 2) ∧
    mechMomentum v v x xdot ![v_mid, v_mid, v, v, v_mid, v_mid] 0 =
      mechKinkOneMomentum (v_mid - v) (x 1 - x 0) ((xdot 0 + xdot 1) / 2) +
      mechKinkOneMomentum (v - v_mid) (x 3 - x 2) ((xdot 2 + xdot 3) / 2) +
      mechKinkOneMomentum (v_mid - v) (x 5 - x 4) ((xdot 4 + xdot 5) / 2) +
      mechKinkOneMomentum (v - v_mid) (x 7 - x 6) ((xdot 6 + xdot 7) / 2) := by
  intro κ₁ κ₂; let φ7 : Fin 6 → ℝ := ![v_mid, v_mid, v, v, v_mid, v_mid]
  have hL := mechLagrangian_vacuum_cluster_split (N_L := 3) (N_R := 3) (by omega) (by omega)
    V Vcal v v v hv x xdot φ7 0 rfl rfl rfl rfl
  have hE := mechEnergy_vacuum_cluster_split (N_L := 3) (N_R := 3) (by omega) (by omega)
    V Vcal v v v hv x xdot φ7 0 rfl rfl rfl rfl
  have hM := mechMomentum_vacuum_cluster_split (N_L := 3) (N_R := 3) (by omega) (by omega)
    V Vcal v v v hv x xdot φ7 0 rfl rfl rfl rfl
  rw [show (fun b : Fin 2 ↦ φ7 ⟨b.1, by omega⟩) = ![v_mid, v_mid] by ext b; fin_cases b <;> rfl,
    show (fun b : Fin 2 ↦ φ7 ⟨3 + 1 + b.1, by omega⟩) = ![v_mid, v_mid] by
      ext b; fin_cases b <;> rfl,
    show (fun b : Fin 2 ↦ (0 : Fin 6 → ℝ) ⟨b.1, by omega⟩) = 0 from rfl,
    show (fun b : Fin 2 ↦ (0 : Fin 6 → ℝ) ⟨3 + 1 + b.1, by omega⟩) = 0 from rfl] at hL hE hM
  obtain ⟨hLL, hEL, hML⟩ := mechLagrangian_N3_kink_antikink_split V Vcal v v_mid hv_mid
    (fun i : Fin 4 ↦ x ⟨i.1, by omega⟩) (fun i : Fin 4 ↦ xdot ⟨i.1, by omega⟩)
  obtain ⟨hLR, hER, hMR⟩ := mechLagrangian_N3_kink_antikink_split V Vcal v v_mid hv_mid
    (fun i : Fin 4 ↦ x ⟨3 + 1 + i.1, by omega⟩) (fun i : Fin 4 ↦ xdot ⟨3 + 1 + i.1, by omega⟩)
  rw [hL, hLL, hLR, hE, hEL, hER, hM, hML, hMR]; dsimp [κ₁, κ₂]; exact ⟨by ring, by ring, by ring⟩

end MultiClusterDecoupling
end
end Papers.arxiv_2202_05675
