module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v2),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEnergy
public import Papers.arxiv_2202_05675.FieldTheory
public import Papers.arxiv_2202_05675.MechLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Two-Segment and Symmetric Three-Segment Static Mech-Kinks

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the mirror-reflection degeneracy, `N = 2` static mech-kink equations, exact closed-form radical
solutions in `φ⁴` theory, and `N = 3` symmetric static `φ⁴` mech-kink existence and energy bounds
from Section III.B of Filip Blaschke and Ondřej Nicolas Karpíšek, *"Mechanization of scalar field
theory in 1+1 dimensions"* (`arXiv:2202.05675v2`):

1. **Mirror-reflection symmetry (`mirrorX`, `mirrorPhi`)**: invariance of `mechLagrangian`,
   `mechEnergy`, and `MechEulerLagrange` under `x_i ↦ -x_{N-i}`, `φ_b ↦ -φ_{N-2-b}` for any even
   potential `V (-y) = V y` with odd primitive `Vcal (-y) = -Vcal y` between `(-v₀, v₀)`.
2. **`N = 2` static mech-kink equations (`mechStatic_N2_iff`)**: equivalence between vanishing
   static generalized forces and the segment-length radicals together with the repaired interior
   slope balance `(1 / 2) * (k₀ - k₁) + V φ₁ * (1 / k₀ - 1 / k₁) = 0`, simplifying to
   `k₀ * k₁ = 2 * V φ₁` when `k₀ ≠ k₁` and recovering the `N = 1` width when `k₀ = k₁`.
3. **Exact `φ⁴` `N = 2` closed-form radical kinks (`phi4N2PhiPlus`, `phi4N2PhiMinus`,
   `phi4N2WidthA`, `phi4N2WidthB`, `phi4N2Energy`)**: positivity and domain bounds, exact radical
   identities over `ℚ(√3865)`, static `MechEulerLagrange` proofs for both reflection partners,
   exact energy `phi4N2Energy`, and strict bounds `4 / 3 < phi4N2Energy < √(32 / 15)`.
4. **`N = 3` symmetric static `φ⁴` mech-kink (`phi4N3SymPoly`,
   `exists_phi4N3_symmetric_static_kink`)**: polynomial reduction of the odd-symmetric `N = 3`
   static system, Intermediate Value Theorem existence on `(0, 1)`, and strict energy hierarchy
   `4 / 3 < E_{N=3} < phi4N2Energy < √(32 / 15)`.

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v2`), Section III.B
  (lines 568–614).

## Formalization Notes

- Section III.B of `arXiv:2202.05675v2` omits a factor of `1 / 2` on `k_0 - k_1` in the `N = 2`
  static interior equation (and the matching factor of `2` in `V(φ_1) = k_0 k_1`), whereas both
  the general-`N` law `k_{a+1} k_a = 2 V(φ_a)` later in Section III.B and the paper's closed-form
  `φ⁴` radical solution satisfy `(1 / 2) * (k_0 - k_1) + V(φ_1) * (1 / k_0 - 1 / k_1) = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter Set Topology

/-! ### 1. Mirror-Reflection Symmetry (`Δx_a ↔ Δx_{N-1-a}`, `φ_b ↔ -φ_{N-2-b}`) -/

section MirrorSymmetry

private lemma deriv_comp_neg_eq (g : ℝ → ℝ) (a : ℝ) :
    deriv (fun u : ℝ ↦ g (-u)) a = -deriv g (-a) := by
  by_cases hd : DifferentiableAt ℝ g (-a)
  · exact ((hd.hasDerivAt.comp a (hasDerivAt_id a).neg).congr_deriv (by ring)).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ g (-u)) a := fun h ↦ hd (by
      have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ g (-u)) (- -a) := by rwa [neg_neg]
      simpa only [Function.comp_def, neg_neg] using h1.comp (-a) differentiableAt_id.neg)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', neg_zero]

private lemma deriv_comp_sub_const_eq (g : ℝ → ℝ) (c a : ℝ) :
    deriv (fun u : ℝ ↦ g (u - c)) a = deriv g (a - c) := by
  by_cases hd : DifferentiableAt ℝ g (a - c)
  · exact ((hd.hasDerivAt.comp a ((hasDerivAt_id a).sub_const c)).congr_deriv (by ring)).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ g (u - c)) a := fun h ↦ hd (by
      have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ g (u - c)) ((a - c) + c) := by
        rwa [sub_add_cancel]
      simpa only [Function.comp_def, id_eq, add_sub_cancel_right] using
        h1.comp (a - c) (differentiableAt_id.add_const c))
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']

/-- Mirror-reflected joint positions `x'_i = -x_{N-i}`. -/
def mirrorX {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ := -x (Fin.rev i)

theorem mirrorX_def {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    mirrorX x i = -x (Fin.rev i) := rfl

@[simp] theorem mirrorX_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    mirrorX x i = -x (Fin.rev i) := rfl

/-- Mirror-reflected interior field values `φ'_b = -φ_{N-2-b}`. -/
def mirrorPhi {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) : ℝ := -φ (Fin.rev b)

theorem mirrorPhi_def {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mirrorPhi φ b = -φ (Fin.rev b) := rfl

@[simp] theorem mirrorPhi_apply {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mirrorPhi φ b = -φ (Fin.rev b) := rfl

@[simp] theorem mirrorX_mirrorX {N : ℕ} (x : Fin (N + 1) → ℝ) : mirrorX (mirrorX x) = x := by
  ext i; simp

@[simp] theorem mirrorPhi_mirrorPhi {N : ℕ} (φ : Fin (N - 1) → ℝ) :
    mirrorPhi (mirrorPhi φ) = φ := by ext b; simp

@[simp] theorem mirrorX_zero {N : ℕ} : mirrorX (0 : Fin (N + 1) → ℝ) = 0 := by ext i; simp

@[simp] theorem mirrorPhi_zero {N : ℕ} : mirrorPhi (0 : Fin (N - 1) → ℝ) = 0 := by ext b; simp

/-- Mirror reflection reverses segment widths: `Δ(mirrorX x)_a = Δx_{N-1-a}`. -/
theorem segWidth_mirrorX {N : ℕ} (x : Fin (N + 1) → ℝ) (a : Fin N) :
    segWidth (mirrorX x) a = segWidth x (Fin.rev a) := by
  rw [segWidth_def, segWidth_def, mirrorX_apply, mirrorX_apply, Fin.rev_succ, Fin.rev_castSucc]
  ring

/-- Mirror reflection preserves strict monotonicity of joint positions. -/
theorem strictMono_mirrorX {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    StrictMono (mirrorX x) :=
  Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    have hpos := segWidth_mirrorX x a ▸ segWidth_pos_of_strictMono hx (Fin.rev a)
    rw [segWidth_def] at hpos; linarith

private lemma jointPhi_mirrorPhi {N : ℕ} (hN : 1 ≤ N) (v₀ : ℝ)
    (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    jointPhi N (-v₀) v₀ (mirrorPhi φ) i = -jointPhi N (-v₀) v₀ φ (Fin.rev i) := by
  have hi_lt : i.1 < N + 1 := i.isLt
  rw [jointPhi_def, jointPhi_def]
  by_cases h0 : i.1 = 0
  · have hr0 : (Fin.rev i).1 ≠ 0 := by rw [Fin.val_rev]; omega
    have hrN : ¬ (Fin.rev i).1 < N := by rw [Fin.val_rev]; omega
    simp only [h0, ↓reduceDIte, hr0, hrN]
  · by_cases hlt : i.1 < N
    · have hr0 : (Fin.rev i).1 ≠ 0 := by rw [Fin.val_rev]; omega
      have hrN : (Fin.rev i).1 < N := by rw [Fin.val_rev]; omega
      simp only [h0, ↓reduceDIte, hlt, hr0, hrN, mirrorPhi_apply]
      congr 2; ext; simp only [Fin.val_rev]; omega
    · have hr0 : (Fin.rev i).1 = 0 := by rw [Fin.val_rev]; omega
      simp only [h0, ↓reduceDIte, hlt, hr0, neg_neg]

private lemma jointPhiDot_mirrorPhi {N : ℕ} (hN : 1 ≤ N)
    (phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    jointPhiDot N (mirrorPhi phidot) i = -jointPhiDot N phidot (Fin.rev i) := by
  simpa only [jointPhiDot_def, neg_zero] using jointPhi_mirrorPhi hN 0 phidot i

private lemma segJump_mirrorPhi {N : ℕ} (v₀ : ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segJump (-v₀) v₀ (mirrorPhi φ) a = segJump (-v₀) v₀ φ (Fin.rev a) := by
  have hN : 1 ≤ N := Nat.one_le_of_lt a.isLt
  rw [segJump_def, segJump_def, jointPhi_mirrorPhi hN, jointPhi_mirrorPhi hN,
    Fin.rev_succ, Fin.rev_castSucc]; ring

private lemma segSlope_mirror {N : ℕ} (v₀ : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segSlope (-v₀) v₀ (mirrorX x) (mirrorPhi φ) a = segSlope (-v₀) v₀ x φ (Fin.rev a) := by
  rw [segSlope_def, segSlope_def, segJump_mirrorPhi, segWidth_mirrorX]

private lemma segVelTraceA_mirror {N : ℕ} (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceA (-v₀) v₀ (mirrorX x) (mirrorX xdot) (mirrorPhi φ) (mirrorPhi phidot) a =
      -segVelTraceB (-v₀) v₀ x xdot φ phidot (Fin.rev a) := by
  rw [segVelTraceA_def, segVelTraceB_def, jointPhiDot_mirrorPhi (Nat.one_le_of_lt a.isLt),
    segSlope_mirror, mirrorX_apply, Fin.rev_succ]; ring

private lemma segVelTraceB_mirror {N : ℕ} (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceB (-v₀) v₀ (mirrorX x) (mirrorX xdot) (mirrorPhi φ) (mirrorPhi phidot) a =
      -segVelTraceA (-v₀) v₀ x xdot φ phidot (Fin.rev a) := by
  rw [segVelTraceB_def, segVelTraceA_def, jointPhiDot_mirrorPhi (Nat.one_le_of_lt a.isLt),
    segSlope_mirror, mirrorX_apply, Fin.rev_castSucc]; ring

private lemma potentialSlopeAvg_neg_swap {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y) (φ₀ φ₁ : ℝ) :
    potentialSlopeAvg V Vcal (-φ₁) (-φ₀) = potentialSlopeAvg V Vcal φ₀ φ₁ := by
  by_cases h : φ₁ = φ₀
  · subst h; rw [potentialSlopeAvg_self, potentialSlopeAvg_self, hV]
  · rw [potentialSlopeAvg_of_ne V Vcal h,
      potentialSlopeAvg_of_ne V Vcal (fun h' ↦ h (neg_inj.mp h'.symm)), hVcal, hVcal,
      show -φ₀ - -φ₁ = φ₁ - φ₀ by ring]
    field_simp [sub_ne_zero.mpr h]; ring

private lemma mechKineticEnergy_mirror_eq {N : ℕ} (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechKineticEnergy (-v₀) v₀ (mirrorX x) (mirrorX xdot) (mirrorPhi φ) (mirrorPhi phidot) =
      mechKineticEnergy (-v₀) v₀ x xdot φ phidot := by
  rw [mechKineticEnergy_eq_traceForm, mechKineticEnergy_eq_traceForm]
  simp_rw [segWidth_mirrorX, segVelTraceA_mirror, segVelTraceB_mirror]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [Fin.revPerm_apply, Fin.rev_rev]; ring

private lemma mechGradientEnergy_mirror_eq {N : ℕ} (v₀ : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechGradientEnergy (-v₀) v₀ (mirrorX x) (mirrorPhi φ) = mechGradientEnergy (-v₀) v₀ x φ := by
  rw [mechGradientEnergy_def, mechGradientEnergy_def]
  simp_rw [segSlope_mirror, segWidth_mirrorX]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Equiv.sum_comp Fin.revPerm fun a ↦ segSlope (-v₀) v₀ x φ a ^ 2 * segWidth x a)

private lemma mechPotentialEnergy_mirror_eq {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    mechPotentialEnergy V Vcal (-v₀) v₀ (mirrorX x) (mirrorPhi φ) =
      mechPotentialEnergy V Vcal (-v₀) v₀ x φ := by
  rw [mechPotentialEnergy_def, mechPotentialEnergy_def]
  have hterm : ∀ a : Fin N,
      segWidth (mirrorX x) a * potentialSlopeAvg V Vcal
        (jointPhi N (-v₀) v₀ (mirrorPhi φ) a.castSucc) (jointPhi N (-v₀) v₀ (mirrorPhi φ) a.succ) =
      segWidth x (Fin.rev a) * potentialSlopeAvg V Vcal
        (jointPhi N (-v₀) v₀ φ (Fin.rev a).castSucc) (jointPhi N (-v₀) v₀ φ (Fin.rev a).succ) :=
    fun a ↦ by
      rw [segWidth_mirrorX, jointPhi_mirrorPhi (Nat.one_le_of_lt a.isLt),
        jointPhi_mirrorPhi (Nat.one_le_of_lt a.isLt), Fin.rev_castSucc, Fin.rev_succ,
        potentialSlopeAvg_neg_swap hV hVcal]
  simp_rw [hterm]
  exact Equiv.sum_comp Fin.revPerm fun a ↦ segWidth x a *
    potentialSlopeAvg V Vcal (jointPhi N (-v₀) v₀ φ a.castSucc) (jointPhi N (-v₀) v₀ φ a.succ)

/-- **Mirror-reflection invariance of `mechLagrangian`** for even `V` and odd `Vcal`. -/
theorem mechLagrangian_mirror_eq {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechLagrangian V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot) (mirrorPhi φ) (mirrorPhi phidot) =
      mechLagrangian V Vcal (-v₀) v₀ x xdot φ phidot := by
  rw [mechLagrangian_def, mechLagrangian_def, mechKineticEnergy_mirror_eq,
    mechGradientEnergy_mirror_eq, mechPotentialEnergy_mirror_eq hV hVcal]

/-- **Mirror-reflection invariance of `mechEnergy`** for even `V` and odd `Vcal`. -/
theorem mechEnergy_mirror_eq {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechEnergy V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot) (mirrorPhi φ) (mirrorPhi phidot) =
      mechEnergy V Vcal (-v₀) v₀ x xdot φ phidot := by
  rw [mechEnergy_def, mechEnergy_def, mechKineticEnergy_mirror_eq,
    mechGradientEnergy_mirror_eq, mechPotentialEnergy_mirror_eq hV hVcal]

private lemma update_mirrorX {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (u : ℝ) :
    Function.update (mirrorX x) i u = mirrorX (Function.update x (Fin.rev i) (-u)) := by
  ext j; by_cases hj : j = i; · subst hj; simp
  · simp [hj]

private lemma update_mirrorPhi {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) (u : ℝ) :
    Function.update (mirrorPhi φ) b u = mirrorPhi (Function.update φ (Fin.rev b) (-u)) := by
  ext c; by_cases hc : c = b; · subst hc; simp
  · simp [hc]

private lemma mechJointMomentumX_mirror {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot)
      (mirrorPhi φ) (mirrorPhi phidot) i =
      -mechJointMomentumX V Vcal (-v₀) v₀ x xdot φ phidot (Fin.rev i) := by
  rw [mechJointMomentumX_def, mechJointMomentumX_def, mirrorX_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀ (mirrorX x)
      (Function.update (mirrorX xdot) i u) (mirrorPhi φ) (mirrorPhi phidot)) =
      fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀ x
        (Function.update xdot (Fin.rev i) (-u)) φ phidot := by
    ext u; rw [update_mirrorX, mechLagrangian_mirror_eq hV hVcal]
  simpa only [hfun, neg_neg] using deriv_comp_neg_eq
    (fun u ↦ mechLagrangian V Vcal (-v₀) v₀ x (Function.update xdot (Fin.rev i) u) φ phidot)
    (-xdot (Fin.rev i))

private lemma mechJointForceX_mirror {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointForceX V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot)
      (mirrorPhi φ) (mirrorPhi phidot) i =
      -mechJointForceX V Vcal (-v₀) v₀ x xdot φ phidot (Fin.rev i) := by
  rw [mechJointForceX_def, mechJointForceX_def, mirrorX_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀
      (Function.update (mirrorX x) i u) (mirrorX xdot) (mirrorPhi φ) (mirrorPhi phidot)) =
      fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀
        (Function.update x (Fin.rev i) (-u)) xdot φ phidot := by
    ext u; rw [update_mirrorX, mechLagrangian_mirror_eq hV hVcal]
  simpa only [hfun, neg_neg] using deriv_comp_neg_eq
    (fun u ↦ mechLagrangian V Vcal (-v₀) v₀ (Function.update x (Fin.rev i) u) xdot φ phidot)
    (-x (Fin.rev i))

private lemma mechJointMomentumPhi_mirror {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot)
      (mirrorPhi φ) (mirrorPhi phidot) b =
      -mechJointMomentumPhi V Vcal (-v₀) v₀ x xdot φ phidot (Fin.rev b) := by
  rw [mechJointMomentumPhi_def, mechJointMomentumPhi_def, mirrorPhi_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot)
      (mirrorPhi φ) (Function.update (mirrorPhi phidot) b u)) =
      fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀ x xdot φ
        (Function.update phidot (Fin.rev b) (-u)) := by
    ext u; rw [update_mirrorPhi, mechLagrangian_mirror_eq hV hVcal]
  simpa only [hfun, neg_neg] using deriv_comp_neg_eq
    (fun u ↦ mechLagrangian V Vcal (-v₀) v₀ x xdot φ (Function.update phidot (Fin.rev b) u))
    (-phidot (Fin.rev b))

private lemma mechJointForcePhi_mirror {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y)
    (v₀ : ℝ) (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointForcePhi V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot)
      (mirrorPhi φ) (mirrorPhi phidot) b =
      -mechJointForcePhi V Vcal (-v₀) v₀ x xdot φ phidot (Fin.rev b) := by
  rw [mechJointForcePhi_def, mechJointForcePhi_def, mirrorPhi_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀ (mirrorX x) (mirrorX xdot)
      (Function.update (mirrorPhi φ) b u) (mirrorPhi phidot)) =
      fun u : ℝ ↦ mechLagrangian V Vcal (-v₀) v₀ x xdot
        (Function.update φ (Fin.rev b) (-u)) phidot := by
    ext u; rw [update_mirrorPhi, mechLagrangian_mirror_eq hV hVcal]
  simpa only [hfun, neg_neg] using deriv_comp_neg_eq
    (fun u ↦ mechLagrangian V Vcal (-v₀) v₀ x xdot (Function.update φ (Fin.rev b) u) phidot)
    (-φ (Fin.rev b))

/-- **Mirror-reflection symmetry of `MechEulerLagrange`** for even `V` and odd `Vcal`. -/
theorem mechEulerLagrange_mirror {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV : ∀ y : ℝ, V (-y) = V y) (hVcal : ∀ y : ℝ, Vcal (-y) = -Vcal y) (v₀ : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (heom : MechEulerLagrange V Vcal (-v₀) v₀ x φ) :
    MechEulerLagrange V Vcal (-v₀) v₀ (fun t ↦ mirrorX (x t)) (fun t ↦ mirrorPhi (φ t)) := by
  have hxd : ∀ s : ℝ, (fun j : Fin (N + 1) ↦ deriv (fun τ ↦ mirrorX (x τ) j) s) =
      mirrorX (fun j ↦ deriv (fun τ ↦ x τ j) s) := fun s ↦ by ext j; simp [mirrorX_apply]
  have hφd : ∀ s : ℝ, (fun c : Fin (N - 1) ↦ deriv (fun τ ↦ mirrorPhi (φ τ) c) s) =
      mirrorPhi (fun c ↦ deriv (fun τ ↦ φ τ c) s) := fun s ↦ by ext c; simp [mirrorPhi_apply]
  refine ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩
  · simp_rw [hxd, hφd, mechJointMomentumX_mirror hV hVcal, mechJointForceX_mirror hV hVcal]
    exact (heom.1 t (Fin.rev i)).neg
  · simp_rw [hxd, hφd, mechJointMomentumPhi_mirror hV hVcal, mechJointForcePhi_mirror hV hVcal]
    exact (heom.2 t (Fin.rev b)).neg

end MirrorSymmetry

/-! ### 2. Static Variational Forces and `N = 2` Static Mech-Kink Equations -/

section StaticN2

private lemma jointPhiDot_zero_vel {N : ℕ} (i : Fin (N + 1)) : jointPhiDot N 0 i = 0 := by
  rw [jointPhiDot_def, jointPhi_def]; split_ifs <;> rfl

private lemma segVelTraceA_zero {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) : segVelTraceA vL vR x 0 φ 0 a = 0 := by
  rw [segVelTraceA_def, jointPhiDot_zero_vel]; simp

private lemma segVelTraceB_zero {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) : segVelTraceB vL vR x 0 φ 0 a = 0 := by
  rw [segVelTraceB_def, jointPhiDot_zero_vel]; simp

private lemma mechKineticEnergy_zero {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) : mechKineticEnergy vL vR x 0 φ 0 = 0 := by
  rw [mechKineticEnergy_eq_traceForm]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [segVelTraceA_zero, segVelTraceB_zero]; ring

private lemma mechJointMomentumX_zero {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal vL vR x 0 φ 0 i = 0 := by
  rw [mechJointMomentumX_eq_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [segVelTraceA_zero, segVelTraceB_zero]; ring

private lemma mechJointMomentumPhi_zero {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal vL vR x 0 φ 0 b = 0 := by
  rw [mechJointMomentumPhi_eq_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [segVelTraceA_zero, segVelTraceB_zero]; ring

private lemma mechEulerLagrange_const_iff {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    MechEulerLagrange V Vcal vL vR (fun _ ↦ x) (fun _ ↦ φ) ↔
      (∀ i : Fin (N + 1), mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ∧
        (∀ b : Fin (N - 1), mechJointForcePhi V Vcal vL vR x 0 φ 0 b = 0) := by
  have hxd : ∀ s : ℝ, (fun j : Fin (N + 1) ↦ deriv (fun _ : ℝ ↦ x j) s) = 0 := fun _ ↦ by ext; simp
  have hφd : ∀ s : ℝ, (fun c : Fin (N - 1) ↦ deriv (fun _ : ℝ ↦ φ c) s) = 0 := fun _ ↦ by ext; simp
  refine ⟨fun ⟨hX, hPhi⟩ ↦ ⟨fun i ↦ ?_, fun b ↦ ?_⟩, fun ⟨hX, hPhi⟩ ↦ ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩⟩
  · have h0 := hX 0 i; simp_rw [hxd, hφd, mechJointMomentumX_zero] at h0
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique h0).symm
  · have h0 := hPhi 0 b; simp_rw [hxd, hφd, mechJointMomentumPhi_zero] at h0
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique h0).symm
  · simp_rw [hxd, hφd, mechJointMomentumX_zero, hX i]; exact hasDerivAt_const t 0
  · simp_rw [hxd, hφd, mechJointMomentumPhi_zero, hPhi b]; exact hasDerivAt_const t 0

private lemma mechEulerLagrange_translate_const {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (c : ℝ)
    (heom : MechEulerLagrange V Vcal vL vR (fun _ ↦ x) (fun _ ↦ φ)) :
    MechEulerLagrange V Vcal vL vR (fun _ i ↦ x i + c) (fun _ ↦ φ) := by
  rw [mechEulerLagrange_const_iff] at heom ⊢
  refine ⟨fun i ↦ ?_, fun b ↦ ?_⟩
  · rw [mechJointForceX_def, ← heom.1 i, mechJointForceX_def]
    have hfun : (fun u : ℝ ↦
        mechLagrangian V Vcal vL vR (Function.update (fun j ↦ x j + c) i u) 0 φ 0) =
        fun u : ℝ ↦ mechLagrangian V Vcal vL vR (Function.update x i (u - c)) 0 φ 0 := by
      ext u
      have hupd : Function.update (fun j ↦ x j + c) i u =
          fun j ↦ Function.update x i (u - c) j + c := by ext j; by_cases hj : j = i <;> simp [hj]
      rw [hupd, mechLagrangian_translate]
    simpa only [hfun, add_sub_cancel_right] using deriv_comp_sub_const_eq
      (fun u ↦ mechLagrangian V Vcal vL vR (Function.update x i u) 0 φ 0) c (x i + c)
  · rw [mechJointForcePhi_def, ← heom.2 b, mechJointForcePhi_def]
    exact congrArg (fun f ↦ deriv f (φ b)) (funext fun u ↦
      mechLagrangian_translate V Vcal vL vR x 0 (Function.update φ b u) 0 c)

private lemma mechEnergy_translate_zero {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (c : ℝ) :
    mechEnergy V Vcal vL vR (fun i ↦ x i + c) 0 φ 0 = mechEnergy V Vcal vL vR x 0 φ 0 := by
  have hlag := mechLagrangian_translate V Vcal vL vR x 0 φ 0 c
  rw [mechLagrangian_def, mechLagrangian_def, mechKineticEnergy_zero, mechKineticEnergy_zero]
    at hlag
  rw [mechEnergy_def, mechEnergy_def, mechKineticEnergy_zero, mechKineticEnergy_zero]; linarith

private lemma segLagDerivW_zero (V Vcal : ℝ → ℝ) (φ₀ φ₁ w : ℝ) (hw : w ≠ 0) :
    segLagDerivW V Vcal 0 0 0 0 φ₀ φ₁ w =
      (1 / 2 : ℝ) * ((φ₁ - φ₀) / w) ^ 2 - potentialSlopeAvg V Vcal φ₀ φ₁ := by
  rw [segLagDerivW_def]; dsimp only; field_simp [hw]; ring

private lemma mechStaticForceX_iff {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0) (φ : Fin (N - 1) → ℝ) :
    (∀ i : Fin (N + 1), mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ↔
      ∀ a : Fin N,
        (1 / 2 : ℝ) * (segSlope vL vR x φ a) ^ 2 =
          potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
            (jointPhi N vL vR φ a.succ) := by
  let D : Fin N → ℝ := fun a ↦
    (1 / 2 : ℝ) * (segSlope vL vR x φ a) ^ 2 -
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
  have hite : ∀ (P : Prop) [Decidable P] (v : ℝ),
      (if P then (1 : ℝ) else 0) * v = if P then v else 0 :=
    fun P _ v ↦ by by_cases hP : P <;> simp [hP]
  have hforce : ∀ i : Fin (N + 1),
      mechJointForceX V Vcal vL vR x 0 φ 0 i =
        (∑ a : Fin N, if a.succ = i then D a else 0) -
          (∑ a : Fin N, if a.castSucc = i then D a else 0) := fun i ↦ by
    rw [mechJointForceX_eq_derivW V Vcal vL vR hx 0 φ 0 i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ((if a.succ = i then (1 : ℝ) else 0) - (if a.castSucc = i then (1 : ℝ) else 0)) *
      segLagDerivW V Vcal 0 0 (jointPhiDot N 0 a.succ) (jointPhiDot N 0 a.castSucc)
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) (segWidth x a) = _
    rw [jointPhiDot_zero_vel, jointPhiDot_zero_vel, segLagDerivW_zero V Vcal _ _ _ (hx a)]
    dsimp only [D]; rw [segSlope_def, segJump_def, sub_mul, hite, hite]
  constructor
  · intro hX
    have hind : ∀ (m : ℕ) (hm : m < N), D ⟨m, hm⟩ = 0 := by
      intro m; induction m with
      | zero =>
          intro hm; let a₀ : Fin N := ⟨0, hm⟩
          have h0 := hX a₀.castSucc; rw [hforce a₀.castSucc] at h0
          have hs0 : (∑ a : Fin N, if a.succ = a₀.castSucc then D a else 0) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦
              absurd (congrArg Fin.val h) (by dsimp [a₀]; omega)
          have hc0 : ∀ a : Fin N,
              (if a.castSucc = a₀.castSucc then D a else 0) = if a = a₀ then D a else 0 :=
            fun a ↦ by simp only [Fin.castSucc_inj]
          rw [hs0] at h0; simp_rw [hc0] at h0
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0; linarith
      | succ m ih =>
          intro hm; let a₀ : Fin N := ⟨m, by omega⟩; let a₁ : Fin N := ⟨m + 1, hm⟩
          have heq : a₀.succ = a₁.castSucc := Fin.ext (by dsimp [a₀, a₁])
          have hi := hX a₀.succ; rw [hforce a₀.succ] at hi
          have hs1 : ∀ a : Fin N,
              (if a.succ = a₀.succ then D a else 0) = if a = a₀ then D a else 0 :=
            fun a ↦ by simp only [Fin.succ_inj]
          have hc1 : ∀ a : Fin N,
              (if a.castSucc = a₀.succ then D a else 0) = if a = a₁ then D a else 0 :=
            fun a ↦ by rw [heq]; simp only [Fin.castSucc_inj]
          simp_rw [hs1, hc1] at hi
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
          linarith [ih (by omega)]
    intro a; have hDa := hind a.1 a.isLt; dsimp only [D] at hDa; linarith
  · intro hD i
    have h0 : ∀ a : Fin N, D a = 0 := fun a ↦ by dsimp only [D]; linarith [hD a]
    rw [hforce i]; simp [h0]

private lemma integral_mul_deriv_eq_of_ne {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {φ₀ φ₁ : ℝ} (hne : φ₁ ≠ φ₀) :
    (∫ s in (0 : ℝ)..1, s * deriv V (φ₀ + s * (φ₁ - φ₀))) =
      (V φ₁ - potentialSlopeAvg V Vcal φ₀ φ₁) / (φ₁ - φ₀) := by
  have hd1 := hasDerivAt_potentialSlopeAvg_right hV_c1 hVcal φ₀ φ₁
  have hsub : φ₁ - φ₀ ≠ 0 := sub_ne_zero.mpr hne
  have hquot : HasDerivAt (fun u : ℝ ↦ (Vcal u - Vcal φ₀) / (u - φ₀))
      ((V φ₁ - potentialSlopeAvg V Vcal φ₀ φ₁) / (φ₁ - φ₀)) φ₁ := by
    refine (((hVcal φ₁).sub_const (Vcal φ₀)).div
      ((hasDerivAt_id φ₁).sub_const φ₀) hsub).congr_deriv ?_
    dsimp only [id_eq]; rw [potentialSlopeAvg_of_ne V Vcal hne]; field_simp [hsub]
  have hev : (fun u : ℝ ↦ potentialSlopeAvg V Vcal φ₀ u) =ᶠ[𝓝 φ₁]
      fun u : ℝ ↦ (Vcal u - Vcal φ₀) / (u - φ₀) := by
    filter_upwards [eventually_ne_nhds hne] with u hu; exact potentialSlopeAvg_of_ne V Vcal hu
  exact hd1.unique (hquot.congr_of_eventuallyEq hev)

private lemma integral_one_sub_mul_deriv_eq_of_ne {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {φ₀ φ₁ : ℝ} (hne : φ₁ ≠ φ₀) :
    (∫ s in (0 : ℝ)..1, (1 - s) * deriv V (φ₀ + s * (φ₁ - φ₀))) =
      (potentialSlopeAvg V Vcal φ₀ φ₁ - V φ₀) / (φ₁ - φ₀) := by
  have hd1 := hasDerivAt_potentialSlopeAvg_left hV_c1 hVcal φ₀ φ₁
  have hsub : φ₁ - φ₀ ≠ 0 := sub_ne_zero.mpr hne
  have hquot : HasDerivAt (fun u : ℝ ↦ (Vcal φ₁ - Vcal u) / (φ₁ - u))
      ((potentialSlopeAvg V Vcal φ₀ φ₁ - V φ₀) / (φ₁ - φ₀)) φ₀ := by
    have hnum : HasDerivAt (fun u ↦ Vcal φ₁ - Vcal u) (-V φ₀) φ₀ :=
      ((hasDerivAt_const φ₀ (Vcal φ₁)).sub (hVcal φ₀)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u ↦ φ₁ - u) (-1) φ₀ :=
      ((hasDerivAt_const φ₀ φ₁).sub (hasDerivAt_id φ₀)).congr_deriv (by ring)
    refine (hnum.div hden hsub).congr_deriv ?_
    rw [potentialSlopeAvg_of_ne V Vcal hne]; field_simp [hsub]; ring
  have hev : (fun u : ℝ ↦ potentialSlopeAvg V Vcal u φ₁) =ᶠ[𝓝 φ₀]
      fun u : ℝ ↦ (Vcal φ₁ - Vcal u) / (φ₁ - u) := by
    filter_upwards [eventually_ne_nhds hne.symm] with u hu
    exact potentialSlopeAvg_of_ne V Vcal hu.symm
  exact hd1.unique (hquot.congr_of_eventuallyEq hev)

private lemma segLagPhiDeriv_zero {N : ℕ} (V : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0) (φ : Fin (N - 1) → ℝ)
    (b : Fin (N - 1)) (a : Fin N) :
    segLagPhiDeriv V vL vR x 0 φ 0 b a =
      -(((if a.succ = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) -
          (if a.castSucc = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0)) *
        segSlope vL vR x φ a) -
      segWidth x a *
        (if a.castSucc = ⟨b.1 + 1, by omega⟩ then
          ∫ s in (0 : ℝ)..1,
            (1 - s) * deriv V (jointPhi N vL vR φ a.castSucc +
              s * (jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc))
        else if a.succ = ⟨b.1 + 1, by omega⟩ then
          ∫ s in (0 : ℝ)..1,
            s * deriv V (jointPhi N vL vR φ a.castSucc +
              s * (jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc))
        else 0) := by
  have hw : segWidth x a ≠ 0 := hx a
  set c : ℝ := (if a.succ = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) -
    (if a.castSucc = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0)
  have hgrad : (segJump vL vR φ a / segWidth x a) * (c / segWidth x a) * segWidth x a =
      c * (segJump vL vR φ a / segWidth x a) := by field_simp [hw]
  rw [segLagPhiDeriv_def, segSlope_def]; dsimp only [Pi.zero_apply]
  rw [jointPhiDot_zero_vel, jointPhiDot_zero_vel]
  change (segWidth x a / 6) *
      (2 * (0 - (segJump vL vR φ a / segWidth x a) * 0) * (-(c / segWidth x a * 0)) +
        (-(c / segWidth x a * 0) * (0 - (segJump vL vR φ a / segWidth x a) * 0) +
          (0 - (segJump vL vR φ a / segWidth x a) * 0) * (-(c / segWidth x a * 0))) +
        2 * (0 - (segJump vL vR φ a / segWidth x a) * 0) * (-(c / segWidth x a * 0))) -
      (segJump vL vR φ a / segWidth x a) * (c / segWidth x a) * segWidth x a - _ = _
  rw [hgrad]; ring

private lemma mechStaticForcePhi_eq {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0) (φ : Fin (N - 1) → ℝ)
    (b : Fin (N - 1))
    (hjL : segJump vL vR φ ⟨b.1, by omega⟩ ≠ 0)
    (hjR : segJump vL vR φ ⟨b.1 + 1, by omega⟩ ≠ 0)
    (hXL : (1 / 2 : ℝ) * (segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ (⟨b.1, by omega⟩ : Fin N).castSucc)
        (jointPhi N vL vR φ (⟨b.1, by omega⟩ : Fin N).succ))
    (hXR : (1 / 2 : ℝ) * (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ (⟨b.1 + 1, by omega⟩ : Fin N).castSucc)
        (jointPhi N vL vR φ (⟨b.1 + 1, by omega⟩ : Fin N).succ)) :
    mechJointForcePhi V Vcal vL vR x 0 φ 0 b =
      -((1 / 2 : ℝ) *
          (segSlope vL vR x φ ⟨b.1, by omega⟩ - segSlope vL vR x φ ⟨b.1 + 1, by omega⟩) +
        V (φ b) *
          (1 / segSlope vL vR x φ ⟨b.1, by omega⟩ -
            1 / segSlope vL vR x φ ⟨b.1 + 1, by omega⟩)) := by
  let aL : Fin N := ⟨b.1, by omega⟩; let aR : Fin N := ⟨b.1 + 1, by omega⟩
  let j₀ : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
  have hwL : segWidth x aL ≠ 0 := hx aL; have hwR : segWidth x aR ≠ 0 := hx aR
  have hjL' : segJump vL vR φ aL ≠ 0 := hjL; have hjR' : segJump vL vR φ aR ≠ 0 := hjR
  have hXL' : (1 / 2 : ℝ) * (segSlope vL vR x φ aL) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ aL.castSucc) (jointPhi N vL vR φ aL.succ) := hXL
  have hXR' : (1 / 2 : ℝ) * (segSlope vL vR x φ aR) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ aR.castSucc) (jointPhi N vL vR φ aR.succ) := hXR
  rw [mechJointForcePhi_eq_sum hV_c1 hVcal vL vR hx 0 φ 0 b]
  have hsplit : ∀ a : Fin N, segLagPhiDeriv V vL vR x 0 φ 0 b a =
      (if a = aL then segLagPhiDeriv V vL vR x 0 φ 0 b a else 0) +
      (if a = aR then segLagPhiDeriv V vL vR x 0 φ 0 b a else 0) := fun a ↦ by
    by_cases h1 : a = aL
    · have h2 : a ≠ aR := by rw [h1, ne_eq, Fin.ext_iff]; dsimp [aL, aR]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        add_zero]
    · by_cases h2 : a = aR
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          zero_add]
      · have hs' : a.succ ≠ j₀ := fun h ↦ h1 (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp [j₀, aL] at hv ⊢; omega))
        have hc' : a.castSucc ≠ j₀ := fun h ↦ h2 (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp [j₀, aR] at hv ⊢; omega))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          segLagPhiDeriv_zero V vL vR hx φ b a]
        change -(((if a.succ = j₀ then (1 : ℝ) else 0) -
            (if a.castSucc = j₀ then (1 : ℝ) else 0)) * segSlope vL vR x φ a) -
          segWidth x a * (if a.castSucc = j₀ then _ else if a.succ = j₀ then _ else 0) = 0 + 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs', ite_eq_right_iff.mpr fun h ↦ absurd h hc',
          ite_eq_right_iff.mpr fun h ↦ absurd h hc', ite_eq_right_iff.mpr fun h ↦ absurd h hs']
        ring
  rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsL : aL.succ = j₀ := Fin.ext rfl
  have hcL : aL.castSucc ≠ j₀ := by rw [ne_eq, Fin.ext_iff]; dsimp [aL, j₀]; omega
  have hcR : aR.castSucc = j₀ := Fin.ext rfl
  have hsR : aR.succ ≠ j₀ := by rw [ne_eq, Fin.ext_iff]; dsimp [aR, j₀]; omega
  have hneL : jointPhi N vL vR φ aL.succ ≠ jointPhi N vL vR φ aL.castSucc :=
    sub_ne_zero.mp (by rwa [← segJump_def])
  have hneR : jointPhi N vL vR φ aR.succ ≠ jointPhi N vL vR φ aR.castSucc :=
    sub_ne_zero.mp (by rwa [← segJump_def])
  have hjφL : jointPhi N vL vR φ aL.succ = φ b := by rw [hsL]; exact jointPhi_interior vL vR φ b
  have hjφR : jointPhi N vL vR φ aR.castSucc = φ b := by rw [hcR]; exact jointPhi_interior vL vR φ b
  rw [segLagPhiDeriv_zero V vL vR hx φ b aL, segLagPhiDeriv_zero V vL vR hx φ b aR]
  change (-(((if aL.succ = j₀ then (1 : ℝ) else 0) -
        (if aL.castSucc = j₀ then (1 : ℝ) else 0)) * segSlope vL vR x φ aL) -
      segWidth x aL * (if aL.castSucc = j₀ then _ else if aL.succ = j₀ then _ else 0)) +
    (-(((if aR.succ = j₀ then (1 : ℝ) else 0) -
        (if aR.castSucc = j₀ then (1 : ℝ) else 0)) * segSlope vL vR x φ aR) -
      segWidth x aR * (if aR.castSucc = j₀ then _ else if aR.succ = j₀ then _ else 0)) =
    -((1 / 2 : ℝ) * (segSlope vL vR x φ aL - segSlope vL vR x φ aR) +
      V (φ b) * (1 / segSlope vL vR x φ aL - 1 / segSlope vL vR x φ aR))
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsL h, ite_eq_right_iff.mpr fun h ↦ absurd h hcL,
    ite_eq_right_iff.mpr fun h ↦ absurd h hcL, ite_eq_left_iff.mpr fun h ↦ absurd hsL h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hsR, ite_eq_left_iff.mpr fun h ↦ absurd hcR h,
    ite_eq_left_iff.mpr fun h ↦ absurd hcR h, integral_mul_deriv_eq_of_ne hV_c1 hVcal hneL,
    integral_one_sub_mul_deriv_eq_of_ne hV_c1 hVcal hneR, ← hXL', ← hXR', hjφL, hjφR,
    show φ b - jointPhi N vL vR φ aL.castSucc = segJump vL vR φ aL by rw [segJump_def, hjφL],
    show jointPhi N vL vR φ aR.succ - φ b = segJump vL vR φ aR by rw [segJump_def, hjφR]]
  simp_rw [segSlope_def]; field_simp; ring

private lemma mechStaticEnergy_eq_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hX : ∀ a : Fin N, (1 / 2 : ℝ) * (segSlope vL vR x φ a) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) :
    mechEnergy V Vcal vL vR x 0 φ 0 = ∑ a : Fin N, segSlope vL vR x φ a * segJump vL vR φ a := by
  rw [mechEnergy_def, mechKineticEnergy_zero, zero_add, mechGradientEnergy_def,
    mechPotentialEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← hX a, segSlope_def]
  by_cases hw : segWidth x a = 0
  · rw [hw, div_zero]; ring
  · field_simp [hw]; ring

private lemma vcal_lt_of_pos_on_Ioo {V Vcal : ℝ → ℝ}
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) {vL vR : ℝ}
    (hV_pos : ∀ y ∈ Set.Ioo vL vR, 0 < V y) {u v : ℝ}
    (hL : vL ≤ u) (huv : u < v) (hR : v ≤ vR) : 0 < Vcal v - Vcal u := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Vcal V huv
    (fun y _ ↦ (hVcal y).continuousAt.continuousWithinAt) (fun y _ ↦ hVcal y)
  have hc_pos : 0 < V c := hV_pos c ⟨lt_of_le_of_lt hL hc.1, lt_of_lt_of_le hc.2 hR⟩
  rw [eq_div_iff (sub_pos.mpr huv).ne'] at hslope; nlinarith [sub_pos.mpr huv]

private lemma jointPhi_N2_vals (vL vR : ℝ) (φ : Fin 1 → ℝ) :
    jointPhi 2 vL vR φ 0 = vL ∧ jointPhi 2 vL vR φ 1 = φ 0 ∧ jointPhi 2 vL vR φ 2 = vR ∧
      segJump (N := 2) vL vR φ 0 = φ 0 - vL ∧ segJump (N := 2) vL vR φ 1 = vR - φ 0 := by
  have h0 : jointPhi 2 vL vR φ 0 = vL := jointPhi_zero 2 vL vR φ
  have h1 : jointPhi 2 vL vR φ 1 = φ 0 := jointPhi_interior (N := 2) vL vR φ 0
  have h2 : jointPhi 2 vL vR φ 2 = vR := jointPhi_last (N := 2) (by omega) vL vR φ
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · rw [segJump_def]; exact congrArg₂ (· - ·) h1 h0
  · rw [segJump_def]; exact congrArg₂ (· - ·) h2 h1

private lemma half_slope_sq_eq_iff_width_sqrt {Δφ w ΔV : ℝ}
    (hφ : 0 < Δφ) (hw : 0 < w) (hV : 0 < ΔV) :
    (1 / 2 : ℝ) * (Δφ / w) ^ 2 = ΔV / Δφ ↔ w = Real.sqrt (Δφ ^ 3 / (2 * ΔV)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : w ^ 2 = Δφ ^ 3 / (2 * ΔV) := by field_simp [hw.ne', hφ.ne', hV.ne'] at h ⊢; linarith
    rw [← hsq, Real.sqrt_sq hw.le]
  · have hsq : w ^ 2 = Δφ ^ 3 / (2 * ΔV) := by rw [h, Real.sq_sqrt (by positivity)]
    field_simp [hw.ne', hφ.ne', hV.ne'] at hsq ⊢; linarith

/-- **`N = 2` static mech-kink equations**: for a `C¹` potential `V` strictly positive on
`(vL, vR)` with primitive `Vcal`, strictly ordered joint coordinates `x 0 < x 1 < x 2`, and
interior joint value `vL < φ 0 < vR`, the static generalized forces vanish if and only if both
segment widths satisfy the radical length equations and the slopes satisfy the repaired interior
balance `(1 / 2) * (k₀ - k₁) + V (φ 0) * (1 / k₀ - 1 / k₁) = 0`. -/
theorem mechStatic_N2_iff {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) {vL vR : ℝ}
    (hV_pos : ∀ y ∈ Set.Ioo vL vR, 0 < V y)
    {x : Fin 3 → ℝ} (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    {φ : Fin 1 → ℝ} (hφL : vL < φ 0) (hφR : φ 0 < vR) :
    ((∀ i : Fin 3, mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ∧
      (∀ b : Fin 1, mechJointForcePhi V Vcal vL vR x 0 φ 0 b = 0)) ↔
    (x 1 - x 0 = Real.sqrt ((φ 0 - vL) ^ 3 / (2 * (Vcal (φ 0) - Vcal vL))) ∧
      x 2 - x 1 = Real.sqrt ((vR - φ 0) ^ 3 / (2 * (Vcal vR - Vcal (φ 0)))) ∧
      (1 / 2 : ℝ) * (segSlope vL vR x φ 0 - segSlope vL vR x φ 1) +
        V (φ 0) * (1 / segSlope vL vR x φ 0 - 1 / segSlope vL vR x φ 1) = 0) := by
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    fin_cases a <;> dsimp only; exacts [hx01, hx12]
  have hx_ne : ∀ a : Fin 2, segWidth x a ≠ 0 := fun a ↦ (segWidth_pos_of_strictMono hx_mono a).ne'
  obtain ⟨hjφ0, hjφ1, hjφ2, hj0_eq, hj1_eq⟩ := jointPhi_N2_vals vL vR φ
  have hj0_pos : 0 < φ 0 - vL := sub_pos.mpr hφL
  have hj1_pos : 0 < vR - φ 0 := sub_pos.mpr hφR
  have hX0_iff : (1 / 2 : ℝ) * (segSlope vL vR x φ 0) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi 2 vL vR φ (0 : Fin 2).castSucc)
        (jointPhi 2 vL vR φ (0 : Fin 2).succ) ↔
      x 1 - x 0 = Real.sqrt ((φ 0 - vL) ^ 3 / (2 * (Vcal (φ 0) - Vcal vL))) := by
    change (1 / 2 : ℝ) * (segSlope vL vR x φ 0) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi 2 vL vR φ 0) (jointPhi 2 vL vR φ 1) ↔ _
    rw [hjφ0, hjφ1, potentialSlopeAvg_of_ne V Vcal hφL.ne', segSlope_def, hj0_eq, segWidth_def]
    exact half_slope_sq_eq_iff_width_sqrt hj0_pos (sub_pos.mpr hx01)
      (vcal_lt_of_pos_on_Ioo hVcal hV_pos le_rfl hφL hφR.le)
  have hX1_iff : (1 / 2 : ℝ) * (segSlope vL vR x φ 1) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi 2 vL vR φ (1 : Fin 2).castSucc)
        (jointPhi 2 vL vR φ (1 : Fin 2).succ) ↔
      x 2 - x 1 = Real.sqrt ((vR - φ 0) ^ 3 / (2 * (Vcal vR - Vcal (φ 0)))) := by
    change (1 / 2 : ℝ) * (segSlope vL vR x φ 1) ^ 2 =
      potentialSlopeAvg V Vcal (jointPhi 2 vL vR φ 1) (jointPhi 2 vL vR φ 2) ↔ _
    rw [hjφ1, hjφ2, potentialSlopeAvg_of_ne V Vcal hφR.ne', segSlope_def, hj1_eq, segWidth_def]
    exact half_slope_sq_eq_iff_width_sqrt hj1_pos (sub_pos.mpr hx12)
      (vcal_lt_of_pos_on_Ioo hVcal hV_pos hφL.le hφR le_rfl)
  rw [mechStaticForceX_iff V Vcal vL vR hx_ne φ]
  have hj0_ne : segJump (N := 2) vL vR φ 0 ≠ 0 := hj0_eq ▸ hj0_pos.ne'
  have hj1_ne : segJump (N := 2) vL vR φ 1 ≠ 0 := hj1_eq ▸ hj1_pos.ne'
  refine ⟨fun ⟨hX, hPhi⟩ ↦ ?_, fun ⟨hw0, hw1, hbal⟩ ↦ ?_⟩
  · have hP0 := hPhi 0
    rw [mechStaticForcePhi_eq hV_c1 hVcal vL vR hx_ne φ 0 hj0_ne hj1_ne (hX 0) (hX 1)] at hP0
    exact ⟨hX0_iff.mp (hX 0), hX1_iff.mp (hX 1), neg_eq_zero.mp hP0⟩
  · have hX0 := hX0_iff.mpr hw0; have hX1 := hX1_iff.mpr hw1
    refine ⟨fun a ↦ by fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one]; exacts [hX0, hX1],
      fun b ↦ ?_⟩
    fin_cases b; dsimp only [Fin.zero_eta]
    rw [mechStaticForcePhi_eq hV_c1 hVcal vL vR hx_ne φ 0 hj0_ne hj1_ne hX0 hX1]
    exact neg_eq_zero.mpr hbal

/-- For non-collinear non-flat segments (`k₀ ≠ k₁`, `k₀ ≠ 0`, `k₁ ≠ 0`), the repaired `N = 2`
static interior equation simplifies to `k₀ * k₁ = 2 * V φ₁`. -/
theorem mechStatic_N2_slope_prod_iff {k₀ k₁ Vφ : ℝ}
    (hk0 : k₀ ≠ 0) (hk1 : k₁ ≠ 0) (hne : k₀ ≠ k₁) :
    (1 / 2 : ℝ) * (k₀ - k₁) + Vφ * (1 / k₀ - 1 / k₁) = 0 ↔ k₀ * k₁ = 2 * Vφ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by field_simp [hk0, hk1]; linear_combination (k₀ - k₁) * h⟩
  have hmul : (k₀ - k₁) * (k₀ * k₁ - 2 * Vφ) = 0 := by field_simp [hk0, hk1] at h; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))

/-- When `k₀ = k₁` on a static `N = 2` mech-kink, the collinear configuration recovers the `N = 1`
mech-kink total width `Δx_0 + Δx_1 = (vR - vL) / √(2 * ((Vcal vR - Vcal vL) / (vR - vL)))`. -/
theorem mechStatic_N2_collinear_totalWidth {V Vcal : ℝ → ℝ}
    {vL vR : ℝ} {x : Fin 3 → ℝ} (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    {φ : Fin 1 → ℝ} (hφL : vL < φ 0) (hφR : φ 0 < vR)
    (hstat : (∀ i : Fin 3, mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ∧
      (∀ b : Fin 1, mechJointForcePhi V Vcal vL vR x 0 φ 0 b = 0))
    (hcol : segSlope vL vR x φ 0 = segSlope vL vR x φ 1) :
    (x 1 - x 0) + (x 2 - x 1) =
      (vR - vL) / Real.sqrt (2 * ((Vcal vR - Vcal vL) / (vR - vL))) := by
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    fin_cases a <;> dsimp only; exacts [hx01, hx12]
  have hx_ne : ∀ a : Fin 2, segWidth x a ≠ 0 := fun a ↦ (segWidth_pos_of_strictMono hx_mono a).ne'
  have hX := (mechStaticForceX_iff V Vcal vL vR hx_ne φ).mp hstat.1
  obtain ⟨hjφ0, hjφ1, hjφ2, hj0_eq, hj1_eq⟩ := jointPhi_N2_vals vL vR φ
  have hX0 := hX 0
  rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
    hjφ0, hjφ1, potentialSlopeAvg_of_ne V Vcal hφL.ne'] at hX0
  have hX1 := hX 1
  rw [← hcol, show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
    hjφ1, hjφ2, potentialSlopeAvg_of_ne V Vcal hφR.ne'] at hX1
  set k := segSlope vL vR x φ 0
  have hk0_val : k = (φ 0 - vL) / (x 1 - x 0) := by
    rw [show k = segSlope vL vR x φ 0 from rfl, segSlope_def, hj0_eq, segWidth_def]; rfl
  have hk1_val : k = (vR - φ 0) / (x 2 - x 1) := by
    rw [hcol, segSlope_def, hj1_eq, segWidth_def]; rfl
  have hj0 : 0 < φ 0 - vL := sub_pos.mpr hφL; have hj1 : 0 < vR - φ 0 := sub_pos.mpr hφR
  have hvLR : 0 < vR - vL := by linarith
  have hk_pos : 0 < k := by rw [hk0_val]; exact div_pos hj0 (sub_pos.mpr hx01)
  have hV0 : Vcal (φ 0) - Vcal vL = (1 / 2 : ℝ) * k ^ 2 * (φ 0 - vL) := by
    rw [eq_div_iff hj0.ne'] at hX0; linarith
  have hV1 : Vcal vR - Vcal (φ 0) = (1 / 2 : ℝ) * k ^ 2 * (vR - φ 0) := by
    rw [eq_div_iff hj1.ne'] at hX1; linarith
  have hksq : k ^ 2 = 2 * ((Vcal vR - Vcal vL) / (vR - vL)) := by field_simp [hvLR.ne']; linarith
  have hk_eq : k = Real.sqrt (2 * ((Vcal vR - Vcal vL) / (vR - vL))) := by
    rw [← hksq, Real.sqrt_sq hk_pos.le]
  have hw0 : φ 0 - vL = k * (x 1 - x 0) := by
    rw [hk0_val]; exact (div_mul_cancel₀ _ (sub_pos.mpr hx01).ne').symm
  have hw1 : vR - φ 0 = k * (x 2 - x 1) := by
    rw [hk1_val]; exact (div_mul_cancel₀ _ (sub_pos.mpr hx12).ne').symm
  rw [← hk_eq, eq_div_iff hk_pos.ne']; linarith

end StaticN2

/-! ### 3. Exact `φ⁴` `N = 2` Closed-Form Radical Kink Solutions and Energy -/

section Phi4N2Exact

/-- Positive-branch interior joint value `(1 / 12) * √(139 - √3865)` of the `φ⁴` `N = 2` kink. -/
def phi4N2PhiPlus : ℝ := (1 / 12 : ℝ) * Real.sqrt (139 - Real.sqrt 3865)

theorem phi4N2PhiPlus_def :
    phi4N2PhiPlus = (1 / 12 : ℝ) * Real.sqrt (139 - Real.sqrt 3865) := rfl

/-- Negative-branch interior joint value `-phi4N2PhiPlus` of the `φ⁴` `N = 2` mech-kink. -/
def phi4N2PhiMinus : ℝ := -phi4N2PhiPlus

theorem phi4N2PhiMinus_def : phi4N2PhiMinus = -phi4N2PhiPlus := rfl

/-- Larger segment width `(1 / 80) * (3 √(1373 + 7 √3865) + √(3 (4519 - 59 √3865)))`. -/
def phi4N2WidthA : ℝ :=
  (1 / 80 : ℝ) *
    (3 * Real.sqrt (1373 + 7 * Real.sqrt 3865) + Real.sqrt (3 * (4519 - 59 * Real.sqrt 3865)))

theorem phi4N2WidthA_def :
    phi4N2WidthA = (1 / 80 : ℝ) *
      (3 * Real.sqrt (1373 + 7 * Real.sqrt 3865) + Real.sqrt (3 * (4519 - 59 * Real.sqrt 3865))) :=
  rfl

/-- Smaller segment width `(1 / 80) * (3 √(1373 + 7 √3865) - √(3 (4519 - 59 √3865)))`. -/
def phi4N2WidthB : ℝ :=
  (1 / 80 : ℝ) *
    (3 * Real.sqrt (1373 + 7 * Real.sqrt 3865) - Real.sqrt (3 * (4519 - 59 * Real.sqrt 3865)))

theorem phi4N2WidthB_def :
    phi4N2WidthB = (1 / 80 : ℝ) *
      (3 * Real.sqrt (1373 + 7 * Real.sqrt 3865) - Real.sqrt (3 * (4519 - 59 * Real.sqrt 3865))) :=
  rfl

/-- Exact degenerate static energy `(1 / 216) * √((1 / 10) * (989543 - 773 √3865))`. -/
def phi4N2Energy : ℝ :=
  (1 / 216 : ℝ) * Real.sqrt ((1 / 10 : ℝ) * (989543 - 773 * Real.sqrt 3865))

theorem phi4N2Energy_def :
    phi4N2Energy = (1 / 216 : ℝ) * Real.sqrt ((1 / 10 : ℝ) * (989543 - 773 * Real.sqrt 3865)) := rfl

private lemma sqrt_3865_sq : Real.sqrt 3865 ^ 2 = 3865 := Real.sq_sqrt (by norm_num)

private lemma sqrt_3865_bounds : 62 < Real.sqrt 3865 ∧ Real.sqrt 3865 < 63 :=
  ⟨by rw [show (62 : ℝ) = Real.sqrt (62 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [show (63 : ℝ) = Real.sqrt (63 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Strict positivity `0 < phi4N2PhiPlus`. -/
theorem phi4N2PhiPlus_pos : 0 < phi4N2PhiPlus := by
  rw [phi4N2PhiPlus_def]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [sqrt_3865_bounds.2]))

/-- Vacuum upper bound `phi4N2PhiPlus < 1`. -/
theorem phi4N2PhiPlus_lt_one : phi4N2PhiPlus < 1 := by
  rw [phi4N2PhiPlus_def]
  have hlt : Real.sqrt (139 - Real.sqrt 3865) < 12 := by
    rw [show (12 : ℝ) = Real.sqrt (12 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith [sqrt_3865_bounds.2]) (by linarith [sqrt_3865_bounds.1])
  linarith

/-- Vacuum lower bound `-1 < phi4N2PhiMinus`. -/
theorem neg_one_lt_phi4N2PhiMinus : -1 < phi4N2PhiMinus := by
  rw [phi4N2PhiMinus_def]; linarith [phi4N2PhiPlus_lt_one]

/-- Strict negativity `phi4N2PhiMinus < 0`. -/
theorem phi4N2PhiMinus_neg : phi4N2PhiMinus < 0 := by
  rw [phi4N2PhiMinus_def]; linarith [phi4N2PhiPlus_pos]

/-- Strict positivity `0 < phi4N2WidthB` of the shorter segment width. -/
theorem phi4N2WidthB_pos : 0 < phi4N2WidthB := by
  rw [phi4N2WidthB_def]; obtain ⟨hs1, hs2⟩ := sqrt_3865_bounds
  have hlt : Real.sqrt (3 * (4519 - 59 * Real.sqrt 3865)) <
      3 * Real.sqrt (1373 + 7 * Real.sqrt 3865) := by
    rw [show 3 * Real.sqrt (1373 + 7 * Real.sqrt 3865) = Real.sqrt (9 * (1373 + 7 * Real.sqrt 3865))
      by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  linarith

/-- The shorter segment width is strictly less than the longer segment width. -/
theorem phi4N2WidthB_lt_widthA : phi4N2WidthB < phi4N2WidthA := by
  rw [phi4N2WidthA_def, phi4N2WidthB_def]
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 * (4519 - 59 * Real.sqrt 3865) by
    linarith [sqrt_3865_bounds.2])]

/-- Strict positivity `0 < phi4N2WidthA` of the longer segment width. -/
theorem phi4N2WidthA_pos : 0 < phi4N2WidthA := phi4N2WidthB_pos.trans phi4N2WidthB_lt_widthA

/-- Exact square `phi4N2PhiPlus ^ 2 = (139 - √3865) / 144`. -/
theorem phi4N2PhiPlus_sq : phi4N2PhiPlus ^ 2 = (139 - Real.sqrt 3865) / 144 := by
  rw [phi4N2PhiPlus_def, mul_pow, Real.sq_sqrt (by linarith [sqrt_3865_bounds.2])]; ring

/-- Minimal biquadratic polynomial `216 * phi4N2PhiPlus ^ 4 - 417 * phi4N2PhiPlus ^ 2 + 161 = 0`. -/
theorem phi4N2PhiPlus_quartic :
    216 * phi4N2PhiPlus ^ 4 - 417 * phi4N2PhiPlus ^ 2 + 161 = 0 := by
  rw [show phi4N2PhiPlus ^ 4 = (phi4N2PhiPlus ^ 2) ^ 2 by ring, phi4N2PhiPlus_sq]
  linear_combination (1 / 96 : ℝ) * sqrt_3865_sq

/-- Exact product of the two `φ⁴` `N = 2` segment widths in `ℚ(√3865)`. -/
theorem phi4N2WidthA_mul_widthB :
    phi4N2WidthA * phi4N2WidthB = 3 * (Real.sqrt 3865 - 5) / 80 := by
  rw [phi4N2WidthA_def, phi4N2WidthB_def]
  linear_combination (9 / 6400 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 1373 + 7 * Real.sqrt 3865 by
      linarith [sqrt_3865_bounds.1]) -
    (1 / 6400 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 * (4519 - 59 * Real.sqrt 3865) by
      linarith [sqrt_3865_bounds.2])

/-- Exact identity `phi4N2WidthA * phi4N2WidthB = 1 / (1 - phi4N2PhiPlus ^ 2)`. -/
theorem phi4N2WidthA_mul_widthB_eq_inv :
    phi4N2WidthA * phi4N2WidthB = 1 / (1 - phi4N2PhiPlus ^ 2) := by
  rw [eq_div_iff (by rw [phi4N2PhiPlus_sq]; linarith [sqrt_3865_bounds.1]),
    phi4N2WidthA_mul_widthB, phi4N2PhiPlus_sq]
  linear_combination (1 / 3840 : ℝ) * sqrt_3865_sq

private lemma phi4N2Width_sq_pair :
    phi4N2WidthA ^ 2 = 15 / (3 * phi4N2PhiPlus ^ 2 - 9 * phi4N2PhiPlus + 8) ∧
      phi4N2WidthB ^ 2 = 15 / (3 * phi4N2PhiPlus ^ 2 + 9 * phi4N2PhiPlus + 8) := by
  set p := phi4N2PhiPlus
  set qA := 3 * p ^ 2 - 9 * p + 8
  set qB := 3 * p ^ 2 + 9 * p + 8
  have hp_pos : 0 < p := phi4N2PhiPlus_pos
  have hqA_pos : 0 < qA := by dsimp [qA]; nlinarith [sq_nonneg (p - 3 / 2)]
  have hqB_pos : 0 < qB := by dsimp [qB]; nlinarith
  set dA := Real.sqrt (15 / qA)
  set dB := Real.sqrt (15 / qB)
  have hdA_pos : 0 < dA := Real.sqrt_pos.mpr (by positivity)
  have hdB_pos : 0 < dB := Real.sqrt_pos.mpr (by positivity)
  have hdB_lt_dA : dB < dA := Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_left (by norm_num) hqA_pos (by dsimp [qA, qB]; linarith))
  have hdA_sq : dA ^ 2 = 15 / qA := Real.sq_sqrt (by positivity)
  have hdB_sq : dB ^ 2 = 15 / qB := Real.sq_sqrt (by positivity)
  have hqAB : qA * qB = 225 * (1 - p ^ 2) ^ 2 := by
    dsimp [qA, qB, p]; linear_combination -phi4N2PhiPlus_quartic
  have hp1_pos : 0 < 1 - p ^ 2 := by
    rw [show p = phi4N2PhiPlus from rfl, phi4N2PhiPlus_sq]; linarith [sqrt_3865_bounds.1]
  have hdAB : dA * dB = 1 / (1 - p ^ 2) := by
    have hsq : (dA * dB) ^ 2 = (1 / (1 - p ^ 2)) ^ 2 := by
      rw [mul_pow, hdA_sq, hdB_sq, div_mul_div_comm, hqAB]; field_simp [hp1_pos.ne']; norm_num
    nlinarith [mul_pos hdA_pos hdB_pos, one_div_pos.mpr hp1_pos]
  have hinv_sq : (1 / (1 - p ^ 2)) ^ 2 = 9 * (389 - Real.sqrt 3865) / 640 := by
    rw [show 1 / (1 - p ^ 2) = phi4N2WidthA * phi4N2WidthB from
      phi4N2WidthA_mul_widthB_eq_inv.symm, phi4N2WidthA_mul_widthB]
    linear_combination (9 / 6400 : ℝ) * sqrt_3865_sq
  have hsum_sq : dA ^ 2 + dB ^ 2 = (2 * (3 * p ^ 2 + 8) / 15) * (1 / (1 - p ^ 2)) ^ 2 := by
    rw [hdA_sq, hdB_sq, div_add_div _ _ hqA_pos.ne' hqB_pos.ne', hqAB]
    dsimp [qA, qB]; field_simp [hp1_pos.ne']; ring
  have hplus_sq : (dA + dB) ^ 2 = (phi4N2WidthA + phi4N2WidthB) ^ 2 := by
    have hw_sum : (phi4N2WidthA + phi4N2WidthB) ^ 2 = 9 * (1373 + 7 * Real.sqrt 3865) / 1600 := by
      rw [phi4N2WidthA_def, phi4N2WidthB_def]
      linear_combination (9 / 1600 : ℝ) *
        Real.sq_sqrt (show (0 : ℝ) ≤ 1373 + 7 * Real.sqrt 3865 by linarith [sqrt_3865_bounds.1])
    have hd_sum : (dA + dB) ^ 2 = ((46 - 24 * p ^ 2) / 15) * (1 / (1 - p ^ 2)) ^ 2 := by
      calc (dA + dB) ^ 2 = (dA ^ 2 + dB ^ 2) + 2 * (dA * dB) := by ring
        _ = (2 * (3 * p ^ 2 + 8) / 15) * (1 / (1 - p ^ 2)) ^ 2 + 2 * (1 / (1 - p ^ 2)) := by
          rw [hsum_sq, hdAB]
        _ = ((46 - 24 * p ^ 2) / 15) * (1 / (1 - p ^ 2)) ^ 2 := by field_simp [hp1_pos.ne']; ring
    rw [hd_sum, hw_sum, hinv_sq, show p ^ 2 = (139 - Real.sqrt 3865) / 144 from phi4N2PhiPlus_sq]
    linear_combination -(1 / 6400 : ℝ) * sqrt_3865_sq
  have hplus : dA + dB = phi4N2WidthA + phi4N2WidthB := by
    nlinarith [hdA_pos, hdB_pos, phi4N2WidthA_pos, phi4N2WidthB_pos]
  have hminus_sq : (dA - dB) ^ 2 = (phi4N2WidthA - phi4N2WidthB) ^ 2 := by
    have hprod_eq : dA * dB = phi4N2WidthA * phi4N2WidthB :=
      hdAB.trans phi4N2WidthA_mul_widthB_eq_inv.symm
    linear_combination (dA + dB + phi4N2WidthA + phi4N2WidthB) * hplus - 4 * hprod_eq
  have hminus : dA - dB = phi4N2WidthA - phi4N2WidthB := by
    nlinarith [hdB_lt_dA, phi4N2WidthB_lt_widthA]
  exact ⟨by rw [show phi4N2WidthA = dA by linarith, hdA_sq],
    by rw [show phi4N2WidthB = dB by linarith, hdB_sq]⟩

/-- Exact square of `phi4N2WidthA` in terms of `phi4N2PhiPlus`. -/
theorem phi4N2WidthA_sq :
    phi4N2WidthA ^ 2 = 15 / (3 * phi4N2PhiPlus ^ 2 - 9 * phi4N2PhiPlus + 8) := phi4N2Width_sq_pair.1

/-- Exact square of `phi4N2WidthB` in terms of `phi4N2PhiPlus`. -/
theorem phi4N2WidthB_sq :
    phi4N2WidthB ^ 2 = 15 / (3 * phi4N2PhiPlus ^ 2 + 9 * phi4N2PhiPlus + 8) := phi4N2Width_sq_pair.2

/-- Exact square of `phi4N2Energy` over `ℚ(√3865)`. -/
theorem phi4N2Energy_sq : phi4N2Energy ^ 2 = (989543 - 773 * Real.sqrt 3865) / 466560 := by
  rw [phi4N2Energy_def, mul_pow, Real.sq_sqrt (by linarith [sqrt_3865_bounds.2])]; ring

private lemma contDiff_phi4Potential : ContDiff ℝ 1 phi4Potential := by
  rw [funext phi4Potential_def]; fun_prop

private lemma phi4Potential_pos_on_Ioo : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 < phi4Potential y := by
  rintro y ⟨hy1, hy2⟩; rw [phi4Potential_def]; have : 0 < 1 - y ^ 2 := by nlinarith
  positivity

private lemma phi4Potential_even (y : ℝ) : phi4Potential (-y) = phi4Potential y := by
  rw [phi4Potential_def, phi4Potential_def]; ring

private lemma phi4Primitive_odd (y : ℝ) : phi4Primitive (-y) = -phi4Primitive y := by
  rw [phi4Primitive_def, phi4Primitive_def]; ring

private lemma two_mul_phi4Primitive_sub_neg_one (y : ℝ) :
    2 * (phi4Primitive y - phi4Primitive (-1)) =
      (1 / 15 : ℝ) * (y + 1) ^ 3 * (3 * y ^ 2 - 9 * y + 8) := by
  rw [phi4Primitive_def, phi4Primitive_def]; ring

private lemma two_mul_phi4Primitive_one_sub (y : ℝ) :
    2 * (phi4Primitive 1 - phi4Primitive y) =
      (1 / 15 : ℝ) * (1 - y) ^ 3 * (3 * y ^ 2 + 9 * y + 8) := by
  rw [phi4Primitive_def, phi4Primitive_def]; ring

/-- **Positive-branch `φ⁴` `N = 2` static mech-kink theorem**:
`x_+ = ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]` and `φ_+ = ![phi4N2PhiPlus]` satisfy
`MechEulerLagrange` for `phi4Potential` between `-1` and `1`, with distinct segment slopes
`k₀ ≠ k₁` satisfying `k₀ * k₁ = 2 * phi4Potential phi4N2PhiPlus`. -/
theorem phi4N2Plus_is_static_eom :
    let x : Fin 3 → ℝ := ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]
    let φ : Fin 1 → ℝ := ![phi4N2PhiPlus]
    MechEulerLagrange phi4Potential phi4Primitive (-1) 1 (fun _ ↦ x) (fun _ ↦ φ) ∧
      segSlope (-1) 1 x φ 0 ≠ segSlope (-1) 1 x φ 1 ∧
      segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 = 2 * phi4Potential phi4N2PhiPlus := by
  intro x φ
  have hx0 : x 0 = 0 := rfl; have hx1 : x 1 = phi4N2WidthA := rfl
  have hx2 : x 2 = phi4N2WidthA + phi4N2WidthB := rfl; have hφ0 : φ 0 = phi4N2PhiPlus := rfl
  have hwA_pos : 0 < phi4N2WidthA := phi4N2WidthA_pos
  have hwB_pos : 0 < phi4N2WidthB := phi4N2WidthB_pos
  have hp_pos : 0 < phi4N2PhiPlus := phi4N2PhiPlus_pos
  have hp_lt1 : phi4N2PhiPlus < 1 := phi4N2PhiPlus_lt_one
  have hx01 : x 0 < x 1 := by rw [hx0, hx1]; exact hwA_pos
  have hx12 : x 1 < x 2 := by rw [hx1, hx2]; linarith
  have hφL : (-1 : ℝ) < φ 0 := by rw [hφ0]; linarith
  have hφR : φ 0 < 1 := by rw [hφ0]; exact hp_lt1
  obtain ⟨_, _, _, hj0_eq, hj1_eq⟩ := jointPhi_N2_vals (-1) 1 φ
  have hk0_eq : segSlope (-1) 1 x φ 0 = (phi4N2PhiPlus + 1) / phi4N2WidthA := by
    rw [segSlope_def, hj0_eq, segWidth_def, hφ0]
    change (phi4N2PhiPlus - -1) / (x 1 - x 0) = _; rw [hx1, hx0]; ring
  have hk1_eq : segSlope (-1) 1 x φ 1 = (1 - phi4N2PhiPlus) / phi4N2WidthB := by
    rw [segSlope_def, hj1_eq, segWidth_def, hφ0]
    change (1 - phi4N2PhiPlus) / (x 2 - x 1) = _; rw [hx2, hx1]; ring
  have hk0_pos : 0 < segSlope (-1) 1 x φ 0 := by rw [hk0_eq]; positivity
  have hk1_pos : 0 < segSlope (-1) 1 x φ 1 := by rw [hk1_eq]; positivity
  have hk_prod : segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 =
      2 * phi4Potential phi4N2PhiPlus := by
    rw [hk0_eq, hk1_eq, div_mul_div_comm, phi4N2WidthA_mul_widthB_eq_inv, phi4Potential_def]
    field_simp [show 1 - phi4N2PhiPlus ^ 2 ≠ 0 by nlinarith]; ring
  have hqA_pos : 0 < 3 * phi4N2PhiPlus ^ 2 - 9 * phi4N2PhiPlus + 8 := by
    nlinarith [sq_nonneg (phi4N2PhiPlus - 3 / 2)]
  have hqB_pos : 0 < 3 * phi4N2PhiPlus ^ 2 + 9 * phi4N2PhiPlus + 8 := by nlinarith
  have hk_ne : segSlope (-1) 1 x φ 0 ≠ segSlope (-1) 1 x φ 1 := by
    intro heq
    have hsq_eq : segSlope (-1) 1 x φ 0 ^ 2 = segSlope (-1) 1 x φ 1 ^ 2 := by rw [heq]
    rw [hk0_eq, hk1_eq, div_pow, div_pow, phi4N2WidthA_sq, phi4N2WidthB_sq] at hsq_eq
    field_simp [hqA_pos.ne', hqB_pos.ne'] at hsq_eq
    have hp3 : 2 * phi4N2PhiPlus * (7 - 3 * phi4N2PhiPlus ^ 2) = 0 := by linear_combination hsq_eq
    have hp2_lt : phi4N2PhiPlus ^ 2 < 1 := by nlinarith
    rcases mul_eq_zero.mp hp3 with h0 | h0 <;> linarith
  have hw0_rad : x 1 - x 0 =
      Real.sqrt ((φ 0 - (-1)) ^ 3 / (2 * (phi4Primitive (φ 0) - phi4Primitive (-1)))) := by
    rw [hx1, hx0, sub_zero, hφ0, two_mul_phi4Primitive_sub_neg_one]
    have hp1_pos : 0 < phi4N2PhiPlus + 1 := by linarith
    have hdiv : (phi4N2PhiPlus - (-1)) ^ 3 /
        ((1 / 15 : ℝ) * (phi4N2PhiPlus + 1) ^ 3 *
          (3 * phi4N2PhiPlus ^ 2 - 9 * phi4N2PhiPlus + 8)) =
        15 / (3 * phi4N2PhiPlus ^ 2 - 9 * phi4N2PhiPlus + 8) := by
      field_simp [hp1_pos.ne', hqA_pos.ne']; ring
    rw [hdiv, ← phi4N2WidthA_sq, Real.sqrt_sq hwA_pos.le]
  have hw1_rad : x 2 - x 1 =
      Real.sqrt ((1 - φ 0) ^ 3 / (2 * (phi4Primitive 1 - phi4Primitive (φ 0)))) := by
    rw [hx2, hx1, add_sub_cancel_left, hφ0, two_mul_phi4Primitive_one_sub]
    have hp1_pos : 0 < 1 - phi4N2PhiPlus := by linarith
    have hdiv : (1 - phi4N2PhiPlus) ^ 3 /
        ((1 / 15 : ℝ) * (1 - phi4N2PhiPlus) ^ 3 *
          (3 * phi4N2PhiPlus ^ 2 + 9 * phi4N2PhiPlus + 8)) =
        15 / (3 * phi4N2PhiPlus ^ 2 + 9 * phi4N2PhiPlus + 8) := by
      field_simp [hp1_pos.ne', hqB_pos.ne']
    rw [hdiv, ← phi4N2WidthB_sq, Real.sqrt_sq hwB_pos.le]
  have hbal : (1 / 2 : ℝ) * (segSlope (-1) 1 x φ 0 - segSlope (-1) 1 x φ 1) +
      phi4Potential (φ 0) *
        (1 / segSlope (-1) 1 x φ 0 - 1 / segSlope (-1) 1 x φ 1) = 0 := by
    rw [hφ0]; exact (mechStatic_N2_slope_prod_iff hk0_pos.ne' hk1_pos.ne' hk_ne).mpr hk_prod
  have hforces := (mechStatic_N2_iff contDiff_phi4Potential hasDerivAt_phi4Primitive
    phi4Potential_pos_on_Ioo hx01 hx12 hφL hφR).mpr ⟨hw0_rad, hw1_rad, hbal⟩
  exact ⟨(mechEulerLagrange_const_iff phi4Potential phi4Primitive (-1) 1 x φ).mpr hforces,
    hk_ne, hk_prod⟩

/-- **Negative-branch `φ⁴` `N = 2` static mech-kink theorem**:
`x_- = ![0, phi4N2WidthB, phi4N2WidthB + phi4N2WidthA]` and `φ_- = ![phi4N2PhiMinus]` satisfy
`MechEulerLagrange` for `phi4Potential` between `-1` and `1`, with distinct segment slopes
`k₀ ≠ k₁` satisfying `k₀ * k₁ = 2 * phi4Potential phi4N2PhiMinus`. -/
theorem phi4N2Minus_is_static_eom :
    let x : Fin 3 → ℝ := ![0, phi4N2WidthB, phi4N2WidthB + phi4N2WidthA]
    let φ : Fin 1 → ℝ := ![phi4N2PhiMinus]
    MechEulerLagrange phi4Potential phi4Primitive (-1) 1 (fun _ ↦ x) (fun _ ↦ φ) ∧
      segSlope (-1) 1 x φ 0 ≠ segSlope (-1) 1 x φ 1 ∧
      segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 = 2 * phi4Potential phi4N2PhiMinus := by
  intro x φ
  set xP : Fin 3 → ℝ := ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]
  set φP : Fin 1 → ℝ := ![phi4N2PhiPlus]
  obtain ⟨heomP, hk_neP, hk_prodP⟩ := phi4N2Plus_is_static_eom
  have hmir_eom := mechEulerLagrange_mirror phi4Potential_even phi4Primitive_odd 1 heomP
  have htrans := mechEulerLagrange_translate_const phi4Potential phi4Primitive (-1) 1
    (mirrorX xP) (mirrorPhi (N := 2) φP) (phi4N2WidthA + phi4N2WidthB) hmir_eom
  have hx_eq : (fun i : Fin 3 ↦ mirrorX xP i + (phi4N2WidthA + phi4N2WidthB)) = x := by
    ext i; fin_cases i <;> simp [mirrorX_apply, xP, x]; ring
  have hφ_eq : mirrorPhi (N := 2) φP = φ := by
    ext b; fin_cases b; simp [mirrorPhi_apply, φP, φ, phi4N2PhiMinus_def]
  rw [hx_eq, hφ_eq] at htrans
  have hk_rev : ∀ a : Fin 2, segSlope (-1) 1 x φ a = segSlope (-1) 1 xP φP (Fin.rev a) := fun a ↦ by
    rw [← hx_eq, ← hφ_eq, segSlope_def, segWidth_def]
    have hw : mirrorX xP a.succ + (phi4N2WidthA + phi4N2WidthB) -
        (mirrorX xP a.castSucc + (phi4N2WidthA + phi4N2WidthB)) =
        segWidth (mirrorX xP) a := by rw [segWidth_def]; ring
    rw [hw, ← segSlope_def, segSlope_mirror]
  have hk0 : segSlope (-1) 1 x φ 0 = segSlope (-1) 1 xP φP 1 := hk_rev 0
  have hk1 : segSlope (-1) 1 x φ 1 = segSlope (-1) 1 xP φP 0 := hk_rev 1
  refine ⟨htrans, ?_, ?_⟩
  · rw [hk0, hk1]; exact hk_neP.symm
  · rw [hk0, hk1, mul_comm, hk_prodP, phi4N2PhiMinus_def, phi4Potential_even]

/-- Exact static energy of the `+`-branch `φ⁴` `N = 2` mech-kink equals `phi4N2Energy`. -/
theorem phi4N2Plus_energy_eq :
    mechEnergy phi4Potential phi4Primitive (-1) 1
      ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB] 0 ![phi4N2PhiPlus] 0 =
      phi4N2Energy := by
  set x : Fin 3 → ℝ := ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]
  set φ : Fin 1 → ℝ := ![phi4N2PhiPlus]
  have hwA_pos : 0 < phi4N2WidthA := phi4N2WidthA_pos
  have hwB_pos : 0 < phi4N2WidthB := phi4N2WidthB_pos
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    fin_cases a <;> dsimp only
    · exact hwA_pos
    · change phi4N2WidthA < phi4N2WidthA + phi4N2WidthB; linarith
  have hx_ne : ∀ a : Fin 2, segWidth x a ≠ 0 := fun a ↦
    (segWidth_pos_of_strictMono hx_mono a).ne'
  have hX := (mechStaticForceX_iff phi4Potential phi4Primitive (-1) 1 hx_ne φ).mp
    ((mechEulerLagrange_const_iff phi4Potential phi4Primitive (-1) 1 x φ).mp
      phi4N2Plus_is_static_eom.1).1
  rw [mechStaticEnergy_eq_sum phi4Potential phi4Primitive (-1) 1 x φ hX, Fin.sum_univ_two]
  obtain ⟨_, _, _, hj0_eq, hj1_eq⟩ := jointPhi_N2_vals (-1) 1 φ
  have hj0 : segJump (N := 2) (-1) 1 φ 0 = phi4N2PhiPlus + 1 := by
    rw [hj0_eq]; change phi4N2PhiPlus - -1 = _; ring
  have hj1 : segJump (N := 2) (-1) 1 φ 1 = 1 - phi4N2PhiPlus := hj1_eq
  have hw0 : segWidth x 0 = phi4N2WidthA := by rw [segWidth_def]; change phi4N2WidthA - 0 = _; ring
  have hw1 : segWidth x 1 = phi4N2WidthB := by
    rw [segWidth_def]; change (phi4N2WidthA + phi4N2WidthB) - phi4N2WidthA = _; ring
  rw [segSlope_def, segSlope_def, hj0, hj1, hw0, hw1]
  set E := (phi4N2PhiPlus + 1) / phi4N2WidthA * (phi4N2PhiPlus + 1) +
    (1 - phi4N2PhiPlus) / phi4N2WidthB * (1 - phi4N2PhiPlus)
  have hp_pos : 0 < phi4N2PhiPlus := phi4N2PhiPlus_pos
  have hp_lt1 : phi4N2PhiPlus < 1 := phi4N2PhiPlus_lt_one
  have hE_nonneg : 0 ≤ E := by dsimp [E]; positivity
  have hEn_nonneg : 0 ≤ phi4N2Energy := by rw [phi4N2Energy_def]; positivity
  have hE_sq : E ^ 2 = phi4N2Energy ^ 2 := by
    have hsq_exp : E ^ 2 =
        (phi4N2PhiPlus + 1) ^ 4 * (1 / phi4N2WidthA ^ 2) +
          (1 - phi4N2PhiPlus) ^ 4 * (1 / phi4N2WidthB ^ 2) +
          2 * (1 - phi4N2PhiPlus ^ 2) ^ 2 * (1 / (phi4N2WidthA * phi4N2WidthB)) := by
      dsimp [E]; field_simp [hwA_pos.ne', hwB_pos.ne']; ring
    rw [hsq_exp, phi4N2WidthA_sq, one_div_div, phi4N2WidthB_sq, one_div_div,
      phi4N2WidthA_mul_widthB_eq_inv, one_div_one_div, phi4N2Energy_sq]
    have hpoly :
        (phi4N2PhiPlus + 1) ^ 4 * ((3 * phi4N2PhiPlus ^ 2 - 9 * phi4N2PhiPlus + 8) / 15) +
          (1 - phi4N2PhiPlus) ^ 4 * ((3 * phi4N2PhiPlus ^ 2 + 9 * phi4N2PhiPlus + 8) / 15) +
          2 * (1 - phi4N2PhiPlus ^ 2) ^ 2 * (1 - phi4N2PhiPlus ^ 2) =
        (18377 + 2319 * phi4N2PhiPlus ^ 2) / 9720 := by
      linear_combination
        (-(1 / 135 : ℝ) * phi4N2PhiPlus ^ 2 + 71 / 9720) * phi4N2PhiPlus_quartic
    rw [hpoly, phi4N2PhiPlus_sq]; ring
  nlinarith

/-- Exact static energy of the `-`-branch `φ⁴` `N = 2` mech-kink also equals `phi4N2Energy`. -/
theorem phi4N2Minus_energy_eq :
    mechEnergy phi4Potential phi4Primitive (-1) 1
      ![0, phi4N2WidthB, phi4N2WidthB + phi4N2WidthA] 0 ![phi4N2PhiMinus] 0 =
      phi4N2Energy := by
  set xP : Fin 3 → ℝ := ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]
  set φP : Fin 1 → ℝ := ![phi4N2PhiPlus]
  have hx_eq : ![0, phi4N2WidthB, phi4N2WidthB + phi4N2WidthA] =
      fun i : Fin 3 ↦ mirrorX xP i + (phi4N2WidthA + phi4N2WidthB) := by
    ext i; fin_cases i <;> simp [mirrorX_apply, xP]; ring
  have hφ_eq : (![phi4N2PhiMinus] : Fin 1 → ℝ) = mirrorPhi (N := 2) φP := by
    ext b; fin_cases b; simp [mirrorPhi_apply, φP, phi4N2PhiMinus_def]
  rw [hx_eq, hφ_eq, mechEnergy_translate_zero, ← mirrorX_zero, ← mirrorPhi_zero (N := 2),
    mechEnergy_mirror_eq phi4Potential_even phi4Primitive_odd 1]
  exact phi4N2Plus_energy_eq

/-- Strict sandwich `4 / 3 < phi4N2Energy < √(32 / 15)`. -/
theorem phi4N2Energy_bounds :
    (4 / 3 : ℝ) < phi4N2Energy ∧ phi4N2Energy < Real.sqrt (32 / 15) := by
  obtain ⟨hs1, hs2⟩ := sqrt_3865_bounds
  have hEn_pos : 0 < phi4N2Energy := by
    rw [phi4N2Energy_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hsq := phi4N2Energy_sq
  refine ⟨?_, ?_⟩
  · nlinarith [show (4 / 3 : ℝ) ^ 2 < phi4N2Energy ^ 2 by linarith]
  · have hrt_pos : 0 < Real.sqrt (32 / 15) := Real.sqrt_pos.mpr (by norm_num)
    have hrt_sq : Real.sqrt (32 / 15) ^ 2 = 32 / 15 := Real.sq_sqrt (by norm_num)
    nlinarith [show phi4N2Energy ^ 2 < Real.sqrt (32 / 15) ^ 2 by linarith]

end Phi4N2Exact

/-! ### 4. `N = 3` Symmetric Static `φ⁴` Mech-Kink Existence and Energy Hierarchy -/

section Phi4N3Symmetric

/-- Sextic polynomial governing `u ∈ (0, 1)` for the odd-symmetric static `φ⁴` `N = 3` kink. -/
def phi4N3SymPoly (u : ℝ) : ℝ :=
  (3 * u ^ 2 + 9 * u + 8) * (3 * u ^ 4 - 10 * u ^ 2 + 15) - 225 * (1 - u ^ 2) ^ 2 * (1 + u) ^ 2

theorem phi4N3SymPoly_def (u : ℝ) :
    phi4N3SymPoly u =
      (3 * u ^ 2 + 9 * u + 8) * (3 * u ^ 4 - 10 * u ^ 2 + 15) -
        225 * (1 - u ^ 2) ^ 2 * (1 + u) ^ 2 := rfl

/-- Outer segment width `w_out(u) = √(15 / (3 u^2 + 9 u + 8))` of the symmetric `N = 3` ansatz. -/
def phi4N3WidthOut (u : ℝ) : ℝ := Real.sqrt (15 / (3 * u ^ 2 + 9 * u + 8))

theorem phi4N3WidthOut_def (u : ℝ) :
    phi4N3WidthOut u = Real.sqrt (15 / (3 * u ^ 2 + 9 * u + 8)) := rfl

/-- Middle segment width `w_mid(u) = 2 u √(15 / (3 u^4 - 10 u^2 + 15))` of the `N = 3` ansatz. -/
def phi4N3WidthMid (u : ℝ) : ℝ := 2 * u * Real.sqrt (15 / (3 * u ^ 4 - 10 * u ^ 2 + 15))

theorem phi4N3WidthMid_def (u : ℝ) :
    phi4N3WidthMid u = 2 * u * Real.sqrt (15 / (3 * u ^ 4 - 10 * u ^ 2 + 15)) := rfl

/-- Origin-centered joint positions of the symmetric `N = 3` `φ⁴` static ansatz. -/
def phi4N3SymX (u : ℝ) : Fin 4 → ℝ :=
  ![-(phi4N3WidthOut u + phi4N3WidthMid u / 2), -(phi4N3WidthMid u / 2),
    phi4N3WidthMid u / 2, phi4N3WidthOut u + phi4N3WidthMid u / 2]

theorem phi4N3SymX_def (u : ℝ) :
    phi4N3SymX u =
      ![-(phi4N3WidthOut u + phi4N3WidthMid u / 2), -(phi4N3WidthMid u / 2),
        phi4N3WidthMid u / 2, phi4N3WidthOut u + phi4N3WidthMid u / 2] := rfl

/-- Odd-symmetric interior joint field values `φ = ![-u, u]` for `N = 3`. -/
def phi4N3SymPhi (u : ℝ) : Fin 2 → ℝ := ![-u, u]

theorem phi4N3SymPhi_def (u : ℝ) : phi4N3SymPhi u = ![-u, u] := rfl

private lemma three_pow_four_sub_ten_sq_add_fifteen_pos (u : ℝ) :
    0 < 3 * u ^ 4 - 10 * u ^ 2 + 15 := by nlinarith [sq_nonneg (u ^ 2 - 5 / 3)]

private lemma three_sq_add_nine_add_eight_pos (u : ℝ) :
    0 < 3 * u ^ 2 + 9 * u + 8 := by nlinarith [sq_nonneg (u + 3 / 2)]

private lemma phi4N3Sym_kinematics (u : ℝ) :
    segWidth (phi4N3SymX u) 0 = phi4N3WidthOut u ∧
      segWidth (phi4N3SymX u) 1 = phi4N3WidthMid u ∧
      segWidth (phi4N3SymX u) 2 = phi4N3WidthOut u ∧
      jointPhi 3 (-1) 1 (phi4N3SymPhi u) 0 = -1 ∧
      jointPhi 3 (-1) 1 (phi4N3SymPhi u) 1 = -u ∧
      jointPhi 3 (-1) 1 (phi4N3SymPhi u) 2 = u ∧
      jointPhi 3 (-1) 1 (phi4N3SymPhi u) 3 = 1 ∧
      segJump (N := 3) (-1) 1 (phi4N3SymPhi u) 0 = 1 - u ∧
      segJump (N := 3) (-1) 1 (phi4N3SymPhi u) 1 = 2 * u ∧
      segJump (N := 3) (-1) 1 (phi4N3SymPhi u) 2 = 1 - u := by
  have hw0 : segWidth (phi4N3SymX u) 0 = phi4N3WidthOut u := by
    rw [segWidth_def]; change phi4N3SymX u 1 - phi4N3SymX u 0 = _; rw [phi4N3SymX_def]; dsimp; ring
  have hw1 : segWidth (phi4N3SymX u) 1 = phi4N3WidthMid u := by
    rw [segWidth_def]; change phi4N3SymX u 2 - phi4N3SymX u 1 = _; rw [phi4N3SymX_def]; dsimp; ring
  have hw2 : segWidth (phi4N3SymX u) 2 = phi4N3WidthOut u := by
    rw [segWidth_def]; change phi4N3SymX u 3 - phi4N3SymX u 2 = _; rw [phi4N3SymX_def]; dsimp; ring
  have hjφ0 := jointPhi_zero 3 (-1) 1 (phi4N3SymPhi u)
  have hjφ1 : jointPhi 3 (-1) 1 (phi4N3SymPhi u) 1 = -u :=
    jointPhi_interior (N := 3) (-1) 1 (phi4N3SymPhi u) 0
  have hjφ2 : jointPhi 3 (-1) 1 (phi4N3SymPhi u) 2 = u :=
    jointPhi_interior (N := 3) (-1) 1 (phi4N3SymPhi u) 1
  have hjφ3 : jointPhi 3 (-1) 1 (phi4N3SymPhi u) 3 = 1 :=
    jointPhi_last (N := 3) (by omega) (-1) 1 (phi4N3SymPhi u)
  refine ⟨hw0, hw1, hw2, hjφ0, hjφ1, hjφ2, hjφ3, ?_, ?_, ?_⟩
  · rw [segJump_def]; exact (congrArg₂ (· - ·) hjφ1 hjφ0).trans (by ring)
  · rw [segJump_def]; exact (congrArg₂ (· - ·) hjφ2 hjφ1).trans (by ring)
  · rw [segJump_def]; exact congrArg₂ (· - ·) hjφ3 hjφ2

/-- **Polynomial reduction of the `N = 3` symmetric static `φ⁴` mech-kink equations**:
for any `u ∈ (0, 1)`, `(phi4N3SymX u, phi4N3SymPhi u)` has strictly ordered joints, satisfies
`k_0^2 = 2(Vcal(-u) - Vcal(-1))/(1 - u)` and `k_1^2 = 2(Vcal(u) - Vcal(-u))/(2 u)`, and solves
`MechEulerLagrange` with `k_0 * k_1 = 2 * phi4Potential u` iff `phi4N3SymPoly u = 0`. -/
theorem phi4N3Sym_static_iff_poly {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let x := phi4N3SymX u
    let φ := phi4N3SymPhi u
    StrictMono x ∧
      segSlope (-1) 1 x φ 0 ^ 2 =
        2 * (phi4Primitive (-u) - phi4Primitive (-1)) / (1 - u) ∧
      segSlope (-1) 1 x φ 1 ^ 2 =
        2 * (phi4Primitive u - phi4Primitive (-u)) / (2 * u) ∧
      ((MechEulerLagrange phi4Potential phi4Primitive (-1) 1 (fun _ ↦ x) (fun _ ↦ φ) ∧
          segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 = 2 * phi4Potential u) ↔
        phi4N3SymPoly u = 0) := by
  intro x φ
  have hqO_pos : 0 < 3 * u ^ 2 + 9 * u + 8 := three_sq_add_nine_add_eight_pos u
  have hqM_pos : 0 < 3 * u ^ 4 - 10 * u ^ 2 + 15 := three_pow_four_sub_ten_sq_add_fifteen_pos u
  have hwO_pos : 0 < phi4N3WidthOut u := by
    rw [phi4N3WidthOut_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hwM_pos : 0 < phi4N3WidthMid u := by
    rw [phi4N3WidthMid_def]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨hw0, hw1, hw2, hjφ0, hjφ1, hjφ2, hjφ3, hj0, hj1, hj2⟩ := phi4N3Sym_kinematics u
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    have hpos : 0 < segWidth x a := by
      rcases ha with rfl | rfl | rfl <;> [rw [hw0]; rw [hw1]; rw [hw2]] <;> assumption
    rw [segWidth_def] at hpos; linarith
  have hx_ne : ∀ a : Fin 3, segWidth x a ≠ 0 := fun a ↦ (segWidth_pos_of_strictMono hx_mono a).ne'
  have hu1_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hu2_pos : 0 < 2 * u := by linarith
  have hk0_sq_alg : segSlope (-1) 1 x φ 0 ^ 2 = (1 - u) ^ 2 * (3 * u ^ 2 + 9 * u + 8) / 15 := by
    rw [segSlope_def, hj0, hw0, div_pow, phi4N3WidthOut_def, Real.sq_sqrt (by positivity)]
    field_simp [hqO_pos.ne']
  have hk1_sq_alg : segSlope (-1) 1 x φ 1 ^ 2 = (3 * u ^ 4 - 10 * u ^ 2 + 15) / 15 := by
    rw [segSlope_def, hj1, hw1, div_pow, phi4N3WidthMid_def, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hu0.ne', hqM_pos.ne']
  have hk2_eq_k0 : segSlope (-1) 1 x φ 2 = segSlope (-1) 1 x φ 0 := by
    rw [segSlope_def, segSlope_def, hj2, hj0, hw2, hw0]
  have hk0_sq_prim : segSlope (-1) 1 x φ 0 ^ 2 =
      2 * (phi4Primitive (-u) - phi4Primitive (-1)) / (1 - u) := by
    rw [hk0_sq_alg, two_mul_phi4Primitive_sub_neg_one (-u)]; field_simp [hu1_pos.ne']; ring
  have hk1_sq_prim : segSlope (-1) 1 x φ 1 ^ 2 =
      2 * (phi4Primitive u - phi4Primitive (-u)) / (2 * u) := by
    rw [hk1_sq_alg, phi4Primitive_def, phi4Primitive_def]; field_simp [hu0.ne']; ring
  have hX_all : ∀ a : Fin 3, (1 / 2 : ℝ) * (segSlope (-1) 1 x φ a) ^ 2 =
      potentialSlopeAvg phi4Potential phi4Primitive (jointPhi 3 (-1) 1 φ a.castSucc)
        (jointPhi 3 (-1) 1 φ a.succ) := fun a ↦ by
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl
    · rw [show (0 : Fin 3).castSucc = 0 from rfl, show (0 : Fin 3).succ = 1 from rfl,
        hjφ0, hjφ1, potentialSlopeAvg_of_ne _ _ (by linarith), hk0_sq_prim,
        show -u - -1 = 1 - u by ring]; field_simp [hu1_pos.ne']
    · rw [show (1 : Fin 3).castSucc = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
        hjφ1, hjφ2, potentialSlopeAvg_of_ne _ _ (by linarith), hk1_sq_prim,
        show u - -u = 2 * u by ring]; field_simp [hu2_pos.ne']
    · rw [show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
        hjφ2, hjφ3, potentialSlopeAvg_of_ne _ _ hu1.ne', hk2_eq_k0, hk0_sq_alg,
        phi4Primitive_def, phi4Primitive_def]; field_simp [hu1_pos.ne']; ring
  have hk0_pos : 0 < segSlope (-1) 1 x φ 0 := by rw [segSlope_def, hj0, hw0]; positivity
  have hk1_pos : 0 < segSlope (-1) 1 x φ 1 := by rw [segSlope_def, hj1, hw1]; positivity
  have hV_pos_u : 0 < phi4Potential u := phi4Potential_pos_on_Ioo u ⟨by linarith, hu1⟩
  have hprod_iff_poly :
      segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 = 2 * phi4Potential u ↔
        phi4N3SymPoly u = 0 := by
    have hident : 225 * (segSlope (-1) 1 x φ 0 ^ 2 * segSlope (-1) 1 x φ 1 ^ 2 -
        (2 * phi4Potential u) ^ 2) = (1 - u) ^ 2 * phi4N3SymPoly u := by
      rw [hk0_sq_alg, hk1_sq_alg, phi4Potential_def, phi4N3SymPoly_def]; ring
    refine ⟨fun hprod ↦ ?_, fun hpoly ↦ ?_⟩
    · have hsq : segSlope (-1) 1 x φ 0 ^ 2 * segSlope (-1) 1 x φ 1 ^ 2 =
          (2 * phi4Potential u) ^ 2 := by
        linear_combination (segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 +
          2 * phi4Potential u) * hprod
      exact (mul_eq_zero.mp (by linarith : (1 - u) ^ 2 * phi4N3SymPoly u = 0)).resolve_left
        (pow_ne_zero 2 hu1_pos.ne')
    · have hsq : (segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1) ^ 2 =
          (2 * phi4Potential u) ^ 2 := by
        rw [mul_pow]; linarith [show (1 - u) ^ 2 * phi4N3SymPoly u = 0 by rw [hpoly, mul_zero]]
      nlinarith [mul_pos hk0_pos hk1_pos]
  refine ⟨hx_mono, hk0_sq_prim, hk1_sq_prim, ?_⟩
  rw [← hprod_iff_poly]
  refine ⟨fun h ↦ h.2, fun hprod ↦ ⟨(mechEulerLagrange_const_iff
    phi4Potential phi4Primitive (-1) 1 x φ).mpr ⟨?_, ?_⟩, hprod⟩⟩
  · exact (mechStaticForceX_iff phi4Potential phi4Primitive (-1) 1 hx_ne φ).mpr hX_all
  · intro b
    have hj0_ne : segJump (N := 3) (-1) 1 φ 0 ≠ 0 := by rw [hj0]; exact hu1_pos.ne'
    have hj1_ne : segJump (N := 3) (-1) 1 φ 1 ≠ 0 := by rw [hj1]; exact hu2_pos.ne'
    have hj2_ne : segJump (N := 3) (-1) 1 φ 2 ≠ 0 := by rw [hj2]; exact hu1_pos.ne'
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · rw [mechStaticForcePhi_eq contDiff_phi4Potential hasDerivAt_phi4Primitive (-1) 1
        hx_ne φ 0 hj0_ne hj1_ne (hX_all 0) (hX_all 1),
        show (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 from rfl,
        show (⟨(0 : Fin 2).1 + 1, by omega⟩ : Fin 3) = 1 from rfl,
        show φ 0 = -u from rfl, phi4Potential_even]
      field_simp [hk0_pos.ne', hk1_pos.ne']
      linear_combination -(segSlope (-1) 1 x φ 0 - segSlope (-1) 1 x φ 1) * hprod
    · rw [mechStaticForcePhi_eq contDiff_phi4Potential hasDerivAt_phi4Primitive (-1) 1
        hx_ne φ 1 hj1_ne hj2_ne (hX_all 1) (hX_all 2),
        show (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 from rfl,
        show (⟨(1 : Fin 2).1 + 1, by omega⟩ : Fin 3) = 2 from rfl,
        show φ 1 = u from rfl, hk2_eq_k0]
      field_simp [hk0_pos.ne', hk1_pos.ne']
      linear_combination -(segSlope (-1) 1 x φ 1 - segSlope (-1) 1 x φ 0) * hprod

private lemma phi4N3Sym_energy_sq_bounds {u : ℝ} (huL : 69 / 100 ≤ u) (huR : u ≤ 7 / 10) :
    (80 / 3 : ℝ) <
      4 * (1 - u) ^ 4 * (3 * u ^ 2 + 9 * u + 8) +
        4 * u ^ 2 * (3 * u ^ 4 - 10 * u ^ 2 + 15) +
        120 * u * (1 - u) * (1 - u ^ 2) ^ 2 ∧
    4 * (1 - u) ^ 4 * (3 * u ^ 2 + 9 * u + 8) +
        4 * u ^ 2 * (3 * u ^ 4 - 10 * u ^ 2 + 15) +
        120 * u * (1 - u) * (1 - u ^ 2) ^ 2 < 15 * phi4N2Energy ^ 2 := by
  have hu0 : 0 ≤ u := by linarith
  have h1mu0 : 0 ≤ 1 - u := by linarith
  have hu_sq : (69 / 100 : ℝ) ^ 2 ≤ u ^ 2 ∧ u ^ 2 ≤ (7 / 10 : ℝ) ^ 2 :=
    ⟨pow_le_pow_left₀ (by norm_num) huL 2, pow_le_pow_left₀ hu0 huR 2⟩
  have hu_p4 : (69 / 100 : ℝ) ^ 4 ≤ u ^ 4 ∧ u ^ 4 ≤ (7 / 10 : ℝ) ^ 4 :=
    ⟨pow_le_pow_left₀ (by norm_num) huL 4, pow_le_pow_left₀ hu0 huR 4⟩
  have h1mu_p4 : (3 / 10 : ℝ) ^ 4 ≤ (1 - u) ^ 4 ∧ (1 - u) ^ 4 ≤ (31 / 100 : ℝ) ^ 4 :=
    ⟨pow_le_pow_left₀ (by norm_num) (by linarith) 4, pow_le_pow_left₀ h1mu0 (by linarith) 4⟩
  have h1mu2_sq :
      (1 - (7 / 10 : ℝ) ^ 2) ^ 2 ≤ (1 - u ^ 2) ^ 2 ∧
        (1 - u ^ 2) ^ 2 ≤ (1 - (69 / 100 : ℝ) ^ 2) ^ 2 :=
    ⟨pow_le_pow_left₀ (by norm_num) (by linarith [hu_sq.2]) 2,
      pow_le_pow_left₀ (by linarith [hu_sq.2]) (by linarith [hu_sq.1]) 2⟩
  have hlow1 : 4 * (3 / 10 : ℝ) ^ 4 * 15 ≤ 4 * (1 - u) ^ 4 * (3 * u ^ 2 + 9 * u + 8) :=
    mul_le_mul (by linarith [h1mu_p4.1]) (by linarith [hu_sq.1]) (by norm_num) (by positivity)
  have hlow2 : 4 * (69 / 100 : ℝ) ^ 2 * (3 * (69 / 100 : ℝ) ^ 4 - 10 * (7 / 10 : ℝ) ^ 2 + 15) ≤
      4 * u ^ 2 * (3 * u ^ 4 - 10 * u ^ 2 + 15) :=
    mul_le_mul (by linarith [hu_sq.1]) (by linarith [hu_p4.1, hu_sq.2])
      (by norm_num) (by positivity)
  have hlow3 : 120 * (69 / 100 : ℝ) * (3 / 10) * (1 - (7 / 10 : ℝ) ^ 2) ^ 2 ≤
      120 * u * (1 - u) * (1 - u ^ 2) ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith : (3 / 10 : ℝ) ≤ 1 - u)
      (by norm_num) (by positivity)) h1mu2_sq.1 (by norm_num) (by positivity)
  have hup1 : 4 * (1 - u) ^ 4 * (3 * u ^ 2 + 9 * u + 8) ≤ 4 * (31 / 100 : ℝ) ^ 4 * 16 :=
    mul_le_mul (by linarith [h1mu_p4.2]) (by linarith [hu_sq.2])
      (three_sq_add_nine_add_eight_pos u).le (by norm_num)
  have hup2 : 4 * u ^ 2 * (3 * u ^ 4 - 10 * u ^ 2 + 15) ≤
      4 * (7 / 10 : ℝ) ^ 2 * (3 * (7 / 10 : ℝ) ^ 4 - 10 * (69 / 100 : ℝ) ^ 2 + 15) :=
    mul_le_mul (by linarith [hu_sq.2]) (by linarith [hu_p4.2, hu_sq.1])
      (three_pow_four_sub_ten_sq_add_fifteen_pos u).le (by norm_num)
  have hup3 : 120 * u * (1 - u) * (1 - u ^ 2) ^ 2 ≤
      120 * (7 / 10 : ℝ) * (31 / 100) * (1 - (69 / 100 : ℝ) ^ 2) ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) h1mu0 (by norm_num))
      h1mu2_sq.2 (sq_nonneg _) (by norm_num)
  exact ⟨by linarith [hlow1, hlow2, hlow3],
    by rw [phi4N2Energy_sq]; linarith [hup1, hup2, hup3, sqrt_3865_bounds.2]⟩

private lemma phi4N3Sym_energy_bounds_of_slopes {u k₀ k₁ E : ℝ}
    (huL : 69 / 100 ≤ u) (huR : u ≤ 7 / 10) (hk0 : 0 < k₀) (hk1 : 0 < k₁)
    (hE : E = 2 * (1 - u) * k₀ + 2 * u * k₁)
    (hk0_sq : k₀ ^ 2 = (1 - u) ^ 2 * (3 * u ^ 2 + 9 * u + 8) / 15)
    (hk1_sq : k₁ ^ 2 = (3 * u ^ 4 - 10 * u ^ 2 + 15) / 15)
    (hprod : k₀ * k₁ = (1 - u ^ 2) ^ 2) :
    (4 / 3 : ℝ) < E ∧ E < phi4N2Energy := by
  obtain ⟨hb_low, hb_high⟩ := phi4N3Sym_energy_sq_bounds huL huR
  have hE_pos : 0 < E := by
    rw [hE]; exact add_pos (mul_pos (by linarith) hk0) (mul_pos (by linarith) hk1)
  have hEn_pos : 0 < phi4N2Energy := by linarith [phi4N2Energy_bounds.1]
  have h15E_sq : 15 * E ^ 2 =
      4 * (1 - u) ^ 4 * (3 * u ^ 2 + 9 * u + 8) +
        4 * u ^ 2 * (3 * u ^ 4 - 10 * u ^ 2 + 15) +
        120 * u * (1 - u) * (1 - u ^ 2) ^ 2 := by
    rw [hE]
    linear_combination 60 * (1 - u) ^ 2 * hk0_sq + 60 * u ^ 2 * hk1_sq + 120 * u * (1 - u) * hprod
  exact ⟨by nlinarith [show (4 / 3 : ℝ) ^ 2 < E ^ 2 by linarith],
    by nlinarith [show E ^ 2 < phi4N2Energy ^ 2 by linarith]⟩

/-- **Existence and strict static energy hierarchy of the `N = 3` symmetric `φ⁴` mech-kink**:
there exists `u ∈ (0, 1)` solving `phi4N3SymPoly u = 0` such that `(phi4N3SymX u, phi4N3SymPhi u)`
is a strictly ordered static solution of `MechEulerLagrange` for `phi4Potential` whose static
energy satisfies `4 / 3 < E_{N=3} < phi4N2Energy < √(32 / 15)`. -/
theorem exists_phi4N3_symmetric_static_kink :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      phi4N3SymPoly u = 0 ∧
      StrictMono (phi4N3SymX u) ∧
      MechEulerLagrange phi4Potential phi4Primitive (-1) 1
        (fun _ ↦ phi4N3SymX u) (fun _ ↦ phi4N3SymPhi u) ∧
      (4 / 3 : ℝ) <
        mechEnergy phi4Potential phi4Primitive (-1) 1
          (phi4N3SymX u) 0 (phi4N3SymPhi u) 0 ∧
      mechEnergy phi4Potential phi4Primitive (-1) 1
          (phi4N3SymX u) 0 (phi4N3SymPhi u) 0 < phi4N2Energy ∧
      phi4N2Energy < Real.sqrt (32 / 15) := by
  have hcont : Continuous phi4N3SymPoly := by rw [funext phi4N3SymPoly_def]; fun_prop
  have hmem : (0 : ℝ) ∈ phi4N3SymPoly '' Set.Icc (69 / 100 : ℝ) (7 / 10) :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn
      ⟨by rw [phi4N3SymPoly_def]; norm_num, by rw [phi4N3SymPoly_def]; norm_num⟩
  rcases hmem with ⟨u, ⟨huL, huR⟩, hpoly⟩
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  obtain ⟨hx_mono, hk0_prim, hk1_prim, hstat_iff⟩ := phi4N3Sym_static_iff_poly hu0 hu1
  obtain ⟨heom, hprod⟩ := hstat_iff.mpr hpoly
  obtain ⟨hw0, _, hw2, _, _, _, _, hj0, hj1, hj2⟩ := phi4N3Sym_kinematics u
  have hx_ne : ∀ a : Fin 3, segWidth (phi4N3SymX u) a ≠ 0 := fun a ↦
    (segWidth_pos_of_strictMono hx_mono a).ne'
  have hX := (mechStaticForceX_iff phi4Potential phi4Primitive (-1) 1 hx_ne (phi4N3SymPhi u)).mp
    ((mechEulerLagrange_const_iff phi4Potential phi4Primitive (-1) 1
      (phi4N3SymX u) (phi4N3SymPhi u)).mp heom).1
  have hk2_eq_k0 : segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 2 =
      segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 0 := by
    rw [segSlope_def, segSlope_def, hj2, hj0, hw2, hw0]
  have hE_eq : mechEnergy phi4Potential phi4Primitive (-1) 1
      (phi4N3SymX u) 0 (phi4N3SymPhi u) 0 =
      2 * (1 - u) * segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 0 +
        2 * u * segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 1 := by
    rw [mechStaticEnergy_eq_sum phi4Potential phi4Primitive (-1) 1 (phi4N3SymX u)
      (phi4N3SymPhi u) hX, Fin.sum_univ_three, hj0, hj1, hj2, hk2_eq_k0]
    ring
  have hk0_pos : 0 < segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 0 := by
    rw [segSlope_def, hj0]; exact div_pos (by linarith) (segWidth_pos_of_strictMono hx_mono 0)
  have hk1_pos : 0 < segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 1 := by
    rw [segSlope_def, hj1]; exact div_pos (by linarith) (segWidth_pos_of_strictMono hx_mono 1)
  have hk0_sq : segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 0 ^ 2 =
      (1 - u) ^ 2 * (3 * u ^ 2 + 9 * u + 8) / 15 := by
    rw [hk0_prim, two_mul_phi4Primitive_sub_neg_one (-u)]
    field_simp [show 1 - u ≠ 0 by linarith]; ring
  have hk1_sq : segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 1 ^ 2 =
      (3 * u ^ 4 - 10 * u ^ 2 + 15) / 15 := by
    rw [hk1_prim, phi4Primitive_def, phi4Primitive_def]; field_simp [hu0.ne']; ring
  have hprod' : segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 0 *
      segSlope (-1) 1 (phi4N3SymX u) (phi4N3SymPhi u) 1 = (1 - u ^ 2) ^ 2 := by
    rw [hprod, phi4Potential_def]; ring
  obtain ⟨hE1, hE2⟩ := phi4N3Sym_energy_bounds_of_slopes huL huR hk0_pos hk1_pos hE_eq
    hk0_sq hk1_sq hprod'
  exact ⟨u, ⟨hu0, hu1⟩, hpoly, hx_mono, heom, hE1, hE2, phi4N2Energy_bounds.2⟩

end Phi4N3Symmetric

end
end Papers.arxiv_2202_05675
