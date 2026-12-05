module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanyukta Deshpande, Lavanya Marla, Alan
   Scheller-Wolf, Siddharth Prakash Singh, "Capacity Management in a Pandemic with Endogenous
   Patient Choices and Flows", arXiv:2207.05016 (v1), https://arxiv.org/abs/2207.05016. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2207_05016.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Combination Polytopes for Combinations 9–16 (`arXiv:2207.05016`)

Formalizes the linear feasibility reformulation from Section 4.2 (`thm: 9to16space`) of
Deshpande, Marla, Scheller-Wolf, and Singh (`arXiv:2207.05016v1`): `(mu, H)` coordinate maps
(`stateToVec`, `vecToState`), linear equations `combEqLin` and slack inequalities `combSlackLin`,
the equivalence between `Combination.IsFeasibleIn` (with full capacity) and `combPolytope`, and
the verification that `combClosedPolytope` is a `TauCeti.polyhedron`, `TauCeti.IsConvexPolyhedron`,
and (when nonempty) `Convex.IsCompactPolyhedron`.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ### Combination Flags, `(mu, H)` Coordinates, and Linear Objective -/

namespace Combination
/-- Combinations `9` through `16` have `alpha_2^E = 0` and linear feasible polytopes. -/
def IsLinComb (c : Combination) : Prop := 9 ≤ c.toNat
lemma isLinComb_def (c : Combination) : c.IsLinComb ↔ 9 ≤ c.toNat := by rfl
@[simp] lemma isLinComb_iff (c : Combination) :
    c.IsLinComb ↔ c = .c9 ∨ c = .c10 ∨ c = .c11 ∨ c = .c12 ∨
      c = .c13 ∨ c = .c14 ∨ c = .c15 ∨ c = .c16 := by cases c <;> simp [isLinComb_def]
/-- `true` for Combinations `9`–`12` (`alpha_1^E = 1`, `alpha_3^E ∈ [0, 1)`). -/
def isHpedFull : Combination → Bool
  | .c9 | .c10 | .c11 | .c12 => true
  | _ => false
lemma isHpedFull_def (c : Combination) :
    c.isHpedFull = match c with | .c9 | .c10 | .c11 | .c12 => true | _ => false := by
  cases c <;> rfl
/-- `true` for Combinations with full COVID Clinic (`alpha^C = 1`). -/
def isCFull : Combination → Bool
  | .c9 | .c11 | .c13 | .c15 => true
  | _ => false
lemma isCFull_def (c : Combination) :
    c.isCFull = match c with | .c9 | .c11 | .c13 | .c15 => true | _ => false := by
  cases c <;> rfl
/-- `true` for Combinations with full Non-COVID Clinic (`alpha^N = 1`). -/
def isNFull : Combination → Bool
  | .c9 | .c10 | .c13 | .c14 => true
  | _ => false
lemma isNFull_def (c : Combination) :
    c.isNFull = match c with | .c9 | .c10 | .c13 | .c14 => true | _ => false := by
  cases c <;> rfl
lemma isHpedFull_eq_true (c : Combination) :
    c.isHpedFull = true ↔ c = .c9 ∨ c = .c10 ∨ c = .c11 ∨ c = .c12 := by
  cases c <;> simp [isHpedFull]
lemma isCFull_eq_true (c : Combination) :
    c.isCFull = true ↔ c = .c9 ∨ c = .c11 ∨ c = .c13 ∨ c = .c15 := by cases c <;> simp [isCFull]
lemma isNFull_eq_true (c : Combination) :
    c.isNFull = true ↔ c = .c9 ∨ c = .c10 ∨ c = .c13 ∨ c = .c14 := by cases c <;> simp [isNFull]
end Combination

/-- Projection of `FluidState` onto `(muE1, muE23, muC, muN, h1, h2C, h2N, h3) : Fin 8 → ℝ`. -/
def stateToVec (x : FluidState) : Fin 8 → ℝ :=
  ![x.muE1, x.muE23, x.muC, x.muN, x.h1, x.h2C, x.h2N, x.h3]
lemma stateToVec_def (x : FluidState) :
    stateToVec x = ![x.muE1, x.muE23, x.muC, x.muN, x.h1, x.h2C, x.h2N, x.h3] := by rfl
@[simp] lemma stateToVec_0 (x : FluidState) : stateToVec x 0 = x.muE1 := by rfl
@[simp] lemma stateToVec_1 (x : FluidState) : stateToVec x 1 = x.muE23 := by rfl
@[simp] lemma stateToVec_2 (x : FluidState) : stateToVec x 2 = x.muC := by rfl
@[simp] lemma stateToVec_3 (x : FluidState) : stateToVec x 3 = x.muN := by rfl
@[simp] lemma stateToVec_4 (x : FluidState) : stateToVec x 4 = x.h1 := by rfl
@[simp] lemma stateToVec_5 (x : FluidState) : stateToVec x 5 = x.h2C := by rfl
@[simp] lemma stateToVec_6 (x : FluidState) : stateToVec x 6 = x.h2N := by rfl
@[simp] lemma stateToVec_7 (x : FluidState) : stateToVec x 7 = x.h3 := by rfl

/-- Reconstruct a `FluidState` for `c ∈ {c9..c16}` from `(mu, H) : Fin 8 → ℝ`. -/
noncomputable def vecToState (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ) :
    FluidState :=
  let qC := if c.isCFull then 0 else v 2 * P.tauC
  let qN := if c.isNFull then 0 else v 3 * P.tauN
  { aE1 := if c.isHpedFull then 1 else v 0 / (P.lam1 + P.b1 * v 4 + (qC + qN) * P.d21)
    aE2 := 0, aE3 := if c.isHpedFull then v 1 / (P.lam3 + P.b3 * v 7) else 0
    aC := if c.isCFull then 1 else v 2 / (P.lam2 * P.pc + P.b2 * v 5)
    aN := if c.isNFull then 1 else v 3 / (P.lam2 * (1 - P.pc) + P.b2 * v 6)
    muE1 := v 0, muE23 := v 1, muC := v 2, muN := v 3
    qE1 := if c.isHpedFull then 0 else v 0 * P.tauE1
    qE23 := if c.isHpedFull then v 1 * P.tauE3 else 0
    qC := qC, qN := qN, h1 := v 4, h2C := v 5, h2N := v 6, h3 := v 7 }

section VecToState
variable (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ)
@[simp] lemma vecToState_muE1 : (vecToState P c v).muE1 = v 0 := by rfl
@[simp] lemma vecToState_muE23 : (vecToState P c v).muE23 = v 1 := by rfl
@[simp] lemma vecToState_muC : (vecToState P c v).muC = v 2 := by rfl
@[simp] lemma vecToState_muN : (vecToState P c v).muN = v 3 := by rfl
@[simp] lemma vecToState_h1 : (vecToState P c v).h1 = v 4 := by rfl
@[simp] lemma vecToState_h2C : (vecToState P c v).h2C = v 5 := by rfl
@[simp] lemma vecToState_h2N : (vecToState P c v).h2N = v 6 := by rfl
@[simp] lemma vecToState_h3 : (vecToState P c v).h3 = v 7 := by rfl
@[simp] lemma vecToState_aE2 : (vecToState P c v).aE2 = 0 := by rfl
lemma vecToState_qC : (vecToState P c v).qC = if c.isCFull then 0 else v 2 * P.tauC := by rfl
lemma vecToState_qN : (vecToState P c v).qN = if c.isNFull then 0 else v 3 * P.tauN := by rfl
lemma vecToState_qE1 :
    (vecToState P c v).qE1 = if c.isHpedFull then 0 else v 0 * P.tauE1 := by rfl
lemma vecToState_qE23 :
    (vecToState P c v).qE23 = if c.isHpedFull then v 1 * P.tauE3 else 0 := by rfl
lemma vecToState_aE1 : (vecToState P c v).aE1 = if c.isHpedFull then 1 else v 0 /
    (P.lam1 + P.b1 * v 4 + ((vecToState P c v).qC + (vecToState P c v).qN) * P.d21) := by rfl
lemma vecToState_aE3 : (vecToState P c v).aE3 =
    if c.isHpedFull then v 1 / (P.lam3 + P.b3 * v 7) else 0 := by rfl
lemma vecToState_aC : (vecToState P c v).aC =
    if c.isCFull then 1 else v 2 / (P.lam2 * P.pc + P.b2 * v 5) := by rfl
lemma vecToState_aN : (vecToState P c v).aN =
    if c.isNFull then 1 else v 3 / (P.lam2 * (1 - P.pc) + P.b2 * v 6) := by rfl
@[simp] lemma stateToVec_vecToState : stateToVec (vecToState P c v) = v := by
  ext i; fin_cases i <;> rfl
end VecToState

/-- Linear objective functional on `Fin 8 → ℝ` matching `objective P (vecToState P c v)`. -/
def objDual (P : HospitalParams) : Module.Dual ℝ (Fin 8 → ℝ) where
  toFun v := (P.d10 + P.s1 * P.sig1) * v 4 + P.s2 * P.sig2 * v 5 +
    P.s2 * P.sig2 * v 6 + P.s3 * P.sig3 * v 7
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp] lemma objDual_apply (P : HospitalParams) (v : Fin 8 → ℝ) :
    objDual P v = (P.d10 + P.s1 * P.sig1) * v 4 + P.s2 * P.sig2 * v 5 +
      P.s2 * P.sig2 * v 6 + P.s3 * P.sig3 * v 7 := by rfl
lemma objDual_stateToVec (P : HospitalParams) (x : FluidState) :
    objDual P (stateToVec x) = objective P x := by rw [objective_def]; rfl
lemma objDual_vecToState (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ) :
    objDual P v = objective P (vecToState P c v) := by
  rw [← objDual_stateToVec, stateToVec_vecToState]

/-! ### Linear Equations, Slack Inequalities, and Polytope Representation -/

private lemma fin8_forall {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i :=
  fun i ↦ by fin_cases i <;> assumption
private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i <;> assumption
lemma tauN_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.tauN := by
  rw [HospitalParams.tauN_def, ← HospitalParams.tauC_def]; exact hP.tauC_pos
private def lin8 (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) : Module.Dual ℝ (Fin 8 → ℝ) where
  toFun v := c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 +
    c4 * v 4 + c5 * v 5 + c6 * v 6 + c7 * v 7
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp] private lemma lin8_apply (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) (v : Fin 8 → ℝ) :
    lin8 c0 c1 c2 c3 c4 c5 c6 c7 v = c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 +
      c4 * v 4 + c5 * v 5 + c6 * v 6 + c7 * v 7 := rfl
lemma repoMulVec_vec_0 (P : HospitalParams) (a b c d : ℝ) :
    (repoMatrixFree P *ᵥ ![a, b, c, d]) 0 =
      (P.sig1 + P.d12 + P.d10) * a - P.d21 * b - P.d21 * c := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
lemma repoMulVec_vec_1 (P : HospitalParams) (a b c d : ℝ) :
    (repoMatrixFree P *ᵥ ![a, b, c, d]) 1 =
      -P.d12 * P.pc * a + (P.sig2 + P.d23 + P.d21) * b - P.d32 * P.pc * d := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
lemma repoMulVec_vec_2 (P : HospitalParams) (a b c d : ℝ) :
    (repoMatrixFree P *ᵥ ![a, b, c, d]) 2 = -P.d12 * (1 - P.pc) * a +
      (P.sig2 + P.d23 + P.d21) * c - P.d32 * (1 - P.pc) * d := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
lemma repoMulVec_vec_3 (P : HospitalParams) (a b c d : ℝ) :
    (repoMatrixFree P *ᵥ ![a, b, c, d]) 3 =
      -P.d23 * b - P.d23 * c + (P.d32 + P.d34 + P.sig3) * d := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- The 8 linear equality functionals defining combination `c ∈ {c9..c16}` in `Fin 8 → ℝ`. -/
noncomputable def combEqLin (P : HospitalParams) (c : Combination) :
    Fin 8 → Module.Dual ℝ (Fin 8 → ℝ)
  | 0 => lin8 1 0 (if c.isCFull then 0 else -(P.tauC * P.d21))
      (if c.isNFull then 0 else -(P.tauN * P.d21)) (repoMatrixFree P 0 0)
      (repoMatrixFree P 0 1) (repoMatrixFree P 0 2) (repoMatrixFree P 0 3)
  | 1 => lin8 0 0 1 0 (repoMatrixFree P 1 0) (repoMatrixFree P 1 1)
      (repoMatrixFree P 1 2) (repoMatrixFree P 1 3)
  | 2 => lin8 0 0 0 1 (repoMatrixFree P 2 0) (repoMatrixFree P 2 1)
      (repoMatrixFree P 2 2) (repoMatrixFree P 2 3)
  | 3 => lin8 0 1 0 0 (repoMatrixFree P 3 0) (repoMatrixFree P 3 1)
      (repoMatrixFree P 3 2) (repoMatrixFree P 3 3)
  | 4 => lin8 1 1 1 1 0 0 0 0
  | 5 => if c.isHpedFull then lin8 1 0 (if c.isCFull then 0 else -(P.tauC * P.d21))
      (if c.isNFull then 0 else -(P.tauN * P.d21)) (-P.b1) 0 0 0 else lin8 0 1 0 0 0 0 0 0
  | 6 => if c.isCFull then lin8 0 0 1 0 0 (-P.b2) 0 0 else 0
  | 7 => if c.isNFull then lin8 0 0 0 1 0 0 (-P.b2) 0 else 0

section CombAccess
variable (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ)
lemma combEqLin_0 : combEqLin P c 0 v = v 0 + (if c.isCFull then 0 else -(P.tauC * P.d21)) *
    v 2 + (if c.isNFull then 0 else -(P.tauN * P.d21)) * v 3 +
    (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 0 := by
  rw [repoMulVec_vec_0]; simp [combEqLin]; ring
lemma combEqLin_1 : combEqLin P c 1 v = v 2 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 1 := by
  rw [repoMulVec_vec_1]; simp [combEqLin]; ring
lemma combEqLin_2 : combEqLin P c 2 v = v 3 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 2 := by
  rw [repoMulVec_vec_2]; simp [combEqLin]; ring
lemma combEqLin_3 : combEqLin P c 3 v = v 1 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 3 := by
  rw [repoMulVec_vec_3]; simp [combEqLin]; ring
lemma combEqLin_4 : combEqLin P c 4 v = v 0 + v 1 + v 2 + v 3 := by simp [combEqLin]
lemma combEqLin_5 : combEqLin P c 5 v = if c.isHpedFull then v 0 +
    (if c.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
    (if c.isNFull then 0 else -(P.tauN * P.d21)) * v 3 - P.b1 * v 4 else v 1 := by
  dsimp [combEqLin]; split_ifs <;> simp; all_goals ring
lemma combEqLin_6 : combEqLin P c 6 v = if c.isCFull then v 2 - P.b2 * v 5 else 0 := by
  dsimp [combEqLin]; split_ifs <;> simp; ring
lemma combEqLin_7 : combEqLin P c 7 v = if c.isNFull then v 3 - P.b2 * v 6 else 0 := by
  dsimp [combEqLin]; split_ifs <;> simp; ring
lemma combEqLin_6_eq_zero {P : HospitalParams} {c : Combination} (h : c.isCFull = false) :
    combEqLin P c 6 = 0 := LinearMap.ext fun v ↦ by rw [combEqLin_6, h]; simp
lemma combEqLin_7_eq_zero {P : HospitalParams} {c : Combination} (h : c.isNFull = false) :
    combEqLin P c 7 = 0 := LinearMap.ext fun v ↦ by rw [combEqLin_7, h]; simp
end CombAccess

/-- Right-hand side constants corresponding to `combEqLin P c`. -/
def combEqRhs (P : HospitalParams) (Gam : ℝ) (c : Combination) : Fin 8 → ℝ
  | 0 => P.lam1 | 1 => P.lam2 * P.pc | 2 => P.lam2 * (1 - P.pc) | 3 => P.lam3 | 4 => Gam
  | 5 => if c.isHpedFull then P.lam1 else 0
  | 6 => if c.isCFull then P.lam2 * P.pc else 0
  | 7 => if c.isNFull then P.lam2 * (1 - P.pc) else 0

@[simp] lemma combEqRhs_0 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 0 = P.lam1 := by rfl
@[simp] lemma combEqRhs_1 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 1 = P.lam2 * P.pc := by rfl
@[simp] lemma combEqRhs_2 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 2 = P.lam2 * (1 - P.pc) := by rfl
@[simp] lemma combEqRhs_3 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 3 = P.lam3 := by rfl
@[simp] lemma combEqRhs_4 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 4 = Gam := by rfl
@[simp] lemma combEqRhs_5 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 5 = if c.isHpedFull then P.lam1 else 0 := by rfl
@[simp] lemma combEqRhs_6 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 6 = if c.isCFull then P.lam2 * P.pc else 0 := by rfl
@[simp] lemma combEqRhs_7 (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combEqRhs P Gam c 7 = if c.isNFull then P.lam2 * (1 - P.pc) else 0 := by rfl

/-- The 3 slack upper-bound functionals `(alpha_f ≤ 1)` written as `b ≤ f v`. -/
noncomputable def combSlackLin (P : HospitalParams) (c : Combination) :
    Fin 3 → Module.Dual ℝ (Fin 8 → ℝ)
  | 0 => if c.isHpedFull then lin8 0 (-1) 0 0 0 0 0 P.b3
    else lin8 (-1) 0 (if c.isCFull then 0 else P.tauC * P.d21)
      (if c.isNFull then 0 else P.tauN * P.d21) P.b1 0 0 0
  | 1 => if c.isCFull then 0 else lin8 0 0 (-1) 0 0 P.b2 0 0
  | 2 => if c.isNFull then 0 else lin8 0 0 0 (-1) 0 0 P.b2 0

section SlackAccess
variable (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ)
lemma combSlackLin_0 : combSlackLin P c 0 v = if c.isHpedFull then P.b3 * v 7 - v 1 else
    P.b1 * v 4 + (if c.isCFull then 0 else P.tauC * P.d21) * v 2 +
      (if c.isNFull then 0 else P.tauN * P.d21) * v 3 - v 0 := by
  dsimp [combSlackLin]; split_ifs <;> simp; all_goals ring
lemma combSlackLin_1 : combSlackLin P c 1 v = if c.isCFull then 0 else P.b2 * v 5 - v 2 := by
  dsimp [combSlackLin]; split_ifs <;> simp; ring
lemma combSlackLin_2 : combSlackLin P c 2 v = if c.isNFull then 0 else P.b2 * v 6 - v 3 := by
  dsimp [combSlackLin]; split_ifs <;> simp; ring
end SlackAccess

/-- Lower bounds corresponding to `combSlackLin P c` (`-1` for non-slack rows). -/
def combSlackRhs (P : HospitalParams) (c : Combination) : Fin 3 → ℝ
  | 0 => if c.isHpedFull then -P.lam3 else -P.lam1
  | 1 => if c.isCFull then -1 else -(P.lam2 * P.pc)
  | 2 => if c.isNFull then -1 else -(P.lam2 * (1 - P.pc))
lemma combSlackRhs_0 (P : HospitalParams) (c : Combination) :
    combSlackRhs P c 0 = if c.isHpedFull then -P.lam3 else -P.lam1 := by rfl
lemma combSlackRhs_1 (P : HospitalParams) (c : Combination) :
    combSlackRhs P c 1 = if c.isCFull then -1 else -(P.lam2 * P.pc) := by rfl
lemma combSlackRhs_2 (P : HospitalParams) (c : Combination) :
    combSlackRhs P c 2 = if c.isNFull then -1 else -(P.lam2 * (1 - P.pc)) := by rfl

/-- Closed linear relaxation polytope for combination `c ∈ {c9..c16}` (`alpha_f ≤ 1`). -/
def combClosedPolytope (P : HospitalParams) (Gam : ℝ) (c : Combination) : Set (Fin 8 → ℝ) :=
  {v | (∀ i : Fin 8, combEqLin P c i v = combEqRhs P Gam c i) ∧
    (∀ i : Fin 8, 0 ≤ v i) ∧ (∀ k : Fin 3, combSlackRhs P c k ≤ combSlackLin P c k v)}
/-- Strict linear feasible region for combination `c ∈ {c9..c16}` (`alpha_f < 1`). -/
def combPolytope (P : HospitalParams) (Gam : ℝ) (c : Combination) : Set (Fin 8 → ℝ) :=
  {v | (∀ i : Fin 8, combEqLin P c i v = combEqRhs P Gam c i) ∧
    (∀ i : Fin 8, 0 ≤ v i) ∧ (∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v)}
lemma mem_combClosedPolytope_iff {P : HospitalParams} {Gam : ℝ} {c : Combination}
    {v : Fin 8 → ℝ} : v ∈ combClosedPolytope P Gam c ↔
      (∀ i : Fin 8, combEqLin P c i v = combEqRhs P Gam c i) ∧
      (∀ i : Fin 8, 0 ≤ v i) ∧ (∀ k : Fin 3, combSlackRhs P c k ≤ combSlackLin P c k v) := by
  rfl
lemma mem_combPolytope_iff {P : HospitalParams} {Gam : ℝ} {c : Combination} {v : Fin 8 → ℝ} :
    v ∈ combPolytope P Gam c ↔
      (∀ i : Fin 8, combEqLin P c i v = combEqRhs P Gam c i) ∧
      (∀ i : Fin 8, 0 ≤ v i) ∧ (∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v) := by
  rfl
lemma combPolytope_subset_closed (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combPolytope P Gam c ⊆ combClosedPolytope P Gam c :=
  fun _ ⟨heq, hnn, hlt⟩ ↦ ⟨heq, hnn, fun k ↦ (hlt k).le⟩

/-- Index type for the half-space presentation of `combClosedPolytope`. -/
abbrev PolyIneqIdx : Type := (Fin 8 × Bool) ⊕ Fin 8 ⊕ Fin 3
/-- Dual functionals for the `TauCeti.polyhedron` presentation of `combClosedPolytope`. -/
noncomputable def combPolyDual (P : HospitalParams) (c : Combination) :
    PolyIneqIdx → Module.Dual ℝ (Fin 8 → ℝ)
  | .inl (i, true) => combEqLin P c i | .inl (i, false) => -combEqLin P c i
  | .inr (.inl i) => LinearMap.proj i | .inr (.inr k) => combSlackLin P c k
/-- Right-hand side lower bounds for `TauCeti.polyhedron (combPolyDual P c)`. -/
def combPolyRhs (P : HospitalParams) (Gam : ℝ) (c : Combination) : PolyIneqIdx → ℝ
  | .inl (i, true) => combEqRhs P Gam c i | .inl (i, false) => -combEqRhs P Gam c i
  | .inr (.inl _) => 0 | .inr (.inr k) => combSlackRhs P c k

theorem combClosedPolytope_eq_polyhedron (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combClosedPolytope P Gam c = TauCeti.polyhedron (combPolyDual P c) (combPolyRhs P Gam c) := by
  ext v; rw [mem_combClosedPolytope_iff, TauCeti.mem_polyhedron]; constructor
  · rintro ⟨heq, hnn, hsl⟩ (⟨i, true | false⟩ | i | k) <;> simp [combPolyDual, combPolyRhs, *]
  · intro hj; refine ⟨fun i ↦ le_antisymm ?_ (hj (.inl (i, true))), fun i ↦ hj (.inr (.inl i)),
      fun k ↦ hj (.inr (.inr k))⟩
    have hneg := hj (.inl (i, false)); simp [combPolyDual, combPolyRhs] at hneg; linarith

@[simp] lemma combPolyDual_inl_true (P : HospitalParams) (c : Combination) (i : Fin 8) :
    combPolyDual P c (.inl (i, true)) = combEqLin P c i := by rfl
@[simp] lemma combPolyDual_inl_false (P : HospitalParams) (c : Combination) (i : Fin 8) :
    combPolyDual P c (.inl (i, false)) = -combEqLin P c i := by rfl
@[simp] lemma combPolyDual_inr_inl (P : HospitalParams) (c : Combination) (i : Fin 8) :
    combPolyDual P c (.inr (.inl i)) = LinearMap.proj i := by rfl
@[simp] lemma combPolyDual_inr_inr (P : HospitalParams) (c : Combination) (k : Fin 3) :
    combPolyDual P c (.inr (.inr k)) = combSlackLin P c k := by rfl
@[simp] lemma combPolyRhs_inl_true (P : HospitalParams) (Gam : ℝ) (c : Combination) (i : Fin 8) :
    combPolyRhs P Gam c (.inl (i, true)) = combEqRhs P Gam c i := by rfl
@[simp] lemma combPolyRhs_inl_false (P : HospitalParams) (Gam : ℝ) (c : Combination) (i : Fin 8) :
    combPolyRhs P Gam c (.inl (i, false)) = -combEqRhs P Gam c i := by rfl
@[simp] lemma combPolyRhs_inr_inl (P : HospitalParams) (Gam : ℝ) (c : Combination) (i : Fin 8) :
    combPolyRhs P Gam c (.inr (.inl i)) = 0 := by rfl
@[simp] lemma combPolyRhs_inr_inr (P : HospitalParams) (Gam : ℝ) (c : Combination) (k : Fin 3) :
    combPolyRhs P Gam c (.inr (.inr k)) = combSlackRhs P c k := by rfl

private noncomputable def dualLowerToAffine (f : Module.Dual ℝ (Fin 8 → ℝ)) (b : ℝ) :
    (Fin 8 → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := b - f x; linear := -f; map_vadd' _ _ := by simp [vadd_eq_add]; ring
  cont := continuous_const.sub (LinearMap.continuous_of_finiteDimensional f)

theorem combClosedPolytope_isConvexPolyhedron (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    TauCeti.IsConvexPolyhedron (combClosedPolytope P Gam c) := by
  rw [combClosedPolytope_eq_polyhedron]
  have hset : TauCeti.polyhedron (combPolyDual P c) (combPolyRhs P Gam c) =
      {x | ∀ j, dualLowerToAffine (combPolyDual P c j) (combPolyRhs P Gam c j) x ≤ 0} := by
    ext x; simp only [TauCeti.mem_polyhedron, mem_ofPred_eq]
    exact forall_congr' fun j ↦ sub_nonpos.symm
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall _

theorem combClosedPolytope_isCompact {P : HospitalParams} (hP : P.WellPosed)
    (Gam : ℝ) (c : Combination) : IsCompact (combClosedPolytope P Gam c) := by
  let d := min (P.sig1 + P.d10) (min P.sig2 (P.d34 + P.sig3))
  have hd_pos : 0 < d := lt_min (by linarith [hP.sig1_pos, hP.d10_nonneg])
    (lt_min hP.sig2_pos (by linarith [hP.d34_nonneg, hP.sig3_pos]))
  let bound := max (max Gam 0) ((P.lam + max Gam 0 * (P.tauC + P.tauN) * P.d21) / d)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 8 → ℝ) bound)
    (combClosedPolytope_isConvexPolyhedron P Gam c).isClosed ?_
  intro v hv; rw [mem_combClosedPolytope_iff] at hv; rcases hv with ⟨heq, hnn, _⟩
  have h0 := heq 0; rw [combEqLin_0, repoMulVec_vec_0] at h0
  have h1 := heq 1; rw [combEqLin_1, repoMulVec_vec_1] at h1
  have h2 := heq 2; rw [combEqLin_2, repoMulVec_vec_2] at h2
  have h3 := heq 3; rw [combEqLin_3, repoMulVec_vec_3] at h3
  have h4 := heq 4; rw [combEqLin_4] at h4; simp only [combEqRhs] at h0 h1 h2 h3 h4
  have hq_lb (f : Bool) (t u : ℝ) (ht : 0 ≤ t) (huG : u ≤ Gam) :
      -(max Gam 0 * t * P.d21) ≤ (if f then 0 else -(t * P.d21)) * u := by
    split_ifs
    · have := mul_nonneg (mul_nonneg (le_max_right Gam 0) ht) hP.d21_nonneg; linarith
    · have := mul_le_mul_of_nonneg_right (huG.trans (le_max_left Gam 0))
        (mul_nonneg ht hP.d21_nonneg); linarith
  have hqC := hq_lb c.isCFull P.tauC (v 2) hP.tauC_pos.le (by linarith [hnn 0, hnn 1, hnn 3])
  have hqN := hq_lb c.isNFull P.tauN (v 3) (tauN_pos hP).le (by linarith [hnn 0, hnn 1, hnn 2])
  have hsum_h : (P.sig1 + P.d10) * v 4 + P.sig2 * v 5 + P.sig2 * v 6 + (P.d34 + P.sig3) * v 7 ≤
      P.lam + max Gam 0 * (P.tauC + P.tauN) * P.d21 := by
    rw [HospitalParams.lam_def]
    linarith [hnn 0, hnn 1, hnn 2, hnn 3,
      show P.d12 * P.pc * v 4 + P.d12 * (1 - P.pc) * v 4 = P.d12 * v 4 from by ring,
      show P.d32 * P.pc * v 7 + P.d32 * (1 - P.pc) * v 7 = P.d32 * v 7 from by ring,
      show P.lam2 * P.pc + P.lam2 * (1 - P.pc) = P.lam2 from by ring,
      show max Gam 0 * (P.tauC + P.tauN) * P.d21 =
        max Gam 0 * P.tauC * P.d21 + max Gam 0 * P.tauN * P.d21 from by ring]
  have hH_le : v 4 + v 5 + v 6 + v 7 ≤
      (P.lam + max Gam 0 * (P.tauC + P.tauN) * P.d21) / d := by
    rw [le_div_iff₀ hd_pos]
    have hd1 : d ≤ P.sig2 := le_trans (min_le_right _ _) (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left _ _ : d ≤ P.sig1 + P.d10) (hnn 4),
      mul_le_mul_of_nonneg_right hd1 (hnn 5), mul_le_mul_of_nonneg_right hd1 (hnn 6),
      mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _) :
        d ≤ P.d34 + P.sig3) (hnn 7)]
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (le_trans (le_max_right _ _) (le_max_left _ _))]
  intro i; rw [Real.norm_of_nonneg (hnn i)]
  have hG : Gam ≤ bound := (le_max_left Gam 0).trans (le_max_left _ _)
  have hHb : v 4 + v 5 + v 6 + v 7 ≤ bound := hH_le.trans (le_max_right _ _)
  fin_cases i <;> dsimp <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7]

theorem combClosedPolytope_isCompactPolyhedron {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} (hne : (combClosedPolytope P Gam c).Nonempty) :
    Convex.IsCompactPolyhedron (combClosedPolytope P Gam c) :=
  ⟨hne, combClosedPolytope_isCompact hP Gam c, combClosedPolytope_isConvexPolyhedron P Gam c⟩

/-! ### Equivalence Between `IsFeasibleIn` and `combPolytope` for `c9`–`c16` -/

private lemma isLinComb_flags {c : Combination} {x : FluidState}
    (hc : c.IsLinComb) (hin : c.InComb x) :
    x.aE2 = 0 ∧ (c.isHpedFull = true → x.aE1 = 1 ∧ 0 ≤ x.aE3 ∧ x.aE3 < 1) ∧
    (c.isHpedFull = false → 0 ≤ x.aE1 ∧ x.aE1 < 1 ∧ x.aE3 = 0) ∧
    (c.isCFull = true → x.aC = 1) ∧ (c.isCFull = false → 0 ≤ x.aC ∧ x.aC < 1) ∧
    (c.isNFull = true → x.aN = 1) ∧ (c.isNFull = false → 0 ≤ x.aN ∧ x.aN < 1) := by
  rw [Combination.isLinComb_iff] at hc; rw [Combination.inComb_def] at hin
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Combination.isHpedFull, Combination.isCFull, Combination.isNFull]

private lemma den1_pos {P : HospitalParams} (hP : P.WellPosed) {h qC qN : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ qC) (hN : 0 ≤ qN) : 0 < P.lam1 + P.b1 * h + (qC + qN) * P.d21 := by
  linarith [hP.lam1_pos, mul_nonneg hP.b1_nonneg hh, mul_nonneg (add_nonneg hC hN) hP.d21_nonneg]
private lemma den2C_pos {P : HospitalParams} (hP : P.WellPosed) {h : ℝ} (hh : 0 ≤ h) :
    0 < P.lam2 * P.pc + P.b2 * h :=
  add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos hP.pc_pos) (mul_nonneg hP.b2_nonneg hh)
private lemma den2N_pos {P : HospitalParams} (hP : P.WellPosed) {h : ℝ} (hh : 0 ≤ h) :
    0 < P.lam2 * (1 - P.pc) + P.b2 * h :=
  add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one))
    (mul_nonneg hP.b2_nonneg hh)
private lemma den3_pos {P : HospitalParams} (hP : P.WellPosed) {h : ℝ} (hh : 0 ≤ h) :
    0 < P.lam3 + P.b3 * h := add_pos_of_pos_of_nonneg hP.lam3_pos (mul_nonneg hP.b3_nonneg hh)

theorem stateToVec_mem_combPolytope {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} {x : FluidState}
    (hc : c.IsLinComb) (hx : c.IsFeasibleIn P Gam x) (hcap : x.totalCap = Gam) :
    stateToVec x ∈ combPolytope P Gam c := by
  rw [Combination.isFeasibleIn_def] at hx; rcases hx with ⟨hf, hin⟩
  obtain ⟨haE2, haH1, haH0, haC1, haC0, haN1, haN0⟩ := isLinComb_flags hc hin
  have hqC : x.qC = if c.isCFull then 0 else x.muC * P.tauC := by
    cases h : c.isCFull <;> [simp [hf.qC_cong (haC0 h).2]; simp [hf.qC_full (haC1 h)]]
  have hqN : x.qN = if c.isNFull then 0 else x.muN * P.tauN := by
    cases h : c.isNFull <;> [simp [hf.qN_cong (haN0 h).2]; simp [hf.qN_full (haN1 h)]]
  have hHP := hf.flowHP; rw [flowHPEq_def] at hHP
  have hC := hf.flowC; rw [flowCEq_def, haE2] at hC
  have hN := hf.flowN; rw [flowNEq_def, haE2] at hN
  have hs2C : served2C P x = x.muC := by rw [served2C_def, haE2]; linarith
  have hs2N : served2N P x = x.muN := by rw [served2N_def, haE2]; linarith
  have hs3 : (P.lam3 + P.b3 * x.h3) * x.aE3 = x.muE23 := by
    have hLP := hf.flowLP; rw [flowLPEq_def, haE2] at hLP; linarith
  have hrepo := repoMatrixFree_mulVec_repoVec hf
  have hvec : ![stateToVec x 4, stateToVec x 5, stateToVec x 6, stateToVec x 7] = x.repoVec := by
    ext j; fin_cases j <;> rfl
  refine ⟨fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fin8_forall hf.mu_nonneg.1 hf.mu_nonneg.2.1
    hf.mu_nonneg.2.2.1 hf.mu_nonneg.2.2.2 hf.h_nonneg.1 hf.h_nonneg.2.1 hf.h_nonneg.2.2.1
    hf.h_nonneg.2.2.2, fin3_forall ?_ ?_ ?_⟩
  · rw [combEqLin_0, hvec, congrFun hrepo 0, repoNetRhs_zero, hqC, hqN]
    simp only [combEqRhs, stateToVec_0, stateToVec_2, stateToVec_3]; split_ifs <;> ring
  · rw [combEqLin_1, hvec, congrFun hrepo 1, repoNetRhs_one, hs2C]; simp [combEqRhs]
  · rw [combEqLin_2, hvec, congrFun hrepo 2, repoNetRhs_two, hs2N]; simp [combEqRhs]
  · rw [combEqLin_3, hvec, congrFun hrepo 3, repoNetRhs_three, served3_def]; simp [combEqRhs]
    linarith
  · rw [combEqLin_4]; simpa [combEqRhs, FluidState.totalCap_def] using hcap
  · rw [combEqLin_5]; cases hhf : c.isHpedFull
    · simp only [combEqRhs, hhf, Bool.false_eq_true, ↓reduceIte, stateToVec_1]
      exact hf.hped_prio_mu (haH0 hhf).2.1
    · simp only [combEqRhs, hhf, ↓reduceIte, stateToVec_0, stateToVec_2, stateToVec_3,
        stateToVec_4]; rw [(haH1 hhf).1, mul_one, hqC, hqN] at hHP
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte] at hHP ⊢ <;> linarith
  · rw [combEqLin_6]; cases hcf : c.isCFull
    · simp [combEqRhs, hcf]
    · simp only [combEqRhs, hcf, ↓reduceIte, stateToVec_2, stateToVec_5]; rw [haC1 hcf] at hC
      linarith
  · rw [combEqLin_7]; cases hnf : c.isNFull
    · simp [combEqRhs, hnf]
    · simp only [combEqRhs, hnf, ↓reduceIte, stateToVec_3, stateToVec_6]; rw [haN1 hnf] at hN
      linarith
  · rw [combSlackLin_0, combSlackRhs_0]; cases hhf : c.isHpedFull
    · have hlt := mul_lt_mul_of_pos_left (haH0 hhf).2.1
        (den1_pos hP hf.h_nonneg.1 hf.q_nonneg.2.2.1 hf.q_nonneg.2.2.2); rw [hqC, hqN] at hlt hHP
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte, stateToVec_0, stateToVec_2,
          stateToVec_3, stateToVec_4] at hlt hHP ⊢ <;> linarith
    · have := mul_lt_mul_of_pos_left (haH1 hhf).2.2 (den3_pos hP hf.h_nonneg.2.2.2)
      simp only [↓reduceIte, stateToVec_1, stateToVec_7]; linarith
  · rw [combSlackLin_1, combSlackRhs_1]; cases hcf : c.isCFull
    · have := mul_lt_mul_of_pos_right (haC0 hcf).2 (den2C_pos hP hf.h_nonneg.2.1)
      simp only [Bool.false_eq_true, ↓reduceIte, stateToVec_2, stateToVec_5]; linarith
    · simp
  · rw [combSlackLin_2, combSlackRhs_2]; cases hnf : c.isNFull
    · have := mul_lt_mul_of_pos_right (haN0 hnf).2 (den2N_pos hP hf.h_nonneg.2.2.1)
      simp only [Bool.false_eq_true, ↓reduceIte, stateToVec_3, stateToVec_6]; linarith
    · simp

theorem vecToState_isFeasibleIn {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} {v : Fin 8 → ℝ}
    (hc : c.IsLinComb) (hv : v ∈ combPolytope P Gam c) :
    c.IsFeasibleIn P Gam (vecToState P c v) ∧ (vecToState P c v).totalCap = Gam := by
  rw [mem_combPolytope_iff] at hv; rcases hv with ⟨heq, hnn, hlt⟩; set x := vecToState P c v
  have h0 := heq 0; rw [combEqLin_0, repoMulVec_vec_0] at h0
  have h1 := heq 1; rw [combEqLin_1, repoMulVec_vec_1] at h1
  have h2 := heq 2; rw [combEqLin_2, repoMulVec_vec_2] at h2
  have h3 := heq 3; rw [combEqLin_3, repoMulVec_vec_3] at h3
  have h4 := heq 4; rw [combEqLin_4] at h4; have h5 := heq 5; rw [combEqLin_5] at h5
  have h6 := heq 6; rw [combEqLin_6] at h6; have h7 := heq 7; rw [combEqLin_7] at h7
  have hs0 := hlt 0; rw [combSlackLin_0, combSlackRhs_0] at hs0
  have hs1 := hlt 1; rw [combSlackLin_1, combSlackRhs_1] at hs1
  have hs2 := hlt 2; rw [combSlackLin_2, combSlackRhs_2] at hs2
  simp only [combEqRhs] at h0 h1 h2 h3 h4 h5 h6 h7
  have hqC_nn : 0 ≤ x.qC := by
    rw [vecToState_qC]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hnn 2) hP.tauC_pos.le]
  have hqN_nn : 0 ≤ x.qN := by
    rw [vecToState_qN]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hnn 3) (tauN_pos hP).le]
  have hden1 := den1_pos hP (hnn 4) hqC_nn hqN_nn
  have hden2C := den2C_pos hP (hnn 5); have hden2N := den2N_pos hP (hnn 6)
  have hden3 := den3_pos hP (hnn 7)
  have hdiv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) : 0 ≤ a / b ∧ a / b < 1 :=
    ⟨div_nonneg ha hb.le, (div_lt_one hb).mpr hab⟩
  have haE1 : (0 ≤ x.aE1 ∧ x.aE1 ≤ 1) ∧ (c.isHpedFull = true → x.aE1 = 1) ∧
      (c.isHpedFull = false → x.aE1 < 1) := by
    cases h : c.isHpedFull
    · have hq : 0 ≤ x.aE1 ∧ x.aE1 < 1 := by
        rw [vecToState_aE1, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine hdiv (hnn 0) hden1 ?_
        cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
          simp only [vecToState_qC, vecToState_qN, h, hcf, hnf, Bool.false_eq_true,
            ↓reduceIte] at hs0 ⊢ <;> linarith
      exact ⟨⟨hq.1, hq.2.le⟩, fun he ↦ Bool.noConfusion he, fun _ ↦ hq.2⟩
    · have he1 : x.aE1 = 1 := by simp [x, vecToState_aE1, h]
      exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ he1, fun he ↦ Bool.noConfusion he⟩
  have haE3 : (0 ≤ x.aE3 ∧ x.aE3 ≤ 1) ∧ (c.isHpedFull = false → x.aE3 = 0) ∧
      (c.isHpedFull = true → x.aE3 < 1) := by
    cases h : c.isHpedFull
    · have he0 : x.aE3 = 0 := by simp [x, vecToState_aE3, h]
      exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ he0, fun he ↦ Bool.noConfusion he⟩
    · have hq : 0 ≤ x.aE3 ∧ x.aE3 < 1 := by
        rw [vecToState_aE3, h]; simp only [↓reduceIte]
        exact hdiv (hnn 1) hden3 (by simp only [h, ↓reduceIte] at hs0; linarith)
      exact ⟨⟨hq.1, hq.2.le⟩, fun he ↦ Bool.noConfusion he, fun _ ↦ hq.2⟩
  have haC : (0 ≤ x.aC ∧ x.aC ≤ 1) ∧ (c.isCFull = true → x.aC = 1) ∧
      (c.isCFull = false → x.aC < 1) := by
    cases h : c.isCFull
    · have hq : 0 ≤ x.aC ∧ x.aC < 1 := by
        rw [vecToState_aC, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hdiv (hnn 2) hden2C
          (by simp only [h, Bool.false_eq_true, ↓reduceIte] at hs1; linarith)
      exact ⟨⟨hq.1, hq.2.le⟩, fun he ↦ Bool.noConfusion he, fun _ ↦ hq.2⟩
    · have he1 : x.aC = 1 := by simp [x, vecToState_aC, h]
      exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ he1, fun he ↦ Bool.noConfusion he⟩
  have haN : (0 ≤ x.aN ∧ x.aN ≤ 1) ∧ (c.isNFull = true → x.aN = 1) ∧
      (c.isNFull = false → x.aN < 1) := by
    cases h : c.isNFull
    · have hq : 0 ≤ x.aN ∧ x.aN < 1 := by
        rw [vecToState_aN, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hdiv (hnn 3) hden2N
          (by simp only [h, Bool.false_eq_true, ↓reduceIte] at hs2; linarith)
      exact ⟨⟨hq.1, hq.2.le⟩, fun he ↦ Bool.noConfusion he, fun _ ↦ hq.2⟩
    · have he1 : x.aN = 1 := by simp [x, vecToState_aN, h]
      exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ he1, fun he ↦ Bool.noConfusion he⟩
  have hv1z : c.isHpedFull = false → v 1 = 0 := fun h ↦ by
    simp only [h, Bool.false_eq_true, ↓reduceIte] at h5; exact h5
  have hflowHP : flowHPEq P x := by
    rw [flowHPEq_def, vecToState_aE1, vecToState_h1, vecToState_muE1]; cases hhf : c.isHpedFull
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [mul_div_cancel₀ _ hden1.ne', sub_self]
    · simp only [↓reduceIte, mul_one, x, vecToState_qC, vecToState_qN]
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [hhf, hcf, hnf, Bool.false_eq_true, ↓reduceIte] at h5 ⊢ <;> linarith
  have hflowLP : flowLPEq P x := by
    rw [flowLPEq_def, vecToState_aE2, vecToState_aE3, vecToState_h3, vecToState_muE23]
    cases hhf : c.isHpedFull
    · simp [hv1z hhf]
    · simp only [↓reduceIte]; rw [mul_div_cancel₀ _ hden3.ne']; ring
  have hflowC : flowCEq P x := by
    rw [flowCEq_def, vecToState_aE2, vecToState_aC, vecToState_h2C, vecToState_muC]
    cases hcf : c.isCFull
    · have hd : P.p * P.lam2 * P.pc + P.p * P.b2 * v 5 + ((1 - P.p) * P.lam2 * P.pc +
          (1 - P.p) * P.b2 * v 5) * (1 - 0) = P.lam2 * P.pc + P.b2 * v 5 := by ring
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hd, div_mul_cancel₀ _ hden2C.ne', sub_self]
    · simp only [hcf, ↓reduceIte] at h6 ⊢; linarith
  have hflowN : flowNEq P x := by
    rw [flowNEq_def, vecToState_aE2, vecToState_aN, vecToState_h2N, vecToState_muN]
    cases hnf : c.isNFull
    · have hd : P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * v 6 + ((1 - P.p) * P.lam2 * (1 - P.pc) +
          (1 - P.p) * P.b2 * v 6) * (1 - 0) = P.lam2 * (1 - P.pc) + P.b2 * v 6 := by ring
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hd, div_mul_cancel₀ _ hden2N.ne', sub_self]
    · simp only [hnf, ↓reduceIte] at h7 ⊢; linarith
  have hcap_eq : x.totalCap = Gam := by rw [FluidState.totalCap_def]; exact h4
  have hfeas : IsFeasible P Gam x :=
    { aE1_mem := haE1.1, aE2_mem := ⟨le_rfl, zero_le_one⟩, aE3_mem := haE3.1,
      aC_mem := haC.1, aN_mem := haN.1,
      aE_order := ⟨by rw [vecToState_aE2]; exact haE3.1.1, by
        cases h : c.isHpedFull <;>
          [exact (haE3.2.1 h).symm ▸ haE1.1.1; exact (haE1.2.1 h).symm ▸ haE3.1.2]⟩,
      hped_prio_aE := fun ha ↦ by
        cases h : c.isHpedFull <;> [exact haE3.2.1 h; exact absurd ha (haE1.2.1 h).not_lt],
      hped_prio_mu := fun ha ↦ by
        cases h : c.isHpedFull <;> [exact hv1z h; exact absurd ha (haE1.2.1 h).not_lt],
      lped_prio_aE := fun _ ↦ rfl, mu_nonneg := ⟨hnn 0, hnn 1, hnn 2, hnn 3⟩,
      q_nonneg := ⟨by rw [vecToState_qE1]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (hnn 0) hP.tauE1_pos.le],
        by rw [vecToState_qE23]; split_ifs <;>
          [exact mul_nonneg (hnn 1) hP.tauE3_pos.le; exact le_rfl], hqC_nn, hqN_nn⟩,
      h_nonneg := ⟨hnn 4, hnn 5, hnn 6, hnn 7⟩,
      flowHP := hflowHP, flowLP := hflowLP, flowC := hflowC, flowN := hflowN,
      flowH1 := by
        rw [flowH1Eq_def, vecToState_h1, vecToState_h2C, vecToState_h2N]
        rw [flowHPEq_def, vecToState_h1, vecToState_muE1] at hflowHP
        simp only [x, vecToState_qC, vecToState_qN] at hflowHP ⊢
        cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
          simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte] at h0 hflowHP ⊢ <;> linarith,
      flowH2C := by
        rw [flowH2CEq_def, vecToState_aE2, vecToState_h1, vecToState_h2C, vecToState_h3]
        rw [flowCEq_def, vecToState_aE2, vecToState_h2C, vecToState_muC] at hflowC; linarith,
      flowH2N := by
        rw [flowH2NEq_def, vecToState_aE2, vecToState_h1, vecToState_h2N, vecToState_h3]
        rw [flowNEq_def, vecToState_aE2, vecToState_h2N, vecToState_muN] at hflowN; linarith,
      flowH3 := by
        rw [flowH3Eq_def, vecToState_h2C, vecToState_h2N, vecToState_h3]
        rw [flowLPEq_def, vecToState_aE2, vecToState_h3, vecToState_muE23] at hflowLP; linarith,
      qE1_full := fun ha ↦ by
        cases h : c.isHpedFull <;> [exact absurd ha (haE1.2.2 h).ne; simp [x, vecToState_qE1, h]],
      qE1_cong := fun ha ↦ by
        cases h : c.isHpedFull <;>
          [simp [x, vecToState_qE1, h]; exact absurd ha (haE1.2.1 h).not_lt],
      qE23_full := fun ha ↦ by rw [vecToState_aE2] at ha; norm_num at ha,
      qE23_hped_cong := fun ha ↦ by
        cases h : c.isHpedFull <;>
          [simp [x, vecToState_qE23, h]; exact absurd ha (haE1.2.1 h).not_lt],
      qE23_s2_cong := fun ha _ ↦ by
        cases h : c.isHpedFull <;>
          [exact absurd ha (by rw [haE3.2.1 h]; norm_num); exact absurd ha (haE3.2.2 h).ne],
      qE23_s3_cong := fun _ _ ↦ by
        cases h : c.isHpedFull <;>
          [simp [x, vecToState_qE23, h, hv1z h]; simp [x, vecToState_qE23, h]],
      qC_full := fun ha ↦ by
        cases h : c.isCFull <;> [exact absurd ha (haC.2.2 h).ne; simp [x, vecToState_qC, h]],
      qC_cong := fun ha ↦ by
        cases h : c.isCFull <;> [simp [x, vecToState_qC, h]; exact absurd ha (haC.2.1 h).not_lt],
      qN_full := fun ha ↦ by
        cases h : c.isNFull <;> [exact absurd ha (haN.2.2 h).ne; simp [x, vecToState_qN, h]],
      qN_cong := fun ha ↦ by
        cases h : c.isNFull <;> [simp [x, vecToState_qN, h]; exact absurd ha (haN.2.1 h).not_lt],
      cap_le := hcap_eq.le }
  refine ⟨⟨hfeas, ?_⟩, hcap_eq⟩
  rw [Combination.isLinComb_iff] at hc; rw [Combination.inComb_def]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨haE1.2.1 rfl, rfl, haE3.1.1, haE3.2.2 rfl⟩, ⟨haC.2.1 rfl, haN.2.1 rfl⟩⟩
  · exact ⟨⟨haE1.2.1 rfl, rfl, haE3.1.1, haE3.2.2 rfl⟩, ⟨⟨haC.1.1, haC.2.2 rfl⟩, haN.2.1 rfl⟩⟩
  · exact ⟨⟨haE1.2.1 rfl, rfl, haE3.1.1, haE3.2.2 rfl⟩, ⟨haC.2.1 rfl, ⟨haN.1.1, haN.2.2 rfl⟩⟩⟩
  · exact ⟨⟨haE1.2.1 rfl, rfl, haE3.1.1, haE3.2.2 rfl⟩,
      ⟨⟨haC.1.1, haC.2.2 rfl⟩, ⟨haN.1.1, haN.2.2 rfl⟩⟩⟩
  · exact ⟨⟨⟨haE1.1.1, haE1.2.2 rfl⟩, rfl, haE3.2.1 rfl⟩, ⟨haC.2.1 rfl, haN.2.1 rfl⟩⟩
  · exact ⟨⟨⟨haE1.1.1, haE1.2.2 rfl⟩, rfl, haE3.2.1 rfl⟩, ⟨⟨haC.1.1, haC.2.2 rfl⟩, haN.2.1 rfl⟩⟩
  · exact ⟨⟨⟨haE1.1.1, haE1.2.2 rfl⟩, rfl, haE3.2.1 rfl⟩, ⟨haC.2.1 rfl, ⟨haN.1.1, haN.2.2 rfl⟩⟩⟩
  · exact ⟨⟨⟨haE1.1.1, haE1.2.2 rfl⟩, rfl, haE3.2.1 rfl⟩,
      ⟨⟨haC.1.1, haC.2.2 rfl⟩, ⟨haN.1.1, haN.2.2 rfl⟩⟩⟩

theorem vecToState_stateToVec {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} {x : FluidState}
    (hc : c.IsLinComb) (hx : c.IsFeasibleIn P Gam x) : vecToState P c (stateToVec x) = x := by
  rw [Combination.isFeasibleIn_def] at hx; rcases hx with ⟨hf, hin⟩
  obtain ⟨haE2, haH1, haH0, haC1, haC0, haN1, haN0⟩ := isLinComb_flags hc hin
  have hqC : (vecToState P c (stateToVec x)).qC = x.qC := by
    rw [vecToState_qC]; cases h : c.isCFull <;>
      [simp [hf.qC_cong (haC0 h).2]; simp [hf.qC_full (haC1 h)]]
  have hqN : (vecToState P c (stateToVec x)).qN = x.qN := by
    rw [vecToState_qN]; cases h : c.isNFull <;>
      [simp [hf.qN_cong (haN0 h).2]; simp [hf.qN_full (haN1 h)]]
  have hHP := hf.flowHP; rw [flowHPEq_def] at hHP
  have hLP := hf.flowLP; rw [flowLPEq_def, haE2] at hLP
  have hC := hf.flowC; rw [flowCEq_def, haE2] at hC
  have hN := hf.flowN; rw [flowNEq_def, haE2] at hN
  ext <;> try first | rfl | exact haE2.symm | exact hqC | exact hqN
  · rw [vecToState_aE1, stateToVec_0, stateToVec_4, hqC, hqN]; cases h : c.isHpedFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [div_eq_iff (den1_pos hP hf.h_nonneg.1 hf.q_nonneg.2.2.1 hf.q_nonneg.2.2.2).ne']
      linarith
    · simp [(haH1 h).1]
  · rw [vecToState_aE3, stateToVec_1, stateToVec_7]; cases h : c.isHpedFull
    · simp [(haH0 h).2.2]
    · simp only [↓reduceIte]; rw [div_eq_iff (den3_pos hP hf.h_nonneg.2.2.2).ne']; linarith
  · rw [vecToState_aC, stateToVec_2, stateToVec_5]; cases h : c.isCFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [div_eq_iff (den2C_pos hP hf.h_nonneg.2.1).ne']; linarith
    · simp [haC1 h]
  · rw [vecToState_aN, stateToVec_3, stateToVec_6]; cases h : c.isNFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [div_eq_iff (den2N_pos hP hf.h_nonneg.2.2.1).ne']; linarith
    · simp [haN1 h]
  · rw [vecToState_qE1]; cases h : c.isHpedFull <;>
      [simp [hf.qE1_cong (haH0 h).2.1]; simp [hf.qE1_full (haH1 h).1]]
  · rw [vecToState_qE23]; cases h : c.isHpedFull <;>
      [simp [hf.qE23_hped_cong (haH0 h).2.1]; simp [hf.qE23_s3_cong (haH1 h).1 (haH1 h).2.2]]

end

end Papers.arxiv_2207_05016
