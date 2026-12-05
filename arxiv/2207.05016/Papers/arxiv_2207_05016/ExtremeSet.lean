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

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2207_05016.TractabilityNonlinear

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extreme-Point Attainment and Piecewise-Linear Global Objective (`arXiv:2207.05016`)

Formalizes the reduced polytope completion (`combReduced6to8Polytope`), full extreme-point
enumeration (`fullCapOptState`, `extPtsSubLam`, `extremeSet`), global single-period attainment
(`exists_isOptimal_mem_extremeSet`), regularity properties of `globalOptObj` (antitonicity,
lower semicontinuity, right-continuity, and an explicit jump-discontinuity witness when
`delta_{21} > 0`), and `cor: globalobj` (`cor_globalobj_piecewise_affine`) in both capacity `Gam`
and the 5-dimensional input vector `modelInputs P Gam`.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set
open scoped Topology

/-! ### 1. Reduced Polytope for Combinations 6–8 (`thm: 6to8space`) -/

private def lin8R (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) : Module.Dual ℝ (Fin 8 → ℝ) where
  toFun v := c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 +
    c4 * v 4 + c5 * v 5 + c6 * v 6 + c7 * v 7
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] private lemma lin8R_apply (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) (v : Fin 8 → ℝ) :
    lin8R c0 c1 c2 c3 c4 c5 c6 c7 v = c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 +
      c4 * v 4 + c5 * v 5 + c6 * v 6 + c7 * v 7 := by rfl

private noncomputable def red6to8EqLin (P : HospitalParams) (c : Combination) (i : Fin 8) :
    Module.Dual ℝ (Fin 8 → ℝ) :=
  let M := repoMatrixFree P
  match i with
  | 0 => lin8R 1 0 0 0 (-P.b1) 0 0 0
  | 1 => lin8R 0 0 0 0 (M 0 0 + P.b1) (M 0 1) (M 0 2) (M 0 3)
  | 2 => lin8R 0 0 0 0 (M 3 0) (M 3 1) (M 3 2) (M 3 3 + P.b3)
  | 3 => lin8R 1 1 1 1 0 0 0 0
  | 4 => lin8R 0 1 1 1 (M 1 0 + M 2 0 + M 3 0) (M 1 1 + M 2 1 + M 3 1)
      (M 1 2 + M 2 2 + M 3 2) (M 1 3 + M 2 3 + M 3 3)
  | 5 => match c with | .c7 => lin8R 0 0 0 1 0 0 0 0 | _ => lin8R 0 0 1 0 0 0 0 0
  | 6 => match c with
    | .c6 => lin8R 0 0 0 0 (M 2 0) (M 2 1) (M 2 2 + P.b2) (M 2 3)
    | .c7 => lin8R 0 0 0 0 (M 1 0) (M 1 1 + P.b2) (M 1 2) (M 1 3)
    | _ => lin8R 0 0 0 1 0 0 0 0
  | 7 => match c with | .c8 => lin8R 0 0 0 0 0 (1 - P.pc) (-P.pc) 0 | _ => 0

private def red6to8EqRhs (P : HospitalParams) (Gam : ℝ) (c : Combination) : Fin 8 → ℝ
  | 0 => P.lam1 | 1 => 0 | 2 => 0 | 3 => Gam | 4 => P.lam2 + P.lam3
  | 5 => 0 | 6 => 0 | 7 => match c with | .c6 | .c7 | .c8 => 0 | _ => 1

private noncomputable def red6to8IneqLin (P : HospitalParams) (c : Combination) (k : Fin 2) :
    Module.Dual ℝ (Fin 8 → ℝ) :=
  let M := repoMatrixFree P
  match k with
  | 0 => match c with
    | .c6 => lin8R 0 0 0 0 (M 1 0) (M 1 1 + P.b2) (M 1 2) (M 1 3)
    | .c7 => lin8R 0 0 0 0 (M 2 0) (M 2 1) (M 2 2 + P.b2) (M 2 3)
    | _ => lin8R 0 0 0 0 (M 1 0 + M 2 0) (M 1 1 + M 2 1 + P.b2)
        (M 1 2 + M 2 2 + P.b2) (M 1 3 + M 2 3)
  | 1 => match c with
    | .c6 => lin8R 0 0 0 0 (-M 1 0) (-M 1 1) (-M 1 2) (-M 1 3)
    | .c7 => lin8R 0 0 0 0 (-M 2 0) (-M 2 1) (-M 2 2) (-M 2 3)
    | _ => lin8R 0 0 0 0 (-(M 1 0 + M 2 0)) (-(M 1 1 + M 2 1))
        (-(M 1 2 + M 2 2)) (-(M 1 3 + M 2 3))

private def red6to8IneqRhs (P : HospitalParams) (c : Combination) : Fin 2 → ℝ
  | 0 => 0
  | 1 => match c with | .c6 => -(P.lam2 * P.pc) | .c7 => -(P.lam2 * (1 - P.pc)) | _ => -P.lam2

/-- Index type for the half-space presentation of `combReduced6to8Polytope`. -/
abbrev Red6to8Idx : Type := (Fin 8 × Bool) ⊕ Fin 8 ⊕ Fin 2

/-- Dual functionals for the `TauCeti.polyhedron` presentation of `combReduced6to8Polytope`. -/
noncomputable def combReduced6to8PolyDual (P : HospitalParams) (c : Combination) :
    Red6to8Idx → Module.Dual ℝ (Fin 8 → ℝ)
  | .inl (i, true) => red6to8EqLin P c i
  | .inl (i, false) => -red6to8EqLin P c i
  | .inr (.inl i) => LinearMap.proj i
  | .inr (.inr k) => red6to8IneqLin P c k

/-- Right-hand side bounds for `TauCeti.polyhedron (combReduced6to8PolyDual P c)`. -/
def combReduced6to8PolyRhs (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    Red6to8Idx → ℝ
  | .inl (i, true) => red6to8EqRhs P Gam c i
  | .inl (i, false) => -red6to8EqRhs P Gam c i
  | .inr (.inl _) => 0
  | .inr (.inr k) => red6to8IneqRhs P c k

/-- Zero-clinic reduced linear polytope for Combinations `6`–`8` (`thm: 6to8space`). -/
noncomputable def combReduced6to8Polytope (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    Set (Fin 8 → ℝ) :=
  TauCeti.polyhedron (combReduced6to8PolyDual P c) (combReduced6to8PolyRhs P Gam c)

theorem combReduced6to8Polytope_eq_polyhedron (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    combReduced6to8Polytope P Gam c =
      TauCeti.polyhedron (combReduced6to8PolyDual P c) (combReduced6to8PolyRhs P Gam c) := by
  rfl

private lemma mem_combReduced6to8Polytope_iff {P : HospitalParams} {Gam : ℝ} {c : Combination}
    {v : Fin 8 → ℝ} :
    v ∈ combReduced6to8Polytope P Gam c ↔
      (∀ i : Fin 8, red6to8EqLin P c i v = red6to8EqRhs P Gam c i) ∧
      (∀ i : Fin 8, 0 ≤ v i) ∧
      (∀ k : Fin 2, red6to8IneqRhs P c k ≤ red6to8IneqLin P c k v) := by
  rw [combReduced6to8Polytope, TauCeti.mem_polyhedron]; constructor
  · intro hj
    refine ⟨fun i ↦ le_antisymm ?_ (hj (.inl (i, true))), fun i ↦ hj (.inr (.inl i)),
      fun k ↦ hj (.inr (.inr k))⟩
    have hneg := hj (.inl (i, false))
    simp [combReduced6to8PolyDual, combReduced6to8PolyRhs] at hneg
    linarith
  · rintro ⟨heq, hnn, hineq⟩ (⟨i, true | false⟩ | i | k) <;>
      simp [combReduced6to8PolyDual, combReduced6to8PolyRhs, *]

private lemma polyhedron_isConvexPolyhedron {n : ℕ} {ι : Type*} [Finite ι]
    (A : ι → Module.Dual ℝ (Fin n → ℝ)) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (TauCeti.polyhedron A b) := by
  let _ := Fintype.ofFinite ι
  let f (j : ι) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ b j - A j x, linear := -(A j),
      map_vadd' := fun _ _ ↦ by simp [vadd_eq_add]; ring,
      cont := continuous_const.sub (LinearMap.continuous_of_finiteDimensional (A j)) }
  have hset : TauCeti.polyhedron A b = {x | ∀ j, f j x ≤ 0} := by
    ext x; simp only [TauCeti.mem_polyhedron, mem_ofPred_eq]
    exact forall_congr' fun j ↦ sub_nonpos.symm
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall f

theorem combReduced6to8Polytope_isConvexPolyhedron (P : HospitalParams) (Gam : ℝ)
    (c : Combination) : TauCeti.IsConvexPolyhedron (combReduced6to8Polytope P Gam c) :=
  polyhedron_isConvexPolyhedron _ _

private lemma red6to8_conservation {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} {v : Fin 8 → ℝ}
    (heq : ∀ i : Fin 8, red6to8EqLin P c i v = red6to8EqRhs P Gam c i) :
    v 4 = c1Coeff P * (v 5 + v 6) ∧ v 7 = c3Coeff P * (v 5 + v 6) ∧
      D678 P * (v 5 + v 6) = P.lam - Gam ∧
      (P.sig1 + P.d10) * v 4 + P.sig2 * v 5 + P.sig2 * v 6 + (P.d34 + P.sig3) * v 7 =
        P.lam - Gam := by
  have he0 := heq 0; have he1 := heq 1; have he2 := heq 2; have he3 := heq 3; have he4 := heq 4
  simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply] at he0 he1 he2 he3 he4
  have r0 := repoMulVec_vec_0 P (v 4) (v 5) (v 6) (v 7)
  have r1 := repoMulVec_vec_1 P (v 4) (v 5) (v 6) (v 7)
  have r2 := repoMulVec_vec_2 P (v 4) (v 5) (v 6) (v 7)
  have r3 := repoMulVec_vec_3 P (v 4) (v 5) (v 6) (v 7)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r0 r1 r2 r3
  have hv4 : v 4 = c1Coeff P * (v 5 + v 6) := by
    rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff (den1_678_pos hP).ne']; linarith
  have hv7 : v 7 = c3Coeff P * (v 5 + v 6) := by
    rw [c3Coeff_def, div_mul_eq_mul_div, eq_div_iff (den3_678_pos hP).ne']; linarith
  have hsum : (P.sig1 + P.d10) * v 4 + P.sig2 * v 5 + P.sig2 * v 6 + (P.d34 + P.sig3) * v 7 =
      P.lam - Gam := by rw [HospitalParams.lam_def]; linarith
  exact ⟨hv4, hv7, by rw [D678_def, ← hsum, hv4, hv7]; ring, hsum⟩

theorem combReduced6to8Polytope_isCompact {P : HospitalParams} (hP : P.WellPosed)
    (Gam : ℝ) (c : Combination) : IsCompact (combReduced6to8Polytope P Gam c) := by
  let d := min (P.sig1 + P.d10) (min P.sig2 (P.d34 + P.sig3))
  have hd_pos : 0 < d := lt_min (by linarith [hP.sig1_pos, hP.d10_nonneg])
    (lt_min hP.sig2_pos (by linarith [hP.d34_nonneg, hP.sig3_pos]))
  let bound := max (max Gam 0) (max (P.lam - Gam) 0 / d)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 8 → ℝ) bound)
    (combReduced6to8Polytope_isConvexPolyhedron P Gam c).isClosed fun v hv ↦ ?_
  rw [mem_combReduced6to8Polytope_iff] at hv; rcases hv with ⟨heq, hnn, _⟩
  have he3 := heq 3; simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply] at he3
  have hsum_h := (red6to8_conservation hP heq).2.2.2
  have hH_le : v 4 + v 5 + v 6 + v 7 ≤ max (P.lam - Gam) 0 / d := by
    rw [le_div_iff₀ hd_pos]
    have hd1 : d ≤ P.sig2 := le_trans (min_le_right _ _) (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left _ _ : d ≤ P.sig1 + P.d10) (hnn 4),
      mul_le_mul_of_nonneg_right hd1 (hnn 5), mul_le_mul_of_nonneg_right hd1 (hnn 6),
      mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _) :
        d ≤ P.d34 + P.sig3) (hnn 7), le_max_left (P.lam - Gam) 0]
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (le_trans (le_max_right _ _) (le_max_left _ _))]
  intro i; rw [Real.norm_of_nonneg (hnn i)]
  have hG : Gam ≤ bound := (le_max_left Gam 0).trans (le_max_left _ _)
  have hHb : v 4 + v 5 + v 6 + v 7 ≤ bound := hH_le.trans (le_max_right _ _)
  fin_cases i <;> dsimp <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7]

theorem combReduced6to8Polytope_isCompactPolyhedron {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} (hne : (combReduced6to8Polytope P Gam c).Nonempty) :
    Convex.IsCompactPolyhedron (combReduced6to8Polytope P Gam c) :=
  ⟨hne, combReduced6to8Polytope_isCompact hP Gam c,
    combReduced6to8Polytope_isConvexPolyhedron P Gam c⟩

/-- Every point in `combReduced6to8Polytope P Gam c` achieves the exact reduced optimal
objective `(K678 P / D678 P) * (P.lam - Gam)` (`thm: 6to8space`). -/
theorem objDual_eq_extObj678_of_mem_combReduced6to8Polytope {P : HospitalParams}
    (hP : P.WellPosed) {Gam : ℝ} {c : Combination} {v : Fin 8 → ℝ}
    (hv : v ∈ combReduced6to8Polytope P Gam c) :
    objDual P v = (K678 P / D678 P) * (P.lam - Gam) := by
  rw [mem_combReduced6to8Polytope_iff] at hv
  obtain ⟨hv4, hv7, hD, _⟩ := red6to8_conservation hP hv.1
  rw [objDual_apply, hv4, hv7]
  have hK : (P.d10 + P.s1 * P.sig1) * (c1Coeff P * (v 5 + v 6)) + P.s2 * P.sig2 * v 5 +
      P.s2 * P.sig2 * v 6 + P.s3 * P.sig3 * (c3Coeff P * (v 5 + v 6)) =
      K678 P * (v 5 + v 6) := by rw [K678_def]; ring
  rw [hK, ← hD]; field_simp [(D678_pos hP).ne']

private lemma red6to8_common_rows {P : HospitalParams} {Gam : ℝ} {c : Combination} {x : FluidState}
    (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) (hqC : x.qC = 0) (hqN : x.qN = 0)
    (hcap : x.totalCap = Gam) (hh : 0 ≤ x.h1 ∧ 0 ≤ x.h2C ∧ 0 ≤ x.h2N ∧ 0 ≤ x.h3)
    (hmu : 0 ≤ x.muE1 ∧ 0 ≤ x.muE23 ∧ 0 ≤ x.muC ∧ 0 ≤ x.muN)
    (hHP : flowHPEq P x) (hLP : flowLPEq P x) (hC : flowCEq P x) (hN : flowNEq P x)
    (hH1 : flowH1Eq P x) (hH2C : flowH2CEq P x) (hH2N : flowH2NEq P x) (hH3 : flowH3Eq P x)
    (hr5 : red6to8EqLin P c 5 (stateToVec x) = red6to8EqRhs P Gam c 5)
    (hr6 : red6to8EqLin P c 6 (stateToVec x) = red6to8EqRhs P Gam c 6)
    (hr7 : red6to8EqLin P c 7 (stateToVec x) = red6to8EqRhs P Gam c 7)
    (hineq : ∀ k : Fin 2, red6to8IneqRhs P c k ≤ red6to8IneqLin P c k (stateToVec x)) :
    stateToVec x ∈ combReduced6to8Polytope P Gam c := by
  rw [flowHPEq_def, ha1, hqC, hqN] at hHP; rw [flowH1Eq_def, ha1] at hH1
  rw [flowLPEq_def, ha3] at hLP; rw [flowCEq_def] at hC; rw [flowNEq_def] at hN
  rw [flowH2CEq_def] at hH2C; rw [flowH2NEq_def] at hH2N; rw [flowH3Eq_def, ha3] at hH3
  rw [FluidState.totalCap_def] at hcap
  refine mem_combReduced6to8Polytope_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, hineq⟩
  · fin_cases i <;>
      first | exact hr5 | exact hr6 | exact hr7 |
        (simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply, stateToVec_0, stateToVec_1,
          stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7,
          repoMatrixFree_apply_00, repoMatrixFree_apply_01, repoMatrixFree_apply_02,
          repoMatrixFree_apply_03, repoMatrixFree_apply_10, repoMatrixFree_apply_11,
          repoMatrixFree_apply_12, repoMatrixFree_apply_13, repoMatrixFree_apply_20,
          repoMatrixFree_apply_21, repoMatrixFree_apply_22, repoMatrixFree_apply_23,
          repoMatrixFree_apply_30, repoMatrixFree_apply_31, repoMatrixFree_apply_32,
          repoMatrixFree_apply_33]; linarith)
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0, stateToVec_1,
        stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7] <;>
      linarith

theorem stateToVec_extPt6_mem_combReduced6to8Polytope {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} (hmin : gamMin6 P ≤ Gam) (hle : Gam ≤ P.lam) :
    stateToVec (extPt6 P Gam) ∈ combReduced6to8Polytope P Gam .c6 := by
  have ha2 := (extPt6_aE2_iff hP (div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le)).1.mpr hmin
  obtain ⟨_, hh, hmu, hHP, hLP, hC, hN, hH1, hH2C, hH2N, hH3⟩ := extPt6_flows hP hmin hle
  have h2C := hH2C; have h2N := hH2N
  rw [flowH2CEq_def, extPt6_def] at h2C; rw [flowH2NEq_def, extPt6_def] at h2N
  have hp : 0 ≤ P.pc * P.lam2 + (extPt6 P Gam).h2C * P.b2 :=
    add_nonneg (mul_nonneg hP.pc_pos.le hP.lam2_pos.le) (mul_nonneg hh.2.1 hP.b2_nonneg)
  refine red6to8_common_rows (by rw [extPt6_def]) (by rw [extPt6_def]) (by rw [extPt6_def])
    (by rw [extPt6_def]) (extPt6_totalCap_eq P Gam) hh hmu hHP hLP hC hN hH1 hH2C hH2N hH3
    (by simp [red6to8EqLin, red6to8EqRhs, stateToVec_2, extPt6_def])
    (by simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply, stateToVec_4, stateToVec_5,
          stateToVec_6, stateToVec_7, repoMatrixFree_apply_20, repoMatrixFree_apply_21,
          repoMatrixFree_apply_22, repoMatrixFree_apply_23, extPt6_def]; linarith) rfl fun k ↦ ?_
  have := mul_nonneg hp (sub_nonneg.mpr ha2.2); have := mul_nonneg hp ha2.1
  fin_cases k <;> simp only [red6to8IneqLin, red6to8IneqRhs, lin8R_apply, stateToVec_4,
    stateToVec_5, stateToVec_6, stateToVec_7, repoMatrixFree_apply_10, repoMatrixFree_apply_11,
    repoMatrixFree_apply_12, repoMatrixFree_apply_13, extPt6_def] at * <;> linarith

theorem stateToVec_extPt7_mem_combReduced6to8Polytope {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} (hmin : gamMin7 P ≤ Gam) (hle : Gam ≤ P.lam) :
    stateToVec (extPt7 P Gam) ∈ combReduced6to8Polytope P Gam .c7 := by
  have ha2 := (extPt7_aE2_iff hP (div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le)).1.mpr hmin
  obtain ⟨_, hh, hmu, hHP, hLP, hC, hN, hH1, hH2C, hH2N, hH3⟩ := extPt7_flows hP hmin hle
  have h2C := hH2C; have h2N := hH2N
  rw [flowH2CEq_def, extPt7_def] at h2C; rw [flowH2NEq_def, extPt7_def] at h2N
  have hp : 0 ≤ (1 - P.pc) * P.lam2 + (extPt7 P Gam).h2N * P.b2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hP.lam2_pos.le)
      (mul_nonneg hh.2.2.1 hP.b2_nonneg)
  refine red6to8_common_rows (by rw [extPt7_def]) (by rw [extPt7_def]) (by rw [extPt7_def])
    (by rw [extPt7_def]) (extPt7_totalCap_eq P Gam) hh hmu hHP hLP hC hN hH1 hH2C hH2N hH3
    (by simp [red6to8EqLin, red6to8EqRhs, stateToVec_3, extPt7_def])
    (by simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply, stateToVec_4, stateToVec_5,
          stateToVec_6, stateToVec_7, repoMatrixFree_apply_10, repoMatrixFree_apply_11,
          repoMatrixFree_apply_12, repoMatrixFree_apply_13, extPt7_def]; linarith) rfl fun k ↦ ?_
  have := mul_nonneg hp (sub_nonneg.mpr ha2.2); have := mul_nonneg hp ha2.1
  fin_cases k <;> simp only [red6to8IneqLin, red6to8IneqRhs, lin8R_apply, stateToVec_4,
    stateToVec_5, stateToVec_6, stateToVec_7, repoMatrixFree_apply_20, repoMatrixFree_apply_21,
    repoMatrixFree_apply_22, repoMatrixFree_apply_23, extPt7_def] at * <;> linarith

theorem stateToVec_extPt8_mem_combReduced6to8Polytope {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} (hmin : gamMin8 P ≤ Gam) (hle : Gam ≤ P.lam) :
    stateToVec (extPt8 P Gam) ∈ combReduced6to8Polytope P Gam .c8 := by
  have ha2 := (extPt8_aE2_iff hP (div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le)).1.mpr hmin
  obtain ⟨_, hh, hmu, hHP, hLP, hC, hN, hH1, hH2C, hH2N, hH3⟩ := extPt8_flows hP hmin hle
  have h2C := hH2C; have h2N := hH2N
  rw [flowH2CEq_def, extPt8_def] at h2C; rw [flowH2NEq_def, extPt8_def] at h2N
  have hp : 0 ≤ P.lam2 + P.b2 * (extPt8 P Gam).h2C + P.b2 * (extPt8 P Gam).h2N :=
    add_nonneg (add_nonneg hP.lam2_pos.le (mul_nonneg hP.b2_nonneg hh.2.1))
      (mul_nonneg hP.b2_nonneg hh.2.2.1)
  refine red6to8_common_rows (by rw [extPt8_def]) (by rw [extPt8_def]) (by rw [extPt8_def])
    (by rw [extPt8_def]) (extPt8_totalCap_eq P Gam) hh hmu hHP hLP hC hN hH1 hH2C hH2N hH3
    (by simp [red6to8EqLin, red6to8EqRhs, stateToVec_2, extPt8_def])
    (by simp [red6to8EqLin, red6to8EqRhs, stateToVec_3, extPt8_def])
    (by simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply, stateToVec_5, stateToVec_6,
          extPt8_def]; ring) fun k ↦ ?_
  have := mul_nonneg hp (sub_nonneg.mpr ha2.2); have := mul_nonneg hp ha2.1
  fin_cases k <;> simp only [red6to8IneqLin, red6to8IneqRhs, lin8R_apply, stateToVec_4,
    stateToVec_5, stateToVec_6, stateToVec_7, repoMatrixFree_apply_10, repoMatrixFree_apply_11,
    repoMatrixFree_apply_12, repoMatrixFree_apply_13, repoMatrixFree_apply_20,
    repoMatrixFree_apply_21, repoMatrixFree_apply_22, repoMatrixFree_apply_23,
    extPt8_def] at * <;> linarith

theorem combReduced6to8Polytope_c8_eq_singleton {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} (hmin : gamMin8 P ≤ Gam) (hle : Gam ≤ P.lam) :
    combReduced6to8Polytope P Gam .c8 = {stateToVec (extPt8 P Gam)} := by
  ext v
  refine ⟨fun hv ↦ ?_,
    fun hv ↦ hv.symm ▸ stateToVec_extPt8_mem_combReduced6to8Polytope hP hmin hle⟩
  rw [mem_combReduced6to8Polytope_iff] at hv
  obtain ⟨hv4, hv7, hD, _⟩ := red6to8_conservation hP hv.1
  have hv56 : v 5 + v 6 = (P.lam - Gam) / D678 P :=
    eq_div_of_mul_eq (D678_pos hP).ne' (by linarith [hD])
  rw [hv56] at hv4 hv7
  have h0 := hv.1 0; have h3 := hv.1 3; have h5 := hv.1 5; have h6 := hv.1 6; have h7 := hv.1 7
  simp only [red6to8EqLin, red6to8EqRhs, lin8R_apply] at h0 h3 h5 h6 h7; rw [hv4] at h0
  have hv5 : v 5 = P.pc * ((P.lam - Gam) / D678 P) := by linear_combination h7 + P.pc * hv56
  have hv6 : v 6 = (1 - P.pc) * ((P.lam - Gam) / D678 P) := by
    linear_combination -h7 + (1 - P.pc) * hv56
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0, stateToVec_1,
      stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7,
      extPt8_def] <;> linarith

theorem combReduced6to8Polytope_c8_extremePoints {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} (hmin : gamMin8 P ≤ Gam) (hle : Gam ≤ P.lam) :
    Set.extremePoints ℝ (combReduced6to8Polytope P Gam .c8) = {stateToVec (extPt8 P Gam)} := by
  rw [combReduced6to8Polytope_c8_eq_singleton hP hmin hle, extremePoints_singleton]

private def affineVec8 (c₀ c₁ : Fin 8 → ℝ) : ℝ →ᵃ[ℝ] (Fin 8 → ℝ) where
  toFun Gam := c₀ + Gam • c₁
  linear := LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) c₁
  map_vadd' p v := by ext i; simp [vadd_eq_add]; ring

theorem extPt6_stateToVec_affine_of_b2_eq_zero_or_p_eq_one {P : HospitalParams}
    (hP : P.WellPosed) (hcond : P.b2 = 0 ∨ P.p = 1) :
    ∃ L : ℝ →ᵃ[ℝ] (Fin 8 → ℝ), ∀ Gam : ℝ, stateToVec (extPt6 P Gam) = L Gam := by
  let H0 := P.lam / D678 P; let H1 := -1 / D678 P
  let m0 := P.lam1 + P.b1 * c1Coeff P * H0; let m1 := P.b1 * c1Coeff P * H1
  let mk (n0 n1 : ℝ) := affineVec8
    ![m0, -m0 - n0, 0, n0, c1Coeff P * H0, (1 - (1 - P.pc) * rho678 P) * H0,
      (1 - P.pc) * rho678 P * H0, c3Coeff P * H0]
    ![m1, 1 - m1 - n1, 0, n1, c1Coeff P * H1, (1 - (1 - P.pc) * rho678 P) * H1,
      (1 - P.pc) * rho678 P * H1, c3Coeff P * H1]
  rcases hcond with h | h
  on_goal 1 => refine ⟨mk (P.lam2 * (1 - P.pc) * P.p + (1 - P.p) * (1 - P.pc) * Wrem678 P / P.pc *
      H0) ((1 - P.p) * (1 - P.pc) * Wrem678 P / P.pc * H1), fun Gam ↦ ?_⟩
  on_goal 2 => refine ⟨mk (P.lam2 * (1 - P.pc) + P.b2 * (1 - P.pc) * rho678 P * H0)
      (P.b2 * (1 - P.pc) * rho678 P * H1), fun Gam ↦ ?_⟩
  all_goals
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mk, affineVec8, AffineMap.coe_mk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, stateToVec_0, stateToVec_1, stateToVec_2,
        stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7, extPt6_def, h,
        m0, m1, H0, H1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      field_simp [(D678_pos hP).ne', hP.pc_pos.ne', hP.lam2_pos.ne'] <;> ring

theorem extPt7_stateToVec_affine_of_b2_eq_zero_or_p_eq_one {P : HospitalParams}
    (hP : P.WellPosed) (hcond : P.b2 = 0 ∨ P.p = 1) :
    ∃ L : ℝ →ᵃ[ℝ] (Fin 8 → ℝ), ∀ Gam : ℝ, stateToVec (extPt7 P Gam) = L Gam := by
  let H0 := P.lam / D678 P; let H1 := -1 / D678 P
  let m0 := P.lam1 + P.b1 * c1Coeff P * H0; let m1 := P.b1 * c1Coeff P * H1
  let mk (n0 n1 : ℝ) := affineVec8
    ![m0, -m0 - n0, n0, 0, c1Coeff P * H0, P.pc * rho678 P * H0,
      (1 - P.pc * rho678 P) * H0, c3Coeff P * H0]
    ![m1, 1 - m1 - n1, n1, 0, c1Coeff P * H1, P.pc * rho678 P * H1,
      (1 - P.pc * rho678 P) * H1, c3Coeff P * H1]
  rcases hcond with h | h
  on_goal 1 => refine ⟨mk (P.lam2 * P.pc * P.p + (1 - P.p) * P.pc * Wrem678 P / (1 - P.pc) * H0)
      ((1 - P.p) * P.pc * Wrem678 P / (1 - P.pc) * H1), fun Gam ↦ ?_⟩
  on_goal 2 => refine ⟨mk (P.lam2 * P.pc + P.b2 * P.pc * rho678 P * H0)
      (P.b2 * P.pc * rho678 P * H1), fun Gam ↦ ?_⟩
  all_goals
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mk, affineVec8, AffineMap.coe_mk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, stateToVec_0, stateToVec_1, stateToVec_2,
        stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7, extPt7_def, h,
        m0, m1, H0, H1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      field_simp [(D678_pos hP).ne', (sub_pos.mpr hP.pc_lt_one).ne', hP.lam2_pos.ne'] <;> ring

private lemma c678_lt_lam_and_cand {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} {x : FluidState} (hx : Combination.IsFeasibleIn P Gam c x)
    (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) (hqC : x.qC = 0) (hqN : x.qN = 0)
    (hcap : x.totalCap = Gam) (h2pos : 0 < x.h2C + x.h2N)
    (hsub : ∀ y, Combination.IsFeasibleIn P Gam c y → y.aE1 = 1 ∧ y.aE3 = 1) :
    Gam < P.lam ∧ Combination.IsCandidateOpt P Gam c x := by
  have hsum := h2_sum_eq_of_aE1_aE3_eq_one hP hx.1 ha1 ha3
  rw [hqC, hqN, hcap, add_zero, zero_mul, add_zero] at hsum
  have hlt : Gam < P.lam := by linarith [(div_pos_iff_of_pos_right (D678_pos hP)).mp (hsum ▸ h2pos)]
  refine ⟨hlt, hx, fun y hy ↦ ?_⟩
  rw [objective_eq_of_aE1_aE3_eq_one hP hx.1 ha1 ha3, hqC, hqN, hcap, add_zero, zero_mul, add_zero]
  exact objective_ge_extObj678_of_aE1_aE3_eq_one hP hy.1 (hsub y hy).1 (hsub y hy).2

private lemma c678_h2C_pos {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hxF : IsFeasible P Gam x) (ha2 : x.aE2 < 1) (haC : x.aC = 0) : 0 < x.h2C := by
  have h := hxF.flowH2C; rw [flowH2CEq_def, haC, sub_zero, mul_one] at h
  have := mul_pos (add_pos_of_pos_of_nonneg (mul_pos hP.pc_pos hP.lam2_pos)
    (mul_nonneg hxF.h_nonneg.2.1 hP.b2_nonneg)) (sub_pos.mpr ha2)
  have := mul_nonneg (add_nonneg (mul_nonneg hxF.h_nonneg.2.2.2 hP.d32_nonneg)
    (mul_nonneg hxF.h_nonneg.1 hP.d12_nonneg)) hP.pc_pos.le
  exact pos_of_mul_pos_left (by linarith) (den2_678_pos hP).le

/-- Zero-clinic Combination `6` feasibility correspondence with `combReduced6to8Polytope`. -/
theorem stateToVec_mem_combReduced6to8Polytope_of_c6 {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c6 x)
    (haC : x.aC = 0) (hcap : x.totalCap = Gam) :
    stateToVec x ∈ combReduced6to8Polytope P Gam .c6 ∧ x = extPt6 P Gam := by
  have hxF := hx.1; obtain ⟨ha1, ha2, ha3⟩ := hx.2.1; obtain ⟨haC', haN⟩ := hx.2.2
  have hmuC : x.muC = 0 := by have h := hxF.flowC; rw [flowCEq_def, haC] at h; linarith
  have hqC : x.qC = 0 := by rw [hxF.qC_cong haC'.2, hmuC, zero_mul]
  have h2C := c678_h2C_pos hP hxF ha2.2 haC
  obtain ⟨hlt, hcand⟩ := c678_lt_lam_and_cand hP hx ha1 ha3 hqC (hxF.qN_full haN) hcap
    (by linarith [hxF.h_nonneg.2.2.1]) fun _ hy ↦ ⟨hy.2.1.1, hy.2.1.2.2⟩
  have hxeq := eq_extPt6_of_isCandidateOpt hP hlt hcand (.inr ⟨haC, hcap⟩)
  exact ⟨hxeq ▸ stateToVec_extPt6_mem_combReduced6to8Polytope hP
    (gamMin6_le_of_isFeasibleIn_c6 hP hx) hlt.le, hxeq⟩

/-- Zero-clinic Combination `7` feasibility correspondence with `combReduced6to8Polytope`. -/
theorem stateToVec_mem_combReduced6to8Polytope_of_c7 {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c7 x)
    (haN : x.aN = 0) (hcap : x.totalCap = Gam) :
    stateToVec x ∈ combReduced6to8Polytope P Gam .c7 ∧ x = extPt7 P Gam := by
  have hxF := hx.1; obtain ⟨ha1, ha2, ha3⟩ := hx.2.1; obtain ⟨haC, haN'⟩ := hx.2.2
  have hmuN : x.muN = 0 := by have h := hxF.flowN; rw [flowNEq_def, haN] at h; linarith
  have hqN : x.qN = 0 := by rw [hxF.qN_cong haN'.2, hmuN, zero_mul]
  have h2N : 0 < x.h2N := by
    have h := hxF.flowH2N; rw [flowH2NEq_def, haN, sub_zero, mul_one] at h
    have := mul_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hP.pc_lt_one) hP.lam2_pos)
      (mul_nonneg hxF.h_nonneg.2.2.1 hP.b2_nonneg)) (sub_pos.mpr ha2.2)
    have := mul_nonneg (add_nonneg (mul_nonneg hxF.h_nonneg.2.2.2 hP.d32_nonneg)
      (mul_nonneg hxF.h_nonneg.1 hP.d12_nonneg)) (sub_nonneg.mpr hP.pc_lt_one.le)
    exact pos_of_mul_pos_left (by linarith) (den2_678_pos hP).le
  obtain ⟨hlt, hcand⟩ := c678_lt_lam_and_cand hP hx ha1 ha3 (hxF.qC_full haC) hqN hcap
    (by linarith [hxF.h_nonneg.2.1]) fun _ hy ↦ ⟨hy.2.1.1, hy.2.1.2.2⟩
  have hxeq := eq_extPt7_of_isCandidateOpt hP hlt hcand (.inr ⟨haN, hcap⟩)
  exact ⟨hxeq ▸ stateToVec_extPt7_mem_combReduced6to8Polytope hP
    (gamMin7_le_of_isFeasibleIn_c7 hP hx) hlt.le, hxeq⟩

/-- Zero-clinic Combination `8` feasibility correspondence with `combReduced6to8Polytope`. -/
theorem stateToVec_mem_combReduced6to8Polytope_of_c8 {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c8 x)
    (haC : x.aC = 0) (haN : x.aN = 0) (hcap : x.totalCap = Gam) :
    stateToVec x ∈ combReduced6to8Polytope P Gam .c8 ∧ x = extPt8 P Gam := by
  have hxF := hx.1; obtain ⟨ha1, ha2, ha3⟩ := hx.2.1; obtain ⟨haC', haN'⟩ := hx.2.2
  have hmuC : x.muC = 0 := by have h := hxF.flowC; rw [flowCEq_def, haC] at h; linarith
  have hmuN : x.muN = 0 := by have h := hxF.flowN; rw [flowNEq_def, haN] at h; linarith
  have hqC : x.qC = 0 := by rw [hxF.qC_cong haC'.2, hmuC, zero_mul]
  have hqN : x.qN = 0 := by rw [hxF.qN_cong haN'.2, hmuN, zero_mul]
  have h2C := c678_h2C_pos hP hxF ha2.2 haC
  obtain ⟨hlt, hcand⟩ := c678_lt_lam_and_cand hP hx ha1 ha3 hqC hqN hcap
    (by linarith [hxF.h_nonneg.2.2.1]) fun _ hy ↦ ⟨hy.2.1.1, hy.2.1.2.2⟩
  have hxeq := eq_extPt8_of_isCandidateOpt hP hlt hcand (.inr ⟨haC, haN, hcap⟩)
  exact ⟨hxeq ▸ stateToVec_extPt8_mem_combReduced6to8Polytope hP
    (gamMin8_le_of_isFeasibleIn_c8 hP hx) hlt.le, hxeq⟩

/-! ### 2. Full-Capacity Optimum, `extremeSet`, and Global Attainment -/

/-- Explicit full-efficiency optimal state for `P.lam ≤ Gam` (Combination `1`, objective `0`). -/
noncomputable def fullCapOptState (P : HospitalParams) : FluidState where
  aE1 := 1; aE2 := 1; aE3 := 1; aC := 1; aN := 1
  muE1 := P.lam1; muE23 := P.lam3 + (1 - P.p) * P.lam2
  muC := P.p * P.lam2 * P.pc; muN := P.p * P.lam2 * (1 - P.pc)
  qE1 := 0; qE23 := 0; qC := 0; qN := 0; h1 := 0; h2C := 0; h2N := 0; h3 := 0

lemma fullCapOptState_totalCap (P : HospitalParams) : (fullCapOptState P).totalCap = P.lam := by
  rw [FluidState.totalCap_def, HospitalParams.lam_def]; dsimp [fullCapOptState]; ring

lemma fullCapOptState_objective (P : HospitalParams) : objective P (fullCapOptState P) = 0 := by
  rw [objective_def]; dsimp [fullCapOptState]; ring

theorem fullCapOptState_isFeasibleIn_c1 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : P.lam ≤ Gam) : Combination.IsFeasibleIn P Gam .c1 (fullCapOptState P) := by
  let h0 : ∀ {a : ℝ}, a < a → False := fun h ↦ absurd h (lt_irrefl _)
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩,
    ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, le_rfl⟩,
    fun h ↦ (h0 h).elim, fun h ↦ (h0 h).elim, fun h ↦ (h0 h).elim,
    ⟨hP.lam1_pos.le,
      add_nonneg hP.lam3_pos.le (mul_nonneg (sub_nonneg.mpr hP.p_le_one) hP.lam2_pos.le),
      mul_nonneg (mul_nonneg hP.p_nonneg hP.lam2_pos.le) hP.pc_pos.le,
      mul_nonneg (mul_nonneg hP.p_nonneg hP.lam2_pos.le) (sub_nonneg.mpr hP.pc_lt_one.le)⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl, fun h ↦ (h0 h).elim, fun _ ↦ rfl,
    fun h ↦ (h0 h).elim, fun _ h ↦ (h0 h).elim, fun _ h ↦ (h0 h).elim, fun _ ↦ rfl,
    fun h ↦ (h0 h).elim, fun _ ↦ rfl, fun h ↦ (h0 h).elim,
    (fullCapOptState_totalCap P).symm ▸ hGam⟩, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩ <;>
    (simp only [flowHPEq_def, flowLPEq_def, flowCEq_def, flowNEq_def, flowH1Eq_def,
      flowH2CEq_def, flowH2NEq_def, flowH3Eq_def, fullCapOptState]; ring)

theorem fullCapOptState_isOptimal {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : P.lam ≤ Gam) : IsOptimal P Gam (fullCapOptState P) :=
  (fullCapOptState_isFeasibleIn_c1 hP hGam).1.isOptimal_of_objective_eq_zero hP
    (fullCapOptState_objective P)

/-- The `19` enumerated candidate extreme points for `Gam < P.lam` (`3` from Combinations `6`–`8`
and `16` from Combinations `9`–`16`). -/
noncomputable def extPtsSubLam (P : HospitalParams) (Gam : ℝ) : List FluidState :=
  extPts6to8 P Gam ++ extPts9to16 P Gam

lemma extPtsSubLam_def (P : HospitalParams) (Gam : ℝ) :
    extPtsSubLam P Gam = extPts6to8 P Gam ++ extPts9to16 P Gam := by rfl

lemma extPtsSubLam_length (P : HospitalParams) (Gam : ℝ) : (extPtsSubLam P Gam).length = 19 := by
  simp [extPtsSubLam, extPts6to8_def, extPts9to16_def, LinBasis.all_def]

lemma mem_extPtsSubLam_iff {P : HospitalParams} {Gam : ℝ} {x : FluidState} :
    x ∈ extPtsSubLam P Gam ↔ x ∈ extPts6to8 P Gam ∨ x ∈ extPts9to16 P Gam := by
  simp [extPtsSubLam]

lemma totalCap_eq_of_mem_extPtsSubLam {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : x ∈ extPtsSubLam P Gam) : x.totalCap = Gam := by
  rcases mem_extPtsSubLam_iff.mp hx with h68 | h916
  · rcases mem_extPts6to8_iff.mp h68 with rfl | rfl | rfl
    · exact extPt6_totalCap_eq P Gam
    · exact extPt7_totalCap_eq P Gam
    · exact extPt8_totalCap_eq P Gam
  · rcases mem_extPts9to16_iff.mp h916 with ⟨b, rfl⟩
    have h4 := basisVec_combEqLin hP Gam b 4; rw [combEqLin_4, combEqRhs_4] at h4
    simpa [FluidState.totalCap_def, basisState_def] using h4

/-- Complete single-period extreme-point candidate set `E(P, Gam)` (`thm: 6to8space`,
`thm: 9to16space`, Table 3). -/
noncomputable def extremeSet (P : HospitalParams) (Gam : ℝ) : List FluidState :=
  if P.lam ≤ Gam then [fullCapOptState P] else extPtsSubLam P Gam

lemma extremeSet_of_lam_le {P : HospitalParams} {Gam : ℝ} (hGam : P.lam ≤ Gam) :
    extremeSet P Gam = [fullCapOptState P] := by simp [extremeSet, hGam]

lemma extremeSet_of_lt_lam {P : HospitalParams} {Gam : ℝ} (hGam : Gam < P.lam) :
    extremeSet P Gam = extPtsSubLam P Gam := by simp [extremeSet, not_le_of_gt hGam]

lemma mem_extremeSet_isFeasible_totalCap {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : x ∈ extremeSet P Gam) : x.totalCap = min P.lam Gam := by
  by_cases h : P.lam ≤ Gam
  · rw [extremeSet_of_lam_le h, List.mem_singleton] at hx
    rw [hx, fullCapOptState_totalCap, min_eq_left h]
  · have hlt : Gam < P.lam := lt_of_not_ge h
    rw [extremeSet_of_lt_lam hlt] at hx
    rw [totalCap_eq_of_mem_extPtsSubLam hP hx, min_eq_right hlt.le]

private lemma vecToState_dens_pos {P : HospitalParams} (hP : P.WellPosed) (c : Combination)
    {v : Fin 8 → ℝ} (hnn : ∀ i : Fin 8, 0 ≤ v i) :
    0 ≤ (vecToState P c v).qC ∧ 0 ≤ (vecToState P c v).qN ∧
      0 < P.lam1 + P.b1 * v 4 + ((vecToState P c v).qC + (vecToState P c v).qN) * P.d21 ∧
      0 < P.lam2 * P.pc + P.b2 * v 5 ∧ 0 < P.lam2 * (1 - P.pc) + P.b2 * v 6 ∧
      0 < P.lam3 + P.b3 * v 7 := by
  have hqC : 0 ≤ (vecToState P c v).qC := by
    rw [vecToState_qC]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hnn 2) hP.tauC_pos.le]
  have hqN : 0 ≤ (vecToState P c v).qN := by
    rw [vecToState_qN]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hnn 3) (tauN_pos hP).le]
  have hd1 : 0 < P.lam1 + P.b1 * v 4 + ((vecToState P c v).qC + (vecToState P c v).qN) * P.d21 := by
    have := mul_nonneg hP.b1_nonneg (hnn 4)
    have := mul_nonneg (add_nonneg hqC hqN) hP.d21_nonneg
    linarith [hP.lam1_pos]
  exact ⟨hqC, hqN, hd1,
    add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos hP.pc_pos) (mul_nonneg hP.b2_nonneg (hnn 5)),
    add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one))
      (mul_nonneg hP.b2_nonneg (hnn 6)),
    add_pos_of_pos_of_nonneg hP.lam3_pos (mul_nonneg hP.b3_nonneg (hnn 7))⟩

private lemma vecToState_isRelaxedFeasible_of_mem_combClosedPolytope {P : HospitalParams}
    (hP : P.WellPosed) {Gam : ℝ} {c : Combination} {v : Fin 8 → ℝ}
    (hv : v ∈ combClosedPolytope P Gam c) : IsRelaxedFeasible P Gam (vecToState P c v) := by
  rw [mem_combClosedPolytope_iff] at hv; rcases hv with ⟨heq, hnn, hsl⟩
  set x := vecToState P c v
  have h0 := heq 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at h0
  have h1 := heq 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at h1
  have h2 := heq 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at h2
  have h3 := heq 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at h3
  have h4 := heq 4; have h5 := heq 5; have h6 := heq 6; have h7 := heq 7
  rw [combEqLin_4, combEqRhs_4] at h4; rw [combEqLin_5, combEqRhs_5] at h5
  rw [combEqLin_6, combEqRhs_6] at h6; rw [combEqLin_7, combEqRhs_7] at h7
  have hs0 := hsl 0; have hs1 := hsl 1; have hs2 := hsl 2
  rw [combSlackLin_0, combSlackRhs_0] at hs0
  rw [combSlackLin_1, combSlackRhs_1] at hs1; rw [combSlackLin_2, combSlackRhs_2] at hs2
  obtain ⟨hqC_nn, hqN_nn, hden1, hden2C, hden2N, hden3⟩ := vecToState_dens_pos hP c hnn
  have haE1 : 0 ≤ x.aE1 ∧ x.aE1 ≤ 1 := by
    rw [vecToState_aE1]; cases h : c.isHpedFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨div_nonneg (hnn 0) hden1.le, (div_le_one hden1).mpr ?_⟩
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [vecToState_qC, vecToState_qN, h, hcf, hnf, Bool.false_eq_true,
          ↓reduceIte] at hs0 ⊢ <;> linarith
    · simp
  have haE3 : 0 ≤ x.aE3 ∧ x.aE3 ≤ 1 := by
    rw [vecToState_aE3]; cases h : c.isHpedFull <;>
      [simp; (simp only [↓reduceIte]; exact ⟨div_nonneg (hnn 1) hden3.le,
        (div_le_one hden3).mpr (by simp only [h, ↓reduceIte] at hs0; linarith)⟩)]
  have haC : 0 ≤ x.aC ∧ x.aC ≤ 1 := by
    rw [vecToState_aC]; cases h : c.isCFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨div_nonneg (hnn 2) hden2C.le,
        (div_le_one hden2C).mpr (by simp only [h, Bool.false_eq_true, ↓reduceIte] at hs1; linarith)⟩
    · simp
  have haN : 0 ≤ x.aN ∧ x.aN ≤ 1 := by
    rw [vecToState_aN]; cases h : c.isNFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨div_nonneg (hnn 3) hden2N.le,
        (div_le_one hden2N).mpr (by simp only [h, Bool.false_eq_true, ↓reduceIte] at hs2; linarith)⟩
    · simp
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
    cases hhf : c.isHpedFull <;>
      [simp [hv1z hhf]; (simp only [↓reduceIte]; rw [mul_div_cancel₀ _ hden3.ne']; ring)]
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
  exact
    { aE1_mem := haE1, aE2_mem := by simp [x], aE3_mem := haE3, aC_mem := haC, aN_mem := haN,
      aE_order := ⟨by rw [vecToState_aE2]; exact haE3.1, by
        cases h : c.isHpedFull <;> [rw [vecToState_aE3, h]; rw [vecToState_aE1, h]] <;>
          simp [haE1.1, haE3.2]⟩,
      prio := ⟨by cases h : c.isHpedFull <;> simp [x, vecToState_aE1, vecToState_aE3, h],
        by cases h : c.isHpedFull <;> simp [x, vecToState_aE1, h, hv1z],
        by simp [x, vecToState_aE2]⟩,
      mu_nonneg := ⟨by simp [x, hnn 0], by simp [x, hnn 1], by simp [x, hnn 2], by simp [x, hnn 3]⟩,
      q_nonneg := ⟨by rw [vecToState_qE1]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (hnn 0) hP.tauE1_pos.le],
        by rw [vecToState_qE23]; split_ifs <;>
          [exact mul_nonneg (hnn 1) hP.tauE3_pos.le; exact le_rfl], hqC_nn, hqN_nn⟩,
      h_nonneg := ⟨by simp [x, hnn 4], by simp [x, hnn 5], by simp [x, hnn 6], by simp [x, hnn 7]⟩,
      flows := ⟨hflowHP, hflowLP, hflowC, hflowN,
        by rw [flowH1Eq_def, vecToState_h1, vecToState_h2C, vecToState_h2N]
           rw [flowHPEq_def, vecToState_h1, vecToState_muE1] at hflowHP
           simp only [x, vecToState_qC, vecToState_qN] at hflowHP ⊢
           cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
             simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte] at h0 hflowHP ⊢ <;> linarith,
        by rw [flowH2CEq_def, vecToState_aE2, vecToState_h1, vecToState_h2C, vecToState_h3]
           rw [flowCEq_def, vecToState_aE2, vecToState_h2C, vecToState_muC] at hflowC; linarith,
        by rw [flowH2NEq_def, vecToState_aE2, vecToState_h1, vecToState_h2N, vecToState_h3]
           rw [flowNEq_def, vecToState_aE2, vecToState_h2N, vecToState_muN] at hflowN; linarith,
        by rw [flowH3Eq_def, vecToState_h2C, vecToState_h2N, vecToState_h3]
           rw [flowLPEq_def, vecToState_aE2, vecToState_h3, vecToState_muE23] at hflowLP; linarith⟩,
      q_le := ⟨by rw [vecToState_qE1, vecToState_muE1]; split_ifs <;>
          [exact mul_nonneg (hnn 0) hP.tauE1_pos.le; exact le_rfl],
        by rw [vecToState_qE23, vecToState_muE23]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (hnn 1) hP.tauE3_pos.le],
        by rw [vecToState_qC, vecToState_muC]; split_ifs <;>
          [exact mul_nonneg (hnn 2) hP.tauC_pos.le; exact le_rfl],
        by rw [vecToState_qN, vecToState_muN]; split_ifs <;>
          [exact mul_nonneg (hnn 3) (tauN_pos hP).le; exact le_rfl]⟩,
      inds := ⟨by cases h : c.isHpedFull <;> simp [x, vecToState_aE1, vecToState_qE1, h],
        by cases h : c.isHpedFull <;> simp [x, vecToState_qE1, h, hv1z],
        by simp [x, vecToState_aE2],
        by cases h : c.isHpedFull <;> simp [x, vecToState_aE3, vecToState_qE23, h],
        by cases h : c.isCFull <;> simp [x, vecToState_aC, vecToState_qC, h],
        by cases h : c.isNFull <;> simp [x, vecToState_aN, vecToState_qN, h]⟩,
      cap_le := by rw [FluidState.totalCap_def]; simpa [x] using h4.le }

private noncomputable def unitCount (x : FluidState) : ℕ :=
  (if x.aE1 = 1 then 1 else 0) + (if x.aE2 = 1 then 1 else 0) +
  (if x.aE3 = 1 then 1 else 0) + (if x.aC = 1 then 1 else 0) + (if x.aN = 1 then 1 else 0)

private lemma unitCount_le_five (x : FluidState) : unitCount x ≤ 5 := by
  dsimp [unitCount]; split_ifs <;> omega

private lemma nat_ite_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then 1 else 0) ≤ (if q then 1 else 0) := by by_cases hp : p <;> simp [hp, h]

private lemma unitCount_lt_vecToState {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} {x : FluidState} {v : Fin 8 → ℝ}
    (hc : c.IsLinComb) (hin : c.InComb x) (hv : v ∈ combClosedPolytope P Gam c)
    (hnsl : ¬ ∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v) :
    unitCount x < unitCount (vecToState P c v) := by
  rw [mem_combClosedPolytope_iff] at hv; rcases hv with ⟨_, hnn, hsl⟩
  set y := vecToState P c v
  have hfl : x.aE2 = 0 ∧ (c.isHpedFull = true → x.aE1 = 1 ∧ x.aE3 < 1) ∧
      (c.isHpedFull = false → x.aE1 < 1 ∧ x.aE3 = 0) ∧
      (c.isCFull = true → x.aC = 1) ∧ (c.isCFull = false → x.aC < 1) ∧
      (c.isNFull = true → x.aN = 1) ∧ (c.isNFull = false → x.aN < 1) := by
    rw [Combination.isLinComb_iff] at hc; rw [Combination.inComb_def] at hin
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
        Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies, and_true, true_and] <;>
      tauto
  have h1 : x.aE1 = 1 → y.aE1 = 1 := fun hx1 ↦ by
    cases h : c.isHpedFull <;> [exact absurd hx1 (hfl.2.2.1 h).1.ne; simp [y, vecToState_aE1, h]]
  have h2 : x.aE2 ≠ 1 := by rw [hfl.1]; norm_num
  have h3 : x.aE3 ≠ 1 := by
    cases h : c.isHpedFull <;> [(rw [(hfl.2.2.1 h).2]; norm_num); exact (hfl.2.1 h).2.ne]
  have hC : x.aC = 1 → y.aC = 1 := fun hxC ↦ by
    cases h : c.isCFull <;> [exact absurd hxC (hfl.2.2.2.2.1 h).ne; simp [y, vecToState_aC, h]]
  have hN : x.aN = 1 → y.aN = 1 := fun hxN ↦ by
    cases h : c.isNFull <;> [exact absurd hxN (hfl.2.2.2.2.2.2 h).ne; simp [y, vecToState_aN, h]]
  obtain ⟨_, _, hden1, hden2C, hden2N, hden3⟩ := vecToState_dens_pos hP c hnn
  have hstrict : (x.aE1 ≠ 1 ∧ y.aE1 = 1) ∨ (x.aE3 ≠ 1 ∧ y.aE3 = 1) ∨
      (x.aC ≠ 1 ∧ y.aC = 1) ∨ (x.aN ≠ 1 ∧ y.aN = 1) := by
    push Not at hnsl; rcases hnsl with ⟨k, hk⟩; have heq := le_antisymm hk (hsl k)
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
      combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2] at heq
    · cases h : c.isHpedFull
      · refine Or.inl ⟨(hfl.2.2.1 h).1.ne, ?_⟩
        rw [vecToState_aE1, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_eq_one_iff_eq hden1.ne']
        cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
          simp only [vecToState_qC, vecToState_qN, h, hcf, hnf, Bool.false_eq_true,
            ↓reduceIte] at heq ⊢ <;> linarith
      · refine Or.inr (Or.inl ⟨h3, ?_⟩)
        rw [vecToState_aE3, h]; simp only [↓reduceIte]; rw [div_eq_one_iff_eq hden3.ne']
        simp only [h, ↓reduceIte] at heq; linarith
    · cases h : c.isCFull
      · refine Or.inr (Or.inr (Or.inl ⟨(hfl.2.2.2.2.1 h).ne, ?_⟩))
        rw [vecToState_aC, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_eq_one_iff_eq hden2C.ne']; simp only [h, Bool.false_eq_true, ↓reduceIte] at heq
        linarith
      · simp only [h, ↓reduceIte] at heq; norm_num at heq
    · cases h : c.isNFull
      · refine Or.inr (Or.inr (Or.inr ⟨(hfl.2.2.2.2.2.2 h).ne, ?_⟩))
        rw [vecToState_aN, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_eq_one_iff_eq hden2N.ne']; simp only [h, Bool.false_eq_true, ↓reduceIte] at heq
        linarith
      · simp only [h, ↓reduceIte] at heq; norm_num at heq
  have hl1 := nat_ite_le h1; have hl2 := nat_ite_le (fun h ↦ absurd h h2 : x.aE2 = 1 → y.aE2 = 1)
  have hl3 := nat_ite_le (fun h ↦ absurd h h3 : x.aE3 = 1 → y.aE3 = 1)
  have hlC := nat_ite_le hC; have hlN := nat_ite_le hN; dsimp [unitCount]
  rcases hstrict with ⟨ha, hy⟩ | ⟨ha, hy⟩ | ⟨ha, hy⟩ | ⟨ha, hy⟩ <;>
    simp only [ha, hy, ↓reduceIte] at hl1 hl3 hlC hlN ⊢ <;> omega

private lemma comb_cases_split (c : Combination) :
    (c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5) ∨
      c = .c6 ∨ c = .c7 ∨ c = .c8 ∨ c.IsLinComb := by cases c <;> simp

/-- Global attainment on the `19` sub-lambda extreme points (`thm: 6to8space`, `thm: 9to16space`).
-/
theorem exists_isOptimal_mem_extPtsSubLam {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) (hlt : Gam < P.lam) :
    ∃ x ∈ extPtsSubLam P Gam, IsOptimal P Gam x := by
  have haux : ∀ n : ℕ, ∀ x : FluidState, IsOptimal P Gam x → 5 - unitCount x = n →
      ∃ y ∈ extPtsSubLam P Gam, IsOptimal P Gam y := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxO hn; obtain ⟨c, hx⟩ := Combination.exhaustive hxO.1
      rcases comb_cases_split c with h15 | rfl | rfl | rfl | hlin
      · exact False.elim (not_isFeasibleIn_one_to_five_of_lt_lam hP hlt h15 x hx)
      · have h := comb6_reduce_aC_zero hP hlt hx
        exact ⟨extPt6 P Gam, by simp [extPtsSubLam, extPts6to8_def], h.1.1.1,
          fun z hz ↦ h.2.1.trans (hxO.2 z hz)⟩
      · have h := comb7_reduce_aN_zero hP hlt hx
        exact ⟨extPt7 P Gam, by simp [extPtsSubLam, extPts6to8_def], h.1.1.1,
          fun z hz ↦ h.2.1.trans (hxO.2 z hz)⟩
      · have h := comb8_reduce_aC_aN_zero hP hlt hx
        exact ⟨extPt8 P Gam, by simp [extPtsSubLam, extPts6to8_def], h.1.1.1,
          fun z hz ↦ h.2.1.trans (hxO.2 z hz)⟩
      · have hmem : stateToVec x ∈ combClosedPolytope P Gam c :=
          combPolytope_subset_closed P Gam c
            (stateToVec_mem_combPolytope hP hlin hx (hxO.totalCap_eq_of_lt_lam hP hlt))
        obtain ⟨v, hv_ext, hv_min⟩ := exists_min_extremePoint_objective hP ⟨_, hmem⟩
        have hobj_v : objDual P v ≤ objective P x :=
          (objDual_stateToVec P x) ▸ hv_min (stateToVec x) hmem
        by_cases hsl : ∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v
        · obtain ⟨b, _, rfl, hb_mem, hb_feas, _⟩ :=
            exists_min_basisState_of_strict hP hlin hv_ext hsl
          exact ⟨basisState P Gam b, mem_extPtsSubLam_iff.mpr (.inr hb_mem), hb_feas.1,
            fun z hz ↦ by
              rw [basisState_def, ← objDual_vecToState]; exact hobj_v.trans (hxO.2 z hz)⟩
        · have hv_cl : v ∈ combClosedPolytope P Gam c := extremePoints_subset hv_ext
          have hrel := vecToState_isRelaxedFeasible_of_mem_combClosedPolytope hP hv_cl
          obtain ⟨x', hx'F, ha1, ha2, ha3, haC, haN, hobj_x'⟩ := hrel.exists_isFeasible_le hP
          have hx'O : IsOptimal P Gam x' := ⟨hx'F, fun z hz ↦
            (hobj_x'.trans ((objDual_vecToState P c v).symm ▸ hobj_v)).trans (hxO.2 z hz)⟩
          have huc_lt : unitCount x < unitCount x' := by
            simpa [unitCount, ha1, ha2, ha3, haC, haN] using
              unitCount_lt_vecToState hP hlin hx.2 hv_cl hsl
          have := unitCount_le_five x'; exact ih (5 - unitCount x') (by omega) x' hx'O rfl
  obtain ⟨x, hxO⟩ := exists_isOptimal hP hGam; exact haux (5 - unitCount x) x hxO rfl

/-- Main single-period extreme-point attainment theorem (`thm: 6to8space`, `thm: 9to16space`):
for every nonnegative capacity `Gam`, an optimal solution lies in `extremeSet P Gam`. -/
theorem exists_isOptimal_mem_extremeSet {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) : ∃ x ∈ extremeSet P Gam, IsOptimal P Gam x := by
  by_cases h : P.lam ≤ Gam
  · exact ⟨fullCapOptState P, by rw [extremeSet_of_lam_le h]; simp, fullCapOptState_isOptimal hP h⟩
  · have hlt : Gam < P.lam := lt_of_not_ge h
    rw [extremeSet_of_lt_lam hlt]; exact exists_isOptimal_mem_extPtsSubLam hP hGam hlt

/-- Every nonnegative capacity admits an optimal state in `extremeSet P Gam` together with its
active congestion combination. -/
theorem isFeasibleIn_mem_extremeSet {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) :
    ∃ x ∈ extremeSet P Gam, ∃ c : Combination,
      Combination.IsFeasibleIn P Gam c x ∧ IsOptimal P Gam x := by
  obtain ⟨x, hx_mem, hxO⟩ := exists_isOptimal_mem_extremeSet hP hGam
  obtain ⟨c, hc⟩ := Combination.exhaustive hxO.1
  exact ⟨x, hx_mem, c, hc, hxO⟩

/-! ### 3. Global Optimal Objective, Semicontinuity, and Sharp Discontinuity Witness -/

/-- Optimal single-period objective value as a function of total capacity `Gam`. -/
noncomputable def globalOptObj (P : HospitalParams) (Gam : ℝ) : ℝ :=
  sInf (objective P '' {x : FluidState | IsFeasible P Gam x})

lemma globalOptObj_def (P : HospitalParams) (Gam : ℝ) :
    globalOptObj P Gam = sInf (objective P '' {x : FluidState | IsFeasible P Gam x}) := by rfl

theorem globalOptObj_eq_objective_of_isOptimal {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsOptimal P Gam x) : globalOptObj P Gam = objective P x :=
  le_antisymm (csInf_le ⟨objective P x, fun _ ⟨z, hz, h⟩ ↦ h ▸ hx.2 z hz⟩ ⟨x, hx.1, rfl⟩)
    (le_csInf ⟨objective P x, ⟨x, hx.1, rfl⟩⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ hx.2 z hz)

theorem globalOptObj_le_of_isFeasible {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) : globalOptObj P Gam ≤ objective P x :=
  csInf_le ⟨0, fun _ ⟨_, hz, h⟩ ↦ h ▸ hz.objective_nonneg hP⟩ ⟨x, hx, rfl⟩

theorem globalOptObj_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} (hGam : 0 ≤ Gam) :
    0 ≤ globalOptObj P Gam := by
  obtain ⟨x, hx⟩ := exists_isOptimal hP hGam
  rw [globalOptObj_eq_objective_of_isOptimal hx]; exact hx.1.objective_nonneg hP

theorem globalOptObj_eq_zero_of_lam_le {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hle : P.lam ≤ Gam) : globalOptObj P Gam = 0 := by
  rw [globalOptObj_eq_objective_of_isOptimal (fullCapOptState_isOptimal hP hle),
    fullCapOptState_objective]

theorem globalOptObj_antitoneOn {P : HospitalParams} (hP : P.WellPosed) :
    AntitoneOn (globalOptObj P) (Set.Ici 0) := by
  intro G1 hG1 _ _ h12
  obtain ⟨x, hx⟩ := exists_isOptimal hP hG1
  rw [globalOptObj_eq_objective_of_isOptimal hx]
  exact globalOptObj_le_of_isFeasible hP (hx.1.mono_cap h12)

/-- Closed capacity domain on which `basisVec P Gam b ∈ combClosedPolytope P Gam b.comb`
with `0 ≤ Gam`. -/
def basisDomain (P : HospitalParams) (b : LinBasis) : Set ℝ :=
  {Gam | 0 ≤ Gam ∧ (∀ i : Fin 8, 0 ≤ basisVec P Gam b i) ∧
    ∀ k : Fin 3, combSlackRhs P b.comb k ≤ combSlackLin P b.comb k (basisVec P Gam b)}

lemma mem_basisDomain_iff (P : HospitalParams) (b : LinBasis) (Gam : ℝ) :
    Gam ∈ basisDomain P b ↔ 0 ≤ Gam ∧ (∀ i : Fin 8, 0 ≤ basisVec P Gam b i) ∧
      ∀ k : Fin 3, combSlackRhs P b.comb k ≤ combSlackLin P b.comb k (basisVec P Gam b) := by rfl

private lemma affineMap_real_eq (L : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : L x = L 0 + (L 1 - L 0) * x := by
  have h1 : L 1 = L.linear 1 + L 0 := by simpa using L.map_vadd (0 : ℝ) (1 : ℝ)
  have hx : L x = L.linear x + L 0 := by simpa using L.map_vadd (0 : ℝ) x
  have hlin : L.linear x = x * L.linear 1 := by
    simpa [smul_eq_mul] using L.linear.map_smul x (1 : ℝ)
  linear_combination hx + hlin - x * h1

private lemma affineMap_real_continuous (L : ℝ →ᵃ[ℝ] ℝ) : Continuous L := by
  rw [show (L : ℝ → ℝ) = fun x ↦ L 0 + (L 1 - L 0) * x from funext (affineMap_real_eq L)]; fun_prop

lemma isClosed_basisDomain (P : HospitalParams) (b : LinBasis) : IsClosed (basisDomain P b) := by
  have heq : basisDomain P b = Set.Ici 0 ∩
      ((⋂ i : Fin 8, {Gam : ℝ | 0 ≤ basisVec P Gam b i}) ∩
       ⋂ k : Fin 3, {Gam : ℝ |
         combSlackRhs P b.comb k ≤ combSlackLin P b.comb k (basisVec P Gam b)}) := by
    ext Gam; simp [mem_basisDomain_iff]
  rw [heq]; refine isClosed_Ici.inter
    ((isClosed_iInter fun i ↦ isClosed_le continuous_const ?_).inter
     (isClosed_iInter fun k ↦ isClosed_le continuous_const ?_))
  · rw [show (fun Gam ↦ basisVec P Gam b i) =
      ((LinearMap.proj i).toAffineMap.comp (basisVecAffineInCap P b)) from
      funext fun _ ↦ by simp [basisVecAffineInCap_apply]]; exact affineMap_real_continuous _
  · rw [show (fun Gam ↦ combSlackLin P b.comb k (basisVec P Gam b)) =
      ((combSlackLin P b.comb k).toAffineMap.comp (basisVecAffineInCap P b)) from
      funext fun _ ↦ by simp [basisVecAffineInCap_apply]]; exact affineMap_real_continuous _

theorem globalOptObj_le_extObj678AffineInCap {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : Gam ∈ Set.Icc (gamMin8 P) P.lam) :
    globalOptObj P Gam ≤ extObj678AffineInCap P Gam := by
  rcases eq_or_lt_of_le hGam.2 with rfl | hlt
  · rw [globalOptObj_eq_zero_of_lam_le hP le_rfl, extObj678AffineInCap_apply, sub_self, mul_zero]
  · have hle := globalOptObj_le_of_isFeasible hP
      ((isFeasibleIn_extPt8_iff hP Gam).mpr ⟨hGam.1, hlt⟩).1
    rwa [extPt8_obj_eq hP Gam, ← extObj678AffineInCap_apply] at hle

theorem globalOptObj_le_basisObjAffineInCap {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    {Gam : ℝ} (hGam : Gam ∈ basisDomain P b) :
    globalOptObj P Gam ≤ basisObjAffineInCap P b Gam := by
  have hv : basisVec P Gam b ∈ combClosedPolytope P Gam b.comb :=
    mem_combClosedPolytope_iff.mpr ⟨basisVec_combEqLin hP Gam b, hGam.2.1, hGam.2.2⟩
  obtain ⟨x', hx'F, _, _, _, _, _, hobj⟩ :=
    (vecToState_isRelaxedFeasible_of_mem_combClosedPolytope hP hv).exists_isFeasible_le hP
  exact (globalOptObj_le_of_isFeasible hP hx'F).trans
    (by simpa [basisObjAffineInCap_apply, basisState_def] using hobj)

private lemma mem_basisDomain_of_isFeasible {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) {b : LinBasis} (hx : IsFeasible P Gam (basisState P Gam b)) :
    Gam ∈ basisDomain P b := by
  set v := basisVec P Gam b; set y := basisState P Gam b
  have hy_eq : y = vecToState P b.comb v := basisState_def P Gam b
  have hnn : ∀ i : Fin 8, 0 ≤ v i := fun i ↦ by
    rw [← stateToVec_vecToState P b.comb v, ← hy_eq]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0, stateToVec_1,
        stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7] <;>
      first | exact hx.mu_nonneg.1 | exact hx.mu_nonneg.2.1 | exact hx.mu_nonneg.2.2.1 |
        exact hx.mu_nonneg.2.2.2 | exact hx.h_nonneg.1 | exact hx.h_nonneg.2.1 |
        exact hx.h_nonneg.2.2.1 | exact hx.h_nonneg.2.2.2
  obtain ⟨_, _, hden1, hden2C, hden2N, hden3⟩ := vecToState_dens_pos hP b.comb hnn
  refine ⟨hGam, hnn, fun k ↦ ?_⟩
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
    combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2]
  · cases h : b.comb.isHpedFull
    · have hle := (div_le_one hden1).mp (by simpa [hy_eq, vecToState_aE1, h] using hx.aE1_mem.2)
      cases hcf : b.comb.isCFull <;> cases hnf : b.comb.isNFull <;>
        simp only [vecToState_qC, vecToState_qN, hcf, hnf, Bool.false_eq_true,
          ↓reduceIte] at hle ⊢ <;> linarith
    · have hle := (div_le_one hden3).mp (by simpa [hy_eq, vecToState_aE3, h] using hx.aE3_mem.2)
      simp only [↓reduceIte]; linarith
  · cases h : b.comb.isCFull
    · have hle := (div_le_one hden2C).mp (by simpa [hy_eq, vecToState_aC, h] using hx.aC_mem.2)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp
  · cases h : b.comb.isNFull
    · have hle := (div_le_one hden2N).mp (by simpa [hy_eq, vecToState_aN, h] using hx.aN_mem.2)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp

theorem globalOptObj_eq_active_candidate {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) (hle : Gam ≤ P.lam) :
    (Gam ∈ Set.Icc (gamMin8 P) P.lam ∧ globalOptObj P Gam = extObj678AffineInCap P Gam) ∨
      ∃ b : LinBasis, Gam ∈ basisDomain P b ∧ globalOptObj P Gam = basisObjAffineInCap P b Gam := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · refine Or.inl ⟨⟨((gamMin8_lt_gamMin6 hP).trans (gamMin6_lt_lam hP)).le, le_rfl⟩, ?_⟩
    rw [globalOptObj_eq_zero_of_lam_le hP le_rfl, extObj678AffineInCap_apply, sub_self, mul_zero]
  · obtain ⟨x, hx_mem, hxO⟩ := exists_isOptimal_mem_extPtsSubLam hP hGam hlt
    have hH : 0 ≤ (P.lam - Gam) / D678 P := div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le
    rcases mem_extPtsSubLam_iff.mp hx_mem with h68 | h916
    · rcases mem_extPts6to8_iff.mp h68 with rfl | rfl | rfl
      · exact Or.inl ⟨⟨(gamMin8_lt_gamMin6 hP).le.trans ((extPt6_aE2_iff hP hH).1.mp hxO.1.aE2_mem),
          hle⟩, by rw [globalOptObj_eq_objective_of_isOptimal hxO, extPt6_obj_eq hP Gam,
          extObj678AffineInCap_apply]⟩
      · exact Or.inl ⟨⟨(gamMin8_lt_gamMin7 hP).le.trans ((extPt7_aE2_iff hP hH).1.mp hxO.1.aE2_mem),
          hle⟩, by rw [globalOptObj_eq_objective_of_isOptimal hxO, extPt7_obj_eq hP Gam,
          extObj678AffineInCap_apply]⟩
      · exact Or.inl ⟨⟨(extPt8_aE2_iff hP hH).1.mp hxO.1.aE2_mem, hle⟩, by
          rw [globalOptObj_eq_objective_of_isOptimal hxO, extPt8_obj_eq hP Gam,
            extObj678AffineInCap_apply]⟩
    · obtain ⟨b, _, rfl⟩ := mem_extPts9to16_iff.mp h916
      exact Or.inr ⟨b, mem_basisDomain_of_isFeasible hP hGam hxO.1, by
        rw [globalOptObj_eq_objective_of_isOptimal hxO, basisObjAffineInCap_apply]⟩

private lemma lowerSemicontinuousOn_of_finite_closed_min {f : ℝ → ℝ} {D : Set ℝ}
    (L : List (Set ℝ × (ℝ → ℝ)))
    (hcl : ∀ p ∈ L, IsClosed p.1 ∧ Continuous p.2 ∧ ∀ x ∈ p.1, f x ≤ p.2 x)
    (hatt : ∀ x ∈ D, ∃ p ∈ L, x ∈ p.1 ∧ f x = p.2 x) : LowerSemicontinuousOn f D := by
  classical
  intro x _ y hy
  let U : (Set ℝ × (ℝ → ℝ)) → Set ℝ := fun p ↦ if x ∈ p.1 then p.2 ⁻¹' Set.Ioi y else p.1ᶜ
  have hnhds : (⋂ p ∈ L.toFinset, U p) ∈ 𝓝 x :=
    (isOpen_biInter_finset fun p hp ↦ by
      have hpL := List.mem_toFinset.mp hp; dsimp [U]
      split_ifs <;> [exact isOpen_Ioi.preimage (hcl p hpL).2.1; exact (hcl p hpL).1.isOpen_compl]
      ).mem_nhds <| Set.mem_iInter₂.mpr fun p hp ↦ by
        dsimp [U]; split_ifs with hxp <;>
          [exact hy.trans_le ((hcl p (List.mem_toFinset.mp hp)).2.2 x hxp); exact hxp]
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz hzD
  obtain ⟨p, hpL, hzp, hfz⟩ := hatt z hzD
  have hzU := Set.mem_iInter₂.mp hz p (List.mem_toFinset.mpr hpL)
  dsimp [U] at hzU; split_ifs at hzU <;> [exact hfz.symm ▸ hzU; exact absurd hzp hzU]

/-- `globalOptObj P` is lower semicontinuous on `[0, ∞)`. -/
theorem globalOptObj_lowerSemicontinuousOn {P : HospitalParams} (hP : P.WellPosed) :
    LowerSemicontinuousOn (globalOptObj P) (Set.Ici 0) := by
  let L : List (Set ℝ × (ℝ → ℝ)) :=
    (Set.Ici P.lam, fun _ ↦ (0 : ℝ)) :: (Set.Icc (gamMin8 P) P.lam, extObj678AffineInCap P) ::
      LinBasis.all.map fun b ↦ (basisDomain P b, basisObjAffineInCap P b)
  refine lowerSemicontinuousOn_of_finite_closed_min L (fun p hp ↦ ?_) (fun Gam hGam ↦ ?_)
  · simp only [L, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨b, _, rfl⟩
    · exact ⟨isClosed_Ici, continuous_const, fun _ hx ↦ (globalOptObj_eq_zero_of_lam_le hP hx).le⟩
    · exact ⟨isClosed_Icc, affineMap_real_continuous _,
        fun _ ↦ globalOptObj_le_extObj678AffineInCap hP⟩
    · exact ⟨isClosed_basisDomain P b, affineMap_real_continuous _,
        fun _ ↦ globalOptObj_le_basisObjAffineInCap hP⟩
  · by_cases hle : P.lam ≤ Gam
    · exact ⟨_, List.mem_cons_self, hle, globalOptObj_eq_zero_of_lam_le hP hle⟩
    · rcases globalOptObj_eq_active_candidate hP hGam (lt_of_not_ge hle).le with
        ⟨h68, heq⟩ | ⟨b, hb, heq⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h68, heq⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨b, LinBasis.mem_all b, rfl⟩)), hb, heq⟩

/-- Because `globalOptObj P` is antitone and lower semicontinuous on `[0, ∞)`, it is
right-continuous at every `Gam ≥ 0`. -/
theorem globalOptObj_rightContinuous {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) : ContinuousWithinAt (globalOptObj P) (Set.Ici Gam) Gam := by
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ nhdsWithin_mono Gam (Set.Ici_subset_Ici.mpr hGam)
      (globalOptObj_lowerSemicontinuousOn hP Gam hGam a ha), fun b hb ↦ ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (globalOptObj_antitoneOn hP hGam (hGam.trans hz) hz).trans_lt hb

private noncomputable def discontParams : HospitalParams where
  lam1 := 1 / 100; lam2 := 2; lam3 := 10; s1 := 9 / 10; s2 := 4 / 5; s3 := 1 / 100
  p := 1 / 2; pc := 1 / 2; r := 1; B := 1000; phi := 1
  d10 := 0; d12 := 0; d21 := 1; d23 := 0; d32 := 0; d34 := 0
  b1 := 0; b2 := 0; b3 := 0; sig1 := 1; sig2 := 1; sig3 := 1

private lemma discontParams_wellPosed : discontParams.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [discontParams]

private noncomputable def discontStateAt2 : FluidState where
  aE1 := 0; aE2 := 0; aE3 := 0; aC := 1; aN := 1; muE1 := 0; muE23 := 0; muC := 1; muN := 1
  qE1 := 0; qE23 := 0; qC := 0; qN := 0; h1 := 1 / 100; h2C := 0; h2N := 0; h3 := 10

private lemma discontStateAt2_feasible : IsFeasible discontParams 2 discontStateAt2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h ↦ ?_, fun _ ↦ ?_, fun h ↦ ?_, fun _ ↦ rfl,
    fun h _ ↦ ?_, fun h _ ↦ ?_, fun _ ↦ rfl, fun h ↦ ?_, fun _ ↦ rfl, fun h ↦ ?_, ?_⟩ <;>
    simp [flowHPEq_def, flowLPEq_def, flowCEq_def, flowNEq_def, flowH1Eq_def, flowH2CEq_def,
      flowH2NEq_def, flowH3Eq_def, FluidState.totalCap_def, discontParams, discontStateAt2] at * <;>
    norm_num at *

private lemma discontParams_obj_ge {Gam : ℝ} (hGam : Gam < 2) {y : FluidState}
    (hy : IsFeasible discontParams Gam y) : (1 / 2 : ℝ) ≤ objective discontParams y := by
  have hcap := hy.cap_le; rw [FluidState.totalCap_def] at hcap
  have hLP := hy.flowLP; rw [flowLPEq_def] at hLP; dsimp [discontParams] at hLP
  have haE3_lt : y.aE3 < 1 := by
    have := mul_nonneg (sub_nonneg.mpr hy.aC_mem.2) hy.aE2_mem.1
    have := mul_nonneg (sub_nonneg.mpr hy.aN_mem.2) hy.aE2_mem.1
    linarith [hy.aE2_mem.1, hy.mu_nonneg.1, hy.mu_nonneg.2.2.1, hy.mu_nonneg.2.2.2]
  have haE2 : y.aE2 = 0 := hy.lped_prio_aE haE3_lt
  have hC := hy.flowC; have hN := hy.flowN; have hHP := hy.flowHP; have hH1 := hy.flowH1
  rw [flowCEq_def, haE2] at hC; rw [flowNEq_def, haE2] at hN
  rw [flowHPEq_def] at hHP; rw [flowH1Eq_def] at hH1; dsimp [discontParams] at hC hN hHP hH1
  have hh1_ge : y.h2C + y.h2N ≤ y.h1 := by
    have := mul_nonneg (by linarith [hy.q_nonneg.2.2.1, hy.q_nonneg.2.2.2] :
      0 ≤ 1 / 100 + y.h1 * 0 + (y.qC + y.qN) * 1) (sub_nonneg.mpr hy.aE1_mem.2); linarith
  have hltCN : y.aC < 1 ∨ y.aN < 1 := by
    by_contra h; push Not at h; linarith [hy.mu_nonneg.1, hy.mu_nonneg.2.1]
  rw [objective_def]; dsimp [discontParams]
  rcases hltCN with hClt | hNlt
  · have hqC : y.qC = 1250 * y.muC := by
      rw [hy.qC_cong hClt, HospitalParams.tauC_def]; norm_num [discontParams]; ring
    have hH2C := hy.flowH2C; rw [flowH2CEq_def, haE2] at hH2C; dsimp [discontParams] at hH2C
    by_cases hm : (1 / 100 : ℝ) ≤ y.muC <;>
      linarith [hy.mu_nonneg.2.1, hy.mu_nonneg.2.2.1, hy.mu_nonneg.2.2.2,
        hy.q_nonneg.2.2.2, hy.h_nonneg.2.1, hy.h_nonneg.2.2.1, hy.h_nonneg.2.2.2]
  · have hqN : y.qN = 1250 * y.muN := by
      rw [hy.qN_cong hNlt, HospitalParams.tauN_def]; norm_num [discontParams]; ring
    have hH2N := hy.flowH2N; rw [flowH2NEq_def, haE2] at hH2N; dsimp [discontParams] at hH2N
    by_cases hm : (1 / 100 : ℝ) ≤ y.muN <;>
      linarith [hy.mu_nonneg.2.1, hy.mu_nonneg.2.2.1, hy.mu_nonneg.2.2.2,
        hy.q_nonneg.2.2.1, hy.h_nonneg.2.1, hy.h_nonneg.2.2.1, hy.h_nonneg.2.2.2]

/-- Sharpness witness: `globalOptObj P` need not be left-continuous on `[0, ∞)` when
`delta_{21} > 0`, because switching a clinic to full efficiency `alpha = 1` discontinuously drops
its queue `q` to `0` and eliminates clinic-to-HPED deterioration `delta_{21} * q`. Hence lower
semicontinuity, right-continuity, and half-open `[t_j, t_{j+1})` piecewise-affine intervals in
`cor_globalobj_piecewise_affine` are sharp. -/
theorem not_continuousOn_globalOptObj_exists :
    ∃ P : HospitalParams, P.WellPosed ∧ ¬ ContinuousOn (globalOptObj P) (Set.Ici 0) := by
  refine ⟨discontParams, discontParams_wellPosed, fun hcont ↦ ?_⟩
  have h2 : globalOptObj discontParams 2 ≤ 109 / 1000 := by
    have hle := globalOptObj_le_of_isFeasible discontParams_wellPosed discontStateAt2_feasible
    rw [objective_def] at hle; norm_num [discontParams, discontStateAt2] at hle; exact hle
  obtain ⟨d, hd, hball⟩ :=
    (Metric.continuousWithinAt_iff.mp (hcont 2 (by norm_num))) (1 / 4) (by norm_num)
  set G := 2 - min (d / 2) 1
  have hG0 : 0 ≤ G := by dsimp [G]; linarith [min_le_right (d / 2) 1]
  have hGlt : G < 2 := by dsimp [G]; linarith [lt_min (half_pos hd) zero_lt_one]
  have hGdist : dist G 2 < d := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [G]; linarith [min_le_left (d / 2) 1]
  have hG_upper : globalOptObj discontParams G < 1 / 2 := by
    have hlt := hball hG0 hGdist; rw [Real.dist_eq, abs_lt] at hlt; linarith
  obtain ⟨y, hyO⟩ := exists_isOptimal discontParams_wellPosed hG0
  have := discontParams_obj_ge hGlt hyO.1
  rw [← globalOptObj_eq_objective_of_isOptimal hyO] at this; linarith

/-! ### 4. Piecewise-Affine Global Objective (`cor: globalobj`) -/

private noncomputable def affineConstSub (L : ℝ →ᵃ[ℝ] ℝ) (c : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := L x - c; linear := L.linear
  map_vadd' p v := by
    simpa [vadd_eq_add, sub_eq_add_neg, add_assoc] using congrArg (· - c) (L.map_vadd p v)

private noncomputable def affineIdSub (c : ℝ) : ℝ →ᵃ[ℝ] ℝ := affineConstSub (AffineMap.id ℝ ℝ) c

private noncomputable def affineConstSubId (c : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := c - x; linear := -LinearMap.id
  map_vadd' p v := by change c - (v + p) = -v + (c - p); ring

private noncomputable def affineDiff (L1 L2 : ℝ →ᵃ[ℝ] ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := L1 x - L2 x; linear := L1.linear - L2.linear
  map_vadd' p v := by
    have h1 := L1.map_vadd p v; have h2 := L2.map_vadd p v
    change L1 (v + p) = L1.linear v + L1 p at h1; change L2 (v + p) = L2.linear v + L2 p at h2
    change L1 (v + p) - L2 (v + p) = (L1.linear v - L2.linear v) + (L1 p - L2 p); linarith

private noncomputable def affineRoot (L : ℝ →ᵃ[ℝ] ℝ) : ℝ := -L 0 / (L 1 - L 0)

private lemma affine_nonneg_of_no_root {L : ℝ →ᵃ[ℝ] ℝ} {a b m x : ℝ}
    (hm : m ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo a b)
    (hno : L 1 ≠ L 0 → affineRoot L ∉ Set.Ioo a b) (hLm : 0 ≤ L m) : 0 ≤ L x := by
  by_cases hs : L 1 = L 0
  · rw [affineMap_real_eq L x]; rw [affineMap_real_eq L m] at hLm
    rw [hs, sub_self] at hLm ⊢; linarith
  · have hs' : L 1 - L 0 ≠ 0 := sub_ne_zero.mpr hs
    have hfm (z : ℝ) : L z = (L 1 - L 0) * (z - affineRoot L) := by
      rw [affineMap_real_eq L z, affineRoot]; field_simp [hs']; ring
    rw [hfm x]; rw [hfm m] at hLm
    rcases (by by_contra h; push Not at h; exact hno hs ⟨h.1, h.2⟩ :
        affineRoot L ≤ a ∨ b ≤ affineRoot L) with hra | hbr
    · exact mul_nonneg (nonneg_of_mul_nonneg_left hLm (by linarith [hm.1])) (by linarith [hx.1])
    · exact mul_nonneg_of_nonpos_of_nonpos
        (nonpos_of_mul_nonneg_left hLm (by linarith [hm.2])) (by linarith [hx.2])

private noncomputable def cand17 (P : HospitalParams) :
    List (List (ℝ →ᵃ[ℝ] ℝ) × (ℝ →ᵃ[ℝ] ℝ)) :=
  ([affineIdSub (gamMin8 P), affineConstSubId P.lam], extObj678AffineInCap P) ::
    LinBasis.all.map fun b ↦
      (AffineMap.id ℝ ℝ ::
        ((List.finRange 8).map (fun i ↦
          (LinearMap.proj i).toAffineMap.comp (basisVecAffineInCap P b)) ++
        (List.finRange 3).map (fun k ↦
          affineConstSub ((combSlackLin P b.comb k).toAffineMap.comp (basisVecAffineInCap P b))
            (combSlackRhs P b.comb k))),
       basisObjAffineInCap P b)

private lemma cand17_spec {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) (hle : Gam ≤ P.lam) :
    (∀ p ∈ cand17 P, (∀ g ∈ p.1, 0 ≤ g Gam) → globalOptObj P Gam ≤ p.2 Gam) ∧
      ∃ p ∈ cand17 P, (∀ g ∈ p.1, 0 ≤ g Gam) ∧ globalOptObj P Gam = p.2 Gam := by
  have hmem68 (G : ℝ) :
      (∀ g ∈ ([affineIdSub (gamMin8 P), affineConstSubId P.lam] : List (ℝ →ᵃ[ℝ] ℝ)), 0 ≤ g G) ↔
        G ∈ Set.Icc (gamMin8 P) P.lam := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      affineIdSub, affineConstSub, affineConstSubId, AffineMap.coe_mk, AffineMap.id_apply,
      Set.mem_Icc, sub_nonneg]
  have hmemB (b : LinBasis) (G : ℝ) :
      (∀ g ∈ (AffineMap.id ℝ ℝ ::
          ((List.finRange 8).map (fun i ↦
            (LinearMap.proj i).toAffineMap.comp (basisVecAffineInCap P b)) ++
          (List.finRange 3).map (fun k ↦
            affineConstSub ((combSlackLin P b.comb k).toAffineMap.comp (basisVecAffineInCap P b))
              (combSlackRhs P b.comb k)))), 0 ≤ g G) ↔ G ∈ basisDomain P b := by
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      forall_eq_or_imp, AffineMap.id_apply, mem_basisDomain_iff]
    refine ⟨fun ⟨h0, hr⟩ ↦ ⟨h0, fun i ↦ ?_, fun k ↦ ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h0, fun _ hg ↦ ?_⟩⟩
    · simpa [basisVecAffineInCap_apply] using hr _ (.inl ⟨i, rfl⟩)
    · simpa [affineConstSub, basisVecAffineInCap_apply, sub_nonneg] using hr _ (.inr ⟨k, rfl⟩)
    · rcases hg with ⟨i, rfl⟩ | ⟨k, rfl⟩
      · simpa [basisVecAffineInCap_apply] using h1 i
      · simpa [affineConstSub, basisVecAffineInCap_apply, sub_nonneg] using h2 k
  refine ⟨fun p hp hcond ↦ ?_, ?_⟩
  · simp only [cand17, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨b, _, rfl⟩
    · exact globalOptObj_le_extObj678AffineInCap hP ((hmem68 Gam).mp hcond)
    · exact globalOptObj_le_basisObjAffineInCap hP ((hmemB b Gam).mp hcond)
  · rcases globalOptObj_eq_active_candidate hP hGam hle with ⟨h68, heq⟩ | ⟨b, hb, heq⟩
    · exact ⟨_, List.mem_cons_self, (hmem68 Gam).mpr h68, heq⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, LinBasis.mem_all b, rfl⟩),
        (hmemB b Gam).mpr hb, heq⟩

/-- One-dimensional piecewise-affine characterization of `globalOptObj P` on `[0, ∞)`
(`cor: globalobj`): `[0, P.lam)` partitions into finitely many half-open intervals
`[t_j, t_{j+1})` on each of which `globalOptObj P` equals an affine function of `Gam`, and
`globalOptObj P Gam = 0` for all `Gam ≥ P.lam`. -/
theorem cor_globalobj_piecewise_affine_cap {P : HospitalParams} (hP : P.WellPosed) :
    ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last k) = P.lam ∧
      (∃ L : Fin k → (ℝ →ᵃ[ℝ] ℝ), ∀ j : Fin k, ∀ Gam ∈ Set.Ico (t j.castSucc) (t j.succ),
        globalOptObj P Gam = L j Gam) ∧
      ∀ Gam, P.lam ≤ Gam → globalOptObj P Gam = 0 := by
  classical
  let rawRoots : List ℝ := ((cand17 P).flatMap fun p ↦ p.1.map affineRoot) ++
    ((cand17 P).flatMap fun p ↦ (cand17 P).map fun q ↦ affineRoot (affineDiff p.2 q.2))
  let B : Finset ℝ := ({0, P.lam} : Finset ℝ) ∪ rawRoots.toFinset.filter (fun r ↦ 0 < r ∧ r < P.lam)
  have h0B : (0 : ℝ) ∈ B := Finset.mem_union_left _ (by simp)
  have hlamB : P.lam ∈ B := Finset.mem_union_left _ (by simp)
  have hB_bounds : ∀ x ∈ B, 0 ≤ x ∧ x ≤ P.lam := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact ⟨by linarith [hP.lam_pos], by linarith [hP.lam_pos]⟩
    · have hf := (Finset.mem_filter.mp h).2; exact ⟨hf.1.le, hf.2.le⟩
  set k := B.card - 1
  have hk : B.card = k + 1 := (Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨0, h0B⟩)).symm
  let t : Fin (k + 1) → ℝ := B.orderEmbOfFin hk
  have ht_mono : StrictMono t := (B.orderEmbOfFin hk).strictMono
  have ht_surj : ∀ x ∈ B, ∃ i, t i = x :=
    fun x hx ↦ Set.mem_range.mp ((B.range_orderEmbOfFin hk).symm ▸ hx)
  have ht0 : t 0 = 0 := by
    obtain ⟨i, hi⟩ := ht_surj 0 h0B
    exact le_antisymm (hi ▸ ht_mono.monotone (Fin.zero_le i))
      (hB_bounds _ (B.orderEmbOfFin_mem hk 0)).1
  have htlast : t (Fin.last k) = P.lam := by
    obtain ⟨i, hi⟩ := ht_surj P.lam hlamB
    exact le_antisymm (hB_bounds _ (B.orderEmbOfFin_mem hk (Fin.last k))).2
      (hi ▸ ht_mono.monotone (Fin.le_last i))
  have hno_B (j : Fin k) (r : ℝ) (hr : r ∈ B) : r ∉ Set.Ioo (t j.castSucc) (t j.succ) := by
    rintro ⟨h1, h2⟩; obtain ⟨i, rfl⟩ := ht_surj r hr
    exact absurd (Nat.lt_of_lt_of_le (ht_mono.lt_iff_lt.mp h1)
      (Nat.lt_succ_iff.mp (ht_mono.lt_iff_lt.mp h2))) (lt_irrefl _)
  have hpiece : ∀ j : Fin k, ∃ L : ℝ →ᵃ[ℝ] ℝ, ∀ Gam ∈ Set.Ico (t j.castSucc) (t j.succ),
      globalOptObj P Gam = L Gam := fun j ↦ by
    set a := t j.castSucc; set b := t j.succ; set m := (a + b) / 2
    have hab : a < b := ht_mono Fin.castSucc_lt_succ
    have ha0 : 0 ≤ a := ht0 ▸ ht_mono.monotone (Fin.zero_le _)
    have hblam : b ≤ P.lam := htlast ▸ ht_mono.monotone (Fin.le_last _)
    have hm_Ioo : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm0 : 0 ≤ m := ha0.trans hm_Ioo.1.le; have hmlam : m ≤ P.lam := hm_Ioo.2.le.trans hblam
    obtain ⟨pStar, hpStar_mem, hpStar_cond, hpStar_eq⟩ := (cand17_spec hP hm0 hmlam).2
    have hno_root (r : ℝ) (hr : r ∈ rawRoots) : r ∉ Set.Ioo a b := fun hIoo ↦
      hno_B j r (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hr, ha0.trans_lt hIoo.1, hIoo.2.trans_le hblam⟩)) hIoo
    have hIoo_eq : ∀ Gam ∈ Set.Ioo a b, globalOptObj P Gam = pStar.2 Gam := fun Gam hGam ↦ by
      have hspecG := cand17_spec hP (ha0.trans hGam.1.le) (hGam.2.le.trans hblam)
      have hupper : globalOptObj P Gam ≤ pStar.2 Gam :=
        hspecG.1 pStar hpStar_mem fun g hg ↦ affine_nonneg_of_no_root hm_Ioo hGam
          (fun _ ↦ hno_root _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨pStar, hpStar_mem, List.mem_map.mpr ⟨g, hg, rfl⟩⟩))) (hpStar_cond g hg)
      obtain ⟨q, hq_mem, hq_cond, hq_eq⟩ := hspecG.2
      have hq_m : ∀ g ∈ q.1, 0 ≤ g m := fun g hg ↦ affine_nonneg_of_no_root hGam hm_Ioo
        (fun _ ↦ hno_root _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨q, hq_mem, List.mem_map.mpr ⟨g, hg, rfl⟩⟩))) (hq_cond g hg)
      have hdiff_G : 0 ≤ affineDiff q.2 pStar.2 Gam := affine_nonneg_of_no_root hm_Ioo hGam
        (fun _ ↦ hno_root _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨q, hq_mem, List.mem_map.mpr ⟨pStar, hpStar_mem, rfl⟩⟩)))
        (by change 0 ≤ q.2 m - pStar.2 m; linarith [(cand17_spec hP hm0 hmlam).1 q hq_mem hq_m])
      change 0 ≤ q.2 Gam - pStar.2 Gam at hdiff_G; linarith
    refine ⟨pStar.2, fun Gam hGam ↦ ?_⟩
    rcases eq_or_lt_of_le hGam.1 with rfl | hlt
    · exact tendsto_nhds_unique ((globalOptObj_rightContinuous hP ha0).mono_left
        (nhdsWithin_mono a Set.Ioi_subset_Ici_self))
        ((((affineMap_real_continuous pStar.2).continuousAt (x := a)).continuousWithinAt
          (s := Set.Ioi a)).congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) hIoo_eq).symm)
    · exact hIoo_eq Gam ⟨hlt, hGam.2⟩
  choose L hL using hpiece
  exact ⟨k, t, ht_mono, ht0, htlast, ⟨L, hL⟩, fun _ hle ↦ globalOptObj_eq_zero_of_lam_le hP hle⟩

/-- Vary only the incoming arrival rates `(lam1, lam2, lam3)` while keeping structural parameters
`(s, p, pc, r, B, phi, d, b, sig)` fixed. -/
def HospitalParams.withArrivals (P : HospitalParams) (l1 l2 l3 : ℝ) : HospitalParams :=
  { P with lam1 := l1, lam2 := l2, lam3 := l3 }

lemma HospitalParams.WellPosed.withArrivals {P : HospitalParams} (hP : P.WellPosed)
    {l1 l2 l3 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) :
    (P.withArrivals l1 l2 l3).WellPosed :=
  { hP with lam1_pos := hl1, lam2_pos := hl2, lam3_pos := hl3 }

private lemma basisVecLinear_withArrivals {P : HospitalParams} (hP : P.WellPosed) {l1 l2 l3 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (b : LinBasis) :
    basisVecLinear (P.withArrivals l1 l2 l3) b = basisVecLinear P b := by
  have hP' := hP.withArrivals hl1 hl2 hl3
  have hcomb (c : Combination) (i : Fin 8) (v : Fin 8 → ℝ) :
      combEqLin (P.withArrivals l1 l2 l3) c i v = combEqLin P c i v := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combEqLin_0, combEqLin_1, combEqLin_2,
        combEqLin_3, combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7, repoMulVec_vec_0,
        repoMulVec_vec_1, repoMulVec_vec_2, repoMulVec_vec_3, HospitalParams.tauC_def,
        HospitalParams.tauN_def, HospitalParams.withArrivals]
  have hsys (v : Fin 8 → ℝ) : basisSysMap (P.withArrivals l1 l2 l3) b v = basisSysMap P b v := by
    ext i; rw [basisSysMap_apply, basisSysMap_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      try exact hcomb _ _ _
    · cases b.row6Coord <;> [exact hcomb _ _ _; rfl]
    · cases b.row7Coord <;> [exact hcomb _ _ _; rfl]
  exact LinearMap.ext fun y ↦ basisVecLinear_eq_of_basisSysMap hP
    ((hsys _).symm.trans (basisSysMap_basisVecLinear hP' b y))

private lemma basisObjLinear_withArrivals {P : HospitalParams} (hP : P.WellPosed) {l1 l2 l3 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (b : LinBasis) :
    basisObjLinear (P.withArrivals l1 l2 l3) b = basisObjLinear P b :=
  LinearMap.ext fun y ↦ by
    rw [basisObjLinear_eq_objDual, basisObjLinear_eq_objDual, objDual_apply, objDual_apply,
      basisVecLinear_withArrivals hP hl1 hl2 hl3 b]; rfl

private def lin5 (c0 c1 c2 c3 c4 : ℝ) : Module.Dual ℝ (Fin 5 → ℝ) where
  toFun y := c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3 + c4 * y 4
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Linear objective functional for Combinations `6`–`8` in the `5`-dimensional input vector
`y = (lam1, lam2*pc, lam2*(1-pc), lam3, Gam)`, invariant under changing `(lam1, lam2, lam3)`. -/
noncomputable def extObj678InputLin (P : HospitalParams) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
  (K678 P / D678 P) • lin5 1 1 1 1 (-1)

lemma extObj678InputLin_apply (P : HospitalParams) (l1 l2 l3 Gam : ℝ) :
    extObj678InputLin P (modelInputs (P.withArrivals l1 l2 l3) Gam) =
      extObj678AffineInCap (P.withArrivals l1 l2 l3) Gam := by
  have hK : K678 (P.withArrivals l1 l2 l3) = K678 P := by
    rw [K678_def, K678_def, c1Coeff_def, c1Coeff_def, c3Coeff_def, c3Coeff_def]; rfl
  have hD : D678 (P.withArrivals l1 l2 l3) = D678 P := by
    rw [D678_def, D678_def, c1Coeff_def, c1Coeff_def, c3Coeff_def, c3Coeff_def]; rfl
  rw [extObj678InputLin, extObj678AffineInCap_apply, hK, hD, LinearMap.smul_apply, smul_eq_mul,
    HospitalParams.lam_def]
  simp only [lin5, LinearMap.coe_mk, AddHom.coe_mk, modelInputs_0, modelInputs_1, modelInputs_2,
    modelInputs_3, modelInputs_4, HospitalParams.withArrivals]; ring

/-- Closed polyhedral input cone in `Fin 5 → ℝ` for the zero-objective full-capacity regime
(`lam ≤ Gam`). -/
noncomputable def fullCapInputCone : Set (Fin 5 → ℝ) :=
  TauCeti.polyhedron (fun _ : Fin 1 ↦ lin5 (-1) (-1) (-1) (-1) 1) (fun _ ↦ 0)

/-- Closed polyhedral input cone in `Fin 5 → ℝ` for Combinations `6`–`8`
(`gamMin8 ≤ Gam ≤ lam`). -/
noncomputable def comb678InputCone (P : HospitalParams) : Set (Fin 5 → ℝ) :=
  let a := 1 - D678 P / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P)
  TauCeti.polyhedron ![lin5 1 1 1 1 (-1), lin5 (-1) (-a) (-a) (-1) 1] ![0, 0]

private noncomputable def basisConeDual (P : HospitalParams) (b : LinBasis) :
    Unit ⊕ Fin 8 ⊕ Fin 3 → Module.Dual ℝ (Fin 5 → ℝ)
  | .inl () => lin5 0 0 0 0 1
  | .inr (.inl i) => (LinearMap.proj i).comp (basisVecLinear P b)
  | .inr (.inr 0) => (combSlackLin P b.comb 0).comp (basisVecLinear P b) +
      if b.comb.isHpedFull then lin5 0 0 0 1 0 else lin5 1 0 0 0 0
  | .inr (.inr 1) => (combSlackLin P b.comb 1).comp (basisVecLinear P b) +
      if b.comb.isCFull then 0 else lin5 0 1 0 0 0
  | .inr (.inr 2) => (combSlackLin P b.comb 2).comp (basisVecLinear P b) +
      if b.comb.isNFull then 0 else lin5 0 0 1 0 0

/-- Closed polyhedral input cone in `Fin 5 → ℝ` on which `basisVecLinear P b` is relaxed-feasible
with `Gam ≥ 0`. -/
noncomputable def basisInputCone (P : HospitalParams) (b : LinBasis) : Set (Fin 5 → ℝ) :=
  TauCeti.polyhedron (basisConeDual P b) (fun _ ↦ 0)

theorem fullCapInputCone_isConvexPolyhedron : TauCeti.IsConvexPolyhedron fullCapInputCone :=
  polyhedron_isConvexPolyhedron _ _

theorem comb678InputCone_isConvexPolyhedron (P : HospitalParams) :
    TauCeti.IsConvexPolyhedron (comb678InputCone P) := polyhedron_isConvexPolyhedron _ _

theorem basisInputCone_isConvexPolyhedron (P : HospitalParams) (b : LinBasis) :
    TauCeti.IsConvexPolyhedron (basisInputCone P b) := polyhedron_isConvexPolyhedron _ _

/-- The `18` closed polyhedral input cones and paired linear objective functionals in
`Fin 5 → ℝ` (`cor: globalobj`). -/
noncomputable def globalInputCandidates (P : HospitalParams) :
    List (Set (Fin 5 → ℝ) × ((Fin 5 → ℝ) →ₗ[ℝ] ℝ)) :=
  (fullCapInputCone, 0) :: (comb678InputCone P, extObj678InputLin P) ::
    LinBasis.all.map fun b ↦ (basisInputCone P b, basisObjLinear P b)

private lemma mem_fullCapInputCone_iff (P : HospitalParams) (l1 l2 l3 Gam : ℝ) :
    modelInputs (P.withArrivals l1 l2 l3) Gam ∈ fullCapInputCone ↔
      (P.withArrivals l1 l2 l3).lam ≤ Gam := by
  simp only [fullCapInputCone, TauCeti.mem_polyhedron, Fin.forall_fin_one, lin5, LinearMap.coe_mk,
    AddHom.coe_mk, modelInputs_0, modelInputs_1, modelInputs_2, modelInputs_3, modelInputs_4,
    HospitalParams.lam_def, HospitalParams.withArrivals]
  constructor <;> intro h <;> linarith

private lemma mem_comb678InputCone_iff {P : HospitalParams} (l1 l2 l3 Gam : ℝ) :
    modelInputs (P.withArrivals l1 l2 l3) Gam ∈ comb678InputCone P ↔
      Gam ∈ Set.Icc (gamMin8 (P.withArrivals l1 l2 l3)) (P.withArrivals l1 l2 l3).lam := by
  have hc1 : c1Coeff (P.withArrivals l1 l2 l3) = c1Coeff P := by rw [c1Coeff_def, c1Coeff_def]; rfl
  have hc3 : c3Coeff (P.withArrivals l1 l2 l3) = c3Coeff P := by rw [c3Coeff_def, c3Coeff_def]; rfl
  have hD : D678 (P.withArrivals l1 l2 l3) = D678 P := by rw [D678_def, D678_def, hc1, hc3]; rfl
  rw [Set.mem_Icc, gamMin8_def, hc1, hc3, hD]
  simp only [comb678InputCone, TauCeti.mem_polyhedron, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, lin5, LinearMap.coe_mk, AddHom.coe_mk, modelInputs_0, modelInputs_1,
    modelInputs_2, modelInputs_3, modelInputs_4, HospitalParams.lam_def,
    HospitalParams.withArrivals]
  have hid : -1 * l1 + -(1 - D678 P / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P)) * (l2 * P.pc)
      + -(1 - D678 P / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P)) * (l2 * (1 - P.pc))
      + -1 * l3 + 1 * Gam =
      Gam - (l1 + l2 + l3 - D678 P * l2 / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P)) := by ring
  rw [hid]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma mem_basisInputCone_iff {P : HospitalParams} (hP : P.WellPosed) {l1 l2 l3 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (b : LinBasis) (Gam : ℝ) :
    modelInputs (P.withArrivals l1 l2 l3) Gam ∈ basisInputCone P b ↔
      Gam ∈ basisDomain (P.withArrivals l1 l2 l3) b := by
  set P' := P.withArrivals l1 l2 l3; set y := modelInputs P' Gam
  have hbv : basisVecLinear P b y = basisVec P' Gam b := by
    rw [← basisVecLinear_withArrivals hP hl1 hl2 hl3 b, basisVecLinear_apply]
  have hsl (k : Fin 3) (v : Fin 8 → ℝ) :
      combSlackLin P b.comb k v = combSlackLin P' b.comb k v := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
      combSlackLin_1, combSlackLin_2, HospitalParams.tauC_def, HospitalParams.tauN_def, P',
      HospitalParams.withArrivals]
  have hsk (k : Fin 3) : (0 ≤ basisConeDual P b (.inr (.inr k)) y) ↔
      combSlackRhs P' b.comb k ≤ combSlackLin P' b.comb k (basisVec P' Gam b) := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackRhs_0,
      combSlackRhs_1, combSlackRhs_2, basisConeDual, LinearMap.add_apply, LinearMap.comp_apply,
      hbv, hsl]
    · cases h : b.comb.isHpedFull <;> simp only [Bool.false_eq_true, ↓reduceIte, lin5,
        LinearMap.coe_mk, AddHom.coe_mk, y, modelInputs_0, modelInputs_3, P',
        HospitalParams.withArrivals] <;> constructor <;> intro hk <;> linarith
    · cases h : b.comb.isCFull <;> simp only [Bool.false_eq_true, ↓reduceIte, lin5,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, add_zero, y, modelInputs_1, P',
        HospitalParams.withArrivals] <;>
        [exact ⟨fun hk ↦ by linarith, fun hk ↦ by linarith⟩; (rw [combSlackLin_1, h]; norm_num)]
    · cases h : b.comb.isNFull <;> simp only [Bool.false_eq_true, ↓reduceIte, lin5,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, add_zero, y, modelInputs_2, P',
        HospitalParams.withArrivals] <;>
        [exact ⟨fun hk ↦ by linarith, fun hk ↦ by linarith⟩; (rw [combSlackLin_2, h]; norm_num)]
  simp only [basisInputCone, TauCeti.mem_polyhedron, mem_basisDomain_iff]
  refine ⟨fun hall ↦ ⟨by simpa [basisConeDual, lin5, y] using hall (.inl ()),
      fun i ↦ by simpa [basisConeDual, hbv] using hall (.inr (.inl i)),
      fun k ↦ (hsk k).mp (hall (.inr (.inr k)))⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ (⟨⟩ | i | k)
  · simpa [basisConeDual, lin5, y] using h0
  · simpa [basisConeDual, hbv] using h1 i
  · exact (hsk k).mpr (h2 k)

/-- Multi-input polyhedral piecewise-linear minimum characterization (`cor: globalobj`) over
`Fin 5 → ℝ`, uniform in all arrival rates `l1, l2, l3 > 0` and capacity `Gam ≥ 0`. -/
theorem globalOptObj_eq_min_inputCones {P : HospitalParams} (hP : P.WellPosed) {l1 l2 l3 Gam : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (hGam : 0 ≤ Gam) :
    let P' := P.withArrivals l1 l2 l3
    let y := modelInputs P' Gam
    (∀ p ∈ globalInputCandidates P, TauCeti.IsConvexPolyhedron p.1) ∧
      (∀ p ∈ globalInputCandidates P, y ∈ p.1 → globalOptObj P' Gam ≤ p.2 y) ∧
      ∃ p ∈ globalInputCandidates P, y ∈ p.1 ∧ globalOptObj P' Gam = p.2 y := by
  set P' := P.withArrivals l1 l2 l3; set y := modelInputs P' Gam
  have hP' := hP.withArrivals hl1 hl2 hl3
  refine ⟨fun p hp ↦ ?_, fun p hp hy ↦ ?_, ?_⟩
  · simp only [globalInputCandidates, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨b, _, rfl⟩
    · exact fullCapInputCone_isConvexPolyhedron
    · exact comb678InputCone_isConvexPolyhedron P
    · exact basisInputCone_isConvexPolyhedron P b
  · simp only [globalInputCandidates, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨b, _, rfl⟩
    · rw [LinearMap.zero_apply,
        globalOptObj_eq_zero_of_lam_le hP' ((mem_fullCapInputCone_iff P l1 l2 l3 Gam).mp hy)]
    · rw [extObj678InputLin_apply]
      exact globalOptObj_le_extObj678AffineInCap hP' ((mem_comb678InputCone_iff l1 l2 l3 Gam).mp hy)
    · rw [← basisObjLinear_withArrivals hP hl1 hl2 hl3 b, basisObjLinear_apply,
        ← basisObjAffineInCap_apply]
      exact globalOptObj_le_basisObjAffineInCap hP'
        ((mem_basisInputCone_iff hP hl1 hl2 hl3 b Gam).mp hy)
  · by_cases hle : P'.lam ≤ Gam
    · exact ⟨(fullCapInputCone, 0), List.mem_cons_self,
        (mem_fullCapInputCone_iff P l1 l2 l3 Gam).mpr hle, globalOptObj_eq_zero_of_lam_le hP' hle⟩
    · rcases globalOptObj_eq_active_candidate hP' hGam (lt_of_not_ge hle).le with
        ⟨h68, heq⟩ | ⟨b, hb, heq⟩
      · exact ⟨(comb678InputCone P, extObj678InputLin P),
          List.mem_cons_of_mem _ List.mem_cons_self,
          (mem_comb678InputCone_iff l1 l2 l3 Gam).mpr h68,
          heq.trans (extObj678InputLin_apply P l1 l2 l3 Gam).symm⟩
      · exact ⟨(basisInputCone P b, basisObjLinear P b),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨b, LinBasis.mem_all b, rfl⟩)),
          (mem_basisInputCone_iff hP hl1 hl2 hl3 b Gam).mpr hb, by
          rw [heq, basisObjAffineInCap_apply, ← basisObjLinear_apply,
            basisObjLinear_withArrivals hP hl1 hl2 hl3 b]⟩

/-- **Corollary `cor: globalobj`**: the global optimal objective `globalOptObj` is (1) piecewise
affine on `[0, ∞)` across finitely many half-open intervals `[t_j, t_{j+1})` partitioning
`[0, P.lam)` (and identically `0` on `[P.lam, ∞)`), and (2) the pointwise minimum over `18` closed
polyhedral input cones in `Fin 5 → ℝ` paired with linear objective functionals, uniformly in all
positive arrival rates `(l1, l2, l3)` and nonnegative capacities `Gam`. -/
theorem cor_globalobj_piecewise_affine {P : HospitalParams} (hP : P.WellPosed) :
    (∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last k) = P.lam ∧
      (∃ L : Fin k → (ℝ →ᵃ[ℝ] ℝ), ∀ j : Fin k, ∀ Gam ∈ Set.Ico (t j.castSucc) (t j.succ),
        globalOptObj P Gam = L j Gam) ∧
      ∀ Gam, P.lam ≤ Gam → globalOptObj P Gam = 0) ∧
    (∀ l1 l2 l3 Gam : ℝ, 0 < l1 → 0 < l2 → 0 < l3 → 0 ≤ Gam →
      let P' := P.withArrivals l1 l2 l3
      let y := modelInputs P' Gam
      (∀ p ∈ globalInputCandidates P, TauCeti.IsConvexPolyhedron p.1) ∧
        (∀ p ∈ globalInputCandidates P, y ∈ p.1 → globalOptObj P' Gam ≤ p.2 y) ∧
        ∃ p ∈ globalInputCandidates P, y ∈ p.1 ∧ globalOptObj P' Gam = p.2 y) :=
  ⟨cor_globalobj_piecewise_affine_cap hP,
    fun _ _ _ _ hl1 hl2 hl3 hGam ↦ globalOptObj_eq_min_inputCones hP hl1 hl2 hl3 hGam⟩

end

end Papers.arxiv_2207_05016
