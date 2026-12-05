module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.SDPRelaxation
public import PaperLib.Optimization.Conic.SecondOrderCone
import Mathlib.Analysis.Real.Sqrt

/-!
# Second-Order Cone Programming `(SOCP)` Reformulation for Scalar QCQP

Formulation, equivalence with `(SDP2)`, and exactness of the Lorentz second-order cone
programming relaxation `(SOCP)` from Section 5.1 of Bednarczuk and Bruccola (`arXiv:2206.00618v1`):

- `socLift`, `sq_le_iff_mem_secondOrderCone`, `eq_socLift_of_fst_sub_snd_zero`, `socPair`:
  Lorentz cone lift `((yᵢ + 1)/2, ((yᵢ - 1)/2, xᵢ))` and linear pairing `a yᵢ + 2 b xᵢ`.
- `ScalarQCQP.IsSOCPFeasible`, `ScalarQCQP.socpObj`, `ScalarQCQP.IsSOCPGlobalMin`,
  `ScalarQCQP.benSDP_iff_socp`, `ScalarQCQP.socp_isGlobalMin_iff_benSDP_isGlobalMin`,
  `ScalarQCQP.socp_exact`: `(SOCP)` equivalence with `(SDP2)` and exactness under `m + 1 < n`
  and Slater's condition (`Theorem 12`, `\eqref{SOCP}`).
- `exists_written_socp_not_equiv_benSDP`, `exists_socp_exact_witness`: Section 5 written-`(SOCP)`
  factor-`2` counterexample and unconditional non-degenerate exactness witness.

## Formalization notes

In `\eqref{SOCP}` (lines 900–901), the paper omits the factor `2` on `b_{ki}` and omits `c_J` in the
objective. The formalized definition uses `(a_k, a_k, 2 b_{ki})` and `+ c_J`; see
`exists_written_socp_not_equiv_benSDP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00618

/-! ### Lorentz Cone Lift and Pairing -/

section SOCP

variable {n m : Type*}

/-- The 3-dimensional Lorentz cone lift of `(xᵢ, yᵢ)` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`:
`((yᵢ + 1) / 2, ![(yᵢ - 1) / 2, xᵢ])`. -/
@[expose]
def socLift (xi yi : ℝ) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ((yi + 1) / 2, WithLp.toLp 2 ![(yi - 1) / 2, xi])

/-- Definitional unfolding of `socLift`. -/
lemma socLift_def :
    socLift = fun xi yi : ℝ ↦ WithLp.toLp 2 ((yi + 1) / 2, WithLp.toLp 2 ![(yi - 1) / 2, xi]) :=
  rfl

/-- Evaluation formula for `socLift`. -/
@[grind =]
lemma socLift_apply (xi yi : ℝ) :
    socLift xi yi = WithLp.toLp 2 ((yi + 1) / 2, WithLp.toLp 2 ![(yi - 1) / 2, xi]) :=
  rfl

/-- Coordinate characterization of membership in `ProperCone.secondOrderCone` for `socLift`:
`xᵢ² ≤ yᵢ ↔ socLift xᵢ yᵢ ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem sq_le_iff_mem_secondOrderCone (xi yi : ℝ) :
    xi ^ 2 ≤ yi ↔
      socLift xi yi ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  change xi ^ 2 ≤ yi ↔ ‖WithLp.toLp 2 ![(yi - 1) / 2, xi]‖ ≤ (yi + 1) / 2
  have hnorm_sq : ‖WithLp.toLp 2 ![(yi - 1) / 2, xi]‖ ^ 2 = ((yi - 1) / 2) ^ 2 + xi ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hdiff : ((yi + 1) / 2) ^ 2 - ‖WithLp.toLp 2 ![(yi - 1) / 2, xi]‖ ^ 2 = yi - xi ^ 2 := by
    rw [hnorm_sq]; ring
  constructor
  · intro hle
    exact (abs_le_of_sq_le_sq' (by linarith) (by linarith [sq_nonneg xi])).2
  · intro hle
    linarith [pow_le_pow_left₀ (norm_nonneg (WithLp.toLp 2 ![(yi - 1) / 2, xi])) hle 2]

/-- Characterization of any point `z ∈ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` satisfying
`z.fst - z.snd 0 = 1`: setting `y = z.fst + z.snd 0` and `x = z.snd 1` gives `z = socLift x y`. -/
lemma eq_socLift_of_fst_sub_snd_zero {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hz : z.fst - z.snd 0 = 1) :
    z = socLift (z.snd 1) (z.fst + z.snd 0) := by
  apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
  ext1
  · simp [socLift]; linarith
  · apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i
    · simp [socLift]; linarith
    · simp [socLift]

/-- The `(SOCP)` objective/constraint coefficient vector `(a, a, 2 bᵢ)` pairing with
`socLift xᵢ yᵢ`: `a * (yᵢ + 1)/2 + a * (yᵢ - 1)/2 + 2 bᵢ xᵢ = a yᵢ + 2 bᵢ xᵢ`. -/
@[expose]
def socPair (a b : ℝ) (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  a * z.fst + a * z.snd 0 + 2 * b * z.snd 1

/-- Definitional unfolding of `socPair`. -/
lemma socPair_def (a b : ℝ) :
    socPair a b = fun z ↦ a * z.fst + a * z.snd 0 + 2 * b * z.snd 1 :=
  rfl

/-- Evaluation of `socPair` on `socLift xi yi`. -/
@[simp, grind =]
lemma socPair_socLift (a b xi yi : ℝ) :
    socPair a b (socLift xi yi) = a * yi + 2 * b * xi := by
  simp only [socPair, socLift, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### `(SOCP)` Reformulation and Exactness -/

section

variable [Fintype n]

/-- Feasibility for the Second-Order Cone Program `\eqref{SOCP}` associated with
`P : ScalarQCQP n m`. -/
@[expose]
def ScalarQCQP.IsSOCPFeasible (P : ScalarQCQP n m)
    (z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ i : n, (z i).fst - (z i).snd 0 = 1) ∧
    (∀ i : n, z i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ k : m, (∑ i : n, socPair (P.con k).quadCoeff ((P.con k).lin i) (z i)) + (P.con k).const ≤ 0

/-- Definitional unfolding of `ScalarQCQP.IsSOCPFeasible`. -/
lemma ScalarQCQP.isSOCPFeasible_def (P : ScalarQCQP n m)
    (z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    P.IsSOCPFeasible z =
      ((∀ i : n, (z i).fst - (z i).snd 0 = 1) ∧
        (∀ i : n, z i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ k : m,
          (∑ i : n, socPair (P.con k).quadCoeff ((P.con k).lin i) (z i)) +
            (P.con k).const ≤ 0) :=
  rfl

/-- Characterization of `ScalarQCQP.IsSOCPFeasible`. -/
@[simp, grind =]
lemma ScalarQCQP.isSOCPFeasible_iff (P : ScalarQCQP n m)
    (z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    P.IsSOCPFeasible z ↔
      (∀ i : n, (z i).fst - (z i).snd 0 = 1) ∧
        (∀ i : n, z i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ k : m,
          (∑ i : n, socPair (P.con k).quadCoeff ((P.con k).lin i) (z i)) +
            (P.con k).const ≤ 0 :=
  Iff.rfl

/-- Objective value of `\eqref{SOCP}`. -/
@[expose]
def ScalarQCQP.socpObj (P : ScalarQCQP n m)
    (z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (∑ i : n, socPair P.obj.quadCoeff (P.obj.lin i) (z i)) + P.obj.const

/-- Definitional unfolding of `ScalarQCQP.socpObj`. -/
lemma ScalarQCQP.socpObj_def (P : ScalarQCQP n m) :
    P.socpObj = fun z ↦ (∑ i : n, socPair P.obj.quadCoeff (P.obj.lin i) (z i)) + P.obj.const :=
  rfl

/-- Global optimality for `\eqref{SOCP}`. -/
@[expose]
def ScalarQCQP.IsSOCPGlobalMin (P : ScalarQCQP n m)
    (zStar : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : Prop :=
  P.IsSOCPFeasible zStar ∧
    ∀ z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)),
      P.IsSOCPFeasible z → P.socpObj zStar ≤ P.socpObj z

/-- Definitional unfolding of `ScalarQCQP.IsSOCPGlobalMin`. -/
lemma ScalarQCQP.isSOCPGlobalMin_def (P : ScalarQCQP n m)
    (zStar : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    P.IsSOCPGlobalMin zStar =
      (P.IsSOCPFeasible zStar ∧
        ∀ z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)),
          P.IsSOCPFeasible z → P.socpObj zStar ≤ P.socpObj z) :=
  rfl

/-- Characterization of `ScalarQCQP.IsSOCPGlobalMin`. -/
@[simp, grind =]
lemma ScalarQCQP.isSOCPGlobalMin_iff (P : ScalarQCQP n m)
    (zStar : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    P.IsSOCPGlobalMin zStar ↔
      P.IsSOCPFeasible zStar ∧
        ∀ z : n → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)),
          P.IsSOCPFeasible z → P.socpObj zStar ≤ P.socpObj z :=
  Iff.rfl

/-- **Equivalence between `(SDP2)` and `(SOCP)` feasibility and objective values**
(`BednarczukBruccola.tex`, Theorem 12, `\eqref{SOCP}`). -/
theorem ScalarQCQP.benSDP_iff_socp (P : ScalarQCQP n m) (x y : n → ℝ) :
    (P.toDiagQCQP.IsBenSDPFeasible x y ↔
      P.IsSOCPFeasible (fun i ↦ socLift (x i) (y i))) ∧
      P.toDiagQCQP.benSDPObj x y = P.socpObj (fun i ↦ socLift (x i) (y i)) := by
  have hobj : P.toDiagQCQP.benSDPObj x y = P.socpObj (fun i ↦ socLift (x i) (y i)) := by
    simp only [ScalarQCQP.benSDPObj_apply, ScalarQCQP.socpObj, socPair_socLift, dotProduct,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : ∑ i : n, 2 * P.obj.lin i * x i = 2 * ∑ i : n, P.obj.lin i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    linarith
  refine ⟨?_, hobj⟩
  have hquad_iff : (∀ i : n, x i ^ 2 - y i ≤ 0) ↔
      ∀ i : n, socLift (x i) (y i) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :=
    forall_congr' fun i ↦ by rw [sub_nonpos, sq_le_iff_mem_secondOrderCone]
  simp only [DiagQCQP.isBenSDPFeasible_iff, ScalarQCQP.isSOCPFeasible_iff]
  have hid : ∀ i : n, (socLift (x i) (y i)).fst - (socLift (x i) (y i)).snd 0 = 1 := fun i ↦ by
    simp only [socLift, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply,
      Matrix.cons_val_zero]; ring
  have hcon_eq : ∀ k : m,
      ∑ i : n, socPair (P.con k).quadCoeff ((P.con k).lin i) (socLift (x i) (y i)) +
        (P.con k).const =
      (P.toDiagQCQP.con k).diagCoeff ⬝ᵥ y + 2 * ((P.toDiagQCQP.con k).lin ⬝ᵥ x) +
        (P.con k).const := fun k ↦ by
    simp only [socPair_socLift, ScalarQCQP.toDiagQCQP_con, ScalarQuadFunc.toDiagQuadFunc_diagCoeff,
      ScalarQuadFunc.toDiagQuadFunc_lin, dotProduct, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : ∑ i : n, 2 * (P.con k).lin i * x i = 2 * ∑ i : n, (P.con k).lin i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    linarith
  simp_rw [hcon_eq, hquad_iff]
  exact ⟨fun ⟨hc, hq⟩ ↦ ⟨hid, hq, hc⟩, fun ⟨_, hq, hc⟩ ↦ ⟨hc, hq⟩⟩

/-- **Equivalence of global minima between `(SDP2)` and `(SOCP)`**
(`BednarczukBruccola.tex`, Theorem 12). -/
theorem ScalarQCQP.socp_isGlobalMin_iff_benSDP_isGlobalMin (P : ScalarQCQP n m)
    (xStar yStar : n → ℝ) :
    P.IsSOCPGlobalMin (fun i ↦ socLift (xStar i) (yStar i)) ↔
      P.toDiagQCQP.IsBenSDPGlobalMin xStar yStar := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(P.benSDP_iff_socp xStar yStar).1.mpr hfeas, fun x y hxy ↦ ?_⟩
    rw [(P.benSDP_iff_socp xStar yStar).2, (P.benSDP_iff_socp x y).2]
    exact hmin (fun i ↦ socLift (x i) (y i)) ((P.benSDP_iff_socp x y).1.mp hxy)
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(P.benSDP_iff_socp xStar yStar).1.mp hfeas, fun z hz ↦ ?_⟩
    have hz_lift : z = fun i ↦ socLift ((z i).snd 1) ((z i).fst + (z i).snd 0) :=
      funext fun i ↦ eq_socLift_of_fst_sub_snd_zero (hz.1 i)
    rw [hz_lift] at hz ⊢
    rw [← (P.benSDP_iff_socp xStar yStar).2,
      ← (P.benSDP_iff_socp (fun i ↦ (z i).snd 1) (fun i ↦ (z i).fst + (z i).snd 0)).2]
    exact hmin _ _ ((P.benSDP_iff_socp _ _).1.mpr hz)

/-- **Exactness of `(SOCP)` for S-QCQP** (`BednarczukBruccola.tex`, Theorem 12):
for `P : ScalarQCQP n m` with `m + 1 < n` satisfying Slater's condition, if `xStar` is a global
minimizer of `P`, then `fun i ↦ socLift (xStar i) (xStar i ^ 2)` is a global minimizer of
`\eqref{SOCP}` and the optimal objective values coincide. -/
theorem ScalarQCQP.socp_exact [Fintype m] (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar) :
    P.IsSOCPGlobalMin (fun i ↦ socLift (xStar i) (xStar i ^ 2)) ∧
      P.socpObj (fun i ↦ socLift (xStar i) (xStar i ^ 2)) = P.obj.eval xStar := by
  obtain ⟨hben_min, hben_obj⟩ := P.benSDP_exact hdim hSlater hmin
  refine ⟨(P.socp_isGlobalMin_iff_benSDP_isGlobalMin xStar (fun i ↦ xStar i ^ 2)).mpr hben_min, ?_⟩
  rw [← (P.benSDP_iff_socp xStar (fun i ↦ xStar i ^ 2)).2, hben_obj]

end

end SOCP

/-! ### Section 5 `(SOCP)` Counterexample and Non-Degenerate Exactness Witness -/

section Section5SOCP

/-- **Counterexample to omitting the factor `2` on `b_{ki}` in `\eqref{SOCP}`**:
for `J(x) = ‖x‖²` and `f₁(x) = ‖x‖² + 2 x₀ - 2 ≤ 0` on `ℝ³` (`m + 1 = 2 < 3`), Slater holds at
`0`, `a_J + a₁ = 2 ≥ 0`, `x* = 0` is globally optimal, and `(x, y) = ((1, 0, 0), (1, 0, 0))` lifts
into the Lorentz cones and satisfies the written `(SOCP)` inequality `∑ (a₁, a₁, b₁ᵢ)ᵀ xᵢ + c₁ ≤ 0`
(evaluating to `0`), yet fails the `(SDP2)` constraint `a₁ ∑ yᵢ + 2 b₁ᵀ x + c₁ ≤ 0` (`= 1 > 0`). -/
theorem exists_written_socp_not_equiv_benSDP :
    ∃ (P : ScalarQCQP (Fin 3) (Fin 1)) (x y : Fin 3 → ℝ),
      P.HasSlater ∧
      (∃ γ : Fin 1 → ℝ, (∀ k, 0 ≤ γ k) ∧ γ ≠ 0 ∧
        0 ≤ P.obj.quadCoeff + ∑ k, γ k * (P.con k).quadCoeff) ∧
      (∃ xStar : Fin 3 → ℝ, P.IsGlobalMin xStar) ∧
      (∀ i : Fin 3,
        socLift (x i) (y i) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
      (∑ i : Fin 3,
        ((P.con 0).quadCoeff * (socLift (x i) (y i)).fst +
          (P.con 0).quadCoeff * (socLift (x i) (y i)).snd 0 +
          (P.con 0).lin i * (socLift (x i) (y i)).snd 1)) + (P.con 0).const ≤ 0 ∧
      ¬ P.toDiagQCQP.IsBenSDPFeasible x y := by
  let P : ScalarQCQP (Fin 3) (Fin 1) :=
    { obj := { quadCoeff := 1, lin := 0, const := 0 }
      con := fun _ ↦ { quadCoeff := 1, lin := ![1, 0, 0], const := -2 } }
  let x : Fin 3 → ℝ := ![1, 0, 0]
  let y : Fin 3 → ℝ := ![1, 0, 0]
  refine ⟨P, x, y, ⟨0, fun _ ↦ by simp [P, ScalarQuadFunc.eval_apply]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun h ↦ by simpa using congr_fun h 0, ?_⟩
    simp [P]
  · refine ⟨0, fun _ ↦ by simp [P, ScalarQuadFunc.eval_apply], fun z _ ↦ ?_⟩
    simpa [P, ScalarQuadFunc.eval_apply] using dotProduct_self_star_nonneg z
  · intro i
    rw [← sq_le_iff_mem_secondOrderCone]
    fin_cases i <;> simp [x, y]
  · simp [P, x, y, socLift, Fin.sum_univ_three]
    norm_num
  · intro hben
    have hc := hben.1 0
    simp [P, x, y, dotProduct, Fin.sum_univ_three] at hc
    norm_num at hc

/-- **Unconditional non-degenerate witness for `(SOCP)` exactness**:
on `Fin 3` with `m = 1` (`m + 1 = 2 < 3`), minimizing `J(x) = -‖x‖² + 2 x₀ + 4` subject to
`f₁(x) = ‖x‖² - 1 ≤ 0`, `x* = (-1, 0, 0) ≠ 0` is a global minimizer with `P.obj.lin ≠ 0`,
`P.obj.const ≠ 0`, `P.HasSlater`, and `(SOCP)` is exact at `fun i ↦ socLift (x* i) (x* i ^ 2)`
with common optimal value `1`. -/
theorem exists_socp_exact_witness :
    ∃ (P : ScalarQCQP (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ),
      xStar ≠ 0 ∧
      P.obj.lin ≠ 0 ∧
      P.obj.const ≠ 0 ∧
      P.HasSlater ∧
      P.IsGlobalMin xStar ∧
      P.IsSOCPGlobalMin (fun i ↦ socLift (xStar i) (xStar i ^ 2)) ∧
      P.socpObj (fun i ↦ socLift (xStar i) (xStar i ^ 2)) = P.obj.eval xStar := by
  let P : ScalarQCQP (Fin 3) (Fin 1) :=
    { obj := { quadCoeff := -1, lin := ![1, 0, 0], const := 4 }
      con := fun _ ↦ { quadCoeff := 1, lin := 0, const := -1 } }
  let xStar : Fin 3 → ℝ := ![-1, 0, 0]
  let γ : Fin 1 → ℝ := fun _ ↦ 2
  have hx_ne : xStar ≠ 0 := fun h ↦ by simpa [xStar] using congrFun h 0
  have hlin_ne : P.obj.lin ≠ 0 := fun h ↦ by simpa [P] using congrFun h 0
  have hconst_ne : P.obj.const ≠ 0 := by simp [P]
  have hSlater : P.HasSlater := ⟨0, fun _ ↦ by simp [P, ScalarQuadFunc.eval_apply]⟩
  have hactive : (P.con 0).eval xStar = 0 := by
    simp only [P, xStar, ScalarQuadFunc.eval_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  have hfeas : P.IsFeasible xStar := fun k ↦ by
    obtain rfl : k = 0 := Subsingleton.elim k 0; exact le_of_eq hactive
  have hkkt : P.IsScalarKKT xStar γ := by
    refine ⟨fun _ ↦ by norm_num [γ], by simp [P, γ], ?_, fun k ↦ ?_⟩
    · ext i; fin_cases i <;> simp [P, xStar, γ]; norm_num
    · obtain rfl : k = 0 := Subsingleton.elim k 0; rw [hactive, mul_zero]
  have hmin : P.IsGlobalMin xStar := P.isGlobalMin_of_isScalarKKT hfeas hkkt
  obtain ⟨hsocp, hsocp_val⟩ := P.socp_exact (by decide) hSlater hmin
  exact ⟨P, xStar, hx_ne, hlin_ne, hconst_ne, hSlater, hmin, hsocp, hsocp_val⟩

end Section5SOCP

end Papers.arxiv_2206_00618
