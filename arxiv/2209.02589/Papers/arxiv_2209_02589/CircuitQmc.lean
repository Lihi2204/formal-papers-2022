module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.CircuitQmcFrame
public import Papers.arxiv_2209_02589.CircuitEpr
public import Papers.arxiv_2209_02589.Starbound
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Max-Cut Random-Axis Averaging and Counterexamples (`arXiv:2209.02589`, Section 4.2)

This module formalizes the uniform-Haar-averaged QMC circuit edge energy formula
(`qmc_circuit_expected_energy_exact`), the repaired Lemma `rotation_lemma_QMC` for `|K ∩ L| ≤ 1`
(`rotation_lemma_QMC_of_card_common_le_one`), the universal pointwise lower bound on arbitrary
graphs (`qmc_circuit_expected_energy_lower_bound`), and compiling counterexamples refuting the
unrepaired equality and unconstrained-angle inequality at `main.tex:314, 765`.
-/

public section

open Matrix Complex Finset MeasureTheory
open scoped ComplexConjugate

namespace Papers.arxiv_2209_02589

/-! ### Haar-averaged QMC circuit energy on arbitrary simple graphs -/

section AveragedQmc

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem abs_prod_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, |f x| ≤ 1) : |∏ x ∈ s, f x| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith only [h1, h2, abs_nonneg (f a), abs_nonneg (∏ x ∈ t, f x)]

/-- Even-parity common-neighbor trigonometric product `(P_- + P_+) / 2` for fixed angles `θ` and
edge signs `τ`. -/
noncomputable def qmcCommonEvenProd {α : Type*} (C : Finset α) (c1 c2 s1 s2 τ : α → ℝ) : ℝ :=
  (∏ w ∈ C, (c1 w * c2 w + τ w * s1 w * s2 w) +
   ∏ w ∈ C, (c1 w * c2 w - τ w * s1 w * s2 w)) / 2

/-- Odd-parity common-neighbor trigonometric product `(P_- - P_+) / 2` for fixed angles `θ` and
edge signs `τ`. -/
noncomputable def qmcCommonOddProd {α : Type*} (C : Finset α) (c1 c2 s1 s2 τ : α → ℝ) : ℝ :=
  (∏ w ∈ C, (c1 w * c2 w + τ w * s1 w * s2 w) -
   ∏ w ∈ C, (c1 w * c2 w - τ w * s1 w * s2 w)) / 2

/-- For any angles `α1, α2`, signs `|τ w| ≤ 1`, and `|lam| ≤ 1`,
`|qmcCommonEvenProd + lam * qmcCommonOddProd| ≤ 1`. -/
theorem abs_qmcCommon_combo_le_one {α : Type*} (C : Finset α) (α1 α2 τ : α → ℝ)
    (hτ : ∀ w ∈ C, |τ w| ≤ 1) {lam : ℝ} (hlam : |lam| ≤ 1) :
    |qmcCommonEvenProd C (fun w ↦ Real.cos (α1 w)) (fun w ↦ Real.cos (α2 w))
        (fun w ↦ Real.sin (α1 w)) (fun w ↦ Real.sin (α2 w)) τ +
      lam * qmcCommonOddProd C (fun w ↦ Real.cos (α1 w)) (fun w ↦ Real.cos (α2 w))
        (fun w ↦ Real.sin (α1 w)) (fun w ↦ Real.sin (α2 w)) τ| ≤ 1 := by
  have hfac (a b t : ℝ) (ht : |t| ≤ 1) :
      |Real.cos a * Real.cos b + t * Real.sin a * Real.sin b| ≤ 1 := by
    have hcs : |Real.cos a| * |Real.cos b| + |Real.sin a| * |Real.sin b| ≤ 1 := by
      have hsq : (|Real.cos a| * |Real.cos b| + |Real.sin a| * |Real.sin b|) ^ 2 +
          (|Real.cos a| * |Real.sin b| - |Real.sin a| * |Real.cos b|) ^ 2 = 1 := by
        have ha : |Real.cos a| ^ 2 + |Real.sin a| ^ 2 = 1 := by
          rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        have hb : |Real.cos b| ^ 2 + |Real.sin b| ^ 2 = 1 := by
          rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        nlinarith
      nlinarith [sq_nonneg (|Real.cos a| * |Real.sin b| - |Real.sin a| * |Real.cos b|),
        abs_nonneg (Real.cos a), abs_nonneg (Real.cos b),
        abs_nonneg (Real.sin a), abs_nonneg (Real.sin b)]
    have htri := abs_add_le (Real.cos a * Real.cos b) (t * Real.sin a * Real.sin b)
    have htri' : |Real.cos a * Real.cos b + t * Real.sin a * Real.sin b| ≤
        |Real.cos a| * |Real.cos b| + |t| * |Real.sin a| * |Real.sin b| := by
      simpa only [abs_mul] using htri
    have hts : |t| * |Real.sin a| * |Real.sin b| ≤ |Real.sin a| * |Real.sin b| := by
      calc
        |t| * |Real.sin a| * |Real.sin b| = |t| * (|Real.sin a| * |Real.sin b|) := by ring
        _ ≤ 1 * (|Real.sin a| * |Real.sin b|) :=
          mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |Real.sin a| * |Real.sin b| := one_mul _
    linarith
  let Ppos := ∏ w ∈ C, (Real.cos (α1 w) * Real.cos (α2 w) +
    τ w * Real.sin (α1 w) * Real.sin (α2 w))
  let Pneg := ∏ w ∈ C, (Real.cos (α1 w) * Real.cos (α2 w) -
    τ w * Real.sin (α1 w) * Real.sin (α2 w))
  have hPpos : |Ppos| ≤ 1 :=
    abs_prod_le_one C _ fun w hw ↦ hfac (α1 w) (α2 w) (τ w) (hτ w hw)
  have hPneg : |Pneg| ≤ 1 :=
    abs_prod_le_one C _ fun w hw ↦ by
      simpa [sub_eq_add_neg, neg_mul] using hfac (α1 w) (α2 w) (-(τ w)) (by simpa using hτ w hw)
  have hEq : qmcCommonEvenProd C (fun w ↦ Real.cos (α1 w)) (fun w ↦ Real.cos (α2 w))
        (fun w ↦ Real.sin (α1 w)) (fun w ↦ Real.sin (α2 w)) τ +
      lam * qmcCommonOddProd C (fun w ↦ Real.cos (α1 w)) (fun w ↦ Real.cos (α2 w))
        (fun w ↦ Real.sin (α1 w)) (fun w ↦ Real.sin (α2 w)) τ =
      ((1 + lam) / 2) * Ppos + ((1 - lam) / 2) * Pneg := by
    unfold qmcCommonEvenProd qmcCommonOddProd; dsimp only [Ppos, Pneg]; ring
  rw [hEq]
  have hlam' := abs_le.mp hlam
  have htri := abs_add_le (((1 + lam) / 2) * Ppos) (((1 - lam) / 2) * Pneg)
  have hc1 : 0 ≤ (1 + lam) / 2 := by linarith [hlam'.1]
  have hc2 : 0 ≤ (1 - lam) / 2 := by linarith [hlam'.2]
  rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2] at htri
  nlinarith [abs_nonneg Ppos, abs_nonneg Pneg]

/-- When `cos (α1 w) ≥ 0` and `cos (α2 w) ≥ 0` on `C` (e.g. for angles in `[0, π / 4]`),
`qmcCommonEvenProd` coincides with `Starbound.commonNeighborEvenProd` of the sines. -/
theorem qmcCommonEvenProd_eq_commonNeighborEvenProd {α : Type*} (C : Finset α)
    (α1 α2 τ : α → ℝ)
    (hc1 : ∀ w ∈ C, 0 ≤ Real.cos (α1 w)) (hc2 : ∀ w ∈ C, 0 ≤ Real.cos (α2 w)) :
    qmcCommonEvenProd C (fun w ↦ Real.cos (α1 w)) (fun w ↦ Real.cos (α2 w))
        (fun w ↦ Real.sin (α1 w)) (fun w ↦ Real.sin (α2 w)) τ =
      commonNeighborEvenProd C (fun w ↦ Real.sin (α1 w)) (fun w ↦ Real.sin (α2 w)) τ := by
  have hsq (a : ℝ) (ha : 0 ≤ Real.cos a) : Real.cos a = Real.sqrt (1 - Real.sin a ^ 2) := by
    rw [show 1 - Real.sin a ^ 2 = Real.cos a ^ 2 by linarith [Real.sin_sq_add_cos_sq a],
      Real.sqrt_sq ha]
  unfold qmcCommonEvenProd
  rw [commonNeighborEvenProd_eq]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    dsimp only
    rw [hsq (α1 w) (hc1 w hw), hsq (α2 w) (hc2 w hw)]
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    dsimp only
    rw [hsq (α1 w) (hc1 w hw), hsq (α2 w) (hc2 w hw)]

omit [Fintype V] [DecidableEq V] in
private lemma abs_qmcCommon_combo_edges_le_one (S : Finset V) (v : V → Fin 3 → ℝ)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) (i j : V)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    |qmcCommonEvenProd S
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) +
      lam * qmcCommonOddProd S
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))| ≤ 1 :=
  abs_qmcCommon_combo_le_one S (fun w ↦ 2 * θ s(i, w)) (fun w ↦ 2 * θ s(w, j))
    (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
    (fun w _ ↦ by
      rcases qmcEdgeSign_eq_one_or_neg_one v φ s(i, w) with h1 | h1 <;>
      rcases qmcEdgeSign_eq_one_or_neg_one v φ s(w, j) with h2 | h2 <;>
      simp [h1, h2]) hlam

/-- **Exact uniform-Haar-averaged QMC circuit edge energy on ANY simple graph `G`**:
```
𝔼_φ[⟨h_{ij}⟩(φ)] = E_{ij} * (1/2 + (1/2) 𝔼_φ[VV(φ)] + (1/π) sin(2 θ_{ij}) (∏_K cos + ∏_L cos))
  + (1/2) (1 - E_{ij}) * 𝔼_φ[1 - VV(φ) - cos(φ_i - φ_j + δ_-) QQ(φ)]
```
where `VV(φ)` and `QQ(φ)` are the common-neighbor correlation products. The second term is
always `≥ 0` pointwise in `φ`, and was omitted at `main.tex:765`. -/
theorem qmc_circuit_expected_energy_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j) :
    let E := (1 - v i ⬝ᵥ v j) / 2
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    let δm : AddCircle (2 * Real.pi) :=
      ((qmcCouplingMinus (v i) (v j)).arg : AddCircle (2 * Real.pi))
    let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
    let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
    let VV (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
      PK * PL * qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
    let QQ (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
      PK * PL * qmcCommonOddProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
    ∫ φ, stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) ∂qmcAngleMeasure V =
      E * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (∫ φ, VV φ ∂qmcAngleMeasure V) +
        (1 / Real.pi) * Real.sin (2 * θ s(i, j)) *
          ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j))))) +
      (1 / 2 : ℝ) * (1 - E) *
        ∫ φ, (1 - VV φ - cosCircle (φ i - φ j + δm) * QQ φ) ∂qmcAngleMeasure V := by
  intro E K L δm PK PL VV QQ
  have hij : i ≠ j := G.ne_of_adj hadj
  let δp : AddCircle (2 * Real.pi) := ((qmcCouplingPlus (v i) (v j)).arg : AddCircle (2 * Real.pi))
  let Vi := ∏ k ∈ K, Real.cos (2 * θ s(i, k))
  let Vj := ∏ l ∈ L, Real.cos (2 * θ s(l, j))
  -- Identify Ppos/Pneg with qmcCommonEvenProd/OddProd pointwise in φ
  have hVV_eq (φ : V → AddCircle (2 * Real.pi)) :
      let α := qmcSignedAngle v θ φ
      let Ppos := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) + 2 * α s(w, j))
      let Pneg := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) - 2 * α s(w, j))
      PK * PL * ((Pneg + Ppos) / 2) = VV φ := by
    intro α Ppos Pneg
    have hp1 : Pneg = ∏ w ∈ K ∩ L,
        (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) +
          (qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Real.cos_sub, cos_two_mul_qmcSignedAngle, cos_two_mul_qmcSignedAngle,
        sin_two_mul_qmcSignedAngle, sin_two_mul_qmcSignedAngle]
      ring
    have hp2 : Ppos = ∏ w ∈ K ∩ L,
        (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
          (qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Real.cos_add, cos_two_mul_qmcSignedAngle, cos_two_mul_qmcSignedAngle,
        sin_two_mul_qmcSignedAngle, sin_two_mul_qmcSignedAngle]
      ring
    simp only [VV, qmcCommonEvenProd, hp1, hp2]
  have hQQ_eq (φ : V → AddCircle (2 * Real.pi)) :
      let α := qmcSignedAngle v θ φ
      let Ppos := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) + 2 * α s(w, j))
      let Pneg := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) - 2 * α s(w, j))
      PK * PL * ((Pneg - Ppos) / 2) = QQ φ := by
    intro α Ppos Pneg
    have hp1 : Pneg = ∏ w ∈ K ∩ L,
        (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) +
          (qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Real.cos_sub, cos_two_mul_qmcSignedAngle, cos_two_mul_qmcSignedAngle,
        sin_two_mul_qmcSignedAngle, sin_two_mul_qmcSignedAngle]
      ring
    have hp2 : Ppos = ∏ w ∈ K ∩ L,
        (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
          (qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Real.cos_add, cos_two_mul_qmcSignedAngle, cos_two_mul_qmcSignedAngle,
        sin_two_mul_qmcSignedAngle, sin_two_mul_qmcSignedAngle]
      ring
    simp only [QQ, qmcCommonOddProd, hp1, hp2]
  -- Pointwise decomposition of the integrand into 5 pieces
  let f1 (φ : V → AddCircle (2 * Real.pi)) : ℝ := E * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * VV φ)
  let f2 (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
    (1 / 2 : ℝ) * (1 - E) * (1 - VV φ - cosCircle (φ i - φ j + δm) * QQ φ)
  let f3 (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
    (1 / 2 : ℝ) * E * Real.sin (2 * θ s(i, j)) * (Vi + Vj) * |sinCircle (φ i + φ j + δp)|
  let f4 (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
    (1 / 2 : ℝ) * E * cosCircle (φ i + φ j + δp) * QQ φ
  let f5 (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
    (1 / 2 : ℝ) * (1 - E) * Real.sin (2 * θ s(i, j)) * (Vi - Vj) *
      (qmcEdgeSign v φ s(i, j) * sinCircle (φ i - φ j + δm))
  have hpoint (φ : V → AddCircle (2 * Real.pi)) :
      stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) =
        f1 φ + f2 φ + f3 φ + f4 φ + f5 φ := by
    rw [qmc_circuit_energy_fixed G hv θ φ hadj, hVV_eq φ, hQQ_eq φ]
    have htrig := qmcAxis_dot_trig (hv i) (hv j) (φ i) (φ j)
    have hsin_ij : Real.sin (2 * qmcSignedAngle v θ φ s(i, j)) =
        qmcEdgeSign v φ s(i, j) * Real.sin (2 * θ s(i, j)) :=
      sin_two_mul_qmcSignedAngle v θ φ s(i, j)
    have hsgn_abs : qmcEdgeSign v φ s(i, j) * (E * sinCircle (φ i + φ j + δp)) =
        E * |sinCircle (φ i + φ j + δp)| := by
      rw [qmcEdgeSign_mk]
      exact qmcEdgeSignPair_mul_E_sin (hv i) (hv j) (φ i) (φ j)
    have hvv_eq : v i ⬝ᵥ v j = 1 - 2 * E := by dsimp only [E]; ring
    rw [hsin_ij, htrig.2.1, hvv_eq]
    have hmn_eq : qmcAxisM (v i) (φ i) ⬝ᵥ qmcAxisN (v j) (φ j) =
        -(E * sinCircle (φ i + φ j + δp) + (1 - E) * sinCircle (φ i - φ j + δm)) := by
      have h := htrig.2.2.1
      dsimp only [E, δp, δm]
      linarith
    have hnm_eq : qmcAxisN (v i) (φ i) ⬝ᵥ qmcAxisM (v j) (φ j) =
        -(E * sinCircle (φ i + φ j + δp) - (1 - E) * sinCircle (φ i - φ j + δm)) := by
      have h := htrig.2.2.2
      dsimp only [E, δp, δm]
      linarith
    rw [hmn_eq, hnm_eq]
    dsimp only [f1, f2, f3, f4, f5, Vi, Vj]
    linear_combination (1 / 2 : ℝ) * Real.sin (2 * θ s(i, j)) * (Vi + Vj) * hsgn_abs
  -- Measurability and boundedness (hence integrability) of VV, QQ, and f1..f5
  have hmeas_VV : Measurable VV := by
    unfold VV qmcCommonEvenProd
    refine measurable_const.mul (Measurable.div_const ?_ 2)
    refine Measurable.add ?_ ?_
    · refine Finset.measurable_prod (K ∩ L) fun w _ ↦ ?_
      exact measurable_const.add
        ((((measurable_qmcEdgeSign v s(i, w)).mul (measurable_qmcEdgeSign v s(w, j))).mul
          measurable_const).mul measurable_const)
    · refine Finset.measurable_prod (K ∩ L) fun w _ ↦ ?_
      exact measurable_const.sub
        ((((measurable_qmcEdgeSign v s(i, w)).mul (measurable_qmcEdgeSign v s(w, j))).mul
          measurable_const).mul measurable_const)
  have hmeas_QQ : Measurable QQ := by
    unfold QQ qmcCommonOddProd
    refine measurable_const.mul (Measurable.div_const ?_ 2)
    refine Measurable.sub ?_ ?_
    · refine Finset.measurable_prod (K ∩ L) fun w _ ↦ ?_
      exact measurable_const.add
        ((((measurable_qmcEdgeSign v s(i, w)).mul (measurable_qmcEdgeSign v s(w, j))).mul
          measurable_const).mul measurable_const)
    · refine Finset.measurable_prod (K ∩ L) fun w _ ↦ ?_
      exact measurable_const.sub
        ((((measurable_qmcEdgeSign v s(i, w)).mul (measurable_qmcEdgeSign v s(w, j))).mul
          measurable_const).mul measurable_const)
  have hPK1 : |PK| ≤ 1 :=
    abs_prod_le_one (K \ L) _ fun k _ ↦ Real.abs_cos_le_one _
  have hPL1 : |PL| ≤ 1 :=
    abs_prod_le_one (L \ K) _ fun l _ ↦ Real.abs_cos_le_one _
  have hbound_VV (φ : V → AddCircle (2 * Real.pi)) : |VV φ| ≤ 1 := by
    have hE1 := abs_qmcCommon_combo_edges_le_one (K ∩ L) v θ φ i j (lam := 0) (by norm_num)
    simp only [zero_mul, add_zero] at hE1
    dsimp only [VV]
    rw [abs_mul, abs_mul]
    have h1 : |PK| * |PL| ≤ 1 := by nlinarith [abs_nonneg PK, abs_nonneg PL]
    nlinarith [abs_nonneg PK, abs_nonneg PL,
      abs_nonneg (qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)))]
  have hbound_QQ (φ : V → AddCircle (2 * Real.pi)) : |QQ φ| ≤ 1 := by
    have h1 := abs_le.mp (abs_qmcCommon_combo_edges_le_one (K ∩ L) v θ φ i j (lam := 1)
      (by norm_num))
    have h2 := abs_le.mp (abs_qmcCommon_combo_edges_le_one (K ∩ L) v θ φ i j (lam := -1)
      (by norm_num))
    have hodd : |qmcCommonOddProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    dsimp only [QQ]
    rw [abs_mul, abs_mul]
    have hP1 : |PK| * |PL| ≤ 1 := by nlinarith [abs_nonneg PK, abs_nonneg PL]
    nlinarith [abs_nonneg PK, abs_nonneg PL,
      abs_nonneg (qmcCommonOddProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)))]
  have hcos_abs_le (x : AddCircle (2 * Real.pi)) : |cosCircle x| ≤ 1 := by
    induction x using QuotientAddGroup.induction_on with
    | H t => rw [cosCircle_coe]; exact Real.abs_cos_le_one t
  have hsin_abs_le (x : AddCircle (2 * Real.pi)) : |sinCircle x| ≤ 1 := by
    induction x using QuotientAddGroup.induction_on with
    | H t => rw [sinCircle_coe]; exact Real.abs_sin_le_one t
  have hint_VV : Integrable VV (qmcAngleMeasure V) :=
    Integrable.of_bound hmeas_VV.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using hbound_VV φ)
  have hint_f1 : Integrable f1 (qmcAngleMeasure V) :=
    ((integrable_const (1 / 2 : ℝ)).add (hint_VV.const_mul (1 / 2 : ℝ))).const_mul E
  have hint_f2 : Integrable f2 (qmcAngleMeasure V) := by
    have hmeas_cos : Measurable (fun φ : V → AddCircle (2 * Real.pi) ↦
        cosCircle (φ i - φ j + δm)) :=
      continuous_cosCircle.measurable.comp
        (((measurable_pi_apply i).sub (measurable_pi_apply j)).add measurable_const)
    have hmeas_2 : Measurable f2 :=
      measurable_const.mul ((measurable_const.sub hmeas_VV).sub (hmeas_cos.mul hmeas_QQ))
    refine Integrable.of_bound hmeas_2.aestronglyMeasurable (|1 - E| * 2)
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only [f2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb1 : |1 - VV φ - cosCircle (φ i - φ j + δm) * QQ φ| ≤ 3 := by
      have h3 : |cosCircle (φ i - φ j + δm) * QQ φ| ≤ 1 := by
        rw [abs_mul]; nlinarith [hcos_abs_le (φ i - φ j + δm), hbound_QQ φ,
          abs_nonneg (cosCircle (φ i - φ j + δm)), abs_nonneg (QQ φ)]
      have h12 := abs_sub_le (1 - VV φ) 0 (cosCircle (φ i - φ j + δm) * QQ φ)
      have h10 := abs_sub_le (1 : ℝ) 0 (VV φ)
      simp only [sub_zero, zero_sub, abs_neg, abs_one] at h12 h10
      linarith [hbound_VV φ, h3]
    -- Use bound 4 to avoid tightness issues
    have : |1 - VV φ - cosCircle (φ i - φ j + δm) * QQ φ| ≤ 4 := by linarith
    nlinarith [abs_nonneg (1 - E)]
  have hint_f3 : Integrable f3 (qmcAngleMeasure V) := by
    have hmeas_3 : Measurable f3 :=
      measurable_const.mul (continuous_abs.measurable.comp (continuous_sinCircle.measurable.comp
        (((measurable_pi_apply i).add (measurable_pi_apply j)).add measurable_const)))
    refine Integrable.of_bound hmeas_3.aestronglyMeasurable
      |(1 / 2 : ℝ) * E * Real.sin (2 * θ s(i, j)) * (Vi + Vj)|
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only [f3]
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    nlinarith [hsin_abs_le (φ i + φ j + δp),
      abs_nonneg ((1 / 2 : ℝ) * E * Real.sin (2 * θ s(i, j)) * (Vi + Vj))]
  have hint_f4 : Integrable f4 (qmcAngleMeasure V) := by
    have hmeas_4 : Measurable f4 :=
      (measurable_const.mul (continuous_cosCircle.measurable.comp
        (((measurable_pi_apply i).add (measurable_pi_apply j)).add measurable_const))).mul hmeas_QQ
    refine Integrable.of_bound hmeas_4.aestronglyMeasurable |(1 / 2 : ℝ) * E|
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only [f4]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |cosCircle (φ i + φ j + δp)| * |QQ φ| ≤ 1 := by
      nlinarith [hcos_abs_le (φ i + φ j + δp), hbound_QQ φ,
        abs_nonneg (cosCircle (φ i + φ j + δp)), abs_nonneg (QQ φ)]
    nlinarith [abs_nonneg ((1 / 2 : ℝ) * E),
      abs_nonneg (cosCircle (φ i + φ j + δp)), abs_nonneg (QQ φ)]
  have hint_f5 : Integrable f5 (qmcAngleMeasure V) := by
    have hmeas_5 : Measurable f5 :=
      measurable_const.mul ((measurable_qmcEdgeSign v s(i, j)).mul
        (continuous_sinCircle.measurable.comp
          (((measurable_pi_apply i).sub (measurable_pi_apply j)).add measurable_const)))
    refine Integrable.of_bound hmeas_5.aestronglyMeasurable
      |(1 / 2 : ℝ) * (1 - E) * Real.sin (2 * θ s(i, j)) * (Vi - Vj)|
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only [f5]
    rw [Real.norm_eq_abs, abs_mul, abs_mul (qmcEdgeSign v φ s(i, j))]
    have hs1 : |qmcEdgeSign v φ s(i, j)| = 1 := by
      rcases qmcEdgeSign_eq_one_or_neg_one v φ s(i, j) with h | h <;> simp [h]
    rw [hs1, one_mul]
    nlinarith [hsin_abs_le (φ i - φ j + δm),
      abs_nonneg ((1 / 2 : ℝ) * (1 - E) * Real.sin (2 * θ s(i, j)) * (Vi - Vj))]
  -- Vanishing of f4 by shift (φ_i + π/2, φ_j + π/2, φ_w - π/2 for w ∈ K ∩ L)
  have hint4_zero : ∫ φ, f4 φ ∂qmcAngleMeasure V = 0 := by
    let c : V → AddCircle (2 * Real.pi) := fun k ↦
      if k = i ∨ k = j then ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
      else if k ∈ K ∩ L then ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi))
      else 0
    refine integral_eq_zero_of_shift_neg_qmcAngleMeasure c fun φ ↦ ?_
    have hci : c i = ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by simp [c]
    have hcj : c j = ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by simp [c]
    have hpi : ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) +
        ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hcos_neg : cosCircle ((φ + c) i + (φ + c) j + δp) = -cosCircle (φ i + φ j + δp) := by
      simp only [Pi.add_apply, hci, hcj]
      have harg : φ i + (Real.pi / 2 : ℝ) + (φ j + (Real.pi / 2 : ℝ)) + δp =
          (φ i + φ j + δp) + (Real.pi : AddCircle (2 * Real.pi)) := by
        rw [← hpi]; abel
      rw [harg, cosCircle_add_pi]
    have hQQ_inv : QQ (φ + c) = QQ φ := by
      have hsgn_w (w : V) (hw : w ∈ K ∩ L) :
          qmcEdgeSign v (φ + c) s(i, w) = qmcEdgeSign v φ s(i, w) ∧
          qmcEdgeSign v (φ + c) s(w, j) = qmcEdgeSign v φ s(w, j) := by
        have hwi : w ≠ i := G.ne_of_adj ((G.mem_neighborFinset i w).mp
          (Finset.mem_of_mem_erase (Finset.mem_inter.mp hw).1)) |>.symm
        have hwj : w ≠ j := (Finset.mem_erase.mp (Finset.mem_inter.mp hw).1).1
        have hcw : c w = ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi)) := by
          simp only [c, hwi, hwj, or_self, ↓reduceIte, hw]
        have hzero : ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) +
            ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
          rw [← QuotientAddGroup.mk_add, add_neg_cancel]
          rfl
        constructor
        · simp only [qmcEdgeSign_mk]
          refine qmcEdgeSignPair_depends_on_sum (hv i) (hv w) ?_
          simp only [Pi.add_apply, hci, hcw]
          calc
            φ i + ↑(Real.pi / 2) + (φ w + ↑(-(Real.pi / 2))) =
                (φ i + φ w) + (↑(Real.pi / 2) + ↑(-(Real.pi / 2))) := by abel
            _ = φ i + φ w := by rw [hzero, add_zero]
        · simp only [qmcEdgeSign_mk]
          refine qmcEdgeSignPair_depends_on_sum (hv w) (hv j) ?_
          simp only [Pi.add_apply, hcj, hcw]
          calc
            φ w + ↑(-(Real.pi / 2)) + (φ j + ↑(Real.pi / 2)) =
                (φ w + φ j) + (↑(Real.pi / 2) + ↑(-(Real.pi / 2))) := by abel
            _ = φ w + φ j := by rw [hzero, add_zero]
      dsimp only [QQ, qmcCommonOddProd]
      have h1 : ∏ w ∈ K ∩ L, (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) +
          qmcEdgeSign v (φ + c) s(i, w) * qmcEdgeSign v (φ + c) s(w, j) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) =
          ∏ w ∈ K ∩ L, (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) +
          qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) :=
        Finset.prod_congr rfl fun w hw ↦ by rw [(hsgn_w w hw).1, (hsgn_w w hw).2]
      have h2 : ∏ w ∈ K ∩ L, (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
          qmcEdgeSign v (φ + c) s(i, w) * qmcEdgeSign v (φ + c) s(w, j) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) =
          ∏ w ∈ K ∩ L, (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
          qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j) *
            Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) :=
        Finset.prod_congr rfl fun w hw ↦ by rw [(hsgn_w w hw).1, (hsgn_w w hw).2]
      rw [h1, h2]
    dsimp only [f4]
    rw [hcos_neg, hQQ_inv]
    ring
  -- Vanishing of f5 by shift (φ_i + π/2, φ_j - π/2)
  have hint5_zero : ∫ φ, f5 φ ∂qmcAngleMeasure V = 0 := by
    let c : V → AddCircle (2 * Real.pi) := fun k ↦
      if k = i then ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
      else if k = j then ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi))
      else 0
    refine integral_eq_zero_of_shift_neg_qmcAngleMeasure c fun φ ↦ ?_
    have hci : c i = ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by simp [c]
    have hcj : c j = ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi)) := by simp [c, hij.symm]
    have hzero : ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) +
        ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [← QuotientAddGroup.mk_add, add_neg_cancel]
      rfl
    have hpi : ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) -
        ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [← QuotientAddGroup.mk_sub]
      congr 1; ring
    have hsgn_inv : qmcEdgeSign v (φ + c) s(i, j) = qmcEdgeSign v φ s(i, j) := by
      simp only [qmcEdgeSign_mk]
      refine qmcEdgeSignPair_depends_on_sum (hv i) (hv j) ?_
      simp only [Pi.add_apply, hci, hcj]
      calc
        φ i + ↑(Real.pi / 2) + (φ j + ↑(-(Real.pi / 2))) =
            (φ i + φ j) + (↑(Real.pi / 2) + ↑(-(Real.pi / 2))) := by abel
        _ = φ i + φ j := by rw [hzero, add_zero]
    have hsin_neg : sinCircle ((φ + c) i - (φ + c) j + δm) = -sinCircle (φ i - φ j + δm) := by
      simp only [Pi.add_apply, hci, hcj]
      have harg : φ i + ↑(Real.pi / 2) - (φ j + ↑(-(Real.pi / 2))) + δm =
          (φ i - φ j + δm) + (Real.pi : AddCircle (2 * Real.pi)) := by
        rw [← hpi]; abel
      rw [harg, sinCircle_add_pi]
    dsimp only [f5]
    rw [hsgn_inv, hsin_neg]
    ring
  -- Combine all 5 integrals
  have hsum_int : ∫ φ, stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) ∂qmcAngleMeasure V =
      (((∫ φ, f1 φ ∂qmcAngleMeasure V) + (∫ φ, f2 φ ∂qmcAngleMeasure V)) +
        (∫ φ, f3 φ ∂qmcAngleMeasure V)) +
        (∫ φ, f4 φ ∂qmcAngleMeasure V) + (∫ φ, f5 φ ∂qmcAngleMeasure V) := by
    have h12 : Integrable (fun φ ↦ f1 φ + f2 φ) (qmcAngleMeasure V) := hint_f1.add hint_f2
    have h123 : Integrable (fun φ ↦ f1 φ + f2 φ + f3 φ) (qmcAngleMeasure V) := h12.add hint_f3
    have h1234 : Integrable (fun φ ↦ f1 φ + f2 φ + f3 φ + f4 φ) (qmcAngleMeasure V) :=
      h123.add hint_f4
    calc
      ∫ φ, stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) ∂qmcAngleMeasure V =
          ∫ φ, (f1 φ + f2 φ + f3 φ + f4 φ) + f5 φ ∂qmcAngleMeasure V := by
        refine integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = (∫ φ, f1 φ + f2 φ + f3 φ + f4 φ ∂qmcAngleMeasure V) +
            (∫ φ, f5 φ ∂qmcAngleMeasure V) :=
        integral_add h1234 hint_f5
      _ = ((∫ φ, f1 φ + f2 φ + f3 φ ∂qmcAngleMeasure V) + (∫ φ, f4 φ ∂qmcAngleMeasure V)) +
            (∫ φ, f5 φ ∂qmcAngleMeasure V) := by
        rw [integral_add h123 hint_f4]
      _ = (((∫ φ, f1 φ + f2 φ ∂qmcAngleMeasure V) + (∫ φ, f3 φ ∂qmcAngleMeasure V)) +
            (∫ φ, f4 φ ∂qmcAngleMeasure V)) + (∫ φ, f5 φ ∂qmcAngleMeasure V) := by
        rw [integral_add h12 hint_f3]
      _ = (((∫ φ, f1 φ ∂qmcAngleMeasure V) + (∫ φ, f2 φ ∂qmcAngleMeasure V)) +
            (∫ φ, f3 φ ∂qmcAngleMeasure V)) +
            (∫ φ, f4 φ ∂qmcAngleMeasure V) + (∫ φ, f5 φ ∂qmcAngleMeasure V) := by
        rw [integral_add hint_f1 hint_f2]
  rw [hsum_int, hint4_zero, hint5_zero, add_zero, add_zero]
  have hint1_eq : ∫ φ, f1 φ ∂qmcAngleMeasure V =
      E * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (∫ φ, VV φ ∂qmcAngleMeasure V)) := by
    dsimp only [f1]
    rw [integral_const_mul, integral_add (integrable_const _) (hint_VV.const_mul _),
      integral_const, integral_const_mul]
    simp
  have hint2_eq : ∫ φ, f2 φ ∂qmcAngleMeasure V =
      (1 / 2 : ℝ) * (1 - E) *
        ∫ φ, (1 - VV φ - cosCircle (φ i - φ j + δm) * QQ φ) ∂qmcAngleMeasure V := by
    dsimp only [f2]
    exact integral_const_mul _ _
  have hint3_eq : ∫ φ, f3 φ ∂qmcAngleMeasure V =
      E * ((1 / Real.pi) * Real.sin (2 * θ s(i, j)) * (Vi + Vj)) := by
    dsimp only [f3]
    rw [integral_const_mul, integral_abs_sinCircle_add_qmcAngleMeasure hij δp]
    ring
  rw [hint1_eq, hint2_eq, hint3_eq]
  dsimp only [Vi, Vj]
  ring

/-- The `(1 - E_{ij})` remainder integrand in `qmc_circuit_expected_energy_exact` is
pointwise non-negative for every `φ`. -/
theorem qmc_remainder_integrand_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → Fin 3 → ℝ) (θ : Sym2 V → ℝ) {i j : V} (φ : V → AddCircle (2 * Real.pi)) :
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    let δm : AddCircle (2 * Real.pi) :=
      ((qmcCouplingMinus (v i) (v j)).arg : AddCircle (2 * Real.pi))
    let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
    let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
    let VV := PK * PL * qmcCommonEvenProd (K ∩ L)
      (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
      (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
      (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
    let QQ := PK * PL * qmcCommonOddProd (K ∩ L)
      (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
      (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
      (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
    0 ≤ 1 - VV - cosCircle (φ i - φ j + δm) * QQ := by
  intro K L δm PK PL VV QQ
  have hPK1 : |PK| ≤ 1 :=
    abs_prod_le_one (K \ L) _ fun k _ ↦ Real.abs_cos_le_one _
  have hPL1 : |PL| ≤ 1 :=
    abs_prod_le_one (L \ K) _ fun l _ ↦ Real.abs_cos_le_one _
  have hcos1 : |cosCircle (φ i - φ j + δm)| ≤ 1 := by
    induction (φ i - φ j + δm) using QuotientAddGroup.induction_on with
    | H t => rw [cosCircle_coe]; exact Real.abs_cos_le_one t
  have hcombo := abs_qmcCommon_combo_edges_le_one (K ∩ L) v θ φ i j
    (lam := cosCircle (φ i - φ j + δm)) hcos1
  have hprod_le : |PK * PL| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg PK, abs_nonneg PL]
  have hfac : VV + cosCircle (φ i - φ j + δm) * QQ =
      (PK * PL) * (qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) +
      cosCircle (φ i - φ j + δm) * qmcCommonOddProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))) := by
    dsimp only [VV, QQ]; ring
  have hle1 : VV + cosCircle (φ i - φ j + δm) * QQ ≤ 1 := by
    rw [hfac]
    have h1 := le_abs_self ((PK * PL) * (qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) +
      cosCircle (φ i - φ j + δm) * qmcCommonOddProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))))
    rw [abs_mul] at h1
    nlinarith [abs_nonneg (PK * PL)]
  linarith

/-- **Repaired Lemma `rotation_lemma_QMC` for `|K ∩ L| ≤ 1`** (`main.tex:311-324`):
when `i` and `j` have at most one common neighbor,
```
𝔼_φ[⟨h_{ij}⟩] ≥ E_{ij} * (1/2 + (1/2) (∏_K cos 2θ_{ik}) (∏_L cos 2θ_{lj})
  + (1/π) sin 2θ_{ij} (∏_K cos 2θ_{ik} + ∏_L cos 2θ_{lj})),
```
with exact equality when `E_{ij} = 1` (or when `K ∩ L = ∅` and `v_i · v_j = -1`). -/
theorem rotation_lemma_QMC_of_card_common_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j)
    (hcard : (((G.neighborFinset i).erase j) ∩ ((G.neighborFinset j).erase i)).card ≤ 1) :
    let E := (1 - v i ⬝ᵥ v j) / 2
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    E * ((1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (∏ k ∈ K, Real.cos (2 * θ s(i, k))) *
          (∏ l ∈ L, Real.cos (2 * θ s(l, j))) +
        (1 / Real.pi) * Real.sin (2 * θ s(i, j)) *
          ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j))))) ≤
      ∫ φ, stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) ∂qmcAngleMeasure V := by
  intro E K L
  rw [qmc_circuit_expected_energy_exact G hv θ hadj]
  dsimp only
  have hE_le : E ≤ 1 := by
    have hnorm := (norm_qmcCoupling (hv i) (hv j)).2
    have hnn : 0 ≤ ‖qmcCouplingMinus (v i) (v j)‖ := norm_nonneg _
    dsimp only [E]; linarith
  have hVV_const (φ : V → AddCircle (2 * Real.pi)) :
      (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) *
      (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
      qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) =
      (∏ k ∈ K, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L, Real.cos (2 * θ s(l, j))) := by
    have hC_eq : qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) =
        (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(w, j))) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        simp [qmcCommonEvenProd]
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        rw [hw]
        simp only [qmcCommonEvenProd, Finset.prod_singleton]
        ring
    rw [hC_eq]
    have hK_split : ∏ k ∈ K, Real.cos (2 * θ s(i, k)) =
        (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w))) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter K L), Finset.sdiff_union_inter]
    have hL_split : ∏ l ∈ L, Real.cos (2 * θ s(l, j)) =
        (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(w, j))) := by
      rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter L K),
        Finset.sdiff_union_inter]
    rw [hK_split, hL_split]
    ring
  dsimp only [K, L] at hVV_const
  simp_rw [hVV_const]
  rw [integral_const, probReal_univ, one_smul]
  have hrem_nn : 0 ≤ ∫ φ,
      (1 - (∏ k ∈ K, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L, Real.cos (2 * θ s(l, j))) -
        cosCircle (φ i - φ j + ((qmcCouplingMinus (v i) (v j)).arg : AddCircle (2 * Real.pi))) *
          ((∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) *
           (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
           qmcCommonOddProd (K ∩ L)
            (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
            (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
            (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))))
      ∂qmcAngleMeasure V := by
    refine integral_nonneg fun φ ↦ ?_
    dsimp only [K, L]
    rw [← hVV_const φ]
    exact qmc_remainder_integrand_nonneg G v θ φ
  dsimp only [E, K, L] at hE_le hrem_nn ⊢
  nlinarith

/-- **Universal pointwise lower bound for QMC circuits on ALL simple graphs**:
if every `φ` satisfies `L_val ≤ VV(φ)`, then
`E_{ij} * (1/2 + (1/2) L_val + (1/π) sin(2 θ_{ij}) (∏_K cos + ∏_L cos)) ≤ 𝔼_φ[⟨h_{ij}⟩(φ)]`. -/
theorem qmc_circuit_expected_energy_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j)
    (L_val : ℝ)
    (hL_val : ∀ φ : V → AddCircle (2 * Real.pi),
      L_val ≤ (∏ k ∈ ((G.neighborFinset i).erase j) \ ((G.neighborFinset j).erase i),
          Real.cos (2 * θ s(i, k))) *
        (∏ l ∈ ((G.neighborFinset j).erase i) \ ((G.neighborFinset i).erase j),
          Real.cos (2 * θ s(l, j))) *
        qmcCommonEvenProd
          (((G.neighborFinset i).erase j) ∩ ((G.neighborFinset j).erase i))
          (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
          (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
          (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))) :
    let E := (1 - v i ⬝ᵥ v j) / 2
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    E * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * L_val +
        (1 / Real.pi) * Real.sin (2 * θ s(i, j)) *
          ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j))))) ≤
      ∫ φ, stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) ∂qmcAngleMeasure V := by
  intro E K L
  rw [qmc_circuit_expected_energy_exact G hv θ hadj]
  dsimp only
  have hE0 : 0 ≤ E := by
    have hnorm := (norm_qmcCoupling (hv i) (hv j)).1
    have hnn : 0 ≤ ‖qmcCouplingPlus (v i) (v j)‖ := norm_nonneg _
    dsimp only [E]; linarith
  have hE1 : E ≤ 1 := by
    have hnorm := (norm_qmcCoupling (hv i) (hv j)).2
    have hnn : 0 ≤ ‖qmcCouplingMinus (v i) (v j)‖ := norm_nonneg _
    dsimp only [E]; linarith
  let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
  let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
  let VV (φ : V → AddCircle (2 * Real.pi)) : ℝ :=
    PK * PL * qmcCommonEvenProd (K ∩ L)
      (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
      (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
      (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
  have hint_VV : Integrable VV (qmcAngleMeasure V) := by
    have hmeas_VV : Measurable VV := by
      unfold VV qmcCommonEvenProd
      refine measurable_const.mul (Measurable.div_const ?_ 2)
      refine Measurable.add ?_ ?_
      · refine Finset.measurable_prod (K ∩ L) fun w _ ↦ measurable_const.add
          ((((measurable_qmcEdgeSign v s(i, w)).mul (measurable_qmcEdgeSign v s(w, j))).mul
            measurable_const).mul measurable_const)
      · refine Finset.measurable_prod (K ∩ L) fun w _ ↦ measurable_const.sub
          ((((measurable_qmcEdgeSign v s(i, w)).mul (measurable_qmcEdgeSign v s(w, j))).mul
            measurable_const).mul measurable_const)
    refine Integrable.of_bound hmeas_VV.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hPK1 : |PK| ≤ 1 :=
      abs_prod_le_one (K \ L) _ fun k _ ↦ Real.abs_cos_le_one _
    have hPL1 : |PL| ≤ 1 :=
      abs_prod_le_one (L \ K) _ fun l _ ↦ Real.abs_cos_le_one _
    have hE_b := abs_qmcCommon_combo_edges_le_one (K ∩ L) v θ φ i j (lam := 0) (by norm_num)
    simp only [zero_mul, add_zero] at hE_b
    dsimp only [VV]
    rw [abs_mul, abs_mul]
    have h1 : |PK| * |PL| ≤ 1 := by nlinarith [abs_nonneg PK, abs_nonneg PL]
    nlinarith [abs_nonneg PK, abs_nonneg PL,
      abs_nonneg (qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)))]
  have hVV_int_ge : L_val ≤ ∫ φ, VV φ ∂qmcAngleMeasure V := by
    have h1 := integral_mono (integrable_const L_val) hint_VV hL_val
    simpa using h1
  have hrem_nn : 0 ≤ ∫ φ,
      (1 - VV φ - cosCircle (φ i - φ j +
          ((qmcCouplingMinus (v i) (v j)).arg : AddCircle (2 * Real.pi))) *
        (PK * PL * qmcCommonOddProd (K ∩ L)
          (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
          (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
          (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))))
      ∂qmcAngleMeasure V :=
    integral_nonneg fun φ ↦ qmc_remainder_integrand_nonneg G v θ φ
  dsimp only [E, K, L, VV, PK, PL] at hE0 hE1 hVV_int_ge hrem_nn ⊢
  nlinarith

end AveragedQmc

/-! ### Counterexamples to the literal statement of Lemma `rotation_lemma_QMC` (`main.tex:314`) -/

section QmcCounterexamples

/-- The 3-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
@[expose] def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance instDecidableRelPathGraph3 : DecidableRel pathGraph3.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- **Counterexample 1 to literal equality in Lemma `rotation_lemma_QMC` (`main.tex:314, 765`)**:
on the triangle-free 3-vertex path `0 - 1 - 2` with identical Bloch vectors `v_k = (0, 0, 1)`
(so `E_{01} = 0`), `θ_{01} = 0`, and `θ_{12} = π / 4`, the actual expected energy on edge `(0, 1)`
is `1 / 2`, whereas the literal RHS of `main.tex:314` gives `0` (because `main.tex:765` omitted
the `(1 - E_{ij})` opposite-parity contribution). -/
theorem qmc_rotation_equality_path_counterexample :
    let v : Fin 3 → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
    let θ : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(1, 2) then Real.pi / 4 else 0
    (∀ k, v k ⬝ᵥ v k = 1) ∧
    (∀ e ∈ pathGraph3.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4) ∧
    ∫ φ, stateEnergy (qmcTerm (0 : Fin 3) 1) (qmcCircuitState pathGraph3 v θ φ)
      ∂qmcAngleMeasure (Fin 3) = 1 / 2 ∧
    ((1 - v 0 ⬝ᵥ v 1) / 2) *
      ((1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (∏ k ∈ (pathGraph3.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) *
          (∏ l ∈ (pathGraph3.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))) +
        (1 / Real.pi) * Real.sin (2 * θ s(0, 1)) *
          ((∏ k ∈ (pathGraph3.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) +
           (∏ l ∈ (pathGraph3.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))))) = 0 := by
  intro v θ
  have hv : ∀ k : Fin 3, v k ⬝ᵥ v k = 1 := fun _ ↦ by simp [v, dotProduct, Fin.sum_univ_three]
  have hθ : ∀ e ∈ pathGraph3.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4 := fun e _ ↦ by
    dsimp only [θ]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  have hadj : pathGraph3.Adj 0 1 := by decide
  have hK : (pathGraph3.neighborFinset 0).erase 1 = ∅ := by decide
  have hL : (pathGraph3.neighborFinset 1).erase 0 = {2} := by decide
  have hKL : ((pathGraph3.neighborFinset 0).erase 1) \
      ((pathGraph3.neighborFinset 1).erase 0) = ∅ := by
    rw [hK, hL]; decide
  have hLK : ((pathGraph3.neighborFinset 1).erase 0) \
      ((pathGraph3.neighborFinset 0).erase 1) = {2} := by
    rw [hK, hL]; decide
  have hI : ((pathGraph3.neighborFinset 0).erase 1) ∩
      ((pathGraph3.neighborFinset 1).erase 0) = ∅ := by
    rw [hK, hL]; decide
  have hvv : v 0 ⬝ᵥ v 1 = 1 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hcos_21 : Real.cos (2 * θ s(2, 1)) = 0 := by
    have hs : s((2 : Fin 3), 1) = s(1, 2) := Sym2.eq_swap
    rw [hs]; dsimp only [θ]; simp only [ite_true]
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  refine ⟨hv, hθ, ?_, ?_⟩
  · rw [qmc_circuit_expected_energy_exact pathGraph3 hv θ hadj]
    simp only [hvv, sub_self, zero_div, zero_mul, zero_add, sub_zero, mul_one, hKL, hLK,
      Finset.prod_empty, Finset.prod_singleton, hcos_21, mul_zero]
    rw [integral_const]
    simp
  · simp [hvv]

/-- Circle half-plane sign `1` on `[0, π)` and `-1` on `[-π, 0)`. -/
private noncomputable def circleHalfSign (x : AddCircle (2 * Real.pi)) : ℝ :=
  if 0 ≤ (Complex.ofReal (cosCircle x) + Complex.ofReal (sinCircle x) * I).arg ∧
      (Complex.ofReal (cosCircle x) + Complex.ofReal (sinCircle x) * I).arg < Real.pi
    then 1 else -1

private theorem measurable_circleHalfSign : Measurable circleHalfSign := by
  have hcont : Continuous (fun x : AddCircle (2 * Real.pi) ↦
      (cosCircle x : ℂ) + (sinCircle x : ℂ) * I) :=
    (Complex.continuous_ofReal.comp continuous_cosCircle).add
      ((Complex.continuous_ofReal.comp continuous_sinCircle).mul continuous_const)
  have harg : Measurable (fun x : AddCircle (2 * Real.pi) ↦
      ((cosCircle x : ℂ) + (sinCircle x : ℂ) * I).arg) :=
    Complex.measurable_arg.comp hcont.measurable
  exact measurable_const.ite (harg measurableSet_Ico) measurable_const

private theorem abs_circleHalfSign (x : AddCircle (2 * Real.pi)) : |circleHalfSign x| = 1 := by
  unfold circleHalfSign; split_ifs <;> norm_num

private theorem circleHalfSign_add_pi (x : AddCircle (2 * Real.pi)) :
    circleHalfSign (x + (Real.pi : AddCircle (2 * Real.pi))) = -circleHalfSign x := by
  unfold circleHalfSign
  rw [cosCircle_add_pi, sinCircle_add_pi]
  have hneg : (↑(-cosCircle x) + ↑(-sinCircle x) * I : ℂ) =
      -(↑(cosCircle x) + ↑(sinCircle x) * I) := by push_cast; ring
  rw [hneg]
  set z : ℂ := (cosCircle x : ℂ) + (sinCircle x : ℂ) * I
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
    have hsq := cosCircle_sq_add_sinCircle_sq x
    nlinarith
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · have h1 : z.arg < 0 := Complex.arg_neg_iff.mpr him_neg
    have h2 : 0 < (-z).im := by simp; linarith
    have h3 : 0 ≤ (-z).arg := Complex.arg_nonneg_iff.mpr (le_of_lt h2)
    have h4 : (-z).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt h2))
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h3, h4⟩ h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr h1))]
    ring
  · have hre_ne : z.re ≠ 0 := fun h ↦ hz_ne (Complex.ext h him_zero)
    rcases lt_or_gt_of_ne hre_ne with hre_neg | hre_pos
    · have h1 : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him_zero⟩
      have h2 : (-z).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [him_zero]⟩
      rw [h1, h2]
      simp [Real.pi_pos]
    · have h1 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hre_pos, him_zero⟩
      have h2 : (-z).arg = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨by simp; linarith, by simp [him_zero]⟩
      rw [h1, h2]
      simp [Real.pi_pos]
  · have h1 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr (le_of_lt him_pos)
    have h2 : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt him_pos))
    have h3 : (-z).im < 0 := by simp; linarith
    have h4 : (-z).arg < 0 := Complex.arg_neg_iff.mpr h3
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr h4)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h)]

private theorem integral_diamond_sgn_prod_lt_zero :
    ∫ φ : Fin 4 → AddCircle (2 * Real.pi),
      -((circleHalfSign (φ 0 + φ 2) * circleHalfSign (φ 2 + φ 1)) *
        (circleHalfSign (φ 0 + φ 3) * circleHalfSign (φ 3 + φ 1)))
      ∂qmcAngleMeasure (Fin 4) < 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let μ0 : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let p : Fin 4 → Prop := fun k ↦ k = 0 ∨ k = 1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 ↦ AddCircle (2 * Real.pi)) p
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd (μ := fun _ : Fin 4 ↦ μ0) p
  let F : (Subtype p → AddCircle (2 * Real.pi)) ×
      ({k // ¬ p k} → AddCircle (2 * Real.pi)) → ℝ :=
    fun q ↦ -((circleHalfSign (q.1 ⟨0, Or.inl rfl⟩ + q.2 ⟨2, by decide⟩) *
        circleHalfSign (q.2 ⟨2, by decide⟩ + q.1 ⟨1, Or.inr rfl⟩)) *
      (circleHalfSign (q.1 ⟨0, Or.inl rfl⟩ + q.2 ⟨3, by decide⟩) *
        circleHalfSign (q.2 ⟨3, by decide⟩ + q.1 ⟨1, Or.inr rfl⟩)))
  have hF_meas : Measurable F := by
    unfold F
    have m0 : Measurable (fun q : (Subtype p → AddCircle (2 * Real.pi)) ×
        ({k // ¬ p k} → AddCircle (2 * Real.pi)) ↦ q.1 ⟨0, Or.inl rfl⟩) :=
      (measurable_pi_apply (⟨0, Or.inl rfl⟩ : Subtype p)).comp measurable_fst
    have m1 : Measurable (fun q : (Subtype p → AddCircle (2 * Real.pi)) ×
        ({k // ¬ p k} → AddCircle (2 * Real.pi)) ↦ q.1 ⟨1, Or.inr rfl⟩) :=
      (measurable_pi_apply (⟨1, Or.inr rfl⟩ : Subtype p)).comp measurable_fst
    have m2 : Measurable (fun q : (Subtype p → AddCircle (2 * Real.pi)) ×
        ({k // ¬ p k} → AddCircle (2 * Real.pi)) ↦ q.2 ⟨2, by decide⟩) :=
      (measurable_pi_apply (⟨2, by decide⟩ : {k // ¬ p k})).comp measurable_snd
    have m3 : Measurable (fun q : (Subtype p → AddCircle (2 * Real.pi)) ×
        ({k // ¬ p k} → AddCircle (2 * Real.pi)) ↦ q.2 ⟨3, by decide⟩) :=
      (measurable_pi_apply (⟨3, by decide⟩ : {k // ¬ p k})).comp measurable_snd
    exact (((measurable_circleHalfSign.comp (m0.add m2)).mul
        (measurable_circleHalfSign.comp (m2.add m1))).mul
      ((measurable_circleHalfSign.comp (m0.add m3)).mul
        (measurable_circleHalfSign.comp (m3.add m1)))).neg
  have hF_int : Integrable F ((Measure.pi fun _ : Subtype p ↦ μ0).prod
      (Measure.pi fun _ : {k // ¬ p k} ↦ μ0)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      simp only [F, Real.norm_eq_abs, abs_neg, abs_mul, abs_circleHalfSign, mul_one, le_refl])
  have hsplit : ∫ φ, -((circleHalfSign (φ 0 + φ 2) * circleHalfSign (φ 2 + φ 1)) *
        (circleHalfSign (φ 0 + φ 3) * circleHalfSign (φ 3 + φ 1))) ∂qmcAngleMeasure (Fin 4) =
      ∫ x, ∫ y, F (x, y) ∂(Measure.pi fun _ : {k // ¬ p k} ↦ μ0)
        ∂(Measure.pi fun _ : Subtype p ↦ μ0) := by
    rw [qmcAngleMeasure_eq_pi]
    change ∫ φ, F (e φ) ∂(Measure.pi fun _ : Fin 4 ↦ μ0) = _
    rw [hmp.integral_comp e.measurableEmbedding F]
    have hprod := MeasureTheory.integral_prod F hF_int
    convert hprod
  let g (a b : AddCircle (2 * Real.pi)) : ℝ :=
    ∫ u : AddCircle (2 * Real.pi), circleHalfSign (a + u) * circleHalfSign (u + b) ∂μ0
  have hinner (x : Subtype p → AddCircle (2 * Real.pi)) :
      ∫ y, F (x, y) ∂(Measure.pi fun _ : {k // ¬ p k} ↦ μ0) =
        -(g (x ⟨0, Or.inl rfl⟩) (x ⟨1, Or.inr rfl⟩)) ^ 2 := by
    let p2 : {k // ¬ p k} → Prop := fun k ↦ k.1 = 2
    let e2 := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : {k // ¬ p k} ↦ AddCircle (2 * Real.pi)) p2
    have hmp2 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : {k // ¬ p k} ↦ μ0) p2
    let f2 (u : AddCircle (2 * Real.pi)) : ℝ :=
      circleHalfSign (x ⟨0, Or.inl rfl⟩ + u) * circleHalfSign (u + x ⟨1, Or.inr rfl⟩)
    let μ2A : Measure (Subtype p2 → AddCircle (2 * Real.pi)) := Measure.pi fun _ ↦ μ0
    let μ2B : Measure ({k : {k // ¬ p k} // ¬ p2 k} → AddCircle (2 * Real.pi)) :=
      Measure.pi fun _ ↦ μ0
    let G2 : (Subtype p2 → AddCircle (2 * Real.pi)) ×
        ({k : {k // ¬ p k} // ¬ p2 k} → AddCircle (2 * Real.pi)) → ℝ :=
      fun q ↦ -(f2 (q.1 ⟨⟨2, by decide⟩, rfl⟩) * f2 (q.2 ⟨⟨3, by decide⟩, by decide⟩))
    have hG2_eq : ∀ y, F (x, y) = G2 (e2 y) := fun _ ↦ rfl
    simp_rw [hG2_eq]
    rw [hmp2.integral_comp e2.measurableEmbedding G2]
    have hG2_neg : ∫ q, G2 q ∂(μ2A.prod μ2B) =
        -(∫ q, f2 (q.1 ⟨⟨2, by decide⟩, rfl⟩) * f2 (q.2 ⟨⟨3, by decide⟩, by decide⟩)
          ∂(μ2A.prod μ2B)) := integral_neg _
    have hprod_mul : ∫ q, f2 (q.1 ⟨⟨2, by decide⟩, rfl⟩) * f2 (q.2 ⟨⟨3, by decide⟩, by decide⟩)
          ∂(μ2A.prod μ2B) =
        (∫ z, f2 (z ⟨⟨2, by decide⟩, rfl⟩) ∂μ2A) *
        (∫ z, f2 (z ⟨⟨3, by decide⟩, by decide⟩) ∂μ2B) :=
      MeasureTheory.integral_prod_mul
        (fun z : Subtype p2 → AddCircle (2 * Real.pi) ↦ f2 (z ⟨⟨2, by decide⟩, rfl⟩))
        (fun z : {k : {k // ¬ p k} // ¬ p2 k} → AddCircle (2 * Real.pi) ↦
          f2 (z ⟨⟨3, by decide⟩, by decide⟩))
    have hm2 : ∫ z, f2 (z ⟨⟨2, by decide⟩, rfl⟩) ∂μ2A =
        g (x ⟨0, Or.inl rfl⟩) (x ⟨1, Or.inr rfl⟩) := by
      let instU2 : Unique (Subtype p2) :=
        { default := ⟨⟨2, by decide⟩, rfl⟩
          uniq := fun ⟨⟨k, hk1⟩, hk2⟩ ↦ by fin_cases k <;> simp [p, p2] at hk1 hk2 ⊢ }
      let u2 := @MeasurableEquiv.piUnique (Subtype p2)
        (fun _ ↦ AddCircle (2 * Real.pi)) _ instU2
      have hmpu : MeasurePreserving u2 μ2A μ0 :=
        ⟨u2.measurable, by simp [u2, μ2A, MeasurableEquiv.piUnique, Measure.pi_map_eval]⟩
      exact hmpu.integral_comp u2.measurableEmbedding f2
    have hm3 : ∫ z, f2 (z ⟨⟨3, by decide⟩, by decide⟩) ∂μ2B =
        g (x ⟨0, Or.inl rfl⟩) (x ⟨1, Or.inr rfl⟩) := by
      let instU3 : Unique {k : {k // ¬ p k} // ¬ p2 k} :=
        { default := ⟨⟨3, by decide⟩, by decide⟩
          uniq := fun ⟨⟨k, hk1⟩, hk2⟩ ↦ by fin_cases k <;> simp [p, p2] at hk1 hk2 ⊢ }
      let u3 := @MeasurableEquiv.piUnique {k : {k // ¬ p k} // ¬ p2 k}
        (fun _ ↦ AddCircle (2 * Real.pi)) _ instU3
      have hmpu : MeasurePreserving u3 μ2B μ0 :=
        ⟨u3.measurable, by simp [u3, μ2B, MeasurableEquiv.piUnique, Measure.pi_map_eval]⟩
      exact hmpu.integral_comp u3.measurableEmbedding f2
    have hcongr : ∫ q, G2 q ∂((Measure.pi fun _ ↦ μ0).prod (Measure.pi fun _ ↦ μ0)) =
        ∫ q, G2 q ∂(μ2A.prod μ2B) := by convert rfl
    rw [hcongr, hG2_neg, hprod_mul, hm2, hm3, sq]
  have hg_shift (a b : AddCircle (2 * Real.pi)) : g a b = g 0 (b - a) := by
    dsimp only [g]
    have hsh := (measurePreserving_add_right μ0 (-a)).integral_comp
      (MeasurableEquiv.addRight (-a)).measurableEmbedding
      (fun u ↦ circleHalfSign (a + u) * circleHalfSign (u + b))
    rw [← hsh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have h1 : a + (u + -a) = 0 + u := by abel
    have h2 : u + -a + b = u + (b - a) := by abel
    rw [h1, h2]
  have hg_ge_half (r : ℝ) (hr0 : 0 < r) (hr1 : r < Real.pi / 4) :
      (1 / 2 : ℝ) ≤ g 0 (r : AddCircle (2 * Real.pi)) := by
    dsimp only [g, μ0]
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.integral_preimage (T := 2 * Real.pi) (t := 0), zero_add]
    let A : Set ℝ := Set.Ioo 0 (Real.pi - r) ∪ Set.Ioo Real.pi (2 * Real.pi - r)
    have hA_sub : A ⊆ Set.Ioc 0 (2 * Real.pi) := by
      intro t ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hA_meas : MeasurableSet A := measurableSet_Ioo.union measurableSet_Ioo
    have hprod_ge (t : ℝ) :
        (if t ∈ A then (1 : ℝ) else -1) ≤
          circleHalfSign (0 + (t : AddCircle (2 * Real.pi))) *
            circleHalfSign ((t : AddCircle (2 * Real.pi)) + (r : AddCircle (2 * Real.pi))) := by
      split_ifs with ht
      · have hsame : circleHalfSign (t : AddCircle (2 * Real.pi)) =
            circleHalfSign ((t + r : ℝ) : AddCircle (2 * Real.pi)) := by
          have hsgn_pos (s : ℝ) (hs1 : 0 < s) (hs2 : s < Real.pi) :
              circleHalfSign (s : AddCircle (2 * Real.pi)) = 1 := by
            unfold circleHalfSign
            rw [cosCircle_coe, sinCircle_coe]
            have him : 0 < ((Real.cos s : ℂ) + (Real.sin s : ℂ) * I).im := by
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
              exact Real.sin_pos_of_pos_of_lt_pi hs1 hs2
            have hp := Complex.arg_nonneg_iff.mpr (le_of_lt him)
            have hlt := Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt him))
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp, hlt⟩ h)]
          have hsgn_neg (s : ℝ) (hs1 : Real.pi < s) (hs2 : s < 2 * Real.pi) :
              circleHalfSign (s : AddCircle (2 * Real.pi)) = -1 := by
            unfold circleHalfSign
            rw [cosCircle_coe, sinCircle_coe]
            have hsin : Real.sin s < 0 := by
              have h1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < s - Real.pi by linarith)
                (show s - Real.pi < Real.pi by linarith)
              rw [Real.sin_sub_pi] at h1; linarith
            have him : ((Real.cos s : ℂ) + (Real.sin s : ℂ) * I).im < 0 := by
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
              exact hsin
            have hn := Complex.arg_neg_iff.mpr him
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hn))]
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hsgn_pos t h1 (by linarith), hsgn_pos (t + r) (by linarith) (by linarith)]
          · rw [hsgn_neg t h1 (by linarith), hsgn_neg (t + r) (by linarith) (by linarith)]
        rw [zero_add, ← QuotientAddGroup.mk_add, ← hsame]
        rcases eq_or_eq_neg_of_abs_eq (abs_circleHalfSign (t : AddCircle (2 * Real.pi))) with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      · have h1 := abs_circleHalfSign (0 + (t : AddCircle (2 * Real.pi)))
        have h2 := abs_circleHalfSign
          ((t : AddCircle (2 * Real.pi)) + (r : AddCircle (2 * Real.pi)))
        rcases eq_or_eq_neg_of_abs_eq h1 with h1' | h1' <;>
        rcases eq_or_eq_neg_of_abs_eq h2 with h2' | h2' <;>
        rw [h1', h2'] <;> norm_num
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ if t ∈ A then (1 : ℝ) else -1)
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      Integrable.of_bound (measurable_const.ite hA_meas measurable_const).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> norm_num)
    have hint_rhs : IntegrableOn (fun t : ℝ ↦
        circleHalfSign (0 + (t : AddCircle (2 * Real.pi))) *
          circleHalfSign ((t : AddCircle (2 * Real.pi)) + (r : AddCircle (2 * Real.pi))))
        (Set.Ioc 0 (2 * Real.pi)) volume := by
      have hq : Continuous (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) :=
        continuous_quotient_mk'
      have hm : Measurable (fun t : ℝ ↦
          circleHalfSign (0 + (t : AddCircle (2 * Real.pi))) *
            circleHalfSign ((t : AddCircle (2 * Real.pi)) + (r : AddCircle (2 * Real.pi)))) :=
        (measurable_circleHalfSign.comp (measurable_const.add hq.measurable)).mul
          (measurable_circleHalfSign.comp (hq.measurable.add measurable_const))
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_circleHalfSign, abs_circleHalfSign, mul_one])
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc (fun t _ ↦ hprod_ge t)
    have hlhs_val : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (if t ∈ A then (1 : ℝ) else -1) =
        2 * Real.pi - 4 * r := by
      have hrewrite_ind : (fun t : ℝ ↦ if t ∈ A then (1 : ℝ) else -1) =
          fun t ↦ A.indicator (fun _ ↦ (2 : ℝ)) t - 1 := by
        funext t; by_cases h : t ∈ A <;> simp [h]; norm_num
      have hIoc_fin : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := measure_Ioc_lt_top
      rw [hrewrite_ind, integral_sub
        (IntegrableOn.indicator (integrableOn_const (hs := hIoc_fin.ne)) hA_meas)
        (integrableOn_const (hs := hIoc_fin.ne)),
        setIntegral_indicator hA_meas, Set.inter_eq_right.mpr hA_sub,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
      have hdisj : Disjoint (Set.Ioo 0 (Real.pi - r)) (Set.Ioo Real.pi (2 * Real.pi - r)) :=
        Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
      have hvolA : volume.real A = 2 * Real.pi - 2 * r := by
        dsimp only [A]
        rw [measureReal_union hdisj measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
          Real.volume_real_Ioo, Real.volume_real_Ioo,
          max_eq_left (by linarith [Real.pi_pos]), max_eq_left (by linarith [Real.pi_pos])]
        ring
      have hvolI : volume.real (Set.Ioc (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
        rw [Real.volume_real_Ioc, max_eq_left (by linarith [Real.pi_pos])]
        ring
      rw [hvolA, hvolI]
      ring
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi - 4 * r) ≥ 1 / 2 := by
      rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ h2pi_pos]
      linarith
    have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi - 4 * r) ≤
        (2 * Real.pi)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          circleHalfSign (0 + (t : AddCircle (2 * Real.pi))) *
            circleHalfSign ((t : AddCircle (2 * Real.pi)) + (r : AddCircle (2 * Real.pi))) := by
      rw [← hlhs_val]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  rw [hsplit]
  simp_rw [hinner]
  have hpt : ∀ x : Subtype p → AddCircle (2 * Real.pi),
      -(g (x ⟨0, Or.inl rfl⟩) (x ⟨1, Or.inr rfl⟩)) ^ 2 =
        -(g 0 (x ⟨1, Or.inr rfl⟩ - x ⟨0, Or.inl rfl⟩)) ^ 2 := fun x ↦ by
    rw [hg_shift]
  simp_rw [hpt]
  let p0 : Subtype p → Prop := fun k ↦ k.1 = 0
  let e0 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Subtype p ↦ AddCircle (2 * Real.pi)) p0
  have hmp0 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (μ := fun _ : Subtype p ↦ μ0) p0
  let μ0A : Measure (Subtype p0 → AddCircle (2 * Real.pi)) := Measure.pi fun _ ↦ μ0
  let μ0B : Measure ({k : Subtype p // ¬ p0 k} → AddCircle (2 * Real.pi)) := Measure.pi fun _ ↦ μ0
  let H0 : (Subtype p0 → AddCircle (2 * Real.pi)) ×
      ({k : Subtype p // ¬ p0 k} → AddCircle (2 * Real.pi)) → ℝ :=
    fun q ↦ -(g 0 (q.2 ⟨⟨1, Or.inr rfl⟩, by decide⟩ - q.1 ⟨⟨0, Or.inl rfl⟩, rfl⟩)) ^ 2
  have hmeas_g0 : Measurable (fun t : AddCircle (2 * Real.pi) ↦ g 0 t) := by
    have hm : Measurable (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        circleHalfSign (0 + q.2) * circleHalfSign (q.2 + q.1)) :=
      (measurable_circleHalfSign.comp (measurable_const.add measurable_snd)).mul
        (measurable_circleHalfSign.comp (measurable_snd.add measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hg0_bound (t : AddCircle (2 * Real.pi)) : |g 0 t| ≤ 1 := by
    calc
      |g 0 t| ≤ ∫ u, |circleHalfSign (0 + u) * circleHalfSign (u + t)| ∂μ0 :=
        abs_integral_le_integral_abs
      _ = ∫ _u, (1 : ℝ) ∂μ0 := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [abs_mul, abs_circleHalfSign, abs_circleHalfSign, mul_one]
      _ = 1 := by simp [μ0]
  have hH0_int : Integrable H0 (μ0A.prod μ0B) := by
    have hm : Measurable H0 :=
      ((hmeas_g0.comp (((measurable_pi_apply
          (⟨⟨1, Or.inr rfl⟩, by decide⟩ : {k : Subtype p // ¬ p0 k})).comp measurable_snd).sub
        ((measurable_pi_apply (⟨⟨0, Or.inl rfl⟩, rfl⟩ : Subtype p0)).comp
          measurable_fst))).pow_const 2).neg
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [H0, Real.norm_eq_abs, abs_neg, abs_pow]
    have h1 := hg0_bound (q.2 ⟨⟨1, Or.inr rfl⟩, by decide⟩ - q.1 ⟨⟨0, Or.inl rfl⟩, rfl⟩)
    nlinarith [abs_nonneg (g 0 (q.2 ⟨⟨1, Or.inr rfl⟩, by decide⟩ - q.1 ⟨⟨0, Or.inl rfl⟩, rfl⟩))]
  have hstep1 : ∫ x, -(g 0 (x ⟨1, Or.inr rfl⟩ - x ⟨0, Or.inl rfl⟩)) ^ 2
      ∂(Measure.pi fun _ : Subtype p ↦ μ0) =
      ∫ t, -(g 0 t) ^ 2 ∂μ0 := by
    change ∫ x, H0 (e0 x) ∂(Measure.pi fun _ : Subtype p ↦ μ0) = _
    rw [hmp0.integral_comp e0.measurableEmbedding H0]
    trans (∫ a, ∫ b, H0 (a, b) ∂μ0B ∂μ0A)
    · convert MeasureTheory.integral_prod H0 hH0_int
    have hinner0 (a : Subtype p0 → AddCircle (2 * Real.pi)) :
        ∫ b, H0 (a, b) ∂μ0B = ∫ t, -(g 0 t) ^ 2 ∂μ0 := by
      let instU : Unique {k : Subtype p // ¬ p0 k} :=
        { default := ⟨⟨1, Or.inr rfl⟩, by decide⟩
          uniq := fun ⟨⟨k, hk1⟩, hk2⟩ ↦ by fin_cases k <;> simp [p, p0] at hk1 hk2 ⊢ }
      let u1 := @MeasurableEquiv.piUnique {k : Subtype p // ¬ p0 k}
        (fun _ ↦ AddCircle (2 * Real.pi)) _ instU
      have hmpu : MeasurePreserving u1 μ0B μ0 :=
        ⟨u1.measurable, by simp [u1, μ0B, MeasurableEquiv.piUnique, Measure.pi_map_eval]⟩
      have hpt1 : ∀ b, H0 (a, b) = -(g 0 (u1 b + (-a ⟨⟨0, Or.inl rfl⟩, rfl⟩))) ^ 2 := fun b ↦ by
        simp only [H0, u1, MeasurableEquiv.piUnique, sub_eq_add_neg]; rfl
      simp_rw [hpt1]
      rw [hmpu.integral_comp u1.measurableEmbedding
        (fun t ↦ -(g 0 (t + (-a ⟨⟨0, Or.inl rfl⟩, rfl⟩))) ^ 2)]
      exact (measurePreserving_add_right μ0 (-a ⟨⟨0, Or.inl rfl⟩, rfl⟩)).integral_comp
        (MeasurableEquiv.addRight (-a ⟨⟨0, Or.inl rfl⟩, rfl⟩)).measurableEmbedding
        (fun t ↦ -(g 0 t) ^ 2)
    simp_rw [hinner0]
    simp [μ0A]
  rw [hstep1]
  dsimp only [μ0]
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.integral_preimage (T := 2 * Real.pi) (t := 0), zero_add]
  have hupper : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      -(g 0 (t : AddCircle (2 * Real.pi))) ^ 2 ≤
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (if t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) then (-(1 / 4 : ℝ)) else 0) := by
    have hq : Continuous (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) := continuous_quotient_mk'
    have hintL : IntegrableOn (fun t : ℝ ↦ -(g 0 (t : AddCircle (2 * Real.pi))) ^ 2)
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      Integrable.of_bound (((hmeas_g0.comp hq.measurable).pow_const 2).neg).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_neg, abs_pow]
          have h1 := hg0_bound (t : AddCircle (2 * Real.pi))
          nlinarith [abs_nonneg (g 0 (t : AddCircle (2 * Real.pi)))])
    have hintR : IntegrableOn
        (fun t : ℝ ↦ if t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) then (-(1 / 4 : ℝ)) else 0)
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      Integrable.of_bound
        (measurable_const.ite measurableSet_Ioo measurable_const).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> norm_num)
    refine setIntegral_mono_on hintL hintR measurableSet_Ioc fun t _ ↦ ?_
    split_ifs with ht
    · have hge := hg_ge_half t ht.1 ht.2
      nlinarith
    · nlinarith [sq_nonneg (g 0 (t : AddCircle (2 * Real.pi)))]
  have hvalR : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      (if t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) then (-(1 / 4 : ℝ)) else 0) = -(Real.pi / 16) := by
    have hind : (fun t : ℝ ↦ if t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) then (-(1 / 4 : ℝ)) else 0) =
        (Set.Ioo (0 : ℝ) (Real.pi / 4)).indicator (fun _ ↦ -(1 / 4 : ℝ)) := by
      funext t; by_cases h : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) <;> simp [h]
    have hsubR : Set.Ioo (0 : ℝ) (Real.pi / 4) ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
      fun t ht ↦ ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    rw [hind, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsubR,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
      max_eq_left (by linarith [Real.pi_pos])]
    ring
  have hneg_val : (2 * Real.pi)⁻¹ * (-(Real.pi / 16)) < 0 := by
    have hpi := Real.pi_pos
    have : (2 * Real.pi)⁻¹ * (-(Real.pi / 16)) = -(1 / 32 : ℝ) := by
      field_simp [ne_of_gt hpi]
      ring
    linarith
  have hmul_le : (2 * Real.pi)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      -(g 0 (t : AddCircle (2 * Real.pi))) ^ 2 ≤ (2 * Real.pi)⁻¹ * (-(Real.pi / 16)) := by
    rw [← hvalR]
    exact mul_le_mul_of_nonneg_left hupper (by positivity)
  linarith

/-- **Counterexample 2 to the `≥` inequality of Lemma `rotation_lemma_QMC` (`main.tex:314`)
for unconstrained angles `θ_e ∈ [0, π/4]` when `|K ∩ L| ≥ 2`**:
on `diamondGraph` (`Fin 4`, `K = L = {2, 3}`) with `v_0 = (0,0,1)`, `v_1 = (0,0,-1)`,
`v_2 = (1,0,0)`, `v_3 = (0,1,0)`, `θ_{01} = 0`, and `θ_e = π/4` on the remaining 4 edges,
every angle lies in `[0, π/4]` and the paper's RHS equals `1 / 2`, yet the actual expected energy
on edge `(0, 1)` is strictly less than `1 / 2` (in fact `1 / 3 < 1 / 2`). -/
theorem qmc_rotation_inequality_common_neighbors_counterexample :
    let v : Fin 4 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0]]
    let θ : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 1) then 0 else Real.pi / 4
    (∀ k, v k ⬝ᵥ v k = 1) ∧
    (∀ e ∈ diamondGraph.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4) ∧
    ∫ φ, stateEnergy (qmcTerm (0 : Fin 4) 1) (qmcCircuitState diamondGraph v θ φ)
      ∂qmcAngleMeasure (Fin 4) <
    ((1 - v 0 ⬝ᵥ v 1) / 2) *
      ((1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (∏ k ∈ (diamondGraph.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) *
          (∏ l ∈ (diamondGraph.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))) +
        (1 / Real.pi) * Real.sin (2 * θ s(0, 1)) *
          ((∏ k ∈ (diamondGraph.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) +
           (∏ l ∈ (diamondGraph.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))))) := by
  intro v θ
  have hv : ∀ k : Fin 4, v k ⬝ᵥ v k = 1 := fun k ↦ by
    fin_cases k <;> simp [v, dotProduct, Fin.sum_univ_three]
  have hθ : ∀ e ∈ diamondGraph.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4 := fun e _ ↦ by
    dsimp only [θ]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  have hadj : diamondGraph.Adj 0 1 := by decide
  have hK : (diamondGraph.neighborFinset 0).erase 1 = {2, 3} := by decide
  have hL : (diamondGraph.neighborFinset 1).erase 0 = {2, 3} := by decide
  have hKL : ((diamondGraph.neighborFinset 0).erase 1) \
      ((diamondGraph.neighborFinset 1).erase 0) = ∅ := by decide
  have hLK : ((diamondGraph.neighborFinset 1).erase 0) \
      ((diamondGraph.neighborFinset 0).erase 1) = ∅ := by decide
  have hI : ((diamondGraph.neighborFinset 0).erase 1) ∩
      ((diamondGraph.neighborFinset 1).erase 0) = {2, 3} := by decide
  have hvv : v 0 ⬝ᵥ v 1 = -1 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hθ01 : θ s(0, 1) = 0 := by simp [θ]
  have hθ02 : θ s(0, 2) = Real.pi / 4 := by
    dsimp only [θ]; rw [ite_eq_right_iff.mpr (by decide)]
  have hθ03 : θ s(0, 3) = Real.pi / 4 := by
    dsimp only [θ]; rw [ite_eq_right_iff.mpr (by decide)]
  have hθ21 : θ s(2, 1) = Real.pi / 4 := by
    dsimp only [θ]; rw [ite_eq_right_iff.mpr (by decide)]
  have hθ31 : θ s(3, 1) = Real.pi / 4 := by
    dsimp only [θ]; rw [ite_eq_right_iff.mpr (by decide)]
  have hcos_half : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin_half : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  refine ⟨hv, hθ, ?_⟩
  have hRHS : ((1 - v 0 ⬝ᵥ v 1) / 2) *
      ((1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (∏ k ∈ (diamondGraph.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) *
          (∏ l ∈ (diamondGraph.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))) +
        (1 / Real.pi) * Real.sin (2 * θ s(0, 1)) *
          ((∏ k ∈ (diamondGraph.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) +
           (∏ l ∈ (diamondGraph.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))))) = 1 / 2 := by
    rw [hvv, hK, hL, hθ01]
    simp [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide), hθ02, hθ03, hθ21, hθ31, hcos_half]
  rw [hRHS, qmc_circuit_expected_energy_exact diamondGraph hv θ hadj]
  have hE1 : (1 - v 0 ⬝ᵥ v 1) / 2 = 1 := by rw [hvv]; norm_num
  have hLHS_simp :
      ((1 - v 0 ⬝ᵥ v 1) / 2) *
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
          (∫ φ, (∏ k ∈ ((diamondGraph.neighborFinset 0).erase 1) \
              ((diamondGraph.neighborFinset 1).erase 0), Real.cos (2 * θ s(0, k))) *
            (∏ l ∈ ((diamondGraph.neighborFinset 1).erase 0) \
              ((diamondGraph.neighborFinset 0).erase 1), Real.cos (2 * θ s(l, 1))) *
            qmcCommonEvenProd
              (((diamondGraph.neighborFinset 0).erase 1) ∩
                ((diamondGraph.neighborFinset 1).erase 0))
              (fun w ↦ Real.cos (2 * θ s(0, w))) (fun w ↦ Real.cos (2 * θ s(w, 1)))
              (fun w ↦ Real.sin (2 * θ s(0, w))) (fun w ↦ Real.sin (2 * θ s(w, 1)))
              (fun w ↦ qmcEdgeSign v φ s(0, w) * qmcEdgeSign v φ s(w, 1))
            ∂qmcAngleMeasure (Fin 4)) +
          (1 / Real.pi) * Real.sin (2 * θ s(0, 1)) *
            ((∏ k ∈ (diamondGraph.neighborFinset 0).erase 1, Real.cos (2 * θ s(0, k))) +
             (∏ l ∈ (diamondGraph.neighborFinset 1).erase 0, Real.cos (2 * θ s(l, 1))))) +
        (1 / 2 : ℝ) * (1 - (1 - v 0 ⬝ᵥ v 1) / 2) *
          ∫ φ, (1 - (∏ k ∈ ((diamondGraph.neighborFinset 0).erase 1) \
              ((diamondGraph.neighborFinset 1).erase 0), Real.cos (2 * θ s(0, k))) *
            (∏ l ∈ ((diamondGraph.neighborFinset 1).erase 0) \
              ((diamondGraph.neighborFinset 0).erase 1), Real.cos (2 * θ s(l, 1))) *
            qmcCommonEvenProd
              (((diamondGraph.neighborFinset 0).erase 1) ∩
                ((diamondGraph.neighborFinset 1).erase 0))
              (fun w ↦ Real.cos (2 * θ s(0, w))) (fun w ↦ Real.cos (2 * θ s(w, 1)))
              (fun w ↦ Real.sin (2 * θ s(0, w))) (fun w ↦ Real.sin (2 * θ s(w, 1)))
              (fun w ↦ qmcEdgeSign v φ s(0, w) * qmcEdgeSign v φ s(w, 1)) -
            cosCircle (φ 0 - φ 1 + ((qmcCouplingMinus (v 0) (v 1)).arg : AddCircle (2 * Real.pi))) *
              ((∏ k ∈ ((diamondGraph.neighborFinset 0).erase 1) \
                ((diamondGraph.neighborFinset 1).erase 0), Real.cos (2 * θ s(0, k))) *
              (∏ l ∈ ((diamondGraph.neighborFinset 1).erase 0) \
                ((diamondGraph.neighborFinset 0).erase 1), Real.cos (2 * θ s(l, 1))) *
              qmcCommonOddProd
                (((diamondGraph.neighborFinset 0).erase 1) ∩
                  ((diamondGraph.neighborFinset 1).erase 0))
                (fun w ↦ Real.cos (2 * θ s(0, w))) (fun w ↦ Real.cos (2 * θ s(w, 1)))
                (fun w ↦ Real.sin (2 * θ s(0, w))) (fun w ↦ Real.sin (2 * θ s(w, 1)))
                (fun w ↦ qmcEdgeSign v φ s(0, w) * qmcEdgeSign v φ s(w, 1))))
          ∂qmcAngleMeasure (Fin 4) =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        ∫ φ, (qmcEdgeSign v φ s(0, 2) * qmcEdgeSign v φ s(2, 1)) *
          (qmcEdgeSign v φ s(0, 3) * qmcEdgeSign v φ s(3, 1)) ∂qmcAngleMeasure (Fin 4) := by
    rw [hE1, hKL, hLK, hI, hθ01]
    simp only [sub_self, mul_zero, zero_mul, add_zero, one_mul, Real.sin_zero,
      Finset.prod_empty, qmcCommonEvenProd, Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide),
      hθ02, hθ03, hθ21, hθ31, hcos_half, hsin_half]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    ring
  rw [hLHS_simp]
  have hb1_0 : blochBasis1 (v 0) = ![0, -1, 0] := by
    rw [blochBasis1_of_abs_le (by simp [v])]; simp [v]
  have hb2_0 : blochBasis2 (v 0) = ![1, 0, 0] := by
    rw [blochBasis2_eq_cross3, hb1_0, cross3_eq]; ext a; fin_cases a <;> simp [v]
  have hb1_1 : blochBasis1 (v 1) = ![0, 1, 0] := by
    rw [blochBasis1_of_abs_le (by simp [v])]; simp [v]
  have hb2_1 : blochBasis2 (v 1) = ![1, 0, 0] := by
    rw [blochBasis2_eq_cross3, hb1_1, cross3_eq]; ext a; fin_cases a <;> simp [v]
  have hb1_2 : blochBasis1 (v 2) = ![0, 1, 0] := by
    rw [blochBasis1_of_abs_gt (by norm_num [v])]; norm_num [v]
  have hb2_2 : blochBasis2 (v 2) = ![0, 0, 1] := by
    rw [blochBasis2_eq_cross3, hb1_2, cross3_eq]; ext a; fin_cases a <;> simp [v]
  have hb1_3 : blochBasis1 (v 3) = ![0, 0, 1] := by
    rw [blochBasis1_of_abs_le (by simp [v])]; simp [v]
  have hb2_3 : blochBasis2 (v 3) = ![1, 0, 0] := by
    rw [blochBasis2_eq_cross3, hb1_3, cross3_eq]; ext a; fin_cases a <;> simp [v]
  have hzp02 : qmcCouplingPlus (v 0) (v 2) = -1 := by
    apply Complex.ext
    · rw [qmcCouplingPlus_re, hb1_0, hb2_0, hb1_2, hb2_2]; simp [dotProduct, Fin.sum_univ_three]
    · rw [qmcCouplingPlus_im, hb1_0, hb2_0, hb1_2, hb2_2]; simp [dotProduct, Fin.sum_univ_three]
  have hzp21 : qmcCouplingPlus (v 2) (v 1) = 1 := by
    apply Complex.ext
    · rw [qmcCouplingPlus_re, hb1_2, hb2_2, hb1_1, hb2_1]; simp [dotProduct, Fin.sum_univ_three]
    · rw [qmcCouplingPlus_im, hb1_2, hb2_2, hb1_1, hb2_1]; simp [dotProduct, Fin.sum_univ_three]
  have hzp03 : qmcCouplingPlus (v 0) (v 3) = -1 := by
    apply Complex.ext
    · rw [qmcCouplingPlus_re, hb1_0, hb2_0, hb1_3, hb2_3]; simp [dotProduct, Fin.sum_univ_three]
    · rw [qmcCouplingPlus_im, hb1_0, hb2_0, hb1_3, hb2_3]; simp [dotProduct, Fin.sum_univ_three]
  have hzp31 : qmcCouplingPlus (v 3) (v 1) = -1 := by
    apply Complex.ext
    · rw [qmcCouplingPlus_re, hb1_3, hb2_3, hb1_1, hb2_1]; simp [dotProduct, Fin.sum_univ_three]
    · rw [qmcCouplingPlus_im, hb1_3, hb2_3, hb1_1, hb2_1]; simp [dotProduct, Fin.sum_univ_three]
  have harg_pos_scale (c : ℝ) (hc : 0 < c) (z : ℂ) : ((c : ℂ) * z).arg = z.arg := by
    rw [Complex.arg_real_mul z hc]
  have hE02 : (1 - v 0 ⬝ᵥ v 2) / 2 = 1 / 2 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hE21 : (1 - v 2 ⬝ᵥ v 1) / 2 = 1 / 2 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hE03 : (1 - v 0 ⬝ᵥ v 3) / 2 = 1 / 2 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hE31 : (1 - v 3 ⬝ᵥ v 1) / 2 = 1 / 2 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hsgn_02 (a b : AddCircle (2 * Real.pi)) :
      qmcEdgeSignPair (v 0) (v 2) a b =
        circleHalfSign (a + b + (Real.pi : AddCircle (2 * Real.pi))) := by
    have hov := (qmcAxis_dot_trig (hv 0) (hv 2) a b).1
    rw [hE02, hzp02, Complex.arg_neg_one] at hov
    rw [qmcEdgeSignPair_eq_ite_arg, hov, harg_pos_scale (1 / 2 : ℝ) (by norm_num)]
    rfl
  have hsgn_21 (a b : AddCircle (2 * Real.pi)) :
      qmcEdgeSignPair (v 2) (v 1) a b = circleHalfSign (a + b) := by
    have hov := (qmcAxis_dot_trig (hv 2) (hv 1) a b).1
    rw [hE21, hzp21, Complex.arg_one] at hov
    simp only [QuotientAddGroup.mk_zero, add_zero] at hov
    rw [qmcEdgeSignPair_eq_ite_arg, hov, harg_pos_scale (1 / 2 : ℝ) (by norm_num)]
    rfl
  have hsgn_03 (a b : AddCircle (2 * Real.pi)) :
      qmcEdgeSignPair (v 0) (v 3) a b =
        circleHalfSign (a + b + (Real.pi : AddCircle (2 * Real.pi))) := by
    have hov := (qmcAxis_dot_trig (hv 0) (hv 3) a b).1
    rw [hE03, hzp03, Complex.arg_neg_one] at hov
    rw [qmcEdgeSignPair_eq_ite_arg, hov, harg_pos_scale (1 / 2 : ℝ) (by norm_num)]
    rfl
  have hsgn_31 (a b : AddCircle (2 * Real.pi)) :
      qmcEdgeSignPair (v 3) (v 1) a b =
        circleHalfSign (a + b + (Real.pi : AddCircle (2 * Real.pi))) := by
    have hov := (qmcAxis_dot_trig (hv 3) (hv 1) a b).1
    rw [hE31, hzp31, Complex.arg_neg_one] at hov
    rw [qmcEdgeSignPair_eq_ite_arg, hov, harg_pos_scale (1 / 2 : ℝ) (by norm_num)]
    rfl
  have hint_rew (φ : Fin 4 → AddCircle (2 * Real.pi)) :
      (qmcEdgeSign v φ s(0, 2) * qmcEdgeSign v φ s(2, 1)) *
        (qmcEdgeSign v φ s(0, 3) * qmcEdgeSign v φ s(3, 1)) =
      -((circleHalfSign (φ 0 + φ 2) * circleHalfSign (φ 2 + φ 1)) *
        (circleHalfSign (φ 0 + φ 3) * circleHalfSign (φ 3 + φ 1))) := by
    simp only [qmcEdgeSign_mk, hsgn_02, hsgn_21, hsgn_03, hsgn_31, circleHalfSign_add_pi]
    ring
  simp_rw [hint_rew]
  linarith [integral_diamond_sgn_prod_lt_zero]

end QmcCounterexamples

end Papers.arxiv_2209_02589
