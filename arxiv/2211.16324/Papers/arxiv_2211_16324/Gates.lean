module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Loris Perez, Sylvie
   Tissot, Lou Vettier, "QuBOBS, interactive objects and a visual representation to explain
   quantum computing", arXiv:2211.16324, https://arxiv.org/abs/2211.16324. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2211_16324.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit and Two-Qubit Gate Actions on QuBOBS

Formalizes Section 2.4 (`main.tex:926-1007`) and the gate-action half of Section 2.5
(`main.tex:1028-1047`) from `arXiv:2211.16324`.

## Main definitions

* `Papers.arxiv_2211_16324.applyGateQubob`, `decodeFourSlice`, `combineSlices`,
  `normalizeQubob`: the 4-slice QuBOBS gate formula on `FourSliceQubob`, exact amplitude
  decoding, naive signed-slice combination, and total-area renormalization.
* `Papers.arxiv_2211_16324.pauliXReal`, `pauliZReal`, `hadamardReal`: real single-qubit
  gate matrices agreeing with `Cslib.Quantum.pauliX`, `pauliZ`, and `Gate.hadamardMatrix`.
* `Papers.arxiv_2211_16324.cnotOuterQubob`, `cnotInnerQubob`, `cnotInnerMatrix`: CNOT
  actions on two-qubit QuBOBS disks (`main.tex:1030-1047, 1106-1107`).

## Main results

* `totalArea_applyGateQubob` and `decodeFourSlice_applyGateQubob`: for every real orthogonal
  single-qubit gate, the 4-slice QuBOBS formula preserves total unsigned area and its exact
  amplitude decoding reproduces `G |φ⟩` identically (`main.tex:943, 967-975`).
* `combineSlices_applyGateQubob_pauliX`, `combineSlices_applyGateQubob_pauliZ`, and
  `combineSlices_applyGateQubob_monomial`: naive slice combination is exact without
  renormalization for `X`, `Z`, and all real monomial gates (`main.tex:933`).
* `normalizeQubob_hadamard_eq_iff`: exact characterization of when renormalized naive QuBOBS
  Hadamard agrees with true quantum `H |φ⟩`, namely `α = 0 ∨ β = 0 ∨ |α| = |β|` (the
  computational and Hadamard basis states, `main.tex:936-964, 978-987`).
* `hadamard_counterexample_sqrtTwoThirds`: formal verification of the paper's explicit
  Hadamard failure on `√(2/3)|0⟩ + √(1/3)|1⟩` (`main.tex:990-1002`), where naive orange
  area `1/6` (and renormalized `1/4`) strictly differs from `(1/√3 - 1/√6)²`.
* `encodeTwoQubit_cnotOuter` and `encodeTwoQubit_cnotInner`: outer- and inner-controlled CNOT
  commute identically with `encodeTwoQubit` without interference (`main.tex:1030-1047`).
-/

public section

namespace Papers.arxiv_2211_16324

open Cslib.Quantum Cslib.Quantum.Gate Matrix

/-! ### Four-slice QuBOBS action of real single-qubit gates (Section 2.4) -/

/-- The four-slice QuBOBS gate action `G(P, Q) = (A, B, C, D)` where `G |0⟩ = a|0⟩ + b|1⟩`
and `G |1⟩ = c|0⟩ + d|1⟩` (Section 2.4, `main.tex:967-975`). -/
noncomputable def applyGateQubob (G : Matrix Bool Bool ℝ) (q : Qubob) : FourSliceQubob where
  a := q.blue * signedSq (G false false)
  b := q.blue * signedSq (G true false)
  c := q.orange * signedSq (G false true)
  d := q.orange * signedSq (G true true)

/-- Exact amplitude decoding of a four-slice QuBOBS disk `(A, B, C, D)`, summing the signed
square roots of matching colors. -/
noncomputable def decodeFourSlice (f : FourSliceQubob) : EuclideanSpace ℂ Bool :=
  realQubit (signedSqrt f.a + signedSqrt f.c) (signedSqrt f.b + signedSqrt f.d)

/-- Naive slice combination `(A, B, C, D) ↦ (A + C, B + D)` adding signed blue slices and
signed orange slices directly (Section 2.4, `main.tex:946-955`). -/
def combineSlices (f : FourSliceQubob) : Qubob where
  blue := f.a + f.c
  orange := f.b + f.d

/-- Area renormalization `(P, Q) ↦ (P / (|P| + |Q|), Q / (|P| + |Q|))`
(Section 2.4, `main.tex:943, 978-987`). -/
noncomputable def normalizeQubob (q : Qubob) : Qubob where
  blue := q.blue / q.totalArea
  orange := q.orange / q.totalArea

/-- Blue component of `normalizeQubob q`. -/
theorem normalizeQubob_blue (q : Qubob) : (normalizeQubob q).blue = q.blue / q.totalArea := by rfl

/-- Orange component of `normalizeQubob q`. -/
theorem normalizeQubob_orange (q : Qubob) :
    (normalizeQubob q).orange = q.orange / q.totalArea := by rfl

/-- Real Pauli-X matrix. -/
def pauliXReal : Matrix Bool Bool ℝ :=
  Matrix.of fun i j ↦ if i = !j then 1 else 0

/-- Real Pauli-Z matrix. -/
def pauliZReal : Matrix Bool Bool ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i then -1 else 1) else 0

/-- Real Hadamard matrix `(1/√2) · [[1, 1], [1, -1]]`. -/
noncomputable def hadamardReal : Matrix Bool Bool ℝ :=
  Matrix.of fun i j ↦ (if i && j then -1 else 1) * (Real.sqrt 2)⁻¹

/-- `pauliXReal` embeds into `ℂ` as `Cslib.Quantum.pauliX`. -/
theorem pauliXReal_map_ofReal : pauliXReal.map Complex.ofReal = pauliX := by
  ext i j
  cases i <;> cases j <;> simp [pauliXReal, pauliX_apply]

/-- `pauliZReal` embeds into `ℂ` as `Cslib.Quantum.pauliZ`. -/
theorem pauliZReal_map_ofReal : pauliZReal.map Complex.ofReal = pauliZ := by
  ext i j
  cases i <;> cases j <;> simp [pauliZReal, pauliZ_apply]

/-- `hadamardReal` embeds into `ℂ` as `Cslib.Quantum.Gate.hadamardMatrix`. -/
theorem hadamardReal_map_ofReal : hadamardReal.map Complex.ofReal = hadamardMatrix := by
  ext i j
  cases i <;> cases j <;> simp [hadamardReal, hadamardMatrix]

/-- Unitary `pauliX` as an element of `unitaryGroup Bool ℂ`. -/
noncomputable def pauliXU : unitaryGroup Bool ℂ :=
  ⟨pauliX, pauliX_mem_unitaryGroup⟩

/-- Unitary `pauliZ` as an element of `unitaryGroup Bool ℂ`. -/
noncomputable def pauliZU : unitaryGroup Bool ℂ :=
  ⟨pauliZ, pauliZ_mem_unitaryGroup⟩

/-- Unitary Hadamard gate as an element of `unitaryGroup Bool ℂ`. -/
noncomputable def hadamardU : unitaryGroup Bool ℂ :=
  ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩

/-- Action of `unitaryEquiv hadamardU` on coordinates. -/
theorem hadamardU_apply_ofLp (ψ : EuclideanSpace ℂ Bool) (b : Bool) :
    (unitaryEquiv hadamardU ψ).ofLp b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false + (if b then -1 else 1) * ψ.ofLp true) := by
  rw [unitaryEquiv_apply]
  exact hadamardMatrix_mulVec ψ.ofLp b

/-- Hadamard is self-inverse (`H² = I`). -/
theorem hadamardU_mul_self : hadamardU * hadamardU = 1 := by
  ext i j
  simp only [Submonoid.coe_mul, hadamardU, Submonoid.coe_one, Matrix.mul_apply, Fintype.sum_bool,
    hadamardMatrix, Matrix.one_apply]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases i <;> cases j <;> simp [hs]

/-- Total area preservation (Section 2.4, `main.tex:967-975`): any real single-qubit gate with
unit-norm columns preserves total unsigned disk area under the 4-slice action. -/
theorem totalArea_applyGateQubob (G : Matrix Bool Bool ℝ)
    (hcol0 : G false false ^ 2 + G true false ^ 2 = 1)
    (hcol1 : G false true ^ 2 + G true true ^ 2 = 1) (q : Qubob) :
    (applyGateQubob G q).totalArea = q.totalArea := by
  simp only [FourSliceQubob.totalArea_eq, applyGateQubob, Qubob.totalArea_eq, abs_mul, abs_signedSq]
  calc
    |q.blue| * G false false ^ 2 + |q.blue| * G true false ^ 2 +
        |q.orange| * G false true ^ 2 + |q.orange| * G true true ^ 2
      = |q.blue| * (G false false ^ 2 + G true false ^ 2) +
          |q.orange| * (G false true ^ 2 + G true true ^ 2) := by ring
    _ = |q.blue| + |q.orange| := by rw [hcol0, hcol1, mul_one, mul_one]

/-- Exact amplitude fidelity before slice combination (Section 2.4, `main.tex:943, 967-975`):
decoding the four-slice representation `(A, B, C, D)` by summing signed square roots of
matching colors recovers `G |ψ⟩` identically for every real matrix `G` and real state `ψ`. -/
theorem decodeFourSlice_applyGateQubob (G : Matrix Bool Bool ℝ) {ψ : EuclideanSpace ℂ Bool}
    (hψ : IsRealState ψ) :
    (decodeFourSlice (applyGateQubob G (encodeQubob ψ))).ofLp =
      (G.map Complex.ofReal) *ᵥ ψ.ofLp := by
  ext b
  simp only [decodeFourSlice, applyGateQubob, encodeQubob_blue, encodeQubob_orange,
    signedSqrt_mul, signedSqrt_signedSq, mulVec, dotProduct, Fintype.sum_bool, Matrix.map_apply]
  cases b
  · simp only [realQubit_apply_false]
    conv_rhs => rw [← hψ.coe_re false, ← hψ.coe_re true]
    push_cast
    ring
  · simp only [realQubit_apply_true]
    conv_rhs => rw [← hψ.coe_re false, ← hψ.coe_re true]
    push_cast
    ring

/-- General monomial-gate exactness (Section 2.4, `main.tex:933`): whenever each row of `G`
has at most one nonzero entry, naive slice combination `(A + C, B + D)` equals the exact
QuBOBS representation of `G |ψ⟩` without renormalization. -/
theorem combineSlices_applyGateQubob_monomial (G : Matrix Bool Bool ℝ)
    (hrow0 : G false false * G false true = 0)
    (hrow1 : G true false * G true true = 0)
    {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ) :
    combineSlices (applyGateQubob G (encodeQubob ψ)) =
      encodeQubob (WithLp.toLp 2 ((G.map Complex.ofReal) *ᵥ ψ.ofLp)) := by
  ext
  · simp only [combineSlices, applyGateQubob, encodeQubob_blue, encodeQubob_orange,
      mulVec, dotProduct, Fintype.sum_bool, Matrix.map_apply]
    have hre : ((G false true : ℂ) * ψ.ofLp true + (G false false : ℂ) * ψ.ofLp false).re =
        G false false * (ψ.ofLp false).re + G false true * (ψ.ofLp true).re := by
      rw [← hψ.coe_re false, ← hψ.coe_re true]
      simp [add_comm]
    rw [hre]
    rcases mul_eq_zero.mp hrow0 with h0 | h0 <;>
      simp [h0, signedSq_mul, mul_comm]
  · simp only [combineSlices, applyGateQubob, encodeQubob_blue, encodeQubob_orange,
      mulVec, dotProduct, Fintype.sum_bool, Matrix.map_apply]
    have hre : ((G true true : ℂ) * ψ.ofLp true + (G true false : ℂ) * ψ.ofLp false).re =
        G true false * (ψ.ofLp false).re + G true true * (ψ.ofLp true).re := by
      rw [← hψ.coe_re false, ← hψ.coe_re true]
      simp [add_comm]
    rw [hre]
    rcases mul_eq_zero.mp hrow1 with h1 | h1 <;>
      simp [h1, signedSq_mul, mul_comm]

/-- Pauli-X exactness (Section 2.4, `main.tex:933`): naive QuBOBS linearity for `X` swaps
`(P, Q)` to `(Q, P)` and agrees identically with `Cslib.Quantum.pauliX` on all real qubits. -/
theorem combineSlices_applyGateQubob_pauliX {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ) :
    combineSlices (applyGateQubob pauliXReal (encodeQubob ψ)) =
      encodeQubob (unitaryEquiv pauliXU ψ) := by
  have h := combineSlices_applyGateQubob_monomial pauliXReal (by simp [pauliXReal])
    (by simp [pauliXReal]) hψ
  rw [h, pauliXReal_map_ofReal]
  congr 1

/-- Pauli-Z exactness (Section 2.4, `main.tex:933`): naive QuBOBS linearity for `Z` maps
`(P, Q)` to `(P, -Q)` and agrees identically with `Cslib.Quantum.pauliZ` on all real qubits. -/
theorem combineSlices_applyGateQubob_pauliZ {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ) :
    combineSlices (applyGateQubob pauliZReal (encodeQubob ψ)) =
      encodeQubob (unitaryEquiv pauliZU ψ) := by
  have h := combineSlices_applyGateQubob_monomial pauliZReal (by simp [pauliZReal])
    (by simp [pauliZReal]) hψ
  rw [h, pauliZReal_map_ofReal]
  congr 1

/-! ### Hadamard gate on QuBOBS: exactness characterization and counterexample -/

private theorem signedSq_inv_sqrt_two : signedSq (Real.sqrt 2)⁻¹ = 1 / 2 := by
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  rw [signedSq_of_nonneg hpos.le, inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- Explicit 4-slice formula for Hadamard applied to `(P, Q)`:
`H(P, Q) = (P/2, P/2, Q/2, -Q/2)` (Section 2.4, `main.tex:937-942, 970-975`). -/
theorem applyGateQubob_hadamard (q : Qubob) :
    applyGateQubob hadamardReal q =
      ⟨q.blue / 2, q.blue / 2, q.orange / 2, -(q.orange / 2)⟩ := by
  ext <;>
    simp [applyGateQubob, hadamardReal, signedSq_inv_sqrt_two, div_eq_mul_inv]

/-- Explicit combined slices for Hadamard applied to `(P, Q)`:
`((P + Q) / 2, (P - Q) / 2)`. -/
theorem combineSlices_hadamard (q : Qubob) :
    combineSlices (applyGateQubob hadamardReal q) =
      ⟨(q.blue + q.orange) / 2, (q.blue - q.orange) / 2⟩ := by
  rw [applyGateQubob_hadamard]
  ext <;> simp [combineSlices] <;> ring

/-- Total unsigned area after naive Hadamard combination is `max |P| |Q|`. -/
theorem totalArea_combineSlices_hadamard (q : Qubob) :
    (combineSlices (applyGateQubob hadamardReal q)).totalArea = max |q.blue| |q.orange| := by
  rw [combineSlices_hadamard, Qubob.totalArea_mk]
  have hhalf : ∀ x y : ℝ, |(x + y) / 2| + |(x - y) / 2| = max |x| |y| := by
    intro x y
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases abs_cases (x + y) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases (x - y) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases abs_cases x with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      rcases abs_cases y with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
      rw [h1, h2, h3, h4, max_def] <;>
      split_ifs <;> linarith
  exact hhalf q.blue q.orange

/-- Concrete Section 2.4 example (`main.tex:937-955, 978-987`): applying Hadamard to
`(|0⟩ + |1⟩)/√2 ↦ (1/2, 1/2)` produces `(1/4, 1/4, 1/4, -1/4)`, whose naive combination is
`(1/2, 0)` and whose renormalization is `(1, 0) = encodeQubob |0⟩`. -/
theorem hadamard_ketPlus_exact_cancellation :
    applyGateQubob hadamardReal ⟨1 / 2, 1 / 2⟩ = ⟨1 / 4, 1 / 4, 1 / 4, -(1 / 4)⟩ ∧
      combineSlices (applyGateQubob hadamardReal ⟨1 / 2, 1 / 2⟩) = ⟨1 / 2, 0⟩ ∧
      normalizeQubob (combineSlices (applyGateQubob hadamardReal ⟨1 / 2, 1 / 2⟩)) =
        encodeQubob (ket false) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [applyGateQubob_hadamard]
    ext <;> norm_num
  · rw [combineSlices_hadamard]
    ext <;> norm_num
  · rw [combineSlices_hadamard, encodeQubob_ket_false]
    ext <;> simp [normalizeQubob]

private theorem signedSq_sqrt_two_div_two : signedSq (Real.sqrt 2 / 2) = 1 / 2 := by
  rw [signedSq_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Applying Hadamard to `|0⟩ ↦ (1, 0)` gives `(1/2, 1/2)` directly. -/
theorem hadamard_ketZero_exact :
    normalizeQubob (combineSlices (applyGateQubob hadamardReal (encodeQubob (ket false)))) =
      encodeQubob (unitaryEquiv hadamardU (ket false)) := by
  rw [encodeQubob_ket_false, combineSlices_hadamard]
  ext
  · simp [normalizeQubob, encodeQubob_blue, hadamardU_apply_ofLp, ket_apply,
      signedSq_sqrt_two_div_two]
    norm_num
  · simp [normalizeQubob, encodeQubob_orange, hadamardU_apply_ofLp, ket_apply,
      signedSq_sqrt_two_div_two]
    norm_num

/-- Applying Hadamard to `|1⟩ ↦ (0, 1)` gives `(1/2, -1/2)` directly. -/
theorem hadamard_ketOne_exact :
    normalizeQubob (combineSlices (applyGateQubob hadamardReal (encodeQubob (ket true)))) =
      encodeQubob (unitaryEquiv hadamardU (ket true)) := by
  rw [encodeQubob_ket_true, combineSlices_hadamard]
  ext
  · simp [normalizeQubob, encodeQubob_blue, hadamardU_apply_ofLp, ket_apply,
      signedSq_sqrt_two_div_two]
    norm_num
  · simp [normalizeQubob, encodeQubob_orange, hadamardU_apply_ofLp, ket_apply,
      signedSq_sqrt_two_div_two]
    norm_num

/-- Applying Hadamard to `(|0⟩ - |1⟩)/√2 ↦ (1/2, -1/2)` gives `(1/4, 1/4, -1/4, 1/4)`,
combining to `(0, 1/2)` and renormalizing to `(0, 1) = encodeQubob |1⟩`. -/
theorem hadamard_ketMinus_exact_cancellation :
    applyGateQubob hadamardReal ⟨1 / 2, -(1 / 2)⟩ = ⟨1 / 4, 1 / 4, -(1 / 4), 1 / 4⟩ ∧
      combineSlices (applyGateQubob hadamardReal ⟨1 / 2, -(1 / 2)⟩) = ⟨0, 1 / 2⟩ ∧
      normalizeQubob (combineSlices (applyGateQubob hadamardReal ⟨1 / 2, -(1 / 2)⟩)) =
        encodeQubob (ket true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [applyGateQubob_hadamard]
    ext <;> norm_num
  · rw [combineSlices_hadamard]
    ext <;> norm_num
  · rw [combineSlices_hadamard, encodeQubob_ket_true]
    ext <;> simp [normalizeQubob]

private theorem encodeQubob_hadamard_realQubit (α β : ℝ) :
    encodeQubob (unitaryEquiv hadamardU (realQubit α β)) =
      ⟨signedSq ((α + β) / Real.sqrt 2), signedSq ((α - β) / Real.sqrt 2)⟩ := by
  ext
  · simp only [encodeQubob_blue, hadamardU_apply_ofLp,
      realQubit_apply_false, realQubit_apply_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    congr 1
    have hre : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((α : ℂ) + (β : ℂ))).re =
        (α + β) / Real.sqrt 2 := by
      have : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((α : ℂ) + (β : ℂ))) =
          (((Real.sqrt 2)⁻¹ * (α + β) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re, inv_mul_eq_div]
    exact hre
  · simp only [encodeQubob_orange, hadamardU_apply_ofLp,
      realQubit_apply_false, realQubit_apply_true, ↓reduceIte, neg_one_mul]
    congr 1
    have hre : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((α : ℂ) + -(β : ℂ))).re =
        (α - β) / Real.sqrt 2 := by
      have : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((α : ℂ) + -(β : ℂ))) =
          (((Real.sqrt 2)⁻¹ * (α - β) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re, inv_mul_eq_div]
    exact hre

private theorem abs_diff_div_ne_sq_diff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : v < u)
    (hnorm : u ^ 2 + v ^ 2 = 1) : (u ^ 2 - v ^ 2) / (2 * u ^ 2) ≠ (u - v) ^ 2 / 2 := by
  intro h
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hu1 : u ^ 2 < 1 := by nlinarith [sq_pos_of_pos hv]
  have hcross : u ^ 2 - v ^ 2 = u ^ 2 * (u - v) ^ 2 := by
    have := congrArg (fun x ↦ x * (2 * u ^ 2)) h
    field_simp at this
    linarith
  have hfac : (u - v) * (u + v) = (u - v) * (u ^ 2 * (u - v)) := by linarith
  have hsub : 0 < u - v := by linarith
  have hcancel : u + v = u ^ 2 * (u - v) := mul_left_cancel₀ hsub.ne' hfac
  have hlt : u ^ 2 * (u - v) < u := by nlinarith
  linarith

/-- Exact characterization of renormalized QuBOBS Hadamard fidelity (Section 2.4,
`main.tex:935-964, 978-1002`): for a unit-norm real qubit `α |0⟩ + β |1⟩`, naive QuBOBS
Hadamard with renormalization reproduces `H(α |0⟩ + β |1⟩)` if and only if
`α = 0 ∨ β = 0 ∨ |α| = |β|` (i.e., precisely the computational and Hadamard basis states). -/
theorem normalizeQubob_hadamard_eq_iff {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    normalizeQubob (combineSlices (applyGateQubob hadamardReal (encodeQubob (realQubit α β)))) =
      encodeQubob (unitaryEquiv hadamardU (realQubit α β)) ↔
      α = 0 ∨ β = 0 ∨ |α| = |β| := by
  rw [encodeQubob_realQubit, encodeQubob_hadamard_realQubit]
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hα, hβ, hab⟩
    have hblue := congrArg (fun q : Qubob ↦ |q.blue|) heq
    have horange := congrArg (fun q : Qubob ↦ |q.orange|) heq
    have hcomb := combineSlices_hadamard ⟨signedSq α, signedSq β⟩
    have htot := totalArea_combineSlices_hadamard ⟨signedSq α, signedSq β⟩
    simp only [abs_signedSq] at htot
    rw [normalizeQubob_blue, htot, hcomb] at hblue
    rw [normalizeQubob_orange, htot, hcomb] at horange
    simp only [abs_div, abs_signedSq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      div_div] at hblue horange
    have hsign_or : (0 < α * β) ∨ (α * β < 0) :=
      lt_or_gt_of_ne (mul_ne_zero hα hβ) |>.symm
    have hsq_eq : |α| ^ 2 + |β| ^ 2 = 1 := by simpa [sq_abs] using hnorm
    have hneq_abs : |β| < |α| ∨ |α| < |β| := lt_or_gt_of_ne (Ne.symm hab)
    rcases hneq_abs with hba | hab_lt
    · have hsq_lt : β ^ 2 < α ^ 2 := by
        nlinarith [sq_abs α, sq_abs β, abs_nonneg α, abs_nonneg β]
      have hmax : max (α ^ 2) (β ^ 2) = |α| ^ 2 := by
        rw [← sq_abs α, ← sq_abs β, max_eq_left (sq_le_sq.mpr (by simpa [abs_abs] using hba.le))]
      have habs2 : |2 * |α| ^ 2| = 2 * |α| ^ 2 := abs_of_pos (by positivity)
      rw [hmax, habs2] at hblue horange
      rcases hsign_or with hsame | hopp
      · have hdiff_abs : |signedSq α - signedSq β| = |α| ^ 2 - |β| ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβn : β < 0 := by nlinarith
            rw [signedSq_of_nonpos hαn.le, signedSq_of_nonpos hβn.le, abs_of_neg hαn,
              abs_of_neg hβn, abs_of_nonpos (by linarith)]
            ring
          · have hβp : 0 < β := by nlinarith
            rw [signedSq_of_nonneg hαp.le, signedSq_of_nonneg hβp.le, abs_of_pos hαp,
              abs_of_pos hβp, abs_of_nonneg (by linarith)]
        have hsq_diff : (α - β) ^ 2 = (|α| - |β|) ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβn : β < 0 := by nlinarith
            rw [abs_of_neg hαn, abs_of_neg hβn]; ring
          · have hβp : 0 < β := by nlinarith
            rw [abs_of_pos hαp, abs_of_pos hβp]
        rw [hdiff_abs, hsq_diff] at horange
        exact abs_diff_div_ne_sq_diff (abs_pos.mpr hα) (abs_pos.mpr hβ) hba hsq_eq horange
      · have hdiff_abs : |signedSq α + signedSq β| = |α| ^ 2 - |β| ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβp : 0 < β := by nlinarith
            rw [signedSq_of_nonpos hαn.le, signedSq_of_nonneg hβp.le, abs_of_neg hαn,
              abs_of_pos hβp, abs_of_nonpos (by linarith)]
            ring
          · have hβn : β < 0 := by nlinarith
            rw [signedSq_of_nonneg hαp.le, signedSq_of_nonpos hβn.le, abs_of_pos hαp,
              abs_of_neg hβn, abs_of_nonneg (by linarith)]
            ring
        have hsq_sum : (α + β) ^ 2 = (|α| - |β|) ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβp : 0 < β := by nlinarith
            rw [abs_of_neg hαn, abs_of_pos hβp]; ring
          · have hβn : β < 0 := by nlinarith
            rw [abs_of_pos hαp, abs_of_neg hβn]; ring
        rw [hdiff_abs, hsq_sum] at hblue
        exact abs_diff_div_ne_sq_diff (abs_pos.mpr hα) (abs_pos.mpr hβ) hba hsq_eq hblue
    · have hsq_lt : α ^ 2 < β ^ 2 := by
        nlinarith [sq_abs α, sq_abs β, abs_nonneg α, abs_nonneg β]
      have hmax : max (α ^ 2) (β ^ 2) = |β| ^ 2 := by
        rw [← sq_abs α, ← sq_abs β,
          max_eq_right (sq_le_sq.mpr (by simpa [abs_abs] using hab_lt.le))]
      have habs2 : |2 * |β| ^ 2| = 2 * |β| ^ 2 := abs_of_pos (by positivity)
      rw [hmax, habs2] at hblue horange
      have hsq_eq' : |β| ^ 2 + |α| ^ 2 = 1 := by linarith
      rcases hsign_or with hsame | hopp
      · have hdiff_abs : |signedSq α - signedSq β| = |β| ^ 2 - |α| ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβn : β < 0 := by nlinarith
            rw [signedSq_of_nonpos hαn.le, signedSq_of_nonpos hβn.le, abs_of_neg hαn,
              abs_of_neg hβn, abs_of_nonneg (by linarith)]
            ring
          · have hβp : 0 < β := by nlinarith
            rw [signedSq_of_nonneg hαp.le, signedSq_of_nonneg hβp.le, abs_of_pos hαp,
              abs_of_pos hβp, abs_of_nonpos (by linarith)]
            ring
        have hsq_diff : (α - β) ^ 2 = (|β| - |α|) ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβn : β < 0 := by nlinarith
            rw [abs_of_neg hαn, abs_of_neg hβn]; ring
          · have hβp : 0 < β := by nlinarith
            rw [abs_of_pos hαp, abs_of_pos hβp]; ring
        rw [hdiff_abs, hsq_diff] at horange
        exact abs_diff_div_ne_sq_diff (abs_pos.mpr hβ) (abs_pos.mpr hα) hab_lt hsq_eq' horange
      · have hdiff_abs : |signedSq α + signedSq β| = |β| ^ 2 - |α| ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβp : 0 < β := by nlinarith
            rw [signedSq_of_nonpos hαn.le, signedSq_of_nonneg hβp.le, abs_of_neg hαn,
              abs_of_pos hβp, abs_of_nonneg (by linarith)]
            ring
          · have hβn : β < 0 := by nlinarith
            rw [signedSq_of_nonneg hαp.le, signedSq_of_nonpos hβn.le, abs_of_pos hαp,
              abs_of_neg hβn, abs_of_nonpos (by linarith)]
            ring
        have hsq_sum : (α + β) ^ 2 = (|β| - |α|) ^ 2 := by
          rcases lt_or_gt_of_ne hα with hαn | hαp
          · have hβp : 0 < β := by nlinarith
            rw [abs_of_neg hαn, abs_of_pos hβp]; ring
          · have hβn : β < 0 := by nlinarith
            rw [abs_of_pos hαp, abs_of_neg hβn]; ring
        rw [hdiff_abs, hsq_sum] at hblue
        exact abs_diff_div_ne_sq_diff (abs_pos.mpr hβ) (abs_pos.mpr hα) hab_lt hsq_eq' hblue
  · rintro (rfl | rfl | hab)
    · have hβ1 : β ^ 2 = 1 := by linarith
      have htot : (combineSlices (applyGateQubob hadamardReal ⟨signedSq 0, signedSq β⟩)).totalArea
          = 1 := by
        rw [totalArea_combineSlices_hadamard]
        simp [hβ1]
      ext
      · rw [normalizeQubob_blue, htot, combineSlices_hadamard]
        simp only [signedSq_zero, zero_add, div_eq_mul_inv, signedSq_mul,
          signedSq_inv_sqrt_two]
        ring
      · rw [normalizeQubob_orange, htot, combineSlices_hadamard]
        simp only [signedSq_zero, zero_sub, div_eq_mul_inv, neg_mul, signedSq_neg,
          signedSq_mul, signedSq_inv_sqrt_two]
        ring
    · have hα1 : α ^ 2 = 1 := by linarith
      have htot : (combineSlices (applyGateQubob hadamardReal ⟨signedSq α, signedSq 0⟩)).totalArea
          = 1 := by
        rw [totalArea_combineSlices_hadamard]
        simp [hα1]
      ext
      · rw [normalizeQubob_blue, htot, combineSlices_hadamard]
        simp only [signedSq_zero, add_zero, div_eq_mul_inv, signedSq_mul,
          signedSq_inv_sqrt_two]
        ring
      · rw [normalizeQubob_orange, htot, combineSlices_hadamard]
        simp only [signedSq_zero, sub_zero, div_eq_mul_inv, signedSq_mul,
          signedSq_inv_sqrt_two]
        ring
    · have hsq_half : α ^ 2 = 1 / 2 ∧ β ^ 2 = 1 / 2 := by
        have hsq_eq : α ^ 2 = β ^ 2 := by rw [← sq_abs α, ← sq_abs β, hab]
        constructor <;> linarith
      have htot : (combineSlices (applyGateQubob hadamardReal ⟨signedSq α, signedSq β⟩)).totalArea
          = 1 / 2 := by
        rw [totalArea_combineSlices_hadamard]
        simp [hsq_half.1, hsq_half.2]
      rcases abs_eq_abs.mp hab with rfl | rfl
      · ext
        · rw [normalizeQubob_blue, htot, combineSlices_hadamard]
          dsimp only
          have h2 : (α + α) / Real.sqrt 2 = Real.sqrt 2 * α := by
            field_simp
            rw [Real.sq_sqrt (by norm_num)]
            ring
          rw [h2, signedSq_mul, signedSq_of_nonneg (Real.sqrt_nonneg 2),
            Real.sq_sqrt (by norm_num)]
          ring
        · rw [normalizeQubob_orange, htot, combineSlices_hadamard]
          simp only [sub_self, zero_div, signedSq_zero]
      · ext
        · rw [normalizeQubob_blue, htot, combineSlices_hadamard]
          simp only [signedSq_neg, neg_add_cancel, zero_div, signedSq_zero]
        · rw [normalizeQubob_orange, htot, combineSlices_hadamard]
          dsimp only
          have h2 : (-β - β) / Real.sqrt 2 = -(Real.sqrt 2 * β) := by
            field_simp
            rw [Real.sq_sqrt (by norm_num)]
            ring
          rw [h2, signedSq_neg, signedSq_neg, signedSq_mul, signedSq_of_nonneg (Real.sqrt_nonneg 2),
            Real.sq_sqrt (by norm_num)]
          ring

/-- Section 2.4 explicit counterexample (`main.tex:990-1002`): applying Hadamard to
`√(2/3) |0⟩ + √(1/3) |1⟩` gives 4-slice `(1/3, 1/3, 1/6, -1/6)` with naive orange area
`1/3 - 1/6 = 1/6` (and renormalized orange area `1/4`), whereas the true quantum Born
probability of `|1⟩` is `(1/√3 - 1/√6)²`, which strictly differs from both `1/6` and `1/4`. -/
theorem hadamard_counterexample_sqrtTwoThirds :
    let ψ := realQubit (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3))
    let f := applyGateQubob hadamardReal (encodeQubob ψ)
    let pTrue := ‖(unitaryEquiv hadamardU ψ).ofLp true‖ ^ 2
    encodeQubob ψ = ⟨2 / 3, 1 / 3⟩ ∧
      f = ⟨1 / 3, 1 / 3, 1 / 6, -(1 / 6)⟩ ∧
      (combineSlices f).orange = 1 / 6 ∧
      (normalizeQubob (combineSlices f)).orange = 1 / 4 ∧
      pTrue = (1 / Real.sqrt 3 - 1 / Real.sqrt 6) ^ 2 ∧
      pTrue ≠ 1 / 6 ∧
      pTrue ≠ 1 / 4 := by
  intro ψ f pTrue
  have henc : encodeQubob ψ = ⟨2 / 3, 1 / 3⟩ := by
    rw [encodeQubob_realQubit]
    have h1 : signedSq (Real.sqrt (2 / 3)) = 2 / 3 := by
      rw [signedSq_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    have h2 : signedSq (Real.sqrt (1 / 3)) = 1 / 3 := by
      rw [signedSq_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    rw [h1, h2]
  have hf : f = ⟨1 / 3, 1 / 3, 1 / 6, -(1 / 6)⟩ := by
    change applyGateQubob hadamardReal (encodeQubob ψ) = _
    rw [henc, applyGateQubob_hadamard]
    ext <;> norm_num
  have hcomb : combineSlices f = ⟨1 / 2, 1 / 6⟩ := by
    rw [hf]
    ext <;> simp [combineSlices] <;> norm_num
  have hnorm_comb : normalizeQubob (combineSlices f) = ⟨3 / 4, 1 / 4⟩ := by
    rw [hcomb]
    ext <;> simp [normalizeQubob] <;> norm_num
  have hamp : ((unitaryEquiv hadamardU ψ).ofLp true) =
      ((1 / Real.sqrt 3 - 1 / Real.sqrt 6 : ℝ) : ℂ) := by
    simp only [unitaryEquiv_apply, hadamardU, hadamardMatrix_mulVec, ψ,
      realQubit_apply_false, realQubit_apply_true, ↓reduceIte, neg_one_mul]
    have hmul : (Real.sqrt 2)⁻¹ * (Real.sqrt (2 / 3) - Real.sqrt (1 / 3)) =
        1 / Real.sqrt 3 - 1 / Real.sqrt 6 := by
      have h1 : (Real.sqrt 2)⁻¹ * Real.sqrt (2 / 3) = 1 / Real.sqrt 3 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), one_div]
        field_simp
      have h2 : (Real.sqrt 2)⁻¹ * Real.sqrt (1 / 3) = 1 / Real.sqrt 6 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div,
          show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      linarith
    have hcast : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (2 / 3) : ℂ) + -(Real.sqrt (1 / 3) : ℂ))) =
        ((((Real.sqrt 2)⁻¹ * (Real.sqrt (2 / 3) - Real.sqrt (1 / 3)) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hcast, hmul]
  have hp : pTrue = (1 / Real.sqrt 3 - 1 / Real.sqrt 6) ^ 2 := by
    change ‖(unitaryEquiv hadamardU ψ).ofLp true‖ ^ 2 = _
    rw [hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp_simp : pTrue = 1 / 2 - Real.sqrt 2 / 3 := by
    rw [hp, sub_sq]
    have hs3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hs6 : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hprod : 2 * (1 / Real.sqrt 3) * (1 / Real.sqrt 6) = Real.sqrt 2 / 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hp3 : Real.sqrt 3 ≠ 0 := by positivity
      have hp2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      nlinarith
    linarith
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨henc, hf, by rw [hcomb], by rw [hnorm_comb], hp, ?_, ?_⟩
  · rw [hp_simp]
    linarith
  · rw [hp_simp]
    linarith

/-! ### Two-qubit CNOT gates on QuBOBS (Section 2.5 & Section 3.2) -/

/-- QuBOBS action of outer-controlled CNOT (control = first/outer qubit, target = second/inner
qubit): preserves `|00⟩, |01⟩` and swaps `|11⟩ ↔ |10⟩` (Section 2.5, `main.tex:1030-1047`). -/
def cnotOuterQubob (q : TwoQubitQubob) : TwoQubitQubob where
  s00 := q.s00
  s01 := q.s01
  s11 := q.s10
  s10 := q.s11

/-- QuBOBS action of inner-controlled CNOT (control = second/inner qubit, target = first/outer
qubit): preserves `|00⟩, |10⟩` and swaps `|01⟩ ↔ |11⟩` (Section 3.2.1, `main.tex:1106-1107`). -/
def cnotInnerQubob (q : TwoQubitQubob) : TwoQubitQubob where
  s00 := q.s00
  s01 := q.s11
  s11 := q.s01
  s10 := q.s10

/-- Complex matrix of inner-controlled CNOT (second qubit controls first qubit). -/
def cnotInnerMatrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 ∧ p.1 = (q.1 ^^ q.2) then 1 else 0

/-- Action of `cnotInnerMatrix` on vectors. -/
theorem cnotInnerMatrix_mulVec (v : Bool × Bool → ℂ) (a b : Bool) :
    (cnotInnerMatrix *ᵥ v) (a, b) = v (a ^^ b, b) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, cnotInnerMatrix,
    Matrix.of_apply]
  cases a <;> cases b <;> simp

/-- `cnotInnerMatrix` is unitary. -/
theorem cnotInnerMatrix_mem_unitaryGroup : cnotInnerMatrix ∈ unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, cnotInnerMatrix, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp

/-- Outer-controlled CNOT (`Cslib.Quantum.Gate.cnotMatrix`) commutes identically with the
two-qubit QuBOBS encoding without interference (Section 2.5, `main.tex:1030-1047`). -/
theorem encodeTwoQubit_cnotOuter (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    encodeTwoQubit (unitaryEquiv ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩ ψ) =
      cnotOuterQubob (encodeTwoQubit ψ) := by
  ext <;>
    simp [encodeTwoQubit_s00, encodeTwoQubit_s01, encodeTwoQubit_s11, encodeTwoQubit_s10,
      cnotOuterQubob, unitaryEquiv_apply, cnotMatrix_mulVec]

/-- Inner-controlled CNOT (`cnotInnerMatrix`) commutes identically with the two-qubit QuBOBS
encoding without interference (Section 3.2.1, `main.tex:1106-1107`). -/
theorem encodeTwoQubit_cnotInner (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    encodeTwoQubit (unitaryEquiv ⟨cnotInnerMatrix, cnotInnerMatrix_mem_unitaryGroup⟩ ψ) =
      cnotInnerQubob (encodeTwoQubit ψ) := by
  ext <;>
    simp [encodeTwoQubit_s00, encodeTwoQubit_s01, encodeTwoQubit_s11, encodeTwoQubit_s10,
      cnotInnerQubob, unitaryEquiv_apply, cnotInnerMatrix_mulVec]

/-- Figure 9 (`fig:CNOT`, `main.tex:1033-1047`) witness: applying outer-controlled CNOT to the
4-region stacked QuBOBS `(25/100, 15/100, 15/100, 45/100)` yields
`(25/100, 15/100, 45/100, 15/100)`. -/
theorem fig_cnot_example :
    cnotOuterQubob ⟨25 / 100, 15 / 100, 15 / 100, 45 / 100⟩ =
      ⟨25 / 100, 15 / 100, 45 / 100, 15 / 100⟩ := by rfl

end Papers.arxiv_2211_16324
