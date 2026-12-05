module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04462.Exponentiation

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Circuit Extraction of Hamiltonian Exponentials (Example 7.1 & Appendix B)

This module formalizes Example 7.1 and Appendix B of Shaikh–Wang–Yeung (`arXiv:2212.04462`):

- **Appendix B, Proposition**: attaching a green `0` box
  (`zBox 1 0 0 = ⟨0|`) to an output leg of the 1-to-2 `W`-spider `w1to2` reduces `w1to2` to the
  identity wire `id`, and when bent with `cup` reduces to `cup`.
- **Appendix B, Proposition**: pushing `triangle` and
  `triangleInv` across Hadamard (`hBoxDiag` / `hadamard`) on a green Z-box state `zBox 0 1 a`.
- **Example 7.1 (`H = a X + b Z` for arbitrary `a, b ∈ ℂ`)**:
  - Exact closed-form representation `exp((-i t / 2)(a X + b Z)) = s₀(t) I + s₁(t)(a X + b Z)`
    with determinant `s₀(t)² - s₁(t)² (a² + b²) = 1`, realized by the ZXW Hamiltonian exponential
    diagram `extractionHamiltonianDiag a b s₀ s₁`.
  - Exact ZXW circuit extraction into a 1-qubit gate sequence (`extractedComplexCircuitDiag`) for
    all complex `a, b ∈ ℂ`.
  - Exact pure-unitary quantum circuit extraction into five standard 1-qubit unitary gates
    `S · R_x(φ) · R_z(θ) · R_x(-φ) · S†` (`extractedUnitaryCircuitDiag`) for all real Hermitian
    parameters `a, b ∈ ℝ`.

## Main definitions

- `ZXWDiag.pauliXZ`: single-qubit Hamiltonian `a • X + b • Z`.
- `ZXWDiag.ctrlIdDiag`: controlled single-qubit identity diagram.
- `ZXWDiag.extractionHamiltonianDiag`: ZXW Hamiltonian exponential diagram for
  `s₀ I + s₁(a X + b Z)`.
- `ZXWDiag.upperShearDiag`, `ZXWDiag.lowerShearDiag`, `ZXWDiag.extractedComplexCircuitDiag`:
  1-qubit ZXW gate-sequence circuit extraction for arbitrary complex `a, b ∈ ℂ`.
- `ZXWDiag.rxGate`, `ZXWDiag.rzGate`, `ZXWDiag.extractedUnitaryCircuitDiag`: standard 1-qubit
  unitary ZXW circuit `S · R_x(φ) · R_z(θ) · R_x(-φ) · S†`.

## Main results

- `ZXWDiag.prop_wGreen_left_eq_id`, `ZXWDiag.prop_wGreen_right_eq_id`,
  `ZXWDiag.prop_WGreenEqualsCup`: Appendix B Proposition.
- `ZXWDiag.prop_triangle_hBox_zBox`, `ZXWDiag.prop_triangle_hadamard_zBox`,
  `ZXWDiag.prop_hBox_triangleInv_zBox`, `ZXWDiag.prop_hadamard_triangleInv_zBox`:
  Appendix B Proposition.
- `ZXWDiag.exists_exp_pauliXZ_closed_form`: closed-form exponential `s₀ I + s₁(a X + b Z)` with
  determinant `1` for all `a, b : ℂ`.
- `ZXWDiag.exists_complex_circuit_extraction`: Example 7.1 full circuit extraction for all
  `a, b : ℂ`.
- `ZXWDiag.exists_unitary_circuit_extraction`: Example 7.1 unitary circuit extraction for all
  real Hermitian `a, b : ℝ`.
-/

public section

namespace Papers.arxiv_2212_04462

namespace ZXWDiag

/-! ### Appendix B, Proposition -/

/-- Appendix B, Proposition (, wire form, left output):
plugging a green `0` node (`zBox 1 0 0 = ⟨0|`) into the left output leg of `w1to2` yields the
single-qubit identity wire. -/
theorem prop_wGreen_left_eq_id :
    ((((ZXWDiag.zBox 1 0 0).tens ZXWDiag.id).cast rfl (Nat.zero_add 1)).comp
      ZXWDiag.w1to2).interp = ZXWDiag.id.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_id, Matrix.one_apply]
  simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
    interp_id, Matrix.one_apply, interp_w1to2, w1to2Matrix_apply, IsEmpty.forall_iff, true_and,
    Fin.forall_fin_one, funext_iff, Fin.cast_refl, id_eq]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hy]

/-- Appendix B, Proposition (, wire form, right output):
plugging a green `0` node (`zBox 1 0 0 = ⟨0|`) into the right output leg of `w1to2` yields the
single-qubit identity wire. -/
theorem prop_wGreen_right_eq_id :
    (((ZXWDiag.id.tens (ZXWDiag.zBox 1 0 0)).cast rfl (Nat.add_zero 1)).comp
      ZXWDiag.w1to2).interp = ZXWDiag.id.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_id, Matrix.one_apply]
  simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
    interp_id, Matrix.one_apply, interp_w1to2, w1to2Matrix_apply, IsEmpty.forall_iff, true_and,
    Fin.forall_fin_one, funext_iff, Fin.cast_refl, id_eq]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hy]

/-- Appendix B, Proposition (, cup form):
plugging a green `0` node into one output leg of `w1to2` and bending the remaining output leg with
a cup yields the cup `⟨00| + ⟨11|`. -/
theorem prop_WGreenEqualsCup :
    (ZXWDiag.cup.comp (ZXWDiag.id.tens
      ((((ZXWDiag.zBox 1 0 0).tens ZXWDiag.id).cast rfl (Nat.zero_add 1)).comp
        ZXWDiag.w1to2))).interp = ZXWDiag.cup.interp := by
  rw [interp_comp, interp_tens, prop_wGreen_left_eq_id, interp_id, qKron_one_one, Matrix.mul_one]

/-! ### Appendix B, Proposition -/

/-- Appendix B, Proposition (, unnormalized `hBoxDiag` form):
`triangle ∘ hBoxDiag ∘ zBox(a) = 2 · zBox((1 - a) / 2)`. -/
theorem prop_triangle_hBox_zBox (a : ℂ) :
    (triangle.comp (hBoxDiag.comp (ZXWDiag.zBox 0 1 a))).interp =
      (scaleDiag 2 (ZXWDiag.zBox 0 1 ((1 - a) / 2))).interp := by
  ext y x
  rw [interp_comp, interp_comp, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool,
    sum_fin1_bool]
  simp only [interp_triangle, interp_hBoxDiag, interp_zBox, zBoxMatrix_apply, IsEmpty.forall_iff,
    and_true, Fin.forall_fin_one]
  cases y 0 <;> simp <;> ring

/-- Appendix B, Proposition (, normalized Hadamard form):
`triangle ∘ hadamard ∘ zBox(a) = √2 · zBox((1 - a) / 2)`. -/
theorem prop_triangle_hadamard_zBox (a : ℂ) :
    (triangle.comp (ZXWDiag.hadamard.comp (ZXWDiag.zBox 0 1 a))).interp =
      (scaleDiag (Real.sqrt 2 : ℂ) (ZXWDiag.zBox 0 1 ((1 - a) / 2))).interp := by
  ext y x
  rw [interp_comp, interp_comp, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool,
    sum_fin1_bool]
  simp only [interp_triangle, interp_hadamard, hadamardMatrix_apply, interp_zBox, zBoxMatrix_apply,
    IsEmpty.forall_iff, and_true, Fin.forall_fin_one]
  have hsqrt : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (show (Real.sqrt 2 : ℝ) ≠ 0 by positivity)
    rw [show (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num]
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  cases y 0
  · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv, one_mul,
      add_zero, mul_one, Bool.and_true, Bool.true_eq_false, zero_add, Bool.and_false, neg_mul]
    rw [show (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * a +
        ((Real.sqrt 2 : ℂ)⁻¹ + -((Real.sqrt 2 : ℂ)⁻¹ * a)) =
        (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ by ring, hsqrt]
  · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv, one_mul,
      add_zero, mul_one, Bool.and_true, Bool.true_eq_false, zero_add, zero_mul, Bool.and_false,
      neg_mul]
    conv_rhs => rw [← hsqrt]
    ring

/-- Appendix B, Proposition (, inverse `hBoxDiag` form):
`hBoxDiag ∘ triangleInv ∘ zBox(a) = zBox(1 - 2 a)`. -/
theorem prop_hBox_triangleInv_zBox (a : ℂ) :
    (hBoxDiag.comp (triangleInv.comp (ZXWDiag.zBox 0 1 a))).interp =
      (ZXWDiag.zBox 0 1 (1 - 2 * a)).interp := by
  ext y x
  rw [interp_comp, interp_comp, Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply,
    Matrix.mul_apply, sum_fin1_bool, sum_fin1_bool]
  simp only [interp_hBoxDiag, interp_triangleInv, interp_zBox, zBoxMatrix_apply, IsEmpty.forall_iff,
    and_true, Fin.forall_fin_one]
  cases y 0
  · simp
  · simp; ring

/-- Appendix B, Proposition (, inverse normalized Hadamard form):
`hadamard ∘ triangleInv ∘ zBox(a) = (1 / √2) · zBox(1 - 2 a)`. -/
theorem prop_hadamard_triangleInv_zBox (a : ℂ) :
    (ZXWDiag.hadamard.comp (triangleInv.comp (ZXWDiag.zBox 0 1 a))).interp =
      (scaleDiag (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (ZXWDiag.zBox 0 1 (1 - 2 * a))).interp := by
  ext y x
  rw [interp_comp, interp_comp, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool,
    sum_fin1_bool]
  simp only [interp_hadamard, hadamardMatrix_apply, interp_triangleInv, interp_zBox,
    zBoxMatrix_apply, IsEmpty.forall_iff, and_true, Fin.forall_fin_one]
  cases y 0 <;> simp <;> ring

/-! ### Example 7.1: `H = a X + b Z` -/

/-- Single-qubit Hamiltonian `H = a X + b Z` for arbitrary complex parameters `a, b : ℂ`. -/
noncomputable def pauliXZ (a b : ℂ) : QMatrix 1 1 :=
  a • pauliXDiag.interp + b • pauliZDiag.interp

/-- `(a X + b Z)² = (a² + b²) I`. -/
theorem pauliXZ_sq (a b : ℂ) :
    pauliXZ a b * pauliXZ a b = (a ^ 2 + b ^ 2) • (1 : QMatrix 1 1) := by
  ext y x
  rw [Matrix.mul_apply, sum_fin1_bool, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [pauliXZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, interp_pauliXDiag,
    interp_pauliZDiag]
  have hyx : y = x ↔ y 0 = x 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx] <;> ring

/-- Exponential of a scalar multiple of an idempotent matrix `P` (`P * P = P`):
`exp (c • P) = 1 + (exp c - 1) • P`. -/
private theorem exp_smul_idempotent {m : ℕ} {P : QMatrix m m} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = (1 : QMatrix m m) + (Complex.exp c - 1) • P := by
  open scoped Matrix.Norms.Operator in
  have hpow : ∀ n : ℕ, (c • P) ^ (n + 1) = c ^ (n + 1) • P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hhasM : HasSum (fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℂ)⁻¹ • (c • P) ^ (n + 1)))
      (NormedSpace.exp (c • P) - 1) :=
    NormedSpace.hasSum_exp_sub_one (𝕂 := ℂ) (c • P)
  have hhasC : HasSum (fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℂ)⁻¹ • c ^ (n + 1)))
      (Complex.exp c - 1) := by
    have h := NormedSpace.hasSum_exp_sub_one (𝕂 := ℂ) c
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hhasSM : HasSum (fun n : ℕ ↦ (((Nat.factorial (n + 1) : ℂ)⁻¹ • c ^ (n + 1)) • P))
      ((Complex.exp c - 1) • P) :=
    hhasC.smul_const P
  have heq_fun : (fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℂ)⁻¹ • (c • P) ^ (n + 1))) =
      fun n : ℕ ↦ (((Nat.factorial (n + 1) : ℂ)⁻¹ • c ^ (n + 1)) • P) := by
    funext n
    rw [hpow n, smul_smul, smul_eq_mul]
  rw [heq_fun] at hhasM
  have hsub := hhasM.unique hhasSM
  exact eq_add_of_sub_eq' hsub

/-- Example 7.1 (Closed-form exponential with unit determinant for all `a, b : ℂ`):
there exist `s₀, s₁ : ℂ` such that `exp((-i t / 2)(a X + b Z)) = s₀ I + s₁ (a X + b Z)` and
`s₀² - s₁² (a² + b²) = 1`. -/
theorem exists_exp_pauliXZ_closed_form (a b : ℂ) (t : ℝ) :
    ∃ s₀ s₁ : ℂ,
      opug (pauliXZ a b) t = s₀ • (1 : QMatrix 1 1) + s₁ • pauliXZ a b ∧
      s₀ ^ 2 - s₁ ^ 2 * (a ^ 2 + b ^ 2) = 1 := by
  let H : QMatrix 1 1 := pauliXZ a b
  let u : ℂ := -(Complex.I * (t : ℂ) / 2)
  have hsq : H * H = (a ^ 2 + b ^ 2) • (1 : QMatrix 1 1) := pauliXZ_sq a b
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · refine ⟨1, u, ?_, by rw [hab]; ring⟩
    rw [opug_eq_exp]
    have hpow0 : ∀ n : ℕ, 2 ≤ n → (u • H) ^ n = 0 := by
      intro n hn
      have h2 : (u • H) ^ 2 = 0 := by
        rw [sq, smul_mul_smul_comm, hsq, hab, zero_smul, smul_zero]
      rw [show n = 2 + (n - 2) by omega, pow_add, h2, zero_mul]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    change ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ • (u • H) ^ n) =
      (1 : ℂ) • (1 : QMatrix 1 1) + u • H
    rw [tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [hpow0 n hn, smul_zero])]
    simp [Finset.sum_range_succ]
  · let w : ℂ := Complex.exp (Complex.log (a ^ 2 + b ^ 2) / 2)
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_sq : w ^ 2 = a ^ 2 + b ^ 2 := by
      rw [show w = Complex.exp (Complex.log (a ^ 2 + b ^ 2) / 2) from rfl, ← Complex.exp_nat_mul]
      have h2 : (2 : ℕ) * (Complex.log (a ^ 2 + b ^ 2) / 2) = Complex.log (a ^ 2 + b ^ 2) := by
        push_cast; ring
      rw [h2, Complex.exp_log hab]
    let Pp : QMatrix 1 1 := ((2 : ℂ)⁻¹) • ((1 : QMatrix 1 1) + w⁻¹ • H)
    let Pm : QMatrix 1 1 := ((2 : ℂ)⁻¹) • ((1 : QMatrix 1 1) - w⁻¹ • H)
    have hH2 : (w⁻¹ • H) * (w⁻¹ • H) = (1 : QMatrix 1 1) := by
      rw [smul_mul_smul_comm, hsq, smul_smul, ← hw_sq]
      have h1 : w⁻¹ * w⁻¹ * w ^ 2 = 1 := by field_simp [hw_ne]
      rw [h1, one_smul]
    have hPp2 : Pp * Pp = Pp := by
      simp only [Pp, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one, hH2]
      ext y x
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hPm2 : Pm * Pm = Pm := by
      simp only [Pm, smul_mul_smul_comm, mul_sub, sub_mul, one_mul, mul_one, hH2]
      ext y x
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hPpPm : Pp * Pm = 0 := by
      simp only [Pp, Pm, smul_mul_smul_comm, mul_sub, add_mul, one_mul, mul_one, hH2]
      ext y x
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    have hPmPp : Pm * Pp = 0 := by
      simp only [Pp, Pm, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hH2]
      ext y x
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    have hH_split : u • H = (u * w) • Pp + (-(u * w)) • Pm := by
      ext y x
      simp only [Pp, Pm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp [hw_ne]
      ring
    have hcomm : Commute ((u * w) • Pp) ((-(u * w)) • Pm) := by
      rw [Commute, SemiconjBy, smul_mul_smul_comm, hPpPm, smul_zero, smul_mul_smul_comm, hPmPp,
        smul_zero]
    refine ⟨Complex.cosh (u * w), Complex.sinh (u * w) / w, ?_, ?_⟩
    · rw [opug_eq_exp, hH_split, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent hPp2,
        exp_smul_idempotent hPm2]
      have hmul :
          ((1 : QMatrix 1 1) + (Complex.exp (u * w) - 1) • Pp) *
            ((1 : QMatrix 1 1) + (Complex.exp (-(u * w)) - 1) • Pm) =
          (1 : QMatrix 1 1) + (Complex.exp (u * w) - 1) • Pp +
            (Complex.exp (-(u * w)) - 1) • Pm := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hPpPm,
          smul_zero, add_zero]
        abel
      rw [hmul]
      ext y x
      simp only [H, Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.cosh, Complex.sinh]
      field_simp [hw_ne]
      ring
    · rw [← hw_sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne)]
      exact Complex.cosh_sq_sub_sinh_sq (u * w)

/-- Controlled single-qubit identity diagram (`zBox 1 0 1 ⊗ id`): maps `|0, x⟩ ↦ |x⟩` and
`|1, x⟩ ↦ |x⟩`. -/
def ctrlIdDiag : ZXWDiag (1 + 1) 1 :=
  ((ZXWDiag.zBox 1 0 1).tens ZXWDiag.id).cast rfl (Nat.zero_add 1)

/-- `ctrlIdDiag` is a controlled matrix for the single-qubit identity `(1 : QMatrix 1 1)`. -/
theorem isControlledMatrix_ctrlIdDiag : IsControlledMatrix (1 : QMatrix 1 1) ctrlIdDiag := by
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, ctrlIdDiag, interp_cast, qCast_apply, interp_tens, qKron_apply,
      interp_zBox, zBoxMatrix_apply, interp_id, Matrix.one_apply, Matrix.one_apply]
    simp only [IsEmpty.forall_iff, true_and, Fin.forall_fin_one, splitBits_symm_castAdd,
      splitBits_symm_natAdd, Fin.cast_refl, id_eq]
    have h1 : (fun j : Fin 1 ↦ y (Fin.natAdd 0 j)) = y := by
      funext j; congr 1; exact Fin.ext (by simp)
    rw [h1]
    simp
  · ext y x
    rw [interp_applyCtrl1, ctrlIdDiag, interp_cast, qCast_apply, interp_tens, qKron_apply,
      interp_zBox, zBoxMatrix_apply, interp_id, Matrix.one_apply, Matrix.one_apply]
    simp only [IsEmpty.forall_iff, true_and, Fin.forall_fin_one, splitBits_symm_castAdd,
      splitBits_symm_natAdd, Fin.cast_refl, id_eq]
    have h1 : (fun j : Fin 1 ↦ y (Fin.natAdd 0 j)) = y := by
      funext j; congr 1; exact Fin.ext (by simp)
    rw [h1]
    simp

/-- Example 7.1: ZXW Hamiltonian exponential
diagram representing `s₀ I + s₁ (a X + b Z)`. -/
noncomputable def extractionHamiltonianDiag (a b s₀ s₁ : ℂ) : ZXWDiag 1 1 :=
  applyCtrl1 (ctrlMatrixSum ![s₀, s₁] ![ctrlIdDiag, ctrlPauliSumDiag ![a, b] ![![.X], ![.Z]]])

/-- Exact semantics of `extractionHamiltonianDiag`: evaluates to `s₀ I + s₁ (a X + b Z)`. -/
theorem interp_extractionHamiltonianDiag (a b s₀ s₁ : ℂ) :
    (extractionHamiltonianDiag a b s₀ s₁).interp =
      s₀ • (1 : QMatrix 1 1) + s₁ • pauliXZ a b := by
  have hH : ∑ i : Fin 2, ![a, b] i • pauliStringMatrix (![![.X], ![.Z]] i) = pauliXZ a b := by
    rw [Fin.sum_univ_two]
    ext y x
    simp only [pauliXZ, pauliStringMatrix_eq_qTensorPi, qTensorPi_apply, Fin.prod_univ_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      PauliOp.toMatrix_X, PauliOp.toMatrix_Z]
    have h1 : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ by rw [Fin.eq_zero i]
    have h2 : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
    rw [h1, h2]
  have hctrlH : IsControlledMatrix (pauliXZ a b) (ctrlPauliSumDiag ![a, b] ![![.X], ![.Z]]) := by
    rw [← hH]
    exact isControlledMatrix_ctrlPauliSumDiag ![a, b] ![![.X], ![.Z]]
  have hsum := (isControlledMatrix_ctrlMatrixSum ![s₀, s₁] ![(1 : QMatrix 1 1), pauliXZ a b]
    ![ctrlIdDiag, ctrlPauliSumDiag ![a, b] ![![.X], ![.Z]]] (fun i ↦ by
      fin_cases i
      · exact isControlledMatrix_ctrlIdDiag
      · exact hctrlH)).applyCtrl1
  rw [extractionHamiltonianDiag, hsum, Fin.sum_univ_two]
  rfl

/-! ### Exact 1-Qubit ZXW Circuit Extraction for All Complex `a, b ∈ ℂ` -/

/-- Upper-triangular shear gate `[[1, c], [0, 1]]` built from `triangle` and `zBox 1 1`. -/
noncomputable def upperShearDiag (c : ℂ) : ZXWDiag 1 1 :=
  if c = 0 then ZXWDiag.id
  else (ZXWDiag.zBox 1 1 c⁻¹).comp (triangle.comp (ZXWDiag.zBox 1 1 c))

/-- Exact semantics of `upperShearDiag c`. -/
theorem interp_upperShearDiag (c : ℂ) (y x : Fin 1 → Bool) :
    (upperShearDiag c).interp y x =
      match y 0, x 0 with
      | false, false => 1
      | false, true  => c
      | true,  false => 0
      | true,  true  => 1 := by
  by_cases hc : c = 0
  · subst hc
    simp only [upperShearDiag, ↓reduceIte, interp_id, Matrix.one_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
  · simp only [upperShearDiag, hc, ↓reduceIte, interp_comp, Matrix.mul_apply, sum_fin1_bool,
      interp_zBox, zBoxMatrix_apply, interp_triangle, Fin.forall_fin_one]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hc]

/-- Lower-triangular shear gate `[[1, 0], [c, 1]]` built from `triangleT` and `zBox 1 1`. -/
noncomputable def lowerShearDiag (c : ℂ) : ZXWDiag 1 1 :=
  if c = 0 then ZXWDiag.id
  else (ZXWDiag.zBox 1 1 c).comp (triangleT.comp (ZXWDiag.zBox 1 1 c⁻¹))

/-- Exact semantics of `lowerShearDiag c`. -/
theorem interp_lowerShearDiag (c : ℂ) (y x : Fin 1 → Bool) :
    (lowerShearDiag c).interp y x =
      match y 0, x 0 with
      | false, false => 1
      | false, true  => 0
      | true,  false => c
      | true,  true  => 1 := by
  by_cases hc : c = 0
  · subst hc
    simp only [lowerShearDiag, ↓reduceIte, interp_id, Matrix.one_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
  · simp only [lowerShearDiag, hc, ↓reduceIte, interp_comp, Matrix.mul_apply, sum_fin1_bool,
      interp_zBox, zBoxMatrix_apply, interp_triangleT, Fin.forall_fin_one]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hc]

/-- Extracted 1-qubit ZXW gate-sequence circuit for any symmetric `SL(2, ℂ)` matrix
`[[u, v], [v, z]]` (`u z - v² = 1`), built solely from sequential composition of 1-qubit ZXW gates
(`zBox 1 1`, `triangle`, `triangleT`, `pauliXDiag`) and a scalar factor. -/
noncomputable def extractedComplexCircuitDiag (u v z : ℂ) : ZXWDiag 1 1 :=
  if u ≠ 0 then
    scaleDiag u
      ((lowerShearDiag (v / u)).comp
        ((ZXWDiag.zBox 1 1 (u ^ 2)⁻¹).comp (upperShearDiag (v / u))))
  else
    scaleDiag v ((lowerShearDiag (z / v)).comp pauliXDiag)

/-- Example 7.1 & Appendix B (Full circuit extraction for all `a, b : ℂ`):
for every complex `a, b : ℂ` and `t : ℝ`, there exist `s₀, s₁, u, v, z : ℂ` such that the
Hamiltonian exponential diagram `extractionHamiltonianDiag a b s₀ s₁` equals
`exp((-i t / 2)(a X + b Z))` and rewrites faithfully to the extracted 1-qubit ZXW circuit
`extractedComplexCircuitDiag u v z`. -/
theorem exists_complex_circuit_extraction (a b : ℂ) (t : ℝ) :
    ∃ s₀ s₁ u v z : ℂ,
      (extractionHamiltonianDiag a b s₀ s₁).interp = opug (pauliXZ a b) t ∧
      (extractedComplexCircuitDiag u v z).interp =
        (extractionHamiltonianDiag a b s₀ s₁).interp := by
  rcases exists_exp_pauliXZ_closed_form a b t with ⟨s₀, s₁, hexp, hdet⟩
  let u : ℂ := s₀ + s₁ * b
  let v : ℂ := s₁ * a
  let z : ℂ := s₀ - s₁ * b
  have huvz : u * z - v ^ 2 = 1 := by
    have : u * z - v ^ 2 = s₀ ^ 2 - s₁ ^ 2 * (a ^ 2 + b ^ 2) := by
      simp only [u, v, z]; ring
    rw [this, hdet]
  refine ⟨s₀, s₁, u, v, z, by rw [interp_extractionHamiltonianDiag, hexp], ?_⟩
  rw [interp_extractionHamiltonianDiag]
  ext y x
  by_cases hu : u ≠ 0
  · rw [extractedComplexCircuitDiag, ite_eq_left hu]
    simp only [interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_comp, Matrix.mul_apply,
      sum_fin1_bool, interp_lowerShearDiag, interp_zBox, zBoxMatrix_apply, interp_upperShearDiag,
      Fin.forall_fin_one, pauliXZ, Matrix.add_apply, Matrix.one_apply, interp_pauliXDiag,
      interp_pauliZDiag]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp only [hy, hx, hyx, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_false, Bool.not_true, true_and, false_and, mul_zero, add_zero,
      zero_add, mul_one]
    · simp only [u]
    · simp only [v]; field_simp [hu]; ring
    · simp only [v]; field_simp [hu]
    · have hz_eq : z = (1 + v ^ 2) / u := by
        rw [eq_div_iff hu]
        linear_combination huvz
      have hsub : s₀ + s₁ * (b * -1) = z := by simp only [z]; ring
      rw [hsub, hz_eq]
      field_simp [hu]
      ring
  · rw [extractedComplexCircuitDiag, ite_eq_right hu]
    push Not at hu
    have hv_ne : v ≠ 0 := by
      intro hv
      rw [hu, hv] at huvz
      norm_num at huvz
    simp only [interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_comp, Matrix.mul_apply,
      sum_fin1_bool, interp_lowerShearDiag, interp_pauliXDiag, pauliXZ, Matrix.add_apply,
      Matrix.one_apply, interp_pauliZDiag]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp only [hy, hx, hyx, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_false, Bool.not_true, mul_zero, add_zero, zero_add, mul_one]
    · linear_combination -hu
    · simp only [v]
    · simp only [v]
    · have hsub : s₀ + s₁ * (b * -1) = z := by simp only [z]; ring
      rw [hsub]
      field_simp [hv_ne]

/-! ### Pure-Unitary Quantum Circuit Extraction for Real Hermitian `H = a X + b Z` (`a, b ∈ ℝ`) -/

/-- Standard 1-qubit `X`-rotation gate `R_x(θ) = exp((-i θ / 2) X)` in ZXW calculus. -/
noncomputable def rxGate (θ : ℝ) : ZXWDiag 1 1 :=
  scaleDiag (Complex.exp (-(Complex.I * (θ : ℂ) / 2))) (redSpider 1 1 θ)

/-- Standard 1-qubit `Z`-rotation gate `R_z(θ) = exp((-i θ / 2) Z)` in ZXW calculus. -/
noncomputable def rzGate (θ : ℝ) : ZXWDiag 1 1 :=
  scaleDiag (Complex.exp (-(Complex.I * (θ : ℂ) / 2))) (greenSpider 1 1 θ)

/-- Exact matrix entries of `rxGate θ`: `[[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
theorem interp_rxGate (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxGate θ).interp y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [rxGate, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_redSpider, xorBits_one,
    xorBits_one]
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (1 + 1)) = (2 : ℂ)⁻¹ := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, sq, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  have hcos : Complex.exp (-(Complex.I * (θ : ℂ) / 2)) *
      ((2 : ℂ)⁻¹ * (1 + Complex.exp (Complex.I * (θ : ℂ)))) = (Real.cos (θ / 2) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [show Complex.exp (-(Complex.I * (θ : ℂ) / 2)) *
        ((2 : ℂ)⁻¹ * (1 + Complex.exp (Complex.I * (θ : ℂ)))) =
        (Complex.exp (-(Complex.I * (θ : ℂ) / 2)) +
          Complex.exp (-(Complex.I * (θ : ℂ) / 2)) * Complex.exp (Complex.I * (θ : ℂ))) / 2 by
      ring]
    rw [← Complex.exp_add]
    congr 1
    rw [add_comm]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hsin : Complex.exp (-(Complex.I * (θ : ℂ) / 2)) *
      ((2 : ℂ)⁻¹ * (1 - Complex.exp (Complex.I * (θ : ℂ)))) =
      -Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [show Complex.exp (-(Complex.I * (θ : ℂ) / 2)) *
        ((2 : ℂ)⁻¹ * (1 - Complex.exp (Complex.I * (θ : ℂ)))) =
        (Complex.exp (-(Complex.I * (θ : ℂ) / 2)) -
          Complex.exp (-(Complex.I * (θ : ℂ) / 2)) * Complex.exp (Complex.I * (θ : ℂ))) / 2 by
      ring]
    rw [← Complex.exp_add]
    have h1 : -Complex.I * ((Complex.exp (-(θ / 2) * Complex.I) -
        Complex.exp (θ / 2 * Complex.I)) * Complex.I / 2) =
        (Complex.exp (-(θ / 2) * Complex.I) - Complex.exp (θ / 2 * Complex.I)) / 2 := by
      have hi : -Complex.I * Complex.I = 1 := by
        rw [neg_mul, Complex.I_mul_I, neg_neg]
      calc -Complex.I * ((Complex.exp (-(θ / 2) * Complex.I) -
              Complex.exp (θ / 2 * Complex.I)) * Complex.I / 2)
          = (-Complex.I * Complex.I) * (Complex.exp (-(θ / 2) * Complex.I) -
              Complex.exp (θ / 2 * Complex.I)) / 2 := by ring
        _ = (Complex.exp (-(θ / 2) * Complex.I) - Complex.exp (θ / 2 * Complex.I)) / 2 := by
              rw [hi, one_mul]
    rw [h1]
    congr 1
    congr 1
    · congr 1; ring
    · congr 1; ring
  cases y 0 <;> cases x 0 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    mul_one, mul_neg, neg_neg, ← sub_eq_add_neg]
  · exact hcos
  · exact hsin
  · exact hsin
  · exact hcos

/-- `rzGate θ` equals `opug pauliZDiag.interp θ = exp((-i θ / 2) Z)`. -/
theorem interp_rzGate_eq_opug (θ : ℝ) : (rzGate θ).interp = opug pauliZDiag.interp θ := by
  let d : (Fin 1 → Bool) → ℂ := fun x ↦ if x 0 then (-1 : ℂ) else 1
  have hZ : pauliZDiag.interp = Matrix.diagonal d := by
    ext y x
    rw [interp_pauliZDiag, Matrix.diagonal_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp [d, hyx, hy, hx]
  rw [opug_eq_exp, hZ, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext y x
  rw [rzGate, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_greenSpider,
    Matrix.diagonal_apply]
  have hyx : y = x ↔ y 0 = x 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, Fin.forall_fin_one]
    rw [Pi.exp_def]
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
    dsimp only [d]
    cases y 0
    · simp only [Bool.false_eq_true, true_and, false_and, ↓reduceIte, add_zero, mul_one]
    · simp only [Bool.true_eq_false, true_and, false_and, ↓reduceIte, zero_add]
      rw [← Complex.exp_add]
      congr 1; ring
  · simp only [h, ↓reduceIte, Fin.forall_fin_one]
    have hne : y 0 ≠ x 0 := fun h0 ↦ h (hyx.mpr h0)
    cases hy : y 0 <;> cases hx : x 0 <;> simp_all

/-- Pure-unitary 1-qubit ZXW circuit `S · R_x(φ) · R_z(θ) · R_x(-φ) · S†` (five standard quantum
gates realizing `R_y(φ) · R_z(θ) · R_y(-φ)`). -/
noncomputable def extractedUnitaryCircuitDiag (φ θ : ℝ) : ZXWDiag 1 1 :=
  sGate.comp ((rxGate φ).comp ((rzGate θ).comp ((rxGate (-φ)).comp sDagGate)))

/-- Example 7.1 (Pure-unitary quantum circuit extraction for real Hermitian `H = a X + b Z`):
for all real `a, b, t : ℝ`, there exist angles `φ, θ : ℝ` such that the 5-gate unitary ZXW circuit
`S · R_x(φ) · R_z(θ) · R_x(-φ) · S†` equals `exp((-i t / 2)(a X + b Z))`. -/
theorem exists_unitary_circuit_extraction (a b : ℝ) (t : ℝ) :
    ∃ φ θ : ℝ,
      (extractedUnitaryCircuitDiag φ θ).interp = opug (pauliXZ (a : ℂ) (b : ℂ)) t := by
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · have hsq : a ^ 2 + b ^ 2 = 0 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)
      rw [show Real.sqrt (a ^ 2 + b ^ 2) = r from rfl, hr] at this
      linarith
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    refine ⟨0, 0, ?_⟩
    rw [ha, hb]
    have hH0 : pauliXZ (0 : ℂ) (0 : ℂ) = 0 := by simp [pauliXZ]
    rw [Complex.ofReal_zero, hH0, opug_zero_ham]
    have hrx0 : (rxGate 0).interp = (1 : QMatrix 1 1) := by
      ext y x
      rw [interp_rxGate, Matrix.one_apply]
      have hyx : y = x ↔ y 0 = x 0 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; rw [Fin.eq_zero i]; exact h
      cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
    have hrz0 : (rzGate 0).interp = (1 : QMatrix 1 1) := by
      rw [interp_rzGate_eq_opug, opug_zero]
    rw [extractedUnitaryCircuitDiag, interp_comp, interp_comp, interp_comp, interp_comp,
      neg_zero, hrx0, hrz0, one_mul, one_mul, one_mul]
    ext y x
    rw [Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
    simp only [interp_sGate, interp_sDagGate]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    let z : ℂ := (b : ℂ) + (a : ℂ) * Complex.I
    have hznorm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      congr 1; ring
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hznorm
      exact hr hznorm.symm
    let φ : ℝ := Complex.arg z
    have hcosφ : Real.cos φ = b / r := by
      rw [← hznorm, Complex.cos_arg hz_ne]
      simp [z]
    have hsinφ : Real.sin φ = a / r := by
      rw [← hznorm, Complex.sin_arg]
      simp [z]
    refine ⟨φ, r * t, ?_⟩
    let Ry : QMatrix 1 1 := sGate.interp * (rxGate φ).interp * sDagGate.interp
    let RyInv : QMatrix 1 1 := sGate.interp * (rxGate (-φ)).interp * sDagGate.interp
    have hRy_entry : ∀ y x : Fin 1 → Bool,
        Ry y x = match y 0, x 0 with
          | false, false => (Real.cos (φ / 2) : ℂ)
          | false, true  => -(Real.sin (φ / 2) : ℂ)
          | true,  false => (Real.sin (φ / 2) : ℂ)
          | true,  true  => (Real.cos (φ / 2) : ℂ) := fun y x ↦ by
      simp only [Ry, Matrix.mul_apply, sum_fin1_bool, interp_sGate, interp_sDagGate, interp_rxGate]
      cases y 0 <;> cases x 0 <;>
        simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> ring_nf <;>
        simp [Complex.I_sq]
    have hRyInv_entry : ∀ y x : Fin 1 → Bool,
        RyInv y x = match y 0, x 0 with
          | false, false => (Real.cos (φ / 2) : ℂ)
          | false, true  => (Real.sin (φ / 2) : ℂ)
          | true,  false => -(Real.sin (φ / 2) : ℂ)
          | true,  true  => (Real.cos (φ / 2) : ℂ) := fun y x ↦ by
      simp only [RyInv, Matrix.mul_apply, sum_fin1_bool, interp_sGate, interp_sDagGate,
        interp_rxGate, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      cases y 0 <;> cases x 0 <;>
        simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> ring_nf <;>
        simp [Complex.I_sq]
    have hinv1 : Ry * RyInv = (1 : QMatrix 1 1) := by
      ext y x
      rw [Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
      simp only [hRy_entry, hRyInv_entry]
      have hyx : y = x ↔ y 0 = x 0 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; rw [Fin.eq_zero i]; exact h
      have hpyth : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
      cases hy : y 0 <;> cases hx : x 0 <;> simp only [hyx, hy, hx, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false]
      · linear_combination hpyth
      · ring
      · ring
      · linear_combination hpyth
    have hinv2 : RyInv * Ry = (1 : QMatrix 1 1) := by
      ext y x
      rw [Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
      simp only [hRy_entry, hRyInv_entry]
      have hyx : y = x ↔ y 0 = x 0 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; rw [Fin.eq_zero i]; exact h
      have hpyth : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
      cases hy : y 0 <;> cases hx : x 0 <;> simp only [hyx, hy, hx, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false]
      · linear_combination hpyth
      · ring
      · ring
      · linear_combination hpyth
    have hconjZ : Ry * ((r : ℂ) • pauliZDiag.interp) * RyInv = pauliXZ (a : ℂ) (b : ℂ) := by
      ext y x
      rw [Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool,
        sum_fin1_bool]
      simp only [hRy_entry, hRyInv_entry, Matrix.smul_apply, smul_eq_mul, interp_pauliZDiag,
        pauliXZ, Matrix.add_apply, interp_pauliXDiag]
      have hcos2 : (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 = (b / r : ℝ) := by
        rw [← hcosφ]
        have h := Real.cos_two_mul' (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at h
        exact_mod_cast h.symm
      have hsin2 : 2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) = (a / r : ℝ) := by
        rw [← hsinφ]
        have h := Real.sin_two_mul (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at h
        exact_mod_cast h.symm
      have hrb : (r : ℂ) * ((b / r : ℝ) : ℂ) = (b : ℂ) := by
        rw [Complex.ofReal_div]
        have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        field_simp [hne]
      have hra : (r : ℂ) * ((a / r : ℝ) : ℂ) = (a : ℂ) := by
        rw [Complex.ofReal_div]
        have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        field_simp [hne]
      cases y 0 <;> cases x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_false, Bool.not_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      · calc (Real.cos (φ / 2) : ℂ) * (r : ℂ) * (Real.cos (φ / 2) : ℂ) +
              -(Real.sin (φ / 2) : ℂ) * ((r : ℂ) * (-1)) * (-(Real.sin (φ / 2) : ℂ))
            = (r : ℂ) * ((Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2) := by ring
          _ = (b : ℂ) := by rw [hcos2, hrb]
      · calc (Real.cos (φ / 2) : ℂ) * (r : ℂ) * (Real.sin (φ / 2) : ℂ) +
              -(Real.sin (φ / 2) : ℂ) * ((r : ℂ) * (-1)) * (Real.cos (φ / 2) : ℂ)
            = (r : ℂ) * (2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) := by ring
          _ = (a : ℂ) := by rw [hsin2, hra]
      · calc (Real.sin (φ / 2) : ℂ) * (r : ℂ) * (Real.cos (φ / 2) : ℂ) +
              (Real.cos (φ / 2) : ℂ) * ((r : ℂ) * (-1)) * (-(Real.sin (φ / 2) : ℂ))
            = (r : ℂ) * (2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) := by ring
          _ = (a : ℂ) := by rw [hsin2, hra]
      · calc (Real.sin (φ / 2) : ℂ) * (r : ℂ) * (Real.sin (φ / 2) : ℂ) +
              (Real.cos (φ / 2) : ℂ) * ((r : ℂ) * (-1)) * (Real.cos (φ / 2) : ℂ)
            = -((r : ℂ) * ((Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2)) := by ring
          _ = (b : ℂ) * (-1) := by rw [hcos2, hrb]; ring
    have hs_comm_rz : sDagGate.interp * (rzGate (r * t)).interp * sGate.interp =
        (rzGate (r * t)).interp := by
      ext y x
      rw [Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool,
        sum_fin1_bool]
      simp only [interp_sDagGate, interp_sGate, rzGate, interp_scaleDiag, Matrix.smul_apply,
        smul_eq_mul, interp_greenSpider, Fin.forall_fin_one]
      cases y 0 <;> cases x 0 <;>
        simp only [and_self, and_true, and_false, ↓reduceIte, Bool.true_eq_false,
          Bool.false_eq_true] <;> ring_nf; simp [Complex.I_sq]
    have hcirc_eq : (extractedUnitaryCircuitDiag φ (r * t)).interp =
        Ry * (rzGate (r * t)).interp * RyInv := by
      have h1 : (extractedUnitaryCircuitDiag φ (r * t)).interp =
          sGate.interp * (rxGate φ).interp * (rzGate (r * t)).interp *
            (rxGate (-φ)).interp * sDagGate.interp := by
        simp only [extractedUnitaryCircuitDiag, interp_comp, Matrix.mul_assoc]
      conv_lhs => rw [h1, ← hs_comm_rz]
      simp only [Ry, RyInv, Matrix.mul_assoc]
    rw [hcirc_eq, interp_rzGate_eq_opug]
    let U : (QMatrix 1 1)ˣ := ⟨Ry, RyInv, hinv1, hinv2⟩
    have hU_conj : (-(Complex.I * (t : ℂ) / 2)) • pauliXZ (a : ℂ) (b : ℂ) =
        (U : QMatrix 1 1) * ((-(Complex.I * ((r * t : ℝ) : ℂ) / 2)) • pauliZDiag.interp) *
          ((U⁻¹ : (QMatrix 1 1)ˣ) : QMatrix 1 1) := by
      rw [← hconjZ]
      change (-(Complex.I * (t : ℂ) / 2)) • (Ry * ((r : ℂ) • pauliZDiag.interp) * RyInv) =
        Ry * ((-(Complex.I * ((r * t : ℝ) : ℂ) / 2)) • pauliZDiag.interp) * RyInv
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 2
      push_cast
      ring
    rw [opug_eq_exp, opug_eq_exp, hU_conj, Matrix.exp_units_conj U]
    rfl

end ZXWDiag

end Papers.arxiv_2212_04462
