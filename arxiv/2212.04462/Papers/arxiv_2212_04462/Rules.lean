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

public import Papers.arxiv_2212_04462.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# ZXW Calculus: Soundness of the 18 Rewriting Rules (Section 2.3)

This module proves semantic soundness of all 18 rewriting rules `(S1)`–`(Wdc)` and vertical-flip
invariance from Section 2.3 of `arXiv:2212.04462`, plus the reusable two-wire copy-and-interleave
gadget `copyInterleave2`.

## Main definitions

- `ZXWDiag.copyInterleave2`: two-wire green copy followed by middle wire swap
  `|x₀, x₁⟩ ↦ |x₀, x₁, x₀, x₁⟩`.

## Main results

- `rule_transpose_congr`: vertical flip preserves diagram semantics.
- `rule_S1_zBox_fuse` through `rule_Wdc_w1to2_decomp`: semantic soundness of all 18 rules
  `(S1)`, `(S2)`, `(S3)`, `(Ept)`, `(B1)`, `(B2)`, `(B3)`, `(Brk)`, `(Bas0)`, `(Bas1)`, `(Suc)`,
  `(Inv)`, `(Zero)`, `(EU)`, `(Sym)`, `(Aso)`, `(Pcy)`, and `(Wdc)`.
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Vertical-flip congruence (Section 2.3): any semantic equality persists under `transpose`. -/
theorem rule_transpose_congr {n m : ℕ} {d₁ d₂ : ZXWDiag n m} (h : d₁.interp = d₂.interp) :
    d₁.transpose.interp = d₂.transpose.interp := by
  rw [interp_transpose, interp_transpose, h]

/-- Reusable two-wire green copy followed by middle swap: `|x₀, x₁⟩ ↦ |x₀, x₁, x₀, x₁⟩`. -/
def copyInterleave2 : ZXWDiag 2 4 :=
  (permDiag (Equiv.swap (1 : Fin 4) (2 : Fin 4))).comp
    ((ZXWDiag.zBox 1 2 1).tens (ZXWDiag.zBox 1 2 1))

theorem interp_copyInterleave2 (u : Fin 4 → Bool) (x : Fin 2 → Bool) :
    copyInterleave2.interp u x = if u = ![x 0, x 1, x 0, x 1] then 1 else 0 := by
  rw [copyInterleave2, interp_permDiag_comp, interp_tens, qKron_apply, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply]
  have hiff : u = ![x 0, x 1, x 0, x 1] ↔
      u 0 = x 0 ∧ u 1 = x 1 ∧ u 2 = x 0 ∧ u 3 = x 1 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨a, b, c, d⟩; funext i; fin_cases i <;> simpa
  have hu0 : (u ∘ Equiv.swap (1 : Fin 4) 2) (Fin.castAdd 2 (0 : Fin 2)) = u 0 := by
    change u (Equiv.swap (1 : Fin 4) 2 0) = u 0
    rw [show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide]
  have hu1 : (u ∘ Equiv.swap (1 : Fin 4) 2) (Fin.castAdd 2 (1 : Fin 2)) = u 2 := by
    change u (Equiv.swap (1 : Fin 4) 2 1) = u 2
    rw [show Equiv.swap (1 : Fin 4) 2 1 = 2 by decide]
  have hu2 : (u ∘ Equiv.swap (1 : Fin 4) 2) (Fin.natAdd 2 (0 : Fin 2)) = u 1 := by
    change u (Equiv.swap (1 : Fin 4) 2 2) = u 1
    rw [show Equiv.swap (1 : Fin 4) 2 2 = 1 by decide]
  have hu3 : (u ∘ Equiv.swap (1 : Fin 4) 2) (Fin.natAdd 2 (1 : Fin 2)) = u 3 := by
    change u (Equiv.swap (1 : Fin 4) 2 3) = u 3
    rw [show Equiv.swap (1 : Fin 4) 2 3 = 3 by decide]
  simp only [Fin.forall_fin_two, Fin.forall_fin_one, hu0, hu1, hu2, hu3, hiff]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases u 0 <;> cases u 1 <;>
    cases u 2 <;> cases u 3 <;> simp [hx0, hx1]

/-- Rule `(S1)`: General green box spider fusion along `k ≥ 1` shared wires. -/
theorem rule_S1_zBox_fuse {n k m : ℕ} (hk : 1 ≤ k) (a b : ℂ) :
    ((ZXWDiag.zBox k m a).comp (ZXWDiag.zBox n k b)).interp =
      (ZXWDiag.zBox n m (a * b)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply]
  rw [interp_zBox (n := n) (m := m) (a := a * b), zBoxMatrix_apply]
  have hne_ft : (fun _ : Fin k ↦ false) ≠ (fun _ : Fin k ↦ true) := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    exact Bool.false_ne_true this
  have hterm : ∀ z : Fin k → Bool,
      (ZXWDiag.zBox k m a).interp y z * (ZXWDiag.zBox n k b).interp z x =
      (if z = fun _ ↦ false then
        (if (∀ i, y i = false) ∧ (∀ j, x j = false) then (1 : ℂ) else 0) else 0) +
      (if z = fun _ ↦ true then
        (if (∀ i, y i = true) ∧ (∀ j, x j = true) then a * b else 0) else 0) := by
    intro z
    rw [interp_zBox, interp_zBox, zBoxMatrix_apply, zBoxMatrix_apply]
    by_cases hz0 : z = fun _ ↦ false
    · subst hz0
      have hnt : ¬∀ j : Fin k, (false : Bool) = true := fun h ↦
        Bool.false_ne_true (h ⟨0, by omega⟩)
      simp only [implies_true, and_true, hnt, and_false, hne_ft, ↓reduceIte, add_zero]
      by_cases hy : ∀ i, y i = false <;> by_cases hx : ∀ j, x j = false <;>
        simp [hy, hx]
    · by_cases hz1 : z = fun _ ↦ true
      · subst hz1
        have hnf : ¬∀ j : Fin k, (true : Bool) = false := fun h ↦
          Bool.false_ne_true (h ⟨0, by omega⟩).symm
        simp only [implies_true, and_true, hnf, and_false, hz0, ↓reduceIte, zero_add]
        by_cases hy : ∀ i, y i = true <;> by_cases hx : ∀ j, x j = true <;>
          simp [hy, hx]
      · have hnf : ¬∀ j, z j = false := fun h ↦ hz0 (funext h)
        have hnt : ¬∀ j, z j = true := fun h ↦ hz1 (funext h)
        simp only [hz0, hz1, hnf, hnt, and_false, ↓reduceIte, add_zero, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (fun _ : Fin k ↦ false),
    Finset.sum_ite_eq' Finset.univ (fun _ : Fin k ↦ true)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Rule `(S2)`: Phaseless 1-to-1 green box spider is the identity wire. -/
theorem rule_S2_zBox_id : (ZXWDiag.zBox 1 1 1).interp = ZXWDiag.id.interp := by
  ext y x
  rw [interp_zBox, zBoxMatrix_apply, interp_id, Matrix.one_apply]
  have hyx : y = x ↔ y 0 = x 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Fin.forall_fin_one, hyx, hy, hx]

/-- Rule `(S3)` (cap): Phaseless 0-to-2 green spider equals the cap. -/
theorem rule_S3_cap : (ZXWDiag.zBox 0 2 1).interp = ZXWDiag.cap.interp := by
  ext y x
  rw [interp_zBox, zBoxMatrix_apply, interp_cap, capMatrix_apply]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp [Fin.forall_fin_two, IsEmpty.forall_iff, hy0, hy1]

/-- Rule `(S3)` (cup): Phaseless 2-to-0 green spider equals the cup. -/
theorem rule_S3_cup : (ZXWDiag.zBox 2 0 1).interp = ZXWDiag.cup.interp := by
  ext y x
  rw [interp_zBox, zBoxMatrix_apply, interp_cup, cupMatrix_apply]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [Fin.forall_fin_two, IsEmpty.forall_iff, hx0, hx1]

/-- Rule `(Ept)`: Composing `⟨0|` with any 1-output green box `|0⟩ + a|1⟩` gives the empty
diagram (scalar `1`). -/
theorem rule_Ept_bra0_zBox (a : ℂ) :
    (bra0.comp (ZXWDiag.zBox 0 1 a)).interp = ZXWDiag.empty.interp := by
  ext y x
  have hy : y = x := funext fun i ↦ Fin.elim0 i
  subst hy
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_bra0, interp_bra0, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply, interp_empty, Matrix.one_apply_eq]
  simp [IsEmpty.forall_iff]

/-- Rule `(B1)` (green copy of pink `|0⟩`): `Z_box(1, m, a) ∘ |0⟩ = |0⟩^{⊗m}`. -/
theorem rule_B1_zBox_copy_ket0 (m : ℕ) (a : ℂ) :
    ((ZXWDiag.zBox 1 m a).comp ket0).interp = (ket0N m).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_ket0, interp_ket0, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply, interp_ket0N]
  simp

/-- Rule `(B1)` (pink copy of green `|+⟩`): `P(1, 2, 0) ∘ (|0⟩ + |1⟩) = (|0⟩ + |1⟩)^{⊗2}`. -/
theorem rule_B1_pink_copy_plus :
    ((pinkSpider 1 2 false).comp (ZXWDiag.zBox 0 1 1)).interp =
      ((ZXWDiag.zBox 0 1 1).tens (ZXWDiag.zBox 0 1 1)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_pinkSpider, interp_pinkSpider,
    interp_zBox, zBoxMatrix_apply, zBoxMatrix_apply, interp_tens, qKron_apply, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply, xorBits_two, xorBits_one, xorBits_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp [Fin.forall_fin_one, IsEmpty.forall_iff, hy0, hy1]

/-- Rule `(B2)`: Bialgebra rule between green and pink spiders. -/
theorem rule_B2_bialgebra :
    (((pinkSpider 2 1 false).tens (pinkSpider 2 1 false)).comp copyInterleave2).interp =
    ((ZXWDiag.zBox 1 2 1).comp (pinkSpider 2 1 false)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply]
  simp_rw [interp_copyInterleave2]
  have hlhs :
      (∑ u : Fin 4 → Bool,
        ((pinkSpider 2 1 false).tens (pinkSpider 2 1 false)).interp y u *
          (if u = ![x 0, x 1, x 0, x 1] then 1 else 0)) =
      ((pinkSpider 2 1 false).tens (pinkSpider 2 1 false)).interp y ![x 0, x 1, x 0, x 1] := by
    have : ∀ u : Fin 4 → Bool,
        ((pinkSpider 2 1 false).tens (pinkSpider 2 1 false)).interp y u *
          (if u = ![x 0, x 1, x 0, x 1] then 1 else 0) =
        if u = ![x 0, x 1, x 0, x 1] then
          ((pinkSpider 2 1 false).tens (pinkSpider 2 1 false)).interp y ![x 0, x 1, x 0, x 1]
        else 0 := fun u ↦ by by_cases hu : u = ![x 0, x 1, x 0, x 1] <;> simp [hu]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ ![x 0, x 1, x 0, x 1]]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hlhs, interp_tens, qKron_apply, interp_pinkSpider, interp_pinkSpider, xorBits_one,
    xorBits_one, xorBits_two, xorBits_two]
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_zBox, zBoxMatrix_apply,
    zBoxMatrix_apply, interp_pinkSpider, interp_pinkSpider, xorBits_one, xorBits_one, xorBits_two]
  have hy1 : y (Fin.natAdd 1 (0 : Fin 1)) = y 1 := rfl
  have hx1a : (![x 0, x 1, x 0, x 1] : Fin 4 → Bool) (Fin.natAdd 2 (0 : Fin 2)) = x 0 := rfl
  have hx1b : (![x 0, x 1, x 0, x 1] : Fin 4 → Bool) (Fin.natAdd 2 (1 : Fin 2)) = x 1 := rfl
  rw [hy1, hx1a, hx1b]
  cases hy0 : y 0 <;> cases hy1v : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [Fin.forall_fin_two, hy0, hy1v]

/-- Rule `(B3)`: Pink `π` (`|1⟩`) is copied by the green spider with scalar `a`. -/
theorem rule_B3_zBox_copy_ket1 (m : ℕ) (a : ℂ) :
    ((ZXWDiag.zBox 1 m a).comp ket1).interp = a • (ket1N m).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_ket1, interp_ket1, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply, Matrix.smul_apply, smul_eq_mul, interp_ket1N]
  by_cases h : ∀ i, y i = true <;> simp [h]

/-- Rule `(Brk)` (zero branch): feeding `|0⟩` into an input of `andGate 2` breaks the wire,
yielding `|0⟩ ∘ (⟨0| + ⟨1|)`. -/
theorem rule_Brk_and_ket0 :
    ((andGate 2).comp ((ket0.tens ZXWDiag.id).cast (Nat.zero_add 1) rfl)).interp =
      (ket0.comp (ZXWDiag.zBox 1 0 1)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_comp, Matrix.mul_apply]
  have hrhs : (∑ z : Fin 0 → Bool, ket0.interp y z * (ZXWDiag.zBox 1 0 1).interp z x) =
      ket0.interp y ![] * (ZXWDiag.zBox 1 0 1).interp ![] x := by
    rw [Fintype.sum_unique]; rfl
  rw [hrhs]
  simp only [interp_andGate, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_ket0,
    interp_id, interp_zBox, zBoxMatrix_apply, Matrix.one_apply, IsEmpty.forall_iff, true_and,
    funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp [hx0]

/-- Rule `(Brk)` (unit branch): feeding `|1⟩` into an input of `andGate 2` yields identity. -/
theorem rule_Brk_and_ket1 :
    ((andGate 2).comp ((ket1.tens ZXWDiag.id).cast (Nat.zero_add 1) rfl)).interp =
      ZXWDiag.id.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_id, Matrix.one_apply]
  simp only [interp_andGate, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_ket1,
    interp_id, Matrix.one_apply, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp [hx0]

/-- Rule `(Bas0)`: Triangle stabilizes `|0⟩`. -/
theorem rule_Bas0_triangle_ket0 : (triangle.comp ket0).interp = ket0.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_triangle, interp_triangle, interp_ket0,
    interp_ket0, interp_ket0]
  cases y 0 <;> simp

/-- Rule `(Bas1)`: Triangle maps `|1⟩` to `|+⟩ = |0⟩ + |1⟩`. -/
theorem rule_Bas1_triangle_ket1 : (triangle.comp ket1).interp = (ZXWDiag.zBox 0 1 1).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_triangle, interp_triangle, interp_ket1,
    interp_ket1, interp_zBox, zBoxMatrix_apply]
  cases hy : y 0 <;> simp [Fin.forall_fin_one, IsEmpty.forall_iff, hy]

/-- Rule `(Suc)`: Transposed triangle increments the green-box parameter by `1`. -/
theorem rule_Suc_triangleT_zBox (a : ℂ) :
    (triangleT.comp (ZXWDiag.zBox 0 1 a)).interp = (ZXWDiag.zBox 0 1 (a + 1)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_triangleT, interp_triangleT,
    interp_zBox, interp_zBox, zBoxMatrix_apply, zBoxMatrix_apply, zBoxMatrix_apply]
  cases hy : y 0
  · simp [Fin.forall_fin_one, IsEmpty.forall_iff, hy]
  · simp [Fin.forall_fin_one, IsEmpty.forall_iff, hy]; ring

/-- Rule `(Inv)` (left): `△⁻¹ ∘ △ = I`. -/
theorem rule_Inv_triangleInv_triangle :
    (triangleInv.comp triangle).interp = ZXWDiag.id.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_triangleInv, interp_triangleInv,
    interp_triangle, interp_triangle, interp_id, Matrix.one_apply]
  have hyx : y = x ↔ y 0 = x 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]

/-- Rule `(Inv)` (right): `△ ∘ △⁻¹ = I`. -/
theorem rule_Inv_triangle_triangleInv :
    (triangle.comp triangleInv).interp = ZXWDiag.id.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_triangle, interp_triangle,
    interp_triangleInv, interp_triangleInv, interp_id, Matrix.one_apply]
  have hyx : y = x ↔ y 0 = x 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]

/-- Rule `(Zero)`: Green `0`-box state equals pink `0` state `|0⟩`. -/
theorem rule_Zero_zBox_zero : (ZXWDiag.zBox 0 1 0).interp = ket0.interp := by
  ext y x
  rw [interp_zBox, zBoxMatrix_apply, interp_ket0]
  cases hy : y 0 <;> simp [Fin.forall_fin_one, IsEmpty.forall_iff, hy]

/-- Rule `(EU)`: Scalar-exact Euler decomposition of the Hadamard gate `e^{-iπ/4} S V S = H`. -/
theorem rule_EU_hadamard_euler :
    (scaleDiag (Complex.exp (-(Complex.I * ↑(Real.pi / 4))))
      (sGate.comp (vGate.comp sGate))).interp = ZXWDiag.hadamard.interp := by
  ext y x
  rw [interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_comp, interp_comp,
    Matrix.mul_apply, sum_fin1_bool]
  simp only [Matrix.mul_apply, sum_fin1_bool, interp_sGate, interp_vGate, interp_hadamard,
    hadamardMatrix_apply, Complex.ofReal_inv]
  have hexp : Complex.exp (-(Complex.I * ↑(Real.pi / 4))) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (1 - Complex.I) := by
    have harg : -(Complex.I * ↑(Real.pi / 4)) = (-(Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hinv_eq : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]
      exact Real.sq_sqrt (by norm_num)
    have hcos : Complex.cos (-(Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four, hinv_eq,
        Complex.ofReal_inv]
    have hsin : Complex.sin (-(Real.pi / 4 : ℝ) : ℂ) = -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four, hinv_eq,
        Complex.ofReal_neg, Complex.ofReal_inv]
    rw [hcos, hsin]
    ring
  rw [hexp]
  cases y 0 <;> cases x 0
  · simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero, one_mul,
      Bool.true_eq_false, zero_mul, Bool.and_self]
    calc (↑√2)⁻¹ * (1 - Complex.I) * ((1 + Complex.I) / 2)
        = (↑√2)⁻¹ * ((1 - Complex.I ^ 2) / 2) := by ring
      _ = (↑√2)⁻¹ := by rw [Complex.I_sq]; norm_num
  · simp only [↓reduceIte, mul_zero, Bool.false_eq_true, zero_add, one_mul, Bool.true_eq_false,
      zero_mul, add_zero, Bool.and_true]
    calc (↑√2)⁻¹ * (1 - Complex.I) * ((1 - Complex.I) / 2 * Complex.I)
        = (↑√2)⁻¹ * ((1 + Complex.I ^ 2) / 2 * Complex.I - Complex.I ^ 2) := by ring
      _ = (↑√2)⁻¹ := by rw [Complex.I_sq]; ring
  · simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero, zero_mul,
      Bool.true_eq_false, zero_add, Bool.and_false, one_mul]
    calc (↑√2)⁻¹ * (1 - Complex.I) * (Complex.I * ((1 - Complex.I) / 2))
        = (↑√2)⁻¹ * ((1 + Complex.I ^ 2) / 2 * Complex.I - Complex.I ^ 2) := by ring
      _ = (↑√2)⁻¹ := by rw [Complex.I_sq]; ring
  · simp only [↓reduceIte, mul_zero, Bool.false_eq_true, zero_add, zero_mul, Bool.true_eq_false,
      Bool.and_self, neg_mul, one_mul]
    calc (↑√2)⁻¹ * (1 - Complex.I) * (Complex.I * ((1 + Complex.I) / 2 * Complex.I))
        = (↑√2)⁻¹ * (Complex.I ^ 2 * ((1 - Complex.I ^ 2) / 2)) := by ring
      _ = -(↑√2)⁻¹ := by rw [Complex.I_sq]; ring

/-- Rule `(Sym)`: Symmetry of the `W` node `SWAP ∘ W = W`. -/
theorem rule_Sym_swap_w1to2 :
    (ZXWDiag.swap.comp ZXWDiag.w1to2).interp = ZXWDiag.w1to2.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_swap, swapMatrix_apply, interp_w1to2, w1to2Matrix_apply]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> simp

/-- Rule `(Aso)`: Coassociativity of the `W` node `(W ⊗ I) ∘ W = (I ⊗ W) ∘ W`. -/
theorem rule_Aso_w1to2_coassoc :
    ((ZXWDiag.w1to2.tens ZXWDiag.id).comp ZXWDiag.w1to2).interp =
      (((ZXWDiag.id.tens ZXWDiag.w1to2).comp ZXWDiag.w1to2).cast rfl (by omega)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_cast, qCast_apply, interp_comp,
    Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_tens, qKron_apply, interp_w1to2, w1to2Matrix_apply, interp_id,
    Matrix.one_apply, funext_iff, Fin.forall_fin_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hx0 : x 0 <;>
    simp [hy0, hy1, hy2, hx0]

/-- Rule `(Pcy)`: Pushing a diagonal green box `D(a)` through `W_m`
(`(D(a))^{⊗m} ∘ W_m = W_m ∘ D(a)`). -/
theorem rule_Pcy_zBox_wSpider (m : ℕ) (a : ℂ) :
    ((tensPow (ZXWDiag.zBox 1 1 a) m).comp (wSpider m)).interp =
      ((wSpider m).comp (ZXWDiag.zBox 1 1 a)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, interp_comp, Matrix.mul_apply, sum_fin1_bool]
  have hlhs :
      (∑ z : Fin m → Bool,
        (tensPow (ZXWDiag.zBox 1 1 a) m).interp y z * (wSpider m).interp z x) =
      (a ^ bitWeight y) * (wSpider m).interp y x := by
    have hdiag : ∀ z : Fin m → Bool,
        (tensPow (ZXWDiag.zBox 1 1 a) m).interp y z =
        if z = y then a ^ bitWeight y else 0 := by
      intro z
      rw [interp_tensPow, qTensorPi_apply]
      by_cases hzy : z = y
      · subst hzy
        simp only [↓reduceIte]
        have heach : ∀ i : Fin m,
            (ZXWDiag.zBox 1 1 a).interp (fun _ ↦ z i) (fun _ ↦ z i) =
            if z i = true then a else 1 := fun i ↦ by
          rw [interp_zBox, zBoxMatrix_apply]
          cases z i <;> simp
        simp_rw [heach]
        exact prod_ite_eq_pow_bitWeight z a
      · simp only [hzy, ↓reduceIte]
        have hex : ∃ i, z i ≠ y i := by
          by_contra hall; push Not at hall; exact hzy (funext hall)
        rcases hex with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [interp_zBox, zBoxMatrix_apply]
        cases hyi : y i <;> cases hzi : z i <;> simp_all
    simp_rw [hdiag]
    have hterm : ∀ z : Fin m → Bool,
        (if z = y then a ^ bitWeight y else 0) * (wSpider m).interp z x =
        if z = y then a ^ bitWeight y * (wSpider m).interp y x else 0 := fun z ↦ by
      by_cases hzy : z = y <;> simp [hzy]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ y]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hlhs, interp_wSpider, interp_wSpider, interp_wSpider, interp_zBox, zBoxMatrix_apply,
    zBoxMatrix_apply]
  cases hx : x 0
  · by_cases h0 : bitWeight y = 0 <;> simp [Fin.forall_fin_one, hx, h0]
  · by_cases h1 : bitWeight y = 1 <;> simp [Fin.forall_fin_one, hx, h1]

/-- Rule `(Wdc)`: Decomposition of the `W` node into green spiders, a triangle, and a pink XOR
spider (`CNOT_{2→1} ∘ (I ⊗ △) ∘ Z(1, 2, 0) = W`). -/
theorem rule_Wdc_w1to2_decomp :
    (((pinkSpider 2 1 false).tens ZXWDiag.id).comp
      ((ZXWDiag.id.tens ((ZXWDiag.zBox 1 2 1).comp triangle)).comp
        (ZXWDiag.zBox 1 2 1))).interp = ZXWDiag.w1to2.interp := by
  ext y x
  have hmid : ∀ w : Fin 3 → Bool,
      ((ZXWDiag.id.tens ((ZXWDiag.zBox 1 2 1).comp triangle)).interp *
        (ZXWDiag.zBox 1 2 1).interp) w x =
      if w 0 = x 0 ∧ w 1 = w 2 ∧ (x 0 = false → w 1 = false) then 1 else 0 := by
    intro w
    rw [Matrix.mul_apply, sum_fin2_bool]
    have hzt : ∀ u : Fin 2 → Bool, ∀ v : Fin 1 → Bool,
        ((ZXWDiag.zBox 1 2 1).comp triangle).interp u v =
        if u 0 = u 1 ∧ (v 0 = false → u 0 = false) then 1 else 0 := by
      intro u v
      rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_zBox, zBoxMatrix_apply,
        zBoxMatrix_apply, interp_triangle, interp_triangle]
      cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv : v 0 <;>
        simp [Fin.forall_fin_two, hu0, hu1]
    simp only [interp_tens, qKron_apply, hzt, interp_id, Matrix.one_apply, interp_zBox,
      zBoxMatrix_apply, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
    cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hw2 : w 2 <;> cases hx0 : x 0 <;>
      simp [hw0, hw1, hw2]
  rw [interp_comp, interp_comp, Matrix.mul_apply]
  simp_rw [hmid]
  rw [Fintype.sum_equiv (splitBits 1 2) _
    (fun p ↦ ((pinkSpider 2 1 false).tens ZXWDiag.id).interp y ((splitBits 1 2).symm p) *
      (if (splitBits 1 2).symm p 0 = x 0 ∧ (splitBits 1 2).symm p 1 = (splitBits 1 2).symm p 2 ∧
          (x 0 = false → (splitBits 1 2).symm p 1 = false) then 1 else 0))
    (fun w ↦ by simp only [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type, sum_fin1_bool]
  simp only [sum_fin2_bool, interp_tens, qKron_apply, interp_pinkSpider, interp_id,
    Matrix.one_apply, xorBits_one, xorBits_two, interp_w1to2, w1to2Matrix_apply, funext_iff,
    Fin.forall_fin_one]
  have hs0 : ∀ (a : Fin 1 → Bool) (b : Fin 2 → Bool),
      (splitBits 1 2).symm (a, b) (0 : Fin (1 + 2)) = a 0 := fun a b ↦
    splitBits_symm_castAdd 1 2 a b 0
  have hs1 : ∀ (a : Fin 1 → Bool) (b : Fin 2 → Bool),
      (splitBits 1 2).symm (a, b) (1 : Fin (1 + 2)) = b 0 := fun a b ↦
    splitBits_symm_natAdd 1 2 a b 0
  have hs2 : ∀ (a : Fin 1 → Bool) (b : Fin 2 → Bool),
      (splitBits 1 2).symm (a, b) (2 : Fin (1 + 2)) = b 1 := fun a b ↦
    splitBits_symm_natAdd 1 2 a b 1
  have hs0' : ∀ (a : Fin 1 → Bool) (b : Fin 2 → Bool),
      (splitBits 1 2).symm (a, b) (Fin.castAdd 1 (0 : Fin 2)) = a 0 := fun a b ↦ hs0 a b
  have hs1' : ∀ (a : Fin 1 → Bool) (b : Fin 2 → Bool),
      (splitBits 1 2).symm (a, b) (Fin.castAdd 1 (1 : Fin 2)) = b 0 := fun a b ↦ hs1 a b
  have hs2' : ∀ (a : Fin 1 → Bool) (b : Fin 2 → Bool),
      (splitBits 1 2).symm (a, b) (Fin.natAdd 2 (0 : Fin 1)) = b 1 := fun a b ↦ hs2 a b
  simp only [hs0, hs1, hs2, hs0', hs1', hs2']
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> simp [hy0, hy1]

end ZXWDiag

end Papers.arxiv_2212_04462
