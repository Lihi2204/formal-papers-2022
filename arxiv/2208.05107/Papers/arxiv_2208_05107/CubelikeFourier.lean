module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BentDuality
public import Papers.arxiv_2208_05107.Characterization

import Mathlib.FieldTheory.Finiteness

/-!
# Boolean Walsh-Hadamard Bridge, Finite-Field Fourier Theory, and Equation (4.1)

Formalizes the Boolean Walsh-Hadamard bridge (`BooleanFunction.walshHadamardTransform` and
`BooleanFunction.IsBentFunction`), finite-field trace Fourier inversion and Parseval identities,
Equation (4.1) (`\label{f-e14}`), and complement bentness from Section 4 (`\label{S4}`,
`main.tex:972-1025`) of Xiwang Cao and Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*,
`arXiv:2208.05107v1`, proved under standard Lean axioms.

## Main declarations & source correspondence

- **Walsh-Hadamard bridge & finite-field Fourier theory** (`main.tex:974-990`):
  `vecWalshTransform_eq_two_pow_mul_walshHadamardTransform`, `isBentVecBool_iff_isBentFunction`,
  `IsBentVecBool.isRPlateauedVecBool`, `isSemiBentVecBool_iff_isRPlateauedVecBool`,
  `card_eq_two_pow_finrank`, `sum_neg_one_pow_trace_mul`, `sum_fieldWalshTransform_mul_trace`,
  `sum_fieldWalshTransform_sq`, `sum_neg_one_pow_dotProduct`,
  `sum_vecWalshTransform_mul_dotProduct`, `sum_vecWalshTransform_sq`,
  `fieldWalshTransform_comp_linearEquiv`.
- **Equation (4.1) (`\label{f-e14}`) & complement bentness** (`main.tex:991-994, 1025`):
  `fieldTraceAddChar`, `vecAddChar`, `addChar_zmod2_vec_eq`, `addChar_vec_surjective`,
  `dft_sign_vecAddChar`, `addCayleyAdjEig_boolSupportSet_field`,
  `addCayleyAdjEig_boolSupportSet_vec`, `IsBentFieldBool.one_add`, `IsBentVecBool.one_add`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2208_05107

/-! ### 1. Elementary Sign and Elementary 2-Group Helpers -/

section ZMod2Helpers

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by revert x; decide
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide
private lemma neg_one_pow_zmod2_add_int (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by revert a b; decide
private lemma neg_one_pow_zmod2_add_one (a : ZMod 2) :
    (-1 : ℤ) ^ (a + 1).val = -((-1 : ℤ) ^ a.val) := by revert a; decide
private lemma neg_one_pow_zmod2_sq (a : ZMod 2) :
    ((-1 : ℤ) ^ a.val) * ((-1 : ℤ) ^ a.val) = 1 := by revert a; decide
private lemma neg_one_pow_zmod2_eq_one_sub_two_ite (a : ZMod 2) :
    (-1 : ℤ) ^ a.val = 1 - 2 * (if a = 1 then 1 else 0) := by revert a; decide
private lemma neg_one_pow_zmod2_add_complex (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_one]
private lemma vec_two_nsmul {n : ℕ} (x : Fin n → ZMod 2) : 2 • x = 0 :=
  funext fun i ↦ by rw [Pi.smul_apply, two_nsmul, zmod2_add_self]; rfl
private lemma prod_zmod2_vec_two_nsmul {m : ℕ} (g : ZMod 2 × (Fin m → ZMod 2)) : 2 • g = 0 :=
  Prod.ext (by rw [Prod.smul_fst, two_nsmul, zmod2_add_self]; rfl) (vec_two_nsmul g.2)
private lemma prod_zmod2_vec_neg {m : ℕ} (g : ZMod 2 × (Fin m → ZMod 2)) : -g = g :=
  Prod.ext (zmod2_neg_eq_self g.1) (funext fun i ↦ zmod2_neg_eq_self (g.2 i))

/-- Graph isomorphism `SimpleGraph.addCayley (e ⁻¹' S) ≃g SimpleGraph.addCayley S` induced by
an additive equivalence `e : G ≃+ H`. -/
def addCayleyIsoOfAddEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (S : Set H) :
    SimpleGraph.addCayley (e ⁻¹' S) ≃g SimpleGraph.addCayley S where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.mem_addCayleyAdjSet_iff, Set.mem_preimage]
    change (e v - e u ∈ S ∨ -(e v - e u) ∈ S) ∧ e v - e u ≠ 0 ↔
      (e (v - u) ∈ S ∨ e (-(v - u)) ∈ S) ∧ v - u ≠ 0
    rw [← map_sub, ← map_neg, ne_eq, ne_eq, ← map_zero e, e.injective.eq_iff]

/-- Pointwise evaluation of `addCayleyIsoOfAddEquiv`. -/
@[simp, grind =]
theorem addCayleyIsoOfAddEquiv_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (S : Set H) (x : G) :
    addCayleyIsoOfAddEquiv e S x = e x := by rfl

end ZMod2Helpers

/-! ### 2. Bridge to `BooleanFunction` -/

section BooleanFunctionBridge

private lemma vecWalshTransform_eq_two_pow_sub_two_mul_hammingNorm {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    vecWalshTransform f a =
      (2 : ℤ) ^ n - 2 * (hammingNorm (fun u : Fin n → ZMod 2 ↦ f u + dotProduct a u) : ℤ) := by
  rw [vecWalshTransform_apply]
  simp_rw [fun u ↦ neg_one_pow_zmod2_eq_one_sub_two_ite (f u + dotProduct a u),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hcard : (∑ u : Fin n → ZMod 2, (if f u + dotProduct a u = 1 then (1 : ℤ) else 0)) =
      (hammingNorm (fun u : Fin n → ZMod 2 ↦ f u + dotProduct a u) : ℤ) := by
    rw [hammingNorm]; simp_rw [zmod2_ne_zero_iff, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> rfl
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Relation between `vecWalshTransform` on `Fin (2 * k) → ZMod 2` and the normalized transform
`BooleanFunction.walshHadamardTransform` under `BooleanFunction.boolVecEquivZMod2`. -/
theorem vecWalshTransform_eq_two_pow_mul_walshHadamardTransform {k : ℕ}
    (f : (Fin (2 * k) → ZMod 2) → ZMod 2) (a : Fin (2 * k) → ZMod 2) :
    (vecWalshTransform f a : ℝ) =
      (2 : ℝ) ^ k *
        BooleanFunction.walshHadamardTransform
          (fun x ↦ f (BooleanFunction.boolVecEquivZMod2 (2 * k) x) == 1)
          ((BooleanFunction.boolVecEquivZMod2 (2 * k)).symm a) := by
  rw [BooleanFunction.walshHadamardTransform_def, ← mul_assoc]
  have hrpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (-((2 * k : ℕ) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (k : ℝ) + -((2 * k : ℕ) : ℝ) / 2 = 0 by push_cast; ring, Real.rpow_zero]
  rw [hrpow, one_mul, BooleanFunction.sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm,
    Equiv.apply_symm_apply, vecWalshTransform_eq_two_pow_sub_two_mul_hammingNorm]
  push_cast; rfl

/-- Equivalence between `IsBentVecBool` and `1 ≤ k` paired with `BooleanFunction.IsBentFunction`
under `BooleanFunction.boolVecEquivZMod2`. -/
theorem isBentVecBool_iff_isBentFunction {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsBentVecBool (k := k) f ↔
      1 ≤ k ∧ BooleanFunction.IsBentFunction
        (fun x ↦ f (BooleanFunction.boolVecEquivZMod2 (2 * k) x) == 1) := by
  rw [isBentVecBool_def, BooleanFunction.isBentFunction_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ω ↦ ?_, fun h a ↦ ?_⟩
  · have htr := vecWalshTransform_eq_two_pow_mul_walshHadamardTransform f
      (BooleanFunction.boolVecEquivZMod2 (2 * k) ω)
    rw [Equiv.symm_apply_apply] at htr
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rcases h (BooleanFunction.boolVecEquivZMod2 (2 * k) ω) with hw | hw
    · have h1 : BooleanFunction.walshHadamardTransform
          (fun x ↦ f (BooleanFunction.boolVecEquivZMod2 (2 * k) x) == 1) ω = 1 :=
        mul_left_cancel₀ hpos.ne' (by rw [← htr, hw]; push_cast; ring)
      rw [h1, abs_one]
    · have hm1 : BooleanFunction.walshHadamardTransform
          (fun x ↦ f (BooleanFunction.boolVecEquivZMod2 (2 * k) x) == 1) ω = -1 :=
        mul_left_cancel₀ hpos.ne' (by rw [← htr, hw]; push_cast; ring)
      rw [hm1, abs_neg, abs_one]
  · have htr := vecWalshTransform_eq_two_pow_mul_walshHadamardTransform f a
    rcases eq_or_eq_neg_of_abs_eq (h ((BooleanFunction.boolVecEquivZMod2 (2 * k)).symm a)) with
      hw1 | hwm1
    · rw [hw1, mul_one] at htr; exact Or.inl (by exact_mod_cast htr)
    · rw [hwm1, mul_neg_one] at htr; exact Or.inr (by exact_mod_cast htr)

/-- Every bent Boolean function on `Fin (2 * k) → ZMod 2` is `0`-plateaued. -/
theorem IsBentVecBool.isRPlateauedVecBool {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBentVecBool (k := k) f) : IsRPlateauedVecBool (n := 2 * k) 0 f := by
  obtain ⟨_, hw⟩ := (isBentVecBool_def f).mp hf
  rw [isRPlateauedVecBool_def]; refine ⟨⟨k, by omega⟩, fun a ↦ ?_⟩
  rw [show (2 * k + 0) / 2 = k by omega]; exact Or.inr (hw a)

/-- Characterization of `IsSemiBentVecBool` as `1 ≤ k` paired with `IsRPlateauedVecBool 2 f`. -/
theorem isSemiBentVecBool_iff_isRPlateauedVecBool {k : ℕ}
    (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsSemiBentVecBool (k := k) f ↔ 1 ≤ k ∧ IsRPlateauedVecBool (n := 2 * k) 2 f := by
  rw [isSemiBentVecBool_def, isRPlateauedVecBool_def, show (2 * k + 2) / 2 = k + 1 by omega]
  have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  simp [hev]

end BooleanFunctionBridge

/-! ### 3. Finite-Field and Coordinate Walsh-Hadamard Fourier Identities -/

section FiniteFieldFourier

attribute [local instance] ZMod.algebra

/-- Cardinality of a finite field `Fq` of characteristic `2` in terms of its `ZMod 2`-dimension:
`Fintype.card Fq = 2 ^ Module.finrank (ZMod 2) Fq`. -/
theorem card_eq_two_pow_finrank (Fq : Type*) [Field Fq] [Fintype Fq] [CharP Fq 2] :
    Fintype.card Fq = 2 ^ Module.finrank (ZMod 2) Fq := by
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Fq)

/-- Orthogonality of additive trace characters `a ↦ (-1) ^ (Tr_{Fq/𝔽₂}(a * z)).val` over a finite
field `Fq` of characteristic `2`. -/
theorem sum_neg_one_pow_trace_mul {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    [DecidableEq Fq] (z : Fq) :
    (∑ a : Fq, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * z)).val) =
      if z = 0 then (Fintype.card Fq : ℤ) else 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hz]
    obtain ⟨a₀, ha₀⟩ := Algebra.trace_surjective (ZMod 2) Fq (1 : ZMod 2)
    set S : ℤ := ∑ a : Fq, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * z)).val
    have hcomp := Fintype.sum_equiv (Equiv.addRight (a₀ * z⁻¹))
      (fun a : Fq ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * z)).val)
      (fun a : Fq ↦ -((-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * z)).val)) fun a ↦ by
        simp only [Equiv.coe_addRight, add_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one, map_add,
          ha₀, neg_one_pow_zmod2_add_one, neg_neg]
    change S = ∑ a : Fq, -((-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * z)).val) at hcomp
    rw [Finset.sum_neg_distrib] at hcomp; omega

/-- Fourier inversion for `fieldWalshTransform` on a finite field `Fq` of characteristic `2`. -/
theorem sum_fieldWalshTransform_mul_trace {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) (x : Fq) :
    (∑ a : Fq, fieldWalshTransform f a * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val) =
      (Fintype.card Fq : ℤ) * (-1 : ℤ) ^ (f x).val := by
  classical
  have hexp : (∑ a : Fq, fieldWalshTransform f a *
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val) =
      ∑ y : Fq, (-1 : ℤ) ^ (f y).val *
        ∑ a : Fq, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * (y + x))).val := by
    simp_rw [fieldWalshTransform_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [neg_one_pow_zmod2_add_int, mul_assoc, ← neg_one_pow_zmod2_add_int, ← map_add, mul_add]
  have hchar2 (y : Fq) : y + x = 0 ↔ y = x :=
    ⟨fun h ↦ add_right_cancel (h.trans (CharTwo.add_self_eq_zero x).symm),
      fun h ↦ h ▸ CharTwo.add_self_eq_zero y⟩
  rw [hexp]
  simp_rw [sum_neg_one_pow_trace_mul, hchar2, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_comm]

/-- Parseval identity for `fieldWalshTransform` on a finite field `Fq` of characteristic `2`. -/
theorem sum_fieldWalshTransform_sq {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) :
    (∑ a : Fq, fieldWalshTransform f a ^ 2) = (Fintype.card Fq : ℤ) ^ 2 := by
  have hexp : (∑ a : Fq, fieldWalshTransform f a ^ 2) =
      ∑ x : Fq, (-1 : ℤ) ^ (f x).val * ∑ a : Fq, fieldWalshTransform f a *
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val := by
    have hsq : ∀ a : Fq, fieldWalshTransform f a ^ 2 =
        ∑ x : Fq, (-1 : ℤ) ^ (f x).val * (fieldWalshTransform f a *
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val) := fun a ↦ by
      rw [sq, fieldWalshTransform_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [neg_one_pow_zmod2_add_int]; ring
    simp_rw [hsq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp]; simp_rw [sum_fieldWalshTransform_mul_trace, ← mul_assoc]
  calc (∑ x : Fq, (-1 : ℤ) ^ (f x).val * (Fintype.card Fq : ℤ) * (-1 : ℤ) ^ (f x).val)
      = ∑ x : Fq, (Fintype.card Fq : ℤ) := Finset.sum_congr rfl fun x _ ↦ by
        rw [mul_comm _ (Fintype.card Fq : ℤ), mul_assoc, neg_one_pow_zmod2_sq, mul_one]
    _ = (Fintype.card Fq : ℤ) ^ 2 := by simp [sq]

/-- Orthogonality of linear dot-product characters `a ↦ (-1) ^ (a · z).val` on `Fin n → ZMod 2`.
-/
theorem sum_neg_one_pow_dotProduct {n : ℕ} (z : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a z).val) =
      if z = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hz : z = 0
  · subst hz; simp [dotProduct]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hz]
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, z i ≠ 0 := by by_contra h; push Not at h; exact hz (funext h)
    have hcz : dotProduct (Pi.single i₀ (1 : ZMod 2)) z = 1 := by
      rw [dotProduct, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (fun h ↦ absurd (Finset.mem_univ i₀) h), Pi.single_eq_same, one_mul,
        (zmod2_ne_zero_iff (z i₀)).mp hi₀]
    set S : ℤ := ∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a z).val
    have hcomp := Fintype.sum_equiv (Equiv.addRight (Pi.single i₀ (1 : ZMod 2)))
      (fun a : Fin n → ZMod 2 ↦ (-1 : ℤ) ^ (dotProduct a z).val)
      (fun a : Fin n → ZMod 2 ↦ -((-1 : ℤ) ^ (dotProduct a z).val)) fun a ↦ by
        simp only [Equiv.coe_addRight, add_dotProduct, hcz, neg_one_pow_zmod2_add_one, neg_neg]
    change S = ∑ a : Fin n → ZMod 2, -((-1 : ℤ) ^ (dotProduct a z).val) at hcomp
    rw [Finset.sum_neg_distrib] at hcomp; omega

/-- Fourier inversion for `vecWalshTransform` on `Fin n → ZMod 2`. -/
theorem sum_vecWalshTransform_mul_dotProduct {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2, vecWalshTransform f a * (-1 : ℤ) ^ (dotProduct a x).val) =
      (2 : ℤ) ^ n * (-1 : ℤ) ^ (f x).val := by
  have hexp : (∑ a : Fin n → ZMod 2, vecWalshTransform f a * (-1 : ℤ) ^ (dotProduct a x).val) =
      ∑ y : Fin n → ZMod 2, (-1 : ℤ) ^ (f y).val *
        ∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a (y + x)).val := by
    simp_rw [vecWalshTransform_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [neg_one_pow_zmod2_add_int, mul_assoc, ← neg_one_pow_zmod2_add_int, dotProduct_add]
  have hchar2 (y : Fin n → ZMod 2) : y + x = 0 ↔ y = x :=
    ⟨fun h ↦ funext fun i ↦ add_right_cancel
        ((congrFun h i).trans (zmod2_add_self (x i)).symm),
      fun h ↦ h ▸ funext fun i ↦ zmod2_add_self (y i)⟩
  rw [hexp]
  simp_rw [sum_neg_one_pow_dotProduct, hchar2, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_comm]

/-- Parseval identity for `vecWalshTransform` on `Fin n → ZMod 2`. -/
theorem sum_vecWalshTransform_sq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ a : Fin n → ZMod 2, vecWalshTransform f a ^ 2) = ((2 : ℤ) ^ n) ^ 2 := by
  have hexp : (∑ a : Fin n → ZMod 2, vecWalshTransform f a ^ 2) =
      ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x).val *
        ∑ a : Fin n → ZMod 2, vecWalshTransform f a * (-1 : ℤ) ^ (dotProduct a x).val := by
    have hsq : ∀ a : Fin n → ZMod 2, vecWalshTransform f a ^ 2 =
        ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x).val * (vecWalshTransform f a *
          (-1 : ℤ) ^ (dotProduct a x).val) := fun a ↦ by
      rw [sq, vecWalshTransform_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [neg_one_pow_zmod2_add_int]; ring
    simp_rw [hsq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp]; simp_rw [sum_vecWalshTransform_mul_dotProduct]
  calc (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x).val * ((2 : ℤ) ^ n * (-1 : ℤ) ^ (f x).val))
      = ∑ x : Fin n → ZMod 2, (2 : ℤ) ^ n := Finset.sum_congr rfl fun x _ ↦ by
        rw [mul_left_comm, neg_one_pow_zmod2_sq, mul_one]
    _ = ((2 : ℤ) ^ n) ^ 2 := by simp [sq]

/-- Transport of `fieldWalshTransform` along any `ZMod 2`-linear equivalence
`e : Fq ≃ₗ[ZMod 2] (Fin n → ZMod 2)` into `vecWalshTransform` at the trace dual vector. -/
theorem fieldWalshTransform_comp_linearEquiv {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    {n : ℕ} (e : Fq ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (f : (Fin n → ZMod 2) → ZMod 2) (a : Fq) :
    fieldWalshTransform (f ∘ e) a =
      vecWalshTransform f
        (fun i : Fin n ↦ Algebra.trace (ZMod 2) Fq (a * e.symm (Pi.single i 1))) := by
  rw [fieldWalshTransform_apply, vecWalshTransform_apply, ← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexp (u : Fin n → ZMod 2) : u = ∑ i : Fin n, u i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have htr : Algebra.trace (ZMod 2) Fq (a * x) =
      dotProduct (fun i : Fin n ↦ Algebra.trace (ZMod 2) Fq (a * e.symm (Pi.single i 1)))
        (e x) := by
    conv_lhs => rw [← e.symm_apply_apply x, hexp (e x), map_sum, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  simp only [LinearEquiv.coe_toEquiv, Function.comp_apply, htr]

end FiniteFieldFourier

/-! ### 4. Equation (4.1), Complement Bentness, and Additive Characters on `Fin n → ZMod 2` -/

section Equation41AndComplement

attribute [local instance] ZMod.algebra

/-- Complex additive trace character `x ↦ (-1 : ℂ) ^ (Tr_{Fq/𝔽₂}(a * x)).val` on a finite field
`Fq` of characteristic `2`. -/
noncomputable def fieldTraceAddChar {Fq : Type*} [Field Fq] [CharP Fq 2] (a : Fq) :
    AddChar Fq ℂ where
  toFun x := (-1 : ℂ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, map_add, neg_one_pow_zmod2_add_complex]

/-- Definition lemma for `fieldTraceAddChar`. -/
theorem fieldTraceAddChar_def {Fq : Type*} [Field Fq] [CharP Fq 2] (a : Fq) :
    fieldTraceAddChar a =
      ⟨fun x ↦ (-1 : ℂ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val,
        by simp, fun x y ↦ by rw [mul_add, map_add, neg_one_pow_zmod2_add_complex]⟩ := by rfl

/-- Evaluation lemma for `fieldTraceAddChar`. -/
@[simp, grind =]
theorem fieldTraceAddChar_apply {Fq : Type*} [Field Fq] [CharP Fq 2] (a x : Fq) :
    fieldTraceAddChar a x = (-1 : ℂ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val := by rfl

/-- Zero frequency yields the trivial additive trace character. -/
@[simp]
theorem fieldTraceAddChar_zero {Fq : Type*} [Field Fq] [CharP Fq 2] :
    fieldTraceAddChar (0 : Fq) = 0 := by ext x; simp

/-- Complex additive character `x ↦ (-1 : ℂ) ^ (a · x).val` on `Fin n → ZMod 2`. -/
def vecAddChar {n : ℕ} (a : Fin n → ZMod 2) : AddChar (Fin n → ZMod 2) ℂ where
  toFun x := (-1 : ℂ) ^ (dotProduct a x).val
  map_zero_eq_one' := by simp [dotProduct]
  map_add_eq_mul' x y := by rw [dotProduct_add, neg_one_pow_zmod2_add_complex]

/-- Definition lemma for `vecAddChar`. -/
theorem vecAddChar_def {n : ℕ} (a : Fin n → ZMod 2) :
    vecAddChar a = ⟨fun x ↦ (-1 : ℂ) ^ (dotProduct a x).val,
      by simp [dotProduct], fun x y ↦ by rw [dotProduct_add, neg_one_pow_zmod2_add_complex]⟩ := by
  rfl

/-- Evaluation lemma for `vecAddChar`. -/
@[simp, grind =]
theorem vecAddChar_apply {n : ℕ} (a x : Fin n → ZMod 2) :
    vecAddChar a x = (-1 : ℂ) ^ (dotProduct a x).val := by rfl

/-- Zero frequency yields the trivial additive character on `Fin n → ZMod 2`. -/
@[simp]
theorem vecAddChar_zero (n : ℕ) : vecAddChar (0 : Fin n → ZMod 2) = 0 := by
  ext x; simp [dotProduct]

/-- Decomposition of any complex additive character on `ZMod 2 × (Fin m → ZMod 2)` into a first
sign `(-1) ^ b.val` and a linear coordinate character `vecAddChar a`. -/
theorem addChar_zmod2_vec_eq {m : ℕ} (χ : AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ) :
    ∃ b : ZMod 2, ∃ a : Fin m → ZMod 2,
      χ (1, 0) = (-1 : ℂ) ^ b.val ∧ ∀ s : Fin m → ZMod 2, χ (0, s) = vecAddChar a s := by
  let b : ZMod 2 := if χ (1, 0) = 1 then 0 else 1
  let a : Fin m → ZMod 2 := fun i ↦ if χ (0, Pi.single i 1) = 1 then 0 else 1
  have hb : χ (1, 0) = (-1 : ℂ) ^ b.val := by
    rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul
      (prod_zmod2_vec_two_nsmul (1, 0)) χ with h1 | hm1
    · simp [b, h1]
    · dsimp only [b]
      rw [ite_eq_right_iff.mpr (by rw [hm1]; norm_num), ZMod.val_one, pow_one, hm1]
  have ha (i : Fin m) : χ (0, Pi.single i 1) = (-1 : ℂ) ^ (a i).val := by
    rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul
      (prod_zmod2_vec_two_nsmul (0, Pi.single i 1)) χ with h1 | hm1
    · simp [a, h1]
    · dsimp only [a]
      rw [ite_eq_right_iff.mpr (by rw [hm1]; norm_num), ZMod.val_one, pow_one, hm1]
  refine ⟨b, a, hb, fun s ↦ ?_⟩
  have hs : s = ∑ i : Fin m, (s i).val • Pi.single i (1 : ZMod 2) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hsum_j : ∑ i : Fin m, (s i).val • (if j = i then (1 : ZMod 2) else 0) =
        (s j).val • (1 : ZMod 2) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum_j]
    rcases zmod2_eq_zero_or_one (s j) with hs0 | hs1
    · simp [hs0]
    · simp [hs1]
  have h0s : (0, s) =
      ∑ i : Fin m, (s i).val • ((0, Pi.single i 1) : ZMod 2 × (Fin m → ZMod 2)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    calc s = ∑ i : Fin m, (s i).val • Pi.single i (1 : ZMod 2) := hs
      _ = (∑ i : Fin m, (s i).val • ((0, Pi.single i 1) : ZMod 2 × (Fin m → ZMod 2))).2 := by
        simp [Prod.snd_sum]
  have hmap_sum (t : Finset (Fin m)) :
      χ (∑ i ∈ t, (s i).val • ((0, Pi.single i 1) : ZMod 2 × (Fin m → ZMod 2))) =
        ∏ i ∈ t, χ ((s i).val • ((0, Pi.single i 1) : ZMod 2 × (Fin m → ZMod 2))) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih =>
      rw [Finset.sum_insert hit, Finset.prod_insert hit, χ.map_add_eq_mul, ih]
  rw [h0s, hmap_sum Finset.univ]
  have hterm (i : Fin m) :
      χ ((s i).val • ((0, Pi.single i 1) : ZMod 2 × (Fin m → ZMod 2))) =
        (-1 : ℂ) ^ (a i * s i).val := by
    rw [χ.map_nsmul_eq_pow, ha i]
    rcases zmod2_eq_zero_or_one (a i) with ha0 | ha1 <;>
      rcases zmod2_eq_zero_or_one (s i) with hs0 | hs1
    · simp [ha0, hs0]
    · simp [ha0, hs1]
    · simp [ha1, hs0]
    · simp [ha1, hs1, ZMod.val_one]
  simp_rw [hterm]
  have hprod (t : Finset (Fin m)) :
      (∏ i ∈ t, (-1 : ℂ) ^ (a i * s i).val) = (-1 : ℂ) ^ (∑ i ∈ t, a i * s i).val := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih =>
      rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, neg_one_pow_zmod2_add_complex]
  exact hprod Finset.univ

/-- Every complex additive character on `Fin n → ZMod 2` has the form `vecAddChar a` for some
`a : Fin n → ZMod 2`. -/
theorem addChar_vec_surjective {n : ℕ} (χ : AddChar (Fin n → ZMod 2) ℂ) :
    ∃ a : Fin n → ZMod 2, χ = vecAddChar a := by
  obtain ⟨_, a, -, ha⟩ :=
    addChar_zmod2_vec_eq (χ.compAddMonoidHom (AddMonoidHom.snd (ZMod 2) (Fin n → ZMod 2)))
  exact ⟨a, by ext s; simpa using ha s⟩

/-- Discrete Fourier transform of the `±1`-encoding `x ↦ (-1 : ℂ) ^ (f x).val` at `vecAddChar a`
coincides with `(vecWalshTransform f a : ℂ)`. -/
theorem dft_sign_vecAddChar {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    AddChar.dft (fun x : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (f x).val) (vecAddChar a) =
      (vecWalshTransform f a : ℂ) := by
  rw [AddChar.dft_apply, vecWalshTransform_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hnx : -x = x := funext fun i ↦ zmod2_neg_eq_self (x i)
  rw [hnx, vecAddChar_apply, smul_eq_mul, mul_comm, ← neg_one_pow_zmod2_add_complex]
  push_cast; rfl

private lemma sum_boolSupportFinset_dotProduct_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    (∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (dotProduct a s).val) =
      -(vecWalshTransform f a) / 2 ∧ -(vecWalshTransform f a) =
        2 * ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (dotProduct a s).val := by
  have h00 : (∑ s : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a s).val) = 0 := by
    have h := (sum_neg_one_pow_dotProduct a).trans (ite_eq_right_iff.mpr fun hc ↦ absurd hc ha)
    exact (Finset.sum_congr rfl fun s _ ↦ by rw [dotProduct_comm]).trans h
  have hw_split : vecWalshTransform f a =
      ∑ s : Fin n → ZMod 2, (1 - 2 * (if f s = 1 then 1 else 0)) *
        (-1 : ℤ) ^ (dotProduct a s).val := by
    rw [vecWalshTransform_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [neg_one_pow_zmod2_add_int, neg_one_pow_zmod2_eq_one_sub_two_ite]
  simp_rw [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, h00, zero_sub, ← Finset.mul_sum]
    at hw_split
  have hfilt : (∑ s : Fin n → ZMod 2,
      (if f s = 1 then (1 : ℤ) else 0) * (-1 : ℤ) ^ (dotProduct a s).val) =
      ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (dotProduct a s).val := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, boolSupportFinset_def]
  rw [hfilt] at hw_split
  have heven : -(vecWalshTransform f a) =
      2 * ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (dotProduct a s).val := by linarith
  exact ⟨by rw [heven, Int.mul_ediv_cancel_left _ (by decide)], heven⟩

private lemma sum_boolSupportFinset_trace_eq {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) {a : Fq} (ha : a ≠ 0) :
    (∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val) =
      -(fieldWalshTransform f a) / 2 ∧
      -(fieldWalshTransform f a) =
        2 * ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val := by
  classical
  have h00 : (∑ s : Fq, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val) = 0 := by
    have h := (sum_neg_one_pow_trace_mul a).trans (ite_eq_right_iff.mpr fun hc ↦ absurd hc ha)
    exact (Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]).trans h
  have hw_split : fieldWalshTransform f a =
      ∑ s : Fq, (1 - 2 * (if f s = 1 then 1 else 0)) *
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val := by
    rw [fieldWalshTransform_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [neg_one_pow_zmod2_add_int, neg_one_pow_zmod2_eq_one_sub_two_ite]
  simp_rw [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, h00, zero_sub, ← Finset.mul_sum]
    at hw_split
  have hfilt : (∑ s : Fq,
      (if f s = 1 then (1 : ℤ) else 0) * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val) =
      ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, boolSupportFinset_def]
  rw [hfilt] at hw_split
  have heven : -(fieldWalshTransform f a) =
      2 * ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val := by
    linarith
  exact ⟨by rw [heven, Int.mul_ediv_cancel_left _ (by decide)], heven⟩

/-- On a finite field `Fq` of characteristic `2`, when `f 0 = 0`, the nontrivial character
eigenvalue of `SimpleGraph.addCayley (boolSupportSet f)` at `fieldTraceAddChar a` (`a ≠ 0`) equals
`-(fieldWalshTransform f a : ℝ) / 2` (and `(boolSupportFinset f).card` at `0`). -/
theorem addCayleyAdjEig_boolSupportSet_field {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    {f : Fq → ZMod 2} (hf0 : f 0 = 0) :
    SimpleGraph.addCayleyAdjEig (boolSupportSet f) (0 : AddChar Fq ℂ) =
        ((boolSupportFinset f).card : ℝ) ∧
      ∀ {a : Fq}, a ≠ 0 →
        SimpleGraph.addCayleyAdjEig (boolSupportSet f) (fieldTraceAddChar a) =
          -(fieldWalshTransform f a : ℝ) / 2 := by
  classical
  have hS0 : (0 : Fq) ∉ boolSupportFinset f := by simp [hf0]
  have hTs : ∀ s ∈ boolSupportFinset f, -s ∈ boolSupportFinset f := fun s hs ↦ by
    simpa [CharTwo.neg_eq] using hs
  refine ⟨by rw [addCayleyAdjEig_zero_eq_cayleyDeg, ← coe_boolSupportFinset,
    cayleyDeg_finset hTs hS0], fun {a} ha ↦ Complex.ofReal_injective ?_⟩
  rw [← coe_boolSupportFinset f, SimpleGraph.ofReal_addCayleyAdjEig_finset hTs hS0]
  obtain ⟨_, heven⟩ := sum_boolSupportFinset_trace_eq f ha
  set m : ℤ := ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * s)).val
  have hcast : (∑ s ∈ boolSupportFinset f, fieldTraceAddChar a s) = (m : ℂ) := by
    rw [Int.cast_sum]; exact Finset.sum_congr rfl fun s _ ↦ by simp [fieldTraceAddChar_apply]
  have hmr : (m : ℝ) = -(fieldWalshTransform f a : ℝ) / 2 := by
    have hmr' : -(fieldWalshTransform f a : ℝ) = 2 * (m : ℝ) := by exact_mod_cast heven
    linarith
  rw [hcast, ← Complex.ofReal_intCast, hmr]

/-- On `Fin n → ZMod 2`, when `f 0 = 0`, the character eigenvalue of
`SimpleGraph.addCayley (boolSupportSet f)` at `vecAddChar a` (`a ≠ 0`) equals
`-(vecWalshTransform f a : ℝ) / 2` (and `(boolSupportFinset f).card` at `0`). -/
theorem addCayleyAdjEig_boolSupportSet_vec {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) :
    SimpleGraph.addCayleyAdjEig (boolSupportSet f) (0 : AddChar (Fin n → ZMod 2) ℂ) =
        ((boolSupportFinset f).card : ℝ) ∧
      ∀ {a : Fin n → ZMod 2}, a ≠ 0 →
        SimpleGraph.addCayleyAdjEig (boolSupportSet f) (vecAddChar a) =
          -(vecWalshTransform f a : ℝ) / 2 := by
  have hS0 : (0 : Fin n → ZMod 2) ∉ boolSupportFinset f := by simp [hf0]
  have hTs : ∀ s ∈ boolSupportFinset f, -s ∈ boolSupportFinset f := fun s hs ↦ by
    have hsneg : -s = s := funext fun i ↦ zmod2_neg_eq_self (s i); rwa [hsneg]
  refine ⟨by rw [addCayleyAdjEig_zero_eq_cayleyDeg, ← coe_boolSupportFinset,
    cayleyDeg_finset hTs hS0], fun {a} ha ↦ Complex.ofReal_injective ?_⟩
  rw [← coe_boolSupportFinset f, SimpleGraph.ofReal_addCayleyAdjEig_finset hTs hS0]
  obtain ⟨_, heven⟩ := sum_boolSupportFinset_dotProduct_eq f ha
  set m : ℤ := ∑ s ∈ boolSupportFinset f, (-1 : ℤ) ^ (dotProduct a s).val
  have hcast : (∑ s ∈ boolSupportFinset f, vecAddChar a s) = (m : ℂ) := by
    rw [Int.cast_sum]; exact Finset.sum_congr rfl fun s _ ↦ by simp [vecAddChar_apply]
  have hmr : (m : ℝ) = -(vecWalshTransform f a : ℝ) / 2 := by
    have hmr' : -(vecWalshTransform f a : ℝ) = 2 * (m : ℝ) := by exact_mod_cast heven
    linarith
  rw [hcast, ← Complex.ofReal_intCast, hmr]

private lemma fieldWalshTransform_one_add {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) (a : Fq) :
    fieldWalshTransform (fun x ↦ 1 + f x) a = -fieldWalshTransform f a := by
  simp_rw [fieldWalshTransform_apply, add_assoc, neg_one_pow_zmod2_add_int]
  rw [← Finset.mul_sum]; simp [ZMod.val_one]

private lemma vecWalshTransform_one_add {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (a : Fin n → ZMod 2) :
    vecWalshTransform (fun x ↦ 1 + f x) a = -vecWalshTransform f a := by
  simp_rw [vecWalshTransform_apply, add_assoc, neg_one_pow_zmod2_add_int]
  rw [← Finset.mul_sum]; simp [ZMod.val_one]

/-- Complement bentness on a finite field `Fq` of characteristic `2`: if `f` is bent, then so is
`x ↦ 1 + f x`. -/
theorem IsBentFieldBool.one_add {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] {k : ℕ}
    {f : Fq → ZMod 2} (hf : IsBentFieldBool k f) : IsBentFieldBool k (fun x ↦ 1 + f x) := by
  rw [isBentFieldBool_def] at hf ⊢; refine ⟨hf.1, hf.2.1, fun a ↦ ?_⟩
  rw [fieldWalshTransform_one_add]
  rcases hf.2.2 a with hpos | hneg
  · exact Or.inr (by rw [hpos])
  · exact Or.inl (by rw [hneg, neg_neg])

/-- Complement bentness on `Fin (2 * k) → ZMod 2`: if `f` is bent, then so is `x ↦ 1 + f x`. -/
theorem IsBentVecBool.one_add {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBentVecBool f) : IsBentVecBool (fun x ↦ 1 + f x) := by
  rw [isBentVecBool_def] at hf ⊢; refine ⟨hf.1, fun a ↦ ?_⟩
  rw [vecWalshTransform_one_add]
  rcases hf.2 a with hpos | hneg
  · exact Or.inr (by rw [hpos])
  · exact Or.inl (by rw [hneg, neg_neg])

end Equation41AndComplement

end Papers.arxiv_2208_05107
