module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.PolySpace
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Evaluation, Composition, Thickness, and Trees for `arxiv-2210.14311`

This module equips `PolySpace n` with its additive and multiplicative semigroup structures, proves
additive thickness of `PolySpace n` inside `PolyAmbient n`, develops fraction-field evaluation
`evalFrac`, polynomial composition `compAmbient`, variable lifting `liftPoly`, denominator-clearing
witnesses `exists_clearEval_finset`, and the paper's finite alphabet trees `LevelTree`.

## Main declarations

- `Papers.«arxiv-2210.14311».posAddSubsemigroup`,
  `Papers.«arxiv-2210.14311».isAddThickSet_isPosPoly`:
  additive subsemigroup structure on `PolySpace n` and additive thickness in `PolyAmbient n`.
- `Papers.«arxiv-2210.14311».evalFrac`, `Papers.«arxiv-2210.14311».compAmbient`,
  `Papers.«arxiv-2210.14311».liftPoly`: polynomial evaluation into `PolyFrac n`, substitution in
  `PolyAmbient (n + 1)`, and coefficient lifting to `PolyAmbient (n + 2)`.
- `Papers.«arxiv-2210.14311».exists_clearEval_finset`: simultaneous denominator clearing along a
  fixed positive scale `v₀ : PolySpace n` for any finite set in `PolyAmbient (n + 1)`.
- `Papers.«arxiv-2210.14311».LevelTree`: finite trees over a sequence of alphabets `A₀, ..., A_R`.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`):
  - Section 2.1 (`Trees`): `LevelTree`, `LevelTree.level`, `LevelTree.snoc`.
  - Section 2.2 (`subsection poly`): additive thickness of $\mathbb{P}_n$, polynomial evaluation
    $P(d)$, and rational-coefficient clearing along positive scales.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Semigroup structure on `PolySpace` and additive thickness -/

/-- The additive subsemigroup `posAddSubsemigroup n` of positive elements `{x | IsPosPoly x}` in
`PolyAmbient n`. -/
def posAddSubsemigroup (n : ℕ) : AddSubsemigroup (PolyAmbient n) where
  carrier := {x : PolyAmbient n | IsPosPoly x}
  add_mem' := IsPosPoly.add

@[simp]
lemma mem_posAddSubsemigroup_iff {n : ℕ} {x : PolyAmbient n} :
    x ∈ posAddSubsemigroup n ↔ IsPosPoly x := Iff.rfl

instance (n : ℕ) : AddCommSemigroup (PolySpace n) where
  add x y := ⟨x.1 + y.1, IsPosPoly.add x.2 y.2⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

instance (n : ℕ) : CommSemigroup (PolySpace n) where
  mul x y := ⟨x.1 * y.1, IsPosPoly.mul x.2 y.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)

/-- Additive equivalence `PolySpace n ≃+ posAddSubsemigroup n`. -/
def polySpaceAddEquiv (n : ℕ) : PolySpace n ≃+ posAddSubsemigroup n where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma polySpaceAddEquiv_coe {n : ℕ} (x : PolySpace n) :
    ((polySpaceAddEquiv n x : posAddSubsemigroup n) : PolyAmbient n) = x.1 := by
  rfl

@[simp]
lemma polySpace_coe_add {n : ℕ} (x y : PolySpace n) : ((x + y : PolySpace n) : PolyAmbient n) =
    x.1 + y.1 := rfl

@[simp]
lemma polySpace_coe_mul {n : ℕ} (x y : PolySpace n) : ((x * y : PolySpace n) : PolyAmbient n) =
    x.1 * y.1 := rfl

/-- The canonical positive variable `x_{n+1}` as an element of `PolySpace (n + 1)`. -/
def varXPos (n : ℕ) : PolySpace (n + 1) :=
  ⟨varX n, isPosPoly_varX n⟩

@[simp]
lemma varXPos_coe (n : ℕ) : (varXPos n : PolyAmbient (n + 1)) = varX n := by rfl

/-- Positive integer scalar multiplication on `PolySpace n`. -/
def smulPos {n : ℕ} (k : ℕ+) (x : PolySpace n) : PolySpace n :=
  ⟨(k : ℕ) • x.1, x.2.nsmul k.pos⟩

@[simp]
lemma smulPos_coe {n : ℕ} (k : ℕ+) (x : PolySpace n) :
    (smulPos k x : PolyAmbient n) = (k : ℕ) • x.1 := by rfl

/-- Positive integer powers on `PolySpace n`. -/
def powPos {n : ℕ} (x : PolySpace n) (k : ℕ+) : PolySpace n :=
  ⟨posPow x.1 k, x.2.posPow k⟩

@[simp]
lemma powPos_coe {n : ℕ} (x : PolySpace n) (k : ℕ+) :
    (powPos x k : PolyAmbient n) = posPow x.1 k := by rfl

/-- Scalar multiplication of `PolySpace (n + 1)` by an `IsPosFrac` constant in `PolyFrac n`. -/
def smulFracPos {n : ℕ} (c : PolyFrac n) (hc : IsPosFrac c) (p : PolySpace (n + 1)) :
    PolySpace (n + 1) :=
  ⟨smulPosDenom c hc.isPosDenom p.1, p.2.smulPosDenom hc⟩

@[simp]
lemma smulFracPos_coe {n : ℕ} (c : PolyFrac n) (hc : IsPosFrac c) (p : PolySpace (n + 1)) :
    (smulFracPos c hc p : PolyAmbient (n + 1)) = smulPosDenom c hc.isPosDenom p.1 := by rfl

private noncomputable def absPosPoly {n : ℕ} (a : PolyBase n) : PolyBase n :=
  MvPolynomial.C (1 + |a.coeff 0|) +
    ∑ m ∈ a.support, MvPolynomial.monomial m |a.coeff m|

private lemma absPosPoly_coeff_nonneg {n : ℕ} (a : PolyBase n) (m : Fin n →₀ ℕ) :
    0 ≤ (absPosPoly a).coeff m := by
  classical
  rw [absPosPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
  have h1 : 0 ≤ (if (0 : Fin n →₀ ℕ) = m then 1 + |a.coeff 0| else (0 : ℚ)) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ (∑ u ∈ a.support, MvPolynomial.monomial u |a.coeff u|).coeff m := by
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_nonneg fun u _ ↦ by rw [MvPolynomial.coeff_monomial]; split_ifs <;> positivity
  exact add_nonneg h1 h2

private lemma absPosPoly_coeff_zero_ge {n : ℕ} (a : PolyBase n) :
    1 + |a.coeff 0| ≤ (absPosPoly a).coeff 0 := by
  classical
  rw [absPosPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
  simp only [↓reduceIte]
  have h2 : 0 ≤ (∑ u ∈ a.support, MvPolynomial.monomial u |a.coeff u|).coeff 0 := by
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_nonneg fun u _ ↦ by rw [MvPolynomial.coeff_monomial]; split_ifs <;> positivity
  linarith

private lemma absPosPoly_mem {n : ℕ} (a : PolyBase n) : absPosPoly a ∈ posPolySubmonoid n := by
  rw [mem_posPolySubmonoid_iff]
  refine ⟨?_, absPosPoly_coeff_nonneg a⟩
  intro h0
  have hc := congrArg (fun g : PolyBase n ↦ g.coeff 0) h0
  have ha0 : (0 : PolyBase n).coeff 0 = 0 := by simp
  have hge0 := absPosPoly_coeff_zero_ge a
  rw [hc, ha0] at hge0
  have : (0 : ℚ) ≤ |a.coeff 0| := abs_nonneg _
  linarith

private lemma absPosPoly_add_mem {n : ℕ} (a : PolyBase n) :
    absPosPoly a + a ∈ posPolySubmonoid n := by
  classical
  rw [mem_posPolySubmonoid_iff]
  have hnn : IsNonnegCoeff (absPosPoly a + a) := by
    intro m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    by_cases hm : m ∈ a.support
    · have hle : |a.coeff m| ≤ (absPosPoly a).coeff m := by
        rw [absPosPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
        have h1 : 0 ≤ (if (0 : Fin n →₀ ℕ) = m then 1 + |a.coeff 0| else (0 : ℚ)) := by
          split_ifs <;> positivity
        have h2 : |a.coeff m| ≤ (∑ u ∈ a.support, MvPolynomial.monomial u |a.coeff u|).coeff m := by
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
          · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, le_refl]
          · intro u _ hum
            simp [MvPolynomial.coeff_monomial, hum]
          · intro hnot; exact absurd hm hnot
        linarith
      have hneg := neg_le_abs (a.coeff m)
      linarith
    · have ha0 : a.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [ha0, add_zero]
      exact absPosPoly_coeff_nonneg a m
  refine ⟨?_, hnn⟩
  intro h0
  have hc := congrArg (fun g : PolyBase n ↦ g.coeff 0) h0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hc
  have hge := absPosPoly_coeff_zero_ge a
  have ha0 : (0 : PolyBase n).coeff 0 = 0 := by simp
  have hneg := neg_le_abs (a.coeff 0)
  rw [ha0] at hc
  linarith

private lemma prod_coe_posPolyEval {n : ℕ} {ι : Type*} (t : Finset ι)
    (g : ι → posPolySubmonoid n) :
    ((∏ i ∈ t, g i).1 : PolyBase n) = ∏ i ∈ t, (g i).1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert j t hjt ih =>
    rw [Finset.prod_insert hjt, Submonoid.coe_mul, ih, Finset.prod_insert hjt]

/-- `posAddSubsemigroup n` (`IsPosPoly`) is additively thick inside `PolyAmbient n`. -/
theorem isAddThickSet_isPosPoly (n : ℕ) :
    Set.IsAddThickSet {x : PolyAmbient n | IsPosPoly x} := by
  rw [Set.isAddThickSet_iff]
  intro F
  cases n with
  | zero =>
    let M : ℤ := 1 + ∑ f ∈ F, ((ambientIntEquiv f).natAbs : ℤ)
    have hM : 0 < M := by
      have hnonneg : (0 : ℤ) ≤ ∑ f ∈ F, ((ambientIntEquiv f).natAbs : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      linarith
    refine ⟨ambientIntEquiv.symm M, fun f hf ↦ ?_⟩
    rw [Set.mem_ofPred_eq, isPosPoly_zero_iff, map_add, ambientIntEquiv_apply_symm]
    have hle : ((ambientIntEquiv f).natAbs : ℤ) ≤ ∑ g ∈ F, ((ambientIntEquiv g).natAbs : ℤ) :=
      Finset.single_le_sum (fun g _ ↦ Int.natCast_nonneg _) hf
    have hneg : -((ambientIntEquiv f).natAbs : ℤ) ≤ ambientIntEquiv f := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le _
    change 0 < ambientIntEquiv f + M
    dsimp only [M] at *
    linarith
  | succ k =>
    classical
    let S : Finset ℕ := insert 1 (F.biUnion fun f ↦ (toPoly f).support)
    have hS_pos : ∀ j ∈ S, 1 ≤ j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjU
      · exact le_rfl
      · rcases Finset.mem_biUnion.mp hjU with ⟨f, _, hfj⟩
        have hne0 : j ≠ 0 := by
          intro h0
          subst h0
          exact Polynomial.mem_support_iff.mp hfj (coeff_zero_toPoly f)
        omega
    have hrep : ∀ (f : PolyAmbient (k + 1)) (j : ℕ), ∃ a : PolyBase k, ∃ b : posPolySubmonoid k,
        (toPoly f).coeff j = algebraMap (PolyBase k) (PolyFrac k) a /
          algebraMap (PolyBase k) (PolyFrac k) b.1 :=
      fun f j ↦ isPosDenom_coeff_toPoly f j
    choose a b hab using hrep
    let B : ℕ → posPolySubmonoid k := fun j ↦ ∏ f ∈ F, b f j
    let num : PolyAmbient (k + 1) → ℕ → PolyBase k := fun f j ↦
      a f j * ∏ g ∈ F.erase f, (b g j).1
    let C : ℕ → posPolySubmonoid k := fun j ↦
      ⟨1 + ∑ f ∈ F, absPosPoly (num f j),
        mem_posPolySubmonoid_iff.mpr
          ⟨isNonnegCoeff_add_ne_zero one_ne_zero
            (by intro m; simp [MvPolynomial.coeff_one]; split_ifs <;> norm_num)
            (by
              intro m
              rw [MvPolynomial.coeff_sum]
              exact Finset.sum_nonneg fun f _ ↦ absPosPoly_coeff_nonneg (num f j) m),
          isNonnegCoeff_add (by intro m; simp [MvPolynomial.coeff_one]; split_ifs <;> norm_num)
            (by
              intro m
              rw [MvPolynomial.coeff_sum]
              exact Finset.sum_nonneg fun f _ ↦ absPosPoly_coeff_nonneg (num f j) m)⟩⟩
    let tPoly : Polynomial (PolyFrac k) :=
      ∑ j ∈ S, Polynomial.monomial j (algebraMap (PolyBase k) (PolyFrac k) (C j).1 /
        algebraMap (PolyBase k) (PolyFrac k) (B j).1)
    have ht0 : tPoly.coeff 0 = 0 := by
      change (Polynomial.lcoeff _ 0) tPoly = 0
      simp only [tPoly, map_sum, Polynomial.lcoeff_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h1 := hS_pos j hj
      rw [Polynomial.coeff_monomial]
      rw [Finsupp.single_apply]
      split_ifs with heq
      · omega
      · rfl
    have ht_denom : ∀ j : ℕ, IsPosDenom (tPoly.coeff j) := by
      intro j
      change IsPosDenom ((Polynomial.lcoeff _ j) tPoly)
      simp only [tPoly, map_sum, Polynomial.lcoeff_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
          exact ⟨(C j).1, B j, rfl⟩
        · intro i _ hij
          rw [Polynomial.coeff_monomial]
          rw [Finsupp.single_apply]
          split_ifs with heq
          · exact absurd heq hij
          · rfl
        · intro hnot; exact absurd hj hnot
      · have h0 : ∑ i ∈ S, (Polynomial.monomial i
            (algebraMap (PolyBase k) (PolyFrac k) (C i).1 /
              algebraMap (PolyBase k) (PolyFrac k) (B i).1)).coeff j = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Polynomial.coeff_monomial]
          rw [Finsupp.single_apply]
          split_ifs with heq
          · exact absurd (heq ▸ hi) hj
          · rfl
        rw [h0]
        exact isPosDenom_zero k
    let t : PolyAmbient (k + 1) := ofPoly tPoly ht0 ht_denom
    have ht_coeff : ∀ j : ℕ, (toPoly t).coeff j =
        if j ∈ S then algebraMap (PolyBase k) (PolyFrac k) (C j).1 /
          algebraMap (PolyBase k) (PolyFrac k) (B j).1 else 0 := by
      intro j
      rw [show toPoly t = tPoly from toPoly_ofPoly tPoly ht0 ht_denom]
      change (Polynomial.lcoeff _ j) tPoly = _
      simp only [tPoly, map_sum, Polynomial.lcoeff_apply]
      split_ifs with hj
      · rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
        · intro i _ hij
          rw [Polynomial.coeff_monomial]
          rw [Finsupp.single_apply]
          split_ifs with heq
          · exact absurd heq hij
          · rfl
        · intro hnot; exact absurd hj hnot
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with heq
        · exact absurd (heq ▸ hi) hj
        · rfl
    have hcoeff_sum_pos : ∀ f ∈ F, ∀ j ∈ S, IsPosFrac ((toPoly (f + t)).coeff j) := by
      intro f hf j hj
      rw [map_add, Polynomial.coeff_add, ht_coeff j, add_comm]
      simp only [hj, ↓reduceIte]
      have hB : (B j).1 = (b f j).1 * ∏ g ∈ F.erase f, (b g j).1 := by
        have h1 : (B j).1 = ∏ g ∈ F, (b g j).1 := prod_coe_posPolyEval F (fun g ↦ b g j)
        rw [h1, ← Finset.mul_prod_erase F (fun g ↦ (b g j).1) hf]
      have hprod_ne : algebraMap (PolyBase k) (PolyFrac k) (∏ g ∈ F.erase f, (b g j).1) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (prod_coe_posPolyEval (F.erase f) (fun g ↦ b g j) ▸
            (mem_posPolySubmonoid_iff.mp (∏ g ∈ F.erase f, b g j).2).1))
      have hf_eq : (toPoly f).coeff j = algebraMap (PolyBase k) (PolyFrac k) (num f j) /
          algebraMap (PolyBase k) (PolyFrac k) (B j).1 := by
        rw [hab f j, hB, map_mul, map_mul, mul_div_mul_right _ _ hprod_ne]
      rw [hf_eq, ← add_div]
      let rem : PolyBase k := 1 + ∑ g ∈ F.erase f, absPosPoly (num g j)
      have hrem_nn : IsNonnegCoeff rem := by
        intro m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one]
        refine add_nonneg (by split_ifs <;> norm_num) ?_
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_nonneg fun g _ ↦ absPosPoly_coeff_nonneg (num g j) m
      have hC_split : (C j).1 + num f j = (absPosPoly (num f j) + num f j) + rem := by
        have hsum := Finset.add_sum_erase F (fun g ↦ absPosPoly (num g j)) hf
        dsimp only [C, rem]
        rw [← hsum]
        ring
      have hsum_pos : (C j).1 + num f j ∈ posPolySubmonoid k := by
        rw [hC_split, mem_posPolySubmonoid_iff]
        have hfadd := (mem_posPolySubmonoid_iff.mp (absPosPoly_add_mem (num f j)))
        exact ⟨isNonnegCoeff_add_ne_zero hfadd.1 hfadd.2 hrem_nn,
          isNonnegCoeff_add hfadd.2 hrem_nn⟩
      refine ⟨⟨(C j).1 + num f j, hsum_pos⟩, B j, ?_⟩
      simp only [map_add]
    refine ⟨t, fun f hf ↦ ?_⟩
    rw [Set.mem_ofPred_eq, isPosPoly_succ_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · intro h0
      have h1s : (1 : ℕ) ∈ S := Finset.mem_insert_self 1 _
      have hcoeff1 := congrArg (fun r : PolyAmbient (k + 1) ↦ (toPoly r).coeff 1) h0
      rw [map_zero, Polynomial.coeff_zero] at hcoeff1
      exact (hcoeff_sum_pos f hf 1 h1s).ne_zero hcoeff1
    · by_cases hj : j ∈ S
      · right; exact hcoeff_sum_pos f hf j hj
      · left
        have hfj0 : (toPoly f).coeff j = 0 := by
          by_contra hne
          exact hj (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨f, hf, Polynomial.mem_support_iff.mpr hne⟩))
        rw [map_add, Polynomial.coeff_add, hfj0, zero_add, ht_coeff j]
        simp [hj]

/-- `posAddSubsemigroup n` is additively thick in `PolyAmbient n`. -/
theorem isAddThickSet_posAddSubsemigroup (n : ℕ) :
    Set.IsAddThickSet (posAddSubsemigroup n : Set (PolyAmbient n)) :=
  isAddThickSet_isPosPoly n

/-! ### 2. Evaluation, composition, lifting, and denominator clearing -/

/-- The inverse in `PolyFrac n` of a positive element `d : PolySpace n`. -/
def invPosFrac {n : ℕ} (d : PolySpace n) : PolyFrac n :=
  (ambientToFrac n d.1)⁻¹

theorem isPosFrac_invPosFrac {n : ℕ} (d : PolySpace n) : IsPosFrac (invPosFrac d) :=
  d.2.isPosFrac_ambientToFrac.inv

theorem isPosDenom_invPosFrac {n : ℕ} (d : PolySpace n) : IsPosDenom (invPosFrac d) :=
  (isPosFrac_invPosFrac d).isPosDenom

/-- Evaluate a polynomial `p : PolyAmbient (n + 1)` at `d : PolyAmbient n` inside `PolyFrac n`. -/
def evalFrac {n : ℕ} (p : PolyAmbient (n + 1)) (d : PolyAmbient n) : PolyFrac n :=
  (toPoly p).eval (ambientToFrac n d)

lemma evalFrac_def {n : ℕ} (p : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac p d = (toPoly p).eval (ambientToFrac n d) := by rfl

@[simp]
lemma evalFrac_zero {n : ℕ} (d : PolyAmbient n) : evalFrac 0 d = 0 := by
  simp [evalFrac]

@[simp]
lemma evalFrac_add {n : ℕ} (p q : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (p + q) d = evalFrac p d + evalFrac q d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_sub {n : ℕ} (p q : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (p - q) d = evalFrac p d - evalFrac q d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_neg {n : ℕ} (p : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (-p) d = -evalFrac p d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_mul {n : ℕ} (p q : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (p * q) d = evalFrac p d * evalFrac q d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_varX {n : ℕ} (d : PolyAmbient n) :
    evalFrac (varX n) d = ambientToFrac n d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_smulPosDenom {n : ℕ} (c : PolyFrac n) (hc : IsPosDenom c)
    (p : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (smulPosDenom c hc p) d = c * evalFrac p d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_posPow {n : ℕ} (p : PolyAmbient (n + 1)) (k : ℕ+) (d : PolyAmbient n) :
    evalFrac (posPow p k) d = evalFrac p d ^ (k : ℕ) := by
  induction k using PNat.recOn with
  | one => simp
  | succ k ih => rw [posPow_succ, evalFrac_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

@[simp]
lemma evalFrac_nsmul {n : ℕ} (k : ℕ) (p : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (k • p) d = (k : PolyFrac n) * evalFrac p d := by
  simp [evalFrac]

@[simp]
lemma evalFrac_zsmul {n : ℕ} (k : ℤ) (p : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (k • p) d = (k : PolyFrac n) * evalFrac p d := by
  simp [evalFrac]

/-- Canonical non-unital ring homomorphism `PolyAmbient (n + 1) →ₙ+* PolyFrac n` given by
evaluation at `d : PolyAmbient n`. -/
def evalFracHom {n : ℕ} (d : PolyAmbient n) : PolyAmbient (n + 1) →ₙ+* PolyFrac n where
  toFun p := evalFrac p d
  map_zero' := evalFrac_zero d
  map_add' p q := evalFrac_add p q d
  map_mul' p q := evalFrac_mul p q d

@[simp]
lemma evalFracHom_apply {n : ℕ} (d : PolyAmbient n) (p : PolyAmbient (n + 1)) :
    evalFracHom d p = evalFrac p d := by rfl

/-- Evaluating a positive polynomial `p` (`IsPosPoly`) at `d` (`IsPosPoly`) produces an
`IsPosFrac` element of `PolyFrac n`. -/
theorem IsPosPoly.isPosFrac_evalFrac {n : ℕ} {p : PolyAmbient (n + 1)} (hp : IsPosPoly p)
    {d : PolyAmbient n} (hd : IsPosPoly d) : IsPosFrac (evalFrac p d) := by
  have hd_frac : IsPosFrac (ambientToFrac n d) := hd.isPosFrac_ambientToFrac
  rw [isPosPoly_succ_iff] at hp
  have hpoly_ne : toPoly p ≠ 0 := fun h ↦ hp.1 (toPoly_injective (h.trans (map_zero toPoly).symm))
  have hpow : ∀ j : ℕ, IsPosFrac (ambientToFrac n d ^ j) := by
    intro j
    induction j with
    | zero => simpa using isPosFrac_natCast n 1
    | succ j ih => rw [pow_succ]; exact ih.mul hd_frac
  have hterm : ∀ j : ℕ, (toPoly p).coeff j * ambientToFrac n d ^ j = 0 ∨
      IsPosFrac ((toPoly p).coeff j * ambientToFrac n d ^ j) := by
    intro j
    rcases hp.2 j with hj0 | hjp
    · left; simp [hj0]
    · right; exact hjp.mul (hpow j)
  have hj0 : ∃ j ∈ (toPoly p).support, IsPosFrac ((toPoly p).coeff j * ambientToFrac n d ^ j) := by
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hpoly_ne
    refine ⟨j, hj, ?_⟩
    rcases hp.2 j with hj_zero | hjp
    · exact absurd hj_zero (Polynomial.mem_support_iff.mp hj)
    · exact hjp.mul (hpow j)
  rcases hj0 with ⟨j₀, hj₀_mem, hj₀_pos⟩
  have hsum : ∀ t : Finset ℕ, (∑ j ∈ t, (toPoly p).coeff j * ambientToFrac n d ^ j) = 0 ∨
      IsPosFrac (∑ j ∈ t, (toPoly p).coeff j * ambientToFrac n d ^ j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => left; simp
    | @insert r t hrt ih =>
      rw [Finset.sum_insert hrt]
      rcases hterm r with hr0 | hrp
      · rw [hr0, zero_add]; exact ih
      · exact Or.inr (hrp.add_nonneg ih)
  rw [evalFrac, Polynomial.eval_eq_sum]
  change IsPosFrac (∑ j ∈ (toPoly p).support, (toPoly p).coeff j * ambientToFrac n d ^ j)
  rw [← Finset.add_sum_erase _ _ hj₀_mem]
  exact hj₀_pos.add_nonneg (hsum _)

/-! ### 3. Composition and lifting of ambient polynomials -/

private def IsNonnegFracPoly {n : ℕ} (r : Polynomial (PolyFrac n)) : Prop :=
  ∀ j : ℕ, r.coeff j = 0 ∨ IsPosFrac (r.coeff j)

private lemma isNonnegFracPoly_zero (n : ℕ) : IsNonnegFracPoly (0 : Polynomial (PolyFrac n)) := by
  intro j; left; simp

private lemma isNonnegFracPoly_C {n : ℕ} {c : PolyFrac n} (hc : c = 0 ∨ IsPosFrac c) :
    IsNonnegFracPoly (Polynomial.C c) := by
  intro j
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · left; rfl

private lemma isNonnegFracPoly_add {n : ℕ} {p q : Polynomial (PolyFrac n)}
    (hp : IsNonnegFracPoly p) (hq : IsNonnegFracPoly q) : IsNonnegFracPoly (p + q) := by
  intro j
  rw [Polynomial.coeff_add]
  rcases hp j with hp0 | hpp
  · rw [hp0, zero_add]; exact hq j
  · exact Or.inr (hpp.add_nonneg (hq j))

private lemma isNonnegFracPoly_mul {n : ℕ} {p q : Polynomial (PolyFrac n)}
    (hp : IsNonnegFracPoly p) (hq : IsNonnegFracPoly q) : IsNonnegFracPoly (p * q) := by
  intro j
  rw [Polynomial.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      (∀ ab ∈ s, p.coeff ab.1 * q.coeff ab.2 = 0 ∨ IsPosFrac (p.coeff ab.1 * q.coeff ab.2)) →
      (∑ ab ∈ s, p.coeff ab.1 * q.coeff ab.2) = 0 ∨
        IsPosFrac (∑ ab ∈ s, p.coeff ab.1 * q.coeff ab.2) := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert ab s hab ih =>
      rw [Finset.sum_insert hab]
      have hab' := hs ab (Finset.mem_insert_self _ _)
      have hs' := ih fun cd hcd ↦ hs cd (Finset.mem_insert_of_mem hcd)
      rcases hab' with h0 | hpos
      · rw [h0, zero_add]; exact hs'
      · exact Or.inr (hpos.add_nonneg hs')
  refine hsum _ fun ab _ ↦ ?_
  rcases hp ab.1 with h0 | hpp
  · left; simp [h0]
  · rcases hq ab.2 with hq0 | hqp
    · left; simp [hq0]
    · right; exact hpp.mul hqp

private lemma isNonnegFracPoly_pow {n : ℕ} {p : Polynomial (PolyFrac n)}
    (hp : IsNonnegFracPoly p) (k : ℕ) : IsNonnegFracPoly (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isNonnegFracPoly_C (Or.inr (by simpa using isPosFrac_natCast n 1))
  | succ k ih => rw [pow_succ]; exact isNonnegFracPoly_mul ih hp

/-- Composition `p(q)` in `PolyAmbient (n + 1)`. -/
def compAmbient {n : ℕ} (p q : PolyAmbient (n + 1)) : PolyAmbient (n + 1) :=
  ofPoly ((toPoly p).comp (toPoly q)) (by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_toPoly,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_toPoly])
    (fun j ↦ by
      rw [toPoly_def, toPoly_def, ← Polynomial.map_comp, Polynomial.coeff_map]
      exact mem_posDenomSubring_iff.mp ((p.poly.comp q.poly).coeff j).2)

@[simp]
lemma toPoly_compAmbient {n : ℕ} (p q : PolyAmbient (n + 1)) :
    toPoly (compAmbient p q) = (toPoly p).comp (toPoly q) := by
  simp [compAmbient]

@[simp]
lemma compAmbient_varX_right {n : ℕ} (p : PolyAmbient (n + 1)) :
    compAmbient p (varX n) = p := by
  apply toPoly_injective
  simp

lemma evalFrac_compAmbient {n : ℕ} (p q : PolyAmbient (n + 1)) (d : PolyAmbient n) :
    evalFrac (compAmbient p q) d = (toPoly p).eval (evalFrac q d) := by
  simp [evalFrac, Polynomial.eval_comp]

theorem IsPosPoly.compAmbient {n : ℕ} {p q : PolyAmbient (n + 1)}
    (hp : IsPosPoly p) (hq : IsPosPoly q) :
    IsPosPoly (Papers.arxiv_2210_14311.compAmbient p q) := by
  rw [isPosPoly_succ_iff] at hp hq ⊢
  have hp_ne : toPoly p ≠ 0 := fun h ↦ hp.1 (toPoly_injective (h.trans (map_zero toPoly).symm))
  have hq_ne : toPoly q ≠ 0 := fun h ↦ hq.1 (toPoly_injective (h.trans (map_zero toPoly).symm))
  have hq_deg : (toPoly q).natDegree ≠ 0 := by
    intro h0
    apply hq_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, coeff_zero_toPoly, Polynomial.C_0]
  have hcomp_ne : (toPoly p).comp (toPoly q) ≠ 0 := by
    intro h0
    rw [Polynomial.comp_eq_zero_iff] at h0
    rcases h0 with hp0 | ⟨_, hC⟩
    · exact hp_ne hp0
    · exact hq_deg (by rw [hC, Polynomial.natDegree_C])
  refine ⟨fun h ↦ hcomp_ne (by rw [← toPoly_compAmbient, h, map_zero]), fun j ↦ ?_⟩
  rw [toPoly_compAmbient]
  have hsum : IsNonnegFracPoly ((toPoly p).comp (toPoly q)) := by
    rw [← Polynomial.sum_monomial_eq (toPoly p)]
    have hfin : ∀ t : Finset ℕ, IsNonnegFracPoly
        ((∑ i ∈ t, Polynomial.monomial i ((toPoly p).coeff i)).comp (toPoly q)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simpa using isNonnegFracPoly_zero n
      | @insert i t hit ih =>
        rw [Finset.sum_insert hit, Polynomial.add_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
        exact isNonnegFracPoly_add
          (isNonnegFracPoly_mul (isNonnegFracPoly_C (hp.2 i)) (isNonnegFracPoly_pow hq.2 i)) ih
    exact hfin (toPoly p).support
  exact hsum j

/-- Lift a polynomial from `PolyAmbient (n + 1)` to `PolyAmbient (n + 2)` by embedding coefficients
via `embedFrac n` while keeping the top indeterminate `X`. -/
def liftPoly {n : ℕ} (p : PolyAmbient (n + 1)) : PolyAmbient (n + 2) :=
  ofPoly ((toPoly p).map (embedFrac n)) (by simp) fun j ↦ by
    rw [Polynomial.coeff_map]
    exact (isPosDenom_coeff_toPoly p j).embedFrac

@[simp]
lemma toPoly_liftPoly {n : ℕ} (p : PolyAmbient (n + 1)) :
    toPoly (liftPoly p) = (toPoly p).map (embedFrac n) := by
  simp [liftPoly]

theorem IsPosPoly.liftPoly {n : ℕ} {p : PolyAmbient (n + 1)} (hp : IsPosPoly p) :
    IsPosPoly (Papers.arxiv_2210_14311.liftPoly p) := by
  rw [isPosPoly_succ_iff] at hp ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · intro h0
    apply hp.1
    apply toPoly_injective
    have h1 := congrArg toPoly h0
    rw [toPoly_liftPoly, map_zero] at h1
    rw [map_zero]
    exact Polynomial.map_injective (embedFrac n) (embedFrac_injective n)
      (h1.trans (Polynomial.map_zero (embedFrac n)).symm)
  · rw [toPoly_liftPoly, Polynomial.coeff_map]
    rcases hp.2 j with hj0 | hjp
    · left; simp [hj0]
    · right; exact hjp.embedFrac

lemma evalFrac_liftPoly_eq_ambientToFrac_comp {n : ℕ} (p q : PolyAmbient (n + 1)) :
    evalFrac (liftPoly p) q = ambientToFrac (n + 1) (compAmbient p q) := by
  rw [evalFrac, toPoly_liftPoly, Polynomial.eval_map]
  conv_rhs =>
    rw [ambientToFrac_succ, toPoly_compAmbient, Polynomial.eval₂_comp, ← ambientToFrac_succ]

lemma ambientToFrac_smulPosDenom {n : ℕ} (c : PolyFrac n) (hc : IsPosDenom c)
    (q : PolyAmbient (n + 1)) :
    ambientToFrac (n + 1) (smulPosDenom c hc q) = embedFrac n c * ambientToFrac (n + 1) q := by
  rw [ambientToFrac_succ, ambientToFrac_succ, toPoly_smulPosDenom, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]

theorem polyFrac_natCast_injective (n : ℕ) :
    Function.Injective (Nat.cast : ℕ → PolyFrac n) := by
  intro a b hab
  have h0 : algebraMap (PolyBase n) (PolyFrac n) (MvPolynomial.C (a : ℚ)) =
      algebraMap (PolyBase n) (PolyFrac n) (MvPolynomial.C (b : ℚ)) := by
    simpa only [← MvPolynomial.algebraMap_eq, map_natCast] using hab
  exact Nat.cast_injective (MvPolynomial.C_injective _ _
    (IsFractionRing.injective (PolyBase n) (PolyFrac n) h0))

/-! ### 4. Integral polynomials, denominator clearing, and finite avoidance -/

/-- Embed an integral zero-constant polynomial `p : Polynomial ℤ` (`p.eval 0 = 0`) into
`PolyAmbient (n + 1)`. -/
def embedIntPoly (n : ℕ) (p : Polynomial ℤ) (hp0 : p.eval 0 = 0) : PolyAmbient (n + 1) :=
  ofPoly (p.map (Int.castRingHom (PolyFrac n)))
    (by rw [Polynomial.coeff_map, ← Polynomial.coeff_zero_eq_eval_zero] at *; simp [hp0])
    fun j ↦ by
      rw [Polynomial.coeff_map]
      exact ⟨(p.coeff j : PolyBase n), 1, by simp⟩

@[simp]
lemma toPoly_embedIntPoly (n : ℕ) (p : Polynomial ℤ) (hp0 : p.eval 0 = 0) :
    toPoly (embedIntPoly n p hp0) = p.map (Int.castRingHom (PolyFrac n)) := by
  simp [embedIntPoly]

@[simp]
lemma evalFrac_embedIntPoly (n : ℕ) (p : Polynomial ℤ) (hp0 : p.eval 0 = 0) (d : PolyAmbient n) :
    evalFrac (embedIntPoly n p hp0) d =
      ambientToFrac n
        (∑ j ∈ p.support, if hj : 0 < j then (p.coeff j) • posPow d ⟨j, hj⟩ else 0) := by
  classical
  have hd_pow : ∀ k : ℕ+, ambientToFrac n (posPow d k) = ambientToFrac n d ^ (k : ℕ) := by
    intro k
    induction k using PNat.recOn with
    | one => simp
    | succ k ih => rw [posPow_succ, map_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]
  rw [evalFrac, toPoly_embedIntPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjpos : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    subst hj0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hp0
    exact Polynomial.mem_support_iff.mp hj hp0
  simp only [hjpos, ↓reduceDIte, map_zsmul, hd_pow ⟨j, hjpos⟩, PNat.mk_coe, eq_intCast,
    zsmul_eq_mul]

private lemma polyBaseZero_eq_C (f : PolyBase 0) :
    f = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f) := by
  induction f using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
  | mul_X p i _ => exact Fin.elim0 i

private lemma polyFracZero_eq_rat (x : PolyFrac 0) :
    ∃ q : ℚ, x = algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C q) ∧
      (IsPosFrac x → 0 < q) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (PolyBase 0) x
  have ha := polyBaseZero_eq_C a
  have hb_eq := polyBaseZero_eq_C b
  set qa := MvPolynomial.eval Fin.elim0 a
  set qb := MvPolynomial.eval Fin.elim0 b
  have hqb : qb ≠ 0 := by
    intro h0
    apply nonZeroDivisors.ne_zero hb
    rw [hb_eq, h0, map_zero]
  have hdiv_alg : ∀ r s : ℚ,
      algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C r) /
        algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C s) =
      algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C (r / s)) := by
    intro r s
    simp only [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ (PolyBase 0),
      map_div₀]
  refine ⟨qa / qb, ?_, ?_⟩
  · rw [ha, hb_eq, hdiv_alg]
  · intro hpos
    rcases hpos with ⟨a', b', hab'⟩
    have ha'_mem := mem_posPolySubmonoid_iff.mp a'.2
    have hb'_mem := mem_posPolySubmonoid_iff.mp b'.2
    have ha'_eq := polyBaseZero_eq_C a'.1
    have hb'_eq := polyBaseZero_eq_C b'.1
    set qa' := MvPolynomial.eval Fin.elim0 a'.1
    set qb' := MvPolynomial.eval Fin.elim0 b'.1
    have ha'_pos : 0 < qa' := by
      have hc0 := ha'_mem.2 0
      have hc_ne : a'.1.coeff 0 ≠ 0 := fun h0 ↦ ha'_mem.1 (by
        rw [ha'_eq] at h0 ⊢
        simp only [MvPolynomial.coeff_C, ↓reduceIte] at h0
        rw [h0, map_zero])
      rw [ha'_eq] at hc0 hc_ne
      simp only [MvPolynomial.coeff_C, ↓reduceIte] at hc0 hc_ne
      exact lt_of_le_of_ne hc0 (Ne.symm hc_ne)
    have hb'_pos : 0 < qb' := by
      have hc0 := hb'_mem.2 0
      have hc_ne : b'.1.coeff 0 ≠ 0 := fun h0 ↦ hb'_mem.1 (by
        rw [hb'_eq] at h0 ⊢
        simp only [MvPolynomial.coeff_C, ↓reduceIte] at h0
        rw [h0, map_zero])
      rw [hb'_eq] at hc0 hc_ne
      simp only [MvPolynomial.coeff_C, ↓reduceIte] at hc0 hc_ne
      exact lt_of_le_of_ne hc0 (Ne.symm hc_ne)
    have hcmp : algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C (qa / qb)) =
        algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C (qa' / qb')) := by
      rw [← hdiv_alg qa qb, ← ha, ← hb_eq, hab', ha'_eq, hb'_eq, hdiv_alg]
    have hq_eq : qa / qb = qa' / qb' :=
      MvPolynomial.C_injective _ _ (IsFractionRing.injective (PolyBase 0) (PolyFrac 0) hcmp)
    rw [hq_eq]
    exact div_pos ha'_pos hb'_pos

private lemma finSuccEquiv_isNonnegCoeff {m : ℕ} (f : PolyBase (m + 1)) (hf : IsNonnegCoeff f)
    (j : ℕ) : IsNonnegCoeff ((MvPolynomial.finSuccEquiv ℚ m f).coeff j) := by
  classical
  have hsum : ∀ (p q : Polynomial (PolyBase m)), (∀ r, IsNonnegCoeff (p.coeff r)) →
      (∀ r, IsNonnegCoeff (q.coeff r)) → ∀ r, IsNonnegCoeff ((p + q).coeff r) := by
    intro p q hp hq r
    rw [Polynomial.coeff_add]
    exact isNonnegCoeff_add (hp r) (hq r)
  have hmul : ∀ (p q : Polynomial (PolyBase m)), (∀ r, IsNonnegCoeff (p.coeff r)) →
      (∀ r, IsNonnegCoeff (q.coeff r)) → ∀ r, IsNonnegCoeff ((p * q).coeff r) := by
    intro p q hp hq r
    rw [Polynomial.coeff_mul]
    have hfin : ∀ s : Finset (ℕ × ℕ), IsNonnegCoeff
        (∑ ab ∈ s, p.coeff ab.1 * q.coeff ab.2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ab s hab ih =>
        rw [Finset.sum_insert hab]
        exact isNonnegCoeff_add (isNonnegCoeff_mul (hp ab.1) (hq ab.2)) ih
    exact hfin _
  have hpow : ∀ (p : Polynomial (PolyBase m)), (∀ r, IsNonnegCoeff (p.coeff r)) → ∀ k r,
      IsNonnegCoeff ((p ^ k).coeff r) := by
    intro p hp k
    induction k with
    | zero =>
      intro r
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact isNonnegCoeff_one m
      · exact isNonnegCoeff_zero m
    | succ k ih => exact hmul _ p ih hp
  have hmon : ∀ (u : Fin (m + 1) →₀ ℕ) (c : ℚ), 0 ≤ c → ∀ r,
      IsNonnegCoeff ((MvPolynomial.finSuccEquiv ℚ m (MvPolynomial.monomial u c)).coeff r) := by
    intro u c hc
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    simp_rw [map_pow]
    refine hmul _ _ ?_ ?_
    · intro r
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      change IsNonnegCoeff ((Polynomial.C (MvPolynomial.C c)).coeff r)
      rw [Polynomial.coeff_C]
      split_ifs
      · intro w; rw [MvPolynomial.coeff_C]; split_ifs
        · exact hc
        · exact le_rfl
      · exact isNonnegCoeff_zero m
    · have hprod : ∀ (s : Finset (Fin (m + 1))), ∀ r,
          IsNonnegCoeff ((∏ i ∈ s, (MvPolynomial.finSuccEquiv ℚ m (MvPolynomial.X i)) ^ u i).coeff
            r) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro r
          rw [Finset.prod_empty, Polynomial.coeff_one]
          split_ifs
          · exact isNonnegCoeff_one m
          · exact isNonnegCoeff_zero m
        | @insert i s his ih =>
          rw [Finset.prod_insert his]
          refine hmul _ _ (hpow _ ?_ (u i)) ih
          refine Fin.cases ?_ ?_ i
          · intro r
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.coeff_X]
            split_ifs
            · exact isNonnegCoeff_one m
            · exact isNonnegCoeff_zero m
          · intro i' r
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_C]
            split_ifs
            · intro w; rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num
            · exact isNonnegCoeff_zero m
      exact hprod u.support
  have hf_sum : ∀ s : Finset (Fin (m + 1) →₀ ℕ), ∀ r, IsNonnegCoeff
      ((MvPolynomial.finSuccEquiv ℚ m (∑ u ∈ s, MvPolynomial.monomial u (f.coeff u))).coeff r) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro r; simp
    | @insert u s hus ih =>
      rw [Finset.sum_insert hus, map_add]
      exact hsum _ _ (hmon u (f.coeff u) (hf u)) ih
  rw [MvPolynomial.as_sum f]
  exact hf_sum f.support j

/-- Nonempty finite sums of `IsPosPoly` elements satisfy `IsPosPoly`. -/
theorem IsPosPoly.finset_sum {n : ℕ} {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    (f : ι → PolyAmbient n) (hf : ∀ i ∈ t, IsPosPoly (f i)) : IsPosPoly (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_insert_self _ _)
    · exact (hf a (Finset.mem_insert_self _ _)).add
        (ih hs fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Simultaneous denominator clearing along a single positive scale `v₀ : PolySpace n` for any
finite set `F : Finset (PolyAmbient (n + 1))`. Every `p ∈ F` and every `k : ℕ+` yields an exact
`PolyAmbient n` polynomial value that also satisfies `IsPosPoly` when `IsPosPoly p`. -/
theorem exists_clearEval_finset (n : ℕ) (F : Finset (PolyAmbient (n + 1))) :
    ∃ (v₀ : PolySpace n) (w : PolyAmbient (n + 1) → ℕ → PolyAmbient n),
      (∀ p ∈ F, ∀ j ∈ (toPoly p).support, IsPosPoly p → IsPosPoly (w p j)) ∧
      (∀ p ∈ F, ∀ k : ℕ+, evalFrac p ((k : ℕ) • v₀.1) =
        ambientToFrac n (∑ j ∈ (toPoly p).support, ((k : ℕ) ^ j) • w p j) ∧
        (IsPosPoly p → IsPosPoly (∑ j ∈ (toPoly p).support, ((k : ℕ) ^ j) • w p j))) := by
  classical
  cases n with
  | zero =>
    have hrat : ∀ (p : PolyAmbient 1) (j : ℕ), ∃ q : ℚ,
        (toPoly p).coeff j = algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C q) ∧
          (IsPosFrac ((toPoly p).coeff j) → 0 < q) :=
      fun p j ↦ polyFracZero_eq_rat ((toPoly p).coeff j)
    choose q hq_eq hq_pos using hrat
    let L : ℕ := ∏ p ∈ F, ∏ j ∈ (toPoly p).support, (q p j).den
    have hL_pos : 0 < L := Nat.pos_of_ne_zero <|
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ (q p j).den_nz
    let v₀ : PolySpace 0 := ⟨ambientIntEquiv.symm (L : ℤ), by
      rw [isPosPoly_zero_iff, ambientIntEquiv_apply_symm]
      exact Int.natCast_pos.mpr hL_pos⟩
    let w : PolyAmbient 1 → ℕ → PolyAmbient 0 := fun p j ↦
      ambientIntEquiv.symm ((q p j).num * ((L ^ j / (q p j).den : ℕ) : ℤ))
    refine ⟨v₀, w, ?_, ?_⟩
    · intro p hp j hj hp_pos
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        exact Polynomial.mem_support_iff.mp hj (coeff_zero_toPoly p)
      have hden_dvd : (q p j).den ∣ L ^ j := by
        have h1 : (q p j).den ∣ ∏ i ∈ (toPoly p).support, (q p i).den :=
          Finset.dvd_prod_of_mem (fun i ↦ (q p i).den) hj
        have h2 : (∏ i ∈ (toPoly p).support, (q p i).den) ∣ L :=
          Finset.dvd_prod_of_mem (fun r ↦ ∏ i ∈ (toPoly r).support, (q r i).den) hp
        exact (h1.trans h2).trans (dvd_pow_self _ (Nat.ne_of_gt hj_pos))
      have hquot_pos : 0 < L ^ j / (q p j).den :=
        Nat.div_pos (Nat.le_of_dvd (pow_pos hL_pos j) hden_dvd) (q p j).pos
      have hj_frac : IsPosFrac ((toPoly p).coeff j) := by
        rcases (isPosPoly_succ_iff p).mp hp_pos |>.2 j with hc0 | hcpos
        · exact absurd hc0 (Polynomial.mem_support_iff.mp hj)
        · exact hcpos
      have hnum_pos : 0 < (q p j).num := Rat.num_pos.mpr (hq_pos p j hj_frac)
      rw [isPosPoly_zero_iff, ambientIntEquiv_apply_symm]
      exact mul_pos hnum_pos (Int.natCast_pos.mpr hquot_pos)
    · intro p hp k
      have hw_sum : evalFrac p ((k : ℕ) • v₀.1) =
          ambientToFrac 0 (∑ j ∈ (toPoly p).support, ((k : ℕ) ^ j) • w p j) := by
        rw [evalFrac, Polynomial.eval_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_pos : 0 < j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          subst hj0
          exact Polynomial.mem_support_iff.mp hj (coeff_zero_toPoly p)
        have hden_dvd : (q p j).den ∣ L ^ j := by
          have h1 : (q p j).den ∣ ∏ i ∈ (toPoly p).support, (q p i).den :=
            Finset.dvd_prod_of_mem (fun i ↦ (q p i).den) hj
          have h2 : (∏ i ∈ (toPoly p).support, (q p i).den) ∣ L :=
            Finset.dvd_prod_of_mem (fun r ↦ ∏ i ∈ (toPoly r).support, (q r i).den) hp
          exact (h1.trans h2).trans (dvd_pow_self _ (Nat.ne_of_gt hj_pos))
        have hmul_den : ((q p j).den : ℚ) * q p j = ((q p j).num : ℚ) :=
          Rat.den_mul_eq_num _
        have hrat_eq : ((q p j).num : ℚ) * ((L ^ j / (q p j).den : ℕ) : ℚ) =
            q p j * (L : ℚ) ^ j := by
          have hdiv : ((L ^ j / (q p j).den : ℕ) : ℚ) * ((q p j).den : ℚ) = (L : ℚ) ^ j := by
            exact_mod_cast Nat.div_mul_cancel hden_dvd
          calc ((q p j).num : ℚ) * ((L ^ j / (q p j).den : ℕ) : ℚ)
              = (((q p j).den : ℚ) * q p j) * ((L ^ j / (q p j).den : ℕ) : ℚ) := by
                rw [hmul_den]
            _ = q p j * (((L ^ j / (q p j).den : ℕ) : ℚ) * ((q p j).den : ℚ)) := by ring
            _ = q p j * (L : ℚ) ^ j := by rw [hdiv]
        have hv : ambientToFrac 0 ((k : ℕ) • v₀.1) =
            ((k : ℕ) : PolyFrac 0) * (L : PolyFrac 0) := by
          rw [map_nsmul, ambientToFrac_zero, ambientIntEquiv_apply_symm, Int.cast_natCast,
            nsmul_eq_mul]
        have hc : (toPoly p).coeff j = (q p j : PolyFrac 0) := by
          rw [hq_eq p j, ← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply ℚ (PolyBase 0), eq_ratCast]
        have hwj : ambientToFrac 0 (((k : ℕ) ^ j) • w p j) =
            ((k : ℕ) : PolyFrac 0) ^ j *
              (((q p j).num : PolyFrac 0) * ((L ^ j / (q p j).den : ℕ) : PolyFrac 0)) := by
          rw [map_nsmul, ambientToFrac_zero, ambientIntEquiv_apply_symm, Int.cast_mul,
            Int.cast_natCast, nsmul_eq_mul, Nat.cast_pow]
        have hrat_frac :
            ((q p j).num : PolyFrac 0) * ((L ^ j / (q p j).den : ℕ) : PolyFrac 0) =
              (q p j : PolyFrac 0) * (L : PolyFrac 0) ^ j := by
          have h := congrArg (algebraMap ℚ (PolyFrac 0)) hrat_eq
          simpa only [map_mul, map_pow, map_intCast, map_natCast, eq_ratCast] using h
        change (toPoly p).coeff j * (ambientToFrac 0 ((k : ℕ) • v₀.1)) ^ j =
          ambientToFrac 0 (((k : ℕ) ^ j) • w p j)
        rw [hv, hc, hwj, hrat_frac, mul_pow]
        ring
      refine ⟨hw_sum, fun hp_pos ↦ ?_⟩
      have hp_ne : toPoly p ≠ 0 := fun h ↦
        hp_pos.ne_zero (toPoly_injective (h.trans (map_zero toPoly).symm))
      refine IsPosPoly.finset_sum (Polynomial.support_nonempty.mpr hp_ne) _ fun j hj ↦ ?_
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        exact Polynomial.mem_support_iff.mp hj (coeff_zero_toPoly p)
      have hden_dvd : (q p j).den ∣ L ^ j := by
        have h1 : (q p j).den ∣ ∏ i ∈ (toPoly p).support, (q p i).den :=
          Finset.dvd_prod_of_mem (fun i ↦ (q p i).den) hj
        have h2 : (∏ i ∈ (toPoly p).support, (q p i).den) ∣ L :=
          Finset.dvd_prod_of_mem (fun r ↦ ∏ i ∈ (toPoly r).support, (q r i).den) hp
        exact (h1.trans h2).trans (dvd_pow_self _ (Nat.ne_of_gt hj_pos))
      have hquot_pos : 0 < L ^ j / (q p j).den :=
        Nat.div_pos (Nat.le_of_dvd (pow_pos hL_pos j) hden_dvd) (q p j).pos
      have hj_frac : IsPosFrac ((toPoly p).coeff j) := by
        rcases (isPosPoly_succ_iff p).mp hp_pos |>.2 j with hc0 | hcpos
        · exact absurd hc0 (Polynomial.mem_support_iff.mp hj)
        · exact hcpos
      have hwj : IsPosPoly (w p j) := by
        rw [isPosPoly_zero_iff, ambientIntEquiv_apply_symm]
        exact mul_pos (Rat.num_pos.mpr (hq_pos p j hj_frac)) (Int.natCast_pos.mpr hquot_pos)
      exact hwj.nsmul (pow_pos k.pos j)
  | succ m =>
    have hcoeff : ∀ (p : PolyAmbient (m + 2)) (j : ℕ), ∃ a : PolyBase (m + 1),
        ∃ b : posPolySubmonoid (m + 1),
          (toPoly p).coeff j = algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) a /
            algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) b.1 ∧
          (IsPosFrac ((toPoly p).coeff j) → a ∈ posPolySubmonoid (m + 1)) := by
      intro p j
      by_cases hpf : IsPosFrac ((toPoly p).coeff j)
      · rcases hpf with ⟨a, b, hab⟩
        exact ⟨a.1, b, hab, fun _ ↦ a.2⟩
      · rcases isPosDenom_coeff_toPoly p j with ⟨a, b, hab⟩
        exact ⟨a, b, hab, fun h ↦ absurd h hpf⟩
    choose a b hab ha_pos using hcoeff
    let B : posPolySubmonoid (m + 1) := ∏ p ∈ F, ∏ j ∈ (toPoly p).support, b p j
    have hX0_mem :
        (MvPolynomial.X (0 : Fin (m + 1)) : PolyBase (m + 1)) ∈ posPolySubmonoid (m + 1) := by
      rw [mem_posPolySubmonoid_iff]
      refine ⟨fun h ↦ by
          have h1 := congrArg (fun g : PolyBase (m + 1) ↦ g.coeff (Finsupp.single 0 1)) h
          simp at h1, fun u ↦ ?_⟩
      rw [MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    have hfinSucc_zero : ∀ g : PolyBase (m + 1),
        (MvPolynomial.finSuccEquiv ℚ m (g * MvPolynomial.X 0)).coeff 0 = 0 := by
      intro g
      rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_zero, mul_zero]
    let mkBase : ∀ f : PolyBase (m + 1),
        (MvPolynomial.finSuccEquiv ℚ m f).coeff 0 = 0 → PolyAmbient (m + 1) :=
      fun f hf0 ↦
        ofPoly (((MvPolynomial.finSuccEquiv ℚ m) f).map (algebraMap (PolyBase m) (PolyFrac m)))
          (by rw [Polynomial.coeff_map, hf0, map_zero])
          (fun r ↦ by
            rw [Polynomial.coeff_map]
            exact ⟨(MvPolynomial.finSuccEquiv ℚ m f).coeff r, 1, by simp⟩)
    have hmkBase_frac : ∀ (f : PolyBase (m + 1))
        (hf0 : (MvPolynomial.finSuccEquiv ℚ m f).coeff 0 = 0),
        ambientToFrac (m + 1) (mkBase f hf0) =
          algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) f := by
      intro f hf0
      rw [ambientToFrac_succ]
      simp only [mkBase, toPoly_ofPoly]
      rw [eval₂_embedFrac_map, AlgEquiv.symm_apply_apply]
    have hmkBase_pos : ∀ (f : PolyBase (m + 1))
        (hf0 : (MvPolynomial.finSuccEquiv ℚ m f).coeff 0 = 0),
        f ∈ posPolySubmonoid (m + 1) → IsPosPoly (mkBase f hf0) := by
      intro f hf0 hf
      rw [mem_posPolySubmonoid_iff] at hf
      rw [isPosPoly_succ_iff]
      refine ⟨?_, fun r ↦ ?_⟩
      · intro h0
        apply hf.1
        have h1 := congrArg toPoly h0
        simp only [mkBase, toPoly_ofPoly, map_zero] at h1
        have h2 : MvPolynomial.finSuccEquiv ℚ m f = 0 :=
          Polynomial.map_injective (algebraMap (PolyBase m) (PolyFrac m))
            (IsFractionRing.injective (PolyBase m) (PolyFrac m))
            (h1.trans (Polynomial.map_zero _).symm)
        exact (MvPolynomial.finSuccEquiv ℚ m).injective (h2.trans (map_zero _).symm)
      · simp only [mkBase, toPoly_ofPoly, Polynomial.coeff_map]
        set c := (MvPolynomial.finSuccEquiv ℚ m f).coeff r
        by_cases hc : c = 0
        · left; rw [hc, map_zero]
        · right
          refine ⟨⟨c, mem_posPolySubmonoid_iff.mpr ⟨hc, finSuccEquiv_isNonnegCoeff f hf.2 r⟩⟩,
            1, by simp⟩
    let v₀ : PolySpace (m + 1) :=
      ⟨mkBase (B.1 * MvPolynomial.X 0) (hfinSucc_zero B.1),
        hmkBase_pos _ (hfinSucc_zero B.1) ((posPolySubmonoid (m + 1)).mul_mem B.2 hX0_mem)⟩
    let B_rem : PolyAmbient (m + 2) → ℕ → posPolySubmonoid (m + 1) := fun p j ↦
      (∏ j' ∈ (toPoly p).support.erase j, b p j') *
        ∏ p' ∈ F.erase p, ∏ j' ∈ (toPoly p').support, b p' j'
    let w_base : PolyAmbient (m + 2) → ℕ → PolyBase (m + 1) := fun p j ↦
      a p j * (B_rem p j).1 * B.1 ^ (j - 1) * (MvPolynomial.X 0) ^ (j - 1) * MvPolynomial.X 0
    let w : PolyAmbient (m + 2) → ℕ → PolyAmbient (m + 1) := fun p j ↦
      mkBase (w_base p j) (hfinSucc_zero _)
    have hB_split : ∀ {p : PolyAmbient (m + 2)} {j : ℕ},
        p ∈ F → j ∈ (toPoly p).support → B.1 = (b p j).1 * (B_rem p j).1 := by
      intro p j hp hj
      have h1 : B = (∏ j' ∈ (toPoly p).support, b p j') *
          ∏ p' ∈ F.erase p, ∏ j' ∈ (toPoly p').support, b p' j' :=
        (Finset.mul_prod_erase F (fun p' ↦ ∏ j' ∈ (toPoly p').support, b p' j') hp).symm
      have h2 : (∏ j' ∈ (toPoly p).support, b p j') =
          b p j * ∏ j' ∈ (toPoly p).support.erase j, b p j' :=
        (Finset.mul_prod_erase (toPoly p).support (fun j' ↦ b p j') hj).symm
      have h3 : B = b p j * B_rem p j := by
        dsimp only [B_rem]
        rw [h1, h2, mul_assoc]
      exact congrArg Subtype.val h3
    have hw_pos : ∀ p ∈ F, ∀ j ∈ (toPoly p).support, IsPosPoly p → IsPosPoly (w p j) := by
      intro p _ j hj hp_pos
      have hj_frac : IsPosFrac ((toPoly p).coeff j) := by
        rcases (isPosPoly_succ_iff p).mp hp_pos |>.2 j with hc0 | hcpos
        · exact absurd hc0 (Polynomial.mem_support_iff.mp hj)
        · exact hcpos
      have ha_mem : a p j ∈ posPolySubmonoid (m + 1) := ha_pos p j hj_frac
      have hwb : w_base p j ∈ posPolySubmonoid (m + 1) := by
        refine (posPolySubmonoid (m + 1)).mul_mem ?_ hX0_mem
        refine (posPolySubmonoid (m + 1)).mul_mem ?_
          ((posPolySubmonoid (m + 1)).pow_mem hX0_mem _)
        refine (posPolySubmonoid (m + 1)).mul_mem ?_
          ((posPolySubmonoid (m + 1)).pow_mem B.2 _)
        exact (posPolySubmonoid (m + 1)).mul_mem ha_mem (B_rem p j).2
      exact hmkBase_pos (w_base p j) (hfinSucc_zero _) hwb
    refine ⟨v₀, w, hw_pos, fun p hp k ↦ ?_⟩
    have hw_sum : evalFrac p ((k : ℕ) • v₀.1) =
        ambientToFrac (m + 1) (∑ j ∈ (toPoly p).support, ((k : ℕ) ^ j) • w p j) := by
      rw [evalFrac, Polynomial.eval_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        exact Polynomial.mem_support_iff.mp hj (coeff_zero_toPoly p)
      have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
      have hv₀ : ambientToFrac (m + 1) v₀.1 =
          algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (B.1 * MvPolynomial.X 0) :=
        hmkBase_frac _ (hfinSucc_zero B.1)
      have hwj : ambientToFrac (m + 1) (w p j) =
          algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (w_base p j) :=
        hmkBase_frac _ (hfinSucc_zero _)
      change (toPoly p).coeff j * (ambientToFrac (m + 1) ((k : ℕ) • v₀.1)) ^ j =
        ambientToFrac (m + 1) (((k : ℕ) ^ j) • w p j)
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, hv₀, hwj, mul_pow, map_mul,
        mul_pow, hab p j]
      have hb_ne : algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (b p j).1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (mem_posPolySubmonoid_iff.mp (b p j).2).1)
      have hB_pow : algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) B.1 ^ j =
          algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (b p j).1 *
            (algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (B_rem p j).1 *
              algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) B.1 ^ (j - 1)) := by
        conv_lhs => rw [← hj_sub, pow_succ']; arg 1; rw [hB_split hp hj]
        simp only [map_mul, mul_assoc]
      have hX_pow :
          algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0) ^ j =
            algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0) ^ (j - 1) *
              algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0) := by
        conv_lhs => rw [← hj_sub, pow_succ]
      have hwb_frac : algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (w_base p j) =
          algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (a p j) *
            algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (B_rem p j).1 *
            algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) B.1 ^ (j - 1) *
            algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0) ^ (j - 1) *
            algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0) := by
        simp only [w_base, map_mul, map_pow]
      rw [hB_pow, hX_pow, hwb_frac, Nat.cast_pow]
      set A := algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (a p j)
      set D := algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (b p j).1
      set R := algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (B_rem p j).1
      set BP := algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) B.1 ^ (j - 1)
      set XP := algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0) ^ (j - 1)
      set X0 := algebraMap (PolyBase (m + 1)) (PolyFrac (m + 1)) (MvPolynomial.X 0)
      set K := ((k : ℕ) : PolyFrac (m + 1)) ^ j
      calc (A / D) * (K * ((D * (R * BP)) * (XP * X0)))
          = K * ((A / D * D) * (R * BP * XP * X0)) := by ring
        _ = K * (A * (R * BP * XP * X0)) := by rw [div_mul_cancel₀ _ hb_ne]
        _ = K * (A * R * BP * XP * X0) := by ring
    refine ⟨hw_sum, fun hp_pos ↦ ?_⟩
    have hp_ne : toPoly p ≠ 0 := fun h ↦
      hp_pos.ne_zero (toPoly_injective (h.trans (map_zero toPoly).symm))
    have hsupp_ne : (toPoly p).support.Nonempty := Polynomial.support_nonempty.mpr hp_ne
    exact IsPosPoly.finset_sum hsupp_ne _ fun j hj ↦
      (hw_pos p hp j hj hp_pos).nsmul (pow_pos k.pos j)

/-- Above an explicit threshold `R₀ : ℕ+`, scaling `v₀` avoids any finite `Avoid` set,
makes `p ↦ evalFrac p ((k : ℕ) • v₀.1)` injective on a finite set `P`, and avoids `1`. -/
theorem exists_scale_avoid_evalFrac_inj_ne_one (n : ℕ) (P : Finset (PolyAmbient (n + 1)))
    (Avoid : Finset (PolyAmbient n)) (v₀ : PolySpace n) :
    ∃ R₀ : ℕ+, ∀ k : ℕ+, R₀ ≤ k →
      ((k : ℕ) • v₀.1) ∉ Avoid ∧
      Set.InjOn (fun p ↦ evalFrac p ((k : ℕ) • v₀.1)) (P : Set (PolyAmbient (n + 1))) ∧
      ∀ p ∈ P, evalFrac p ((k : ℕ) • v₀.1) ≠ 1 := by
  classical
  have hscale_inj : Function.Injective (fun k : ℕ+ ↦ ((k : ℕ) • v₀.1)) := by
    intro k₁ k₂ hk
    have hfrac := congrArg (ambientToFrac n) hk
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hfrac
    have hv_ne : ambientToFrac n v₀.1 ≠ 0 := v₀.2.isPosFrac_ambientToFrac.ne_zero
    have hnat : ((k₁ : ℕ) : PolyFrac n) = ((k₂ : ℕ) : PolyFrac n) :=
      mul_right_cancel₀ hv_ne hfrac
    have h0 : algebraMap (PolyBase n) (PolyFrac n) (MvPolynomial.C ((k₁ : ℕ) : ℚ)) =
        algebraMap (PolyBase n) (PolyFrac n) (MvPolynomial.C ((k₂ : ℕ) : ℚ)) := by
      simpa only [← MvPolynomial.algebraMap_eq, map_natCast] using hnat
    have hq : ((k₁ : ℕ) : ℚ) = ((k₂ : ℕ) : ℚ) :=
      MvPolynomial.C_injective _ _ (IsFractionRing.injective (PolyBase n) (PolyFrac n) h0)
    exact PNat.coe_injective (Nat.cast_injective hq)
  let badAvoid : Finset ℕ+ := Avoid.preimage (fun k : ℕ+ ↦ (k : ℕ) • v₀.1)
    (fun _ _ _ _ h ↦ hscale_inj h)
  let badPair : Finset (PolyAmbient (n + 1) × PolyAmbient (n + 1)) :=
    (P ×ˢ P).filter fun pq ↦ pq.1 ≠ pq.2
  have hfin_pair : ∀ pq ∈ badPair, ({k : ℕ+ | evalFrac pq.1 ((k : ℕ) • v₀.1) =
      evalFrac pq.2 ((k : ℕ) • v₀.1)}).Finite := by
    intro pq hpq
    have hne : toPoly pq.1 - toPoly pq.2 ≠ 0 := by
      intro h0
      exact (Finset.mem_filter.mp hpq).2 (toPoly_injective (sub_eq_zero.mp h0))
    have hsub : {k : ℕ+ | evalFrac pq.1 ((k : ℕ) • v₀.1) = evalFrac pq.2 ((k : ℕ) • v₀.1)} ⊆
        (fun k : ℕ+ ↦ ambientToFrac n ((k : ℕ) • v₀.1)) ⁻¹'
          ((toPoly pq.1 - toPoly pq.2).roots.toFinset : Set (PolyFrac n)) := by
      intro k hk
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot, Polynomial.eval_sub]
      exact sub_eq_zero.mpr (Set.mem_ofPred_eq.mp hk)
    refine Set.Finite.subset ?_ hsub
    refine ((toPoly pq.1 - toPoly pq.2).roots.toFinset.finite_toSet).preimage ?_
    intro k₁ _ k₂ _ hk
    exact hscale_inj (ambientToFrac_injective n hk)
  have hfin_one : ∀ p ∈ P, ({k : ℕ+ | evalFrac p ((k : ℕ) • v₀.1) = 1}).Finite := by
    intro p _
    have hne : toPoly p - 1 ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun r : Polynomial (PolyFrac n) ↦ r.coeff 0) h0
      simp [coeff_zero_toPoly] at hcoeff
    have hsub : {k : ℕ+ | evalFrac p ((k : ℕ) • v₀.1) = 1} ⊆
        (fun k : ℕ+ ↦ ambientToFrac n ((k : ℕ) • v₀.1)) ⁻¹'
          ((toPoly p - 1).roots.toFinset : Set (PolyFrac n)) := by
      intro k hk
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one]
      exact sub_eq_zero.mpr (Set.mem_ofPred_eq.mp hk)
    refine Set.Finite.subset ?_ hsub
    refine ((toPoly p - 1).roots.toFinset.finite_toSet).preimage ?_
    intro k₁ _ k₂ _ hk
    exact hscale_inj (ambientToFrac_injective n hk)
  let badRoots : Finset ℕ+ := badPair.biUnion fun pq ↦
    if h : pq ∈ badPair then (hfin_pair pq h).toFinset else ∅
  let badOnes : Finset ℕ+ := P.biUnion fun p ↦
    if h : p ∈ P then (hfin_one p h).toFinset else ∅
  let allBad : Finset ℕ+ := insert 1 (badAvoid ∪ badRoots ∪ badOnes)
  let R₀ : ℕ+ := ⟨allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1, Nat.succ_pos _⟩
  refine ⟨R₀, fun k hk ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hmem
    have hkb : k ∈ allBad := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_preimage.mpr hmem)))
    have hle : (k : ℕ) ≤ allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) :=
      Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hkb
    have hk' : (R₀ : ℕ) ≤ (k : ℕ) := hk
    have hR : (R₀ : ℕ) = allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1 := rfl
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hpair : (p₁, p₂) ∈ badPair :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne⟩
    have hkb : k ∈ allBad := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      refine Finset.mem_biUnion.mpr ⟨(p₁, p₂), hpair, ?_⟩
      simp only [hpair, ↓reduceDIte]
      exact (hfin_pair (p₁, p₂) hpair).mem_toFinset.mpr heq
    have hle : (k : ℕ) ≤ allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) :=
      Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hkb
    have hk' : (R₀ : ℕ) ≤ (k : ℕ) := hk
    have hR : (R₀ : ℕ) = allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1 := rfl
    omega
  · intro p hp heq
    have hkb : k ∈ allBad := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
      simp only [hp, ↓reduceDIte]
      exact (hfin_one p hp).mem_toFinset.mpr heq
    have hle : (k : ℕ) ≤ allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) :=
      Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hkb
    have hk' : (R₀ : ℕ) ≤ (k : ℕ) := hk
    have hR : (R₀ : ℕ) = allBad.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1 := rfl
    omega

/-- Above an explicit threshold `R₀ : ℕ+`, scaling `v₀` avoids any finite `Avoid` set and
makes `p ↦ evalFrac p ((k : ℕ) • v₀.1)` injective on a finite set `P`. -/
theorem exists_scale_avoid_evalFrac_inj (n : ℕ) (P : Finset (PolyAmbient (n + 1)))
    (Avoid : Finset (PolyAmbient n)) (v₀ : PolySpace n) :
    ∃ R₀ : ℕ+, ∀ k : ℕ+, R₀ ≤ k →
      ((k : ℕ) • v₀.1) ∉ Avoid ∧
      Set.InjOn (fun p ↦ evalFrac p ((k : ℕ) • v₀.1)) (P : Set (PolyAmbient (n + 1))) := by
  obtain ⟨R₀, hR₀⟩ := exists_scale_avoid_evalFrac_inj_ne_one n P Avoid v₀
  exact ⟨R₀, fun k hk ↦ ⟨(hR₀ k hk).1, (hR₀ k hk).2.1⟩⟩

/-! ### 5. Trees over finite alphabets -/

/-- A tree of depth `R + 1` with `i`-th level indexed by `(j : Fin i) → A j.castSucc`,
representing `T_i = ∏_{j < i} A_j` from Section 2.1 of the paper. -/
abbrev LevelTree (R : ℕ) (A : Fin (R + 1) → Type*) (i : Fin (R + 2)) : Type _ :=
  ∀ j : Fin i, A ⟨j.1, by omega⟩

/-- Extend a vertex at level `i` (`i ≤ R`) by an edge letter `a : A i` to level `i + 1`. -/
def LevelTree.snoc {R : ℕ} {A : Fin (R + 1) → Type*} {i : ℕ} (hi : i < R + 1)
    (t : LevelTree R A ⟨i, by omega⟩) (a : A ⟨i, hi⟩) :
    LevelTree R A ⟨i + 1, Nat.succ_lt_succ hi⟩ :=
  fun j ↦
    if hj : j.1 < i then t ⟨j.1, hj⟩ else
      cast (congrArg A (Fin.ext (by
        have hjlt : j.1 < i + 1 := by simpa using j.isLt
        simp only [Fin.val_mk]
        omega))) a

lemma LevelTree.snoc_castLT {R : ℕ} {A : Fin (R + 1) → Type*} {i : ℕ} (hi : i < R + 1)
    (t : LevelTree R A ⟨i, by omega⟩) (a : A ⟨i, hi⟩) (j : Fin i) :
    LevelTree.snoc hi t a ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ = t j := by
  simp only [LevelTree.snoc, j.isLt, ↓reduceDIte]

lemma LevelTree.snoc_last {R : ℕ} {A : Fin (R + 1) → Type*} {i : ℕ} (hi : i < R + 1)
    (t : LevelTree R A ⟨i, by omega⟩) (a : A ⟨i, hi⟩) :
    LevelTree.snoc hi t a ⟨i, Nat.lt_succ_self i⟩ = a := by
  simp [LevelTree.snoc]

end

end

end Papers.arxiv_2210_14311
