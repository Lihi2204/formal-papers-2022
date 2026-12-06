module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AnalyticPartitionRank
public import PaperLib.Combinatorics.Additive.HighRankSubtensors
public import PaperLib.Combinatorics.Additive.TensorAnalyticRank
public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Papers.arxiv_2209_04932.MultilinearEquidistribution
public import Papers.arxiv_2209_04932.PolyDecoupling
public import Papers.arxiv_2209_04932.SumsetDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2209_04932.QuadraticForm

/-!
# Equidistribution of Polynomials on Restricted Alphabets of Size Two (§3.3)

Square-free degree-$d$ decomposition, unique symmetric multilinear representation (Lemma L609),
essential rank vs. tensor essential partition rank (Lemma L627), and the inverse restricted-rank
bound for $|S| = 2$ (Proposition L639), formalizing Section 3.3 of Gowers and Karam
(`arXiv:2209.04932`) under standard Lean axioms together with the Janzer–Milićević and Karam (2026)
published `TensorRank` pillars.

## Formalization notes

In `main.tex` lines 609, 627, 639, $d < p$ (`[NeZero (d.factorial : F)]`) is needed so $d!$ is
invertible. In lines 641–643, $\mathrm{rk}_S(R + R_0) \le 1$ can fail if $R + R_0$ drops degree
on $S^n$; combining $(Q + V) + R'$ directly preserves degree $d$ when $P$ does not agree with a
lower-degree polynomial on $S^n$, and `sizeTwoPolyRankBound` takes the maximum over lower degrees.
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2209_04932

section SquareFreePart

private lemma finsupp_sum_apply' {ι α : Type*} (A : Finset ι) (g : ι → α →₀ ℕ) (v : α) :
    (∑ i ∈ A, g i) v = ∑ i ∈ A, g i v := by
  classical
  exact Finset.induction_on A (by simp) fun i A hi ih ↦ by
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- The square-free homogeneous degree-`d` part of `P`. -/
noncomputable def polySquareFreeDegPart {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ s ∈ P.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1),
    MvPolynomial.monomial s (P.coeff s)

lemma polySquareFreeDegPart_def {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : polySquareFreeDegPart d P =
      ∑ s ∈ P.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1),
        MvPolynomial.monomial s (P.coeff s) := by rfl
@[simp] lemma coeff_polySquareFreeDegPart {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) (s : Fin n →₀ ℕ) : (polySquareFreeDegPart d P).coeff s =
      if (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1 then P.coeff s else 0 := by
  classical
  rw [polySquareFreeDegPart_def, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_filter, MvPolynomial.mem_support_iff]; split_ifs <;> simp_all
lemma mem_support_polySquareFreeDegPart_iff {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) (s : Fin n →₀ ℕ) : s ∈ (polySquareFreeDegPart d P).support ↔
      s ∈ P.support ∧ (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1 := by
  rw [MvPolynomial.mem_support_iff, coeff_polySquareFreeDegPart, MvPolynomial.mem_support_iff]
  split_ifs with h <;> simp [h]
lemma support_polySquareFreeDegPart_subset {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : (polySquareFreeDegPart d P).support ⊆ P.support :=
  fun s hs ↦ ((mem_support_polySquareFreeDegPart_iff d P s).mp hs).1
lemma totalDegree_polySquareFreeDegPart_le {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : (polySquareFreeDegPart d P).totalDegree ≤ d :=
  Finset.sup_le fun s hs ↦ ((mem_support_polySquareFreeDegPart_iff d P s).mp hs).2.1.le

/-- The non-square-free / lower-degree remainder `P - polySquareFreeDegPart d P`. -/
noncomputable def polyRemDegPart {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F := P - polySquareFreeDegPart d P

lemma polyRemDegPart_def {F : Type*} [CommRing F] {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) F) :
    polyRemDegPart d P = P - polySquareFreeDegPart d P := by rfl
lemma eq_polySquareFreeDegPart_add_polyRemDegPart {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : P = polySquareFreeDegPart d P + polyRemDegPart d P := by
  rw [polyRemDegPart_def, add_sub_cancel]
@[simp] lemma coeff_polyRemDegPart {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) (s : Fin n →₀ ℕ) : (polyRemDegPart d P).coeff s =
      if (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1 then 0 else P.coeff s := by
  rw [polyRemDegPart_def, MvPolynomial.coeff_sub, coeff_polySquareFreeDegPart]; split_ifs <;> simp
lemma mem_support_polyRemDegPart_iff {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) (s : Fin n →₀ ℕ) : s ∈ (polyRemDegPart d P).support ↔
      s ∈ P.support ∧ ¬ ((s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1) := by
  rw [MvPolynomial.mem_support_iff, coeff_polyRemDegPart, MvPolynomial.mem_support_iff]
  split_ifs with h <;> simp [h]
lemma support_polyRemDegPart_subset {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : (polyRemDegPart d P).support ⊆ P.support :=
  fun s hs ↦ ((mem_support_polyRemDegPart_iff d P s).mp hs).1
lemma totalDegree_polyRemDegPart_le {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : (polyRemDegPart d P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_polyRemDegPart_subset d P)

/-- Monomials in `polyRemDegPart d P` have degree `< d` or repeat a variable when `deg P ≤ d`. -/
theorem support_polyRemDegPart_lt_or_two_le {F : Type*} [CommRing F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    ∀ s ∈ (polyRemDegPart d P).support, (s.sum fun _ e ↦ e) < d ∨ ∃ i, 2 ≤ s i := by
  intro s hs; obtain ⟨hsP, hnot⟩ := (mem_support_polyRemDegPart_iff d P s).mp hs
  exact (lt_or_eq_of_le ((MvPolynomial.le_totalDegree hsP).trans hP)).imp_right fun heq ↦ by
    by_contra hall; push Not at hall; exact hnot ⟨heq, fun i ↦ Nat.lt_succ_iff.mp (hall i)⟩

/-- Every monomial in `polyRemDegPart d P` uses at most `d - 1` variables when `deg P ≤ d`. -/
theorem hasAtMostVars_polyRemDegPart {F : Type*} [CommRing F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    HasAtMostVars (d - 1) (polyRemDegPart d P) := by
  rw [hasAtMostVars_iff]; intro s hs
  have hdeg := (MvPolynomial.le_totalDegree (support_polyRemDegPart_subset d P hs)).trans hP
  have hsum_ge : ∀ A : Finset (Fin n), A ⊆ s.support → A.card ≤ ∑ j ∈ A, s j := fun A hA ↦ by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun j hj ↦
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hA hj))
  rcases support_polyRemDegPart_lt_or_two_le hP s hs with hlt | ⟨i, hi2⟩
  · have := hsum_ge s.support Finset.Subset.rfl; rw [Finsupp.sum] at hlt; omega
  · have him : i ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
    have := hsum_ge (s.support.erase i) (Finset.erase_subset i s.support)
    rw [Finsupp.sum, ← Finset.add_sum_erase _ s him] at hdeg
    rw [← Finset.card_erase_add_one him]; omega

end SquareFreePart

section SymmetricMultilinear

/-- Polynomial obtained by evaluating an order-`d` tensor `T` on `(X, ..., X)`. -/
noncomputable def symmTensorPoly {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : (Fin d → Fin n) → F) : MvPolynomial (Fin n) F :=
  ∑ idx : Fin d → Fin n, MvPolynomial.C (T idx) * ∏ i : Fin d, MvPolynomial.X (idx i)

lemma symmTensorPoly_def {F : Type*} [CommSemiring F] {d n : ℕ} (T : (Fin d → Fin n) → F) :
    symmTensorPoly T = ∑ idx : Fin d → Fin n,
      MvPolynomial.C (T idx) * ∏ i : Fin d, MvPolynomial.X (idx i) := by rfl
@[simp] lemma eval_symmTensorPoly {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : (Fin d → Fin n) → F) (y : Fin n → F) :
    MvPolynomial.eval y (symmTensorPoly T) = TensorRank.toMultilinearMap T (fun _ ↦ y) := by
  simp [symmTensorPoly_def, TensorRank.toMultilinearMap_apply]
lemma symmTensorPoly_add {F : Type*} [CommSemiring F] {d n : ℕ} (S T : (Fin d → Fin n) → F) :
    symmTensorPoly (S + T) = symmTensorPoly S + symmTensorPoly T := by
  simp only [symmTensorPoly_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma C_mul_prod_X_eq_monomial {F : Type*} [CommSemiring F] {n : ℕ} {ι : Type*}
    [Fintype ι] (c : F) (g : ι → Fin n) :
    MvPolynomial.C c * ∏ i : ι, (MvPolynomial.X (g i) : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (∑ i : ι, Finsupp.single (g i) 1) c := by
  classical
  have hprod : ∀ A : Finset ι, ∏ i ∈ A, (MvPolynomial.X (g i) : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (∑ i ∈ A, Finsupp.single (g i) 1) 1 := fun A ↦
    Finset.induction_on A (by simp) fun i A hi ih ↦ by
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

private lemma sum_single_sum_apply {n : ℕ} {ι : Type*} (A : Finset ι) (g : ι → Fin n) :
    ((∑ i ∈ A, Finsupp.single (g i) 1).sum fun _ e ↦ e) = A.card := by
  classical
  exact Finset.induction_on A (by simp) fun i A hi ih ↦ by
    rw [Finset.sum_insert hi, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem hi, add_comm]

/-- Symmetric tensor associated with a square-free degree-`d` polynomial `Q`. -/
noncomputable def symmTensorOfSquareFree {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : (Fin d → Fin n) → F := fun idx ↦
  if Function.Injective idx then
    (d.factorial : F)⁻¹ * Q.coeff (∑ i : Fin d, Finsupp.single (idx i) 1)
  else 0
lemma symmTensorOfSquareFree_def {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) (idx : Fin d → Fin n) : symmTensorOfSquareFree d Q idx =
      if Function.Injective idx then
        (d.factorial : F)⁻¹ * Q.coeff (∑ i : Fin d, Finsupp.single (idx i) 1) else 0 := by rfl

private lemma symmTensorOfSquareFree_perm {F : Type*} [Field F] {n d : ℕ}
    (Q : MvPolynomial (Fin n) F) (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) :
    symmTensorOfSquareFree d Q (idx ∘ σ) = symmTensorOfSquareFree d Q idx := by
  have hinj : Function.Injective (idx ∘ σ) ↔ Function.Injective idx :=
    ⟨fun h a b hab ↦ σ.symm.injective (h (by simpa using hab)), fun h ↦ h.comp σ.injective⟩
  simp [symmTensorOfSquareFree_def, hinj, Equiv.sum_comp σ (fun i ↦ Finsupp.single (idx i) 1)]

/-- Symmetric `d`-linear form associated with a square-free degree-`d` polynomial `Q`. -/
noncomputable def symmMultilinearOfSquareFree {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F :=
  TensorRank.toMultilinearMap (symmTensorOfSquareFree d Q)
lemma symmMultilinearOfSquareFree_def {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : symmMultilinearOfSquareFree d Q =
      TensorRank.toMultilinearMap (symmTensorOfSquareFree d Q) := by rfl

/-- `symmMultilinearOfSquareFree d Q` is symmetric under coordinate permutations. -/
theorem symmMultilinearOfSquareFree_perm {F : Type*} [Field F] {n d : ℕ}
    (Q : MvPolynomial (Fin n) F) (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n → F) :
    symmMultilinearOfSquareFree d Q (x ∘ σ) = symmMultilinearOfSquareFree d Q x := by
  rw [symmMultilinearOfSquareFree_def, TensorRank.toMultilinearMap_apply,
    TensorRank.toMultilinearMap_apply]
  let e : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← e.sum_comp]; exact Finset.sum_congr rfl fun idx _ ↦ congrArg₂ (· * ·)
    (symmTensorOfSquareFree_perm Q σ idx) (Equiv.prod_comp σ (fun i ↦ x i (idx i)))

/-- Reconstructing `Q` from `symmTensorOfSquareFree d Q` via `symmTensorPoly`. -/
theorem symmTensorPoly_symmTensorOfSquareFree_eq {F : Type*} [Field F] {n d : ℕ}
    [NeZero (d.factorial : F)] {Q : MvPolynomial (Fin n) F}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1) :
    symmTensorPoly (symmTensorOfSquareFree d Q) = Q := by
  classical
  let Φ : (Fin d → Fin n) → (Fin n →₀ ℕ) := fun idx ↦ ∑ i : Fin d, Finsupp.single (idx i) 1
  ext s
  have hcoeff : (symmTensorPoly (symmTensorOfSquareFree d Q)).coeff s =
      ∑ idx ∈ Finset.univ.filter (fun idx ↦ Function.Injective idx ∧ Φ idx = s),
        (d.factorial : F)⁻¹ * Q.coeff s := by
    rw [symmTensorPoly_def, MvPolynomial.coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ by
      rw [C_mul_prod_X_eq_monomial, MvPolynomial.coeff_monomial, symmTensorOfSquareFree_def]
      by_cases h1 : Φ idx = s <;> by_cases h2 : Function.Injective idx <;> simp [Φ, h1, h2]
  rw [hcoeff, Finset.sum_const, nsmul_eq_mul]
  by_cases hs : (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1
  · have hs_eq : ∑ u ∈ s.support, Finsupp.single u 1 = s := by
      ext v; rw [finsupp_sum_apply']; simp only [Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs with hv
      · have := hs.2 v; have := Finsupp.mem_support_iff.mp hv; omega
      · exact (Finsupp.notMem_support_iff.mp hv).symm
    have hcard : s.support.card = d := by
      rw [← sum_single_sum_apply s.support (fun u ↦ u), hs_eq, hs.1]
    let e₀ : Fin d ≃ s.support :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    have hcard_filt : (Finset.univ.filter (fun idx ↦ Function.Injective idx ∧ Φ idx = s)).card =
        d.factorial := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (fun σ _ i ↦ (e₀ (σ i)).1) (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ _ h ↦ σ.injective (e₀.injective (Subtype.ext h)), by
            dsimp only [Φ]; rw [Equiv.sum_comp σ (fun i ↦ Finsupp.single (e₀ i).1 1),
              Equiv.sum_comp e₀ (fun u : s.support ↦ Finsupp.single u.1 1),
              Finset.sum_coe_sort s.support (fun u ↦ Finsupp.single u 1), hs_eq]⟩)
        (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ e₀.injective (Subtype.ext (congrFun h i)))
        ?_).symm.trans (by simp [Fintype.card_perm])
      intro idx hidx; obtain ⟨hinj, heq⟩ := (Finset.mem_filter.mp hidx).2
      have hmem : ∀ i, idx i ∈ s.support := fun i ↦ Finsupp.mem_support_iff.mpr <| by
        rw [← heq]; dsimp only [Φ]; rw [finsupp_sum_apply',
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finsupp.single_eq_same]; omega
      exact ⟨Equiv.ofBijective (fun i ↦ e₀.symm ⟨idx i, hmem i⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ hinj (congrArg Subtype.val (e₀.symm.injective h)), rfl⟩),
        Finset.mem_univ _, funext fun i ↦ by simp⟩
    rw [hcard_filt, ← mul_assoc, mul_inv_cancel₀ (NeZero.ne _), one_mul]
  · rw [Finset.filter_eq_empty_iff.mpr fun idx _ ⟨hinj, heq⟩ ↦ hs
        ⟨(by rw [← heq]; simpa [Φ] using sum_single_sum_apply Finset.univ idx), fun v ↦ by
          rw [← heq]; dsimp only [Φ]; rw [finsupp_sum_apply']; simp only [Finsupp.single_apply,
            ← Finset.card_filter]; exact Finset.card_le_one.mpr fun _ ha _ hb ↦
            hinj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)⟩]
    simp [MvPolynomial.notMem_support_iff.mp fun hm ↦ hs (hQ s hm)]

/-- Evaluation of `Q` coincides with diagonal evaluation of `symmMultilinearOfSquareFree d Q`. -/
theorem eval_eq_symmMultilinearOfSquareFree {F : Type*} [Field F] {n d : ℕ}
    [NeZero (d.factorial : F)] {Q : MvPolynomial (Fin n) F}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1) (y : Fin n → F) :
    MvPolynomial.eval y Q = symmMultilinearOfSquareFree d Q (fun _ ↦ y) := by
  conv_lhs => rw [← symmTensorPoly_symmTensorOfSquareFree_eq hQ]
  rw [eval_symmTensorPoly, symmMultilinearOfSquareFree_def]

private lemma sum_filter_subset_neg_one_pow {F : Type*} [CommRing F] {d : ℕ}
    (R : Finset (Fin d)) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ R ⊆ I), (-1 : F) ^ (d - I.card) =
      if R = Finset.univ then 1 else 0 := by
  trans ∑ J ∈ Rᶜ.powerset, (-1 : F) ^ (Rᶜ.card - J.card)
  · exact Finset.sum_bij (fun I _ ↦ I \ R)
      (fun _ _ ↦ Finset.mem_powerset.mpr fun _ hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
      (fun _ h₁ _ h₂ heq ↦ by rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₂).2, heq])
      (fun J hJ ↦ ⟨R ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left
          (disjoint_compl_right.mono_right (Finset.mem_powerset.mp hJ))⟩)
      fun I hI ↦ congrArg ((-1 : F) ^ ·) (by
        have := Finset.card_add_card_compl R; have := Fintype.card_fin d
        have := Finset.card_sdiff_of_subset (Finset.mem_filter.mp hI).2; have :=
          Finset.card_le_card (Finset.mem_filter.mp hI).2; omega)
  · rw [← show (0 : F) ^ Rᶜ.card = ∑ J ∈ Rᶜ.powerset, (-1 : F) ^ (Rᶜ.card - J.card) from by
      rw [← add_neg_cancel (1 : F), ← Finset.prod_const, Finset.prod_add]
      exact Finset.sum_congr rfl fun J hJ ↦ by
        simp [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)]]
    split_ifs with hR
    · subst hR; simp
    · exact zero_pow fun h ↦ hR (by rw [← compl_compl R, Finset.card_eq_zero.mp h]; simp)

private lemma polarization_identity {F V : Type*} [CommRing F] [AddCommMonoid V] [Module F V]
    {d : ℕ} (m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ V) F)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → V), m (x ∘ σ) = m x) (u : Fin d → V) :
    ∑ I : Finset (Fin d), (-1 : F) ^ (d - I.card) * m (fun _ ↦ ∑ r ∈ I, u r) =
      (d.factorial : F) * m u := by
  classical
  have hexp : ∀ I : Finset (Fin d), m (fun _ ↦ ∑ r ∈ I, u r) =
      ∑ f : Fin d → Fin d, if Finset.univ.image f ⊆ I then m (u ∘ f) else 0 := fun I ↦ by
    rw [MultilinearMap.map_sum_finset, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext f; simp [Finset.subset_iff]) fun _ _ ↦ rfl
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  have hbij : ∀ f : Fin d → Fin d, Finset.univ.image f = Finset.univ ↔ Function.Bijective f :=
    fun f ↦ by rw [Fintype.bijective_iff_surjective_and_card, and_iff_left rfl,
      Finset.eq_univ_iff_forall]; simp [Function.Surjective]
  have hterm : ∀ f : Fin d → Fin d, (∑ I : Finset (Fin d), (-1 : F) ^ (d - I.card) *
        if Finset.univ.image f ⊆ I then m (u ∘ f) else 0) =
      if Function.Bijective f then m u else 0 := fun f ↦ by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul,
      sum_filter_subset_neg_one_pow, hbij f]
    split_ifs with hf
    · rw [one_mul]; exact hsym (Equiv.ofBijective f hf) u
    · rw [zero_mul]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 2
  exact (Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (fun σ _ ↦ (σ : Fin d → Fin d)) (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      σ.bijective⟩) (fun _ _ _ _ h ↦ DFunLike.coe_injective h) fun f hf ↦
    ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩).symm.trans
    (by simp [Fintype.card_perm])

/-- Uniqueness of the symmetric `d`-linear form representing `Q` on the diagonal. -/
theorem eq_symmMultilinearOfSquareFree_of_perm_eval {F : Type*} [Field F] {n d : ℕ}
    [NeZero (d.factorial : F)] {Q : MvPolynomial (Fin n) F}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1)
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n → F), m (x ∘ σ) = m x)
    (heval : ∀ y : Fin n → F, MvPolynomial.eval y Q = m (fun _ ↦ y)) :
    m = symmMultilinearOfSquareFree d Q := by
  ext u; refine mul_left_cancel₀ (NeZero.ne (d.factorial : F)) ?_
  rw [← polarization_identity m hsym u, ← polarization_identity
    (symmMultilinearOfSquareFree d Q) (symmMultilinearOfSquareFree_perm Q) u]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [← heval _, eval_eq_symmMultilinearOfSquareFree hQ]

/-- Lemma (`unique symmetric multilinear form`, `main.tex`, line 609): for `[Field F]`,
`[NeZero (d.factorial : F)]`, `1 ≤ d`, and square-free degree-`d` `Q`, there exists a unique
symmetric `d`-linear form `m` with `Q(y) = m(y, ..., y)` for all `y`. -/
theorem exists_unique_symm_multilinear_of_squareFreeHomog {F : Type*} [Field F] {n d : ℕ}
    [NeZero (d.factorial : F)] (_hd : 1 ≤ d) {Q : MvPolynomial (Fin n) F}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1) :
    ∃! m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F,
      (∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n → F), m (x ∘ σ) = m x) ∧
        ∀ y : Fin n → F, MvPolynomial.eval y Q = m (fun _ ↦ y) :=
  ⟨symmMultilinearOfSquareFree d Q,
    ⟨symmMultilinearOfSquareFree_perm Q, eval_eq_symmMultilinearOfSquareFree hQ⟩,
    fun m ⟨hsym, heval⟩ ↦ eq_symmMultilinearOfSquareFree_of_perm_eval hQ m hsym heval⟩

end SymmetricMultilinear

section PolyEssentialRank

/-- `V` lies in $\mathcal{V}_d$ if every monomial in `V.support` has degree `d` and repeats a
variable (`∃ i, 2 ≤ s i`). -/
def IsDiagHomogPoly {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (V : MvPolynomial (Fin n) F) : Prop :=
  ∀ s ∈ V.support, (s.sum fun _ e ↦ e) = d ∧ ∃ i, 2 ≤ s i

lemma isDiagHomogPoly_def {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (V : MvPolynomial (Fin n) F) :
    IsDiagHomogPoly d V = (∀ s ∈ V.support, (s.sum fun _ e ↦ e) = d ∧ ∃ i, 2 ≤ s i) := by rfl
lemma isDiagHomogPoly_iff {F : Type*} [CommSemiring F] {n d : ℕ} {V : MvPolynomial (Fin n) F} :
    IsDiagHomogPoly d V ↔ ∀ s ∈ V.support, (s.sum fun _ e ↦ e) = d ∧ ∃ i, 2 ≤ s i := by rfl
@[simp] lemma isDiagHomogPoly_zero {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ) :
    IsDiagHomogPoly d (0 : MvPolynomial (Fin n) F) := by simp [IsDiagHomogPoly]
lemma totalDegree_le_of_isDiagHomogPoly {F : Type*} [CommSemiring F] {n d : ℕ}
    {V : MvPolynomial (Fin n) F} (hV : IsDiagHomogPoly d V) : V.totalDegree ≤ d :=
  Finset.sup_le fun s hs ↦ ((isDiagHomogPoly_iff.mp hV) s hs).1.le

/-- The essential degree-`d` rank $\mathrm{erk}_d(Q) := \min_{V \in \mathcal{V}_d}
\mathrm{rk}_d(Q + V)$. -/
noncomputable def polyEssentialRank {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k | ∃ V : MvPolynomial (Fin n) F, IsDiagHomogPoly d V ∧ polyRankDeg d (Q + V) = k}

lemma polyEssentialRank_def {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : polyEssentialRank d Q = sInf {k |
      ∃ V : MvPolynomial (Fin n) F, IsDiagHomogPoly d V ∧ polyRankDeg d (Q + V) = k} := by rfl
lemma exists_isDiagHomogPoly_polyRankDeg_eq {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : ∃ V : MvPolynomial (Fin n) F,
      IsDiagHomogPoly d V ∧ polyRankDeg d (Q + V) = polyEssentialRank d Q :=
  Nat.sInf_mem (s := {k | ∃ V, IsDiagHomogPoly d V ∧ polyRankDeg d (Q + V) = k})
    ⟨polyRankDeg d Q, 0, isDiagHomogPoly_zero d, by simp⟩
lemma polyEssentialRank_le_polyRankDeg {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (Q : MvPolynomial (Fin n) F) : polyEssentialRank d Q ≤ polyRankDeg d Q :=
  Nat.sInf_le ⟨0, isDiagHomogPoly_zero d, by simp⟩

private lemma symmTensorPoly_isDiagHomogPoly_of_isDiagSupported {F : Type*} [CommSemiring F]
    {d n : ℕ} {M' : (Fin d → Fin n) → F} (hM' : TensorRank.IsDiagSupported M') :
    IsDiagHomogPoly d (symmTensorPoly M') := by
  classical
  rw [isDiagHomogPoly_iff]; intro s hs; rw [symmTensorPoly_def] at hs
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hs) with ⟨idx, _, hs_idx⟩
  rw [C_mul_prod_X_eq_monomial] at hs_idx
  have hs_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs_idx)
  have ⟨i₁, i₂, heq, hne⟩ : ∃ i₁ i₂ : Fin d, idx i₁ = idx i₂ ∧ i₁ ≠ i₂ := by
    by_contra h; push Not at h
    exact (fun h0 ↦ by simp [h0] at hs_idx) (TensorRank.isDiagSupported_iff.mp hM' idx h)
  refine ⟨by rw [hs_eq, sum_single_sum_apply, Finset.card_univ, Fintype.card_fin], idx i₁, ?_⟩
  rw [hs_eq, finsupp_sum_apply']; simp only [Finsupp.single_apply, ← Finset.card_filter]
  exact Finset.one_lt_card.mpr ⟨i₁, by simp, i₂, by simp [heq], hne⟩

private lemma exists_mul_eq_symmTensorPoly_of_isPartitionRankOne {F : Type*} [CommSemiring F]
    {d n : ℕ} {T₁ : (Fin d → Fin n) → F} (hT₁ : PaperLib.Function.IsPartitionRankOne T₁) :
    ∃ Q R : MvPolynomial (Fin n) F, Q.totalDegree < d ∧ R.totalDegree < d ∧
      Q.totalDegree + R.totalDegree ≤ d ∧ symmTensorPoly T₁ = Q * R := by
  classical
  rcases TensorRank.isPartitionRankOne_fin_iff.mp hT₁ with ⟨I, hI, hIuniv, a, b, hT_eq⟩
  let Q : MvPolynomial (Fin n) F :=
    ∑ xI : I → Fin n, MvPolynomial.C (a xI) * ∏ i : I, MvPolynomial.X (xI i)
  let R : MvPolynomial (Fin n) F :=
    ∑ xC : ↥Iᶜ → Fin n, MvPolynomial.C (b xC) * ∏ i : ↥Iᶜ, MvPolynomial.X (xC i)
  have hdeg : ∀ {A : Finset (Fin d)} (c : (A → Fin n) → F),
      (∑ x : A → Fin n, MvPolynomial.C (c x) * ∏ i : A, MvPolynomial.X (x i)).totalDegree ≤
        A.card := fun c ↦ MvPolynomial.totalDegree_finsetSum_le fun x _ ↦ by
    rw [C_mul_prod_X_eq_monomial]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq
      ((sum_single_sum_apply Finset.univ x).trans (Finset.card_univ.trans (Fintype.card_coe _)))
  have hQdeg : Q.totalDegree ≤ I.card := hdeg a; have hRdeg : R.totalDegree ≤ Iᶜ.card := hdeg b
  have hsum_card : I.card + Iᶜ.card = d := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have : I.card < d := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hIuniv)
  refine ⟨Q, R, by have := hI.card_pos; omega, by have := hI.card_pos; omega, by omega, ?_⟩
  let ePart : ((I → Fin n) × (↥Iᶜ → Fin n)) ≃ (Fin d → Fin n) :=
    ⟨fun q i ↦ if hi : i ∈ I then q.1 ⟨i, hi⟩ else q.2 ⟨i, Finset.mem_compl.mpr hi⟩,
     fun idx ↦ (fun i ↦ idx i.1, fun i ↦ idx i.1), fun ⟨_, _⟩ ↦ Prod.ext
       (funext fun i ↦ by simp [i.2]) (funext fun i ↦ by simp [Finset.mem_compl.mp i.2]),
     fun _ ↦ funext fun _ ↦ by dsimp only; split_ifs <;> rfl⟩
  symm; rw [symmTensorPoly_def, ← ePart.sum_comp, Fintype.sum_prod_type]
  dsimp only [Q, R]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xI _ ↦ Finset.sum_congr rfl fun xC _ ↦ ?_
  rw [hT_eq, show (fun i : I ↦ ePart (xI, xC) i.1) = xI from funext fun i ↦ by simp [ePart],
    show (fun i : ↥Iᶜ ↦ ePart (xI, xC) i.1) = xC from
      funext fun i ↦ by simp [ePart, Finset.mem_compl.mp i.2], map_mul]
  rw [show (∏ i : Fin d, (MvPolynomial.X (ePart (xI, xC) i) : MvPolynomial (Fin n) F)) =
      (∏ i : I, MvPolynomial.X (xI i)) * ∏ i : ↥Iᶜ, MvPolynomial.X (xC i) from by
    rw [← Finset.prod_mul_prod_compl I, ← Finset.prod_coe_sort I, ← Finset.prod_coe_sort Iᶜ]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by simp [ePart])
      (Finset.prod_congr rfl fun i _ ↦ by simp [ePart, Finset.mem_compl.mp i.2])]
  ring

/-- For `2 ≤ d` and `A : (Fin d → Fin n) → F`,
`polyRankDeg d (symmTensorPoly A) ≤ PaperLib.Function.partitionRank A`. -/
theorem polyRankDeg_symmTensorPoly_le_partitionRank {F : Type*} [CommRing F] {d n : ℕ}
    (hd : 2 ≤ d) (A : (Fin d → Fin n) → F) :
    polyRankDeg d (symmTensorPoly A) ≤ PaperLib.Function.partitionRank A := by
  obtain ⟨f, hf, hA⟩ := (TensorRank.hasPartitionRankLe_fin_iff hd).mp
    (PaperLib.Function.hasPartitionRankLe_partitionRank (by rw [Fintype.card_fin]; exact hd) A)
  choose Q R hQ hR hQR hmul using fun j : Fin (PaperLib.Function.partitionRank A) ↦
    exists_mul_eq_symmTensorPoly_of_isPartitionRankOne (hf j)
  rw [polyRankDeg_def]; refine Nat.sInf_le ?_; change HasPolyRankDegLe d _ _
  rw [hasPolyRankDegLe_iff_of_two_le hd]; refine ⟨Q, R, hQ, hR, hQR, ?_⟩
  conv_lhs =>
    rw [hA]; simp only [symmTensorPoly_def, Finset.sum_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ hmul j

/-- Lemma (`Essential rank of the polynomial at least Essential rank of the symmetric multilinear
form`, `main.tex`, line 627):
`polyEssentialRank d Q ≤ essentialPartitionRank (ofMultilinearMap m)`. -/
theorem polyEssentialRank_le_essentialPartitionRank {F : Type*} [Field F] {n d : ℕ}
    [NeZero (d.factorial : F)] (hd : 2 ≤ d) {Q : MvPolynomial (Fin n) F}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1)
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n → F), m (x ∘ σ) = m x)
    (heval : ∀ y : Fin n → F, MvPolynomial.eval y Q = m (fun _ ↦ y)) :
    polyEssentialRank d Q ≤
      TensorRank.essentialPartitionRank (TensorRank.ofMultilinearMap m) := by
  let T := TensorRank.ofMultilinearMap m
  obtain ⟨M', hM', hpr⟩ := (TensorRank.essentialPartitionRank_le_iff (T := T)
    (k := TensorRank.essentialPartitionRank T)).mp le_rfl
  calc polyEssentialRank d Q ≤ polyRankDeg d (Q + symmTensorPoly M') := Nat.sInf_le
        ⟨symmTensorPoly M', symmTensorPoly_isDiagHomogPoly_of_isDiagSupported hM', rfl⟩
    _ = polyRankDeg d (symmTensorPoly (T + M')) := by
        rw [symmTensorPoly_add, show T = symmTensorOfSquareFree d Q from by
          dsimp only [T]; rw [eq_symmMultilinearOfSquareFree_of_perm_eval hQ m hsym heval,
            symmMultilinearOfSquareFree_def, TensorRank.ofMultilinearMap_toMultilinearMap],
          symmTensorPoly_symmTensorOfSquareFree_eq hQ]
    _ ≤ PaperLib.Function.partitionRank (T + M') :=
      polyRankDeg_symmTensorPoly_le_partitionRank hd (T + M')
    _ ≤ TensorRank.essentialPartitionRank T := hpr

end PolyEssentialRank

section SizeTwoEquidistribution

/-- Disjoint-rank minor threshold function $\Lambda_d : \mathbb{N} \to \mathbb{N}$ from Karam's
published high-rank subtensors theorem (`TensorRank.disjointRankMinorsBound`). -/
noncomputable def disjointRankMinorsFn (d : ℕ) : ℕ → ℕ :=
  if hd : 2 ≤ d then TensorRank.disjointRankMinorsBound hd else fun _ ↦ 0

lemma disjointRankMinorsFn_def (d : ℕ) :
    disjointRankMinorsFn d =
      if hd : 2 ≤ d then TensorRank.disjointRankMinorsBound hd else fun _ ↦ 0 := by rfl

/-- Theorem (`Disjoint rank minors theorem`, `main.tex`, line 224): for every `d ≥ 2`, if an
order-`d` tensor `T` over a base-universe field `F` has `disjointRankMinorsFn d l ≤
essentialPartitionRank T`, then `l ≤ disjointPartitionRank T`. -/
theorem disjoint_rank_minors_theorem {d : ℕ} (hd : 2 ≤ d) (F : Type) [Field F]
    (α : Type*) [Finite α] (l : ℕ) (T : (Fin d → α) → F)
    (h : disjointRankMinorsFn d l ≤ TensorRank.essentialPartitionRank T) :
    l ≤ TensorRank.disjointPartitionRank T := by
  rw [disjointRankMinorsFn_def, dite_eq_left hd] at h
  exact TensorRank.le_disjointPartitionRank_of_disjointRankMinorsBound_le hd l T h

/-- Inductive restricted-rank bound for $|S| = 2$ from Proposition
`\label{Main theorem for alphabets of size 2}` (`main.tex`, line 639). -/
noncomputable def sizeTwoPolyRankBound (Λ : ℕ → ℕ → ℕ) (p : ℕ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | 1, ε => Nat.floor (2 * (p : ℝ) ^ 2 / Real.pi ^ 2 * Real.log (ε⁻¹))
  | d' + 2, ε => max (sizeTwoPolyRankBound Λ p (d' + 1) ε)
      (Λ (d' + 2) (Nat.floor (multilinearBound (d' + 2) p (1 / 2) (ε ^ (2 ^ (d' + 2)))) + 1))
@[simp] lemma sizeTwoPolyRankBound_zero (Λ : ℕ → ℕ → ℕ) (p : ℕ) (ε : ℝ) :
    sizeTwoPolyRankBound Λ p 0 ε = 0 := by rfl
lemma sizeTwoPolyRankBound_one (Λ : ℕ → ℕ → ℕ) (p : ℕ) (ε : ℝ) : sizeTwoPolyRankBound Λ p 1 ε =
    Nat.floor (2 * (p : ℝ) ^ 2 / Real.pi ^ 2 * Real.log (ε⁻¹)) := by rfl
lemma sizeTwoPolyRankBound_add_two (Λ : ℕ → ℕ → ℕ) (p d' : ℕ) (ε : ℝ) :
    sizeTwoPolyRankBound Λ p (d' + 2) ε = max (sizeTwoPolyRankBound Λ p (d' + 1) ε)
      (Λ (d' + 2) (Nat.floor (multilinearBound (d' + 2) p (1 / 2) (ε ^ (2 ^ (d' + 2)))) + 1)) :=
  by rfl

private lemma pmfUniformFinset_toReal_le_half {p : ℕ} {S : Finset (ZMod p)}
    (hS : S.card = 2) (hSne : S.Nonempty) (x : ZMod p) :
    (pmfUniformFinset S hSne x).toReal ≤ 1 / 2 := by
  by_cases hx : x ∈ S <;> simp [hx, pmfUniformFinset_toReal_of_mem,
    pmfUniformFinset_toReal_of_notMem, hS]

private lemma eval_polyRestrictPartition_squareFree_eq {F : Type*} [Field F] {n d : ℕ}
    [NeZero (d.factorial : F)] {X : Fin d → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) {Q : MvPolynomial (Fin n) F}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1) (y : Fin n → F) :
    MvPolynomial.eval y (polyRestrictPartition X Q) = (d.factorial : F) *
      TensorRank.toMultilinearMap (fun x : ∀ i : Fin d, X i ↦
        symmTensorOfSquareFree d Q (fun i ↦ (x i).1)) (fun _ u ↦ y u.1) := by
  classical
  let Ψ : (Equiv.Perm (Fin d) × ∀ j : Fin d, X j) → (Fin d → Fin n) :=
    fun q i ↦ (q.2 (q.1.symm i)).1
  conv_lhs => rw [← symmTensorPoly_symmTensorOfSquareFree_eq hQ, symmTensorPoly_def]
  simp_rw [C_mul_prod_X_eq_monomial, polyRestrictPartition_sum, polyRestrictPartition_monomial]
  rw [map_sum]; simp only [apply_ite (MvPolynomial.eval y), map_zero]; rw [← Finset.sum_filter]
  trans ∑ q : Equiv.Perm (Fin d) × ∀ j : Fin d, X j,
      symmTensorOfSquareFree d Q (fun j ↦ (q.2 j).1) * ∏ j : Fin d, y (q.2 j).1
  · refine (Finset.sum_bij (fun q _ ↦ Ψ q) ?_ ?_ ?_ ?_).symm
    · rintro ⟨σ, x⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ⟨(x j).1, (x j).2, ?_⟩⟩
      rw [finsupp_sum_apply', ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ j))]
      dsimp only [Ψ]; rw [Equiv.symm_apply_apply, Finsupp.single_eq_same]; omega
    · rintro ⟨σ₁, x₁⟩ _ ⟨σ₂, x₂⟩ _ heq
      have hσ : σ₁ = σ₂ := Equiv.ext fun j ↦ by
        have hj := congrFun heq (σ₁ j); dsimp only [Ψ] at hj; rw [Equiv.symm_apply_apply] at hj
        by_contra hne; exact Finset.disjoint_left.mp (hX j (σ₂.symm (σ₁ j)) fun h ↦ hne
          ((congrArg σ₂ h).trans (σ₂.apply_symm_apply (σ₁ j))).symm) (x₁ j).2 (hj ▸ (x₂ _).2)
      subst hσ; exact Prod.ext rfl (funext fun j ↦ Subtype.ext <| by
        have hj := congrFun heq (σ₁ j); dsimp only [Ψ] at hj; rwa [Equiv.symm_apply_apply] at hj)
    · intro idx hidx
      have hex : ∀ j : Fin d, ∃ i : Fin d, idx i ∈ X j := fun j ↦ by
        obtain ⟨u, huX, hu1⟩ := (Finset.mem_filter.mp hidx).2 j
        by_contra hnone; push Not at hnone
        have : ∑ i : Fin d, (Finsupp.single (idx i) 1) u = 0 := Finset.sum_eq_zero fun i _ ↦
          Finsupp.single_eq_of_ne fun he ↦ hnone i (he ▸ huX)
        rw [finsupp_sum_apply'] at hu1; omega
      choose f hf using hex; let σ := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun j₁ j₂ heq ↦ by_contra fun hne ↦
          Finset.disjoint_left.mp (hX j₁ j₂ hne) (hf j₁) (heq ▸ hf j₂), rfl⟩)
      exact ⟨(σ, fun j ↦ ⟨idx (σ j), hf j⟩), Finset.mem_univ _,
        funext fun i ↦ congrArg idx (σ.apply_symm_apply i)⟩
    · rintro ⟨σ, x⟩ _
      rw [← C_mul_prod_X_eq_monomial]; simp only [map_mul, MvPolynomial.eval_C, map_prod,
        MvPolynomial.eval_X]; dsimp only [Ψ]
      exact congrArg₂ (· * ·) (symmTensorOfSquareFree_perm Q σ.symm (fun j ↦ (x j).1)).symm
        (Equiv.prod_comp σ.symm (fun j ↦ y (x j).1)).symm
  · rw [Fintype.sum_prod_type]; dsimp only; rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, TensorRank.toMultilinearMap_apply]

private lemma biasPMF_polyRestrictPartition_eq_biasMultilinearPMF {p n d : ℕ} [Fact p.Prime]
    [NeZero (d.factorial : ZMod p)] (t : ZMod p) (D : PMF (ZMod p))
    {X : Fin d → Finset (Fin n)} (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    {Q : MvPolynomial (Fin n) (ZMod p)}
    (hQ : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1) :
    biasPMF t D (fun y ↦ MvPolynomial.eval y (polyRestrictPartition X Q)) =
      biasMultilinearPMF (t * (d.factorial : ZMod p)) (fun _ ↦ D) (TensorRank.toMultilinearMap
        fun x : ∀ i : Fin d, X i ↦ symmTensorOfSquareFree d Q (fun i ↦ (x i).1)) := by
  classical
  let R_X := {u : Fin n // ¬ ∃ i : Fin d, u ∈ X i}
  let m_X : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d ↦ X i → ZMod p) (ZMod p) :=
    TensorRank.toMultilinearMap fun x ↦ symmTensorOfSquareFree d Q (fun i ↦ (x i).1)
  let eIdx : R_X ⊕ (Σ i : Fin d, X i) ≃ Fin n :=
    ⟨Sum.elim Subtype.val (fun p ↦ p.2.1),
     fun u ↦ if h : ∃ i, u ∈ X i then Sum.inr ⟨h.choose, ⟨u, h.choose_spec⟩⟩ else Sum.inl ⟨u, h⟩,
     fun s ↦ by
       rcases s with r | ⟨i, u⟩
       · simp [dite_eq_right r.2]
       · have hex : ∃ j, u.1 ∈ X j := ⟨i, u.2⟩
         have hci : hex.choose = i := by_contra fun hne ↦
           Finset.disjoint_left.mp (hX _ _ hne) hex.choose_spec u.2
         dsimp only [Sum.elim]; rw [dite_eq_left hex]
         exact (by rintro j hj rfl; rfl : ∀ (j : Fin d) (hj : u.1 ∈ X j), j = i →
           (Sum.inr ⟨j, ⟨u.1, hj⟩⟩ : R_X ⊕ Σ i : Fin d, X i) = Sum.inr ⟨i, u⟩) _ _ hci,
     fun u ↦ by dsimp only; split_ifs <;> rfl⟩
  let eSplit : ((R_X → ZMod p) × (∀ i : Fin d, X i → ZMod p)) ≃ (Fin n → ZMod p) :=
    ⟨fun q u ↦ (eIdx.symm u).elim q.1 (fun p : Σ i : Fin d, X i ↦ q.2 p.1 p.2),
     fun y ↦ (fun r ↦ y r.1, fun i u ↦ y u.1), fun ⟨_, _⟩ ↦ Prod.ext
       (funext fun r ↦ by change (eIdx.symm (eIdx (Sum.inl r))).elim _ _ = _; simp)
       (funext fun i ↦ funext fun u ↦ by
         change (eIdx.symm (eIdx (Sum.inr ⟨i, u⟩))).elim _ _ = _; simp),
     fun y ↦ funext fun u ↦ by
       dsimp only; have hu := eIdx.apply_symm_apply u
       cases h : eIdx.symm u <;> rw [h] at hu <;> exact congrArg y hu⟩
  let wR : (R_X → ZMod p) → ℝ := fun z ↦ ∏ r : R_X, (D (z r)).toReal
  have hprod : ∀ z w, (∏ u : Fin n, ((D (eSplit (z, w) u)).toReal : ℂ)) =
      (wR z : ℂ) * ∏ i : Fin d, ∏ u : X i, ((D (w i u)).toReal : ℂ) := fun z w ↦ by
    rw [← eIdx.prod_comp, Fintype.prod_sum_type, Fintype.prod_sigma]
    dsimp only [eSplit, wR, Equiv.coe_fn_mk]
    simp_rw [eIdx.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]; rw [← Complex.ofReal_prod]
  rw [biasPMF_def, ← eSplit.sum_comp, Fintype.sum_prod_type]
  trans ∑ z : R_X → ZMod p,
      (wR z : ℂ) * biasMultilinearPMF (t * (d.factorial : ZMod p)) (fun _ ↦ D) m_X
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [biasMultilinearPMF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by
      rw [hprod z w, eval_polyRestrictPartition_squareFree_eq hX hQ,
        show (fun (_ : Fin d) u ↦ eSplit (z, w) u.1) = w from
          congrArg Prod.snd (eSplit.left_inv (z, w)), ← charOf_mul_left, mul_assoc]
  · rw [← Finset.sum_mul, ← Complex.ofReal_sum, show ∑ z : R_X → ZMod p, wR z = 1 from by
      simpa only [wR, pmfPi_toReal] using sum_pmf_toReal_eq_one (pmfPi fun _ : R_X ↦ D),
      Complex.ofReal_one, one_mul]

private lemma polyRankOn_le_bound_one_of_le {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : S.card = 2) {P : MvPolynomial (Fin n) (ZMod p)}
    (hP : P.totalDegree ≤ 1) {ε : ℝ} (hε : 0 < ε) {t : ZMod p} (ht : t ≠ 0)
    (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankOn S P ≤ Nat.floor (2 * (p : ℝ) ^ 2 / Real.pi ^ 2 * Real.log (ε⁻¹)) := by
  by_cases hP0 : P.totalDegree = 0
  · exact ((polyRankOn_le_polyRank S P).trans
      (by rw [polyRank_def, hP0, polyRankDeg_zero_deg])).trans (Nat.zero_le _)
  · let l : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      ∑ i : Fin n, P.coeff (Finsupp.single i 1) • LinearMap.proj i
    have hbias_eq : ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ = ‖biasSet t S l‖ := by
      simp only [show (fun x ↦ MvPolynomial.eval x P) = fun x ↦ P.coeff 0 + l x from
        funext fun x ↦ by rw [eval_eq_affine_of_totalDegree_le_one hP x]; simp [l],
        biasSet_def, AddChar.map_add_eq_mul, ← Finset.mul_sum, norm_mul, norm_charOf, one_mul]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hexp := norm_biasPMF_linearForm_le_exp hp (c := 1 / 2) (by norm_num)
      (pmfUniformFinset S hSne) (fun u ↦ (pmfUniformFinset_toReal_le_half hS hSne u).trans_eq
        (by norm_num)) l ht
    rw [← biasSet_eq_biasPMF_uniform t hSne l, ← hbias_eq] at hexp
    have hlog := Real.log_le_log hε (hbias.trans hexp); rw [Real.log_exp] at hlog
    have hlin_le : (linearFormRank l : ℝ) ≤ 2 * (p : ℝ) ^ 2 / Real.pi ^ 2 * Real.log (ε⁻¹) := by
      have hpi := Real.pi_pos; rw [Real.log_inv]
      have h1 : (linearFormRank l : ℝ) * (Real.pi ^ 2 / (2 * (p : ℝ) ^ 2)) ≤ -Real.log ε := by
        linarith [show -(1 / 2 : ℝ) * Real.pi ^ 2 * (linearFormRank l : ℝ) / (p : ℝ) ^ 2 =
          -((linearFormRank l : ℝ) * (Real.pi ^ 2 / (2 * (p : ℝ) ^ 2))) by ring]
      exact ((le_div_iff₀ (by positivity)).mpr h1).trans_eq (by field_simp)
    have hrk_eq : linearFormRank l = polyRank P := by
      rw [linearFormRank_def, polyRank_def, show P.totalDegree = 1 by omega,
        polyRankDeg_one_eq_card_support hP]; congr 1; ext i; simp [l, Pi.single_apply]
    exact (polyRankOn_le_polyRank S P).trans (hrk_eq ▸ Nat.le_floor hlin_le)

/-- Step theorem for Proposition `\label{Main theorem for alphabets of size 2}` (`main.tex`,
line 639): if `P` of degree `d` ($2 \le d < p$) does not agree on $S^n$ with any lower-degree
polynomial and $|\mathrm{bias}_{t, S}(P)| \ge \varepsilon$, then
`polyRankOn S P ≤ disjointRankMinorsFn d (⌊multilinearBound d p (1 / 2) (ε ^ (2 ^ d))⌋ + 1)`. -/
theorem polyRankOn_le_of_no_lower_agreesOn_card_two {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hd : 2 ≤ d) (hdp : d < p) {S : Finset (ZMod p)} (hS : S.card = 2)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = d)
    (hno : ∀ P₁ : MvPolynomial (Fin n) (ZMod p), P₁.totalDegree < d → ¬ AgreesOn S P P₁)
    {ε : ℝ} (hε : 0 < ε) {t : ZMod p} (ht : t ≠ 0)
    (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankOn S P ≤ disjointRankMinorsFn d
      (Nat.floor (multilinearBound d p (1 / 2) (ε ^ (2 ^ d))) + 1) := by
  have hfac_ne : (d.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial Fact.out]; omega
  let _ : NeZero (d.factorial : ZMod p) := ⟨hfac_ne⟩
  let Q := polySquareFreeDegPart d P; let R := polyRemDegPart d P
  have hQ_supp : ∀ s ∈ Q.support, (s.sum fun _ e ↦ e) = d ∧ ∀ i, s i ≤ 1 :=
    fun s hs ↦ ((mem_support_polySquareFreeDegPart_iff d P s).mp hs).2
  let m := symmMultilinearOfSquareFree d Q; let T := TensorRank.ofMultilinearMap m
  let l : ℕ := Nat.floor (multilinearBound d p (1 / 2) (ε ^ (2 ^ d))) + 1
  have hT_lt : TensorRank.essentialPartitionRank T < disjointRankMinorsFn d l := by
    by_contra hge; push Not at hge
    obtain ⟨X, hX, hpr_ge⟩ := TensorRank.le_disjointPartitionRank_iff.mp
      (disjoint_rank_minors_theorem hd (ZMod p) (Fin n) l T hge)
    have hX' : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun _ _ hij ↦ hX hij
    let m_X := TensorRank.toMultilinearMap
      (fun x : ∀ i : Fin d, X i ↦ symmTensorOfSquareFree d Q (fun i ↦ (x i).1))
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega); let D := pmfUniformFinset S hSne
    have hDsub_le : ∀ (_ : Fin d) x, ((pmfSub D D) x).toReal ≤ 1 - 1 / 2 := fun _ x ↦ by
      rw [pmfSub_toReal]; exact (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (pmfUniformFinset_toReal_le_half hS hSne (y - x)) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one D]; norm_num)
    have hbias_mX : ε ^ (2 ^ d) ≤ ‖biasMultilinearPMF (t * (d.factorial : ZMod p))
        (fun _ ↦ pmfSub D D) m_X‖ := by
      rw [biasSet_eq_biasPMF_uniform t hSne] at hbias
      refine ((pow_le_pow_left₀ hε.le hbias (2 ^ d)).trans
        (norm_biasPMF_eval_pow_le_pmfSub (by omega : 1 ≤ d) D hX' hP.le t)).trans ?_
      rw [eq_polySquareFreeDegPart_add_polyRemDegPart d P, polyRestrictPartition_add,
        polyRestrictPartition_eq_zero_of_hasAtMostVars_lt hX' (by omega)
          (hasAtMostVars_polyRemDegPart hP.le), add_zero,
        biasPMF_polyRestrictPartition_eq_biasMultilinearPMF t _ hX' hQ_supp]
      exact Complex.re_le_norm _
    have hpr_ub := partitionRank_le_multilinearBound_of_bias_ge hp hd (by norm_num) le_rfl
      (fun _ ↦ pmfSub D D) hDsub_le (pow_pos hε _) m_X (mul_ne_zero ht hfac_ne) hbias_mX
    have hle :
        (l : ℝ) ≤ (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m_X) : ℝ) := by
      simpa [T, m, m_X, symmMultilinearOfSquareFree_def,
        TensorRank.ofMultilinearMap_toMultilinearMap] using (Nat.cast_le (α := ℝ)).mpr hpr_ge
    linarith [show multilinearBound d p (1 / 2) (ε ^ (2 ^ d)) < (l : ℝ) from by
      dsimp only [l]; push_cast; exact Nat.lt_floor_add_one _]
  have herk := polyEssentialRank_le_essentialPartitionRank hd hQ_supp m
    (symmMultilinearOfSquareFree_perm Q) (eval_eq_symmMultilinearOfSquareFree hQ_supp)
  obtain ⟨V, hV, hQV_rk⟩ := exists_isDiagHomogPoly_polyRankDeg_eq d Q
  have hV_deg := totalDegree_le_of_isDiagHomogPoly hV
  have hRV_supp : ∀ s ∈ (R - V).support, (s.sum fun _ e ↦ e) < d ∨ ∃ i, 2 ≤ s i := fun s hs ↦
    (Finset.mem_union.mp ((by simpa only [sub_eq_add_neg, MvPolynomial.support_neg] using
      MvPolynomial.support_add (p := R) (q := -V) : (R - V).support ⊆ R.support ∪ V.support)
      hs)).elim (support_polyRemDegPart_lt_or_two_le hP.le s) fun hsV ↦
        Or.inr ((isDiagHomogPoly_iff.mp hV) s hsV).2
  obtain ⟨R', hRR', hR'deg⟩ := exists_agreesOn_totalDegree_le_pred_of_card_two hS (by omega)
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ((totalDegree_polyRemDegPart_le d P).trans
      hP.le) hV_deg)) hRV_supp
  let P' : MvPolynomial (Fin n) (ZMod p) := (Q + V) + R'
  have hPP' : AgreesOn S P P' := agreesOn_iff.mpr fun x hx ↦ by
    rw [eq_polySquareFreeDegPart_add_polyRemDegPart d P]
    simp only [P', map_add, ← agreesOn_iff.mp hRR' x hx, map_sub]; ring
  have hQV_deg : (Q + V).totalDegree ≤ d := (MvPolynomial.totalDegree_add _ _).trans
    (max_le (totalDegree_polySquareFreeDegPart_le d P) hV_deg)
  have hP'eq : P'.totalDegree = d := by_contra fun hne ↦ hno P' (lt_of_le_of_ne
    ((MvPolynomial.totalDegree_add _ _).trans (max_le hQV_deg (hR'deg.trans (by omega))))
    hne) hPP'
  have hrk_S : polyRankOn S P ≤ polyRankDeg d (Q + V) + 1 :=
    (polyRankOn_le_of_agreesOn (hP'eq ▸ hP.symm ▸ le_rfl) hPP').trans <| by
      rw [polyRank_def, hP'eq]; exact (polyRankDeg_add_le hd hQV_deg (hR'deg.trans
        (by omega))).trans (Nat.add_le_add_left (polyRankDeg_of_totalDegree_lt hd (by omega)) _)
  dsimp only [T, l] at hT_lt; omega

/-- Inductive restricted-rank bound for $|S| = 2$ and `P.totalDegree ≤ d` ($d < p$). -/
theorem polyRankOn_le_sizeTwoPolyRankBound_of_le {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hdp : d < p) {S : Finset (ZMod p)} (hS : S.card = 2) {P : MvPolynomial (Fin n) (ZMod p)}
    (hP : P.totalDegree ≤ d) {ε : ℝ} (hε : 0 < ε) {t : ZMod p} (ht : t ≠ 0)
    (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankOn S P ≤ sizeTwoPolyRankBound disjointRankMinorsFn p d ε := by
  induction d generalizing P with
  | zero => exact ((polyRankOn_le_polyRank S P).trans (by
      rw [polyRank_def, Nat.eq_zero_of_le_zero hP, polyRankDeg_zero_deg])).trans (Nat.zero_le _)
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [sizeTwoPolyRankBound_one]; exact polyRankOn_le_bound_one_of_le hp hS hP hε ht hbias
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      rw [sizeTwoPolyRankBound_add_two]
      by_cases hex : ∃ P₁, P₁.totalDegree < d' + 2 ∧ AgreesOn S P P₁
      · obtain ⟨P₁, hP₁_lt, hPP₁⟩ := hex
        by_cases hleP : P₁.totalDegree ≤ P.totalDegree
        · obtain ⟨Q₁, hQ₁deg, hP₁Q₁, hQ₁rk⟩ := exists_polyRankOn S P₁
          exact (((hQ₁rk ▸ polyRankOn_le_of_agreesOn (hQ₁deg.trans hleP)
            (agreesOn_trans hPP₁ hP₁Q₁))).trans (ih (by omega) (by omega)
            (by rwa [← biasSet_congr t S (agreesOn_iff.mp hPP₁)]))).trans (le_max_left _ _)
        · exact (ih (by omega) (by omega) hbias).trans (le_max_left _ _)
      · exact (polyRankOn_le_of_no_lower_agreesOn_card_two hp (by omega) hdp hS
          (by_contra fun hne ↦ hex ⟨P, lt_of_le_of_ne hP hne, agreesOn_refl S P⟩)
          (fun P₁ hlt hagg ↦ hex ⟨P₁, hlt, hagg⟩) hε ht hbias).trans (le_max_right _ _)

/-- Proposition (`Main theorem for alphabets of size 2`, `main.tex`, line 639): for prime
$p \ge 3$, $d < p$, $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| = 2$, $\varepsilon > 0$,
and degree-$d$ $P$ with $|\mathrm{bias}_{t, S}(P)| \ge \varepsilon$ for $t \ne 0$,
$\mathrm{rk}_S(P) \le \mathrm{sizeTwoPolyRankBound}\;\Lambda\;p\;d\;\varepsilon$. -/
theorem polyRankOn_le_of_biasSet_ge_card_two {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hdp : d < p) {S : Finset (ZMod p)} (hS : S.card = 2) {P : MvPolynomial (Fin n) (ZMod p)}
    (hP : P.totalDegree = d) {ε : ℝ} (hε : 0 < ε) {t : ZMod p} (ht : t ≠ 0)
    (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankOn S P ≤ sizeTwoPolyRankBound disjointRankMinorsFn p d ε :=
  polyRankOn_le_sizeTwoPolyRankBound_of_le hp hdp hS hP.le hε ht hbias

end SizeTwoEquidistribution

end Papers.arxiv_2209_04932
