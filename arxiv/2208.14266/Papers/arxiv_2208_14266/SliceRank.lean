module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "Sets Avoiding Full-Rank
   Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small", arXiv:2208.14266,
   https://arxiv.org/abs/2208.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2208_14266.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tao's Diagonal Tensor Slice-Rank Theorem and Finite-Field Polynomial Slice-Rank Bound

This module formalizes the slice-rank foundations for Mohamed Omar, *Sets Avoiding Full-Rank
Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small* (`arXiv:2208.14266v1`),
proved under standard Lean axioms:

1. **Ternary Slice-Rank Equivalence**: `hasSliceRankLeK_three_iff_hasSliceRankLe` bridges the
   general order-`k` predicate `HasSliceRankLeK` at `k = 3` with the curried ternary predicate
   `HasSliceRankLe` from `PaperLib.Combinatorics.Additive.CapSet`.
2. **Tao's Diagonal Tensor Slice-Rank Theorem**: `card_le_of_hasSliceRankLeK_diagonal`,
   `tao_slice_rank`, and `enatSliceRank_eq_card_of_diagonal` establish by hyperplane-restriction
   induction on `k ≥ 2` that any diagonal order-`k` tensor `T : (Fin k → A) → F` with nonzero
   diagonal entries over a field `F` has slice rank equal to `Fintype.card A`.
3. **Illustrative Slice-Rank Examples and Arity Sharpness**: `elemSymmTwoF3` formalizes the
   symmetric quadratic polynomial `v 0 * v 1 + v 0 * v 2 + v 1 * v 2` on `(ZMod 3)^3`, proving
   `not_isSlice_elemSymmTwoF3` and `sliceRank_elemSymmTwoF3 : sliceRank elemSymmTwoF3 = 2`, while
   `sliceRank_const_one_finOne` shows sharpness of the `2 ≤ k` hypothesis at `k = 1`.
4. **Finite-Field Reduced Polynomial Slice-Rank Bound**: `hasSliceRankLeK_eval_mvPolynomial` and
   `sliceRank_eval_mvPolynomial_le` reduce individual variable exponents modulo `q - 1` via
   `x ^ q = x` in `F` and group monomials by a pigeonhole low-degree block coordinate to obtain
   the upper bound `r * lowDegreeMonomialCount (Fintype.card F) (k * n) (D / r)`.

## Main declarations

* `Papers.arxiv_2208_14266.hasSliceRankLeK_three_iff_hasSliceRankLe`
* `Papers.arxiv_2208_14266.card_le_of_hasSliceRankLeK_diagonal`
* `Papers.arxiv_2208_14266.tao_slice_rank`
* `Papers.arxiv_2208_14266.enatSliceRank_eq_card_of_diagonal`
* `Papers.arxiv_2208_14266.elemSymmTwoF3`
* `Papers.arxiv_2208_14266.not_isSlice_elemSymmTwoF3`
* `Papers.arxiv_2208_14266.sliceRank_elemSymmTwoF3`
* `Papers.arxiv_2208_14266.sliceRank_const_one_finOne`
* `Papers.arxiv_2208_14266.hasSliceRankLeK_eval_mvPolynomial`
* `Papers.arxiv_2208_14266.sliceRank_eval_mvPolynomial_le`

## Source correspondence

* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, line 139: `elemSymmTwoF3`,
  `not_isSlice_elemSymmTwoF3`, `sliceRank_elemSymmTwoF3`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 141–143:
  `card_le_of_hasSliceRankLeK_diagonal`, `tao_slice_rank`, `enatSliceRank_eq_card_of_diagonal`,
  `sliceRank_const_one_finOne`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 156–162:
  `hasSliceRankLeK_eval_mvPolynomial`, `sliceRank_eval_mvPolynomial_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14266

/-! ### 1. Ternary Bridge to `HasSliceRankLe` -/

section TernaryBridge

/-- Equivalence between the order-`k` slice-rank bound `HasSliceRankLeK` at `k = 3` and the
curried ternary slice-rank bound `HasSliceRankLe`. -/
theorem hasSliceRankLeK_three_iff_hasSliceRankLe {I F : Type*} [CommSemiring F]
    (T : (Fin 3 → I) → F) (r : ℕ) :
    HasSliceRankLeK T r ↔ HasSliceRankLe (fun x y z ↦ T ![x, y, z]) r := by
  classical
  constructor
  · intro hr
    rcases (hasSliceRankLeK_iff T r).mp hr with ⟨S, hS, hT⟩
    have hS' := fun a : Fin r ↦ (isSlice_iff (S a)).mp (hS a)
    let coord : Fin r → Fin 3 := fun a ↦ (hS' a).choose
    let f : Fin r → I → F := fun a ↦ (hS' a).choose_spec.choose
    let g : (a : Fin r) → (({j : Fin 3 // j ≠ coord a} → I) → F) :=
      fun a ↦ (hS' a).choose_spec.choose_spec.choose
    have hfg : ∀ (a : Fin r) (x : Fin 3 → I),
        S a x = f a (x (coord a)) * g a (fun j ↦ x j.1) :=
      fun a ↦ (hS' a).choose_spec.choose_spec.choose_spec
    let S₀ : Finset (Fin r) := Finset.univ.filter fun a ↦ coord a = 0
    let S₁ : Finset (Fin r) := Finset.univ.filter fun a ↦ coord a = 1
    let S₂ : Finset (Fin r) := Finset.univ.filter fun a ↦ coord a = 2
    have hunion : (Finset.univ : Finset (Fin r)) = S₀ ∪ (S₁ ∪ S₂) := by
      ext a; simp only [S₀, S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      generalize coord a = c; fin_cases c <;> simp
    have hdisj₀ : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun a h0 h12 ↦ by
      have hc0 : coord a = 0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hc1 : coord a = 1 := (Finset.mem_filter.mp h1).2; omega
      · have hc2 : coord a = 2 := (Finset.mem_filter.mp h2).2; omega
    have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      have hc1 : coord a = 1 := (Finset.mem_filter.mp h1).2
      have hc2 : coord a = 2 := (Finset.mem_filter.mp h2).2; omega
    have hcard : S₀.card + S₁.card + S₂.card ≤ r := by
      have htot : (Finset.univ : Finset (Fin r)).card = r := by simp
      rw [hunion, Finset.card_union_of_disjoint hdisj₀,
        Finset.card_union_of_disjoint hdisj₁₂] at htot
      omega
    let e₀ : Fin S₀.card ≃ {a // a ∈ S₀} := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
    let e₁ : Fin S₁.card ≃ {a // a ∈ S₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
    let e₂ : Fin S₂.card ≃ {a // a ∈ S₂} := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
    refine ⟨S₀.card, S₁.card, S₂.card, hcard,
      fun a x ↦ f (e₀ a).1 x, fun a y z ↦ g (e₀ a).1 (fun j ↦ if j.1 = 1 then y else z),
      fun b y ↦ f (e₁ b).1 y, fun b x z ↦ g (e₁ b).1 (fun j ↦ if j.1 = 0 then x else z),
      fun c z ↦ f (e₂ c).1 z, fun c x y ↦ g (e₂ c).1 (fun j ↦ if j.1 = 0 then x else y), ?_⟩
    intro x y z; dsimp only
    have happ := congrFun hT ![x, y, z]
    simp only [Finset.sum_apply] at happ
    rw [happ, hunion, Finset.sum_union hdisj₀, Finset.sum_union hdisj₁₂, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [← Finset.sum_coe_sort S₀, ← Equiv.sum_comp e₀]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hc : coord (e₀ a).1 = 0 := (Finset.mem_filter.mp (e₀ a).2).2
      rw [hfg]; refine congrArg₂ (· * ·) (by simp [hc]) ?_
      congr 1; ext ⟨j, hj⟩; rw [hc] at hj; fin_cases j <;> simp at hj ⊢
    · rw [← Finset.sum_coe_sort S₁, ← Equiv.sum_comp e₁]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hc : coord (e₁ b).1 = 1 := (Finset.mem_filter.mp (e₁ b).2).2
      rw [hfg]; refine congrArg₂ (· * ·) (by simp [hc]) ?_
      congr 1; ext ⟨j, hj⟩; rw [hc] at hj; fin_cases j <;> simp at hj ⊢
    · rw [← Finset.sum_coe_sort S₂, ← Equiv.sum_comp e₂]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc : coord (e₂ c).1 = 2 := (Finset.mem_filter.mp (e₂ c).2).2
      rw [hfg]; refine congrArg₂ (· * ·) (by simp [hc]) ?_
      congr 1; ext ⟨j, hj⟩; rw [hc] at hj; fin_cases j <;> simp at hj ⊢
  · rintro ⟨r₁, r₂, r₃, hsum, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    let T₁ : (Fin 3 → I) → F := fun v ↦ ∑ a : Fin r₁, f₁ a (v 0) * g₁ a (v 1) (v 2)
    let T₂ : (Fin 3 → I) → F := fun v ↦ ∑ b : Fin r₂, f₂ b (v 1) * g₂ b (v 0) (v 2)
    let T₃ : (Fin 3 → I) → F := fun v ↦ ∑ c : Fin r₃, f₃ c (v 2) * g₃ c (v 0) (v 1)
    have h₁ : HasSliceRankLeK T₁ r₁ := (hasSliceRankLeK_iff T₁ r₁).mpr
      ⟨fun a v ↦ f₁ a (v 0) * g₁ a (v 1) (v 2), fun a ↦ (isSlice_iff _).mpr
        ⟨0, f₁ a, fun w ↦ g₁ a (w ⟨1, by decide⟩) (w ⟨2, by decide⟩), fun _ ↦ rfl⟩,
        by ext v; simp [T₁]⟩
    have h₂ : HasSliceRankLeK T₂ r₂ := (hasSliceRankLeK_iff T₂ r₂).mpr
      ⟨fun b v ↦ f₂ b (v 1) * g₂ b (v 0) (v 2), fun b ↦ (isSlice_iff _).mpr
        ⟨1, f₂ b, fun w ↦ g₂ b (w ⟨0, by decide⟩) (w ⟨2, by decide⟩), fun _ ↦ rfl⟩,
        by ext v; simp [T₂]⟩
    have h₃ : HasSliceRankLeK T₃ r₃ := (hasSliceRankLeK_iff T₃ r₃).mpr
      ⟨fun c v ↦ f₃ c (v 2) * g₃ c (v 0) (v 1), fun c ↦ (isSlice_iff _).mpr
        ⟨2, f₃ c, fun w ↦ g₃ c (w ⟨0, by decide⟩) (w ⟨1, by decide⟩), fun _ ↦ rfl⟩,
        by ext v; simp [T₃]⟩
    have heq : T = T₁ + T₂ + T₃ := by
      ext v; have hv : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
      simpa [T₁, T₂, T₃, hv] using hT (v 0) (v 1) (v 2)
    rw [heq]; exact ((h₁.add h₂).add h₃).mono (by omega) hsum

end TernaryBridge

/-! ### 2. Tao's Diagonal Tensor Slice-Rank Theorem -/

section TaoSliceRank

private lemma matrix_rank_add_le {I K : Type*} [Field K] [Fintype I]
    (A B : Matrix I I K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {I K α : Type*} [Field K] [Fintype I]
    (s : Finset α) (M : α → Matrix I I K) :
    (∑ a ∈ s, M a).rank ≤ ∑ a ∈ s, (M a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (M a) (∑ b ∈ s, M b)).trans (Nat.add_le_add_left ih _)

private lemma exists_mem_support_card_ge_finrank {I K : Type*} [Field K] [Fintype I]
    [DecidableEq K] (V : Submodule K (I → K)) :
    ∃ c ∈ V, Module.finrank K V ≤ (Finset.univ.filter fun x : I ↦ c x ≠ 0).card := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ c ∈ V, (Finset.univ.filter fun x : I ↦ c x ≠ 0).card = m
  have hP0 : P 0 := ⟨0, V.zero_mem, by simp⟩
  let m₀ : ℕ := Nat.findGreatest P (Fintype.card I)
  rcases Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0 with ⟨c, hcV, hc_card⟩
  have hc_max : ∀ c' ∈ V, (Finset.univ.filter fun x : I ↦ c' x ≠ 0).card ≤ m₀ := fun c' hc' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨c', hc', rfl⟩
  let U : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
  refine ⟨c, hcV, ?_⟩
  change Module.finrank K V ≤ U.card
  by_contra hlt; push Not at hlt
  let ρ : V →ₗ[K] ({x // x ∈ U} → K) :=
    { toFun := fun v s ↦ v.1 s.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ U.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe U)
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero_on_U : ∀ x ∈ U, v.1 x = 0 := fun x hx ↦ congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, v.1 x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ U := fun hx₀U ↦ hx₀ (hv_zero_on_U x₀ hx₀U)
  have hc_x₀ : c x₀ = 0 := by
    by_contra hne; exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let U' : Finset I := Finset.univ.filter fun x : I ↦ (c + v.1) x ≠ 0
  have hsub : U ⊂ U' := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x₀, by simp [U', hc_x₀, hx₀], hx₀_notMem⟩
    · intro x hx
      simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_U x hx, add_zero]
      exact (Finset.mem_filter.mp hx).2
  have hcard_lt : U.card < U'.card := Finset.card_lt_card hsub
  have hcard_le : U'.card ≤ U.card := hc_card.symm ▸ hc_max (c + v.1) (V.add_mem hcV v.2)
  omega

/-- Over any field `F` and finite type `A`, if an order-`k` tensor `T : (Fin k → A) → F` with
`2 ≤ k` is nonzero on the diagonal and vanishes off the diagonal, then any slice-rank upper bound
`r` satisfies `Fintype.card A ≤ r`. -/
theorem card_le_of_hasSliceRankLeK_diagonal {A F : Type*} [Field F] [Fintype A]
    {k r : ℕ} (hk : 2 ≤ k) {T : (Fin k → A) → F}
    (hdiag : ∀ x : A, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ a : Fin k → A, T a ≠ 0 → ∀ i j : Fin k, a i = a j)
    (hr : HasSliceRankLeK T r) :
    Fintype.card A ≤ r := by
  classical
  induction k, hk using Nat.le_induction generalizing A r with
  | base =>
    rcases (hasSliceRankLeK_iff T r).mp hr with ⟨S, hS, hT⟩
    let M : Matrix A A F := Matrix.of fun x y ↦ T ![x, y]
    have hM_diag : M = Matrix.diagonal (fun x ↦ T (fun _ ↦ x)) := by
      ext x y; simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]; congr 1; ext i; fin_cases i <;> rfl
      · simp only [hxy, ↓reduceIte]; by_contra hne; exact hxy (hoff ![x, y] hne 0 1)
    have hM_rank : M.rank = Fintype.card A := by
      rw [hM_diag, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv hdiag)
    let M_slice : Fin r → Matrix A A F := fun a ↦ Matrix.of fun x y ↦ S a ![x, y]
    have hM_sum : M = ∑ a : Fin r, M_slice a := by
      ext x y; simpa [M, M_slice, Matrix.sum_apply] using congrFun hT ![x, y]
    have hslice_le : ∀ a : Fin r, (M_slice a).rank ≤ 1 := by
      intro a
      rcases (isSlice_iff (S a)).mp (hS a) with ⟨i, f, g, hfg⟩
      fin_cases i
      · have heq : M_slice a = Matrix.vecMulVec f (fun y ↦ g (fun _ ↦ y)) := by
          ext x y; simp only [M_slice, Matrix.of_apply, Matrix.vecMulVec_apply, hfg]
          congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
        rw [heq]; exact Matrix.rank_vecMulVec_le _ _
      · have heq : M_slice a = Matrix.vecMulVec (fun x ↦ g (fun _ ↦ x)) f := by
          ext x y; simp only [M_slice, Matrix.of_apply, Matrix.vecMulVec_apply, hfg, mul_comm]
          congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
        rw [heq]; exact Matrix.rank_vecMulVec_le _ _
    have hle : M.rank ≤ r := by
      rw [hM_sum]
      exact (matrix_rank_sum_le _ _).trans <|
        (Finset.sum_le_sum fun a _ ↦ hslice_le a).trans_eq (by simp)
    omega
  | succ k hk ih =>
    rcases (hasSliceRankLeK_iff T r).mp hr with ⟨S, hS, hT⟩
    have hS' := fun a : Fin r ↦ (isSlice_iff (S a)).mp (hS a)
    let coord : Fin r → Fin (k + 1) := fun a ↦ (hS' a).choose
    let f : Fin r → A → F := fun a ↦ (hS' a).choose_spec.choose
    let g : (a : Fin r) → (({j : Fin (k + 1) // j ≠ coord a} → A) → F) :=
      fun a ↦ (hS' a).choose_spec.choose_spec.choose
    have hfg : ∀ (a : Fin r) (v : Fin (k + 1) → A),
        S a v = f a (v (coord a)) * g a (fun j ↦ v j.1) :=
      fun a ↦ (hS' a).choose_spec.choose_spec.choose_spec
    let S₀ : Finset (Fin r) := Finset.univ.filter fun a ↦ coord a = 0
    let Spos : Finset (Fin r) := Finset.univ.filter fun a ↦ coord a ≠ 0
    have hcard_part : S₀.card + Spos.card = r := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
        (fun a ↦ coord a = 0) (fun _ ↦ (1 : ℕ))
      simpa [S₀, Spos] using h1
    let Φ : (A → F) →ₗ[F] ({a // a ∈ S₀} → F) :=
      { toFun := fun c u ↦ ∑ x : A, c x * f u.1 x
        map_add' := fun c₁ c₂ ↦ by ext u; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c ↦ by ext u; simp [mul_assoc, ← Finset.mul_sum] }
    have hrank_nullity : Fintype.card A ≤ S₀.card + Module.finrank F (LinearMap.ker Φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      have hdom : Module.finrank F (A → F) = Fintype.card A := Module.finrank_fintype_fun_eq_card F
      have hcod : Module.finrank F (LinearMap.range Φ) ≤ S₀.card :=
        (Submodule.finrank_le _).trans_eq <|
          (Module.finrank_fintype_fun_eq_card F).trans (Fintype.card_coe S₀)
      omega
    obtain ⟨c, hc_ker, hfinrank_le_U⟩ := exists_mem_support_card_ge_finrank (LinearMap.ker Φ)
    let U : Finset A := Finset.univ.filter fun x ↦ c x ≠ 0
    have hfinrank_le_U' : Module.finrank F (LinearMap.ker Φ) ≤ U.card := hfinrank_le_U
    let T' : (Fin k → {x : A // x ∈ U}) → F :=
      fun b ↦ ∑ x : A, c x * T (Fin.cons x (fun m ↦ (b m).1))
    have hdiag' : ∀ u : {x : A // x ∈ U}, T' (fun _ ↦ u) ≠ 0 := by
      intro u
      have heq : T' (fun _ ↦ u) = c u.1 * T (fun _ ↦ u.1) := by
        simp only [T']
        rw [Finset.sum_eq_single u.1]
        · congr 2; ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
        · intro x _ hxu
          have hT0 : T (Fin.cons x (fun _ ↦ u.1)) = 0 := by
            by_contra hne
            have h01 := hoff (Fin.cons x (fun _ ↦ u.1)) hne 0 (Fin.succ ⟨0, by omega⟩)
            simp only [Fin.cons_zero, Fin.cons_succ] at h01
            exact hxu h01
          rw [hT0, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ u.1) hmem
      rw [heq]
      exact mul_ne_zero (Finset.mem_filter.mp u.2).2 (hdiag u.1)
    have hoff' : ∀ b : Fin k → {x : A // x ∈ U}, T' b ≠ 0 → ∀ i j : Fin k, b i = b j := by
      intro b hb i j
      obtain ⟨x, _, hx_ne⟩ : ∃ x ∈ (Finset.univ : Finset A),
          c x * T (Fin.cons x (fun m ↦ (b m).1)) ≠ 0 := by
        by_contra hall; push Not at hall; exact hb (Finset.sum_eq_zero hall)
      have hT_ne : T (Fin.cons x (fun m ↦ (b m).1)) ≠ 0 := right_ne_zero_of_mul hx_ne
      exact Subtype.ext (by simpa using hoff (Fin.cons x (fun m ↦ (b m).1)) hT_ne i.succ j.succ)
    have hr' : HasSliceRankLeK T' Spos.card := by
      let epos : Fin Spos.card ≃ {a // a ∈ Spos} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Spos)).symm
      rw [hasSliceRankLeK_iff]
      refine ⟨fun q b ↦ ∑ x : A, c x * S (epos q).1 (Fin.cons x (fun m ↦ (b m).1)),
        fun q ↦ ?_, ?_⟩
      · let a : Fin r := (epos q).1
        have ha : coord a ≠ 0 := (Finset.mem_filter.mp (epos q).2).2
        let i' : Fin k := (coord a).pred ha
        have hi' : i'.succ = coord a := Fin.succ_pred (coord a) ha
        have hpred_ne : ∀ (j : Fin (k + 1)), j ≠ coord a → (hj0 : j ≠ 0) → j.pred hj0 ≠ i' := by
          intro j hj hj0 heq
          exact hj ((Fin.succ_pred j hj0).symm.trans ((congrArg Fin.succ heq).trans hi'))
        rw [isSlice_iff]
        refine ⟨i', fun u ↦ f a u.1, fun w ↦ ∑ x : A, c x *
          g a (fun j ↦ if hj0 : j.1 = 0 then x else (w ⟨j.1.pred hj0, hpred_ne j.1 j.2 hj0⟩).1),
          fun b ↦ ?_⟩
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        let v_x : Fin (k + 1) → A := Fin.cons x (fun m ↦ (b m).1)
        change c x * S a v_x = _
        have hcons_i : v_x (coord a) = (b i').1 := by simp [v_x, ← hi']
        rw [hfg, hcons_i]
        have hg_eq : g a (fun j ↦ v_x j.1) =
            g a (fun j ↦ if hj0 : j.1 = 0 then x else (b (j.1.pred hj0)).1) := by
          congr 1; ext ⟨j, hj⟩; dsimp only [v_x]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp only [hj0, ↓reduceDIte]
            conv_lhs => rw [← Fin.succ_pred j hj0, Fin.cons_succ]
        rw [hg_eq]; ring
      · ext b
        simp only [T', Finset.sum_apply]
        have hstep : (∑ x : A, c x * T (Fin.cons x (fun m ↦ (b m).1))) =
            ∑ a : Fin r, ∑ x : A, c x * S a (Fin.cons x (fun m ↦ (b m).1)) := by
          calc ∑ x : A, c x * T (Fin.cons x (fun m ↦ (b m).1))
              = ∑ x : A, ∑ a : Fin r, c x * S a (Fin.cons x (fun m ↦ (b m).1)) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have happ := congrFun hT (Fin.cons x (fun m ↦ (b m).1))
                simp only [Finset.sum_apply] at happ; rw [happ, Finset.mul_sum]
            _ = ∑ a : Fin r, ∑ x : A, c x * S a (Fin.cons x (fun m ↦ (b m).1)) := Finset.sum_comm
        rw [hstep, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
          (fun a ↦ coord a = 0)]
        change (∑ a ∈ S₀, _) + (∑ a ∈ Spos, _) = _
        have hS₀_zero : ∑ a ∈ S₀, ∑ x : A, c x * S a (Fin.cons x (fun m ↦ (b m).1)) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hc0 : coord a = 0 := (Finset.mem_filter.mp ha).2
          have hc_orth : ∑ x : A, c x * f a x = 0 := congrFun hc_ker ⟨a, ha⟩
          let G₀ : F := g a (fun j ↦ (b (j.1.pred (hc0 ▸ j.2))).1)
          have hterm : ∀ x : A, S a (Fin.cons x (fun m ↦ (b m).1)) = f a x * G₀ := by
            intro x; rw [hfg]; refine congrArg₂ (· * ·) (by rw [hc0, Fin.cons_zero]) ?_
            simp only [G₀]; congr 1; ext ⟨j, hj⟩; dsimp only
            have hj0 : j ≠ 0 := hc0 ▸ hj
            conv_lhs => rw [← Fin.succ_pred j hj0, Fin.cons_succ]
          calc ∑ x : A, c x * S a (Fin.cons x (fun m ↦ (b m).1))
              = (∑ x : A, c x * f a x) * G₀ := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by rw [hterm x]; ring
            _ = 0 := by rw [hc_orth, zero_mul]
        rw [hS₀_zero, zero_add, ← Finset.sum_coe_sort Spos, ← Equiv.sum_comp epos]
    have hU_le : U.card ≤ Spos.card := by
      have hcard_U := ih hdiag' hoff' hr'
      rwa [Fintype.card_coe] at hcard_U
    omega

/-- **Tao's Diagonal Tensor Slice-Rank Theorem**: over any field `F` and finite type `A`, if an
order-`k` tensor `T : (Fin k → A) → F` with `2 ≤ k` satisfies `T a ≠ 0` if and only if all entries
of `a` coincide, then `Fintype.card A = sliceRank T`. -/
theorem tao_slice_rank {A F : Type*} [Field F] [Fintype A] {k : ℕ} (hk : 2 ≤ k)
    {T : (Fin k → A) → F}
    (hT : ∀ a : Fin k → A, T a ≠ 0 ↔ ∀ i j : Fin k, a i = a j) :
    Fintype.card A = sliceRank T := by
  apply le_antisymm
  · exact card_le_of_hasSliceRankLeK_diagonal hk
      (fun x ↦ (hT (fun _ ↦ x)).mpr fun _ _ ↦ rfl)
      (fun a ha ↦ (hT a).mp ha)
      (hasSliceRankLeK_sliceRank (by omega) T)
  · exact (sliceRank_le_iff (by omega)).mpr (hasSliceRankLeK_card_coord ⟨0, by omega⟩ T)

/-- Extended-natural version of Tao's diagonal tensor slice-rank theorem for `2 ≤ k`. -/
theorem enatSliceRank_eq_card_of_diagonal {A F : Type*} [Field F] [Fintype A]
    {k : ℕ} (hk : 2 ≤ k) {T : (Fin k → A) → F}
    (hT : ∀ a : Fin k → A, T a ≠ 0 ↔ ∀ i j : Fin k, a i = a j) :
    enatSliceRank T = (Fintype.card A : ℕ∞) := by
  rw [enatSliceRank_eq_coe_sliceRank (by omega), ← tao_slice_rank hk hT]

end TaoSliceRank

/-! ### 3. Concrete Examples and Arity Sharpness -/

section ExamplesAndSharpness

/-- The elementary symmetric degree-`2` polynomial `v 0 * v 1 + v 0 * v 2 + v 1 * v 2` on
`Fin 3 → ZMod 3`. -/
def elemSymmTwoF3 (v : Fin 3 → ZMod 3) : ZMod 3 :=
  v 0 * v 1 + v 0 * v 2 + v 1 * v 2

theorem elemSymmTwoF3_def :
    elemSymmTwoF3 = fun v : Fin 3 → ZMod 3 ↦ v 0 * v 1 + v 0 * v 2 + v 1 * v 2 := by
  rfl

@[simp, grind =]
theorem elemSymmTwoF3_apply (v : Fin 3 → ZMod 3) :
    elemSymmTwoF3 v = v 0 * v 1 + v 0 * v 2 + v 1 * v 2 := by
  rfl

/-- `elemSymmTwoF3` is not a single slice. -/
theorem not_isSlice_elemSymmTwoF3 : ¬ IsSlice elemSymmTwoF3 := by
  intro h
  have no_factor : ∀ (f : ZMod 3 → ZMod 3) (G : ZMod 3 → ZMod 3 → ZMod 3),
      (1 : ZMod 3) = f 0 * G 1 1 → (0 : ZMod 3) = f 0 * G 1 0 →
      (1 : ZMod 3) = f 1 * G 1 0 → False := by
    intro f G h1 h0 h2
    have h10 : (1 : ZMod 3) = 0 := by
      calc (1 : ZMod 3) = (f 0 * G 1 1) * (f 1 * G 1 0) := by rw [← h1, ← h2, mul_one]
        _ = (f 0 * G 1 0) * (G 1 1 * f 1) := by ring
        _ = 0 := by rw [← h0, zero_mul]
    exact absurd h10 (by decide)
  rcases (isSlice_iff elemSymmTwoF3).mp h with ⟨i, f, g, hfg⟩
  fin_cases i
  · let G : ZMod 3 → ZMod 3 → ZMod 3 := fun y z ↦ g (fun j ↦ if j.1 = 1 then y else z)
    have hG : ∀ x y z : ZMod 3, elemSymmTwoF3 ![x, y, z] = f x * G y z := fun x y z ↦ by
      rw [hfg]; congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    exact no_factor f G (by simpa using hG 0 1 1) (by simpa using hG 0 1 0)
      (by simpa using hG 1 1 0)
  · let G : ZMod 3 → ZMod 3 → ZMod 3 := fun x z ↦ g (fun j ↦ if j.1 = 0 then x else z)
    have hG : ∀ x y z : ZMod 3, elemSymmTwoF3 ![x, y, z] = f y * G x z := fun x y z ↦ by
      rw [hfg]; congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    exact no_factor f G (by simpa using hG 1 0 1) (by simpa using hG 1 0 0)
      (by simpa using hG 1 1 0)
  · let G : ZMod 3 → ZMod 3 → ZMod 3 := fun x y ↦ g (fun j ↦ if j.1 = 0 then x else y)
    have hG : ∀ x y z : ZMod 3, elemSymmTwoF3 ![x, y, z] = f z * G x y := fun x y z ↦ by
      rw [hfg]; congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    exact no_factor f G (by simpa using hG 1 1 0) (by simpa using hG 1 0 0)
      (by simpa using hG 1 0 1)

/-- `elemSymmTwoF3` has exact slice rank `2`, witnessed by the decomposition
`v 0 * (v 1 + v 2) + v 1 * v 2`. -/
theorem sliceRank_elemSymmTwoF3 : sliceRank elemSymmTwoF3 = 2 := by
  have hle : sliceRank elemSymmTwoF3 ≤ 2 := by
    rw [sliceRank_le_iff (by omega)]
    let S₁ : (Fin 3 → ZMod 3) → ZMod 3 := fun v ↦ v 0 * (v 1 + v 2)
    let S₂ : (Fin 3 → ZMod 3) → ZMod 3 := fun v ↦ v 1 * v 2
    have h₁ : HasSliceRankLeK S₁ 1 := (hasSliceRankLeK_one_iff S₁).mpr <|
      (isSlice_iff S₁).mpr ⟨0, id, fun w ↦ w ⟨1, by decide⟩ + w ⟨2, by decide⟩, fun _ ↦ rfl⟩
    have h₂ : HasSliceRankLeK S₂ 1 := (hasSliceRankLeK_one_iff S₂).mpr <|
      (isSlice_iff S₂).mpr ⟨1, id, fun w ↦ w ⟨2, by decide⟩, fun _ ↦ rfl⟩
    have heq : elemSymmTwoF3 = S₁ + S₂ := by
      ext v; simp only [elemSymmTwoF3_apply, Pi.add_apply, S₁, S₂]; ring
    rw [heq]; exact h₁.add h₂
  have hnle1 : ¬ sliceRank elemSymmTwoF3 ≤ 1 := by
    rw [sliceRank_le_iff (by omega), hasSliceRankLeK_one_iff]
    exact not_isSlice_elemSymmTwoF3
  omega

/-- Sharpness of the `2 ≤ k` hypothesis in `tao_slice_rank`: at arity `k = 1`, the constant
nonzero tensor `fun _ : Fin 1 → A ↦ 1` is vacuously diagonal on `A` yet has slice rank `1`
regardless of the cardinality of `A`. -/
theorem sliceRank_const_one_finOne {A F : Type*} [Field F] [Finite A] [Nonempty A] :
    sliceRank (fun _ : Fin 1 → A ↦ (1 : F)) = 1 := by
  have hle1 : sliceRank (fun _ : Fin 1 → A ↦ (1 : F)) ≤ 1 := by
    rw [sliceRank_le_iff (by omega), hasSliceRankLeK_one_iff, isSlice_iff]
    exact ⟨0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ (mul_one 1).symm⟩
  have hnle0 : ¬ sliceRank (fun _ : Fin 1 → A ↦ (1 : F)) ≤ 0 := by
    rw [sliceRank_le_iff (by omega), hasSliceRankLeK_zero_iff]
    intro h0
    exact one_ne_zero (congrFun h0 (fun _ ↦ Classical.arbitrary A))
  omega

end ExamplesAndSharpness

/-! ### 4. Finite-Field Reduced Polynomial Slice-Rank Bound -/

section PolynomialSliceRankBound

private def redExp (q : ℕ) (hq : 2 ≤ q) (m : ℕ) : Fin q :=
  if m = 0 then ⟨0, by omega⟩
  else ⟨(m - 1) % (q - 1) + 1, by
    have hlt : (m - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    omega⟩

private lemma redExp_le (q : ℕ) (hq : 2 ≤ q) (m : ℕ) : (redExp q hq m : ℕ) ≤ m := by
  simp only [redExp]
  split_ifs with hm
  · simp
  · simp only
    have hle : (m - 1) % (q - 1) ≤ m - 1 := Nat.mod_le _ _
    omega

private lemma pow_eq_pow_redExp {F : Type*} [Field F] [Fintype F]
    (hq : 2 ≤ Fintype.card F) (u : F) (m : ℕ) :
    u ^ m = u ^ (redExp (Fintype.card F) hq m : ℕ) := by
  simp only [redExp]
  split_ifs with hm
  · subst hm; rfl
  · dsimp only
    by_cases hu : u = 0
    · subst hu; rw [zero_pow hm, zero_pow (by omega)]
    · have hdecomp : m =
          (Fintype.card F - 1) * ((m - 1) / (Fintype.card F - 1)) +
            ((m - 1) % (Fintype.card F - 1) + 1) := by
        have hdiv := Nat.div_add_mod (m - 1) (Fintype.card F - 1)
        omega
      conv_lhs => rw [hdecomp]
      rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one u hu, one_pow, one_mul]

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, evaluating any polynomial
`P : MvPolynomial (Fin r × Fin k × Fin n) F` of total degree at most `D` (with `1 ≤ r`) on tuples
`v : Fin r → {x : Fin k → Fin n → F // x ∈ A}` yields an order-`r` tensor of slice rank at most
`r * lowDegreeMonomialCount q (k * n) (D / r)`. -/
theorem hasSliceRankLeK_eval_mvPolynomial {F : Type*} [Field F] [Fintype F]
    {r k n D : ℕ} (hr : 1 ≤ r) (A : Finset (Fin k → Fin n → F))
    (P : MvPolynomial (Fin r × Fin k × Fin n) F) (hdeg : P.totalDegree ≤ D) :
    HasSliceRankLeK
      (fun v : Fin r → {x : Fin k → Fin n → F // x ∈ A} ↦
        MvPolynomial.eval (fun p : Fin r × Fin k × Fin n ↦ (v p.1).1 p.2.1 p.2.2) P)
      (r * lowDegreeMonomialCount (Fintype.card F) (k * n) (D / r)) := by
  classical
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let X := {x : Fin k → Fin n → F // x ∈ A}
  let e : Fin k × Fin n ≃ Fin (k * n) := finProdFinEquiv
  let redTuple : ((Fin r × Fin k × Fin n) →₀ ℕ) → Fin r → Fin (k * n) → Fin q :=
    fun d i t ↦ redExp q hq (d (i, e.symm t))
  let degSum : (Fin (k * n) → Fin q) → ℕ := fun μ ↦ ∑ t : Fin (k * n), (μ t : ℕ)
  let Mlow : Finset (Fin (k * n) → Fin q) := Finset.univ.filter fun μ ↦ degSum μ ≤ D / r
  let mon : (Fin (k * n) → Fin q) → X → F :=
    fun μ u ↦ ∏ t : Fin (k * n), (u.1 (e.symm t).1 (e.symm t).2) ^ (μ t : ℕ)
  have hexists : ∀ d ∈ P.support, ∃ i : Fin r, redTuple d i ∈ Mlow := by
    intro d hd
    have hsum_le_D : ∑ i : Fin r, degSum (redTuple d i) ≤ D := by
      have hd_tot : (d.sum fun _ m ↦ m) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
      have hd_fintype : (d.sum fun _ m ↦ m) = ∑ p : Fin r × Fin k × Fin n, d p := by
        change ∑ p ∈ d.support, d p = ∑ p ∈ Finset.univ, d p
        exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ Finsupp.notMem_support_iff.mp hp
      have hd_split : (∑ p : Fin r × Fin k × Fin n, d p) =
          ∑ i : Fin r, ∑ t : Fin (k * n), d (i, e.symm t) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← Equiv.sum_comp e.symm]
      have hred_le : ∑ i : Fin r, degSum (redTuple d i) ≤
          ∑ i : Fin r, ∑ t : Fin (k * n), d (i, e.symm t) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ redExp_le q hq _
      linarith
    by_contra hall; push Not at hall
    have hgt : ∀ i : Fin r, D / r + 1 ≤ degSum (redTuple d i) := fun i ↦ by
      have hi := hall i; simp only [Mlow, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    have hsum_ge : r * (D / r + 1) ≤ ∑ i : Fin r, degSum (redTuple d i) := by
      calc r * (D / r + 1) = ∑ _i : Fin r, (D / r + 1) := by simp
        _ ≤ ∑ i : Fin r, degSum (redTuple d i) := Finset.sum_le_sum fun i _ ↦ hgt i
    have hdiv := Nat.div_add_mod D r
    have hmod : D % r < r := Nat.mod_lt D hr
    linarith
  let chooseCoord : ((Fin r × Fin k × Fin n) →₀ ℕ) → Fin r :=
    fun d ↦ if hd : d ∈ P.support then (hexists d hd).choose else ⟨0, hr⟩
  let tag : ((Fin r × Fin k × Fin n) →₀ ℕ) → Fin r × (Fin (k * n) → Fin q) :=
    fun d ↦ (chooseCoord d, redTuple d (chooseCoord d))
  let Idx : Finset (Fin r × (Fin (k * n) → Fin q)) := Finset.univ ×ˢ Mlow
  have hmaps : ∀ d ∈ P.support, tag d ∈ Idx := fun d hd ↦ by
    simp only [Idx, tag, chooseCoord, hd, ↓reduceDIte, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact (hexists d hd).choose_spec
  let T_fiber : Fin r × (Fin (k * n) → Fin q) → (Fin r → X) → F :=
    fun p v ↦ ∑ d ∈ P.support.filter (fun d ↦ tag d = p),
      P.coeff d * ∏ i : Fin r, mon (redTuple d i) (v i)
  have hT_eq : (fun v : Fin r → X ↦
        MvPolynomial.eval (fun p : Fin r × Fin k × Fin n ↦ (v p.1).1 p.2.1 p.2.2) P) =
      ∑ p ∈ Idx, T_fiber p := by
    ext v; rw [MvPolynomial.eval_eq', Finset.sum_apply]
    have hmon_prod : ∀ d : (Fin r × Fin k × Fin n) →₀ ℕ,
        (∏ p : Fin r × Fin k × Fin n, ((v p.1).1 p.2.1 p.2.2) ^ d p) =
          ∏ i : Fin r, mon (redTuple d i) (v i) := fun d ↦ by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Equiv.prod_comp e.symm]
      exact Finset.prod_congr rfl fun t _ ↦ pow_eq_pow_redExp hq _ _
    simp_rw [hmon_prod]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hfiber_slice : ∀ p ∈ Idx, HasSliceRankLeK (T_fiber p) 1 := by
    rintro ⟨i₀, μ₀⟩ _
    rw [hasSliceRankLeK_one_iff, isSlice_iff]
    refine ⟨i₀, fun u ↦ mon μ₀ u, fun w ↦ ∑ d ∈ P.support.filter (fun d ↦ tag d = (i₀, μ₀)),
      P.coeff d * ∏ x ∈ (Finset.univ.erase i₀).attach,
        mon (redTuple d x.1) (w ⟨x.1, Finset.ne_of_mem_erase x.2⟩), fun v ↦ ?_⟩
    simp only [T_fiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have htag : tag d = (i₀, μ₀) := (Finset.mem_filter.mp hd).2
    have hμ : redTuple d i₀ = μ₀ := by
      have h1 : chooseCoord d = i₀ := congrArg Prod.fst htag
      have h2 : redTuple d (chooseCoord d) = μ₀ := congrArg Prod.snd htag
      rwa [h1] at h2
    have hprod : (∏ i : Fin r, mon (redTuple d i) (v i)) =
        mon μ₀ (v i₀) * ∏ x ∈ (Finset.univ.erase i₀).attach, mon (redTuple d x.1) (v x.1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ mon (redTuple d i) (v i))
        (Finset.mem_univ i₀), hμ, ← Finset.prod_attach]
    rw [hprod]; ring
  have hcard_Idx : (∑ _p ∈ Idx, 1) = r * lowDegreeMonomialCount q (k * n) (D / r) := by
    simp [Idx, Mlow, degSum, lowDegreeMonomialCount_def]
  rw [hT_eq, ← hcard_Idx]
  exact HasSliceRankLeK.sum Idx hfiber_slice

/-- Natural-number slice-rank bound for evaluating a bounded-degree multivariate polynomial over a
finite field `F` on `r`-tuples from `A ⊆ (Fin n → F)^k` (`1 ≤ r`). -/
theorem sliceRank_eval_mvPolynomial_le {F : Type*} [Field F] [Fintype F]
    {r k n D : ℕ} (hr : 1 ≤ r) (A : Finset (Fin k → Fin n → F))
    (P : MvPolynomial (Fin r × Fin k × Fin n) F) (hdeg : P.totalDegree ≤ D) :
    sliceRank
      (fun v : Fin r → {x : Fin k → Fin n → F // x ∈ A} ↦
        MvPolynomial.eval (fun p : Fin r × Fin k × Fin n ↦ (v p.1).1 p.2.1 p.2.2) P) ≤
      r * lowDegreeMonomialCount (Fintype.card F) (k * n) (D / r) :=
  (sliceRank_le_iff hr).mpr (hasSliceRankLeK_eval_mvPolynomial hr A P hdeg)

end PolynomialSliceRankBound

end Papers.arxiv_2208_14266
