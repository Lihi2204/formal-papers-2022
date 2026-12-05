module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anna A. Taranenko, "Multidimensional threshold matrices and extremal matrices of order 2",
arXiv:2210.12405 (v1), https://arxiv.org/abs/2210.12405. Original paper copyright (c) 2022 Anna A.
Taranenko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original author is implied.
See README.md. -/

public import Papers.arxiv_2210_12405.ExtremalMatrix
public import PaperLib.Combinatorics.BooleanFunction.LinearThreshold
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane Profiles, Order-2 Self-Dual Threshold Equivalence, and 9-Variable Counterexamples

This module formalizes the opening of Section 2 and all of Section 2.1 of Anna A. Taranenko,
*Multidimensional threshold matrices and extremal matrices of order $2$* (`arXiv:2210.12405v1`):

1. **Hyperplane rates, directional and flat profiles, and profile uniqueness**: hyperplane rate
   `hyperplaneRate`, directional profile `directionalProfile`, flat multiset profile
   `flatProfile`, invariance under `IsMultiMatrixEquiv`, multidimensional Chow
   uniqueness `eq_of_isThresholdMultiMatrix_of_hyperplaneRate_eq`, unconditional directional
   profile separation `directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv`,
   order-$2$ reconstruction `directionalProfile_eq_of_flatProfile_eq_order_two` yielding
   `flatProfile_ne_of_isThresholdMultiMatrix_order_two_of_not_equiv`, and the $4 \times 4$
   flat-profile counterexample `counterexample_flatProfile_dim_two_order_four`.
2. **Order-$2$ Boolean function bridge and characterization of extremal matrices of order $2$**:
   coordinate equivalence `finTwoEquivBool`, Boolean table equivalence
   `boolFunOfOrderTwo`, Chow bridges `card_multiSupport_eq_chowTotal` and
   `hyperplaneRate_one_eq_chowCoordWeight`, signed-permutation and threshold transfers
   `isMultiMatrixEquiv_order_two_iff_isSignedPermEquiv` and
   `isThresholdMultiMatrix_order_two_iff_isLinearThreshold`, and the unconditional
   characterization `isExtremalMultiMatrix_order_two_iff` across all $d \in \mathbb{N}$.
3. **All $12$ Muroga–Tsuboi–Baugh $9$-variable counterexamples**: convexity of optimal hyperplane
   covers `IsOptimalHyperplaneCover.convex_combo`, essential-weight cover table
   `essentialCover9`, adjacent-swap verification engine
   `same_matrix_and_both_optimal_of_adjacent_swap`, instantiation of all $12$ examples
   `murogaMatrix` (`Fin 12`), and refutation of `UniqueOptimalCoverConjecture`
   (`not_uniqueOptimalCoverConjecture`) and `DeficiencyMultiplesConjecture`
   (`not_deficiencyMultiplesConjecture`).

## Main declarations

- `hyperplaneRate`, `hyperplaneRate_le_pow`,
  `sum_hyperplaneRate_eq_card_multiSupport`, `directionalProfile`,
  `flatProfile`, `flatProfile_eq_join_directionalProfile`,
  `IsMultiMatrixEquiv.directionalProfile_eq`, `IsMultiMatrixEquiv.flatProfile_eq`.
- `eq_of_isThresholdMultiMatrix_of_hyperplaneRate_eq`,
  `isMultiMatrixEquiv_of_directionalProfile_eq_of_one_le_dim`,
  `isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq`,
  `isMultiMatrixEquiv_iff_directionalProfile_eq`,
  `directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv`,
  `directionalProfile_eq_of_flatProfile_eq_order_two`,
  `flatProfile_ne_of_isThresholdMultiMatrix_order_two_of_not_equiv`,
  `flatProfileCounterexampleA`, `flatProfileCounterexampleB`,
  `counterexample_flatProfile_dim_two_order_four`.
- `finTwoEquivBool`, `boolFunOfOrderTwo`, `card_multiSupport_eq_chowTotal`,
  `hyperplaneRate_one_eq_chowCoordWeight`,
  `isMultiMatrixEquiv_order_two_iff_isSignedPermEquiv`,
  `isThresholdMultiMatrix_order_two_iff_isLinearThreshold`,
  `isExtremalMultiMatrix_order_two_iff`.
- `IsOptimalHyperplaneCover.convex_combo`, `essentialCover9`,
  `same_matrix_and_both_optimal_of_adjacent_swap`, `murogaDenom`,
  `murogaWeight`, `murogaSwapIdx`, `murogaCoverFirst`,
  `murogaCoverSecond`, `murogaMatrix`, `isExtremalMultiMatrix_murogaMatrix`,
  `deficiency_murogaMatrix`, `hasUnitFractionDeficiency_murogaMatrix`,
  `isOptimalHyperplaneCover_murogaCoverFirst`,
  `isOptimalHyperplaneCover_murogaCoverSecond`,
  `murogaCoverFirst_ne_murogaCoverSecond`, `not_hasUniqueOptimalCover_murogaMatrix`,
  `not_optimalCoversAreDeficiencyMultiples_murogaMatrix`,
  `not_uniqueOptimalCoverConjecture`, `not_deficiencyMultiplesConjecture`.

## Source correspondence

Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
`arXiv:2210.12405v1`, Section 2 (`\label{threshsec}`, lines 138–208):
- Hyperplane rates and profiles (lines 141–143): `hyperplaneRate`,
  `hyperplaneRate_le_pow`, `sum_hyperplaneRate_eq_card_multiSupport`,
  `directionalProfile`, `flatProfile`,
  `flatProfile_eq_join_directionalProfile`,
  `IsMultiMatrixEquiv.directionalProfile_eq`, `IsMultiMatrixEquiv.flatProfile_eq`.
- `\label{weightspectr}` (lines 146–157):
  `eq_of_isThresholdMultiMatrix_of_hyperplaneRate_eq`,
  `isMultiMatrixEquiv_of_directionalProfile_eq_of_one_le_dim`,
  `isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq`,
  `isMultiMatrixEquiv_iff_directionalProfile_eq`,
  `directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv`,
  `directionalProfile_eq_of_flatProfile_eq_order_two`,
  `flatProfile_ne_of_isThresholdMultiMatrix_order_two_of_not_equiv`,
  `counterexample_flatProfile_dim_two_order_four`.
- Section 2.1 Boolean function correspondence and `\label{extrselfthresh}` (lines 162–187):
  `finTwoEquivBool`, `boolFunOfOrderTwo`, `card_multiSupport_eq_chowTotal`,
  `hyperplaneRate_one_eq_chowCoordWeight`,
  `isMultiMatrixEquiv_order_two_iff_isSignedPermEquiv`,
  `isThresholdMultiMatrix_order_two_iff_isLinearThreshold`,
  `isExtremalMultiMatrix_order_two_iff`.
- $12$ Muroga–Tsuboi–Baugh $9$-variable examples refuting `\label{uniquecon}` and
  `\label{defmulti}` (lines 189–206): `IsOptimalHyperplaneCover.convex_combo`,
  `essentialCover9`, `same_matrix_and_both_optimal_of_adjacent_swap`,
  `murogaDenom`, `murogaWeight`, `murogaCoverFirst`,
  `murogaCoverSecond`, `murogaMatrix`, `isExtremalMultiMatrix_murogaMatrix`,
  `deficiency_murogaMatrix`, `not_hasUniqueOptimalCover_murogaMatrix`,
  `not_optimalCoversAreDeficiencyMultiples_murogaMatrix`,
  `not_uniqueOptimalCoverConjecture`, `not_deficiencyMultiplesConjecture`.

## Formalization Notes

In `arXiv:2210.12405v1`, Section 2 (`\label{weightspectr}`, lines 141–157), line 141 defines the
profile $R(A)$ of a $d$-dimensional $(0,1)$-matrix $A$ of order $n$ as the flat multiset of all
$dn$ hyperplane rates $r_{i,j}$, whereas line 151 of the proof simultaneously aligns parallel
hyperplanes within each direction and permutes directions (matching `directionalProfile`).
At $d = 2, n = 4$, two inequivalent $4 \times 4$ threshold matrices with directional profiles
$\{\{3, 2, 2, 1\}, \{4, 3, 1, 0\}\}$ and $\{\{3, 3, 1, 1\}, \{4, 2, 2, 0\}\}$ share the same flat
profile $\{4, 3, 3, 2, 2, 1, 1, 0\}$ (`counterexample_flatProfile_dim_two_order_four`).
Profile separation holds unconditionally across all $d, n \in \mathbb{N}$ for
`directionalProfile` (`directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv`),
and also holds for `flatProfile` across all $d \in \mathbb{N}$ at order $n = 2$
(`flatProfile_ne_of_isThresholdMultiMatrix_order_two_of_not_equiv`).
-/

@[expose] public section

namespace Papers.arxiv_2210_12405

/-! ### 1. Hyperplane rates, directional and flat profiles, and profile uniqueness -/

/-- The rate $r_{i,j}$ of the hyperplane $\Gamma_{i,j}$ in a $d$-dimensional $(0,1)$-matrix $A$ of
order $n$: the number of support entries $\alpha$ of $A$ satisfying $\alpha_i = j$. -/
def hyperplaneRate {d n : ℕ} (A : (Fin d → Fin n) → Bool) (i : Fin d) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun α : Fin d → Fin n ↦ α i = j ∧ A α = true).card

lemma hyperplaneRate_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) (i : Fin d) (j : Fin n) :
    hyperplaneRate A i j =
      (Finset.univ.filter fun α : Fin d → Fin n ↦ α i = j ∧ A α = true).card := rfl

private lemma hyperplaneRate_eq_card_filter_multiSupport {d n : ℕ} (A : (Fin d → Fin n) → Bool)
    (i : Fin d) (j : Fin n) :
    hyperplaneRate A i j = ((multiSupport A).filter fun α ↦ α i = j).card := by
  rw [hyperplaneRate_def]; congr 1; ext α; simp [and_comm]

/-- Every hyperplane rate $r_{i,j}$ in a $d$-dimensional $(0,1)$-matrix of order $n$ is at most
$n^{d - 1}$. -/
theorem hyperplaneRate_le_pow {d n : ℕ} (A : (Fin d → Fin n) → Bool) (i : Fin d) (j : Fin n) :
    hyperplaneRate A i j ≤ n ^ (d - 1) := by
  rw [hyperplaneRate_def, ← card_multiHyperplane d n i j]
  exact Finset.card_le_card fun α hα ↦ mem_multiHyperplane_iff.mpr (Finset.mem_filter.mp hα).2.1

/-- Along any direction $i$, the sum of the parallel hyperplane rates $r_{i,j}$ equals the
cardinality of `multiSupport A`. -/
theorem sum_hyperplaneRate_eq_card_multiSupport {d n : ℕ} (A : (Fin d → Fin n) → Bool)
    (i : Fin d) : ∑ j : Fin n, hyperplaneRate A i j = (multiSupport A).card := by
  simp_rw [hyperplaneRate_eq_card_filter_multiSupport]
  exact (Finset.card_eq_sum_card_fiberwise fun α _ ↦ Finset.mem_univ (α i)).symm

/-- The directional hyperplane profile of a $d$-dimensional $(0,1)$-matrix $A$ of order $n$: the
multiset over directions $i \in \mathrm{Fin}\, d$ of the multisets of parallel hyperplane rates
$(r_{i,j})_{j \in \mathrm{Fin}\, n}$. -/
def directionalProfile {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Multiset (Multiset ℕ) :=
  (Finset.univ : Finset (Fin d)).val.map fun i ↦
    (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate A i)

lemma directionalProfile_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    directionalProfile A = (Finset.univ : Finset (Fin d)).val.map fun i ↦
      (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate A i) := rfl

/-- The flat hyperplane profile $R(A)$ of a $d$-dimensional $(0,1)$-matrix $A$ of order $n$: the
multiset of all $dn$ hyperplane rates $r_{i,j}$ across all directions $i$ and indices $j$. -/
def flatProfile {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin d)).product (Finset.univ : Finset (Fin n))).val.map fun p ↦
    hyperplaneRate A p.1 p.2

lemma flatProfile_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    flatProfile A =
      ((Finset.univ : Finset (Fin d)).product (Finset.univ : Finset (Fin n))).val.map fun p ↦
        hyperplaneRate A p.1 p.2 := rfl

private lemma multiset_map_product_eq_join {α β γ : Type*} (s : Multiset α) (t : Multiset β)
    (f : α × β → γ) : (s ×ˢ t).map f = (s.map fun a ↦ t.map fun b ↦ f (a, b)).join := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

/-- The flat profile of $A$ is the multiset join of its directional profile. -/
theorem flatProfile_eq_join_directionalProfile {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    flatProfile A = (directionalProfile A).join := by
  rw [flatProfile_def, directionalProfile_def, Finset.product_eq_sprod, Finset.product_val]
  exact multiset_map_product_eq_join _ _ _

private lemma hyperplaneRate_reindexMultiMatrix {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (B : (Fin d → Fin n) → Bool) (i : Fin d) (j : Fin n) :
    hyperplaneRate (reindexMultiMatrix π σ B) i j =
      hyperplaneRate B (π.symm i) (σ (π.symm i) j) := by
  rw [hyperplaneRate_def, hyperplaneRate_def, reindexMultiMatrix_eq_comp]
  let e := reindexMultiIndexEquiv π σ
  refine Finset.card_bij (fun α _ ↦ e α) (fun α hα ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun β hβ ↦ ?_)
  · rw [Finset.mem_filter] at hα ⊢; exact ⟨Finset.mem_univ _, by simp [e, hα.2.1], hα.2.2⟩
  · rw [Finset.mem_filter] at hβ
    refine ⟨e.symm β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply β⟩
    · simpa [e, Equiv.symm_apply_eq] using hβ.2.1
    · dsimp only [Function.comp_apply]; simpa [e] using hβ.2.2

private lemma univ_val_map_perm {α β : Type*} [Fintype α] (τ : Equiv.Perm α) (f : α → β) :
    ((Finset.univ : Finset α).val.map fun a ↦ f (τ a)) = (Finset.univ : Finset α).val.map f := by
  have huniv : (Finset.univ : Finset α).map τ.toEmbedding = Finset.univ := by ext x; simp
  calc ((Finset.univ : Finset α).val.map fun a ↦ f (τ a))
      = ((Finset.univ : Finset α).map τ.toEmbedding).val.map f := (Multiset.map_map f _ _).symm
    _ = (Finset.univ : Finset α).val.map f := by rw [huniv]

/-- Equivalent multidimensional $(0,1)$-matrices have equal directional profiles. -/
theorem IsMultiMatrixEquiv.directionalProfile_eq {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : directionalProfile A = directionalProfile B := by
  rcases isMultiMatrixEquiv_iff.mp h with ⟨π, σ, rfl⟩
  rw [directionalProfile_def, directionalProfile_def]
  have hinner : ∀ i : Fin d,
      (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate (reindexMultiMatrix π σ B) i) =
        (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate B (π.symm i)) := fun i ↦ by
    simp_rw [hyperplaneRate_reindexMultiMatrix]
    exact univ_val_map_perm (σ (π.symm i)) (hyperplaneRate B (π.symm i))
  calc ((Finset.univ : Finset (Fin d)).val.map fun i ↦
        (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate (reindexMultiMatrix π σ B) i))
      = (Finset.univ : Finset (Fin d)).val.map fun i ↦
          (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate B (π.symm i)) := by
        congr 1; funext i; exact hinner i
    _ = (Finset.univ : Finset (Fin d)).val.map fun i ↦
          (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate B i) :=
        univ_val_map_perm π.symm fun k ↦
          (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate B k)

/-- Equivalent multidimensional $(0,1)$-matrices have equal flat profiles. -/
theorem IsMultiMatrixEquiv.flatProfile_eq {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : flatProfile A = flatProfile B := by
  rw [flatProfile_eq_join_directionalProfile, flatProfile_eq_join_directionalProfile,
    h.directionalProfile_eq]

private lemma exists_bij_of_val_map_eq {α β : Type*} {s t : Finset α}
    {f g : α → β} (h : s.val.map f = t.val.map g) :
    ∃ e : {x // x ∈ s} ≃ {y // y ∈ t}, ∀ x : {x // x ∈ s}, f x.1 = g (e x).1 := by
  classical
  induction s using Finset.induction generalizing t with
  | empty =>
    rw [Finset.empty_val, Multiset.map_zero] at h
    rcases Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp h.symm) with rfl
    exact ⟨Equiv.refl _, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    obtain ⟨b, hb_val, hgb⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self (f a) _)
    have hb : b ∈ t := hb_val
    rw [← Multiset.cons_erase hb_val, ← Finset.erase_val, Multiset.map_cons, hgb] at h
    obtain ⟨e', he'⟩ := ih ((Multiset.cons_inj_right (f a)).mp h)
    refine ⟨{
      toFun := fun x ↦ if hx : x.1 = a then ⟨b, hb⟩ else
        let y := e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        ⟨y.1, Finset.mem_of_mem_erase y.2⟩
      invFun := fun y ↦ if hy : y.1 = b then ⟨a, Finset.mem_insert_self a s⟩ else
        let x := e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩
        ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      left_inv := fun x ↦ by
        dsimp only; split_ifs with hx h1 h2
        · exact Subtype.ext hx.symm
        · exact absurd rfl h1
        · exact False.elim ((Finset.mem_erase.mp (e' _).2).1 h2)
        · refine Subtype.ext ?_
          exact congrArg (Subtype.val : {z // z ∈ s} → α)
            (e'.symm_apply_apply ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
      right_inv := fun y ↦ by
        dsimp only; split_ifs with hy h1 h2
        · exact Subtype.ext hy.symm
        · exact absurd rfl h1
        · exact False.elim (ha (h2 ▸ (e'.symm _).2))
        · refine Subtype.ext ?_
          exact congrArg (Subtype.val : {z // z ∈ t.erase b} → α)
            (e'.apply_symm_apply ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩)
    }, fun x ↦ by
      dsimp only [Equiv.coe_fn_mk]; split_ifs with hx
      · rw [hx, hgb]
      · exact he' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩⟩

private lemma exists_perm_of_univ_val_map_eq {α β : Type*} [Fintype α] {f g : α → β}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset α).val.map g) :
    ∃ σ : Equiv.Perm α, ∀ a, f a = g (σ a) := by
  obtain ⟨e, he⟩ := exists_bij_of_val_map_eq h
  let u : α ≃ {x // x ∈ (Finset.univ : Finset α)} :=
    ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨u.trans (e.trans u.symm), fun a ↦ he ⟨a, Finset.mem_univ a⟩⟩

/-- **Multidimensional Chow uniqueness**: in positive dimension $d \ge 1$, a threshold matrix $A$
is uniquely determined among all $(0,1)$-matrices $B$ of the same dimension and order by its
labelled hyperplane rates. -/
theorem eq_of_isThresholdMultiMatrix_of_hyperplaneRate_eq {d n : ℕ} (hd : 1 ≤ d)
    {A B : (Fin d → Fin n) → Bool} (hA : IsThresholdMultiMatrix A)
    (hrate : ∀ i j, hyperplaneRate A i j = hyperplaneRate B i j) : A = B := by
  obtain ⟨Λ, _, hAΛ⟩ := isThresholdMultiMatrix_iff.mp hA
  let i₀ : Fin d := ⟨0, by omega⟩
  have hcard : (multiSupport A).card = (multiSupport B).card := by
    rw [← sum_hyperplaneRate_eq_card_multiSupport A i₀,
      ← sum_hyperplaneRate_eq_card_multiSupport B i₀]
    exact Finset.sum_congr rfl fun j _ ↦ hrate i₀ j
  let ind : ((Fin d → Fin n) → Bool) → (Fin d → Fin n) → ℝ := fun C α ↦ if C α then 1 else 0
  have hind_card : ∀ C : (Fin d → Fin n) → Bool, ∑ α, ind C α = ((multiSupport C).card : ℝ) :=
    fun C ↦ by rw [multiSupport_def]; simp [ind]
  have hind_rate : ∀ (C : (Fin d → Fin n) → Bool) (i : Fin d),
      ∑ α, ind C α * Λ i (α i) = ∑ j : Fin n, (hyperplaneRate C i j : ℝ) * Λ i j := fun C i ↦ by
    rw [← sum_multiHyperplane i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ α ∈ multiHyperplane d n i j, ind C α * Λ i (α i) =
        (∑ α ∈ multiHyperplane d n i j, ind C α) * Λ i j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α hα ↦ by rw [mem_multiHyperplane_iff.mp hα]
    rw [h1]; congr 1; rw [hyperplaneRate_def]
    have hflt : (Finset.univ.filter fun α : Fin d → Fin n ↦ α i = j ∧ C α = true) =
        (multiHyperplane d n i j).filter fun α ↦ C α = true := by ext α; simp
    rw [hflt]; simp [ind]
  let φ : (Fin d → Fin n) → ℝ := fun α ↦ coverEntryWeight Λ α - 1
  have hexpand : ∀ C : (Fin d → Fin n) → Bool, ∑ α, ind C α * φ α =
      (∑ i : Fin d, ∑ j : Fin n, (hyperplaneRate C i j : ℝ) * Λ i j) -
        ((multiSupport C).card : ℝ) := fun C ↦ by
    simp only [φ, coverEntryWeight_def, mul_sub, mul_one, Finset.sum_sub_distrib, hind_card]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ hind_rate C i
  have hsum_zero : ∑ α, (ind A α - ind B α) * φ α = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hexpand, hrate, hcard, sub_self]
  have hφ_neg : ∀ α, A α = false → φ α < 0 := fun α hα ↦ by
    rw [hAΛ, multiMatrixOfWeights_apply_eq_false_iff] at hα; exact sub_neg.mpr hα
  have hφ_nonneg : ∀ α, A α = true → 0 ≤ φ α := fun α hα ↦ by
    rw [hAΛ, multiMatrixOfWeights_apply_eq_true_iff] at hα; exact sub_nonneg.mpr hα
  have hterm_nonneg : ∀ α, 0 ≤ (ind A α - ind B α) * φ α := fun α ↦ by
    dsimp only [ind]; cases hAα : A α <;> cases hBα : B α
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul, neg_nonneg]
      exact (hφ_neg α hAα).le
    · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, one_mul]; exact hφ_nonneg α hAα
    · simp
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ hterm_nonneg α).mp hsum_zero
  have hsub : multiSupport B ⊆ multiSupport A := fun α hα ↦ by
    rw [mem_multiSupport_iff] at hα ⊢
    cases hAα : A α
    · have hz := hall_zero α (Finset.mem_univ α); dsimp only [ind] at hz
      simp only [hAα, hα, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul,
        neg_eq_zero] at hz
      exact False.elim ((hφ_neg α hAα).ne hz)
    · rfl
  have heq_supp : multiSupport B = multiSupport A := Finset.eq_of_subset_of_card_le hsub hcard.le
  ext α; have hmem := Finset.ext_iff.mp heq_supp α
  rw [mem_multiSupport_iff, mem_multiSupport_iff] at hmem; exact Bool.eq_iff_iff.mpr hmem.symm

private lemma eq_false_of_isThresholdMultiMatrix_zero {n : ℕ} {A : (Fin 0 → Fin n) → Bool}
    (hA : IsThresholdMultiMatrix A) (α : Fin 0 → Fin n) : A α = false := by
  obtain ⟨Λ, _, rfl⟩ := isThresholdMultiMatrix_iff.mp hA
  rw [multiMatrixOfWeights_apply_eq_false_iff, coverEntryWeight_def]; simp

/-- In positive dimension $d \ge 1$, if $A$ is a threshold matrix and $B$ is any $(0,1)$-matrix with
`directionalProfile A = directionalProfile B`, then $A$ and $B$ are equivalent. -/
theorem isMultiMatrixEquiv_of_directionalProfile_eq_of_one_le_dim
    {d n : ℕ} (hd : 1 ≤ d) {A B : (Fin d → Fin n) → Bool} (hA : IsThresholdMultiMatrix A)
    (hprof : directionalProfile A = directionalProfile B) : IsMultiMatrixEquiv A B := by
  rw [directionalProfile_def, directionalProfile_def] at hprof
  obtain ⟨π', hπ'⟩ := exists_perm_of_univ_val_map_eq hprof
  choose σ' hσ' using fun i ↦ exists_perm_of_univ_val_map_eq (hπ' i)
  refine isMultiMatrixEquiv_iff.mpr ⟨π'.symm, fun k ↦ σ' (π'.symm k), ?_⟩
  refine eq_of_isThresholdMultiMatrix_of_hyperplaneRate_eq hd hA fun i j ↦ ?_
  rw [hyperplaneRate_reindexMultiMatrix]; simpa using hσ' i j

/-- Two threshold matrices $A$ and $B$ of any dimension $d$ and order $n$ with equal directional
profiles are equivalent. -/
theorem isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq {d n : ℕ}
    {A B : (Fin d → Fin n) → Bool} (hA : IsThresholdMultiMatrix A)
    (hB : IsThresholdMultiMatrix B) (hprof : directionalProfile A = directionalProfile B) :
    IsMultiMatrixEquiv A B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hAB : A = B := funext fun α ↦
      (eq_false_of_isThresholdMultiMatrix_zero hA α).trans
        (eq_false_of_isThresholdMultiMatrix_zero hB α).symm
    exact hAB ▸ IsMultiMatrixEquiv.refl A
  · exact isMultiMatrixEquiv_of_directionalProfile_eq_of_one_le_dim hd hA hprof

/-- Two threshold matrices $A$ and $B$ are equivalent if and only if their directional profiles
coincide. -/
theorem isMultiMatrixEquiv_iff_directionalProfile_eq {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (hA : IsThresholdMultiMatrix A) (hB : IsThresholdMultiMatrix B) :
    IsMultiMatrixEquiv A B ↔ directionalProfile A = directionalProfile B :=
  ⟨IsMultiMatrixEquiv.directionalProfile_eq,
    isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq hA hB⟩

/-- Inequivalent $d$-dimensional threshold matrices of order $n$ have distinct directional
profiles. -/
theorem directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv {d n : ℕ}
    {A B : (Fin d → Fin n) → Bool} (hA : IsThresholdMultiMatrix A)
    (hB : IsThresholdMultiMatrix B) (hne : ¬ IsMultiMatrixEquiv A B) :
    directionalProfile A ≠ directionalProfile B :=
  fun hprof ↦
    hne (isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq hA hB hprof)

private lemma eq_of_complement_pairs_join_eq {S : ℕ} {P Q : Multiset (Multiset ℕ)}
    (hP : ∀ p ∈ P, ∃ a b, a + b = S ∧ p = {a, b})
    (hQ : ∀ q ∈ Q, ∃ a b, a + b = S ∧ q = {a, b}) (hjoin : P.join = Q.join) : P = Q := by
  induction P using Multiset.induction generalizing Q with
  | empty =>
    rw [Multiset.join_zero] at hjoin; symm; by_contra hQ0
    obtain ⟨q, hqQ⟩ := Multiset.exists_mem_of_ne_zero hQ0
    obtain ⟨c, d, _, rfl⟩ := hQ q hqQ
    have hmem : c ∈ Q.join := Multiset.mem_join.mpr ⟨{c, d}, hqQ, by simp⟩
    rw [← hjoin] at hmem; exact Multiset.notMem_zero c hmem
  | cons p P' ih =>
    obtain ⟨a, b, hab, rfl⟩ := hP p (Multiset.mem_cons_self p P')
    have ha_mem : a ∈ Q.join := by
      rw [← hjoin, Multiset.join_cons]; exact Multiset.mem_add.mpr (.inl (by simp))
    obtain ⟨q, hqQ, haq⟩ := Multiset.mem_join.mp ha_mem
    obtain ⟨c, d, hcd, rfl⟩ := hQ q hqQ
    have hpq : ({a, b} : Multiset ℕ) = {c, d} := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at haq
      rcases haq with rfl | rfl
      · congr 1; exact congrArg (· ::ₘ 0) (by omega)
      · rw [show b = c by omega, Multiset.pair_comm]
    rw [← hpq] at hqQ
    have hQ_cons := (Multiset.cons_erase hqQ).symm
    rw [hQ_cons, Multiset.join_cons, Multiset.join_cons] at hjoin
    rw [hQ_cons, ih (fun x hx ↦ hP x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hQ x (Multiset.mem_of_mem_erase hx)) (add_left_cancel hjoin)]

private lemma univ_fin_two_val : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide

private lemma flatProfile_sum_eq {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    (flatProfile A).sum = d * (multiSupport A).card := by
  rw [flatProfile_eq_join_directionalProfile, Multiset.sum_join, directionalProfile_def,
    Multiset.map_map]
  have hmap : ((Finset.univ : Finset (Fin d)).val.map
      (Multiset.sum ∘ fun i ↦ (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate A i))) =
      (Finset.univ : Finset (Fin d)).val.map fun _ ↦ (multiSupport A).card := by
    congr 1; funext i; exact sum_hyperplaneRate_eq_card_multiSupport A i
  rw [hmap]; simp

/-- At order $n = 2$ in every dimension $d \in \mathbb{N}$, equal flat profiles force equal
directional profiles (even without assuming thresholdness). -/
theorem directionalProfile_eq_of_flatProfile_eq_order_two {d : ℕ}
    {A B : (Fin d → Fin 2) → Bool} (hflat : flatProfile A = flatProfile B) :
    directionalProfile A = directionalProfile B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [directionalProfile_def]
  · have hsum := congrArg Multiset.sum hflat
    rw [flatProfile_sum_eq, flatProfile_sum_eq] at hsum
    have hcard : (multiSupport A).card = (multiSupport B).card := Nat.eq_of_mul_eq_mul_left hd hsum
    refine eq_of_complement_pairs_join_eq (S := (multiSupport A).card) ?_ ?_ ?_
    · intro p hp; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
      exact ⟨hyperplaneRate A i 0, hyperplaneRate A i 1,
        by simpa [Fin.sum_univ_two] using sum_hyperplaneRate_eq_card_multiSupport A i,
        by simp [univ_fin_two_val]⟩
    · intro q hq; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hq
      exact ⟨hyperplaneRate B i 0, hyperplaneRate B i 1,
        by rw [hcard]; simpa [Fin.sum_univ_two] using sum_hyperplaneRate_eq_card_multiSupport B i,
        by simp [univ_fin_two_val]⟩
    · rwa [← flatProfile_eq_join_directionalProfile, ← flatProfile_eq_join_directionalProfile]

/-- At order $n = 2$ in every dimension $d \in \mathbb{N}$, inequivalent threshold matrices have
distinct flat profiles. -/
theorem flatProfile_ne_of_isThresholdMultiMatrix_order_two_of_not_equiv {d : ℕ}
    {A B : (Fin d → Fin 2) → Bool} (hA : IsThresholdMultiMatrix A)
    (hB : IsThresholdMultiMatrix B) (hne : ¬ IsMultiMatrixEquiv A B) :
    flatProfile A ≠ flatProfile B :=
  fun hflat ↦ directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv hA hB hne
    (directionalProfile_eq_of_flatProfile_eq_order_two hflat)

/-- First $4 \times 4$ threshold matrix in the flat-profile counterexample at $d = 2, n = 4$, with
row rates $(3, 2, 2, 1)$ and column rates $(4, 3, 1, 0)$. -/
def flatProfileCounterexampleA (α : Fin 2 → Fin 4) : Bool :=
  decide (5 ≤ (![3, 2, 2, 1] : Fin 4 → ℕ) (α 0) + (![4, 3, 2, 0] : Fin 4 → ℕ) (α 1))

lemma flatProfileCounterexampleA_def (α : Fin 2 → Fin 4) :
    flatProfileCounterexampleA α =
      decide (5 ≤ (![3, 2, 2, 1] : Fin 4 → ℕ) (α 0) + (![4, 3, 2, 0] : Fin 4 → ℕ) (α 1)) := rfl

/-- Second $4 \times 4$ threshold matrix in the flat-profile counterexample at $d = 2, n = 4$, with
row rates $(3, 3, 1, 1)$ and column rates $(4, 2, 2, 0)$. -/
def flatProfileCounterexampleB (α : Fin 2 → Fin 4) : Bool :=
  decide (5 ≤ (![3, 3, 1, 1] : Fin 4 → ℕ) (α 0) + (![4, 2, 2, 0] : Fin 4 → ℕ) (α 1))

lemma flatProfileCounterexampleB_def (α : Fin 2 → Fin 4) :
    flatProfileCounterexampleB α =
      decide (5 ≤ (![3, 3, 1, 1] : Fin 4 → ℕ) (α 0) + (![4, 2, 2, 0] : Fin 4 → ℕ) (α 1)) := rfl

/-- **Counterexample to flat-profile uniqueness at $d = 2, n = 4$**: `flatProfileCounterexampleA`
and `flatProfileCounterexampleB` are inequivalent $4 \times 4$ threshold matrices whose flat
multiset profiles both equal $\{4, 3, 3, 2, 2, 1, 1, 0\}$. -/
theorem counterexample_flatProfile_dim_two_order_four :
    IsThresholdMultiMatrix flatProfileCounterexampleA ∧
      IsThresholdMultiMatrix flatProfileCounterexampleB ∧
      ¬ IsMultiMatrixEquiv flatProfileCounterexampleA flatProfileCounterexampleB ∧
      flatProfile flatProfileCounterexampleA = flatProfile flatProfileCounterexampleB := by
  have hA : IsThresholdMultiMatrix flatProfileCounterexampleA := by
    refine isThresholdMultiMatrix_iff.mpr ⟨fun i j ↦ ((if i = 0 then (![3, 2, 2, 1] : Fin 4 → ℕ) j
      else (![4, 3, 2, 0] : Fin 4 → ℕ) j : ℕ) : ℝ) / 5, fun i j ↦ by positivity, ?_⟩
    ext α; rw [Bool.eq_iff_iff, multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def,
      Fin.sum_univ_two, flatProfileCounterexampleA_def, decide_eq_true_iff]
    simp only [Fin.isValue, ↓reduceIte, ← add_div]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5), one_mul]; exact_mod_cast Iff.rfl
  have hB : IsThresholdMultiMatrix flatProfileCounterexampleB := by
    refine isThresholdMultiMatrix_iff.mpr ⟨fun i j ↦ ((if i = 0 then (![3, 3, 1, 1] : Fin 4 → ℕ) j
      else (![4, 2, 2, 0] : Fin 4 → ℕ) j : ℕ) : ℝ) / 5, fun i j ↦ by positivity, ?_⟩
    ext α; rw [Bool.eq_iff_iff, multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def,
      Fin.sum_univ_two, flatProfileCounterexampleB_def, decide_eq_true_iff]
    simp only [Fin.isValue, ↓reduceIte, ← add_div]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5), one_mul]; exact_mod_cast Iff.rfl
  have hdir_ne : directionalProfile flatProfileCounterexampleA ≠
      directionalProfile flatProfileCounterexampleB := by decide
  exact ⟨hA, hB, fun heq ↦ hdir_ne heq.directionalProfile_eq, by decide⟩

/-! ### 2. Order-2 Boolean function bridge and characterization of extremal matrices -/

/-- Canonical coordinate equivalence $\mathrm{Fin}\, 2 \simeq \mathrm{Bool}$ sending
$0 \mapsto \mathrm{false}$ and $1 \mapsto \mathrm{true}$. -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun j := j == 1
  invFun b := if b then 1 else 0
  left_inv j := by fin_cases j <;> rfl
  right_inv b := by cases b <;> rfl

lemma finTwoEquivBool_def :
    finTwoEquivBool = ⟨fun j ↦ j == 1, fun b ↦ if b then 1 else 0,
      fun j ↦ by fin_cases j <;> rfl, fun b ↦ by cases b <;> rfl⟩ := rfl

@[simp, grind =] lemma finTwoEquivBool_apply (j : Fin 2) : finTwoEquivBool j = (j == 1) := rfl

@[simp, grind =] lemma finTwoEquivBool_symm_apply (b : Bool) :
    finTwoEquivBool.symm b = if b then 1 else 0 := rfl

/-- Equivalence identifying $d$-dimensional $(0,1)$-matrices of order $2$ with $d$-variable Boolean
functions $(\mathrm{Fin}\, d \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
def boolFunOfOrderTwo (d : ℕ) : ((Fin d → Fin 2) → Bool) ≃ ((Fin d → Bool) → Bool) where
  toFun A x := A (fun i ↦ if x i then 1 else 0)
  invFun f α := f (fun i ↦ finTwoEquivBool (α i))
  left_inv A := funext fun α ↦ congrArg A (funext fun i ↦ finTwoEquivBool.left_inv (α i))
  right_inv f := funext fun x ↦ congrArg f (funext fun i ↦ finTwoEquivBool.right_inv (x i))

lemma boolFunOfOrderTwo_def (d : ℕ) :
    boolFunOfOrderTwo d =
      ⟨fun A x ↦ A (fun i ↦ if x i then 1 else 0),
        fun f α ↦ f (fun i ↦ finTwoEquivBool (α i)),
        fun A ↦ funext fun α ↦ congrArg A (funext fun i ↦ finTwoEquivBool.left_inv (α i)),
        fun f ↦ funext fun x ↦ congrArg f (funext fun i ↦ finTwoEquivBool.right_inv (x i))⟩ := rfl

@[simp, grind =] lemma boolFunOfOrderTwo_apply (d : ℕ) (A : (Fin d → Fin 2) → Bool)
    (x : Fin d → Bool) : boolFunOfOrderTwo d A x = A (fun i ↦ if x i then 1 else 0) := rfl

@[simp, grind =] lemma boolFunOfOrderTwo_symm_apply (d : ℕ) (f : (Fin d → Bool) → Bool)
    (α : Fin d → Fin 2) :
    (boolFunOfOrderTwo d).symm f α = f (fun i ↦ finTwoEquivBool (α i)) := rfl

/-- The support size of an order-$2$ matrix $A$ equals the total Chow parameter of its associated
Boolean function. -/
theorem card_multiSupport_eq_chowTotal {d : ℕ} (A : (Fin d → Fin 2) → Bool) :
    (multiSupport A).card = BooleanFunction.chowTotal (boolFunOfOrderTwo d A) := by
  rw [multiSupport_def, BooleanFunction.chowTotal_def]
  refine Finset.card_bij (fun α _ i ↦ finTwoEquivBool (α i)) (fun α hα ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun i ↦ finTwoEquivBool.injective (congrFun h i)) (fun x hx ↦ ?_)
  · rw [Finset.mem_filter] at hα ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    rw [boolFunOfOrderTwo_apply, show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α
      from funext fun i ↦ finTwoEquivBool.left_inv (α i)]
    exact hα.2
  · rw [Finset.mem_filter] at hx; rw [boolFunOfOrderTwo_apply] at hx
    exact ⟨fun i ↦ if x i then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩,
      funext fun i ↦ finTwoEquivBool.right_inv (x i)⟩

/-- In an order-$2$ matrix $A$, the hyperplane rate $r_{i, 1}$ equals the $i$-th coordinate Chow
parameter of `boolFunOfOrderTwo d A`. -/
theorem hyperplaneRate_one_eq_chowCoordWeight {d : ℕ} (A : (Fin d → Fin 2) → Bool) (i : Fin d) :
    hyperplaneRate A i 1 = BooleanFunction.chowCoordWeight (boolFunOfOrderTwo d A) i := by
  rw [hyperplaneRate_def, BooleanFunction.chowCoordWeight_def]
  refine Finset.card_bij (fun α _ k ↦ finTwoEquivBool (α k)) (fun α hα ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun k ↦ finTwoEquivBool.injective (congrFun h k)) (fun x hx ↦ ?_)
  · rw [Finset.mem_filter] at hα ⊢
    refine ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr ⟨?_, by simp [hα.2.1]⟩⟩
    rw [boolFunOfOrderTwo_apply, show (fun k ↦ if finTwoEquivBool (α k) then (1 : Fin 2) else 0) = α
      from funext fun k ↦ finTwoEquivBool.left_inv (α k)]
    exact hα.2.2
  · rw [Finset.mem_filter] at hx; obtain ⟨hxA, hxi⟩ := Bool.and_eq_true_iff.mp hx.2
    rw [boolFunOfOrderTwo_apply] at hxA
    exact ⟨fun k ↦ if x k then 1 else 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxi], hxA⟩,
      funext fun k ↦ finTwoEquivBool.right_inv (x k)⟩

private lemma perm_fin_two_apply_ite (τ : Equiv.Perm (Fin 2)) (b : Bool) :
    τ (if b then 1 else 0) = if xor b (finTwoEquivBool (τ 0)) then 1 else 0 := by
  have hne : τ 1 ≠ τ 0 := fun h ↦ absurd (τ.injective h) (by decide)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor]
  · generalize h0 : τ 0 = a; fin_cases a <;> simp
  · generalize h0 : τ 0 = a, h1 : τ 1 = c at hne ⊢; fin_cases a <;> fin_cases c <;> simp_all

/-- Matrix equivalence of order-$2$ multidimensional matrices coincides with signed-permutation
equivalence of their associated Boolean functions. -/
theorem isMultiMatrixEquiv_order_two_iff_isSignedPermEquiv {d : ℕ}
    {A B : (Fin d → Fin 2) → Bool} :
    IsMultiMatrixEquiv A B ↔
      BooleanFunction.IsSignedPermEquiv (boolFunOfOrderTwo d A) (boolFunOfOrderTwo d B) := by
  rw [isMultiMatrixEquiv_iff, BooleanFunction.isSignedPermEquiv_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨π, σ, rfl⟩; refine ⟨π, fun i ↦ finTwoEquivBool (σ i 0), fun x ↦ ?_⟩
    simp only [boolFunOfOrderTwo_apply, reindexMultiMatrix_apply]
    congr 1; funext i; exact perm_fin_two_apply_ite (σ i) (x (π i))
  · rintro ⟨π, flip, hfg⟩
    let σ : Fin d → Equiv.Perm (Fin 2) :=
      fun i ↦ if flip i then Equiv.swap 0 1 else Equiv.refl (Fin 2)
    refine ⟨π, σ, funext fun α ↦ ?_⟩
    have hx := hfg (fun k ↦ finTwoEquivBool (α k))
    simp only [boolFunOfOrderTwo_apply, reindexMultiMatrix_apply] at hx ⊢
    rw [show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α from
      funext fun i ↦ finTwoEquivBool.left_inv (α i)] at hx
    refine hx.trans (congrArg B (funext fun i ↦ ?_))
    dsimp only [σ]; generalize α (π i) = j, flip i = fl; fin_cases j <;> cases fl <;> rfl

/-- In positive dimension $d \ge 1$, a $d$-dimensional $(0,1)$-matrix $A$ of order $2$ is a
threshold matrix if and only if `boolFunOfOrderTwo d A` is a linear threshold Boolean function. -/
theorem isThresholdMultiMatrix_order_two_iff_isLinearThreshold {d : ℕ} (hd : 1 ≤ d)
    {A : (Fin d → Fin 2) → Bool} :
    IsThresholdMultiMatrix A ↔ BooleanFunction.IsLinearThreshold (boolFunOfOrderTwo d A) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Λ, _, hAΛ⟩
    refine BooleanFunction.isLinearThreshold_iff.mpr
      ⟨fun i ↦ Λ i 1 - Λ i 0, 1 - ∑ i : Fin d, Λ i 0, fun x ↦ ?_⟩
    rw [boolFunOfOrderTwo_apply, hAΛ, multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def]
    have hsum : (∑ i : Fin d, Λ i (if x i then 1 else 0)) =
        (∑ i : Fin d, Λ i 0) + ∑ i : Fin d, (Λ i 1 - Λ i 0) * (if x i then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases x i <;> simp
    rw [hsum]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · intro hlt; obtain ⟨μ, T, hμT⟩ := BooleanFunction.isLinearThreshold_iff.mp hlt
    rw [isThresholdMultiMatrix_iff_exists_separating_table]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    let c : ℝ := (1 - T) / (d : ℝ)
    let L : Fin d → Fin 2 → ℝ := fun i j ↦ if j = 1 then c + μ i else c
    refine ⟨L, fun α ↦ ?_⟩; simp only [sum_mul_indexTable]; dsimp only [L]
    have hα := hμT (fun i ↦ finTwoEquivBool (α i))
    rw [boolFunOfOrderTwo_apply, show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α
      from funext fun i ↦ finTwoEquivBool.left_inv (α i)] at hα
    have hsum : (∑ i : Fin d, if α i = 1 then c + μ i else c) =
        (1 - T) + ∑ i : Fin d, μ i * (if finTwoEquivBool (α i) then (1 : ℝ) else 0) := by
      have hterm : ∀ i : Fin d, (if α i = 1 then c + μ i else c) =
          c + μ i * (if finTwoEquivBool (α i) then (1 : ℝ) else 0) := fun i ↦ by
        generalize α i = j; fin_cases j <;> simp
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1; simp [c, mul_div_cancel₀ _ hd_pos.ne']
    rw [hα, hsum]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private def orderTwoAntipode {d : ℕ} (α : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i ↦ if α i = 0 then 1 else 0

private lemma orderTwoAntipode_ne {d : ℕ} (hd : 1 ≤ d) (α : Fin d → Fin 2) :
    orderTwoAntipode α ≠ α := fun h ↦ by
  have h0 := congrFun h ⟨0, by omega⟩; dsimp only [orderTwoAntipode] at h0
  generalize α ⟨0, by omega⟩ = j at h0; fin_cases j <;> simp at h0

private lemma boolFunOfOrderTwo_boolAntipode {d : ℕ} (A : (Fin d → Fin 2) → Bool)
    (x : Fin d → Bool) :
    boolFunOfOrderTwo d A (BooleanFunction.boolAntipode x) =
      A (orderTwoAntipode (fun i ↦ if x i then 1 else 0)) := by
  rw [boolFunOfOrderTwo_apply]; congr 1; funext i; rw [BooleanFunction.boolAntipode_apply]
  change (if !x i then (1 : Fin 2) else 0) = if (if x i then (1 : Fin 2) else 0) = 0 then 1 else 0
  cases hxi : x i <;> simp

private lemma isSelfDualBool_boolFunOfOrderTwo_iff {d : ℕ} {A : (Fin d → Fin 2) → Bool} :
    BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo d A) ↔
      ∀ α : Fin d → Fin 2, A (orderTwoAntipode α) = !A α := by
  rw [BooleanFunction.isSelfDualBool_iff]
  refine ⟨fun h α ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (fun i ↦ finTwoEquivBool (α i))
    rw [boolFunOfOrderTwo_boolAntipode, boolFunOfOrderTwo_apply,
      show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α from
        funext fun i ↦ finTwoEquivBool.left_inv (α i)] at hx
    exact hx
  · rw [boolFunOfOrderTwo_boolAntipode, boolFunOfOrderTwo_apply]; exact h _

private lemma sum_multiHyperplane_pairDiag {d : ℕ} (hd : 1 ≤ d) (α : Fin d → Fin 2)
    (i : Fin d) (j : Fin 2) :
    (∑ γ ∈ multiHyperplane d 2 i j,
      if γ = α ∨ γ = orderTwoAntipode α then (1 : ℝ) else 0) = 1 := by
  have hne : orderTwoAntipode α ≠ α := orderTwoAntipode_ne hd α
  by_cases hα : α i = j
  · rw [Finset.sum_eq_single α]
    · simp
    · intro γ hγ hγα; rw [mem_multiHyperplane_iff] at hγ
      have hγ_anti : γ ≠ orderTwoAntipode α := by
        rintro rfl; dsimp only [orderTwoAntipode] at hγ; rw [hα] at hγ; fin_cases j <;> simp at hγ
      simp [hγα, hγ_anti]
    · exact fun habs ↦ absurd (mem_multiHyperplane_iff.mpr hα) habs
  · have hanti : orderTwoAntipode α i = j := by
      dsimp only [orderTwoAntipode]; generalize α i = a at hα ⊢
      fin_cases a <;> fin_cases j <;> simp at hα ⊢
    rw [Finset.sum_eq_single (orderTwoAntipode α)]
    · simp
    · intro γ hγ hγ_anti; rw [mem_multiHyperplane_iff] at hγ
      have hγα : γ ≠ α := by rintro rfl; exact hα hγ
      simp [hγα, hγ_anti]
    · exact fun habs ↦ absurd (mem_multiHyperplane_iff.mpr hanti) habs

private lemma coverEntryWeight_add_antipode {d : ℕ} (Λ : Fin d → Fin 2 → ℝ) (α : Fin d → Fin 2) :
    coverEntryWeight Λ α + coverEntryWeight Λ (orderTwoAntipode α) = coverWeight Λ := by
  rw [coverEntryWeight_def, coverEntryWeight_def, ← Finset.sum_add_distrib, coverWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]; dsimp only [orderTwoAntipode]; generalize α i = j
  fin_cases j <;> simp [add_comm]

private lemma coverEntryWeight_le_coverWeight_sub_one_of_eq_false {d : ℕ}
    {A : (Fin d → Fin 2) → Bool} {Λ : Fin d → Fin 2 → ℝ}
    (hA : IsExtremalMultiMatrix A) (hΛ : IsOptimalHyperplaneCover A Λ)
    {β : Fin d → Fin 2} (hβ : A β = false) :
    coverEntryWeight Λ β ≤ coverWeight Λ - 1 := by
  classical
  have hd : 1 ≤ d := hA.one_le_dim
  have hAΛ := hA.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover hΛ
  have hcov_lt : coverEntryWeight Λ β < 1 := by
    rwa [hAΛ, multiMatrixOfWeights_apply_eq_false_iff] at hβ
  obtain ⟨K₁, hK₁⟩ := hA.2 β hβ
  obtain ⟨_, hK₁_wt⟩ := (isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq hd).mp hK₁
  norm_num at hK₁_wt
  obtain ⟨hK₁_nonneg, hK₁_supp, hK₁_hyp⟩ := isPolydiagonal_iff.mp hK₁
  have hslack := coverWeight_sub_polyplexWeight_eq Λ K₁
  simp only [hK₁_wt, hK₁_hyp, sub_self, mul_zero, Finset.sum_const_zero, zero_add] at hslack
  have hother_nonneg : ∀ γ ∈ (Finset.univ : Finset (Fin d → Fin 2)).erase β,
      0 ≤ K₁ γ * (coverEntryWeight Λ γ - 1) := fun γ hγ ↦ by
    have hγβ : γ ≠ β := (Finset.mem_erase.mp hγ).1
    cases hAγ : A γ
    · rw [hK₁_supp γ (by simp [hγβ, hAγ]), zero_mul]
    · exact mul_nonneg (hK₁_nonneg γ)
        (sub_nonneg.mpr (hΛ.isHyperplaneCover.one_le_coverEntryWeight hAγ))
  have hsum_split := Finset.add_sum_erase Finset.univ
    (fun γ ↦ K₁ γ * (coverEntryWeight Λ γ - 1)) (Finset.mem_univ β)
  have herase_nonneg : 0 ≤ ∑ γ ∈ Finset.univ.erase β, K₁ γ * (coverEntryWeight Λ γ - 1) :=
    Finset.sum_nonneg hother_nonneg
  let i₀ : Fin d := ⟨0, by omega⟩
  have hK₁β_le : K₁ β ≤ 1 :=
    (Finset.single_le_sum (fun γ _ ↦ hK₁_nonneg γ) (mem_multiHyperplane_iff.mpr rfl)).trans_eq
      (hK₁_hyp i₀ (β i₀))
  have hprod : (1 - K₁ β) * (1 - coverEntryWeight Λ β) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Characterization of extremal matrices of order $2$**: across all $d \in \mathbb{N}$, a
$d$-dimensional $(0,1)$-matrix $A$ of order $2$ is extremal if and only if its associated Boolean
function `boolFunOfOrderTwo d A` is both self-dual and linear threshold. -/
theorem isExtremalMultiMatrix_order_two_iff {d : ℕ} {A : (Fin d → Fin 2) → Bool} :
    IsExtremalMultiMatrix A ↔
      BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo d A) ∧
        BooleanFunction.IsLinearThreshold (boolFunOfOrderTwo d A) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun hA ↦ by have := hA.one_le_dim; omega,
      fun ⟨hsd, _⟩ ↦ absurd hsd (BooleanFunction.not_isSelfDualBool_of_isEmpty _)⟩
  · refine ⟨fun hA ↦ ⟨isSelfDualBool_boolFunOfOrderTwo_iff.mpr fun α ↦ ?_,
      (isThresholdMultiMatrix_order_two_iff_isLinearThreshold hd).mp hA.isThresholdMultiMatrix⟩,
      fun ⟨hsd, hlt⟩ ↦ ?_⟩
    · classical
      cases hAα : A α <;> cases hAanti : A (orderTwoAntipode α)
      · obtain ⟨Λ, hΛ⟩ := exists_isOptimalHyperplaneCover hd A
        obtain ⟨K_opt, hK_opt⟩ := exists_isOptimalPolyplex hd A
        have h1 := coverEntryWeight_le_coverWeight_sub_one_of_eq_false hA hΛ hAα
        have h2 := coverEntryWeight_le_coverWeight_sub_one_of_eq_false hA hΛ hAanti
        have hsum := coverEntryWeight_add_antipode Λ α
        have hdef := hA.deficiency_pos
        rw [hK_opt.deficiency_eq, polyplexWeight_eq_coverWeight_of_optimal hΛ hK_opt] at hdef
        norm_num at hdef; linarith
      · rfl
      · rfl
      · refine False.elim (hA.1 ⟨fun γ ↦ if γ = α ∨ γ = orderTwoAntipode α then 1 else 0,
          isPolydiagonal_iff.mpr ⟨fun _ ↦ by positivity, fun γ hγ ↦ ?_,
            sum_multiHyperplane_pairDiag hd α⟩⟩)
        have hγα : γ ≠ α := by rintro rfl; rw [hAα] at hγ; exact Bool.noConfusion hγ
        have hγ_anti : γ ≠ orderTwoAntipode α := by
          rintro rfl; rw [hAanti] at hγ; exact Bool.noConfusion hγ
        simp [hγα, hγ_anti]
    · classical
      obtain ⟨_, w, _, hw_iff⟩ :=
        BooleanFunction.isSelfDualBool_and_isLinearThreshold_iff.mp ⟨hsd, hlt⟩
      have hsd_mat := isSelfDualBool_boolFunOfOrderTwo_iff.mp hsd
      refine isExtremalMultiMatrix_iff.mpr ⟨?_, fun β hβ ↦ ?_⟩
      · rintro ⟨K, hK⟩
        obtain ⟨_, hK_wt⟩ := (isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq hd).mp hK
        obtain ⟨hK_nonneg, hK_supp, hK_hyp⟩ := isPolydiagonal_iff.mp hK
        let s : (Fin d → Fin 2) → Fin d → ℝ :=
          fun α ↦ BooleanFunction.boolSignVec (fun i ↦ finTwoEquivBool (α i))
        have hpos_of_true : ∀ α, A α = true → 0 < w ⬝ᵥ s α := fun α hα ↦ by
          refine (hw_iff (fun i ↦ finTwoEquivBool (α i))).mp ?_
          rw [boolFunOfOrderTwo_apply,
            show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α
              from funext fun i ↦ finTwoEquivBool.left_inv (α i)]
          exact hα
        have hterm_nonneg : ∀ α, 0 ≤ K α * (w ⬝ᵥ s α) := fun α ↦ by
          cases hAα : A α
          · rw [hK_supp α hAα, zero_mul]
          · exact mul_nonneg (hK_nonneg α) (hpos_of_true α hAα).le
        have hex_pos : ∃ α₀, 0 < K α₀ := by
          by_contra hall; push Not at hall
          have hzero : ∀ α, K α = 0 := fun α ↦ le_antisymm (hall α) (hK_nonneg α)
          rw [polyplexWeight_def] at hK_wt; simp [hzero] at hK_wt
        obtain ⟨α₀, hα₀_pos⟩ := hex_pos
        have hAα₀ : A α₀ = true := by
          cases hAα₀ : A α₀
          · exfalso; linarith [hK_supp α₀ hAα₀]
          · rfl
        have hsum_pos : 0 < ∑ α, K α * (w ⬝ᵥ s α) :=
          lt_of_lt_of_le (mul_pos hα₀_pos (hpos_of_true α₀ hAα₀))
            (Finset.single_le_sum (fun α _ ↦ hterm_nonneg α) (Finset.mem_univ α₀))
        have hsum_zero : ∑ α, K α * (w ⬝ᵥ s α) = 0 := by
          calc (∑ α, K α * (w ⬝ᵥ s α))
              = ∑ α, ∑ i : Fin d, w i * (K α * s α i) := Finset.sum_congr rfl fun α _ ↦ by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ i : Fin d, w i * ∑ α, K α * s α i := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
            _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
                rw [← sum_multiHyperplane i, Fin.sum_univ_two]
                have h0 : ∑ α ∈ multiHyperplane d 2 i 0, K α * s α i = -1 := by
                  rw [show ∑ α ∈ multiHyperplane d 2 i 0, K α * s α i =
                    -(∑ α ∈ multiHyperplane d 2 i 0, K α) from by
                    rw [← Finset.sum_neg_distrib]
                    exact Finset.sum_congr rfl fun α hα ↦ by
                      simp [s, mem_multiHyperplane_iff.mp hα],
                    hK_hyp i 0]
                have h1 : ∑ α ∈ multiHyperplane d 2 i 1, K α * s α i = 1 := by
                  rw [show ∑ α ∈ multiHyperplane d 2 i 1, K α * s α i =
                    ∑ α ∈ multiHyperplane d 2 i 1, K α from
                    Finset.sum_congr rfl fun α hα ↦ by simp [s, mem_multiHyperplane_iff.mp hα],
                    hK_hyp i 1]
                rw [h0, h1]; ring
        linarith
      · have hanti_true : A (orderTwoAntipode β) = true := by rw [hsd_mat β, hβ]; rfl
        refine ⟨fun γ ↦ if γ = β ∨ γ = orderTwoAntipode β then 1 else 0,
          isPolydiagonal_iff.mpr ⟨fun _ ↦ by positivity, fun γ hγ ↦ ?_,
            sum_multiHyperplane_pairDiag hd β⟩⟩
        have hγβ : γ ≠ β := by rintro rfl; simp at hγ
        have hγ_anti : γ ≠ orderTwoAntipode β := by
          rintro rfl; rw [Function.update_of_ne (orderTwoAntipode_ne hd β), hanti_true] at hγ
          exact Bool.noConfusion hγ
        simp [hγβ, hγ_anti]

/-! ### 3. Muroga–Tsuboi–Baugh 9-variable counterexamples to Conjectures 3 and 4 -/

/-- Any convex combination $(1 - t)\Lambda_1 + t\Lambda_2$ ($0 \le t \le 1$) of two optimal
hyperplane covers of $A$ is an optimal hyperplane cover of $A$. -/
theorem IsOptimalHyperplaneCover.convex_combo {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ₁ Λ₂ : Fin d → Fin n → ℝ} (h₁ : IsOptimalHyperplaneCover A Λ₁)
    (h₂ : IsOptimalHyperplaneCover A Λ₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOptimalHyperplaneCover A (fun i j ↦ (1 - t) * Λ₁ i j + t * Λ₂ i j) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hcov : IsHyperplaneCover A (fun i j ↦ (1 - t) * Λ₁ i j + t * Λ₂ i j) := by
    refine isHyperplaneCover_iff.mpr ⟨fun i j ↦ add_nonneg
      (mul_nonneg h1t (h₁.isHyperplaneCover.nonneg i j))
      (mul_nonneg ht0 (h₂.isHyperplaneCover.nonneg i j)), fun α hα ↦ ?_⟩
    have hc₁ := h₁.isHyperplaneCover.one_le_coverEntryWeight hα
    have hc₂ := h₂.isHyperplaneCover.one_le_coverEntryWeight hα
    have hlin : coverEntryWeight (fun i j ↦ (1 - t) * Λ₁ i j + t * Λ₂ i j) α =
        (1 - t) * coverEntryWeight Λ₁ α + t * coverEntryWeight Λ₂ α := by
      simp only [coverEntryWeight_def, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin]; nlinarith
  refine isOptimalHyperplaneCover_iff.mpr ⟨hcov, fun Λ' hΛ' ↦ ?_⟩
  have hw₁ := h₁.2 Λ' hΛ'; have hw₂ := h₂.2 Λ' hΛ'
  have hw_lin : coverWeight (fun i j ↦ (1 - t) * Λ₁ i j + t * Λ₂ i j) =
      (1 - t) * coverWeight Λ₁ + t * coverWeight Λ₂ := by
    simp only [coverWeight_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hw_lin]; nlinarith

/-- Hyperplane weight table on $9$ directions of order $2$ placing essential weight $w_i / q$ on
hyperplane $\Gamma_{i, 1}$ and $0$ on $\Gamma_{i, 0}$. -/
noncomputable def essentialCover9 (q : ℕ) (w : Fin 9 → ℕ) : Fin 9 → Fin 2 → ℝ :=
  fun i j ↦ if j = 1 then (w i : ℝ) / (q : ℝ) else 0

lemma essentialCover9_def (q : ℕ) (w : Fin 9 → ℕ) :
    essentialCover9 q w = fun i j ↦ if j = 1 then (w i : ℝ) / (q : ℝ) else 0 := rfl

@[simp, grind =] lemma essentialCover9_apply (q : ℕ) (w : Fin 9 → ℕ) (i : Fin 9) (j : Fin 2) :
    essentialCover9 q w i j = if j = 1 then (w i : ℝ) / (q : ℝ) else 0 := rfl

private lemma coverEntryWeight_essentialCover9 {q : ℕ} (w : Fin 9 → ℕ) (α : Fin 9 → Fin 2) :
    coverEntryWeight (essentialCover9 q w) α =
      ((∑ i : Fin 9, if α i = 1 then w i else 0 : ℕ) : ℝ) / (q : ℝ) := by
  rw [coverEntryWeight_def, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [essentialCover9_apply]; split_ifs <;> simp

private lemma multiMatrixOfWeights_essentialCover9_eq_true_iff {q : ℕ} (hq : 0 < q)
    (w : Fin 9 → ℕ) (α : Fin 9 → Fin 2) :
    multiMatrixOfWeights (essentialCover9 q w) α = true ↔
      q ≤ ∑ i : Fin 9, if α i = 1 then w i else 0 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_essentialCover9,
    le_div_iff₀ hq_pos, one_mul]
  exact_mod_cast Iff.rfl

private lemma coverWeight_essentialCover9 (q : ℕ) (w : Fin 9 → ℕ) :
    coverWeight (essentialCover9 q w) = ((∑ i : Fin 9, w i : ℕ) : ℝ) / (q : ℝ) := by
  rw [coverWeight_def, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; simp

private lemma sum_fin9_split {i₀ j₀ : Fin 9} (hij : i₀ ≠ j₀) (e : Fin 7 ↪ Fin 9)
    (he : ∀ t : Fin 7, e t ≠ i₀ ∧ e t ≠ j₀) (f : Fin 9 → ℕ) :
    (∑ i : Fin 9, f i) = f i₀ + f j₀ + ∑ t : Fin 7, f (e t) := by
  let S : Finset (Fin 9) := Finset.univ.map e
  have hS_sub : S ⊆ (Finset.univ.erase i₀).erase j₀ := fun k hk ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_erase.mpr ⟨(he t).2, Finset.mem_erase.mpr ⟨(he t).1, Finset.mem_univ _⟩⟩
  have hj_mem : j₀ ∈ (Finset.univ : Finset (Fin 9)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
  have hcard_rhs : ((Finset.univ.erase i₀).erase j₀).card = 7 := by
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀)]; simp
  have hS_eq : S = (Finset.univ.erase i₀).erase j₀ :=
    Finset.eq_of_subset_of_card_le hS_sub (by simp [S, hcard_rhs])
  rw [show (∑ t : Fin 7, f (e t)) = ∑ k ∈ (Finset.univ.erase i₀).erase j₀, f k by
    rw [← hS_eq, Finset.sum_map]]
  have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin 9)).erase i₀) f hj_mem
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 9)) f (Finset.mem_univ i₀)
  omega

/-- **General $9$-variable adjacent-swap verification engine**: given $q > 0$ and
$w : \mathrm{Fin}\, 9 \to \mathbb{N}$ summing to $2q - 1$ with $w_{i_0} = w_{j_0} + 1$
($i_0 \ne j_0$), if no subset of the remaining $7$ weights sums to $q - w_{i_0}$ (`sum + w i₀ ≠ q`)
and `(verts, nums)` is an $8$-vertex tight support certificate of total numerator weight $2q - 1$
and coordinate weight $q$ in every direction, then both swapped covers generate the same extremal
matrix $A$ of deficiency $1 / q$ and are distinct optimal hyperplane covers of $A$. -/
theorem same_matrix_and_both_optimal_of_adjacent_swap {q : ℕ} (hq : 0 < q)
    {w : Fin 9 → ℕ} (hw_sum : (∑ i : Fin 9, w i) = 2 * q - 1)
    {i₀ j₀ : Fin 9} (hij : i₀ ≠ j₀) (hw_adj : w i₀ = w j₀ + 1)
    (e : Fin 7 ↪ Fin 9) (he : ∀ t : Fin 7, e t ≠ i₀ ∧ e t ≠ j₀)
    (hsub : ∀ y : Fin 7 → Bool, (∑ t : Fin 7, if y t then w (e t) else 0) + w i₀ ≠ q)
    (verts : Fin 8 → Fin 9 → Fin 2) (nums : Fin 8 → ℕ)
    (hvert_wt : ∀ m : Fin 8, (∑ i : Fin 9, if verts m i = 1 then w i else 0) = q)
    (hnum_sum : (∑ m : Fin 8, nums m) = 2 * q - 1)
    (hcol : ∀ i : Fin 9, (∑ m : Fin 8, if verts m i = 1 then nums m else 0) = q) :
    let A := multiMatrixOfWeights (essentialCover9 q w)
    let Λ₁ := essentialCover9 q w
    let Λ₂ := essentialCover9 q (w ∘ Equiv.swap i₀ j₀)
    A = multiMatrixOfWeights Λ₂ ∧ IsExtremalMultiMatrix A ∧ deficiency A = 1 / (q : ℝ) ∧
      IsOptimalHyperplaneCover A Λ₁ ∧ IsOptimalHyperplaneCover A Λ₂ ∧ Λ₁ ≠ Λ₂ := by
  intro A Λ₁ Λ₂
  let wSwap : Fin 9 → ℕ := w ∘ Equiv.swap i₀ j₀
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hA_eq : A = multiMatrixOfWeights Λ₂ := by
    ext α; rw [Bool.eq_iff_iff, multiMatrixOfWeights_essentialCover9_eq_true_iff hq,
      multiMatrixOfWeights_essentialCover9_eq_true_iff hq,
      sum_fin9_split hij e he (fun i ↦ if α i = 1 then w i else 0),
      sum_fin9_split hij e he (fun i ↦ if α i = 1 then wSwap i else 0)]
    have hrest : (∑ t : Fin 7, if α (e t) = 1 then wSwap (e t) else 0) =
        ∑ t : Fin 7, if α (e t) = 1 then w (e t) else 0 := Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [wSwap, Function.comp_apply]; rw [Equiv.swap_apply_of_ne_of_ne (he t).1 (he t).2]
    rw [hrest, show wSwap i₀ = w j₀ by simp [wSwap], show wSwap j₀ = w i₀ by simp [wSwap]]
    have hforbid' : (∑ t : Fin 7, if α (e t) = 1 then w (e t) else 0) + w i₀ ≠ q := by
      simpa using hsub (fun t ↦ α (e t) == 1)
    generalize (∑ t : Fin 7, if α (e t) = 1 then w (e t) else 0) = R at hforbid' ⊢
    generalize α i₀ = a, α j₀ = b; fin_cases a <;> fin_cases b <;> simp <;> omega
  have hΛ₁_nonneg : ∀ i j, 0 ≤ Λ₁ i j := fun i j ↦ by
    dsimp only [Λ₁]; rw [essentialCover9_apply]; split_ifs <;> positivity
  have hΛ₂_nonneg : ∀ i j, 0 ≤ Λ₂ i j := fun i j ↦ by
    dsimp only [Λ₂]; rw [essentialCover9_apply]; split_ifs <;> positivity
  have hA_thresh : IsThresholdMultiMatrix A := isThresholdMultiMatrix_iff.mpr ⟨Λ₁, hΛ₁_nonneg, rfl⟩
  have hA_sd : BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo 9 A) := by
    rw [isSelfDualBool_boolFunOfOrderTwo_iff]; intro α
    have hsum_anti : (∑ i : Fin 9, if orderTwoAntipode α i = 1 then w i else 0) +
        (∑ i : Fin 9, if α i = 1 then w i else 0) = 2 * q - 1 := by
      rw [← Finset.sum_add_distrib, ← hw_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hanti_i : orderTwoAntipode α i = if α i = 0 then 1 else 0 := rfl
      rw [hanti_i]; generalize α i = j; fin_cases j <;> simp
    cases hAα : A α
    · have hnot : ¬ (q ≤ ∑ i : Fin 9, if α i = 1 then w i else 0) := fun hle ↦
        Bool.false_ne_true (hAα.symm.trans
          ((multiMatrixOfWeights_essentialCover9_eq_true_iff hq w α).mpr hle))
      exact (multiMatrixOfWeights_essentialCover9_eq_true_iff hq w (orderTwoAntipode α)).mpr
        (by omega)
    · have hle := (multiMatrixOfWeights_essentialCover9_eq_true_iff hq w α).mp hAα
      have hlt : ¬ (q ≤ ∑ i : Fin 9, if orderTwoAntipode α i = 1 then w i else 0) := by omega
      cases hAanti : A (orderTwoAntipode α)
      · rfl
      · exact False.elim (hlt ((multiMatrixOfWeights_essentialCover9_eq_true_iff hq w _).mp hAanti))
  have hA_extr : IsExtremalMultiMatrix A := isExtremalMultiMatrix_order_two_iff.mpr
    ⟨hA_sd, (isThresholdMultiMatrix_order_two_iff_isLinearThreshold (by decide)).mp hA_thresh⟩
  have h2q : (1 : ℕ) ≤ 2 * q := by omega
  have hw₁_wt : coverWeight Λ₁ = (2 * (q : ℝ) - 1) / (q : ℝ) := by
    rw [coverWeight_essentialCover9, hw_sum, Nat.cast_sub h2q]; push_cast; rfl
  have hw₂_wt : coverWeight Λ₂ = (2 * (q : ℝ) - 1) / (q : ℝ) := by
    rw [coverWeight_essentialCover9, show (∑ i : Fin 9, wSwap i) = 2 * q - 1 by
      rw [← hw_sum]; exact Equiv.sum_comp (Equiv.swap i₀ j₀) w, Nat.cast_sub h2q]
    push_cast; rfl
  have hΛ₁_cov : IsHyperplaneCover A Λ₁ := isHyperplaneCover_iff.mpr
    ⟨hΛ₁_nonneg, fun α hα ↦ (multiMatrixOfWeights_apply_eq_true_iff Λ₁ α).mp hα⟩
  have hΛ₂_cov : IsHyperplaneCover A Λ₂ := isHyperplaneCover_iff.mpr
    ⟨hΛ₂_nonneg, fun α hα ↦ (multiMatrixOfWeights_apply_eq_true_iff Λ₂ α).mp (hA_eq ▸ hα)⟩
  classical
  let K : (Fin 9 → Fin 2) → ℝ :=
    fun α ↦ ∑ m : Fin 8, if α = verts m then (nums m : ℝ) / (q : ℝ) else 0
  have hK_poly : IsPolyplex A K := by
    refine isPolyplex_iff.mpr ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity,
      fun α hα ↦ Finset.sum_eq_zero fun m _ ↦ ?_, fun i j ↦ ?_⟩
    · have hm_true : A (verts m) = true :=
        (multiMatrixOfWeights_essentialCover9_eq_true_iff hq w (verts m)).mpr (hvert_wt m).ge
      have hne : α ≠ verts m := by rintro rfl; exact Bool.false_ne_true (hα.symm.trans hm_true)
      simp [hne]
    · have hswap : (∑ α ∈ multiHyperplane 9 2 i j, K α) =
          ((∑ m : Fin 8, if verts m i = j then nums m else 0 : ℕ) : ℝ) / (q : ℝ) := by
        dsimp only [K]; rw [Finset.sum_comm, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_ite_eq']; by_cases h : verts m i = j <;> simp [h]
      rw [hswap, div_le_one hq_pos]; fin_cases j
      · have h01 : (∑ m : Fin 8, if verts m i = 0 then nums m else 0) +
            (∑ m : Fin 8, if verts m i = 1 then nums m else 0) = ∑ m : Fin 8, nums m := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          generalize verts m i = b; fin_cases b <;> simp
        rw [hcol i, hnum_sum] at h01
        exact_mod_cast (show (∑ m : Fin 8, if verts m i = 0 then nums m else 0) ≤ q by omega)
      · exact_mod_cast (hcol i).le
  have hK_wt : polyplexWeight K = (2 * (q : ℝ) - 1) / (q : ℝ) := by
    rw [polyplexWeight_def]; dsimp only [K]; rw [Finset.sum_comm]
    have hcollapse : (∑ m : Fin 8, ∑ x : Fin 9 → Fin 2,
        if x = verts m then (nums m : ℝ) / (q : ℝ) else 0) =
        ((∑ m : Fin 8, nums m : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hcollapse, hnum_sum, Nat.cast_sub h2q]; push_cast; rfl
  have hK_opt : IsOptimalPolyplex A K := isOptimalPolyplex_iff.mpr ⟨hK_poly, fun K' hK' ↦ by
    rw [hK_wt, ← hw₁_wt]; exact polyplexWeight_le_coverWeight hK' hΛ₁_cov⟩
  have hΛ₁_opt : IsOptimalHyperplaneCover A Λ₁ := isOptimalHyperplaneCover_iff.mpr
    ⟨hΛ₁_cov, fun Λ' hΛ' ↦ by rw [hw₁_wt, ← hK_wt]; exact polyplexWeight_le_coverWeight hK_poly hΛ'⟩
  have hΛ₂_opt : IsOptimalHyperplaneCover A Λ₂ := isOptimalHyperplaneCover_iff.mpr
    ⟨hΛ₂_cov, fun Λ' hΛ' ↦ by rw [hw₂_wt, ← hK_wt]; exact polyplexWeight_le_coverWeight hK_poly hΛ'⟩
  have hdef : deficiency A = 1 / (q : ℝ) := by
    rw [hK_opt.deficiency_eq, hK_wt]; have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'; field_simp; ring
  have hne_cov : Λ₁ ≠ Λ₂ := fun hEq ↦ by
    have hi := congrFun (congrFun hEq i₀) 1
    simp only [Λ₁, Λ₂, essentialCover9_apply, ↓reduceIte, Function.comp_apply,
      Equiv.swap_apply_left, div_left_inj₀ hq_pos.ne'] at hi
    have hi_nat : w i₀ = w j₀ := by exact_mod_cast hi
    omega
  exact ⟨hA_eq, hA_extr, hdef, hΛ₁_opt, hΛ₂_opt, hne_cov⟩

/-- Denominators $q$ of the $12$ Muroga–Tsuboi–Baugh $9$-variable extremal matrix examples. -/
def murogaDenom : Fin 12 → ℕ := ![25, 30, 28, 27, 33, 24, 28, 28, 32, 33, 34, 38]

lemma murogaDenom_def : murogaDenom = ![25, 30, 28, 27, 33, 24, 28, 28, 32, 33, 34, 38] := rfl

/-- First essential-weight numerators $w : \mathrm{Fin}\, 9 \to \mathbb{N}$ for each of the $12$
Muroga–Tsuboi–Baugh $9$-variable examples. -/
def murogaWeight : Fin 12 → Fin 9 → ℕ
  | 0 => ![13, 7, 6, 6, 4, 4, 4, 3, 2] | 1 => ![17, 9, 8, 7, 6, 5, 3, 2, 2]
  | 2 => ![13, 9, 7, 7, 6, 4, 4, 3, 2] | 3 => ![14, 9, 7, 6, 5, 5, 3, 2, 2]
  | 4 => ![17, 12, 8, 8, 7, 6, 3, 2, 2] | 5 => ![11, 9, 6, 6, 4, 4, 4, 2, 1]
  | 6 => ![13, 11, 7, 7, 5, 5, 4, 2, 1] | 7 => ![13, 11, 8, 6, 6, 4, 4, 2, 1]
  | 8 => ![15, 13, 9, 7, 7, 5, 4, 2, 1] | 9 => ![13, 11, 10, 8, 6, 6, 5, 4, 2]
  | 10 => ![16, 14, 11, 9, 6, 4, 4, 2, 1] | 11 => ![18, 16, 12, 10, 7, 5, 4, 2, 1]

/-- Adjacent coordinate index $s \in \mathrm{Fin}\, 8$ whose swapped coordinates
`(s.castSucc, s.succ)` yield the second vertex of the optimal-cover edge in each
Muroga–Tsuboi–Baugh example. -/
def murogaSwapIdx : Fin 12 → Fin 8 := ![7, 3, 7, 2, 4, 7, 7, 7, 7, 6, 7, 7]

lemma murogaSwapIdx_def : murogaSwapIdx = ![7, 3, 7, 2, 4, 7, 7, 7, 7, 6, 7, 7] := rfl

/-- First vertex $\Lambda_1$ of the optimal hyperplane cover edge for the $c$-th Muroga–Tsuboi–Baugh
$9$-variable example. -/
noncomputable def murogaCoverFirst (c : Fin 12) : Fin 9 → Fin 2 → ℝ :=
  essentialCover9 (murogaDenom c) (murogaWeight c)

lemma murogaCoverFirst_def (c : Fin 12) :
    murogaCoverFirst c = essentialCover9 (murogaDenom c) (murogaWeight c) := rfl

/-- Second vertex $\Lambda_2$ of the optimal hyperplane cover edge for the $c$-th
Muroga–Tsuboi–Baugh $9$-variable example, obtained by swapping the two bold adjacent weights. -/
noncomputable def murogaCoverSecond (c : Fin 12) : Fin 9 → Fin 2 → ℝ :=
  essentialCover9 (murogaDenom c)
    (murogaWeight c ∘ Equiv.swap (murogaSwapIdx c).castSucc (murogaSwapIdx c).succ)

lemma murogaCoverSecond_def (c : Fin 12) :
    murogaCoverSecond c = essentialCover9 (murogaDenom c)
      (murogaWeight c ∘ Equiv.swap (murogaSwapIdx c).castSucc (murogaSwapIdx c).succ) := rfl

/-- The $9$-dimensional order-$2$ matrix $A_c$ of the $c$-th Muroga–Tsuboi–Baugh example. -/
noncomputable def murogaMatrix (c : Fin 12) : (Fin 9 → Fin 2) → Bool :=
  multiMatrixOfWeights (murogaCoverFirst c)

lemma murogaMatrix_def (c : Fin 12) : murogaMatrix c = multiMatrixOfWeights (murogaCoverFirst c) :=
  rfl

private def otherSevenFun (s : Fin 8) (t : Fin 7) : Fin 9 :=
  if t.val < s.val then ⟨t.val, by omega⟩ else ⟨t.val + 2, by omega⟩

private def otherSevenEmb (s : Fin 8) : Fin 7 ↪ Fin 9 where
  toFun := otherSevenFun s
  inj' a b h := by
    have ha := a.isLt; have hb := b.isLt; have hs := s.isLt
    dsimp only [otherSevenFun] at h; rw [Fin.ext_iff] at h ⊢
    split_ifs at h <;> simp only at h <;> omega

private lemma otherSevenEmb_ne (s : Fin 8) (t : Fin 7) :
    otherSevenEmb s t ≠ s.castSucc ∧ otherSevenEmb s t ≠ s.succ := by
  have ht := t.isLt; have hs := s.isLt
  change otherSevenFun s t ≠ s.castSucc ∧ otherSevenFun s t ≠ s.succ; dsimp only [otherSevenFun]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg Fin.val h; rw [Fin.val_castSucc] at hv
    split_ifs at hv <;> simp only at hv <;> omega
  · have hv := congrArg Fin.val h; rw [Fin.val_succ] at hv
    split_ifs at hv <;> simp only at hv <;> omega

private def allSubsetSumsNe (target : ℕ) : List ℕ → ℕ → Bool
  | [], acc => acc != target
  | x :: xs, acc => allSubsetSumsNe target xs acc && allSubsetSumsNe target xs (acc + x)

private lemma allSubsetSumsNe_sound {target : ℕ} :
    ∀ (xs : List ℕ) (acc : ℕ), allSubsetSumsNe target xs acc = true →
      ∀ cs : List Bool, cs.length = xs.length →
        (List.zipWith (fun b x ↦ if b then x else 0) cs xs).sum + acc ≠ target
  | [], acc, h, [], _ => by simpa [allSubsetSumsNe] using h
  | x :: xs, acc, h, false :: cs, hlen => by
    simp only [allSubsetSumsNe, Bool.and_eq_true] at h
    simpa using allSubsetSumsNe_sound xs acc h.1 cs (by simpa using hlen)
  | x :: xs, acc, h, true :: cs, hlen => by
    simp only [allSubsetSumsNe, Bool.and_eq_true] at h
    have ih := allSubsetSumsNe_sound xs (acc + x) h.2 cs (by simpa using hlen)
    simp only [List.zipWith_cons_cons, ↓reduceIte, List.sum_cons]; omega

private lemma sum_fin7_ne_of_allSubsetSumsNe {f : Fin 7 → ℕ} {acc target : ℕ}
    (h : allSubsetSumsNe target [f 0, f 1, f 2, f 3, f 4, f 5, f 6] acc = true)
    (y : Fin 7 → Bool) : (∑ t : Fin 7, if y t then f t else 0) + acc ≠ target := by
  have hsum : (∑ t : Fin 7, if y t then f t else 0) =
      (List.zipWith (fun b x ↦ if b then x else 0)
        [y 0, y 1, y 2, y 3, y 4, y 5, y 6] [f 0, f 1, f 2, f 3, f 4, f 5, f 6]).sum := by
    simp [Fin.sum_univ_succ]
  rw [hsum]; exact allSubsetSumsNe_sound _ acc h [y 0, y 1, y 2, y 3, y 4, y 5, y 6] rfl

private def bitVec9 (mask : ℕ) (i : Fin 9) : Fin 2 := if mask.testBit (8 - i.val) then 1 else 0

private def murogaVertMasks : Fin 12 → Fin 8 → ℕ
  | 0 => ![0b001101111, 0b001110111, 0b001111011, 0b010111100,
            0b011011100, 0b100011100, 0b101100000, 0b110000011]
  | 1 => ![0b001111011, 0b010111100, 0b011110000, 0b100110000,
            0b101000101, 0b101000110, 0b101001000, 0b110000011]
  | 2 => ![0b001111100, 0b010011111, 0b011100011, 0b100010111,
            0b100011011, 0b100101100, 0b101001100, 0b110010000]
  | 3 => ![0b001111011, 0b011100101, 0b011100110, 0b011101000,
            0b011110000, 0b100011100, 0b101100000, 0b110000011]
  | 4 => ![0b001111011, 0b010111000, 0b011011000, 0b011100101,
            0b011100110, 0b100011100, 0b101100000, 0b110000011]
  | 5 => ![0b001111100, 0b010011111, 0b011100011, 0b100100111,
            0b100101011, 0b101000111, 0b110001000, 0b110010000]
  | 6 => ![0b001111100, 0b010011111, 0b010111000, 0b011011000,
            0b011100011, 0b100101011, 0b101010011, 0b110000100]
  | 7 => ![0b001111100, 0b010011111, 0b011010011, 0b011100011,
            0b100110011, 0b101000111, 0b110000100, 0b110001000]
  | 8 => ![0b001111100, 0b010011111, 0b010111000, 0b011010011,
            0b011100011, 0b100110011, 0b101001011, 0b110000100]
  | 9 => ![0b001011111, 0b001101110, 0b001110110, 0b010111001,
            0b011011000, 0b100111000, 0b101100001, 0b110000110]
  | 10 => ![0b001111100, 0b010101111, 0b011010011, 0b011100000,
             0b100110011, 0b101000111, 0b110000100, 0b110001000]
  | 11 => ![0b001111100, 0b010101111, 0b010111000, 0b011010011,
             0b011100000, 0b100110011, 0b101001011, 0b110000100]

private def murogaVerts (c : Fin 12) (m : Fin 8) : Fin 9 → Fin 2 := bitVec9 (murogaVertMasks c m)

private def murogaNums : Fin 12 → Fin 8 → ℕ
  | 0 => ![4, 4, 4, 6, 6, 5, 7, 13] | 1 => ![11, 16, 2, 1, 7, 7, 3, 12]
  | 2 => ![7, 5, 15, 4, 4, 6, 6, 8] | 3 => ![10, 6, 6, 2, 2, 15, 1, 11]
  | 4 => ![12, 2, 2, 8, 8, 17, 3, 13] | 5 => ![11, 5, 7, 2, 4, 6, 4, 8]
  | 6 => ![11, 5, 2, 2, 7, 8, 8, 12] | 7 => ![13, 5, 2, 7, 8, 6, 4, 10]
  | 8 => ![13, 5, 4, 2, 7, 8, 10, 14] | 9 => ![10, 3, 3, 11, 5, 4, 12, 17]
  | 10 => ![15, 7, 9, 2, 10, 8, 4, 12] | 11 => ![15, 7, 4, 9, 2, 10, 12, 16]

private lemma muroga_all_specs (c : Fin 12) :
    murogaMatrix c = multiMatrixOfWeights (murogaCoverSecond c) ∧
      IsExtremalMultiMatrix (murogaMatrix c) ∧
      deficiency (murogaMatrix c) = 1 / (murogaDenom c : ℝ) ∧
      IsOptimalHyperplaneCover (murogaMatrix c) (murogaCoverFirst c) ∧
      IsOptimalHyperplaneCover (murogaMatrix c) (murogaCoverSecond c) ∧
      murogaCoverFirst c ≠ murogaCoverSecond c := by
  have hq : 0 < murogaDenom c := by fin_cases c <;> decide
  have hw_sum : (∑ i : Fin 9, murogaWeight c i) = 2 * murogaDenom c - 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; fin_cases c <;> decide
  have hij : (murogaSwapIdx c).castSucc ≠ (murogaSwapIdx c).succ := fun h ↦ by
    have hv := congrArg Fin.val h; rw [Fin.val_castSucc, Fin.val_succ] at hv; omega
  have hw_adj : murogaWeight c (murogaSwapIdx c).castSucc =
      murogaWeight c (murogaSwapIdx c).succ + 1 := by fin_cases c <;> decide
  have hsub : ∀ y : Fin 7 → Bool,
      (∑ t : Fin 7, if y t then murogaWeight c (otherSevenEmb (murogaSwapIdx c) t) else 0) +
        murogaWeight c (murogaSwapIdx c).castSucc ≠ murogaDenom c :=
    sum_fin7_ne_of_allSubsetSumsNe (by fin_cases c <;> decide)
  have hvert_wt : ∀ m : Fin 8,
      (∑ i : Fin 9, if murogaVerts c m i = 1 then murogaWeight c i else 0) = murogaDenom c := by
    simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero]; fin_cases c <;> decide
  have hnum_sum : (∑ m : Fin 8, murogaNums c m) = 2 * murogaDenom c - 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; fin_cases c <;> decide
  have hcol : ∀ i : Fin 9,
      (∑ m : Fin 8, if murogaVerts c m i = 1 then murogaNums c m else 0) = murogaDenom c := by
    simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero]; fin_cases c <;> decide
  exact same_matrix_and_both_optimal_of_adjacent_swap hq hw_sum hij hw_adj
    (otherSevenEmb (murogaSwapIdx c)) (otherSevenEmb_ne (murogaSwapIdx c)) hsub
    (murogaVerts c) (murogaNums c) hvert_wt hnum_sum hcol

/-- Both swapped cover tables `murogaCoverFirst c` and `murogaCoverSecond c` realize the same
$9$-dimensional order-$2$ matrix `murogaMatrix c`. -/
theorem murogaMatrix_eq_multiMatrixOfWeights_second (c : Fin 12) :
    murogaMatrix c = multiMatrixOfWeights (murogaCoverSecond c) := (muroga_all_specs c).1

/-- Every Muroga–Tsuboi–Baugh $9$-variable matrix `murogaMatrix c` ($c \in \mathrm{Fin}\, 12$) is
extremal. -/
theorem isExtremalMultiMatrix_murogaMatrix (c : Fin 12) :
    IsExtremalMultiMatrix (murogaMatrix c) := (muroga_all_specs c).2.1

/-- The deficiency of `murogaMatrix c` equals $1 / \mathrm{murogaDenom}(c)$. -/
theorem deficiency_murogaMatrix (c : Fin 12) :
    deficiency (murogaMatrix c) = 1 / (murogaDenom c : ℝ) := (muroga_all_specs c).2.2.1

/-- Every Muroga–Tsuboi–Baugh $9$-variable matrix `murogaMatrix c` satisfies the unit-fraction
deficiency property `HasUnitFractionDeficiency`. -/
theorem hasUnitFractionDeficiency_murogaMatrix (c : Fin 12) :
    HasUnitFractionDeficiency (murogaMatrix c) :=
  hasUnitFractionDeficiency_iff.mpr
    ⟨murogaDenom c, by fin_cases c <;> decide, deficiency_murogaMatrix c⟩

/-- The first essential-weight table `murogaCoverFirst c` is an optimal hyperplane cover of
`murogaMatrix c`. -/
theorem isOptimalHyperplaneCover_murogaCoverFirst (c : Fin 12) :
    IsOptimalHyperplaneCover (murogaMatrix c) (murogaCoverFirst c) :=
  (muroga_all_specs c).2.2.2.1

/-- The swapped essential-weight table `murogaCoverSecond c` is an optimal hyperplane cover of
`murogaMatrix c`. -/
theorem isOptimalHyperplaneCover_murogaCoverSecond (c : Fin 12) :
    IsOptimalHyperplaneCover (murogaMatrix c) (murogaCoverSecond c) :=
  (muroga_all_specs c).2.2.2.2.1

/-- The two optimal hyperplane covers `murogaCoverFirst c` and `murogaCoverSecond c` are distinct
for all $c \in \mathrm{Fin}\, 12$. -/
theorem murogaCoverFirst_ne_murogaCoverSecond (c : Fin 12) :
    murogaCoverFirst c ≠ murogaCoverSecond c := (muroga_all_specs c).2.2.2.2.2

/-- None of the $12$ Muroga–Tsuboi–Baugh extremal matrices `murogaMatrix c` has a unique optimal
hyperplane cover. -/
theorem not_hasUniqueOptimalCover_murogaMatrix (c : Fin 12) :
    ¬ HasUniqueOptimalCover (murogaMatrix c) := by
  rw [hasUniqueOptimalCover_iff]; rintro ⟨_, _, huniq⟩
  exact murogaCoverFirst_ne_murogaCoverSecond c
    ((huniq _ (isOptimalHyperplaneCover_murogaCoverFirst c)).trans
      (huniq _ (isOptimalHyperplaneCover_murogaCoverSecond c)).symm)

/-- None of the $12$ Muroga–Tsuboi–Baugh extremal matrices `murogaMatrix c` has all optimal
hyperplane cover weights equal to integer multiples of its deficiency (witnessed by the midpoint of
`murogaCoverFirst c` and `murogaCoverSecond c`). -/
theorem not_optimalCoversAreDeficiencyMultiples_murogaMatrix (c : Fin 12) :
    ¬ OptimalCoversAreDeficiencyMultiples (murogaMatrix c) := by
  rw [optimalCoversAreDeficiencyMultiples_iff]; intro hmult
  have hmid : IsOptimalHyperplaneCover (murogaMatrix c)
      (fun i j ↦ (1 - (1 / 2 : ℝ)) * murogaCoverFirst c i j +
        (1 / 2 : ℝ) * murogaCoverSecond c i j) :=
    (isOptimalHyperplaneCover_murogaCoverFirst c).convex_combo
      (isOptimalHyperplaneCover_murogaCoverSecond c) (by norm_num) (by norm_num)
  let i₀ : Fin 9 := (murogaSwapIdx c).castSucc
  let j₀ : Fin 9 := (murogaSwapIdx c).succ
  obtain ⟨k, hk⟩ := hmult _ hmid i₀ 1
  rw [deficiency_murogaMatrix c] at hk
  have hq : 0 < murogaDenom c := by fin_cases c <;> decide
  have hw_adj : murogaWeight c i₀ = murogaWeight c j₀ + 1 := by
    dsimp only [i₀, j₀]; fin_cases c <;> decide
  simp only [murogaCoverFirst_def, murogaCoverSecond_def, essentialCover9_apply, ↓reduceIte,
    Function.comp_apply] at hk
  change (1 - 1 / 2) * ((murogaWeight c i₀ : ℝ) / (murogaDenom c : ℝ)) +
      1 / 2 * ((murogaWeight c (Equiv.swap i₀ j₀ i₀) : ℝ) / (murogaDenom c : ℝ)) =
      (k : ℝ) * (1 / (murogaDenom c : ℝ)) at hk
  rw [Equiv.swap_apply_left i₀ j₀, hw_adj, Nat.cast_add, Nat.cast_one] at hk
  have hlin : (2 * (murogaWeight c j₀ : ℝ) + 1) = 2 * (k : ℝ) := by
    have hq_ne : (murogaDenom c : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq_ne] at hk; linarith
  have hint : 2 * (murogaWeight c j₀ : ℤ) + 1 = 2 * k := by exact_mod_cast hlin
  omega

/-- **Refutation of `UniqueOptimalCoverConjecture`**: there exists an extremal multidimensional
matrix (already at $d = 9, n = 2$) with more than one optimal hyperplane cover. -/
theorem not_uniqueOptimalCoverConjecture : ¬ UniqueOptimalCoverConjecture :=
  fun h ↦ not_hasUniqueOptimalCover_murogaMatrix 0
    (uniqueOptimalCoverConjecture_iff.mp h 9 2 _ (isExtremalMultiMatrix_murogaMatrix 0))

/-- **Refutation of `DeficiencyMultiplesConjecture`**: there exists an extremal multidimensional
matrix (already at $d = 9, n = 2$) admitting an optimal hyperplane cover whose entries are not
integer multiples of its deficiency. -/
theorem not_deficiencyMultiplesConjecture : ¬ DeficiencyMultiplesConjecture :=
  fun h ↦ not_optimalCoversAreDeficiencyMultiples_murogaMatrix 0
    (deficiencyMultiplesConjecture_iff.mp h 9 2 _ (isExtremalMultiMatrix_murogaMatrix 0))

end Papers.arxiv_2210_12405
