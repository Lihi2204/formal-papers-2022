module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.Defs
public import Papers.arxiv_2204_10309.SelectorFragments

/-!
# Multiset Scale Slices, Legal Scale Preprocessing, and Minimum Multiset Fragments

This module formalizes the dyadic-100 multiset scale slices, bounded-size legal scale preprocessing,
multiset feasibility, $(S, W)$-fragments, and minimum $(S, W)$-fragment propositions of Jinyoung
Park and Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes* (`main.tex`, Sections 3.1 and 3.3),
inside `namespace Papers.arxiv_2204_10309` without `[DecidableEq X]` or `[MeasurableSpace X]`
binders in public signatures.

On the canonical multiset carrier `X → ℕ`, Mathlib's operations `S ⊔ T`, `S ⊓ T`, `S + T`, and
`S - T` coincide coordinatewise with `main.tex:606`'s multiset union
$(S \vee T)(i) = \max(S(i), T(i))$, intersection $(S \wedge T)(i) = \min(S(i), T(i))$, disjoint
union $(S + T)(i) = S(i) + T(i)$, and difference $(S \setminus T)(i) = \max(S(i) - T(i), 0)$
(since truncated subtraction on `ℕ` satisfies `a - b = max(a - b, 0)`).

## Main definitions

- `Papers.arxiv_2204_10309.multisetScaleSlice`: level-$j$ dyadic-100 slice $S_j$ of
  $S : X \to \mathbb{N}$ retaining multiplicity $S(i)$ where $\lambda^S(i) = 100^{-j}$ and $0$
  otherwise.
- `Papers.arxiv_2204_10309.multisetScaleCard`: total size $|S_j| = \sum_{i \in X} S_j(i)$ of
  $S_j$.
- `Papers.arxiv_2204_10309.IsMultisetFeasible`: $(Z, b, \mathbf{s}_b, t)$-feasibility predicate
  on $S' \in \mathcal{F}$.
- `Papers.arxiv_2204_10309.IsMultisetFragment`: multiset $(S, W)$-fragment predicate at index
  $b$.
- `Papers.arxiv_2204_10309.minMultisetFragmentIndex`: minimum index $b_T = b(S, W)$ over all
  fragments.
- `Papers.arxiv_2204_10309.minMultisetFragment`: minimum multiset $(S, W)$-fragment
  $T = T(S, W)$ minimizing first $b$ and second $|T| = \sum_{i \in X} T(i)$.

## Main results

- `Papers.arxiv_2204_10309.inf_multisetScaleSlice_eq_zero`,
  `Papers.arxiv_2204_10309.sup_multisetScaleSlice_eq_sum`,
  `Papers.arxiv_2204_10309.sum_sup_multisetScaleSlice`,
  `Papers.arxiv_2204_10309.sup_multisetScaleSlice_eq`,
  `Papers.arxiv_2204_10309.sum_multisetScaleCard_eq_sum`,
  `Papers.arxiv_2204_10309.sum_multisetScaleSlice_inf_mul`,
  `Papers.arxiv_2204_10309.sum_multisetScaleSlice_mul`,
  `Papers.arxiv_2204_10309.sum_multisetScaleSlice_inf_mul_eq`.
- `Papers.arxiv_2204_10309.finite_of_forall_sum_le`,
  `Papers.arxiv_2204_10309.exists_dyadic_multiset_scale_reduction`,
  `Papers.arxiv_2204_10309.exists_legal_multiset_scale_reduction`,
  `Papers.arxiv_2204_10309.exists_preprocessed_multiset_family`.
- `Papers.arxiv_2204_10309.isMultisetFragment_sub`,
  `Papers.arxiv_2204_10309.minMultisetFragmentIndex_le`,
  `Papers.arxiv_2204_10309.isMultisetFragment_minMultisetFragment`,
  `Papers.arxiv_2204_10309.sum_minMultisetFragment_le`,
  `Papers.arxiv_2204_10309.minMultisetFragment_le_sub`.
- `Papers.arxiv_2204_10309.sup_multisetScaleSlice_sub_eq_minMultisetFragment`,
  `Papers.arxiv_2204_10309.add_minMultisetFragment_eq_sup_of_pos`,
  `Papers.arxiv_2204_10309.lt_of_minMultisetFragment_pos`,
  `Papers.arxiv_2204_10309.nine_tenths_sum_le_sum_minMultisetFragment`,
  `Papers.arxiv_2204_10309.minMultisetFragmentIndex_nonneg_of_bad`,
  `Papers.arxiv_2204_10309.multisetScaleCard_pos_of_minMultisetFragmentIndex_eq`.
- `Papers.arxiv_2204_10309.isMultisetFragment_double_fin_two`,
  `Papers.arxiv_2204_10309.not_isMultisetFragment_zero_fin_two`,
  `Papers.arxiv_2204_10309.isMultisetFeasible_double_fin_two`,
  `Papers.arxiv_2204_10309.not_isMultisetFeasible_double_single_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1 (`lines 605–608`): multiset operations `S ⊔ T`, `S ⊓ T`, `S + T`, `S - T` on `X → ℕ`.
- Section 3.3 (`lines 783–788`): `multisetScaleSlice`, `multisetScaleCard`,
  `finite_of_forall_sum_le`, `exists_dyadic_multiset_scale_reduction`,
  `exists_legal_multiset_scale_reduction`, `exists_preprocessed_multiset_family`.
- Section 3.3 (`lines 790–889`):
  `IsMultisetFeasible`, `IsMultisetFragment`, `minMultisetFragmentIndex`, `minMultisetFragment`, and
  Propositions 3.6–3.9.

## Formalization notes

- In `main.tex:785–788`, the prose summary abbreviates the weakened weight lower bounds as
  $100^{-1}$ and $100^{-3}$ and writes $\tau < \infty$ "since $\mathcal{F}$ is finite" over
  $\mathcal{M}(X)$; matching `main.tex:413, 435` and Proposition 3.8 (`main.tex:872`, using
  $0.01 \, \lambda^{S'}(S') \ge 10^{-10}$), we prove the exact lower bounds $100^{-2}$ and
  $100^{-4}$ under $\sum_{i \in X} S(i) \le B_{\max}$, ensuring finiteness
  (`finite_of_forall_sum_le`) and explicit scale cutoff
  $\tau = \lfloor \log_{100} B_{\max} \rfloor + 2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal

/-! ### 1. Multiset Scale Slices and Scale-Sum Identities -/

section MultisetScaleSlices

/-- The level-$j$ dyadic-100 slice $S_j$ of a multiset $S : X \to \mathbb{N}$, equal to $S(i)$ at
coordinates where $\lambda^S(i) = 100^{-j}$ and $0$ otherwise. -/
def multisetScaleSlice {X : Type*} (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) : X → ℕ :=
  fun i ↦ if lam S i = (100 : ℝ) ^ (-(j : ℤ)) then S i else 0

/-- Definitional expansion of `multisetScaleSlice`. -/
lemma multisetScaleSlice_def {X : Type*} (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) :
    multisetScaleSlice lam S j =
      fun i ↦ if lam S i = (100 : ℝ) ^ (-(j : ℤ)) then S i else 0 := by rfl

@[simp, grind =]
theorem multisetScaleSlice_apply {X : Type*} (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) (i : X) :
    multisetScaleSlice lam S j i =
      if lam S i = (100 : ℝ) ^ (-(j : ℤ)) then S i else 0 := by rfl

@[simp, grind =]
theorem multisetScaleSlice_zero {X : Type*} (lam : (X → ℕ) → X → ℝ) (j : ℕ) :
    multisetScaleSlice lam 0 j = 0 := by ext i; simp

/-- Every dyadic-100 scale slice of a multiset $S$ is coordinatewise at most $S$. -/
theorem multisetScaleSlice_le {X : Type*} (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) :
    multisetScaleSlice lam S j ≤ S := fun i ↦ by
  simp only [multisetScaleSlice_apply]; split_ifs <;> omega

private lemma slice_eq_zero_of_ne {X : Type*} {lam : (X → ℕ) → X → ℝ} {S : X → ℕ}
    {j₀ j : ℕ} {i : X} (hEq : lam S i = (100 : ℝ) ^ (-(j₀ : ℤ))) (hne : j ≠ j₀) :
    multisetScaleSlice lam S j i = 0 :=
  ite_eq_right (fun h ↦ False.elim (hne (hundred_neg_zpow_inj.mp (h.symm.trans hEq))))

/-- Distinct dyadic-100 scale slices of $S$ have disjoint coordinate supports, so their multiset
intersection `⊓` (`min` coordinatewise) is `0`. -/
theorem inf_multisetScaleSlice_eq_zero {X : Type*} (lam : (X → ℕ) → X → ℝ) (S : X → ℕ)
    {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    multisetScaleSlice lam S j₁ ⊓ multisetScaleSlice lam S j₂ = 0 := by
  ext i; simp only [Pi.inf_apply, multisetScaleSlice_apply, Pi.zero_apply]
  split_ifs with h₁ h₂
  · exact False.elim (hne (hundred_neg_zpow_inj.mp (h₁.symm.trans h₂)))
  · simp
  · simp
  · simp

/-- Characterization of `multisetScaleSlice` when weights on the support of $S$ are given by an
explicit integer scale function `scale : X → ℕ`. -/
theorem multisetScaleSlice_eq_of_scale {X : Type*} {lam : (X → ℕ) → X → ℝ} {S : X → ℕ}
    {scale : X → ℕ} (hscale : ∀ i, S i ≠ 0 → lam S i = (100 : ℝ) ^ (-(scale i : ℤ))) (j : ℕ) :
    multisetScaleSlice lam S j = fun i ↦ if scale i = j then S i else 0 := by
  ext i; simp only [multisetScaleSlice_apply]
  by_cases hi : S i = 0 <;> [simp [hi]; simp only [hscale i hi, hundred_neg_zpow_inj]]

/-- Because distinct scale slices of $S$ have disjoint coordinate supports, the multiset union
`s.sup` (`\bigvee_{j \in s} S_j`, coordinatewise `max`) equals the coordinatewise sum
`∑ j ∈ s, multisetScaleSlice lam S j`. -/
theorem sup_multisetScaleSlice_eq_sum {X : Type*} (s : Finset ℕ) (lam : (X → ℕ) → X → ℝ)
    (S : X → ℕ) :
    s.sup (multisetScaleSlice lam S) = ∑ j ∈ s, multisetScaleSlice lam S j := by
  ext i; rw [Finset.sup_apply, Finset.sum_apply]
  by_cases hex : ∃ j₀ ∈ s, lam S i = (100 : ℝ) ^ (-(j₀ : ℤ))
  · obtain ⟨j₀, hj₀, hEq⟩ := hex
    have hj₀_val : multisetScaleSlice lam S j₀ i = S i := ite_eq_left hEq
    have hsum : ∑ j ∈ s, multisetScaleSlice lam S j i = S i :=
      (Finset.sum_eq_single j₀ (fun _ _ hne ↦ slice_eq_zero_of_ne hEq hne)
        fun hnot ↦ False.elim (hnot hj₀)).trans hj₀_val
    exact (le_antisymm (Finset.sup_le fun j _ ↦ multisetScaleSlice_le lam S j i)
      (hj₀_val ▸ Finset.le_sup (f := fun j ↦ multisetScaleSlice lam S j i) hj₀)).trans hsum.symm
  · push Not at hex
    have h0 : ∀ j ∈ s, multisetScaleSlice lam S j i = 0 := fun j hj ↦ ite_eq_right (hex j hj)
    rw [Finset.sum_eq_zero h0]
    exact le_antisymm (Finset.sup_le fun j hj ↦ (h0 j hj).le) (Nat.zero_le _)

/-- When every coordinate in the support of $S$ has weight $100^{-j}$ for some $j \le \tau$, the
multiset union of the scale slices over $0 \le j \le \tau$ recovers $S$. -/
theorem sup_multisetScaleSlice_eq {X : Type*} {τ : ℕ} {lam : (X → ℕ) → X → ℝ} {S : X → ℕ}
    (hS : ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) :
    (Finset.range (τ + 1)).sup (multisetScaleSlice lam S) = S := by
  ext i; rw [sup_multisetScaleSlice_eq_sum, Finset.sum_apply]
  by_cases hi : S i = 0
  · simp [hi]
  · obtain ⟨j₀, hj₀, hEq⟩ := hS i hi
    exact (Finset.sum_eq_single j₀ (fun _ _ hne ↦ slice_eq_zero_of_ne hEq hne)
      fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))).trans (ite_eq_left hEq)

end MultisetScaleSlices

section MultisetScaleSums

variable {X : Type*} [Fintype X]

/-- Total multiset size $|S_j| = \sum_{i \in X} S_j(i)$ of `multisetScaleSlice lam S j`. -/
def multisetScaleCard (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) : ℕ :=
  ∑ i : X, multisetScaleSlice lam S j i

/-- Definitional expansion of `multisetScaleCard`. -/
lemma multisetScaleCard_def (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) :
    multisetScaleCard lam S j = ∑ i : X, multisetScaleSlice lam S j i := by rfl

@[simp, grind =]
theorem multisetScaleCard_zero (lam : (X → ℕ) → X → ℝ) (j : ℕ) :
    multisetScaleCard lam 0 j = 0 := by simp [multisetScaleCard_def]

/-- The total size of any finite multiset union `s.sup (multisetScaleSlice lam S)` equals the sum of
the corresponding slice sizes `multisetScaleCard lam S j`. -/
theorem sum_sup_multisetScaleSlice (s : Finset ℕ) (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) :
    ∑ i : X, s.sup (multisetScaleSlice lam S) i = ∑ j ∈ s, multisetScaleCard lam S j := by
  rw [sup_multisetScaleSlice_eq_sum]; simp_rw [Finset.sum_apply, multisetScaleCard_def]
  exact Finset.sum_comm

/-- When all weights on the support of $S$ are dyadic-100 powers at scale $\le \tau$, the slice
sizes sum to $|S| = \sum_{i \in X} S(i)$. -/
theorem sum_multisetScaleCard_eq_sum {τ : ℕ} {lam : (X → ℕ) → X → ℝ} {S : X → ℕ}
    (hS : ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) :
    ∑ j ∈ Finset.range (τ + 1), multisetScaleCard lam S j = ∑ i : X, S i := by
  rw [← sum_sup_multisetScaleSlice, sup_multisetScaleSlice_eq hS]

/-- Weight sum of the multiset intersection `multisetScaleSlice lam S j ⊓ Z` at scale $j$. -/
theorem sum_multisetScaleSlice_inf_mul (lam : (X → ℕ) → X → ℝ) (S Z : X → ℕ) (j : ℕ) :
    ∑ i : X, ((multisetScaleSlice lam S j ⊓ Z) i : ℝ) * lam S i =
      (∑ i : X, (multisetScaleSlice lam S j ⊓ Z) i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.inf_apply, multisetScaleSlice_apply]; split_ifs with h <;> [rw [h]; simp]

/-- Weight sum of `multisetScaleSlice lam S j` at scale $j$. -/
theorem sum_multisetScaleSlice_mul (lam : (X → ℕ) → X → ℝ) (S : X → ℕ) (j : ℕ) :
    ∑ i : X, (multisetScaleSlice lam S j i : ℝ) * lam S i =
      (multisetScaleCard lam S j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
  have h := sum_multisetScaleSlice_inf_mul lam S S j
  rwa [inf_of_le_left (multisetScaleSlice_le lam S j), ← Nat.cast_sum, ← multisetScaleCard_def] at h

/-- Scale decomposition of $\sum_{i \in X} (S \wedge Z)(i) \lambda^S(i)$ over $0 \le j \le \tau$. -/
theorem sum_multisetScaleSlice_inf_mul_eq {τ : ℕ} {lam : (X → ℕ) → X → ℝ} {S : X → ℕ}
    (hS : ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) (Z : X → ℕ) :
    ∑ j ∈ Finset.range (τ + 1), ∑ i : X, ((multisetScaleSlice lam S j ⊓ Z) i : ℝ) * lam S i =
      ∑ i : X, ((S ⊓ Z) i : ℝ) * lam S i := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : S i = 0
  · simp [hi]
  · obtain ⟨j₀, hj₀, hEq⟩ := hS i hi
    rw [Finset.sum_eq_single j₀]
    · simp only [Pi.inf_apply]; rw [show multisetScaleSlice lam S j₀ i = S i from ite_eq_left hEq]
    · intro j _ hjne; simp only [Pi.inf_apply, slice_eq_zero_of_ne hEq hjne, Nat.zero_min,
        Nat.cast_zero, zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))

end MultisetScaleSums

/-! ### 2. Bounded-Size Finiteness and Dyadic-100 Legal Scale Preprocessing -/

section MultisetPreprocessing

private def decCoord {X : Type*} (A : X → ℕ) (x : X) : X → ℕ := by
  classical exact Function.update A x (A x - 1)

private lemma decCoord_self {X : Type*} (A : X → ℕ) (x : X) : decCoord A x x = A x - 1 := by
  classical simp [decCoord]

private lemma decCoord_of_ne {X : Type*} (A : X → ℕ) {x y : X} (hne : y ≠ x) :
    decCoord A x y = A y := by
  classical simp [decCoord, hne]

private lemma decCoord_le {X : Type*} (A : X → ℕ) (x : X) : decCoord A x ≤ A := fun y ↦ by
  by_cases hy : y = x
  · rw [hy, decCoord_self]; exact Nat.sub_le _ _
  · rw [decCoord_of_ne A hy]

private lemma sum_decCoord_add_one {X : Type*} [Fintype X] {A : X → ℕ} {x : X} (hx : 1 ≤ A x) :
    ∑ i : X, decCoord A x i + 1 = ∑ i : X, A i := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (decCoord A x) (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase Finset.univ A (Finset.mem_univ x)
  have he : ∑ i ∈ Finset.univ.erase x, decCoord A x i = ∑ i ∈ Finset.univ.erase x, A i :=
    Finset.sum_congr rfl fun i hi ↦ decCoord_of_ne A (Finset.ne_of_mem_erase hi)
  rw [decCoord_self] at h1; omega

private lemma sum_decCoord_mul {X : Type*} [Fintype X] {A : X → ℕ} {x : X} (hx : 1 ≤ A x)
    (w : X → ℝ) :
    ∑ i : X, (A i : ℝ) * w i = ∑ i : X, (decCoord A x i : ℝ) * w i + w x := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ (fun i ↦ (decCoord A x i : ℝ) * w i) (Finset.mem_univ x)]
  have he : ∑ i ∈ Finset.univ.erase x, (decCoord A x i : ℝ) * w i =
      ∑ i ∈ Finset.univ.erase x, (A i : ℝ) * w i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [decCoord_of_ne A (Finset.ne_of_mem_erase hi)]
  rw [he, decCoord_self, Nat.cast_pred hx]; ring

/-- Any family $\mathcal{F} \subseteq (X \to \mathbb{N})$ of multisets over a finite type $X$ with
uniformly bounded total size $\sum_{i \in X} S(i) \le B_{\max}$ is finite. -/
theorem finite_of_forall_sum_le {X : Type*} [Fintype X] {B_max : ℕ} {ℱ : Set (X → ℕ)}
    (hbdd : ∀ S ∈ ℱ, ∑ i : X, S i ≤ B_max) : ℱ.Finite := by
  let emb : ℱ → (X → Fin (B_max + 1)) := fun S i ↦
    ⟨S.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (hbdd S.1 S.2))⟩
  have : Finite ℱ := Finite.of_injective emb fun S₁ S₂ hEq ↦
    Subtype.ext (funext fun i ↦ Fin.ext_iff.mp (congrFun hEq i))
  exact Set.toFinite ℱ

/-- Dyadic-100 weight discretization for a single bounded-size multiset $S : X \to \mathbb{N}$:
capping weights at $1$, rounding down to powers $100^{-j}$, and zeroing coordinates above scale
$\lfloor \log_{100} B_{\max} \rfloor + 2$ produces $S_1 \le S$ with total weight $\ge 100^{-2}$. -/
theorem exists_dyadic_multiset_scale_reduction {X : Type*} [Fintype X] {B_max : ℕ}
    {S : X → ℕ} {w₀ : X → ℝ} (hbdd : ∑ i : X, S i ≤ B_max)
    (hnn : ∀ i, 0 ≤ w₀ i) (hlb : 1 ≤ ∑ i : X, (S i : ℝ) * w₀ i) :
    ∃ (S₁ : X → ℕ) (sc : X → ℕ) (w₁ : X → ℝ),
      S₁ ≤ S ∧
      (∀ i, S₁ i ≠ 0 → sc i ≤ Nat.log 100 B_max + 2 ∧ w₁ i = (100 : ℝ) ^ (-(sc i : ℤ))) ∧
      (∀ i, S₁ i = 0 → w₁ i = 0) ∧
      (∀ i, w₁ i ≤ w₀ i) ∧
      (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, (S₁ i : ℝ) * w₁ i := by
  classical
  let τ : ℕ := Nat.log 100 B_max + 2
  let cap : X → ℝ := fun i ↦ min (w₀ i) 1
  let keep : X → Prop := fun i ↦ S i ≠ 0 ∧ (100 : ℝ) ^ (-(τ : ℤ)) ≤ cap i
  let validJ : X → Finset ℕ := fun i ↦
    (Finset.range (τ + 1)).filter fun j ↦ (100 : ℝ) ^ (-(j : ℤ)) ≤ cap i
  let S₁ : X → ℕ := fun i ↦ if keep i then S i else 0
  let sc : X → ℕ := fun i ↦
    if h : keep i then
      (validJ i).min' ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.2⟩⟩
    else 0
  let w₁ : X → ℝ := fun i ↦ if keep i then (100 : ℝ) ^ (-(sc i : ℤ)) else 0
  have hkeep : ∀ i, S₁ i ≠ 0 ↔ keep i := fun i ↦ by
    dsimp only [S₁]; split_ifs with hk
    · exact ⟨fun _ ↦ hk, fun _ ↦ hk.1⟩
    · exact ⟨fun h0 ↦ False.elim (h0 rfl), fun h ↦ False.elim (hk h)⟩
  have hraw : ∀ i, keep i → sc i ≤ τ ∧ w₁ i ≤ w₀ i ∧ cap i / 100 ≤ w₁ i := fun i hk ↦ by
    have hsc_eq : sc i = (validJ i).min'
        ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.2⟩⟩ := dite_eq_left hk
    obtain ⟨hrange, hle⟩ := Finset.mem_filter.mp (hsc_eq ▸ Finset.min'_mem _ _)
    have hlt_tau := Finset.mem_range.mp hrange
    have hrl : w₁ i = (100 : ℝ) ^ (-(sc i : ℤ)) := ite_eq_left hk
    refine ⟨by omega, (hrl ▸ hle).trans (min_le_left _ _), ?_⟩
    rw [hrl]
    by_cases hj0 : sc i = 0
    · rw [hj0]; linarith [min_le_right (w₀ i) 1]
    · have hprev : sc i - 1 ∉ validJ i := fun hm ↦ by
        have hmin := Finset.min'_le (validJ i) (sc i - 1) hm; rw [← hsc_eq] at hmin; omega
      have hlt_p : cap i < (100 : ℝ) ^ (-((sc i - 1 : ℕ) : ℤ)) :=
        lt_of_not_ge fun hge ↦
          hprev (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
      have hzpow : (100 : ℝ) ^ (-((sc i - 1 : ℕ) : ℤ)) = 100 * (100 : ℝ) ^ (-(sc i : ℤ)) := by
        rw [show -((sc i - 1 : ℕ) : ℤ) = 1 + (-(sc i : ℤ)) by omega,
          zpow_add₀ (by norm_num), zpow_one]
      linarith
  refine ⟨S₁, sc, w₁, fun i ↦ by dsimp only [S₁]; split_ifs <;> omega,
    fun i hi ↦ ⟨(hraw i ((hkeep i).mp hi)).1, ite_eq_left ((hkeep i).mp hi)⟩,
    fun i hi ↦ ite_eq_right (fun hk ↦ (hkeep i).mpr hk hi),
    fun i ↦ by
      by_cases hk : keep i
      · exact (hraw i hk).2.1
      · rw [show w₁ i = 0 from ite_eq_right hk]; exact hnn i, ?_⟩
  have hcap_lb : 1 ≤ ∑ i : X, (S i : ℝ) * cap i := by
    by_cases hex1 : ∃ i₀ : X, S i₀ ≠ 0 ∧ 1 ≤ w₀ i₀
    · obtain ⟨i₀, hi₀, h1⟩ := hex1
      have hle_sum := Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (Nat.cast_nonneg (S i)) (le_min (hnn i) zero_le_one))
        (Finset.mem_univ i₀)
      have h1' : (1 : ℝ) ≤ (S i₀ : ℝ) * cap i₀ := by
        dsimp only [cap]; rw [min_eq_right h1, mul_one]; exact_mod_cast Nat.pos_of_ne_zero hi₀
      exact h1'.trans hle_sum
    · push Not at hex1
      have hEq : ∑ i : X, (S i : ℝ) * cap i = ∑ i : X, (S i : ℝ) * w₀ i :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : S i = 0 <;> [simp [hi]; simp [cap, min_eq_left (hex1 i hi).le]]
      exact hEq ▸ hlb
  have hB_lt : (B_max : ℝ) < (100 : ℝ) ^ (Nat.log 100 B_max + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 100) B_max
  have hsumS_le : (∑ i : X, (S i : ℝ)) ≤ (B_max : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hbdd
  have htail : (∑ i : X, (S i : ℝ)) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) ≤ 1 / 10000 := by
    calc (∑ i : X, (S i : ℝ)) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ))
        ≤ (100 : ℝ) ^ (Nat.log 100 B_max + 1) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right (hsumS_le.trans hB_lt.le) (by positivity)
      _ = (100 : ℝ) ^ (-2 : ℤ) := by
          rw [← zpow_natCast (100 : ℝ), ← zpow_add₀ (by norm_num)]; congr 1; omega
      _ = 1 / 10000 := by norm_num
  have hpt : ∀ i : X, (S i : ℝ) * cap i / 100 ≤
      (S₁ i : ℝ) * w₁ i + (S i : ℝ) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) := fun i ↦ by
    by_cases hiS : S i = 0
    · rw [show S₁ i = 0 from ite_eq_right (fun h ↦ h.1 hiS)]; simp [hiS]
    · by_cases hk : keep i
      · rw [show S₁ i = S i from ite_eq_left hk, mul_div_assoc]
        have hmul := mul_le_mul_of_nonneg_left (hraw i hk).2.2 (Nat.cast_nonneg (S i))
        have hnn_t : (0 : ℝ) ≤ (S i : ℝ) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) := by positivity
        linarith
      · have hlt : cap i < (100 : ℝ) ^ (-(τ : ℤ)) := lt_of_not_ge fun hge ↦ hk ⟨hiS, hge⟩
        have hz : (100 : ℝ) ^ (-(τ : ℤ)) / 100 = (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) := by
          rw [show -((τ + 1 : ℕ) : ℤ) = -(τ : ℤ) - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]
        have hS₁0 : S₁ i = 0 := ite_eq_right hk
        rw [hS₁0, Nat.cast_zero, zero_mul, zero_add, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (S i))
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset X)) ↦ hpt i
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_pt
  have hdiv_lb := div_le_div_of_nonneg_right (c := (100 : ℝ)) hcap_lb (by norm_num)
  rw [show (100 : ℝ) ^ (-2 : ℤ) = 1 / 10000 by norm_num]; linarith

private lemma exists_submultiset_sum_lt_two {X : Type*} [Fintype X] {w : X → ℝ} (A : X → ℕ)
    (hw0 : ∀ i, A i ≠ 0 → 0 ≤ w i ∧ w i ≤ 1)
    (hlb : (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, (A i : ℝ) * w i) :
    ∃ B ≤ A, (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, (B i : ℝ) * w i ∧
      ∑ i : X, (B i : ℝ) * w i < 2 := by
  obtain ⟨m, hm⟩ : ∃ m, ∑ i : X, A i = m := ⟨∑ i : X, A i, rfl⟩
  induction m generalizing A with
  | zero =>
    have hA0 : ∀ i, A i = 0 := fun i ↦ (Finset.sum_eq_zero_iff.mp hm) i (Finset.mem_univ i)
    simp only [hA0, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at hlb; norm_num at hlb
  | succ m ih =>
    by_cases hlt : ∑ i : X, (A i : ℝ) * w i < 2
    · exact ⟨A, le_rfl, hlb, hlt⟩
    · have hex : ∃ x₀ : X, 1 ≤ A x₀ := by
        by_contra h0; push Not at h0
        have : ∑ i : X, A i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := h0 i; omega
        omega
      obtain ⟨x₀, hx₀⟩ := hex
      have hle := decCoord_le A x₀
      have hsum := sum_decCoord_add_one hx₀
      have hwt := sum_decCoord_mul hx₀ w
      obtain ⟨B, hBA', hlbB, hltB⟩ := ih (decCoord A x₀)
        (fun i hi ↦ hw0 i fun h0 ↦ hi (Nat.eq_zero_of_le_zero (h0 ▸ hle i)))
        (by linarith [(hw0 x₀ (by omega)).2, show (100 : ℝ) ^ (-2 : ℤ) ≤ 1 by norm_num]) (by omega)
      exact ⟨B, hBA'.trans hle, hlbB, hltB⟩

private lemma sum_mul_eq_sum_scale {X : Type*} [Fintype X] {τ : ℕ} {M : X → ℕ}
    {sc : X → ℕ} {w : X → ℝ}
    (hsc : ∀ i, M i ≠ 0 → sc i ≤ τ ∧ w i = (100 : ℝ) ^ (-(sc i : ℤ))) :
    ∑ i : X, (M i : ℝ) * w i =
      ∑ j ∈ Finset.range (τ + 1),
        (∑ i : X, (if sc i = j then M i else 0 : ℕ) : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : M i = 0
  · simp [hi]
  · obtain ⟨hjle, hw_eq⟩ := hsc i hi
    rw [Finset.sum_eq_single (sc i) (fun _ _ hne ↦ by simp [hne.symm])
      fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))]
    simp [hw_eq]

/-- Legal scale-profile reduction for a multiset $S_1 : X \to \mathbb{N}$: trimming total weight
below $2$, rounding each nonempty slice down to a sub-multiset of exact size $100^k$ via
`isMultisetCover_multisetSphere`, and dropping light scales produces $S_2 \le S_1$ whose slice
sizes satisfy `IsLegalScaleCard` and retain total weight at least $100^{-4}$. -/
theorem exists_legal_multiset_scale_reduction {X : Type*} [Fintype X] {τ : ℕ}
    {S₁ : X → ℕ} {sc : X → ℕ} {w₁ : X → ℝ}
    (hsc : ∀ i, S₁ i ≠ 0 → sc i ≤ τ ∧ w₁ i = (100 : ℝ) ^ (-(sc i : ℤ)))
    (hzero : ∀ i, S₁ i = 0 → w₁ i = 0)
    (hlb : (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, (S₁ i : ℝ) * w₁ i) :
    ∃ (S₂ : X → ℕ) (w₂ : X → ℝ),
      S₂ ≤ S₁ ∧
      (∀ i, S₂ i ≠ 0 → sc i ≤ τ ∧ w₂ i = (100 : ℝ) ^ (-(sc i : ℤ))) ∧
      (∀ i, S₂ i = 0 → w₂ i = 0) ∧
      (∀ i, w₂ i ≤ w₁ i) ∧
      (∀ j : ℕ, IsLegalScaleCard j (∑ i : X, if sc i = j then S₂ i else 0)) ∧
      (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S₂ i : ℝ) * w₂ i := by
  classical
  have hwS₁ : ∀ i, S₁ i ≠ 0 → 0 ≤ w₁ i ∧ w₁ i ≤ 1 := fun i hi ↦ by
    rw [(hsc i hi).2]
    exact ⟨by positivity, by simpa using hundred_neg_zpow_antitone (Nat.cast_nonneg (sc i))⟩
  obtain ⟨A, hAS₁, hlbA, hltA⟩ := exists_submultiset_sum_lt_two S₁ hwS₁ hlb
  have hscA : ∀ i, A i ≠ 0 → sc i ≤ τ ∧ w₁ i = (100 : ℝ) ^ (-(sc i : ℤ)) := fun i hi ↦
    hsc i fun h0 ↦ hi (Nat.eq_zero_of_le_zero (h0 ▸ hAS₁ i))
  let sliceA : ℕ → X → ℕ := fun j i ↦ if sc i = j then A i else 0
  have hsum_slices := sum_mul_eq_sum_scale hscA
  have hround : ∀ j : ℕ, ∃ B ≤ sliceA j,
      ((∑ i : X, B i) = 0 ∨ ∃ k : ℕ, (∑ i : X, B i) = 100 ^ k) ∧
        (∑ i : X, sliceA j i : ℝ) / 100 ≤ (∑ i : X, B i : ℝ) := fun j ↦ by
    by_cases h0 : ∑ i : X, sliceA j i = 0
    · refine ⟨0, fun _ ↦ Nat.zero_le _, Or.inl (by simp), ?_⟩
      have h0' : (∑ i : X, (sliceA j i : ℝ)) = 0 := by exact_mod_cast h0
      simp [h0']
    · let k := Nat.log 100 (∑ i : X, sliceA j i)
      obtain ⟨B, hBmem, hBle⟩ :=
        (isMultisetCover_def _ _).mp (isMultisetCover_multisetSphere X (100 ^ k)) (sliceA j)
          (Nat.pow_log_le_self 100 h0)
      have hBsum : ∑ i : X, B i = 100 ^ k := mem_multisetSphere_iff.mp hBmem
      have hk_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 100) (∑ i : X, sliceA j i)
      have hpow : 100 ^ (k + 1) = 100 * 100 ^ k := by ring
      have hlt_real : (∑ i : X, (sliceA j i : ℝ)) < 100 * (∑ i : X, (B i : ℝ)) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, hBsum]; exact_mod_cast (hpow ▸ hk_lt)
      exact ⟨B, hBle, Or.inr ⟨k, hBsum⟩, by linarith⟩
  choose B hBle hBpow hBdiv using hround
  let C : ℕ → X → ℕ := fun j ↦
    if j ≤ τ ∧ (100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2) ≤ (∑ i : X, B j i : ℝ) then B j else 0
  have hCle : ∀ j, C j ≤ sliceA j := fun j i ↦ by
    dsimp only [C]; split_ifs <;> [exact hBle j i; exact Nat.zero_le _]
  let S₂ : X → ℕ := ∑ j ∈ Finset.range (τ + 1), C j
  have hslice_eq : ∀ j : ℕ, (fun i : X ↦ if sc i = j then S₂ i else 0) = C j := fun j ↦ by
    ext i
    by_cases hsc_eq : sc i = j
    · simp only [hsc_eq, ↓reduceIte, S₂, Finset.sum_apply]
      by_cases hj : j ≤ τ
      · refine Finset.sum_eq_single j (fun j' _ hjne ↦ ?_)
          fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))
        exact Nat.eq_zero_of_le_zero ((hCle j' i).trans (by simp [sliceA, hsc_eq, hjne.symm]))
      · rw [Finset.sum_eq_zero fun j' hj' ↦ ?_]
        · simp [C, hj]
        · have hj'ne : j ≠ j' := by have := Finset.mem_range.mp hj'; omega
          exact Nat.eq_zero_of_le_zero ((hCle j' i).trans (by simp [sliceA, hsc_eq, hj'ne]))
    · simp only [hsc_eq, ↓reduceIte]
      exact (Nat.eq_zero_of_le_zero ((hCle j i).trans (by simp [sliceA, hsc_eq]))).symm
  have hS₂A : S₂ ≤ A := fun i ↦ by
    have h1 : S₂ i = C (sc i) i := by simpa using congrFun (hslice_eq (sc i)) i
    exact h1.le.trans ((hCle (sc i) i).trans (by simp [sliceA]))
  have hS₂_le : S₂ ≤ S₁ := hS₂A.trans hAS₁
  let w₂ : X → ℝ := fun i ↦ if S₂ i ≠ 0 then w₁ i else 0
  have hw₂_sc : ∀ i, S₂ i ≠ 0 → sc i ≤ τ ∧ w₂ i = (100 : ℝ) ^ (-(sc i : ℤ)) := fun i hi ↦ by
    have hiA : A i ≠ 0 := fun h0 ↦ hi (Nat.eq_zero_of_le_zero (h0 ▸ hS₂A i))
    exact ⟨(hscA i hiA).1, (ite_eq_left hi).trans (hscA i hiA).2⟩
  refine ⟨S₂, w₂, hS₂_le, hw₂_sc, fun i hi ↦ ite_eq_right (not_not.mpr hi), fun i ↦ ?_,
    fun j ↦ ?_, ?_⟩
  · by_cases hi : S₂ i = 0
    · rw [show w₂ i = 0 from ite_eq_right (not_not.mpr hi)]
      by_cases hi₁ : S₁ i = 0 <;> [rw [hzero i hi₁]; (rw [(hsc i hi₁).2]; positivity)]
    · rw [show w₂ i = w₁ i from ite_eq_left hi]
  · rw [show (∑ i : X, if sc i = j then S₂ i else 0) = ∑ i : X, C j i from
      Finset.sum_congr rfl fun i _ ↦ congrFun (hslice_eq j) i, isLegalScaleCard_def]
    dsimp only [C]; split_ifs with hcond
    · rcases hBpow j with h0 | ⟨k, hk⟩
      · exact Or.inl h0
      · refine Or.inr ⟨max_le (by rw [hk]; exact_mod_cast Nat.one_le_pow k 100 (by norm_num))
          (by rw [← Nat.cast_sum] at hcond; exact hcond.2), ?_, k, hk⟩
        have hle_sum := Finset.single_le_sum
          (f := fun j' : ℕ ↦ (∑ i : X, (sliceA j' i : ℝ)) * (100 : ℝ) ^ (-(j' : ℤ)))
          (fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
          (Finset.mem_range.mpr (by omega : j < τ + 1))
        have hmul : (∑ i : X, (sliceA j i : ℝ)) * (100 : ℝ) ^ (-(j : ℤ)) * (100 : ℝ) ^ j <
            2 * (100 : ℝ) ^ j := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        rw [mul_assoc, ← zpow_natCast (100 : ℝ) j, ← zpow_add₀ (by norm_num), neg_add_cancel,
          zpow_zero, mul_one, ← Nat.cast_sum] at hmul
        exact_mod_cast (Nat.cast_le.mpr (Finset.sum_le_sum fun i _ ↦ hBle j i)).trans_lt hmul
    · exact Or.inl (by simp)
  · have hsumS₂ : ∑ i : X, (S₂ i : ℝ) * w₂ i =
        ∑ j ∈ Finset.range (τ + 1), (∑ i : X, C j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
      rw [sum_mul_eq_sum_scale hw₂_sc]
      exact Finset.sum_congr rfl fun j _ ↦ by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun (hslice_eq j) i]
    have hsumB : (100 : ℝ) ^ (-3 : ℤ) ≤
        ∑ j ∈ Finset.range (τ + 1), (∑ i : X, B j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
      have h1 : (∑ j ∈ Finset.range (τ + 1),
          (∑ i : X, sliceA j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ))) / 100 ≤
          ∑ j ∈ Finset.range (τ + 1), (∑ i : X, B j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (hBdiv j) (by positivity)
      exact ((by norm_num : (100 : ℝ) ^ (-3 : ℤ) ≤ (100 : ℝ) ^ (-2 : ℤ) / 100).trans
        (div_le_div_of_nonneg_right (hsum_slices ▸ hlbA) (by norm_num))).trans h1
    have hdrop : ∑ j ∈ Finset.range (τ + 1),
        ((∑ i : X, B j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
          (∑ i : X, C j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ))) ≤ 2 * (100 : ℝ) ^ (-4 : ℤ) := by
      calc ∑ j ∈ Finset.range (τ + 1),
            ((∑ i : X, B j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
              (∑ i : X, C j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)))
          ≤ (100 : ℝ) ^ (-4 : ℤ) *
              ∑ j ∈ Finset.range (τ + 1), (1 : ℝ) / (j + 1 : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjle : j ≤ τ := by simpa using hj
            dsimp only [C]; split_ifs with hcond
            · rw [sub_self]; positivity
            · simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_mul, sub_zero]
              have hlt := lt_of_not_ge fun hge ↦ hcond ⟨hjle, hge⟩
              have hc : (100 : ℝ) ^ j * (100 : ℝ) ^ (-(j : ℤ)) = 1 := by
                rw [← zpow_natCast (100 : ℝ) j, ← zpow_add₀ (by norm_num),
                  add_neg_cancel, zpow_zero]
              calc (∑ i : X, B j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ))
                  ≤ ((100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2)) * (100 : ℝ) ^ (-(j : ℤ)) := by
                    gcongr
                _ = (100 : ℝ) ^ (-4 : ℤ) * ((1 : ℝ) / (j + 1 : ℝ) ^ 2) := by
                    rw [div_mul_eq_mul_div, hc]; norm_num; ring
        _ ≤ 2 * (100 : ℝ) ^ (-4 : ℤ) := by
            have := sum_inv_sq_succ_le_two τ
            have : (0 : ℝ) ≤ 1 / (τ + 1 : ℝ) := by positivity
            have : (0 : ℝ) ≤ (100 : ℝ) ^ (-4 : ℤ) := by positivity
            nlinarith
    rw [Finset.sum_sub_distrib] at hdrop; rw [hsumS₂]
    linarith [show (100 : ℝ) ^ (-3 : ℤ) = 100 * (100 : ℝ) ^ (-4 : ℤ) by norm_num,
      show (0 : ℝ) ≤ (100 : ℝ) ^ (-4 : ℤ) by positivity]

/-- Combined dyadic-100 discretization and legal scale-profile preprocessing for bounded-size
multiset families: any family $\mathcal{F}$ with $\sum_i S(i) \le B_{\max}$, nonnegative weights,
and $\sum_i S(i) \lambda^S(i) \ge 1$ admits a finite sub-multiset refinement $\mathcal{F}'$ of size
at most $B_{\max}$ with dyadic-100 weights at scales $\le \lfloor \log_{100} B_{\max} \rfloor + 2$,
legal slice sizes `IsLegalScaleCard` at every level, total weight at least $100^{-4}$, and pointwise
bounded `sSup` against every $W : X \to \mathbb{N}$. -/
theorem exists_preprocessed_multiset_family {X : Type*} [Fintype X] {B_max : ℕ}
    {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hbdd_size : ∀ S ∈ ℱ, ∑ i : X, S i ≤ B_max)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    ∃ (ℱ' : Set (X → ℕ)) (scale' : (X → ℕ) → X → ℕ) (lam' : (X → ℕ) → X → ℝ),
      ℱ'.Finite ∧
      (∀ S' ∈ ℱ', ∑ i : X, S' i ≤ B_max) ∧
      (∀ S ∈ ℱ, ∃ S' ∈ ℱ', S' ≤ S) ∧
      (∀ S' ∈ ℱ', (∀ i, S' i ≠ 0 → scale' S' i ≤ Nat.log 100 B_max + 2 ∧
          lam' S' i = (100 : ℝ) ^ (-(scale' S' i : ℤ))) ∧
        ∀ i, S' i = 0 → lam' S' i = 0) ∧
      (∀ S' ∈ ℱ', ∀ j : ℕ, IsLegalScaleCard j (multisetScaleCard lam' S' j)) ∧
      (∀ S' ∈ ℱ', (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S' i : ℝ) * lam' S' i) ∧
      ∀ W : X → ℕ,
        sSup ((fun S' ↦ ∑ i : X, (W i : ℝ) * lam' S' i) '' ℱ') ≤
          sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) := by
  classical
  have href : ∀ S ∈ ℱ, ∃ (S₂ : X → ℕ) (sc : X → ℕ) (w₂ : X → ℝ),
      S₂ ≤ S ∧
      (∀ i, S₂ i ≠ 0 → sc i ≤ Nat.log 100 B_max + 2 ∧ w₂ i = (100 : ℝ) ^ (-(sc i : ℤ))) ∧
      (∀ i, S₂ i = 0 → w₂ i = 0) ∧
      (∀ i, w₂ i ≤ lam S i) ∧
      (∀ j : ℕ, IsLegalScaleCard j (∑ i : X, if sc i = j then S₂ i else 0)) ∧
      (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S₂ i : ℝ) * w₂ i := fun S hS ↦ by
    obtain ⟨S₁, sc, w₁, hle₁, hsc₁, hz₁, hw₁, hlb₁⟩ :=
      exists_dyadic_multiset_scale_reduction (hbdd_size S hS) (hlam_nn S hS) (hlam_lb S hS)
    obtain ⟨S₂, w₂, hle₂, hsc₂, hz₂, hw₂, hleg, hlb₂⟩ :=
      exists_legal_multiset_scale_reduction hsc₁ hz₁ hlb₁
    exact ⟨S₂, sc, w₂, hle₂.trans hle₁, hsc₂, hz₂, fun i ↦ (hw₂ i).trans (hw₁ i), hleg, hlb₂⟩
  choose fS fSc fw hf using href
  let trimMap : (X → ℕ) → X → ℕ := fun S ↦ if h : S ∈ ℱ then fS S h else 0
  let ℱ' : Set (X → ℕ) := trimMap '' ℱ
  have horig : ∀ S' ∈ ℱ', ∃ (S : X → ℕ) (hS : S ∈ ℱ), fS S hS = S' := by
    rintro _ ⟨S, hS, rfl⟩; exact ⟨S, hS, (dite_eq_left hS).symm⟩
  choose gS hgS hgEq using horig
  let scale' : (X → ℕ) → X → ℕ := fun S' ↦ if h : S' ∈ ℱ' then fSc (gS S' h) (hgS S' h) else 0
  let lam' : (X → ℕ) → X → ℝ := fun S' ↦ if h : S' ∈ ℱ' then fw (gS S' h) (hgS S' h) else 0
  have hbdd' : ∀ S' ∈ ℱ', ∑ i : X, S' i ≤ B_max := fun S' hS' ↦ by
    rw [← hgEq S' hS']
    exact (Finset.sum_le_sum fun i _ ↦ (hf _ (hgS S' hS')).1 i).trans (hbdd_size _ (hgS S' hS'))
  refine ⟨ℱ', scale', lam', finite_of_forall_sum_le hbdd', hbdd',
    fun S hS ↦ ⟨trimMap S, ⟨S, hS, rfl⟩, (dite_eq_left hS).le.trans (hf S hS).1⟩,
    fun S' hS' ↦ ?_, fun S' hS' j ↦ ?_, fun S' hS' ↦ ?_, fun W ↦ ?_⟩
  · set S₀ := gS S' hS'; set hS₀ := hgS S' hS'
    have hsc : scale' S' = fSc S₀ hS₀ := dite_eq_left hS'
    have hlm : lam' S' = fw S₀ hS₀ := dite_eq_left hS'
    have heq : fS S₀ hS₀ = S' := hgEq S' hS'
    rw [hsc, hlm, ← heq]; exact ⟨(hf S₀ hS₀).2.1, (hf S₀ hS₀).2.2.1⟩
  · set S₀ := gS S' hS'; set hS₀ := hgS S' hS'
    have hlm : lam' S' = fw S₀ hS₀ := dite_eq_left hS'
    have heq : fS S₀ hS₀ = S' := hgEq S' hS'
    have hEq := multisetScaleSlice_eq_of_scale (S := S') (lam := lam') (scale := fSc S₀ hS₀)
      (fun i hi ↦ by rw [hlm]; exact ((hf S₀ hS₀).2.1 i (heq.symm ▸ hi)).2) j
    rw [multisetScaleCard_def, hEq, ← heq]; exact (hf S₀ hS₀).2.2.2.2.1 j
  · set S₀ := gS S' hS'; set hS₀ := hgS S' hS'
    have hlm : lam' S' = fw S₀ hS₀ := dite_eq_left hS'
    have heq : fS S₀ hS₀ = S' := hgEq S' hS'
    rw [hlm, ← heq]; exact (hf S₀ hS₀).2.2.2.2.2
  · by_cases hne : ℱ'.Nonempty
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨S', hS', rfl⟩; dsimp only
      have hlm : lam' S' = fw (gS S' hS') (hgS S' hS') := dite_eq_left hS'
      rw [hlm]
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((hf _ (hgS S' hS')).2.2.2.1 i) (Nat.cast_nonneg (W i))).trans
        (le_csSup ((finite_of_forall_sum_le hbdd_size).image _).bddAbove
          (Set.mem_image_of_mem (fun S : X → ℕ ↦ ∑ i : X, (W i : ℝ) * lam S i) (hgS S' hS')))
    · have h0 : ℱ' = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [h0, Set.image_eq_empty.mp h0]

end MultisetPreprocessing

/-! ### 3. Multiset Feasibility, `(S, W)`-Fragments, and Minimum Fragment Propositions -/

section MultisetFragments

variable {X : Type*} [Fintype X]

/-- $(Z, b, \mathbf{s}_b, t)$-feasibility of a multiset $S' \in \mathcal{F}$ at scale cutoff $\tau$:
$S'$ has slice sizes $s_j$ and slices $S'_j \le Z$ for all $j \le b$, and the weight of
$S'_j \wedge Z$ (`multisetScaleSlice lam S' j ⊓ Z`, coordinatewise `min`) above scale $b$ is at
least one hundredth of the total weight of $S'$ above scale $b$ minus
$100^{-b} (\sum_{j \le b} s_j - t)$. -/
def IsMultisetFeasible (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (Z : X → ℕ) (b : ℤ)
    (s : ℕ → ℕ) (t : ℕ) (S' : X → ℕ) : Prop :=
  S' ∈ ℱ ∧
    (∀ j : ℕ, (j : ℤ) ≤ b → multisetScaleCard lam S' j = s j) ∧
    (∀ j : ℕ, (j : ℤ) ≤ b → multisetScaleSlice lam S' j ≤ Z) ∧
    (1 / 100 : ℝ) *
      ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
          ∑ i : X, (multisetScaleSlice lam S' j i : ℝ) * lam S' i) -
        (100 : ℝ) ^ (-b) *
          ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ b), (s j : ℝ)) -
            (t : ℝ))) ≤
      ∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
        ∑ i : X, ((multisetScaleSlice lam S' j ⊓ Z) i : ℝ) * lam S' i

/-- Definitional expansion of `IsMultisetFeasible`. -/
lemma isMultisetFeasible_def (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (Z : X → ℕ)
    (b : ℤ) (s : ℕ → ℕ) (t : ℕ) (S' : X → ℕ) :
    IsMultisetFeasible τ ℱ lam Z b s t S' ↔
      S' ∈ ℱ ∧
        (∀ j : ℕ, (j : ℤ) ≤ b → multisetScaleCard lam S' j = s j) ∧
        (∀ j : ℕ, (j : ℤ) ≤ b → multisetScaleSlice lam S' j ≤ Z) ∧
        (1 / 100 : ℝ) *
          ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
              ∑ i : X, (multisetScaleSlice lam S' j i : ℝ) * lam S' i) -
            (100 : ℝ) ^ (-b) *
              ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ b), (s j : ℝ)) -
                (t : ℝ))) ≤
          ∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
            ∑ i : X, ((multisetScaleSlice lam S' j ⊓ Z) i : ℝ) * lam S' i := by rfl

/-- A multiset $U : X \to \mathbb{N}$ is an $(S, W)$-fragment at index
$b \in \{-1, 0, \dots, \tau\}$ if $U \le S - W$ (the multiset difference
$(S \setminus W)(i) = \max(S(i) - W(i), 0)$) and there exists a
$(W + U, b, \mathbf{s}(S)_b, |U|)$-feasible witness $S' \in \mathcal{F}$ with respect to disjoint
multiset union `W + U`. -/
def IsMultisetFragment (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (S W : X → ℕ) (b : ℤ)
    (U : X → ℕ) : Prop :=
  U ≤ S - W ∧ -1 ≤ b ∧ b ≤ (τ : ℤ) ∧
    ∃ S' : X → ℕ, IsMultisetFeasible τ ℱ lam (W + U) b (multisetScaleCard lam S) (∑ i : X, U i) S'

/-- Definitional expansion of `IsMultisetFragment`. -/
lemma isMultisetFragment_def (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (S W : X → ℕ)
    (b : ℤ) (U : X → ℕ) :
    IsMultisetFragment τ ℱ lam S W b U ↔
      U ≤ S - W ∧ -1 ≤ b ∧ b ≤ (τ : ℤ) ∧
        ∃ S' : X → ℕ,
          IsMultisetFeasible τ ℱ lam (W + U) b (multisetScaleCard lam S) (∑ i : X, U i) S' := by
  rfl

/-- For every $S \in \mathcal{F}$ with dyadic-100 scales at most $\tau$ on its support, the multiset
difference `S - W` is an $(S, W)$-fragment at index $\tau$. -/
theorem isMultisetFragment_sub {τ : ℕ} {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ} {S : X → ℕ}
    (hS : S ∈ ℱ) (hsc : ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) (W : X → ℕ) :
    IsMultisetFragment τ ℱ lam S W (τ : ℤ) (S - W) := by
  refine ⟨le_rfl, by omega, le_rfl, S, hS, fun _ _ ↦ rfl, fun j _ i ↦
    (multisetScaleSlice_le lam S j i).trans (by simp only [Pi.add_apply, Pi.sub_apply]; omega), ?_⟩
  have hempty : (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (τ : ℤ) + 1 ≤ (j : ℤ)) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
  rw [hempty, filter_range_le_nat le_rfl, Finset.sum_empty, Finset.sum_empty, ← Nat.cast_sum,
    sum_multisetScaleCard_eq_sum hsc]
  have hle : ((∑ i : X, (S - W) i : ℕ) : ℝ) ≤ ((∑ i : X, S i : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _)
  linarith [mul_nonneg (show (0 : ℝ) ≤ (100 : ℝ) ^ (-(τ : ℤ)) by positivity) (sub_nonneg.mpr hle)]

/-- The minimum multiset fragment index $b_T = b(S, W) \in \{-1, 0, \dots, \tau\}$ minimizing $b$
over all $(S, W)$-fragments (defaulting to $\tau$ if none exists). -/
def minMultisetFragmentIndex (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ)
    (S W : X → ℕ) : ℤ := by
  classical
  let B := (Finset.Icc (-1 : ℤ) (τ : ℤ)).filter fun b ↦
    ∃ U : X → ℕ, IsMultisetFragment τ ℱ lam S W b U
  exact if h : B.Nonempty then B.min' h else (τ : ℤ)

/-- A minimum multiset $(S, W)$-fragment $T = T(S, W)$ minimizing first the index $b$ and second the
total size $|T| = \sum_{i \in X} T(i)$ (defaulting to `S - W` if no $(S, W)$-fragment exists). -/
def minMultisetFragment (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ)
    (S W : X → ℕ) : X → ℕ := by
  classical
  let b₀ := minMultisetFragmentIndex τ ℱ lam S W
  exact if h : ∃ k : ℕ, ∃ U : X → ℕ, IsMultisetFragment τ ℱ lam S W b₀ U ∧ ∑ i : X, U i = k then
    (Nat.find_spec h).choose
  else S - W

/-- `minMultisetFragmentIndex` is a lower bound on the index of any multiset $(S, W)$-fragment. -/
theorem minMultisetFragmentIndex_le {τ : ℕ} {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    {S W : X → ℕ} {b : ℤ} {U : X → ℕ} (hfrag : IsMultisetFragment τ ℱ lam S W b U) :
    minMultisetFragmentIndex τ ℱ lam S W ≤ b := by
  classical
  unfold minMultisetFragmentIndex
  let B := (Finset.Icc (-1 : ℤ) (τ : ℤ)).filter fun b' ↦
    ∃ U' : X → ℕ, IsMultisetFragment τ ℱ lam S W b' U'
  have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfrag.2.1, hfrag.2.2.1⟩, U, hfrag⟩
  have hne : B.Nonempty := ⟨b, hbB⟩
  simpa [B, hne] using Finset.min'_le B b hbB

/-- Whenever some multiset $(S, W)$-fragment exists, `minMultisetFragment` is an $(S, W)$-fragment
at index `minMultisetFragmentIndex`. -/
theorem isMultisetFragment_minMultisetFragment {τ : ℕ} {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    {S W : X → ℕ} (hex : ∃ b U, IsMultisetFragment τ ℱ lam S W b U) :
    IsMultisetFragment τ ℱ lam S W
      (minMultisetFragmentIndex τ ℱ lam S W) (minMultisetFragment τ ℱ lam S W) := by
  classical
  obtain ⟨b₁, U₁, hfrag₁⟩ := hex
  let B := (Finset.Icc (-1 : ℤ) (τ : ℤ)).filter fun b' ↦
    ∃ U' : X → ℕ, IsMultisetFragment τ ℱ lam S W b' U'
  have hne : B.Nonempty :=
    ⟨b₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfrag₁.2.1, hfrag₁.2.2.1⟩, U₁, hfrag₁⟩⟩
  have hb₀_eq : minMultisetFragmentIndex τ ℱ lam S W = B.min' hne := by
    unfold minMultisetFragmentIndex; simp [B, hne]
  obtain ⟨_, U₀, hfrag₀⟩ := Finset.mem_filter.mp (Finset.min'_mem B hne)
  have hex_k : ∃ k : ℕ, ∃ U : X → ℕ,
      IsMultisetFragment τ ℱ lam S W (minMultisetFragmentIndex τ ℱ lam S W) U ∧
        ∑ i : X, U i = k := ⟨∑ i : X, U₀ i, U₀, hb₀_eq ▸ hfrag₀, rfl⟩
  unfold minMultisetFragment; simp only [hex_k, ↓reduceDIte]
  exact (Nat.find_spec hex_k).choose_spec.1

/-- `minMultisetFragment` minimizes total size among all multiset $(S, W)$-fragments at
`minMultisetFragmentIndex`. -/
theorem sum_minMultisetFragment_le {τ : ℕ} {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    {S W U : X → ℕ}
    (hfrag : IsMultisetFragment τ ℱ lam S W (minMultisetFragmentIndex τ ℱ lam S W) U) :
    ∑ i : X, minMultisetFragment τ ℱ lam S W i ≤ ∑ i : X, U i := by
  classical
  have hex_k : ∃ k : ℕ, ∃ U' : X → ℕ,
      IsMultisetFragment τ ℱ lam S W (minMultisetFragmentIndex τ ℱ lam S W) U' ∧
        ∑ i : X, U' i = k := ⟨∑ i : X, U i, U, hfrag, rfl⟩
  unfold minMultisetFragment; simp only [hex_k, ↓reduceDIte]
  rw [(Nat.find_spec hex_k).choose_spec.2]
  exact Nat.find_min' hex_k ⟨U, hfrag, rfl⟩

/-- `minMultisetFragment` is always coordinatewise at most the multiset difference `S - W`. -/
theorem minMultisetFragment_le_sub (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ)
    (S W : X → ℕ) : minMultisetFragment τ ℱ lam S W ≤ S - W := by
  classical
  unfold minMultisetFragment; dsimp only; split_ifs with hex
  · exact (Nat.find_spec hex).choose_spec.1.1
  · exact le_rfl

/-- For any witness $S'$ feasible for `W + minMultisetFragment τ ℱ lam S W` at
`minMultisetFragmentIndex`, subtracting $W$ (truncated subtraction on `X → ℕ`) from the multiset
union $\bigvee_{j \le b_T} S'_j$ (`Finset.sup`) recovers `minMultisetFragment` exactly. -/
theorem sup_multisetScaleSlice_sub_eq_minMultisetFragment {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W S' : X → ℕ}
    (hex : ∃ b U, IsMultisetFragment τ ℱ lam S W b U)
    (hfeas : IsMultisetFeasible τ ℱ lam (W + minMultisetFragment τ ℱ lam S W)
      (minMultisetFragmentIndex τ ℱ lam S W) (multisetScaleCard lam S)
      (∑ i : X, minMultisetFragment τ ℱ lam S W i) S') :
    ((Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W)).sup
        (multisetScaleSlice lam S') - W =
      minMultisetFragment τ ℱ lam S W := by
  classical
  have hfragT := isMultisetFragment_minMultisetFragment hex
  set T := minMultisetFragment τ ℱ lam S W
  set b_T := minMultisetFragmentIndex τ ℱ lam S W
  set J_lo := (Finset.range (τ + 1)).filter fun j : ℕ ↦ (j : ℤ) ≤ b_T
  apply le_antisymm
  · intro x
    have hle : J_lo.sup (multisetScaleSlice lam S') x ≤ (W + T) x := by
      rw [Finset.sup_apply]
      exact Finset.sup_le fun j hj ↦ hfeas.2.2.1 j (Finset.mem_filter.mp hj).2 x
    simp only [Pi.sub_apply, Pi.add_apply] at hle ⊢; omega
  · intro x
    by_contra hnot
    have hlt : J_lo.sup (multisetScaleSlice lam S') x - W x < T x :=
      Nat.lt_of_not_ge (by simpa only [Pi.sub_apply] using hnot)
    have hTx_pos : 1 ≤ T x := Nat.pos_of_ne_zero (by omega)
    have hM_le : J_lo.sup (multisetScaleSlice lam S') x ≤ W x + (T x - 1) := by
      revert hlt hTx_pos
      generalize J_lo.sup (multisetScaleSlice lam S') x = m, W x = w, T x = t; omega
    have hsumT' := sum_decCoord_add_one hTx_pos
    have hfragT' : IsMultisetFragment τ ℱ lam S W b_T (decCoord T x) := by
      refine ⟨(decCoord_le T x).trans hfragT.1, hfragT.2.1, hfragT.2.2.1, S',
        hfeas.1, hfeas.2.1, fun j hj y ↦ ?_, ?_⟩
      · by_cases hy : y = x
        · rw [hy, Pi.add_apply, decCoord_self]
          have hj_mem : j ∈ J_lo :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hfragT.2.2.1; omega), hj⟩
          exact ((Finset.sup_apply J_lo (multisetScaleSlice lam S') x).symm ▸
            Finset.le_sup (f := fun k ↦ multisetScaleSlice lam S' k x) hj_mem).trans hM_le
        · rw [Pi.add_apply, decCoord_of_ne T hy]; exact hfeas.2.2.1 j hj y
      · let J_hi := (Finset.range (τ + 1)).filter fun j : ℕ ↦ b_T + 1 ≤ (j : ℤ)
        let d : ℕ → ℝ := fun j ↦
          ((multisetScaleSlice lam S' j ⊓ (W + T)) x : ℝ) -
            ((multisetScaleSlice lam S' j ⊓ (W + decCoord T x)) x : ℝ)
        have hd_eq : ∀ j : ℕ,
            ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + T)) i : ℝ) * lam S' i -
              ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + decCoord T x)) i : ℝ) * lam S' i =
              d j * (100 : ℝ) ^ (-(j : ℤ)) := fun j ↦ by
          rw [sum_multisetScaleSlice_inf_mul, sum_multisetScaleSlice_inf_mul, ← sub_mul,
            ← Finset.sum_sub_distrib, Finset.sum_eq_single x (fun i _ hne ↦ by
              simp [decCoord_of_ne T hne]) fun h ↦ False.elim (h (Finset.mem_univ x))]
        have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ sub_nonneg.mpr (Nat.cast_le.mpr
          (inf_le_inf_left _ (add_le_add_right (decCoord_le T x) W) x))
        have hd_le_one : ∀ j, d j ≤ 1 := fun j ↦ by
          have hnat : (multisetScaleSlice lam S' j ⊓ (W + T)) x ≤
              (multisetScaleSlice lam S' j ⊓ (W + decCoord T x)) x + 1 := by
            simp only [Pi.inf_apply, Pi.add_apply, decCoord_self]
            revert hTx_pos; generalize multisetScaleSlice lam S' j x = a, W x = w, T x = t; omega
          have hcast : ((multisetScaleSlice lam S' j ⊓ (W + T)) x : ℝ) ≤
              ((multisetScaleSlice lam S' j ⊓ (W + decCoord T x)) x : ℝ) + 1 := by
            exact_mod_cast hnat
          dsimp only [d]; linarith
        have hsum_d : ∑ j ∈ J_hi, d j ≤ 1 := by
          by_cases hex_hi : ∃ j₀ ∈ J_hi, multisetScaleSlice lam S' j₀ x ≠ 0
          · obtain ⟨j₀, hj₀, hxj₀⟩ := hex_hi
            rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_) fun h ↦ False.elim (h hj₀)]
            · exact hd_le_one j₀
            · have hinf := congrFun (inf_multisetScaleSlice_eq_zero lam S' hjne) x
              have h0 : multisetScaleSlice lam S' j x = 0 := by
                simp only [Pi.inf_apply, Pi.zero_apply] at hinf; omega
              simp only [d, Pi.inf_apply, h0, Nat.zero_min, sub_self]
          · push Not at hex_hi
            rw [Finset.sum_eq_zero fun j hj ↦ by
              simp only [d, Pi.inf_apply, hex_hi j hj, Nat.zero_min, sub_self]]
            norm_num
        have hdiff_le : ∑ j ∈ J_hi,
            (∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + T)) i : ℝ) * lam S' i -
              ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + decCoord T x)) i : ℝ) * lam S' i) ≤
            (100 : ℝ) ^ (-(b_T + 1)) := by
          calc ∑ j ∈ J_hi, _
              = ∑ j ∈ J_hi, d j * (100 : ℝ) ^ (-(j : ℤ)) := Finset.sum_congr rfl fun j _ ↦ hd_eq j
            _ ≤ ∑ j ∈ J_hi, d j * (100 : ℝ) ^ (-(b_T + 1)) := Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_left
                  (hundred_neg_zpow_antitone (Finset.mem_filter.mp hj).2) (hd_nn j)
            _ = (∑ j ∈ J_hi, d j) * (100 : ℝ) ^ (-(b_T + 1)) := (Finset.sum_mul _ _ _).symm
            _ ≤ (100 : ℝ) ^ (-(b_T + 1)) := by
                simpa using mul_le_mul_of_nonneg_right hsum_d (by positivity)
        rw [Finset.sum_sub_distrib] at hdiff_le
        have hz_bT : (100 : ℝ) ^ (-b_T) = 100 * (100 : ℝ) ^ (-(b_T + 1)) := by
          rw [show -b_T = 1 + (-(b_T + 1)) by omega, zpow_add₀ (by norm_num), zpow_one]
        have hsum_real : ((∑ i : X, T i : ℕ) : ℝ) = ((∑ i : X, decCoord T x i : ℕ) : ℝ) + 1 := by
          exact_mod_cast hsumT'.symm
        have hfeas2 := hfeas.2.2.2
        change (1 / 100 : ℝ) * ((∑ j ∈ J_hi, _) - _) ≤ ∑ j ∈ J_hi, _ at hfeas2 ⊢
        rw [hsum_real, hz_bT] at hfeas2; rw [hz_bT]; linarith
    have hmin : ∑ i : X, T i ≤ ∑ i : X, decCoord T x i := sum_minMultisetFragment_le hfragT'
    omega

/-- At every coordinate $x$ where `minMultisetFragment τ ℱ lam S W x > 0`, adding $W(x)$
recovers $(\bigvee_{j \le b_T} S'_j)(x)$ and $W(x) < (\bigvee_{j \le b_T} S'_j)(x)$. -/
theorem add_minMultisetFragment_eq_sup_of_pos {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W S' : X → ℕ} {x : X}
    (hex : ∃ b U, IsMultisetFragment τ ℱ lam S W b U)
    (hfeas : IsMultisetFeasible τ ℱ lam (W + minMultisetFragment τ ℱ lam S W)
      (minMultisetFragmentIndex τ ℱ lam S W) (multisetScaleCard lam S)
      (∑ i : X, minMultisetFragment τ ℱ lam S W i) S')
    (hx : 0 < minMultisetFragment τ ℱ lam S W x) :
    W x + minMultisetFragment τ ℱ lam S W x =
      ((Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W)).sup
        (multisetScaleSlice lam S') x ∧
      W x <
        ((Finset.range (τ + 1)).filter
          (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W)).sup
          (multisetScaleSlice lam S') x := by
  have hsub := congrFun (sup_multisetScaleSlice_sub_eq_minMultisetFragment hex hfeas) x
  rw [Pi.sub_apply] at hsub; omega

/-- For any feasible witness $S'$ at `minMultisetFragmentIndex`, every coordinate $x$ with
`minMultisetFragment τ ℱ lam S W x > 0` satisfies $W(x) < S'(x)$. -/
theorem lt_of_minMultisetFragment_pos {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W S' : X → ℕ} {x : X}
    (hex : ∃ b U, IsMultisetFragment τ ℱ lam S W b U)
    (hfeas : IsMultisetFeasible τ ℱ lam (W + minMultisetFragment τ ℱ lam S W)
      (minMultisetFragmentIndex τ ℱ lam S W) (multisetScaleCard lam S)
      (∑ i : X, minMultisetFragment τ ℱ lam S W i) S')
    (hx : 0 < minMultisetFragment τ ℱ lam S W x) :
    W x < S' x := by
  refine (add_minMultisetFragment_eq_sup_of_pos hex hfeas hx).2.trans_le ?_
  rw [Finset.sup_apply]; exact Finset.sup_le fun j _ ↦ multisetScaleSlice_le lam S' j x

private lemma multiset_fragment_drop_index {τ B b' : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W S' : X → ℕ} (hb'B : b' ≤ B) (hBτ : B ≤ τ)
    (hfragT : IsMultisetFragment τ ℱ lam S W (B : ℤ) (minMultisetFragment τ ℱ lam S W))
    (hfeas : IsMultisetFeasible τ ℱ lam (W + minMultisetFragment τ ℱ lam S W) (B : ℤ)
      (multisetScaleCard lam S) (∑ i : X, minMultisetFragment τ ℱ lam S W i) S')
    (T_slice : ℕ → X → ℕ) (hT_slice : ∀ j, T_slice j = multisetScaleSlice lam S' j - W)
    (hobsT : ∑ j ∈ Finset.range (B + 1), multisetScaleSlice lam S' j - W =
      minMultisetFragment τ ℱ lam S W)
    (hT'_le_T : ∑ j ∈ Finset.range b', T_slice j ≤ minMultisetFragment τ ℱ lam S W)
    (hT'_le_s : ((∑ i : X, (∑ j ∈ Finset.range b', T_slice j) i : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range b', (multisetScaleCard lam S j : ℝ))
    (hT'_le_T_sum : ((∑ i : X, (∑ j ∈ Finset.range b', T_slice j) i : ℕ) : ℝ) ≤
      ((∑ i : X, minMultisetFragment τ ℱ lam S W i : ℕ) : ℝ))
    (hlbW : (1 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B,
        (multisetScaleCard lam S j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ≤
      ∑ j ∈ Finset.Icc b' B,
        ∑ i : X, ((multisetScaleSlice lam S' j ⊓
          (W + ∑ k ∈ Finset.range b', T_slice k)) i : ℝ) * lam S' i) :
    IsMultisetFragment τ ℱ lam S W ((b' : ℤ) - 1) (∑ j ∈ Finset.range b', T_slice j) := by
  set T := minMultisetFragment τ ℱ lam S W
  let s := multisetScaleCard lam S
  set T' : X → ℕ := ∑ j ∈ Finset.range b', T_slice j
  refine ⟨hT'_le_T.trans hfragT.1, by omega, by omega, S', hfeas.1,
    fun j hj ↦ hfeas.2.1 j (by omega), fun j hj x ↦ ?_, ?_⟩
  · have hleT' : multisetScaleSlice lam S' j x - W x ≤ T' x := by
      have hts : T_slice j x = multisetScaleSlice lam S' j x - W x := by rw [hT_slice j]; rfl
      rw [← hts]; simp only [T', Finset.sum_apply]
      exact Finset.single_le_sum (f := fun k ↦ T_slice k x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact tsub_le_iff_left.mp hleT'
  · let J_hiB := (Finset.range (τ + 1)).filter fun j : ℕ ↦ (B : ℤ) + 1 ≤ (j : ℤ)
    let J_hib' := (Finset.range (τ + 1)).filter fun j : ℕ ↦ ((b' : ℤ) - 1) + 1 ≤ (j : ℤ)
    have hpart_hi : J_hib' = Finset.Icc b' B ∪ J_hiB := by
      ext j; simp only [J_hib', J_hiB, Finset.mem_filter, Finset.mem_range,
        Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_hi : Disjoint (Finset.Icc b' B) J_hiB :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hhi_eq : ∀ j ∈ J_hiB,
        multisetScaleSlice lam S' j ⊓ (W + T') =
          multisetScaleSlice lam S' j ⊓ (W + T) := fun j hj ↦ by
      have hjB : B + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
      ext x; simp only [Pi.inf_apply, Pi.add_apply]
      by_cases hxj : multisetScaleSlice lam S' j x = 0
      · rw [hxj, Nat.zero_min, Nat.zero_min]
      · have hTx0 : T x = 0 := by
          have hTx := congrFun hobsT.symm x
          have hzero : ∀ k ∈ Finset.range (B + 1), multisetScaleSlice lam S' k x = 0 :=
            fun k hk ↦ by
              have hinf := congrFun (inf_multisetScaleSlice_eq_zero lam S' (j₁ := k) (j₂ := j)
                (by have := Finset.mem_range.mp hk; omega)) x
              simp only [Pi.inf_apply, Pi.zero_apply] at hinf; omega
          change T x = (∑ j ∈ Finset.range (B + 1), multisetScaleSlice lam S' j - W) x at hTx
          rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero hzero, Nat.zero_sub] at hTx
          exact hTx
        rw [hTx0, Nat.eq_zero_of_le_zero ((hT'_le_T x).trans hTx0.le)]
    have hsum_inter : ∑ j ∈ J_hib',
        ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + T')) i : ℝ) * lam S' i =
        ∑ j ∈ Finset.Icc b' B,
          ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + T')) i : ℝ) * lam S' i +
        ∑ j ∈ J_hiB,
          ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + T)) i : ℝ) * lam S' i := by
      rw [hpart_hi, Finset.sum_union hdisj_hi]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hhi_eq j hj]
    have hsum_full : ∑ j ∈ J_hib', ∑ i : X, (multisetScaleSlice lam S' j i : ℝ) * lam S' i =
        ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) +
        ∑ j ∈ J_hiB, ∑ i : X, (multisetScaleSlice lam S' j i : ℝ) * lam S' i := by
      rw [hpart_hi, Finset.sum_union hdisj_hi]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sum_multisetScaleSlice_mul,
        hfeas.2.1 j (by have := (Finset.mem_Icc.mp hj).2; omega)]
    have hsplit_s : ∑ j ∈ Finset.range (B + 1), (s j : ℝ) =
        ∑ j ∈ Finset.range b', (s j : ℝ) + ∑ j ∈ Finset.Icc b' B, (s j : ℝ) := by
      rw [show Finset.range (B + 1) = Finset.range b' ∪ Finset.Icc b' B by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega)]
    obtain ⟨hdag1, hdag2⟩ := tail_scale_sum_bounds hb'B hT'_le_s hT'_le_T_sum
    have hz_b' : (100 : ℝ) ^ (-((b' : ℤ) - 1)) = 100 * (100 : ℝ) ^ (-(b' : ℤ)) := by
      rw [show -((b' : ℤ) - 1) = 1 + (-(b' : ℤ)) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hz_B : (100 : ℝ) ^ (-(B : ℤ)) = 100 * (100 : ℝ) ^ (-((B : ℤ) + 1)) := by
      rw [show -(B : ℤ) = 1 + (-((B : ℤ) + 1)) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hfeas2 := hfeas.2.2.2
    rw [filter_range_le_nat hBτ, hsplit_s] at hfeas2
    change _ ≤ ∑ j ∈ J_hib', _
    rw [filter_range_le_pred_nat (hb'B.trans hBτ), hsum_full, hsum_inter, hz_b']
    change (1 / 100 : ℝ) * ((∑ j ∈ J_hiB, _) - _) ≤ ∑ j ∈ J_hiB, _ at hfeas2
    dsimp only [T, s] at hdag1 hdag2 hsplit_s hlbW ⊢; rw [hz_B] at hfeas2; linarith

/-- Size lower bound $|T| \ge \frac{9}{10} \sum_{j \le b_T} s_j$ on `minMultisetFragment`
whenever a feasible witness $S'$ exists at `minMultisetFragmentIndex`. -/
theorem nine_tenths_sum_le_sum_minMultisetFragment {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W S' : X → ℕ}
    (hex : ∃ b U, IsMultisetFragment τ ℱ lam S W b U)
    (hfeas : IsMultisetFeasible τ ℱ lam (W + minMultisetFragment τ ℱ lam S W)
      (minMultisetFragmentIndex τ ℱ lam S W) (multisetScaleCard lam S)
      (∑ i : X, minMultisetFragment τ ℱ lam S W i) S') :
    (9 / 10 : ℝ) *
        ∑ j ∈ (Finset.range (τ + 1)).filter
          (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W),
          (multisetScaleCard lam S j : ℝ) ≤
      (∑ i : X, minMultisetFragment τ ℱ lam S W i : ℝ) := by
  have hfragT := isMultisetFragment_minMultisetFragment hex
  have hobsT_raw := sup_multisetScaleSlice_sub_eq_minMultisetFragment hex hfeas
  set T := minMultisetFragment τ ℱ lam S W
  set s := multisetScaleCard lam S
  by_cases hb_neg : minMultisetFragmentIndex τ ℱ lam S W < 0
  · have hempty : (Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · push Not at hb_neg
    obtain ⟨B, hbB⟩ := Int.eq_ofNat_of_zero_le hb_neg
    have hBτ : B ≤ τ := by have := hfragT.2.2.1; omega
    have hlow_eq : (Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W) = Finset.range (B + 1) := by
      rw [hbB]; exact filter_range_le_nat hBτ
    rw [hlow_eq]
    have hobsT : ∑ j ∈ Finset.range (B + 1), multisetScaleSlice lam S' j - W = T := by
      rw [← sup_multisetScaleSlice_eq_sum, ← hlow_eq]; exact hobsT_raw
    let T_slice : ℕ → X → ℕ := fun j ↦ multisetScaleSlice lam S' j - W
    have hT_eq : ∑ j ∈ Finset.range (B + 1), T_slice j = T := by
      ext x; rw [Finset.sum_apply, ← hobsT, Pi.sub_apply, Finset.sum_apply]
      by_cases hex_j : ∃ j₀ ∈ Finset.range (B + 1), multisetScaleSlice lam S' j₀ x ≠ 0
      · obtain ⟨j₀, hj₀, hxj₀⟩ := hex_j
        have hother : ∀ k ∈ Finset.range (B + 1), k ≠ j₀ → multisetScaleSlice lam S' k x = 0 :=
          fun k _ hne ↦ by
            have hinf := congrFun (inf_multisetScaleSlice_eq_zero lam S' hne) x
            simp only [Pi.inf_apply, Pi.zero_apply] at hinf; omega
        rw [Finset.sum_eq_single j₀
          (fun k hk hne ↦ by simp only [T_slice, Pi.sub_apply, hother k hk hne, Nat.zero_sub])
          (fun h ↦ False.elim (h hj₀)),
          Finset.sum_eq_single j₀ hother (fun h ↦ False.elim (h hj₀))]
        rfl
      · push Not at hex_j
        rw [Finset.sum_eq_zero hex_j, Nat.zero_sub, Finset.sum_eq_zero fun j hj ↦ by
          simp only [T_slice, Pi.sub_apply, hex_j j hj, Nat.zero_sub]]
    have hT_sum : ∑ i : X, T i = ∑ j ∈ Finset.range (B + 1), ∑ i : X, T_slice j i := by
      conv_lhs => rw [← hT_eq]
      simp_rw [Finset.sum_apply]; exact Finset.sum_comm
    have hslice_split : ∀ j ≤ B,
        (∑ i : X, (multisetScaleSlice lam S' j ⊓ W) i) + (∑ i : X, T_slice j i) = s j := by
      intro j hj
      rw [← Finset.sum_add_distrib, ← hfeas.2.1 j (by omega), multisetScaleCard_def]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [T_slice, Pi.inf_apply, Pi.sub_apply]; omega
    by_contra hlt_all; push Not at hlt_all
    have hex_b' : ∃ b' ≤ B, ∑ j ∈ Finset.Icc b' B, (100 : ℝ) ^ (-(j : ℤ)) *
        ((∑ i : X, T_slice j i : ℝ) - (9 / 10 : ℝ) * (s j : ℝ)) < 0 := by
      by_contra hge; push Not at hge
      have hnn := sum_nonneg_of_tail_weighted_nonneg hge
      simp_rw [← Nat.cast_sum] at hnn
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← hT_sum, Nat.cast_sum] at hnn
      linarith
    obtain ⟨b', hb'B, hub'⟩ := hex_b'
    let T' : X → ℕ := ∑ j ∈ Finset.range b', T_slice j
    have hT'_sum : ∑ i : X, T' i = ∑ j ∈ Finset.range b', ∑ i : X, T_slice j i := by
      simp_rw [T', Finset.sum_apply]; exact Finset.sum_comm
    have hT'_le_T : T' ≤ T := fun x ↦ by
      rw [← hT_eq]; simp only [T', Finset.sum_apply]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hT'_le_s : ((∑ i : X, T' i : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range b', (s j : ℝ) := by
      rw [hT'_sum, Nat.cast_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have := hslice_split j (by have := Finset.mem_range.mp hj; omega)
      exact_mod_cast (by omega : ∑ i : X, T_slice j i ≤ s j)
    have hT'_le_T_sum : ((∑ i : X, T' i : ℕ) : ℝ) ≤ ((∑ i : X, T i : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum fun i _ ↦ hT'_le_T i
    have hlbW : (1 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ≤
        ∑ j ∈ Finset.Icc b' B,
          ∑ i : X, ((multisetScaleSlice lam S' j ⊓ (W + T')) i : ℝ) * lam S' i := by
      have h1 : (1 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ≤
          ∑ j ∈ Finset.Icc b' B,
            (∑ i : X, (multisetScaleSlice lam S' j ⊓ W) i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
        have hEqW : ∀ j ∈ Finset.Icc b' B,
            (∑ i : X, (multisetScaleSlice lam S' j ⊓ W) i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) =
              (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
                (∑ i : X, T_slice j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := fun j hj ↦ by
          have hsp : (∑ i : X, ((multisetScaleSlice lam S' j ⊓ W) i : ℝ)) +
              (∑ i : X, (T_slice j i : ℝ)) = (s j : ℝ) := by
            rw [← Nat.cast_sum, ← Nat.cast_sum]
            exact_mod_cast hslice_split j (Finset.mem_Icc.mp hj).2
          linarith [congrArg (· * (100 : ℝ) ^ (-(j : ℤ))) hsp]
        have hcongr : ∑ j ∈ Finset.Icc b' B, (100 : ℝ) ^ (-(j : ℤ)) *
            ((∑ i : X, T_slice j i : ℝ) - (9 / 10 : ℝ) * (s j : ℝ)) =
            ∑ j ∈ Finset.Icc b' B, (∑ i : X, T_slice j i : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
            (9 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hEqW, Finset.sum_sub_distrib]; linarith
      refine h1.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [sum_multisetScaleSlice_inf_mul]
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact Nat.cast_le.mpr (by simp only [Pi.inf_apply, Pi.add_apply]; omega)
    have hfragT' := multiset_fragment_drop_index hb'B hBτ (hbB ▸ hfragT) (hbB ▸ hfeas) T_slice
      (fun _ ↦ rfl) hobsT hT'_le_T hT'_le_s hT'_le_T_sum hlbW
    have := minMultisetFragmentIndex_le hfragT'; omega

/-- When every $S' \in \mathcal{F}$ has nonnegative dyadic-100 weights at scales at most $\tau$ on
its support, total weight at least $100^{-4}$, and $\sum_{i \in X} W(i) \lambda^{S'}(i) < 10^{-10}$,
the minimum fragment index of every $S \in \mathcal{F}$ against $W$ is nonnegative. -/
theorem minMultisetFragmentIndex_nonneg_of_bad {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W : X → ℕ} (hS : S ∈ ℱ)
    (hsc : ∀ S' ∈ ℱ, ∀ i, S' i ≠ 0 → ∃ j ≤ τ, lam S' i = (100 : ℝ) ^ (-(j : ℤ)))
    (hnn : ∀ S' ∈ ℱ, ∀ i, 0 ≤ lam S' i)
    (hlb : ∀ S' ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S' i : ℝ) * lam S' i)
    (hbad : ∀ S' ∈ ℱ, ∑ i : X, (W i : ℝ) * lam S' i < (10 : ℝ) ^ (-10 : ℤ)) :
    0 ≤ minMultisetFragmentIndex τ ℱ lam S W := by
  have hex : ∃ b U, IsMultisetFragment τ ℱ lam S W b U :=
    ⟨(τ : ℤ), S - W, isMultisetFragment_sub hS (hsc S hS) W⟩
  have hfrag := isMultisetFragment_minMultisetFragment hex
  by_contra hlt
  have hb_eq : minMultisetFragmentIndex τ ℱ lam S W = -1 := by have := hfrag.2.1; omega
  obtain ⟨S', hfeas⟩ := hfrag.2.2.2
  have hlow : (Finset.range (τ + 1)).filter
      (fun j : ℕ ↦ (j : ℤ) ≤ minMultisetFragmentIndex τ ℱ lam S W) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
  have hhi : (Finset.range (τ + 1)).filter
      (fun j : ℕ ↦ minMultisetFragmentIndex τ ℱ lam S W + 1 ≤ (j : ℤ)) = Finset.range (τ + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
  have hT_zero : minMultisetFragment τ ℱ lam S W = 0 := by
    have hobs := sup_multisetScaleSlice_sub_eq_minMultisetFragment hex hfeas
    rw [hlow, Finset.sup_empty] at hobs
    exact hobs.symm.trans (by ext i; simp)
  have hfeas2 := hfeas.2.2.2
  rw [hlow, hhi, hT_zero, add_zero, Finset.sum_empty, sum_multisetScaleSlice_inf_mul_eq
    (hsc S' hfeas.1) W] at hfeas2
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, sub_zero, mul_zero] at hfeas2
  have hfull_eq := sum_multisetScaleSlice_inf_mul_eq (hsc S' hfeas.1) S'
  simp_rw [inf_of_le_left (multisetScaleSlice_le lam S' _), inf_idem] at hfull_eq
  rw [hfull_eq] at hfeas2
  have hinf_le_W : ∑ i : X, ((S' ⊓ W) i : ℝ) * lam S' i ≤ ∑ i : X, (W i : ℝ) * lam S' i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (inf_le_right (a := S') (b := W) i)) (hnn S' hfeas.1 i)
  linarith [hlb S' hfeas.1, hbad S' hfeas.1, hinf_le_W,
    show (100 : ℝ) ^ (-4 : ℤ) = 100 * (10 : ℝ) ^ (-10 : ℤ) by norm_num]

/-- Minimality forces $s_b > 0$ whenever `minMultisetFragmentIndex` equals $b \ge 0$. -/
theorem multisetScaleCard_pos_of_minMultisetFragmentIndex_eq {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {S W : X → ℕ} {b : ℕ}
    (hex : ∃ b₀ U, IsMultisetFragment τ ℱ lam S W b₀ U)
    (hb : minMultisetFragmentIndex τ ℱ lam S W = (b : ℤ)) :
    0 < multisetScaleCard lam S b := by
  by_contra h0
  have hsb0 : multisetScaleCard lam S b = 0 := by omega
  have hfrag := isMultisetFragment_minMultisetFragment hex
  obtain ⟨S', hfeas⟩ := hfrag.2.2.2
  have hobs := sup_multisetScaleSlice_sub_eq_minMultisetFragment hex hfeas
  set T := minMultisetFragment τ ℱ lam S W
  have hbτ : b ≤ τ := by have := hfrag.2.2.1; omega
  have hS'b_zero : multisetScaleSlice lam S' b = 0 := by
    ext i
    exact Finset.sum_eq_zero_iff.mp ((hfeas.2.1 b (by omega)).trans hsb0) i (Finset.mem_univ i)
  have hT_le : ((∑ i : X, T i : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range b, (multisetScaleCard lam S j : ℝ) := by
    rw [hb, filter_range_le_nat hbτ] at hobs
    have hle : ∑ i : X, T i ≤ ∑ j ∈ Finset.range (b + 1), multisetScaleCard lam S j := by
      calc ∑ i : X, T i
          ≤ ∑ i : X, (Finset.range (b + 1)).sup (multisetScaleSlice lam S') i := by
            rw [← hobs]
            exact Finset.sum_le_sum fun i _ ↦ by simp only [Pi.sub_apply]; exact Nat.sub_le _ _
        _ = ∑ j ∈ Finset.range (b + 1), multisetScaleCard lam S' j :=
            sum_sup_multisetScaleSlice _ lam S'
        _ = ∑ j ∈ Finset.range (b + 1), multisetScaleCard lam S j :=
            Finset.sum_congr rfl fun j hj ↦ hfeas.2.1 j
              (by rw [hb]; have := Finset.mem_range.mp hj; omega)
    rw [Finset.sum_range_succ, hsb0, add_zero] at hle; exact_mod_cast hle
  have hfrag' : IsMultisetFragment τ ℱ lam S W ((b : ℤ) - 1) T := by
    refine ⟨hfrag.1, by omega, by omega, S', hfeas.1,
      fun j hj ↦ hfeas.2.1 j (by omega), fun j hj ↦ hfeas.2.2.1 j (by omega), ?_⟩
    have hfeas2 := hfeas.2.2.2
    rw [hb, filter_range_le_nat hbτ, Finset.sum_range_succ, hsb0, Nat.cast_zero, add_zero] at hfeas2
    have hhi_eq : (Finset.range (τ + 1)).filter (fun j : ℕ ↦ ((b : ℤ) - 1) + 1 ≤ (j : ℤ)) =
        insert b ((Finset.range (τ + 1)).filter (fun j : ℕ ↦ (b : ℤ) + 1 ≤ (j : ℤ))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    have hb_not : b ∉ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (b : ℤ) + 1 ≤ (j : ℤ)) := by simp
    have hb_inf : multisetScaleSlice lam S' b ⊓ (W + T) = 0 := by rw [hS'b_zero]; ext i; simp
    rw [filter_range_le_pred_nat hbτ, hhi_eq, Finset.sum_insert hb_not, Finset.sum_insert hb_not,
      hb_inf, hS'b_zero]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hmul_le := mul_le_mul_of_nonneg_right
      (hundred_neg_zpow_antitone (a := (b : ℤ) - 1) (b := (b : ℤ)) (by omega))
      (sub_nonneg.mpr hT_le)
    linarith
  have := minMultisetFragmentIndex_le hfrag'; omega

end MultisetFragments

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section NontrivialWitnesses

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `IsMultisetFragment` with genuine
multiplicity $S(0) = 2 > 1$ against $W(0) = 1$, leaving residual fragment $U(0) = 1$. -/
theorem isMultisetFragment_double_fin_two :
    IsMultisetFragment 0 ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))
      (fun _ _ ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      0
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0) := by
  have hsub : ((fun i : Fin 2 ↦ if i = 0 then 2 else 0) -
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) =
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0) := by ext i; fin_cases i <;> rfl
  simpa only [hsub, Nat.cast_zero] using isMultisetFragment_sub (τ := 0)
    (ℱ := ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))) (lam := fun _ _ ↦ 1)
    (Set.mem_singleton _) (fun _ _ ↦ ⟨0, le_rfl, by norm_num⟩)
    (fun i : Fin 2 ↦ if i = 0 then 1 else 0)

/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `IsMultisetFragment`: even though
$W(0) = 1 > 0$, multiplicity $S(0) = 2$ prevents $U = 0$ from being an $(S, W)$-fragment at
index $b = 0$. -/
theorem not_isMultisetFragment_zero_fin_two :
    ¬ IsMultisetFragment 0 ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))
      (fun _ _ ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      0
      0 := by
  rintro ⟨-, -, -, S', hS', -, hle, -⟩
  rw [Set.mem_singleton_iff] at hS'; subst hS'
  have h0 := hle 0 le_rfl (0 : Fin 2)
  norm_num [multisetScaleSlice_apply] at h0

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `IsMultisetFeasible` with multiplicity
$S'(0) = 2$ and residual size $t = 1$. -/
theorem isMultisetFeasible_double_fin_two :
    IsMultisetFeasible 0 ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))
      (fun _ _ ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
      0
      (fun j ↦ if j = 0 then 2 else 0)
      1
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0) := by
  obtain ⟨-, -, -, S', hfeas⟩ := isMultisetFragment_double_fin_two
  rcases Set.mem_singleton_iff.mp hfeas.1 with rfl
  have hadd : ((fun i : Fin 2 ↦ if i = 0 then 1 else 0) +
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) =
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0) := by ext i; fin_cases i <;> rfl
  have hsumU : (∑ i : Fin 2, if i = 0 then 1 else 0) = 1 := by decide
  have hcard0 : multisetScaleCard (fun _ _ ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0) 0 = 2 := by
    rw [multisetScaleCard_def, Fin.sum_univ_two]; norm_num [multisetScaleSlice_apply]
  rw [hadd, hsumU] at hfeas
  refine ⟨hfeas.1, fun j hj ↦ ?_, hfeas.2.2.1, ?_⟩
  · obtain rfl : j = 0 := by omega
    simp [hcard0]
  · have hflt : (Finset.range (0 + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ 0) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    have hfeas2 := hfeas.2.2.2; rw [hflt] at hfeas2 ⊢; simpa [hcard0] using hfeas2

/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `IsMultisetFeasible`: a target multiset
$Z$ with multiplicity $Z(0) = 1$ cannot accommodate a feasible witness $S'$ with $S'(0) = 2$ at
scale $b = 0$. -/
theorem not_isMultisetFeasible_double_single_fin_two :
    ¬ IsMultisetFeasible 0 ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))
      (fun _ _ ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      0
      (fun j ↦ if j = 0 then 2 else 0)
      0
      (fun i : Fin 2 ↦ if i = 0 then 2 else 0) := by
  rintro ⟨-, -, hle, -⟩
  have h0 := hle 0 le_rfl (0 : Fin 2)
  norm_num [multisetScaleSlice_apply] at h0

end NontrivialWitnesses

end Papers.arxiv_2204_10309
