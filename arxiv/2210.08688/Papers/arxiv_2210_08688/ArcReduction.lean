module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_08688.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Arc-Equation Infrastructure and Matrix Reduction via Rational Stacks

This module provides the shared integer-scaled arc-equation API, centered open-arc function
constructions, and the matrix-reduction theorem for rational stacks:

- **Open-arc and centered arc-function API (`isOpenArcOfLen_symm_center`,
  `isOpenArcOfLen_of_symm_center`, `centeredArcFun`)**: symmetric-center representation of open
  arcs of length $\delta$ in $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ and explicit construction of
  centered $\gamma$-arc functions together with their scaling and evaluation bounds.
- **Stack layer unions and integer-scaled arc equations (`stackLayerUnion`,
  `arcSolverIntScale`, `arcSolverScaledFamily`, `arcEquationOnFamily`,
  `arcEquationOnScaledRatFamily`)**: bridges between rational sequence families
  $\mathcal{A}, \mathcal{C} \subseteq (\mathbb{Q}^{(\kappa)})^{\mathbb{N}}$ and integer-scaled
  arc equations over a rational stack.
- **Matrix reduction of arc equations (`prop_arcEquation_reduction`,
  `prop_arcEquation_reduction_exact`)**: given rational sequence families $\mathcal{A}, \mathcal{C}$
  cleared to integer sequences by $K_n$ on $S.A$ and transition matrices $\mathcal{M}, \mathcal{N}$
  over $\mathbb{Z}$ expressing each $f \in \mathcal{A}$ in terms of $\mathcal{C}$ and conversely
  (up to $T^2$), solving the reduced $\varepsilon$-arc problem for $K \cdot \mathcal{C}$ produces
  $n$-solutions for the original $\delta$-arc problem for $K \cdot \mathcal{A}$.

## Main declarations

- `Papers.arxiv_2210_08688.isOpenArcOfLen_symm_center`,
  `Papers.arxiv_2210_08688.isOpenArcOfLen_of_symm_center`,
  `Papers.arxiv_2210_08688.centeredArcFun`,
  `Papers.arxiv_2210_08688.centeredArcFun_apply_of_mem`,
  `Papers.arxiv_2210_08688.centeredArcFun_apply_of_notMem`,
  `Papers.arxiv_2210_08688.centeredArcFun_support`,
  `Papers.arxiv_2210_08688.centeredArcFun_isDelta`,
  `Papers.arxiv_2210_08688.centeredArcFun_scale_apply_of_mem`,
  `Papers.arxiv_2210_08688.centeredArcFun_eval_subset_Icc`
- `Papers.arxiv_2210_08688.stackLayerUnion`, `Papers.arxiv_2210_08688.mem_stackLayerUnion_iff`,
  `Papers.arxiv_2210_08688.arcSolverIntScale`,
  `Papers.arxiv_2210_08688.arcSolverIntScale_apply`,
  `Papers.arxiv_2210_08688.arcSolverIntScale_eq_of_intToRatFinsupp`,
  `Papers.arxiv_2210_08688.arcSolverScaledFamily`,
  `Papers.arxiv_2210_08688.mem_arcSolverScaledFamily_iff`,
  `Papers.arxiv_2210_08688.arcEquationOnFamily`,
  `Papers.arxiv_2210_08688.isNSolution_arcEquationOnFamily_iff`,
  `Papers.arxiv_2210_08688.arcEquationOnScaledRatFamily`,
  `Papers.arxiv_2210_08688.isNSolution_arcEquationOnScaledRatFamily_iff`
- `Papers.arxiv_2210_08688.prop_arcEquation_reduction`,
  `Papers.arxiv_2210_08688.prop_arcEquation_reduction_exact`,
  `Papers.arxiv_2210_08688.counterexample_lema3_3_single_constPivot`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 3:
  - Proposition 3.7 -> `Papers.arxiv_2210_08688.prop_arcEquation_reduction`,
    `Papers.arxiv_2210_08688.prop_arcEquation_reduction_exact`

## Formalization Notes

- In Proposition 3.7, the hypothesis written `\{\nu_i \mid i < k_0\} \subset
  \mathrm{supp}(\psi)` is a typographical slip for `\{\nu_i \mid i < k_0\} \subseteq
  \mathrm{supp}(\Gamma)` (since `\psi` is existentially quantified in the conclusion with
  `\mathrm{supp}(\psi) = \mathrm{supp}(\Gamma) \setminus \{\nu_i \mid i < k_0\}`). Moreover, in
  the degenerate single-element case `|\mathcal{A}| = 1` and `k_0 = 1` (which never occurs in
  applications where `\mathcal{F} \neq \emptyset`), the literal formula
  `\varepsilon = \delta / \sum |\mathcal{M}_{f, h}|` allows an open subarc touching an endpoint of
  `W_h` whose closure meets an endpoint of `\Gamma(\nu_0)`
  (`counterexample_lema3_3_single_constPivot`); `prop_arcEquation_reduction_exact` establishes the
  exact formula under `k_0 = 0 \vee 2 \le |\mathcal{A}|` (covering every nonempty `\mathcal{F}`),
  while `prop_arcEquation_reduction` handles general `\varepsilon` with strict row-sum margin when
  `k_0 > 0`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2210_08688

/-! ### Open-Arc Centering and Centered Arc Functions -/

section OpenArcAPI

private lemma closure_coe_image_Ioo_arc {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) =
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b := by
  have heq := IsOpenArcOfLen.closure_eq (a := a) (sub_pos.mpr hab)
  rwa [add_sub_cancel] at heq

private lemma set_Ioo_add_Ioo_arc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    Set.Ioo a₁ b₁ + Set.Ioo a₂ b₂ = Set.Ioo (a₁ + a₂) (b₁ + b₂) := by
  ext x; simp only [Set.mem_add, Set.mem_Ioo]; constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    have hpos : 0 < (b₁ - a₁) + (b₂ - a₂) := by linarith
    let t : ℝ := (x - (a₁ + a₂)) / ((b₁ - a₁) + (b₂ - a₂))
    have ht0 : 0 < t := div_pos (by linarith) hpos
    have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨a₁ + t * (b₁ - a₁), ⟨by nlinarith, by nlinarith⟩,
      a₂ + t * (b₂ - a₂), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hmul : t * ((b₁ - a₁) + (b₂ - a₂)) = x - (a₁ + a₂) := div_mul_cancel₀ _ hpos.ne'
    linarith

private lemma coe_image_add_arc (s t : Set ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' (s + t) =
      ((↑) : ℝ → UnitAddCircle) '' s + ((↑) : ℝ → UnitAddCircle) '' t :=
  Set.image_add (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))

private lemma nsmul_set_Ioo_eq_arc {n : ℕ} (hn : 0 < n) (a b : ℝ) (hab : a < b) :
    n • Set.Ioo a b = Set.Ioo ((n : ℝ) * a) ((n : ℝ) * b) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk
      rw [succ_nsmul, ih hk, set_Ioo_add_Ioo_arc (by nlinarith) hab]
      congr 1 <;> push_cast <;> ring

private lemma zsmul_set_coe_image_arc (k : ℤ) (s : Set ℝ) :
    k • (((↑) : ℝ → UnitAddCircle) '' s) = ((↑) : ℝ → UnitAddCircle) '' (k • s) := by
  have hnat : ∀ n : ℕ, n • (((↑) : ℝ → UnitAddCircle) '' s) =
      ((↑) : ℝ → UnitAddCircle) '' (n • s) := fun n ↦ by
    induction n with
    | zero => ext x; simp [Set.mem_zero]
    | succ m ih => rw [succ_nsmul, succ_nsmul, ih, coe_image_add_arc]
  have hneg : ∀ t : Set ℝ, -(((↑) : ℝ → UnitAddCircle) '' t) =
      ((↑) : ℝ → UnitAddCircle) '' (-t) := fun t ↦ by
    ext x; simp only [Set.mem_neg, Set.mem_image]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨-r, by simpa using hr, by rw [AddCircle.coe_neg, h, neg_neg]⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨-r, hr, h ▸ AddCircle.coe_neg (1 : ℝ)⟩⟩
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -((n + 1) • (((↑) : ℝ → UnitAddCircle) '' s)) =
      ((↑) : ℝ → UnitAddCircle) '' (-((n + 1) • s))
    rw [hnat, hneg]

private lemma zsmul_Ioo_symm_arc {k : ℤ} (hk : k ≠ 0) (c r : ℝ) (hr : 0 < r) :
    k • Set.Ioo (c - r) (c + r) =
      Set.Ioo ((k : ℝ) * c - (|k| : ℝ) * r) ((k : ℝ) * c + (|k| : ℝ) * r) := by
  have hneg_Ioo (a b : ℝ) : -Set.Ioo a b = Set.Ioo (-b) (-a) := by
    ext x; simp only [Set.mem_neg, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  cases k with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hk)
    change n • Set.Ioo (c - r) (c + r) =
      Set.Ioo ((n : ℝ) * c - (|(n : ℤ)| : ℝ) * r) ((n : ℝ) * c + (|(n : ℤ)| : ℝ) * r)
    rw [nsmul_set_Ioo_eq_arc hn (c - r) (c + r) (by linarith)]
    have habs : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
    rw [habs]; congr 1 <;> ring
  | negSucc n =>
    change -((n + 1) • Set.Ioo (c - r) (c + r)) =
      Set.Ioo ((Int.negSucc n : ℝ) * c - (|(Int.negSucc n)| : ℝ) * r)
        ((Int.negSucc n : ℝ) * c + (|(Int.negSucc n)| : ℝ) * r)
    rw [nsmul_set_Ioo_eq_arc (Nat.succ_pos n) (c - r) (c + r) (by linarith), hneg_Ioo]
    have habs : (|(Int.negSucc n)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have h : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
      exact_mod_cast h
    have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [habs, hcast]; congr 1 <;> ring

/-- Every open arc `U` of length `δ` in `UnitAddCircle` can be written symmetrically around a real
center `c` as `((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - δ / 2) (c + δ / 2)`. -/
lemma isOpenArcOfLen_symm_center {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U) :
    ∃ c : ℝ, U = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - δ / 2) (c + δ / 2) := by
  rcases hU with ⟨_, a, rfl⟩
  refine ⟨a + δ / 2, ?_⟩
  congr 2 <;> ring

/-- The image of `(c - δ / 2, c + δ / 2)` in `UnitAddCircle` is an open arc of length `δ` for
`0 < δ`. -/
lemma isOpenArcOfLen_of_symm_center {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    IsOpenArcOfLen δ (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - δ / 2) (c + δ / 2)) := by
  refine ⟨hδ, c - δ / 2, ?_⟩
  congr 2
  ring

private lemma coe_image_Ioo_ne_univ_arc {c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - δ / 2) (c + δ / 2) ≠ Set.univ := by
  intro hEq
  have hmem : ((c + 1 / 2 : ℝ) : UnitAddCircle) ∈
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - δ / 2) (c + δ / 2) := by
    rw [hEq]; trivial
  rcases hmem with ⟨t, ⟨ht1, ht2⟩, hcoe⟩
  have hsub : ((t - (c + 1 / 2) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hcoe, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  rcases hsub with ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have hn_lt : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
  have hn_gt : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
  omega

private lemma zsmul_set_mono_arc (k : ℤ) {U V : Set UnitAddCircle} (h : U ⊆ V) :
    k • U ⊆ k • V := by
  have hnat : ∀ n : ℕ, n • U ⊆ n • V := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [succ_nsmul, succ_nsmul]; exact Set.add_subset_add ih h
  cases k with
  | ofNat n => exact hnat n
  | negSucc n => exact Set.neg_subset_neg.mpr (hnat (n + 1))

private lemma zsmul_coe_image_Ioo_subset_Icc (k : ℤ) (c r : ℝ) (hr : 0 < r) :
    k • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - r) (c + r)) ⊆
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Icc ((k : ℝ) * c - (|k| : ℝ) * r) ((k : ℝ) * c + (|k| : ℝ) * r) := by
  by_cases hk : k = 0
  · subst hk
    simp only [zero_smul, Int.cast_zero, zero_mul, abs_zero, sub_zero, add_zero, Set.Icc_self,
      Set.image_singleton, AddCircle.coe_zero]
    rfl
  · rw [zsmul_set_coe_image_arc, zsmul_Ioo_symm_arc hk c r hr]
    exact Set.image_mono Set.Ioo_subset_Icc_self

private lemma sum_zsmul_coe_image_Ioo_subset_Icc {ι : Type*} (s : Finset ι)
    (k : ι → ℤ) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ s, k i • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c i - r) (c i + r))) ⊆
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Icc ((∑ i ∈ s, (k i : ℝ) * c i) - (∑ i ∈ s, (|k i| : ℝ)) * r)
          ((∑ i ∈ s, (k i : ℝ) * c i) + (∑ i ∈ s, (|k i| : ℝ)) * r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, sub_zero, add_zero, Set.Icc_self, Set.image_singleton,
      AddCircle.coe_zero]
    rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (Set.add_subset_add (zsmul_coe_image_Ioo_subset_Icc (k a) (c a) r hr) ih).trans ?_
    rw [← coe_image_add_arc]
    refine Set.image_mono ?_
    rintro x ⟨u, ⟨hu1, hu2⟩, v, ⟨hv1, hv2⟩, rfl⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by linarith, by linarith⟩

private lemma sum_zsmul_coe_image_Ioo_eq_of_all_ne_zero {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {k : ι → ℤ} (hk_ne : ∀ i ∈ s, k i ≠ 0) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ s, k i • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c i - r) (c i + r))) =
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Ioo ((∑ i ∈ s, (k i : ℝ) * c i) - (∑ i ∈ s, (|k i| : ℝ)) * r)
          ((∑ i ∈ s, (k i : ℝ) * c i) + (∑ i ∈ s, (|k i| : ℝ)) * r) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hka := hk_ne a (Finset.mem_singleton_self a)
    simp [zsmul_set_coe_image_arc, zsmul_Ioo_symm_arc hka (c a) r hr]
  | cons a t ha ht ih =>
    have hka : k a ≠ 0 := hk_ne a (Finset.mem_cons_self a t)
    have hne_t : ∀ i ∈ t, k i ≠ 0 := fun i hi ↦ hk_ne i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, ih hne_t, zsmul_set_coe_image_arc,
      zsmul_Ioo_symm_arc hka (c a) r hr, ← coe_image_add_arc]
    have ha_pos : (0 : ℝ) < (|k a| : ℝ) := by exact_mod_cast abs_pos.mpr hka
    have ht_pos : (0 : ℝ) < ∑ i ∈ t, (|k i| : ℝ) :=
      Finset.sum_pos (fun i hi ↦ by exact_mod_cast abs_pos.mpr (hne_t i hi)) ht
    rw [set_Ioo_add_Ioo_arc (by nlinarith) (by nlinarith), Finset.sum_cons, Finset.sum_cons]
    congr 2 <;> ring

private lemma sum_zsmul_coe_image_Ioo_eq_of_exists_ne_zero {ι : Type*} (s : Finset ι)
    (k : ι → ℤ) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (hne : ∃ i ∈ s, k i ≠ 0) :
    (∑ i ∈ s, k i • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c i - r) (c i + r))) =
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Ioo ((∑ i ∈ s, (k i : ℝ) * c i) - (∑ i ∈ s, (|k i| : ℝ)) * r)
          ((∑ i ∈ s, (k i : ℝ) * c i) + (∑ i ∈ s, (|k i| : ℝ)) * r) := by
  classical
  rcases hne with ⟨i₀, hi₀s, hi₀ne⟩
  have hs'_ne : (s.filter fun i ↦ k i ≠ 0).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀s, hi₀ne⟩⟩
  have hsum1 : (∑ i ∈ s, k i • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c i - r) (c i + r))) =
      ∑ i ∈ s.filter (fun i ↦ k i ≠ 0),
        k i • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c i - r) (c i + r)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun i his hnot ↦ ?_).symm
    have hki : k i = 0 := by simpa [his] using hnot
    simp [hki]
  have hsum2 : (∑ i ∈ s, (k i : ℝ) * c i) =
      ∑ i ∈ s.filter (fun i ↦ k i ≠ 0), (k i : ℝ) * c i := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun i his hnot ↦ ?_).symm
    have hki : k i = 0 := by simpa [his] using hnot
    simp [hki]
  have hsum3 : (∑ i ∈ s, (|k i| : ℝ)) =
      ∑ i ∈ s.filter (fun i ↦ k i ≠ 0), (|k i| : ℝ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun i his hnot ↦ ?_).symm
    have hki : k i = 0 := by simpa [his] using hnot
    simp [hki]
  rw [hsum1, hsum2, hsum3]
  exact sum_zsmul_coe_image_Ioo_eq_of_all_ne_zero hs'_ne
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) c hr

private lemma ArcFun.eval_neg_eq_arc {κ : Type*} (φ : ArcFun κ) (a : κ →₀ ℤ) :
    φ.eval (-a) = -φ.eval a := by
  classical
  have hsupp : (-a).support = a.support := Finsupp.support_neg a
  have hneg_sum : ∀ s : Finset κ, (∑ ξ ∈ s, (-a ξ) • φ ξ) = -(∑ ξ ∈ s, (a ξ) • φ ξ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext x
      simp [Set.mem_zero]
    | insert α t hα ih =>
      rw [Finset.sum_insert hα, Finset.sum_insert hα, ih, neg_zsmul]
      ext x
      simp only [Set.mem_add, Set.mem_neg]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        refine ⟨-u, by simpa using hu, -v, by simpa using hv, ?_⟩
        abel
      · rintro ⟨u, hu, v, hv, h⟩
        refine ⟨-u, by simpa using hu, -v, by simpa using hv, ?_⟩
        have hneg := congrArg Neg.neg h
        rw [neg_neg, neg_add_rev, add_comm] at hneg
        exact hneg
  change (∑ ξ ∈ (-a).support, ((-a) ξ) • φ ξ) = -(∑ ξ ∈ a.support, (a ξ) • φ ξ)
  rw [hsupp]
  exact hneg_sum a.support

private lemma ArcFun.eval_zsmul_subset_arc {κ : Type*} (φ : ArcFun κ) (m : ℤ) (a : κ →₀ ℤ) :
    φ.eval (m • a) ⊆ m • φ.eval a := by
  have hnat : ∀ n : ℕ, φ.eval ((n : ℤ) • a) ⊆ (n : ℤ) • φ.eval a := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, ArcFun.eval_zero]
      rfl
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        have hk : 0 < k' + 1 + 1 := Nat.succ_pos _
        rw [ArcFun.eval_zsmul_eq (k' + 1 + 1) hk φ a]
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    have heq : Int.negSucc n • a = -(((n + 1 : ℕ) : ℤ) • a) := by
      have hc : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hc, neg_smul]
    rw [heq, ArcFun.eval_neg_eq_arc]
    change -(φ.eval (((n + 1 : ℕ) : ℤ) • a)) ⊆ -((n + 1) • φ.eval a)
    exact Set.neg_subset_neg.mpr (hnat (n + 1))

private lemma ArcFun.eval_sum_zsmul_subset_arc {κ ι : Type*} (φ : ArcFun κ) (s : Finset ι)
    (m : ι → ℤ) (a : ι → (κ →₀ ℤ)) :
    φ.eval (∑ i ∈ s, m i • a i) ⊆ ∑ i ∈ s, m i • φ.eval (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ t hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    exact (φ.eval_add_subset _ _).trans
      (Set.add_subset_add (φ.eval_zsmul_subset_arc (m i₀) (a i₀)) ih)

/-- An arc function assigning `((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c α - γ / 2) (c α + γ / 2)`
for `α ∈ F` and `Set.univ` outside `F`. -/
@[expose] noncomputable def centeredArcFun {κ : Type*} [DecidableEq κ] (F : Finset κ)
    (c : κ → ℝ) (γ : ℝ) (hγ0 : 0 < γ) : ArcFun κ where
  toFun α :=
    if α ∈ F then ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c α - γ / 2) (c α + γ / 2)
    else Set.univ
  isOpenArc' α := by
    by_cases hα : α ∈ F
    · simp only [ite_eq_left hα]
      exact ⟨c α - γ / 2, c α + γ / 2, by linarith, rfl⟩
    · simp only [ite_eq_right hα]
      exact isOpenArc_univ
  finite_support' := F.finite_toSet.subset fun α hα ↦ by
    simp only [Set.mem_ofPred_eq] at hα
    by_contra hnot
    exact hα (ite_eq_right hnot)

/-- Value of `centeredArcFun F c γ hγ0` at a coordinate `α ∈ F`. -/
lemma centeredArcFun_apply_of_mem {κ : Type*} [DecidableEq κ] {F : Finset κ}
    {c : κ → ℝ} {γ : ℝ} {hγ0 : 0 < γ} {α : κ} (hα : α ∈ F) :
    centeredArcFun F c γ hγ0 α =
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c α - γ / 2) (c α + γ / 2) :=
  ite_eq_left hα

/-- Value of `centeredArcFun F c γ hγ0` at a coordinate `α ∉ F`. -/
lemma centeredArcFun_apply_of_notMem {κ : Type*} [DecidableEq κ] {F : Finset κ}
    {c : κ → ℝ} {γ : ℝ} {hγ0 : 0 < γ} {α : κ} (hα : α ∉ F) :
    centeredArcFun F c γ hγ0 α = Set.univ :=
  ite_eq_right hα

/-- Support of `centeredArcFun F c γ hγ0` for `0 < γ < 1 / 2`. -/
lemma centeredArcFun_support {κ : Type*} [DecidableEq κ] (F : Finset κ)
    (c : κ → ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (centeredArcFun F c γ hγ0).support = F := by
  ext α
  rw [ArcFun.mem_support_iff]
  by_cases hα : α ∈ F
  · rw [centeredArcFun_apply_of_mem hα]
    exact iff_of_true (coe_image_Ioo_ne_univ_arc hγ0 hγ1) hα
  · rw [centeredArcFun_apply_of_notMem hα]
    simp [hα]

/-- `centeredArcFun F c γ hγ0` is a `γ`-arc function when `0 < γ < 1 / 2`. -/
lemma centeredArcFun_isDelta {κ : Type*} [DecidableEq κ] (F : Finset κ)
    (c : κ → ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (centeredArcFun F c γ hγ0).IsDelta γ := by
  refine ⟨hγ0, hγ1, fun α hα ↦ ?_⟩
  rw [centeredArcFun_support F c hγ0 hγ1] at hα
  rw [centeredArcFun_apply_of_mem hα]
  exact isOpenArcOfLen_of_symm_center hγ0 (c α)

/-- Scaling of `centeredArcFun F c γ hγ0` by a positive integer `S` at `α ∈ F`. -/
lemma centeredArcFun_scale_apply_of_mem {κ : Type*} [DecidableEq κ] (F : Finset κ)
    (c : κ → ℝ) {γ : ℝ} (hγ0 : 0 < γ) {S : ℕ} (hS : 0 < S) {α : κ} (hα : α ∈ F) :
    ((centeredArcFun F c γ hγ0).scale S hS) α =
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Ioo ((S : ℝ) * c α - (S : ℝ) * (γ / 2)) ((S : ℝ) * c α + (S : ℝ) * (γ / 2)) := by
  rw [ArcFun.scale_apply, centeredArcFun_apply_of_mem hα]
  change (S : ℤ) • (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c α - γ / 2) (c α + γ / 2)) = _
  have hSne : (S : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hS.ne'
  rw [zsmul_set_coe_image_arc, zsmul_Ioo_symm_arc hSne (c α) (γ / 2) (half_pos hγ0)]
  have habs : (|(S : ℤ)| : ℝ) = (S : ℝ) := by simp
  rw [habs, Int.cast_natCast]

/-- Evaluation bound for `centeredArcFun F c γ hγ0` on `a : κ →₀ ℤ` with `a.support ⊆ F`. -/
lemma centeredArcFun_eval_subset_Icc {κ : Type*} [DecidableEq κ] (F : Finset κ)
    (c : κ → ℝ) {γ : ℝ} (hγ0 : 0 < γ) {a : κ →₀ ℤ} (ha : a.support ⊆ F) :
    (centeredArcFun F c γ hγ0).eval a ⊆
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Icc ((∑ α ∈ a.support, (a α : ℝ) * c α) -
            (∑ α ∈ a.support, |(a α : ℝ)|) * (γ / 2))
          ((∑ α ∈ a.support, (a α : ℝ) * c α) +
            (∑ α ∈ a.support, |(a α : ℝ)|) * (γ / 2)) := by
  change (∑ α ∈ a.support, (a α) • centeredArcFun F c γ hγ0 α) ⊆ _
  have hcongr : (∑ α ∈ a.support, (a α) • centeredArcFun F c γ hγ0 α) =
      ∑ α ∈ a.support, (a α) •
        (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c α - γ / 2) (c α + γ / 2)) :=
    Finset.sum_congr rfl fun α hα ↦ by rw [centeredArcFun_apply_of_mem (ha hα)]
  rw [hcongr]
  have hsub := sum_zsmul_coe_image_Ioo_subset_Icc a.support (fun α ↦ a α) c (half_pos hγ0)
  have habs : (∑ α ∈ a.support, (|a α| : ℝ)) = ∑ α ∈ a.support, |(a α : ℝ)| := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact_mod_cast rfl
  simpa [habs] using hsub

end OpenArcAPI

/-! ### Stack Layer Unions and Integer-Scaled Arc Equations -/

section StackEquationAPI

variable {κ : Type*}

/-- The combined finite family $\bigcup_{i < k_1, j < l(i)} \mathcal{B}_{i, j}$ of all
integer-sequence layers in a rational stack `S`. -/
noncomputable def stackLayerUnion (S : RationalStack κ) : Finset (ℕ → (κ →₀ ℤ)) :=
  by classical exact Finset.univ.biUnion fun i : Fin S.k1 ↦ Finset.univ.biUnion fun j ↦ S.B i j

@[simp]
lemma mem_stackLayerUnion_iff (S : RationalStack κ) (g : ℕ → (κ →₀ ℤ)) :
    g ∈ stackLayerUnion S ↔ ∃ (i : Fin S.k1) (j : Fin (S.l i)), g ∈ S.B i j := by
  classical simp [stackLayerUnion]

/-- Pointwise rounding of $(K_n \cdot f(n))(\xi) \in \mathbb{Q}$ to $\mathbb{Z}^{(\kappa)}$ via
numerator extraction; agrees with the exact integer sequence whenever $K_n \cdot f(n) \in
\mathbb{Z}^{(\kappa)}$. -/
@[expose] noncomputable def arcSolverIntScale (K : ℕ → ℕ) (f : ℕ → (κ →₀ ℚ)) (n : ℕ) : κ →₀ ℤ :=
  Finsupp.onFinset (f n).support (fun ξ ↦ ((K n : ℚ) * f n ξ).num) fun ξ hξ ↦ by
    by_contra hnot
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, Rat.num_zero] at hξ
    exact hξ rfl

@[simp]
lemma arcSolverIntScale_apply (K : ℕ → ℕ) (f : ℕ → (κ →₀ ℚ)) (n : ℕ) (ξ : κ) :
    arcSolverIntScale K f n ξ = ((K n : ℚ) * f n ξ).num := rfl

/-- When `intToRatFinsupp g = (K n : ℚ) • f n`, `arcSolverIntScale K f n` equals `g`. -/
lemma arcSolverIntScale_eq_of_intToRatFinsupp {K : ℕ → ℕ} {f : ℕ → (κ →₀ ℚ)} {n : ℕ}
    {g : κ →₀ ℤ} (hg : intToRatFinsupp g = (K n : ℚ) • f n) :
    arcSolverIntScale K f n = g := by
  ext ξ
  have hξ : (g ξ : ℚ) = (K n : ℚ) * f n ξ := by
    simpa [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun hg ξ
  rw [arcSolverIntScale_apply, ← hξ, Rat.num_intCast]

/-- The family $K \cdot \mathcal{F} \subseteq (\mathbb{Z}^{(\kappa)})^{\mathbb{N}}$ obtained by
scaling a finite set `F` of rational sequences pointwise by `K`. -/
noncomputable def arcSolverScaledFamily (K : ℕ → ℕ) (F : Finset (ℕ → (κ →₀ ℚ))) :
    Set (ℕ → (κ →₀ ℤ)) :=
  (arcSolverIntScale K) '' (F : Set (ℕ → (κ →₀ ℚ)))

@[simp]
lemma mem_arcSolverScaledFamily_iff {K : ℕ → ℕ} {F : Finset (ℕ → (κ →₀ ℚ))}
    {g : ℕ → (κ →₀ ℤ)} :
    g ∈ arcSolverScaledFamily K F ↔ ∃ f ∈ F, arcSolverIntScale K f = g := by
  simp [arcSolverScaledFamily]

/-- The arc equation $(\phi, B, \mathcal{G}, S, W)$ associated to a finite family
`G : Finset (ℕ → (κ →₀ ℤ))` of integer sequences and target open arcs `W : G → Set UnitAddCircle`.
-/
@[expose] def arcEquationOnFamily (phi : ArcFun κ) (B : Set ℕ) (G : Finset (ℕ → (κ →₀ ℤ)))
    (S : ℕ) (hS : 0 < S) (W : G → Set UnitAddCircle) (hW : ∀ g : G, IsOpenArc (W g)) :
    ArcEquation κ where
  phi := phi
  A := B
  mathcalA := (G : Set (ℕ → (κ →₀ ℤ)))
  S := S
  hS := hS
  U g := W ⟨g.1, g.2⟩
  hU g := hW ⟨g.1, g.2⟩

lemma isNSolution_arcEquationOnFamily_iff {phi : ArcFun κ} {B : Set ℕ}
    {G : Finset (ℕ → (κ →₀ ℤ))} {S : ℕ} {hS : 0 < S}
    {W : G → Set UnitAddCircle} {hW : ∀ g : G, IsOpenArc (W g)} {n : ℕ} {φ : ArcFun κ} :
    (arcEquationOnFamily phi B G S hS W hW).IsNSolution n φ ↔
      n ∈ B ∧ (φ.scale S hS).Le phi ∧ ∀ g : G, φ.eval (g.1 n) ⊆ W g :=
  Iff.rfl

/-- The arc equation $(\phi, B, K \cdot \mathcal{F}, S, U)$ associated to a finite family
`F : Finset (ℕ → (κ →₀ ℚ))` scaled to integer sequences via `arcSolverIntScale K`. -/
noncomputable def arcEquationOnScaledRatFamily (phi : ArcFun κ) (B : Set ℕ) (K : ℕ → ℕ)
    (F : Finset (ℕ → (κ →₀ ℚ))) (S : ℕ) (hS : 0 < S)
    (U : F → Set UnitAddCircle) (hU : ∀ f : F, IsOpenArc (U f)) : ArcEquation κ where
  phi := phi
  A := B
  mathcalA := arcSolverScaledFamily K F
  S := S
  hS := hS
  U g := U ⟨g.2.choose, g.2.choose_spec.1⟩
  hU g := hU ⟨g.2.choose, g.2.choose_spec.1⟩

/-- Characterization of `n`-solutions to `arcEquationOnScaledRatFamily` when `arcSolverIntScale K`
is injective on `F`. -/
lemma isNSolution_arcEquationOnScaledRatFamily_iff {phi : ArcFun κ} {B : Set ℕ} {K : ℕ → ℕ}
    {F : Finset (ℕ → (κ →₀ ℚ))} {S : ℕ} {hS : 0 < S}
    {U : F → Set UnitAddCircle} {hU : ∀ f : F, IsOpenArc (U f)}
    (hinj : Set.InjOn (arcSolverIntScale K) (F : Set (ℕ → (κ →₀ ℚ))))
    {n : ℕ} {φ : ArcFun κ} :
    (arcEquationOnScaledRatFamily phi B K F S hS U hU).IsNSolution n φ ↔
      n ∈ B ∧ (φ.scale S hS).Le phi ∧
        ∀ f : F, φ.eval (arcSolverIntScale K f.1 n) ⊆ U f := by
  constructor
  · rintro ⟨hn, hle, heval⟩
    refine ⟨hn, hle, fun f ↦ ?_⟩
    let g : arcSolverScaledFamily K F := ⟨arcSolverIntScale K f.1, ⟨f.1, f.2, rfl⟩⟩
    have hsub := heval g
    have heq : (⟨g.2.choose, g.2.choose_spec.1⟩ : F) = f := by
      ext1
      exact hinj g.2.choose_spec.1 f.2 g.2.choose_spec.2
    simpa [arcEquationOnScaledRatFamily, g, heq] using hsub
  · rintro ⟨hn, hle, heval⟩
    refine ⟨hn, hle, fun g ↦ ?_⟩
    let f : F := ⟨g.2.choose, g.2.choose_spec.1⟩
    have hgf : arcSolverIntScale K f.1 = g.1 := g.2.choose_spec.2
    simpa [arcEquationOnScaledRatFamily, f, hgf] using heval f

end StackEquationAPI

/-! ### Matrix Reduction of Arc Equations -/

section Reduction

variable {κ : Type*}

private lemma matrix_identity_of_linearIndependent_on_set [DecidableEq (ℕ → (κ →₀ ℚ))]
    {A_set : Set ℕ} (M : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    (N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    {A_fam C_fam : Finset (ℕ → (κ →₀ ℚ))} {T : ℕ}
    (hM : ∀ n ∈ A_set, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n)
    (hN : ∀ n ∈ A_set, ∀ h ∈ C_fam,
      h n = (1 / (T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n)
    (hLI_on_A : ∀ c : A_fam → ℚ, (∀ n ∈ A_set, ∑ f : A_fam, c f • f.1 n = 0) → c = 0)
    {f f' : ℕ → (κ →₀ ℚ)} (hf : f ∈ A_fam) (hf' : f' ∈ A_fam) :
    ∑ h ∈ C_fam, (M f h : ℝ) * ((N h f' : ℝ) / (T : ℝ) ^ 2) =
      if f = f' then 1 else 0 := by
  classical
  have hrel_on_A : ∀ n ∈ A_set,
      ∑ g : A_fam,
        ((∑ h ∈ C_fam, (M f h : ℚ) * ((N h g.1 : ℚ) / (T : ℚ) ^ 2)) -
          if g.1 = f then 1 else 0) • g.1 n = 0 := by
    intro n hn
    have h1 := hM n hn f hf
    have h2 : ∑ h ∈ C_fam, (M f h : ℚ) • h n =
        ∑ g ∈ A_fam, (∑ h ∈ C_fam, (M f h : ℚ) * ((N h g : ℚ) / (T : ℚ) ^ 2)) • g n := by
      calc ∑ h ∈ C_fam, (M f h : ℚ) • h n
          = ∑ h ∈ C_fam, (M f h : ℚ) •
              ((1 / (T : ℚ) ^ 2) • ∑ g ∈ A_fam, (N h g : ℚ) • g n) := by
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            rw [hN n hn h hh]
        _ = ∑ h ∈ C_fam, ∑ g ∈ A_fam,
              ((M f h : ℚ) * ((N h g : ℚ) / (T : ℚ) ^ 2)) • g n := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [smul_smul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [smul_smul]; congr 1; ring
        _ = ∑ g ∈ A_fam, (∑ h ∈ C_fam,
              (M f h : ℚ) * ((N h g : ℚ) / (T : ℚ) ^ 2)) • g n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [← Finset.sum_smul]
    have h3 : f n = ∑ g ∈ A_fam, (if g = f then (1 : ℚ) else 0) • g n := by
      rw [Finset.sum_eq_single f]
      · simp
      · intro g _ hgf; simp [hgf]
      · intro hnot; exact absurd hf hnot
    have hsub : (∑ g ∈ A_fam,
          (∑ h ∈ C_fam, (M f h : ℚ) * ((N h g : ℚ) / (T : ℚ) ^ 2)) • g n) -
        (∑ g ∈ A_fam, (if g = f then (1 : ℚ) else 0) • g n) = 0 := by
      rw [← h2, ← h3, ← h1, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub
    have hattach : (∑ g : A_fam,
          ((∑ h ∈ C_fam, (M f h : ℚ) * ((N h g.1 : ℚ) / (T : ℚ) ^ 2)) -
            if g.1 = f then 1 else 0) • g.1 n) =
        ∑ g ∈ A_fam,
          ((∑ h ∈ C_fam, (M f h : ℚ) * ((N h g : ℚ) / (T : ℚ) ^ 2)) -
            if g = f then 1 else 0) • g n := by
      simpa [sub_smul] using (Finset.sum_coe_sort A_fam fun g ↦
        ((∑ h ∈ C_fam, (M f h : ℚ) * ((N h g : ℚ) / (T : ℚ) ^ 2)) -
          if g = f then 1 else 0) • g n)
    rw [hattach]
    simpa [sub_smul] using hsub
  have hc0 := hLI_on_A _ hrel_on_A
  have hval : (∑ h ∈ C_fam, (M f h : ℚ) * ((N h f' : ℚ) / (T : ℚ) ^ 2)) -
      (if f' = f then 1 else 0) = 0 := by
    simpa using congrFun hc0 ⟨f', hf'⟩
  have hq : ∑ h ∈ C_fam, (M f h : ℚ) * ((N h f' : ℚ) / (T : ℚ) ^ 2) =
      if f = f' then 1 else 0 := by
    have heq := sub_eq_zero.mp hval
    by_cases hff' : f = f'
    · subst hff'; simpa using heq
    · have hne' : f' ≠ f := Ne.symm hff'
      simpa [hff', hne'] using heq
  have hr : ((∑ h ∈ C_fam, (M f h : ℚ) * ((N h f' : ℚ) / (T : ℚ) ^ 2) : ℚ) : ℝ) =
      ((if f = f' then (1 : ℚ) else 0 : ℚ) : ℝ) := by exact_mod_cast hq
  have hcast_lhs : ((∑ h ∈ C_fam, (M f h : ℚ) * ((N h f' : ℚ) / (T : ℚ) ^ 2) : ℚ) : ℝ) =
      ∑ h ∈ C_fam, (M f h : ℝ) * ((N h f' : ℝ) / (T : ℝ) ^ 2) := by
    push_cast; rfl
  rw [← hcast_lhs, hr]
  by_cases hff' : f = f' <;> simp [hff']

/-- Matrix reduction of arc equations: given a rational stack `S`, rational sequence families
`A_fam` and `C_fam` whose scalings by `S.K n` are integer-valued on `S.A`, and integer transition
matrices `M` and `N` with `f n = ∑ h ∈ C_fam, M f h • h n` and
`h n = (1 / S.T ^ 2) • ∑ f ∈ A_fam, N h f • f n` on `S.A` where `A_fam` is $\mathbb{Q}$-linearly
independent on `S.A`, any $\delta$-arc problem $(\Gamma, S.A, K \cdot \mathcal{A}, K_n, U)$ with
`Γ (S.nu i) = U (constSeq (chi (S.nu i)))` reduces to an $\varepsilon$-arc problem
$(\psi, S.A, K \cdot \mathcal{C}, K_n, W)$ with `ψ.support = Γ.support \ {S.nu i | i < S.k0}`
whenever `0 < ε ≤ δ` and row sums satisfy `(∑ h ∈ C_fam, |M f h|) * ε ≤ δ` (strictly `< δ` when
`0 < S.k0`). -/
theorem prop_arcEquation_reduction (S : RationalStack κ)
    {A_fam C_fam : Finset (ℕ → (κ →₀ ℚ))}
    (M : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    (N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    (hA_int : ∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n)
    (hC_int : ∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n)
    (hM : ∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n)
    (hN : ∀ n ∈ S.A, ∀ h ∈ C_fam,
      h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n)
    (hLI_on_A : ∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0)
    (hnu_mem : ∀ i : Fin S.k0, constSeq (chi (S.nu i)) ∈ A_fam)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε_le_δ : ε ≤ δ)
    (hrow : (S.k0 = 0 ∧ ∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε ≤ δ) ∨
      (∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε < δ))
    (U : A_fam → Set UnitAddCircle) (hU : ∀ f : A_fam, IsOpenArcOfLen δ (U f))
    (Γ : ArcFun κ) (hΓ : Γ.IsDelta δ)
    (hΓ_nu : ∀ i : Fin S.k0, Γ (S.nu i) = U ⟨constSeq (chi (S.nu i)), hnu_mem i⟩) :
    ∃ W : C_fam → Set UnitAddCircle, (∀ h : C_fam, IsOpenArcOfLen ε (W h)) ∧
      ∃ ψ : ArcFun κ,
      ψ.IsDelta ε ∧
      ψ.support = (by classical exact Γ.support \ Finset.univ.image S.nu) ∧
      ∀ n ∈ S.A, ∀ φ : ArcFun κ,
        ((φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
          ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h) →
        ((φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le Γ ∧
          ∀ f : A_fam, φ.eval (arcSolverIntScale S.K f.1 n) ⊆ U f) := by
  classical
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt hε_le_δ hδ1
  have hU_symm : ∀ f : A_fam, ∃ c : ℝ,
      U f = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - δ / 2) (c + δ / 2) :=
    fun f ↦ isOpenArcOfLen_symm_center (hU f)
  choose cU hcU using hU_symm
  let dW : C_fam → ℝ := fun h ↦
    ∑ f : A_fam, ((N h.1 f.1 : ℝ) / (S.T : ℝ) ^ 2) * cU f
  let W : C_fam → Set UnitAddCircle := fun h ↦
    ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (dW h - ε / 2) (dW h + ε / 2)
  have hW : ∀ h : C_fam, IsOpenArcOfLen ε (W h) :=
    fun h ↦ isOpenArcOfLen_of_symm_center hε0 (dW h)
  let F_ψ : Finset κ := Γ.support \ Finset.univ.image S.nu
  have hψ_sub_arc : ∀ α ∈ F_ψ, ∃ V : Set UnitAddCircle,
      IsOpenArcOfLen ε V ∧ (V = Γ α ∨ closure V ⊆ Γ α) := by
    intro α hα
    have hαΓ : α ∈ Γ.support := (Finset.mem_sdiff.mp hα).1
    have hΓα : IsOpenArcOfLen δ (Γ α) := hΓ.2.2 α hαΓ
    rcases eq_or_lt_of_le hε_le_δ with rfl | hlt
    · exact ⟨Γ α, hΓα, Or.inl rfl⟩
    · obtain ⟨V, hVlen, hVcl⟩ := exists_nested_isOpenArcOfLen hΓα hε0 hlt
      exact ⟨V, hVlen, Or.inr hVcl⟩
  choose V_ψ hV_ψ using fun α : F_ψ ↦ hψ_sub_arc α.1 α.2
  let ψ : ArcFun κ :=
    { toFun := fun α ↦ if hα : α ∈ F_ψ then V_ψ ⟨α, hα⟩ else Set.univ
      isOpenArc' := fun α ↦ by
        by_cases hα : α ∈ F_ψ
        · simp only [dite_eq_left hα]; exact (hV_ψ ⟨α, hα⟩).1.isOpenArc
        · simp only [dite_eq_right hα]; exact isOpenArc_univ
      finite_support' := F_ψ.finite_toSet.subset fun α hα ↦ by
        simp only [Set.mem_ofPred_eq] at hα
        by_contra hnot
        exact hα (dite_eq_right hnot) }
  have hψ_supp : ψ.support = F_ψ := by
    ext α
    rw [ArcFun.mem_support_iff]
    by_cases hα : α ∈ F_ψ
    · simp only [ψ, dite_eq_left hα]
      rcases isOpenArcOfLen_symm_center (hV_ψ ⟨α, hα⟩).1 with ⟨c₀, hc₀⟩
      rw [hc₀]
      exact iff_of_true (coe_image_Ioo_ne_univ_arc hε0 hε1) hα
    · simp [ψ, hα]
  have hψ_delta : ψ.IsDelta ε := by
    refine ⟨hε0, hε1, fun α hα ↦ ?_⟩
    rw [hψ_supp] at hα
    simpa [ψ, dite_eq_left hα] using (hV_ψ ⟨α, hα⟩).1
  refine ⟨W, hW, ψ, hψ_delta, hψ_supp, ?_⟩
  have hcenter_eq : ∀ f : A_fam,
      ∑ h : C_fam, (M f.1 h.1 : ℝ) * dW h = cU f := by
    intro f
    calc ∑ h : C_fam, (M f.1 h.1 : ℝ) * dW h
        = ∑ h : C_fam, ∑ f' : A_fam,
            (M f.1 h.1 : ℝ) * (((N h.1 f'.1 : ℝ) / (S.T : ℝ) ^ 2) * cU f') := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          simp only [dW, Finset.mul_sum]
      _ = ∑ f' : A_fam,
            (∑ h : C_fam, (M f.1 h.1 : ℝ) * ((N h.1 f'.1 : ℝ) / (S.T : ℝ) ^ 2)) * cU f' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          ring
      _ = ∑ f' : A_fam, (if f.1 = f'.1 then (1 : ℝ) else 0) * cU f' := by
          refine Finset.sum_congr rfl fun f' _ ↦ ?_
          have hsum_coe :
              (∑ h : C_fam, (M f.1 h.1 : ℝ) * ((N h.1 f'.1 : ℝ) / (S.T : ℝ) ^ 2)) =
                ∑ h ∈ C_fam, (M f.1 h : ℝ) * ((N h f'.1 : ℝ) / (S.T : ℝ) ^ 2) :=
            Finset.sum_coe_sort C_fam (fun h ↦ (M f.1 h : ℝ) * ((N h f'.1 : ℝ) / (S.T : ℝ) ^ 2))
          rw [hsum_coe,
            matrix_identity_of_linearIndependent_on_set M N hM hN hLI_on_A f.2 f'.2]
      _ = cU f := by
          rw [Finset.sum_eq_single f]
          · simp
          · intro f' _ hne
            have hne_val : f.1 ≠ f'.1 := fun hval ↦ hne (Subtype.ext hval.symm)
            simp [hne_val]
          · intro hnot
            exact absurd (Finset.mem_univ f) hnot
  intro n hn φ ⟨hφ_le_ψ, hφ_eval_W⟩
  have hK_pos : 0 < S.K n := lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n)
  have hint_rel : ∀ f : A_fam,
      arcSolverIntScale S.K f.1 n =
        ∑ h : C_fam, M f.1 h.1 • arcSolverIntScale S.K h.1 n := by
    intro f
    obtain ⟨gf, hgf⟩ := hA_int n hn f.1 f.2
    have hgf_eq := arcSolverIntScale_eq_of_intToRatFinsupp hgf
    apply intToRatFinsupp_injective
    rw [hgf_eq, hgf, map_sum]
    have hrhs : (∑ h : C_fam, intToRatFinsupp (M f.1 h.1 • arcSolverIntScale S.K h.1 n)) =
        ∑ h ∈ C_fam, (M f.1 h : ℚ) • ((S.K n : ℚ) • h n) := by
      calc (∑ h : C_fam, intToRatFinsupp (M f.1 h.1 • arcSolverIntScale S.K h.1 n))
          = ∑ h : C_fam, (M f.1 h.1 : ℚ) •
              intToRatFinsupp (arcSolverIntScale S.K h.1 n) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            ext ξ; simp [Finsupp.smul_apply]
        _ = ∑ h : C_fam, (M f.1 h.1 : ℚ) • ((S.K n : ℚ) • h.1 n) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            obtain ⟨gh, hgh⟩ := hC_int n hn h.1 h.2
            rw [arcSolverIntScale_eq_of_intToRatFinsupp hgh, hgh]
        _ = ∑ h ∈ C_fam, (M f.1 h : ℚ) • ((S.K n : ℚ) • h n) :=
            Finset.sum_coe_sort C_fam (fun h ↦ (M f.1 h : ℚ) • ((S.K n : ℚ) • h n))
    rw [hrhs, hM n hn f.1 f.2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [smul_comm]
  have heval_in_sumW : ∀ f : A_fam,
      φ.eval (arcSolverIntScale S.K f.1 n) ⊆
        ∑ h : C_fam, M f.1 h.1 • W h := by
    intro f
    rw [hint_rel f]
    refine (φ.eval_sum_zsmul_subset_arc Finset.univ _ _).trans ?_
    have hmono : ∀ s : Finset C_fam,
        (∑ h ∈ s, M f.1 h.1 • φ.eval (arcSolverIntScale S.K h.1 n)) ⊆
          ∑ h ∈ s, M f.1 h.1 • W h := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert h₀ t hh₀ ih =>
        rw [Finset.sum_insert hh₀, Finset.sum_insert hh₀]
        exact Set.add_subset_add (zsmul_set_mono_arc (M f.1 h₀.1) (hφ_eval_W h₀)) ih
    exact hmono Finset.univ
  have hex_M_ne : ∀ f : A_fam, ∃ h : C_fam, M f.1 h.1 ≠ 0 := by
    intro f
    by_contra h_all_zero
    push Not at h_all_zero
    have hf_zero : ∀ m ∈ S.A, f.1 m = 0 := by
      intro m hm
      rw [hM m hm f.1 f.2]
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      have h0 : M f.1 h = 0 := h_all_zero ⟨h, hh⟩
      simp [h0]
    have hc_eq : (fun g : A_fam ↦ if g = f then (1 : ℚ) else 0) = 0 := by
      apply hLI_on_A
      intro m hm
      rw [Finset.sum_eq_single f]
      · simp [hf_zero m hm]
      · intro g _ hgf; simp [hgf]
      · intro hnot; exact absurd (Finset.mem_univ f) hnot
    have h10 : (1 : ℚ) = 0 := by simpa using congrFun hc_eq f
    exact one_ne_zero h10
  have hsumW_eq : ∀ f : A_fam,
      (∑ h : C_fam, M f.1 h.1 • W h) =
        ((↑) : ℝ → UnitAddCircle) ''
          Set.Ioo (cU f - (∑ h ∈ C_fam, |(M f.1 h : ℝ)|) * (ε / 2))
            (cU f + (∑ h ∈ C_fam, |(M f.1 h : ℝ)|) * (ε / 2)) := by
    intro f
    rcases hex_M_ne f with ⟨h₀, hh₀⟩
    have heq := sum_zsmul_coe_image_Ioo_eq_of_exists_ne_zero
      (Finset.univ : Finset C_fam) (fun h : C_fam ↦ M f.1 h.1) dW
      (r := ε / 2) (by linarith) ⟨h₀, Finset.mem_univ h₀, hh₀⟩
    have habs_sum : (∑ h : C_fam, (|M f.1 h.1| : ℝ)) = ∑ h ∈ C_fam, |(M f.1 h : ℝ)| := by
      rw [← Finset.sum_coe_sort C_fam (fun h ↦ |(M f.1 h : ℝ)|)]
    rw [hcenter_eq f, habs_sum] at heq
    exact heq
  have hrow_le : ∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε ≤ δ := by
    rcases hrow with ⟨_, hle⟩ | hlt
    · exact hle
    · exact fun f hf ↦ (hlt f hf).le
  have heval_U : ∀ f : A_fam, φ.eval (arcSolverIntScale S.K f.1 n) ⊆ U f := by
    intro f
    refine (heval_in_sumW f).trans ?_
    rw [hsumW_eq f, hcU f]
    have hle_f := hrow_le f.1 f.2
    exact Set.image_mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨?_, heval_U⟩
  intro α
  by_cases hαΓ : α ∈ Γ.support
  · by_cases hα_nu : α ∈ Finset.univ.image S.nu
    · rcases Finset.mem_image.mp hα_nu with ⟨i, _, rfl⟩
      have hk0_pos : 0 < S.k0 := lt_of_le_of_lt (Nat.zero_le i.1) i.2
      have hrow_strict : ∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε < δ := by
        rcases hrow with ⟨hk0_eq, _⟩ | hlt
        · omega
        · exact hlt
      let f_i : A_fam := ⟨constSeq (chi (S.nu i)), hnu_mem i⟩
      have hscale_f_i : arcSolverIntScale S.K f_i.1 n =
          ((S.K n : ℤ) • chiInt (S.nu i)) := by
        apply arcSolverIntScale_eq_of_intToRatFinsupp
        ext ξ
        rw [intToRatFinsupp_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
          smul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ← intToRatFinsupp_apply (chiInt (S.nu i)) ξ, intToRatFinsupp_chiInt]
        change (S.K n : ℚ) * chi (S.nu i) ξ = (S.K n : ℚ) * constSeq (chi (S.nu i)) n ξ
        rw [constSeq_apply]
      have heval_nu : (φ.scale (S.K n) hK_pos) (S.nu i) =
          φ.eval (arcSolverIntScale S.K f_i.1 n) := by
        rw [hscale_f_i, ArcFun.eval_zsmul_eq (S.K n) hK_pos φ (chiInt (S.nu i))]
        have hchi_eq : chiInt (S.nu i) = Finsupp.single (S.nu i) (1 : ℤ) := rfl
        have hchi_eval : φ.eval (chiInt (S.nu i)) = φ (S.nu i) := by
          rw [hchi_eq, ArcFun.eval_single φ (S.nu i) one_ne_zero, one_zsmul]
        rw [hchi_eval]; rfl
      refine Or.inr ?_
      rw [heval_nu, hΓ_nu i, hcU f_i]
      have hcl_sub : closure (φ.eval (arcSolverIntScale S.K f_i.1 n)) ⊆
          closure (∑ h : C_fam, M f_i.1 h.1 • W h) :=
        closure_mono (heval_in_sumW f_i)
      refine hcl_sub.trans ?_
      rw [hsumW_eq f_i]
      rcases hex_M_ne f_i with ⟨h₀, hh₀⟩
      have hsum_pos : 0 < ∑ h ∈ C_fam, |(M f_i.1 h : ℝ)| := by
        refine Finset.sum_pos' (fun h _ ↦ abs_nonneg _) ⟨h₀.1, h₀.2, ?_⟩
        exact abs_pos.mpr (Int.cast_ne_zero.mpr hh₀)
      rw [closure_coe_image_Ioo_arc (by nlinarith)]
      have hlt_f_i := hrow_strict f_i.1 f_i.2
      exact Set.image_mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have hα_ψ : α ∈ F_ψ := Finset.mem_sdiff.mpr ⟨hαΓ, hα_nu⟩
      have hψ_eq : ψ α = V_ψ ⟨α, hα_ψ⟩ := dite_eq_left hα_ψ
      have hψ_le_Γ : ψ α = Γ α ∨ closure (ψ α) ⊆ Γ α := by
        rw [hψ_eq]; exact (hV_ψ ⟨α, hα_ψ⟩).2
      rcases hφ_le_ψ α with heq₁ | hcl₁
      · rcases hψ_le_Γ with heq₂ | hcl₂
        · exact Or.inl (heq₁.trans heq₂)
        · exact Or.inr (heq₁ ▸ hcl₂)
      · rcases hψ_le_Γ with heq₂ | hcl₂
        · exact Or.inr (heq₂ ▸ hcl₁)
        · exact Or.inr (hcl₁.trans (subset_closure.trans hcl₂))
  · rw [Γ.apply_eq_univ_of_notMem_support hαΓ]
    exact Or.inr (Set.subset_univ _)

/-- Matrix reduction of arc equations with the exact total-sum denominator formula
`ε = δ / ∑_{f ∈ A_fam} ∑_{h ∈ C_fam} |M f h|` under `S.k0 = 0 ∨ 2 ≤ A_fam.card` (in particular
whenever `A_fam = F ∪ {χ_{ν_i}}` for a nonempty family `F` linearly independent from constant
coordinate sequences). -/
theorem prop_arcEquation_reduction_exact (S : RationalStack κ)
    {A_fam C_fam : Finset (ℕ → (κ →₀ ℚ))}
    (hA_nonempty : A_fam.Nonempty)
    (hA_card : S.k0 = 0 ∨ 2 ≤ A_fam.card)
    (M : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    (N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    (hA_int : ∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n)
    (hC_int : ∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n)
    (hM : ∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n)
    (hN : ∀ n ∈ S.A, ∀ h ∈ C_fam,
      h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n)
    (hLI_on_A : ∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0)
    (hnu_mem : ∀ i : Fin S.k0, constSeq (chi (S.nu i)) ∈ A_fam)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : A_fam → Set UnitAddCircle) (hU : ∀ f : A_fam, IsOpenArcOfLen δ (U f))
    (Γ : ArcFun κ) (hΓ : Γ.IsDelta δ)
    (hΓ_nu : ∀ i : Fin S.k0, Γ (S.nu i) = U ⟨constSeq (chi (S.nu i)), hnu_mem i⟩) :
    let ε := δ / (∑ f ∈ A_fam, ∑ h ∈ C_fam, |(M f h : ℝ)|)
    ∃ (W : C_fam → Set UnitAddCircle), (∀ h : C_fam, IsOpenArcOfLen ε (W h)) ∧
      ∃ ψ : ArcFun κ,
      ψ.IsDelta ε ∧
      ψ.support = (by classical exact Γ.support \ Finset.univ.image S.nu) ∧
      ∀ n ∈ S.A, ∀ φ : ArcFun κ,
        ((φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
          ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h) →
        ((φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le Γ ∧
          ∀ f : A_fam, φ.eval (arcSolverIntScale S.K f.1 n) ⊆ U f) := by
  classical
  intro ε
  have hrow_ge_one : ∀ f ∈ A_fam, (1 : ℝ) ≤ ∑ h ∈ C_fam, |(M f h : ℝ)| := by
    intro f hf
    have hex : ∃ h ∈ C_fam, M f h ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have hf_zero : ∀ m ∈ S.A, f m = 0 := by
        intro m hm
        rw [hM m hm f hf]
        refine Finset.sum_eq_zero fun h hh ↦ ?_
        simp [h_all h hh]
      let f_sub : A_fam := ⟨f, hf⟩
      have hc_eq : (fun g : A_fam ↦ if g = f_sub then (1 : ℚ) else 0) = 0 := by
        apply hLI_on_A
        intro m hm
        rw [Finset.sum_eq_single f_sub]
        · simp [f_sub, hf_zero m hm]
        · intro g _ hgf; simp [hgf]
        · intro hnot; exact absurd (Finset.mem_univ f_sub) hnot
      have h10 : (1 : ℚ) = 0 := by simpa using congrFun hc_eq f_sub
      exact one_ne_zero h10
    rcases hex with ⟨h₀, hh₀C, hh₀ne⟩
    have h1 : (1 : ℝ) ≤ |(M f h₀ : ℝ)| := by
      have hint : (1 : ℤ) ≤ |M f h₀| := Int.one_le_abs hh₀ne
      exact_mod_cast hint
    exact h1.trans (Finset.single_le_sum (f := fun h ↦ |(M f h : ℝ)|)
      (fun h _ ↦ abs_nonneg _) hh₀C)
  rcases hA_nonempty with ⟨f₀, hf₀⟩
  have htot_ge_one : (1 : ℝ) ≤ ∑ f ∈ A_fam, ∑ h ∈ C_fam, |(M f h : ℝ)| :=
    (hrow_ge_one f₀ hf₀).trans
      (Finset.single_le_sum (f := fun f ↦ ∑ h ∈ C_fam, |(M f h : ℝ)|)
        (fun f _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hf₀)
  have htot_pos : 0 < ∑ f ∈ A_fam, ∑ h ∈ C_fam, |(M f h : ℝ)| := by linarith
  have hε0 : 0 < ε := div_pos hδ0 htot_pos
  have hε_le_δ : ε ≤ δ := div_le_self hδ0.le htot_ge_one
  have hrow_cond :
      (S.k0 = 0 ∧ ∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε ≤ δ) ∨
        (∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε < δ) := by
    rcases hA_card with hk0 | hcard2
    · refine Or.inl ⟨hk0, fun f hf ↦ ?_⟩
      have hle_tot : (∑ h ∈ C_fam, |(M f h : ℝ)|) ≤
          ∑ f' ∈ A_fam, ∑ h ∈ C_fam, |(M f' h : ℝ)| :=
        Finset.single_le_sum (f := fun f' ↦ ∑ h ∈ C_fam, |(M f' h : ℝ)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hf
      calc (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε
          ≤ (∑ f' ∈ A_fam, ∑ h ∈ C_fam, |(M f' h : ℝ)|) * ε :=
            mul_le_mul_of_nonneg_right hle_tot hε0.le
        _ = δ := mul_div_cancel₀ δ htot_pos.ne'
    · refine Or.inr fun f hf ↦ ?_
      have hcard_erase : 0 < (A_fam.erase f).card := by
        rw [Finset.card_erase_of_mem hf]
        omega
      rcases Finset.card_pos.mp hcard_erase with ⟨f₁, hf₁⟩
      have hf₁A : f₁ ∈ A_fam := Finset.mem_of_mem_erase hf₁
      have hf₁_pos : 0 < ∑ h ∈ C_fam, |(M f₁ h : ℝ)| :=
        lt_of_lt_of_le zero_lt_one (hrow_ge_one f₁ hf₁A)
      have herase_pos : 0 < ∑ f' ∈ A_fam.erase f, ∑ h ∈ C_fam, |(M f' h : ℝ)| :=
        lt_of_lt_of_le hf₁_pos
          (Finset.single_le_sum (f := fun f' ↦ ∑ h ∈ C_fam, |(M f' h : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hf₁)
      have hlt_tot : (∑ h ∈ C_fam, |(M f h : ℝ)|) <
          ∑ f' ∈ A_fam, ∑ h ∈ C_fam, |(M f' h : ℝ)| := by
        rw [← Finset.add_sum_erase A_fam _ hf]
        linarith
      calc (∑ h ∈ C_fam, |(M f h : ℝ)|) * ε
          < (∑ f' ∈ A_fam, ∑ h ∈ C_fam, |(M f' h : ℝ)|) * ε :=
            mul_lt_mul_of_pos_right hlt_tot hε0
        _ = δ := mul_div_cancel₀ δ htot_pos.ne'
  exact prop_arcEquation_reduction S M N hA_int hC_int hM hN hLI_on_A hnu_mem
    hδ0 hδ1 hε0 hε_le_δ hrow_cond U hU Γ hΓ hΓ_nu

/-- Explicit single constant-pivot rational stack (`S.k0 = 1`, `A_fam.card = 1`) satisfying all
other hypotheses of `prop_arcEquation_reduction_exact` for which the total-sum arc-length formula
`ε = δ / ∑_{f ∈ A_fam} ∑_{h ∈ C_fam} |M f h|` fails. -/
theorem counterexample_lema3_3_single_constPivot (ν₀ : κ) :
    ∃ (S : RationalStack κ) (A_fam C_fam : Finset (ℕ → (κ →₀ ℚ)))
      (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
      (hnu_mem : ∀ i : Fin S.k0, constSeq (chi (S.nu i)) ∈ A_fam)
      (δ : ℝ) (U : A_fam → Set UnitAddCircle) (Γ : ArcFun κ),
      S.k0 = 1 ∧
      A_fam = {constSeq (chi ν₀)} ∧
      C_fam = {constSeq (chi ν₀)} ∧
      (∀ h ∈ C_fam, ∃ (i : Fin S.k1) (j : Fin (S.l i)), ∃ g ∈ S.B i j,
        ∀ n : ℕ, intToRatFinsupp (g n) = (S.K n : ℚ) • h n) ∧
      A_fam.Nonempty ∧
      A_fam.card = 1 ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam,
        h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) ∧
      (∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0) ∧
      0 < δ ∧ δ < 1 / 2 ∧
      (∀ f : A_fam, IsOpenArcOfLen δ (U f)) ∧
      Γ.IsDelta δ ∧
      (∀ i : Fin S.k0, S.nu i ∈ Γ.support) ∧
      (∀ i : Fin S.k0, Γ (S.nu i) = U ⟨constSeq (chi (S.nu i)), hnu_mem i⟩) ∧
      let ε := δ / (∑ f ∈ A_fam, ∑ h ∈ C_fam, |(M f h : ℝ)|)
      ε < 1 / 2 ∧
      ¬ (∃ (W : C_fam → Set UnitAddCircle), (∀ h : C_fam, IsOpenArcOfLen ε (W h)) ∧
          ∃ ψ : ArcFun κ,
            ψ.IsDelta ε ∧
            ψ.support = (by classical exact Γ.support \ Finset.univ.image S.nu) ∧
            ∀ n ∈ S.A, ∀ φ : ArcFun κ,
              ((φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
                ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h) →
              ((φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le Γ ∧
                ∀ f : A_fam, φ.eval (arcSolverIntScale S.K f.1 n) ⊆ U f)) := by
  classical
  let h_int : ℕ → (κ →₀ ℤ) := fun n ↦ ((n + 2).factorial : ℤ) • chiInt ν₀
  have hh_eval : ∀ n : ℕ, h_int n ν₀ = ((n + 2).factorial : ℤ) := fun n ↦ by
    change (((n + 2).factorial : ℤ) • Finsupp.single ν₀ (1 : ℤ)) ν₀ = _
    rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  let S : RationalStack κ :=
    { T := 1
      hT := Nat.one_pos
      A := Set.univ
      hA := Set.infinite_univ
      k0 := 1
      k1 := 1
      hk01 := le_rfl
      hk1 := Nat.one_pos
      l := fun _ ↦ 1
      nu := fun _ ↦ ν₀
      zeta := fun _ _ ↦ ν₀
      K := fun n ↦ (n + 2).factorial
      hK_ge := fun n ↦ by
        have h2 : (2 : ℕ).factorial = 2 := rfl
        rw [← h2]
        exact Nat.factorial_le (Nat.le_add_left 2 n)
      hK_dvd := fun n _ ↦ by
        rw [mul_one]
        exact Nat.factorial_dvd_factorial (Nat.le_add_right n 2)
      B := fun _ _ ↦ {h_int}
      prop_i := fun _ _ _ ↦ rfl
      prop_ii_nu := fun i j _ ↦ Subsingleton.elim i j
      prop_ii_disj := fun _ j hj ↦ absurd hj (by omega)
      prop_ii_zeta := fun j₁ _ hj₁ ↦ absurd hj₁ (by omega)
      prop_iii := fun _ _ h hh n _ ↦ by
        rw [Finset.mem_singleton.mp hh, Finsupp.mem_support_iff, hh_eval n]
        exact Int.natCast_ne_zero.mpr (Nat.factorial_pos (n + 2)).ne'
      prop_iv := fun i i_star hlt ↦ absurd hlt (by omega)
      prop_v := fun _ _ h hh ↦ by
        rw [Finset.mem_singleton.mp hh]
        have hfn :
            (fun n : ℕ ↦ (h_int n ν₀ : ℝ) / ((n + 2).factorial : ℝ)) = fun _ ↦ 1 := by
          funext n
          have hpos : ((n + 2).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_pos (n + 2)).ne'
          rw [hh_eval n, Int.cast_natCast, div_self hpos]
        rw [hfn]
        exact ⟨Or.inl monotoneOn_const, Or.inr (Or.inr ⟨1, tendsto_const_nhds⟩)⟩
      prop_vi := fun _ _ ↦ by
        refine ⟨h_int, Finset.mem_singleton_self h_int, fun _ ↦ 1, ?_, ?_⟩
        · intro h
          have hh_eq : h.1 = h_int := Finset.mem_singleton.mp h.2
          dsimp only
          rw [hh_eq]
          have hfn : (fun n : ℕ ↦ (h_int n ν₀ : ℝ) / (h_int n ν₀ : ℝ)) = fun _ ↦ 1 := by
            funext n
            have hne : (h_int n ν₀ : ℝ) ≠ 0 := by
              rw [hh_eval n]
              exact_mod_cast (Nat.factorial_pos (n + 2)).ne'
            exact div_self hne
          rw [hfn]
          exact tendsto_const_nhds
        · rw [linearIndependent_iff']
          intro s g hg i hi
          have hsub : ∀ x : ({h_int} : Finset (ℕ → (κ →₀ ℤ))), x = i := fun x ↦
            Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp i.2).symm)
          have hs : s = {i} := by
            ext x
            simp only [Finset.mem_singleton]
            exact ⟨fun _ ↦ hsub x, fun hx ↦ hx ▸ hi⟩
          rw [hs, Finset.sum_singleton] at hg
          simpa using hg
      prop_vii := fun _ j' j hlt ↦ absurd hlt (by omega)
      prop_viii := fun _ ↦ ⟨⟨0, Nat.one_pos⟩, by simp [h_int]⟩
      prop_ix := fun _ _ h hh ↦ by
        rw [Finset.mem_singleton.mp hh]
        intro m _ n _ hmn
        dsimp only
        have hm : |h_int m ν₀| = ((m + 2).factorial : ℤ) := by
          rw [hh_eval m, abs_of_nonneg (Nat.cast_nonneg _)]
        have hn : |h_int n ν₀| = ((n + 2).factorial : ℤ) := by
          rw [hh_eval n, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hm, hn]
        exact_mod_cast (show (m + 2).factorial < (n + 2).factorial from by
          calc (m + 2).factorial < (m + 3) * (m + 2).factorial :=
                lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
            _ = (m + 3).factorial := (Nat.factorial_succ (m + 2)).symm
            _ ≤ (n + 2).factorial := Nat.factorial_le (by omega))
      prop_x := fun _ _ h h_star hh hh_star hne ↦
        absurd ((Finset.mem_singleton.mp hh).trans (Finset.mem_singleton.mp hh_star).symm) hne
      prop_xi := fun _ i hi ↦ absurd hi (by omega) }
  let f₀ : ℕ → (κ →₀ ℚ) := constSeq (chi ν₀)
  let A_fam : Finset (ℕ → (κ →₀ ℚ)) := {f₀}
  let C_fam : Finset (ℕ → (κ →₀ ℚ)) := {f₀}
  let M : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ := fun _ _ ↦ 1
  let N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ := fun _ _ ↦ 1
  have hnu_mem : ∀ i : Fin S.k0, constSeq (chi (S.nu i)) ∈ A_fam :=
    fun _ ↦ Finset.mem_singleton_self f₀
  let δ : ℝ := 1 / 4
  let U : A_fam → Set UnitAddCircle :=
    fun _ ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 (1 / 4)
  let Γ : ArcFun κ := centeredArcFun {ν₀} (fun _ ↦ 1 / 8) (1 / 4) (by norm_num)
  have hΓ_ν₀ : Γ ν₀ = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 (1 / 4) := by
    rw [centeredArcFun_apply_of_mem (Finset.mem_singleton_self ν₀)]
    congr 2 <;> norm_num
  have hΓ_supp : Γ.support = {ν₀} :=
    centeredArcFun_support {ν₀} (fun _ ↦ 1 / 8) (by norm_num) (by norm_num)
  have hΓ_delta : Γ.IsDelta δ :=
    centeredArcFun_isDelta {ν₀} (fun _ ↦ 1 / 8) (by norm_num) (by norm_num)
  have hint_f₀ : ∀ n : ℕ, intToRatFinsupp (h_int n) = (S.K n : ℚ) • f₀ n := fun n ↦ by
    ext ξ
    simp [h_int, f₀, S, Finsupp.smul_apply, smul_eq_mul, intToRatFinsupp_chiInt]
  refine ⟨S, A_fam, C_fam, M, N, hnu_mem, δ, U, Γ, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hΓ_delta, ?_, ?_, ?_⟩
  · intro h hh
    rw [Finset.mem_singleton.mp hh]
    exact ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩, h_int, Finset.mem_singleton_self h_int, hint_f₀⟩
  · exact ⟨f₀, Finset.mem_singleton_self f₀⟩
  · exact Finset.card_singleton f₀
  · intro n _ f hf
    rw [Finset.mem_singleton.mp hf]
    exact ⟨h_int n, hint_f₀ n⟩
  · intro n _ h hh
    rw [Finset.mem_singleton.mp hh]
    exact ⟨h_int n, hint_f₀ n⟩
  · intro n _ f hf
    rw [Finset.mem_singleton.mp hf]
    simp [C_fam, M]
  · intro n _ h hh
    rw [Finset.mem_singleton.mp hh]
    simp [A_fam, N, S]
  · intro c hc
    funext x
    have hx : x = ⟨f₀, Finset.mem_singleton_self f₀⟩ :=
      Subtype.ext (Finset.mem_singleton.mp x.2)
    have h0 := hc 0 (Set.mem_univ 0)
    rw [Fintype.sum_subsingleton _ ⟨f₀, Finset.mem_singleton_self f₀⟩] at h0
    have hval := DFunLike.congr_fun h0 ν₀
    have hchi1 : f₀ 0 ν₀ = 1 := Finsupp.single_eq_same
    rw [Finsupp.smul_apply, smul_eq_mul, hchi1, mul_one, Finsupp.zero_apply] at hval
    exact hx ▸ hval
  · norm_num [δ]
  · norm_num [δ]
  · intro _
    exact ⟨by norm_num [δ], 0, by simp [U, δ]⟩
  · intro _
    rw [hΓ_supp]
    exact Finset.mem_singleton_self ν₀
  · intro _
    exact hΓ_ν₀
  · dsimp only
    have hε_eq : δ / (∑ f ∈ A_fam, ∑ h ∈ C_fam, |(M f h : ℝ)|) = 1 / 4 := by
      norm_num [δ, A_fam, C_fam, M]
    refine ⟨by rw [hε_eq]; norm_num, ?_⟩
    rintro ⟨W, hW, ψ, -, hψ_supp, hsol⟩
    have himg_nu : Finset.univ.image S.nu = {ν₀} := by
      ext x
      simp [S]
    have hψ_empty : ψ.support = ∅ := by
      have hconv : (by classical exact Γ.support \ Finset.univ.image S.nu) =
          Γ.support \ Finset.univ.image S.nu := by
        congr
      rw [hψ_supp, hconv, hΓ_supp, himg_nu, Finset.sdiff_self]
    have hψ_univ : ∀ α : κ, ψ α = Set.univ := fun α ↦
      ψ.apply_eq_univ_of_notMem_support (by simp [hψ_empty])
    let h₀_sub : C_fam := ⟨f₀, Finset.mem_singleton_self f₀⟩
    have hWh₀ : IsOpenArcOfLen (1 / 4) (W h₀_sub) := hε_eq ▸ hW h₀_sub
    rcases hWh₀ with ⟨-, a, hWa⟩
    have hK₀ : S.K 0 = 2 := rfl
    have hscale₀ : arcSolverIntScale S.K f₀ 0 = ((2 : ℕ) : ℤ) • chiInt ν₀ := by
      rw [show ((2 : ℕ) : ℤ) • chiInt ν₀ = h_int 0 from rfl]
      exact arcSolverIntScale_eq_of_intToRatFinsupp (hint_f₀ 0)
    have heval₀ : ∀ φ : ArcFun κ, φ.eval (arcSolverIntScale S.K f₀ 0) = 2 • φ ν₀ := fun φ ↦ by
      rw [hscale₀, ArcFun.eval_zsmul_eq 2 (by norm_num) φ (chiInt ν₀)]
      have hchi_eval : φ.eval (chiInt ν₀) = φ ν₀ := by
        change φ.eval (Finsupp.single ν₀ (1 : ℤ)) = φ ν₀
        rw [ArcFun.eval_single φ ν₀ one_ne_zero, one_zsmul]
      rw [hchi_eval]
      rfl
    have hne_Γ : ∀ b : ℝ, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo b (b + 1 / 8) ≠ Γ ν₀ := by
      intro b hEq
      have hcl : closure (((↑) : ℝ → UnitAddCircle) '' Set.Ioo b (b + 1 / 8)) =
          closure (Γ ν₀) := congrArg closure hEq
      rw [hΓ_ν₀, closure_coe_image_Ioo_arc (by linarith),
        closure_coe_image_Ioo_arc (by norm_num)] at hcl
      have h0_mem : ((0 : ℝ) : UnitAddCircle) ∈
          ((↑) : ℝ → UnitAddCircle) '' Set.Icc b (b + 1 / 8) := by
        rw [hcl]
        exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hq_mem : ((1 / 4 : ℝ) : UnitAddCircle) ∈
          ((↑) : ℝ → UnitAddCircle) '' Set.Icc b (b + 1 / 8) := by
        rw [hcl]
        exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
      rcases h0_mem with ⟨s, ⟨hs1, hs2⟩, hs_eq⟩
      rcases hq_mem with ⟨t, ⟨ht1, ht2⟩, ht_eq⟩
      have hsub : ((t - s - 1 / 4 : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, ht_eq, hs_eq, AddCircle.coe_zero,
          sub_zero, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hsub
      rcases hsub with ⟨m, hm⟩
      simp only [zsmul_eq_mul, mul_one] at hm
      have hm_lt : m < 0 := by exact_mod_cast (by linarith : (m : ℝ) < 0)
      have hm_gt : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
      omega
    have hcl_sub : ∀ c₀ : ℝ, a ≤ 2 * c₀ - 1 / 16 → 2 * c₀ + 1 / 16 ≤ a + 1 / 4 →
        ((↑) : ℝ → UnitAddCircle) '' Set.Icc (2 * c₀ - 1 / 16) (2 * c₀ + 1 / 16) ⊆ Γ ν₀ := by
      intro c₀ hlo hhi
      let φ : ArcFun κ := centeredArcFun {ν₀} (fun _ ↦ c₀) (1 / 16) (by norm_num)
      have hφ_scale : 2 • φ ν₀ =
          ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (2 * c₀ - 1 / 16) (2 * c₀ + 1 / 16) := by
        have hsc := centeredArcFun_scale_apply_of_mem {ν₀} (fun _ ↦ c₀) (γ := 1 / 16)
          (by norm_num) (S := 2) (by norm_num) (Finset.mem_singleton_self ν₀)
        rw [ArcFun.scale_apply] at hsc
        refine hsc.trans ?_
        congr 2 <;> ring
      have hle_ψ : (φ.scale (S.K 0) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge 0))).Le ψ :=
        fun α ↦ Or.inr (by rw [hψ_univ α]; exact Set.subset_univ _)
      have heval_W : ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 0) ⊆ W h := by
        intro h
        have hh_eq : h = h₀_sub := Subtype.ext (Finset.mem_singleton.mp h.2)
        rw [hh_eq, hWa]
        change φ.eval (arcSolverIntScale S.K f₀ 0) ⊆ _
        rw [heval₀ φ, hφ_scale]
        exact Set.image_mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hle_Γ := (hsol 0 (Set.mem_univ 0) φ ⟨hle_ψ, heval_W⟩).1 ν₀
      have hsc_apply :
          (φ.scale (S.K 0) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge 0))) ν₀ = 2 • φ ν₀ := by
        simp [hK₀]
      rw [hsc_apply, hφ_scale] at hle_Γ
      rcases hle_Γ with heq | hcl
      · exact absurd (by
          convert heq using 2
          congr 1
          ring) (hne_Γ (2 * c₀ - 1 / 16))
      · rwa [closure_coe_image_Ioo_arc (by linarith)] at hcl
    have ha_mem : ((a : ℝ) : UnitAddCircle) ∈ Γ ν₀ := by
      have hsub₁ := hcl_sub (a / 2 + 1 / 32) (by linarith) (by linarith)
      exact hsub₁ ⟨a, ⟨by linarith, by linarith⟩, rfl⟩
    have haq_mem : ((a + 1 / 4 : ℝ) : UnitAddCircle) ∈ Γ ν₀ := by
      have hsub₂ := hcl_sub (a / 2 + 3 / 32) (by linarith) (by linarith)
      exact hsub₂ ⟨a + 1 / 4, ⟨by linarith, by linarith⟩, rfl⟩
    rw [hΓ_ν₀] at ha_mem haq_mem
    rcases ha_mem with ⟨u, ⟨hu1, hu2⟩, hu_eq⟩
    rcases haq_mem with ⟨v, ⟨hv1, hv2⟩, hv_eq⟩
    have hsub : ((v - u - 1 / 4 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hv_eq, hu_eq]
      rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [AddCircle.coe_eq_zero_iff] at hsub
    rcases hsub with ⟨m, hm⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    have hm_lt : m < 0 := by exact_mod_cast (by linarith : (m : ℝ) < 0)
    have hm_gt : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
    omega

end Reduction

end Papers.arxiv_2210_08688
