module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v1, 2022-08-25),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Multi-Objective Filter Mechanism and Filter Convergence

Formalization of the multi-objective filter acceptance and update mechanism together with the
abstract filter-iteration feasibility convergence theorems from Manuel Berkemeier and Sebastian
Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using Inexact
Gradients* (`arXiv:2208.12094v1`).

## Main declarations

- **Multi-objective filter and acceptability**:
  `Papers.arxiv_2208_12094.IsAcceptablePair`,
  `Papers.arxiv_2208_12094.isAcceptablePair_def`,
  `Papers.arxiv_2208_12094.isAcceptablePair_empty`,
  `Papers.arxiv_2208_12094.isAcceptablePair_insert_iff`,
  `Papers.arxiv_2208_12094.isAcceptablePair_mono`,
  `Papers.arxiv_2208_12094.addToFilter`,
  `Papers.arxiv_2208_12094.mem_addToFilter_iff`,
  `Papers.arxiv_2208_12094.addToFilter_def`,
  `Papers.arxiv_2208_12094.mem_addToFilter_self`,
  `Papers.arxiv_2208_12094.addToFilter_subset_insert`,
  `Papers.arxiv_2208_12094.isAcceptablePair_of_addToFilter`,
  `Papers.arxiv_2208_12094.isAcceptablePair_of_le`,
  `Papers.arxiv_2208_12094.isAcceptablePair_seq_of_step`.
- **Infinitely many filter iterations imply feasibility**:
  `Papers.arxiv_2208_12094.exists_forall_mem_filterIndices_lt`,
  `Papers.arxiv_2208_12094.tendsto_nth_filterIndices_zero`,
  `Papers.arxiv_2208_12094.tendsto_filterIndices_zero`,
  `Papers.arxiv_2208_12094.tendsto_zero_of_infinite_filterIndices`.

## Source correspondence

Anchored to `trm_filters.tex` (`arXiv:2208.12094v1`):

- `\label{def:filter}`: `IsAcceptablePair`, `addToFilter`, `mem_addToFilter_iff`,
  `isAcceptablePair_of_addToFilter`.
- `\label{thm:infinite_filter_iters_imply_feasibility}` (Fletcher–Leyffer filter feasibility
  lemma): `exists_forall_mem_filterIndices_lt`, `tendsto_nth_filterIndices_zero`,
  `tendsto_filterIndices_zero`.
- `\label{mythm:infinite_filter_iters_imply_feasibility}` (full-sequence filter feasibility):
  `tendsto_zero_of_infinite_filterIndices`.

## Formalization Notes

1. **`\label{mythm:infinite_filter_iters_imply_feasibility}`**:
   In the final step of the proof, the source invokes filter acceptability directly against the
   earlier filter entry `(\theta_{\kappa_2(k)}, \Phi_{\kappa_2(k)})`, although intermediate filter
   updates between `\kappa_2(k)` and `\kappa_1^*(k_+)` may have pruned that entry from the filter.
   `isAcceptablePair_of_addToFilter` and `isAcceptablePair_of_le` establish rigorously that pruning
   dominated entries never weakens acceptability, so acceptability against the later filter
   still enforces the pairwise envelope condition against every earlier filter entry.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2208_12094

section MultiobjectiveFilter

/-- A pair `(θval, fval)` is acceptable for the filter `F` with margin `γθ` if for every
`(θⱼ, fⱼ) ∈ F`, either `θval ≤ (1 - γθ) * θⱼ` or `fval ≤ fⱼ - γθ * θⱼ`. -/
def IsAcceptablePair (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) : Prop :=
  ∀ p ∈ F, θval ≤ (1 - γθ) * p.1 ∨ fval ≤ p.2 - γθ * p.1

lemma isAcceptablePair_def (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) :
    IsAcceptablePair γθ F θval fval ↔
      ∀ p ∈ F, θval ≤ (1 - γθ) * p.1 ∨ fval ≤ p.2 - γθ * p.1 :=
  Iff.rfl

@[simp]
lemma isAcceptablePair_empty (γθ θval fval : ℝ) :
    IsAcceptablePair γθ ∅ θval fval := by
  intro p hp
  simp at hp

@[simp, grind =]
lemma isAcceptablePair_insert_iff (γθ : ℝ) (p : ℝ × ℝ) (F : Finset (ℝ × ℝ))
    (θval fval : ℝ) :
    IsAcceptablePair γθ (insert p F) θval fval ↔
      (θval ≤ (1 - γθ) * p.1 ∨ fval ≤ p.2 - γθ * p.1) ∧
        IsAcceptablePair γθ F θval fval := by
  simp [isAcceptablePair_def]

/-- Acceptability is antitone in the filter: any pair acceptable for a larger filter `F₂` is
acceptable for any subfilter `F₁ ⊆ F₂`. -/
theorem isAcceptablePair_mono {γθ θval fval : ℝ} {F₁ F₂ : Finset (ℝ × ℝ)} (hsub : F₁ ⊆ F₂)
    (hacc : IsAcceptablePair γθ F₂ θval fval) :
    IsAcceptablePair γθ F₁ θval fval :=
  fun p hp ↦ hacc p (hsub hp)

/-- Update a filter `F` by inserting `(θval, fval)` and pruning all entries `(θⱼ, fⱼ) ∈ F`
dominated in the envelope sense `θval ≤ θⱼ` and `fval - γθ * θval ≤ fⱼ - γθ * θⱼ`. -/
noncomputable def addToFilter (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact insert (θval, fval)
    (F.filter fun p ↦ ¬ (θval ≤ p.1 ∧ fval - γθ * θval ≤ p.2 - γθ * p.1))

@[simp, grind =]
lemma mem_addToFilter_iff (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) (p : ℝ × ℝ) :
    p ∈ addToFilter γθ F θval fval ↔
      p = (θval, fval) ∨
        p ∈ F ∧ ¬ (θval ≤ p.1 ∧ fval - γθ * θval ≤ p.2 - γθ * p.1) := by
  classical
  simp [addToFilter]

lemma addToFilter_def (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) :
    (addToFilter γθ F θval fval : Set (ℝ × ℝ)) =
      insert (θval, fval)
        {p ∈ (F : Set (ℝ × ℝ)) | ¬ (θval ≤ p.1 ∧ fval - γθ * θval ≤ p.2 - γθ * p.1)} := by
  ext p
  simp [mem_addToFilter_iff]

/-- The newly added pair `(θval, fval)` always belongs to `addToFilter γθ F θval fval`. -/
theorem mem_addToFilter_self (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) :
    (θval, fval) ∈ addToFilter γθ F θval fval :=
  (mem_addToFilter_iff γθ F θval fval (θval, fval)).mpr (Or.inl rfl)

/-- Every element of `addToFilter γθ F θval fval` belongs to `insert (θval, fval) F`. -/
theorem addToFilter_subset_insert (γθ : ℝ) (F : Finset (ℝ × ℝ)) (θval fval : ℝ) :
    addToFilter γθ F θval fval ⊆ insert (θval, fval) F := by
  intro p hp
  rw [mem_addToFilter_iff] at hp
  rcases hp with rfl | ⟨hpF, _⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem hpF

/-- When `γθ ≤ 1`, pruning dominated entries does not weaken filter acceptability: any pair
acceptable for `addToFilter γθ F θ₀ f₀` is acceptable both for `F` and for `(θ₀, f₀)`. -/
theorem isAcceptablePair_of_addToFilter {γθ θ₀ f₀ θval fval : ℝ} {F : Finset (ℝ × ℝ)}
    (hγ : γθ ≤ 1) (hacc : IsAcceptablePair γθ (addToFilter γθ F θ₀ f₀) θval fval) :
    IsAcceptablePair γθ F θval fval ∧
      (θval ≤ (1 - γθ) * θ₀ ∨ fval ≤ f₀ - γθ * θ₀) := by
  have hself : θval ≤ (1 - γθ) * θ₀ ∨ fval ≤ f₀ - γθ * θ₀ :=
    hacc (θ₀, f₀) (mem_addToFilter_self γθ F θ₀ f₀)
  refine ⟨fun p hp ↦ ?_, hself⟩
  by_cases hdom : θ₀ ≤ p.1 ∧ f₀ - γθ * θ₀ ≤ p.2 - γθ * p.1
  · rcases hself with hθ | hf
    · exact Or.inl (hθ.trans (mul_le_mul_of_nonneg_left hdom.1 (sub_nonneg.mpr hγ)))
    · exact Or.inr (hf.trans hdom.2)
  · exact hacc p ((mem_addToFilter_iff γθ F θ₀ f₀ p).mpr (Or.inr ⟨hp, hdom⟩))

/-- Along a sequence of filters evolving via `addToFilter` on indices in `Z` and staying constant
outside `Z`, acceptability for `F b` implies acceptability for `F a` whenever `a ≤ b` and
`γθ ≤ 1`. -/
theorem isAcceptablePair_of_le {γθ θval fval : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ} (hγ : γθ ≤ 1)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k) {a b : ℕ} (hab : a ≤ b)
    (hacc : IsAcceptablePair γθ (F b) θval fval) :
    IsAcceptablePair γθ (F a) θval fval := by
  induction b, hab using Nat.le_induction with
  | base => exact hacc
  | succ n _ ih =>
    apply ih
    by_cases hn : n ∈ Z
    · rw [hZ_add n hn] at hacc
      exact (isAcceptablePair_of_addToFilter hγ hacc).1
    · rwa [hZ_keep n hn] at hacc

/-- Loop invariant for algorithmic filter sequences: starting from `F 0 = ∅`, if filter steps
accept a pair acceptable for the updated filter and non-filter steps either hold the point fixed
or produce a pair acceptable for the current filter, then `(θ k, f k)` is acceptable for `F k`
at every iteration `k`. -/
theorem isAcceptablePair_seq_of_step {γθ : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ} (hF0 : F 0 = ∅)
    (hZ_step : ∀ k ∈ Z, IsAcceptablePair γθ (F (k + 1)) (θ (k + 1)) (f (k + 1)))
    (hnonZ_step : ∀ k ∉ Z, F (k + 1) = F k ∧
      ((θ (k + 1) = θ k ∧ f (k + 1) = f k) ∨
        IsAcceptablePair γθ (F k) (θ (k + 1)) (f (k + 1)))) :
    ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k) := by
  intro k
  induction k with
  | zero => simp [hF0]
  | succ k ih =>
    by_cases hk : k ∈ Z
    · exact hZ_step k hk
    · rcases hnonZ_step k hk with ⟨hFk, ⟨hθ, hf⟩ | hacc⟩
      · rwa [hFk, hθ, hf]
      · rwa [hFk]

end MultiobjectiveFilter

section InfiniteFilterConvergence

private lemma not_mem_of_lt_of_nonneg_of_add_mem {γθ : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ} (hγ_lt : γθ < 1)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k)
    (hacc : ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k))
    {m n : ℕ} (hm : m ∈ Z) (hmn : m < n) :
    θ n ≤ (1 - γθ) * θ m ∨ f n ≤ f m - γθ * θ m := by
  have hacc_succ : IsAcceptablePair γθ (F (m + 1)) (θ n) (f n) :=
    isAcceptablePair_of_le hγ_lt.le hZ_add hZ_keep hmn (hacc n)
  rw [hZ_add m hm] at hacc_succ
  exact (isAcceptablePair_of_addToFilter hγ_lt.le hacc_succ).2

/-- On the set of filter-update indices `Z`, the constraint violation sequence `θ k` falls
eventually below every `ε > 0`. -/
theorem exists_forall_mem_filterIndices_lt {γθ : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ}
    (hγ_pos : 0 < γθ) (hγ_lt : γθ < 1)
    (hθ_nonneg : ∀ k, 0 ≤ θ k)
    (hθ_bdd : ∃ θmax, ∀ k, θ k ≤ θmax)
    (hf_bdd : ∃ fmin fmax, ∀ k, fmin ≤ f k ∧ f k ≤ fmax)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k)
    (hacc : ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ∈ Z, N ≤ k → θ k < ε := by
  classical
  rcases hθ_bdd with ⟨θmax, hθmax⟩
  rcases hf_bdd with ⟨fmin, fmax, hf_bounds⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  let Zε : Set ℕ := {k ∈ Z | ε ≤ θ k}
  have hZε_inf : Zε.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    rcases hbad (N + 1) with ⟨k, hkZ, hNk, hkθ⟩
    exact ⟨k, ⟨hkZ, hkθ⟩, by omega⟩
  have hZε_pred : (Set.ofPred (· ∈ Zε)).Infinite := by
    simpa [Set.ofPred] using hZε_inf
  let kseq : ℕ → ℕ := Nat.nth (· ∈ Zε)
  have hkseq_mono : StrictMono kseq := Nat.nth_strictMono hZε_pred
  have hkseq_mem : ∀ n, kseq n ∈ Zε := Nat.nth_mem_of_infinite hZε_pred
  let K : Set (ℝ × ℝ) := Set.Icc 0 θmax ×ˢ Set.Icc fmin fmax
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hx_mem : ∀ n, (θ (kseq n), f (kseq n)) ∈ K := fun n ↦
    ⟨⟨hθ_nonneg (kseq n), hθmax (kseq n)⟩, hf_bounds (kseq n)⟩
  rcases hK_compact.tendsto_subseq hx_mem with ⟨⟨θstar, fstar⟩, _, φ, hφ_mono, hφ_lim⟩
  have hθ_lim : Filter.Tendsto (fun r ↦ θ (kseq (φ r))) Filter.atTop (nhds θstar) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hf_lim : Filter.Tendsto (fun r ↦ f (kseq (φ r))) Filter.atTop (nhds fstar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hη : 0 < γθ * ε / 2 := by positivity
  rw [Metric.tendsto_atTop] at hθ_lim hf_lim
  rcases hθ_lim (γθ * ε / 2) hη with ⟨R₁, hR₁⟩
  rcases hf_lim (γθ * ε / 2) hη with ⟨R₂, hR₂⟩
  let r := max R₁ R₂
  have hθr : |θ (kseq (φ r)) - θstar| < γθ * ε / 2 := by
    simpa [Real.dist_eq] using hR₁ r (le_max_left _ _)
  have hθr1 : |θ (kseq (φ (r + 1))) - θstar| < γθ * ε / 2 := by
    simpa [Real.dist_eq] using hR₁ (r + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hfr : |f (kseq (φ r)) - fstar| < γθ * ε / 2 := by
    simpa [Real.dist_eq] using hR₂ r (le_max_right _ _)
  have hfr1 : |f (kseq (φ (r + 1))) - fstar| < γθ * ε / 2 := by
    simpa [Real.dist_eq] using hR₂ (r + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  let m := kseq (φ r)
  let n := kseq (φ (r + 1))
  have hmn : m < n := hkseq_mono (hφ_mono (Nat.lt_succ_self r))
  have hmZε : m ∈ Zε := hkseq_mem (φ r)
  have hpair := not_mem_of_lt_of_nonneg_of_add_mem hγ_lt hZ_add hZ_keep hacc hmZε.1 hmn
  have hγε_le : γθ * ε ≤ γθ * θ m := mul_le_mul_of_nonneg_left hmZε.2 hγ_pos.le
  rcases hpair with hθ_step | hf_step
  · have hdiff : θ m - θ n < γθ * ε := by
      have h1 : θ m - θstar < γθ * ε / 2 := (abs_lt.mp hθr).2
      have h2 : -(γθ * ε / 2) < θ n - θstar := (abs_lt.mp hθr1).1
      linarith
    linarith
  · have hdiff : f m - f n < γθ * ε := by
      have h1 : f m - fstar < γθ * ε / 2 := (abs_lt.mp hfr).2
      have h2 : -(γθ * ε / 2) < f n - fstar := (abs_lt.mp hfr1).1
      linarith
    linarith

/-- The increasing enumeration of filter iterations `n ↦ θ (Nat.nth (· ∈ Z) n)` converges to
`0` whenever `Z` is infinite. -/
theorem tendsto_nth_filterIndices_zero {γθ : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ}
    (hγ_pos : 0 < γθ) (hγ_lt : γθ < 1)
    (hθ_nonneg : ∀ k, 0 ≤ θ k)
    (hθ_bdd : ∃ θmax, ∀ k, θ k ≤ θmax)
    (hf_bdd : ∃ fmin fmax, ∀ k, fmin ≤ f k ∧ f k ≤ fmax)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k)
    (hacc : ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k))
    (hZ_inf : Z.Infinite) :
    Filter.Tendsto (fun n : ℕ ↦ θ (Nat.nth (· ∈ Z) n)) Filter.atTop (nhds 0) := by
  have hlim := exists_forall_mem_filterIndices_lt hγ_pos hγ_lt hθ_nonneg hθ_bdd hf_bdd
    hZ_add hZ_keep hacc
  have hZ_pred : (Set.ofPred (· ∈ Z)).Infinite := by
    simpa [Set.ofPred] using hZ_inf
  have hmono : StrictMono (Nat.nth (· ∈ Z)) := Nat.nth_strictMono hZ_pred
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hlim ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmem : Nat.nth (· ∈ Z) n ∈ Z := Nat.nth_mem_of_infinite hZ_pred n
  have hNle : N ≤ Nat.nth (· ∈ Z) n := hn.trans (hmono.id_le n)
  have hlt : θ (Nat.nth (· ∈ Z) n) < ε := hN _ hmem hNle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ_nonneg _)]
  exact hlt

/-- Restricted to the filter-index set `Z`, the constraint violation `θ k` tends to `0` along
`atTop ⊓ principal Z`. -/
theorem tendsto_filterIndices_zero {γθ : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ}
    (hγ_pos : 0 < γθ) (hγ_lt : γθ < 1)
    (hθ_nonneg : ∀ k, 0 ≤ θ k)
    (hθ_bdd : ∃ θmax, ∀ k, θ k ≤ θmax)
    (hf_bdd : ∃ fmin fmax, ∀ k, fmin ≤ f k ∧ f k ≤ fmax)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k)
    (hacc : ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k)) :
    Filter.Tendsto θ (Filter.atTop ⊓ Filter.principal Z) (nhds 0) := by
  have hlim := exists_forall_mem_filterIndices_lt hγ_pos hγ_lt hθ_nonneg hθ_bdd hf_bdd
    hZ_add hZ_keep hacc
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases hlim ε hε with ⟨N, hN⟩
  rw [Filter.eventually_inf_principal]
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk hkZ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ_nonneg k)]
  exact hN k hkZ hk

private lemma f_antitone_on_nonZ {θ f : ℕ → ℝ} {Z : Set ℕ}
    {ν₁ κθ ψ : ℝ} (hν : 0 < ν₁) (hκ : 0 < κθ)
    (hθ_nonneg : ∀ k, 0 ≤ θ k)
    (hnonZ : ∀ k, k ∉ Z →
      (θ (k + 1) = θ k ∧ f (k + 1) = f k) ∨
        ν₁ * κθ * (θ k) ^ ψ ≤ f k - f (k + 1))
    {a b : ℕ} (hab : a ≤ b) (havoid : ∀ m, a ≤ m → m < b → m ∉ Z) :
    f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n han ih =>
    have ihn : f n ≤ f a := ih fun m hm1 hm2 ↦ havoid m hm1 (hm2.trans (Nat.lt_succ_self n))
    have hnZ : n ∉ Z := havoid n han (Nat.lt_succ_self n)
    have hstep : f (n + 1) ≤ f n := by
      rcases hnonZ n hnZ with ⟨_, hf⟩ | hdec
      · exact hf.le
      · have hrpow : 0 ≤ ν₁ * κθ * (θ n) ^ ψ :=
          mul_nonneg (mul_nonneg hν.le hκ.le) (Real.rpow_nonneg (hθ_nonneg n) ψ)
        linarith
    exact hstep.trans ihn

private lemma exists_next_filter_drop {γθ ν₁ κθ ψ ε : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ}
    (hγ_pos : 0 < γθ) (hγ_lt : γθ < 1)
    (hν : 0 < ν₁) (hκ : 0 < κθ) (hψ : 0 < ψ) (hε : 0 < ε)
    (hθ_nonneg : ∀ k, 0 ≤ θ k)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k)
    (hacc : ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k))
    (hZ_inf : Z.Infinite)
    (hnonZ : ∀ k, k ∉ Z →
      (θ (k + 1) = θ k ∧ f (k + 1) = f k) ∨
        ν₁ * κθ * (θ k) ^ ψ ≤ f k - f (k + 1))
    {k₀ : ℕ} (hk₀ : ∀ k ∈ Z, k₀ ≤ k → θ k < ε)
    (hcofinal : ∀ N, ∃ k ≥ N, ε ≤ θ k)
    {z : ℕ} (hzZ : z ∈ Z) (hk₀z : k₀ ≤ z) :
    ∃ z' ∈ Z, z < z' ∧ f z' ≤ f z - ν₁ * κθ * ε ^ ψ := by
  classical
  rcases hcofinal (z + 1) with ⟨k, hzk, hkθ⟩
  have hzk_lt : z < k := by omega
  have hk_notZ : k ∉ Z := by
    intro hkZ
    exact (not_lt_of_ge hkθ) (hk₀ k hkZ (hk₀z.trans hzk_lt.le))
  let S₀ : Finset ℕ := (Finset.range k).filter (· ∈ Z)
  have hS₀_ne : S₀.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzk_lt, hzZ⟩⟩
  let z₁ := S₀.max' hS₀_ne
  have hz₁_mem : z₁ ∈ S₀ := Finset.max'_mem S₀ hS₀_ne
  have hz₁_lt : z₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hz₁_mem).1
  have hz₁_Z : z₁ ∈ Z := (Finset.mem_filter.mp hz₁_mem).2
  have hzz₁ : z ≤ z₁ :=
    Finset.le_max' S₀ z (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzk_lt, hzZ⟩)
  have hz₁_max : ∀ m, z₁ < m → m < k → m ∉ Z := by
    intro m hm1 hm2 hmZ
    have hmS : m ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm2, hmZ⟩
    exact (not_lt_of_ge (Finset.le_max' S₀ m hmS)) hm1
  have hz₁_θ : θ z₁ < ε := hk₀ z₁ hz₁_Z (hk₀z.trans hzz₁)
  have hgt_Z : ∃ m, k < m ∧ m ∈ Z := by
    rcases hZ_inf.exists_gt k with ⟨m, hmZ, hkm⟩
    exact ⟨m, hkm, hmZ⟩
  let z' := Nat.find hgt_Z
  have hz'_spec : k < z' ∧ z' ∈ Z := Nat.find_spec hgt_Z
  have hkz' : k < z' := hz'_spec.1
  have hz'Z : z' ∈ Z := hz'_spec.2
  have hz'_min : ∀ m, k < m → m < z' → m ∉ Z := by
    intro m hm1 hm2 hmZ
    exact Nat.find_min hgt_Z hm2 ⟨hm1, hmZ⟩
  have hz'_θ : θ z' < ε := hk₀ z' hz'Z (hk₀z.trans (hzk_lt.trans hkz').le)
  let S₁ : Finset ℕ := (Finset.Ico z₁ k).filter (fun m ↦ θ m < ε)
  have hS₁_ne : S₁.Nonempty :=
    ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hz₁_lt⟩, hz₁_θ⟩⟩
  let v := S₁.max' hS₁_ne
  have hv_mem : v ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
  have hv_Ico : v ∈ Finset.Ico z₁ k := (Finset.mem_filter.mp hv_mem).1
  have hz₁v : z₁ ≤ v := (Finset.mem_Ico.mp hv_Ico).1
  have hvk : v < k := (Finset.mem_Ico.mp hv_Ico).2
  have hv1_le_θ : ε ≤ θ (v + 1) := by
    by_cases hvk1 : v + 1 = k
    · rwa [hvk1]
    · have hv1_lt : v + 1 < k := by omega
      by_contra hlt
      push Not at hlt
      have hv1_mem : v + 1 ∈ S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hv1_lt⟩, hlt⟩
      exact (not_lt_of_ge (Finset.le_max' S₁ (v + 1) hv1_mem)) (Nat.lt_succ_self v)
  have hzv1 : z < v + 1 := by omega
  have hf_v1_z : f (v + 1) ≤ f z := by
    have hpair := not_mem_of_lt_of_nonneg_of_add_mem hγ_lt hZ_add hZ_keep hacc hzZ hzv1
    have hz_θ : θ z < ε := hk₀ z hzZ hk₀z
    have hγθz : 0 ≤ γθ * θ z := mul_nonneg hγ_pos.le (hθ_nonneg z)
    rcases hpair with hθ_bad | hf_ok
    · exfalso
      have h1 : (1 - γθ) * θ z ≤ θ z := by linarith
      linarith
    · linarith
  let S₂ : Finset ℕ := (Finset.Ico k z').filter (fun m ↦ θ (m + 1) < ε)
  have hS₂_ne : S₂.Nonempty := by
    refine ⟨z' - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    have hz'_eq : z' - 1 + 1 = z' := by omega
    rwa [hz'_eq]
  let u := S₂.min' hS₂_ne
  have hu_mem : u ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
  have hu_Ico : u ∈ Finset.Ico k z' := (Finset.mem_filter.mp hu_mem).1
  have hku : k ≤ u := (Finset.mem_Ico.mp hu_Ico).1
  have huz' : u < z' := (Finset.mem_Ico.mp hu_Ico).2
  have hu1_θ : θ (u + 1) < ε := (Finset.mem_filter.mp hu_mem).2
  have hε_le_u : ε ≤ θ u := by
    by_cases hku_eq : u = k
    · rwa [hku_eq]
    · have hku_lt : k < u := by omega
      by_contra hlt
      push Not at hlt
      have hu1_mem : u - 1 ∈ S₂ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have hu_eq : u - 1 + 1 = u := by omega
        rwa [hu_eq]
      exact (not_lt_of_ge (Finset.min'_le S₂ (u - 1) hu1_mem)) (by omega)
  have hu_notZ : u ∉ Z := by
    rcases eq_or_lt_of_le hku with hEq | hlt
    · rw [← hEq]
      exact hk_notZ
    · exact hz'_min u hlt huz'
  have hf_u_drop : f (u + 1) ≤ f u - ν₁ * κθ * ε ^ ψ := by
    rcases hnonZ u hu_notZ with ⟨hθeq, _⟩ | hdec
    · exfalso
      linarith
    · have hrpow_le : ε ^ ψ ≤ (θ u) ^ ψ := Real.rpow_le_rpow hε.le hε_le_u hψ.le
      have hδ_le : ν₁ * κθ * ε ^ ψ ≤ ν₁ * κθ * (θ u) ^ ψ :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hν.le hκ.le)
      linarith
  have hv1_u : v + 1 ≤ u := by omega
  have hf_u_v1 : f u ≤ f (v + 1) := by
    refine f_antitone_on_nonZ hν hκ hθ_nonneg hnonZ hv1_u fun m hm1 hm2 ↦ ?_
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · exact hz₁_max m (by omega) hmk
    · exact hk_notZ
    · exact hz'_min m hkm (hm2.trans huz')
  have hu1_z' : u + 1 ≤ z' := by omega
  have hf_z'_u1 : f z' ≤ f (u + 1) := by
    refine f_antitone_on_nonZ hν hκ hθ_nonneg hnonZ hu1_z' fun m hm1 hm2 ↦ ?_
    exact hz'_min m (by omega) hm2
  refine ⟨z', hz'Z, hzk_lt.trans hkz', ?_⟩
  linarith

/-- If infinitely many filter iterations occur (`Z.Infinite`) and every non-filter step either
keeps `(θ, f)` unchanged (rejected trial step) or decreases `f` by at least
`ν₁ * κθ * (θ k) ^ ψ` (accepted non-filter step), then the full sequence `θ` converges to `0`. -/
theorem tendsto_zero_of_infinite_filterIndices {γθ ν₁ κθ ψ : ℝ} {θ f : ℕ → ℝ}
    {F : ℕ → Finset (ℝ × ℝ)} {Z : Set ℕ}
    (hγ_pos : 0 < γθ) (hγ_lt : γθ < 1)
    (hν : 0 < ν₁) (hκ : 0 < κθ) (hψ : 0 < ψ)
    (hθ_nonneg : ∀ k, 0 ≤ θ k)
    (hθ_bdd : ∃ θmax, ∀ k, θ k ≤ θmax)
    (hf_bdd : ∃ fmin fmax, ∀ k, fmin ≤ f k ∧ f k ≤ fmax)
    (hZ_add : ∀ k ∈ Z, F (k + 1) = addToFilter γθ (F k) (θ k) (f k))
    (hZ_keep : ∀ k ∉ Z, F (k + 1) = F k)
    (hacc : ∀ k, IsAcceptablePair γθ (F k) (θ k) (f k))
    (hZ_inf : Z.Infinite)
    (hnonZ : ∀ k, k ∉ Z →
      (θ (k + 1) = θ k ∧ f (k + 1) = f k) ∨
        ν₁ * κθ * (θ k) ^ ψ ≤ f k - f (k + 1)) :
    Filter.Tendsto θ Filter.atTop (nhds 0) := by
  classical
  have hlimZ := exists_forall_mem_filterIndices_lt hγ_pos hγ_lt hθ_nonneg hθ_bdd hf_bdd
    hZ_add hZ_keep hacc
  rcases hf_bdd with ⟨fmin, _, hfmin⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hcofinal⟩
  have hcofinal' : ∀ N, ∃ k ≥ N, ε ≤ θ k := by
    intro N
    rcases hcofinal N with ⟨k, hk, hdist⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ_nonneg k)] at hdist
    exact ⟨k, hk, hdist⟩
  rcases hlimZ ε hε with ⟨k₀, hk₀⟩
  let δ : ℝ := ν₁ * κθ * ε ^ ψ
  have hδ : 0 < δ := mul_pos (mul_pos hν hκ) (Real.rpow_pos_of_pos hε ψ)
  have hstep : ∀ z, z ∈ Z ∧ k₀ ≤ z →
      ∃ z', (z' ∈ Z ∧ k₀ ≤ z') ∧ f z' ≤ f z - δ := by
    intro z ⟨hzZ, hk₀z⟩
    rcases exists_next_filter_drop hγ_pos hγ_lt hν hκ hψ hε hθ_nonneg hZ_add hZ_keep hacc
      hZ_inf hnonZ hk₀ hcofinal' hzZ hk₀z with ⟨z', hz'Z, hzz', hdrop⟩
    exact ⟨z', ⟨hz'Z, hk₀z.trans hzz'.le⟩, hdrop⟩
  rcases hZ_inf.exists_gt k₀ with ⟨z₀, hz₀_Z, hz₀_gt⟩
  let a : ℕ → {z : ℕ // z ∈ Z ∧ k₀ ≤ z} :=
    Nat.rec ⟨z₀, hz₀_Z, hz₀_gt.le⟩ fun _ cur ↦
      ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.1⟩
  have ha_drop : ∀ j, f (a (j + 1)).1 ≤ f (a j).1 - δ := fun j ↦
    (hstep (a j).1 (a j).2).choose_spec.2
  have ha_bound : ∀ j : ℕ, f (a j).1 ≤ f (a 0).1 - (j : ℝ) * δ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := ha_drop j
      push_cast
      linarith
  rcases exists_nat_gt ((f (a 0).1 - fmin) / δ) with ⟨J, hJ⟩
  have hJ_mul : f (a 0).1 - fmin < (J : ℝ) * δ := (div_lt_iff₀ hδ).mp hJ
  have hcontra : f (a J).1 < fmin := by linarith [ha_bound J]
  exact (not_lt_of_ge (hfmin (a J).1).1) hcontra

end InfiniteFilterConvergence

end Papers.arxiv_2208_12094
