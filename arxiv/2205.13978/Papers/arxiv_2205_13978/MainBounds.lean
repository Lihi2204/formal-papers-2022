module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco de Angelis, "Exact bounds on the
   amplitude and phase of the interval discrete Fourier transform in polynomial time",
   arXiv:2205.13978 (v1), https://arxiv.org/abs/2205.13978v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13978.Foundations
public import Papers.arxiv_2205_13978.IntervalDFT

import Mathlib.Tactic

/-!
# Main Polytope Theorem and Exact Amplitude and Phase Bounds (`arXiv:2205.13978`)

This module formalizes the Section 4 Main Polytope Theorem, its `2N` extreme-point count
corollary, and the Section 5 exact amplitude and phase bounds (including binary endpoint
attainment for slit-plane phase bounds) of Marco de Angelis, *"Exact bounds on the amplitude and
phase of the interval discrete Fourier transform in polynomial time"* (`arXiv:2205.13978`),
building on `Papers.arxiv_2205_13978.Foundations` and
`Papers.arxiv_2205_13978.IntervalDFT` in Lean with standard axioms.

## Main declarations

* **DFT addend diagonals and Minkowski / zonotope representations (Section 4)**:
  `dftAddendDiagonal_eq_segment`, `dftAddendDiagonal_isPolytope`,
  `dftAddendDiagonal_ncard_extremePoints_le`, `dftAddendDiagonal_ncard_extremePoints_eq_two`,
  `dftUnitedSet_eq_minkowski_sum`, `dftUnitedSet_eq_minkowski_foldl`,
  `dftUnitedSet_eq_vadd_zonotope`.
* **Main Polytope Theorem and vertex-count corollary (Section 4)**:
  `theorem_main_dftUnitedSet_isPolytope`, `dftUnitedSet_convex`, `dftUnitedSet_isCompact`,
  `dftUnitedSet_eq_convexHull_endpoint_sums`, `corollary_dftUnitedSet_ncard_extremePoints_le`.
* **Exact amplitude and phase bounds on the united set (Section 5)**:
  `dftUnitedSet_max_amplitude_eq_sSup_extremePoints`,
  `dftUnitedSet_exists_extremePoint_max_amplitude`,
  `dftUnitedSet_exists_endpoint_max_amplitude`, `dftUnitedSet_exists_min_amplitude`,
  `dftUnitedSet_min_amplitude_eq_zero_iff`, `dftUnitedSet_min_amplitude_mem_frontier`,
  `dftUnitedSet_arg_eq_Icc_extremePoints`, `dftUnitedSet_rotated_arg_eq_Icc_extremePoints`,
  `dftUnitedSet_arg_surj_of_zero_mem_interior`, `dftUnitedSet_exists_endpoint_arg_bounds`,
  `dftUnitedSet_exists_rotated_endpoint_arg_bounds`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise Papers.arxiv_2205_13978

namespace Papers.arxiv_2205_13978

/-! ### Section 4: Main Polytope Theorem and vertex-count corollary -/

private lemma linearMap_image_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (a b : E) :
    L '' segment ℝ a b = segment ℝ (L a) (L b) := by
  ext y
  simp only [segment_eq_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp [map_add, map_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, by simp [map_add, map_smul]⟩

private lemma left_mem_segment_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (huv : u ≠ v) : u ∈ (segment ℝ u v).extremePoints ℝ := by
  refine ⟨left_mem_segment ℝ u v, fun a ha b hb hab ↦ ?_⟩
  rw [segment_eq_image ℝ u v] at ha hb
  obtain ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩ := ha
  obtain ⟨s₂, ⟨hs₂0, hs₂1⟩, rfl⟩ := hb
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hmix⟩ := hab
  have hzero : (t₁ * s₁ + t₂ * s₂) • (v - u) = 0 := by
    have h1 : t₁ • ((1 - s₁) • u + s₁ • v) + t₂ • ((1 - s₂) • u + s₂ • v) =
        (t₁ + t₂) • u + (t₁ * s₁ + t₂ * s₂) • (v - u) := by module
    rw [h1, ht12, one_smul] at hmix
    exact add_eq_left.mp hmix
  have hcoeff : t₁ * s₁ + t₂ * s₂ = 0 :=
    (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr huv.symm)
  have hs₁_eq : s₁ = 0 := by nlinarith
  simp [hs₁_eq]

private lemma ncard_extremePoints_segment_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E} (huv : u ≠ v) :
    ((segment ℝ u v).extremePoints ℝ).ncard = 2 := by
  have hext : (segment ℝ u v).extremePoints ℝ = {u, v} := by
    refine Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
    rintro z (rfl | rfl)
    · exact left_mem_segment_extremePoints huv
    · rw [segment_symm ℝ]
      exact left_mem_segment_extremePoints huv.symm
  rw [hext, Set.ncard_pair huv]

/-- Segment representation of `dftAddendDiagonal h X n` in `ℂ`. -/
theorem dftAddendDiagonal_eq_segment {N : ℕ} (h : Fin N) (X : IntervalBox N) (n : Fin N) :
    dftAddendDiagonal h X n =
      segment ℝ (((X n).fst : ℂ) * dftCoeff N h n) (((X n).snd : ℂ) * dftCoeff N h n) := by
  let L : ℝ →ₗ[ℝ] ℂ := LinearMap.toSpanSingleton ℝ ℂ (dftCoeff N h n)
  have himg : dftAddendDiagonal h X n = L '' ((X n : RealInterval) : Set ℝ) := by
    ext z
    simp only [dftAddendDiagonal_def, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
      L, LinearMap.toSpanSingleton_apply, Complex.real_smul, eq_comm]
  rw [himg, NonemptyInterval.coe_def, ← segment_eq_Icc (X n).fst_le_snd, linearMap_image_segment]
  simp [L, Complex.real_smul]

/-- Every DFT addend diagonal `dftAddendDiagonal h X n` is a convex polytope in `ℂ`. -/
theorem dftAddendDiagonal_isPolytope {N : ℕ} (h : Fin N) (X : IntervalBox N) (n : Fin N) :
    Convex.IsPolytope (dftAddendDiagonal h X n) := by
  rw [dftAddendDiagonal_eq_segment]
  exact Convex.isPolytope_segment _ _

/-- Every DFT addend diagonal `dftAddendDiagonal h X n` has at most `2` extreme points. -/
theorem dftAddendDiagonal_ncard_extremePoints_le {N : ℕ} (h : Fin N) (X : IntervalBox N)
    (n : Fin N) :
    ((dftAddendDiagonal h X n).extremePoints ℝ).ncard ≤ 2 := by
  classical
  rw [dftAddendDiagonal_eq_segment, ← convexHull_pair]
  let a : ℂ := ((X n).fst : ℂ) * dftCoeff N h n
  let b : ℂ := ((X n).snd : ℂ) * dftCoeff N h n
  have hsub : (convexHull ℝ ({a, b} : Set ℂ)).extremePoints ℝ ⊆
      (({a, b} : Finset ℂ) : Set ℂ) := by
    simpa using (extremePoints_convexHull_subset :
      (convexHull ℝ ({a, b} : Set ℂ)).extremePoints ℝ ⊆ {a, b})
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_le_two

/-- Every nondegenerate DFT addend diagonal (`(X n).fst < (X n).snd`) has exactly `2` extreme
points in `ℂ`. -/
theorem dftAddendDiagonal_ncard_extremePoints_eq_two {N : ℕ} (h : Fin N) (X : IntervalBox N)
    (n : Fin N) (hlt : (X n).fst < (X n).snd) :
    ((dftAddendDiagonal h X n).extremePoints ℝ).ncard = 2 := by
  have hw_ne : dftCoeff N h n ≠ 0 := by
    intro h0
    have hn : ‖dftCoeff N h n‖ = 1 := norm_dftCoeff N h n
    simp [h0] at hn
  have hab : (((X n).fst : ℂ) * dftCoeff N h n) ≠ (((X n).snd : ℂ) * dftCoeff N h n) := by
    intro heq
    have hcast : ((X n).fst : ℂ) = ((X n).snd : ℂ) := mul_right_cancel₀ hw_ne heq
    exact hlt.ne (Complex.ofReal_injective hcast)
  rw [dftAddendDiagonal_eq_segment]
  exact ncard_extremePoints_segment_of_ne hab

private lemma mem_finset_sum_set_iff {ι E : Type*} [AddCommMonoid E]
    (s : Finset ι) (A : ι → Set E) (z : E) :
    z ∈ ∑ i ∈ s, A i ↔ ∃ y : ι → E, (∀ i ∈ s, y i ∈ A i) ∧ ∑ i ∈ s, y i = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp [eq_comm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (ih b).mp hb
      refine ⟨Function.update y i a, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa using ha
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)]
          exact hy j hjs
      · rw [Finset.sum_insert hi, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hjs ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)]
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.sum_insert hi]
      exact ⟨y i, hy i (Finset.mem_insert_self i s), ∑ j ∈ s, y j,
        (ih _).mpr ⟨y, fun j hj ↦ hy j (Finset.mem_insert_of_mem hj), rfl⟩, rfl⟩

/-- Minkowski-sum decomposition of the DFT united set: `dftUnitedSet h X` equals the finite
Minkowski sum `∑ n : Fin N, dftAddendDiagonal h X n`. -/
theorem dftUnitedSet_eq_minkowski_sum {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X = ∑ n : Fin N, dftAddendDiagonal h X n := by
  ext z
  rw [dftUnitedSet_eq_image, mem_finset_sum_set_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun n ↦ (x n : ℂ) * dftCoeff N h n, fun n _ ↦ ?_, (dftReal_def h x).symm⟩
    exact ⟨x n, NonemptyInterval.mem_boxSet_iff.mp hx n, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hmem : ∀ n : Fin N, ∃ r ∈ X n, (r : ℂ) * dftCoeff N h n = y n := fun n ↦
      hy n (Finset.mem_univ n)
    choose x hx_mem hx_eq using hmem
    refine ⟨x, NonemptyInterval.mem_boxSet_iff.mpr hx_mem, ?_⟩
    rw [dftReal_def]
    exact Finset.sum_congr rfl fun n _ ↦ hx_eq n

private lemma foldl_add_eq_sum {M : Type*} [AddCommMonoid M] :
    ∀ (N : ℕ) (f : Fin N → M), Fin.foldl N (fun acc n ↦ acc + f n) 0 = ∑ n : Fin N, f n
  | 0, _ => by simp
  | N + 1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc,
      foldl_add_eq_sum N (fun i : Fin N ↦ f i.castSucc)]

/-- Sequential Minkowski-addition identity for the DFT united set: `dftUnitedSet h X` equals the
left-folded Minkowski sum `Fin.foldl N (fun acc n ↦ acc + dftAddendDiagonal h X n) {(0 : ℂ)}`. -/
theorem dftUnitedSet_eq_minkowski_foldl {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X =
      Fin.foldl N (fun acc n ↦ acc + dftAddendDiagonal h X n) {(0 : ℂ)} := by
  rw [dftUnitedSet_eq_minkowski_sum]
  exact (foldl_add_eq_sum N (dftAddendDiagonal h X)).symm

/-- Zonotope representation of the DFT united set: `dftUnitedSet h X` is the translate of
`Convex.zonotope Finset.univ (fun n ↦ ((X n).snd - (X n).fst) • dftCoeff N h n)` by
`∑ n : Fin N, (X n).fst • dftCoeff N h n`. -/
theorem dftUnitedSet_eq_vadd_zonotope {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X =
      (∑ n : Fin N, (X n).fst • dftCoeff N h n) +ᵥ
        Convex.zonotope Finset.univ (fun n : Fin N ↦ ((X n).snd - (X n).fst) • dftCoeff N h n) := by
  classical
  ext z
  rw [dftUnitedSet_eq_image]
  simp_rw [Set.mem_vadd_set, vadd_eq_add]
  simp only [Set.mem_ofPred_eq, Convex.mem_zonotope_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let c : Fin N → ℝ := fun n ↦
      if (X n).snd = (X n).fst then 0 else (x n - (X n).fst) / ((X n).snd - (X n).fst)
    have hc : ∀ n : Fin N, 0 ≤ c n ∧ c n ≤ 1 := by
      intro n
      have hxn := NonemptyInterval.mem_boxSet_iff.mp hx n
      dsimp only [c]
      split_ifs with heq
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < (X n).snd - (X n).fst :=
          sub_pos.mpr (lt_of_le_of_ne (X n).fst_le_snd (Ne.symm heq))
        exact ⟨div_nonneg (sub_nonneg.mpr hxn.1) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hxn.2 (X n).fst)⟩
    refine ⟨∑ n : Fin N, c n • (((X n).snd - (X n).fst) • dftCoeff N h n), ⟨c, hc, rfl⟩, ?_⟩
    rw [add_comm, ← Finset.sum_add_distrib, dftReal_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hxn := NonemptyInterval.mem_boxSet_iff.mp hx n
    have hmul : c n * ((X n).snd - (X n).fst) = x n - (X n).fst := by
      dsimp only [c]
      split_ifs with heq
      · have hx_eq : x n = (X n).fst := le_antisymm (heq ▸ hxn.2) hxn.1
        rw [zero_mul, hx_eq, sub_self]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)
    rw [smul_smul, ← add_smul, hmul, sub_add_cancel, Complex.real_smul]
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    let x : Fin N → ℝ := fun n ↦ (X n).fst + c n * ((X n).snd - (X n).fst)
    have hx : x ∈ NonemptyInterval.boxSet X := by
      intro n
      have hdiff : 0 ≤ (X n).snd - (X n).fst := sub_nonneg.mpr (X n).fst_le_snd
      refine ⟨?_, ?_⟩
      · dsimp only [x]
        linarith [mul_nonneg (hc n).1 hdiff]
      · dsimp only [x]
        nlinarith [(hc n).2, hdiff]
    refine ⟨x, hx, ?_⟩
    rw [dftReal_def, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [x, Complex.real_smul]
    push_cast
    ring

/-- **Main Theorem**: for every harmonic `h : Fin N` and real interval box `X : IntervalBox N`,
the DFT united set `dftUnitedSet h X` is a convex polytope in `ℂ`. -/
theorem theorem_main_dftUnitedSet_isPolytope {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    Convex.IsPolytope (dftUnitedSet h X) := by
  rw [dftUnitedSet_eq_vadd_zonotope]
  set z₀ : ℂ := ∑ n : Fin N, (X n).fst • dftCoeff N h n
  set Z : Set ℂ :=
    Convex.zonotope Finset.univ (fun n : Fin N ↦ ((X n).snd - (X n).fst) • dftCoeff N h n)
  have htr : Convex.IsPolytope ((fun z : ℂ ↦ z + z₀) '' Z) :=
    (Convex.isPolytope_zonotope Finset.univ _).translate z₀
  have heq : (fun z : ℂ ↦ z + z₀) '' Z = z₀ +ᵥ Z := by
    ext z
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, by rw [add_comm, hyz]⟩,
      fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, by rw [add_comm, hyz]⟩⟩
  exact heq ▸ htr

/-- Convexity of the DFT united set `dftUnitedSet h X`. -/
theorem dftUnitedSet_convex {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    Convex ℝ (dftUnitedSet h X) :=
  (theorem_main_dftUnitedSet_isPolytope h X).convex

/-- Compactness of the DFT united set `dftUnitedSet h X`. -/
theorem dftUnitedSet_isCompact {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    IsCompact (dftUnitedSet h X) :=
  (theorem_main_dftUnitedSet_isPolytope h X).isCompact

/-- Convex-hull representation of `dftUnitedSet h X` as the convex hull of all DFT evaluations at
binary endpoint configurations `∀ n, x n = (X n).fst ∨ x n = (X n).snd`. -/
theorem dftUnitedSet_eq_convexHull_endpoint_sums {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X =
      convexHull ℝ
        { z : ℂ | ∃ x : Fin N → ℝ,
          (∀ n, x n = (X n).fst ∨ x n = (X n).snd) ∧ dftReal h x = z } := by
  classical
  let v : Fin N → ℂ := fun n ↦ ((X n).snd - (X n).fst) • dftCoeff N h n
  rw [dftUnitedSet_eq_vadd_zonotope, Convex.zonotope_eq_convexHull_subsetSums, ← convexHull_vadd]
  congr 1
  ext z
  rw [Set.mem_vadd_set]
  simp_rw [vadd_eq_add, Convex.mem_subsetSums_iff, Finset.subset_univ, true_and]
  change (∃ y, (∃ t : Finset (Fin N), ∑ n ∈ t, v n = y) ∧
      (∑ n : Fin N, (X n).fst • dftCoeff N h n) + y = z) ↔
    ∃ x : Fin N → ℝ, (∀ n, x n = (X n).fst ∨ x n = (X n).snd) ∧ dftReal h x = z
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    let x : Fin N → ℝ := fun n ↦ if n ∈ t then (X n).snd else (X n).fst
    refine ⟨x, fun n ↦ ?_, ?_⟩
    · dsimp only [x]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · have hsum_t : ∑ n ∈ t, v n = ∑ n : Fin N, if n ∈ t then v n else 0 := by
        rw [Finset.sum_ite_mem Finset.univ t v, Finset.univ_inter]
      rw [dftReal_def, add_comm, hsum_t, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [x, v]
      by_cases hn : n ∈ t
      · simp only [hn, ↓reduceIte, Complex.real_smul]
        push_cast
        ring
      · simp only [hn, ↓reduceIte, zero_add, Complex.real_smul]
  · rintro ⟨x, hx, rfl⟩
    let t : Finset (Fin N) := Finset.univ.filter (fun n ↦ x n = (X n).snd)
    refine ⟨∑ n ∈ t, v n, ⟨t, rfl⟩, ?_⟩
    have hsum_t : ∑ n ∈ t, v n = ∑ n : Fin N, if x n = (X n).snd then v n else 0 :=
      Finset.sum_filter (fun n ↦ x n = (X n).snd) v
    rw [dftReal_def, add_comm, hsum_t, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [v]
    by_cases hn : x n = (X n).snd
    · simp only [hn, ↓reduceIte, Complex.real_smul]
      push_cast
      ring
    · have hfst : x n = (X n).fst := (hx n).resolve_right hn
      rw [ite_eq_right (fun h1 ↦ absurd h1 hn), zero_add, hfst, Complex.real_smul]

private lemma ncard_extremePoints_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (S : Set E) :
    ((v +ᵥ S).extremePoints ℝ).ncard = (S.extremePoints ℝ).ncard := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ v
  have himg (T : Set E) : e '' T = v +ᵥ T := by
    ext x
    simp only [Set.mem_image, e, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm v y).trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y v).trans hyx⟩⟩
  have hext : e '' S.extremePoints ℝ = (e '' S).extremePoints ℝ := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_extremePoints_iff_left]
    constructor
    · rintro ⟨w, ⟨hx, h⟩, hwx⟩
      have hwx' : w = x := e.injective hwx
      subst hwx'
      refine ⟨⟨w, hx, rfl⟩, ?_⟩
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg
      have hseg' : e w ∈ e.toAffineMap '' openSegment ℝ x₁ x₂ :=
        (image_openSegment ℝ e.toAffineMap x₁ x₂).symm ▸ hseg
      obtain ⟨u, hu, hue⟩ := hseg'
      rw [e.injective hue] at hu
      exact congrArg e (h hx₁ hx₂ hu)
    · rintro ⟨hx, h⟩
      obtain ⟨x₀, hx₀, hx0_eq⟩ := hx
      rw [e.injective hx0_eq] at hx₀
      refine ⟨x, ⟨hx₀, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩, rfl⟩
      apply e.injective
      exact h (e x₁) ⟨x₁, hx₁, rfl⟩ (e x₂) ⟨x₂, hx₂, rfl⟩
        ((image_openSegment ℝ e.toAffineMap x₁ x₂).subset ⟨x, hseg, rfl⟩)
  rw [← himg S, ← hext, Set.ncard_image_of_injective _ e.injective]

/-- **Vertex-Count Corollary**: the DFT united set `dftUnitedSet h X` is convex and has at most
`2 * N` extreme points in `ℂ`. -/
theorem corollary_dftUnitedSet_ncard_extremePoints_le {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    Convex ℝ (dftUnitedSet h X) ∧ ((dftUnitedSet h X).extremePoints ℝ).ncard ≤ 2 * N := by
  refine ⟨dftUnitedSet_convex h X, ?_⟩
  rw [dftUnitedSet_eq_vadd_zonotope, ncard_extremePoints_vadd]
  have hcard : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
  have hle := Complex.ncard_extremePoints_zonotope_le_two_mul Finset.univ
    ⟨h, Finset.mem_univ h⟩ (fun n : Fin N ↦ ((X n).snd - (X n).fst) • dftCoeff N h n)
  rwa [hcard] at hle

/-! ### Section 5: Exact amplitude and phase bounds on the united set -/

/-- Exact supremum-amplitude reduction: `sSup (norm '' dftUnitedSet h X)` equals
`sSup (norm '' ((dftUnitedSet h X).extremePoints ℝ))`. -/
theorem dftUnitedSet_max_amplitude_eq_sSup_extremePoints {N : ℕ} (h : Fin N)
    (X : IntervalBox N) :
    sSup (norm '' dftUnitedSet h X) = sSup (norm '' ((dftUnitedSet h X).extremePoints ℝ)) :=
  Complex.sSup_norm_polytope_eq_sSup_extremePoints (theorem_main_dftUnitedSet_isPolytope h X)
    (dftUnitedSet_nonempty h X)

/-- Attainment of the maximum amplitude at an extreme point of `dftUnitedSet h X`. -/
theorem dftUnitedSet_exists_extremePoint_max_amplitude {N : ℕ} (h : Fin N)
    (X : IntervalBox N) :
    ∃ v ∈ (dftUnitedSet h X).extremePoints ℝ, ‖v‖ = sSup (norm '' dftUnitedSet h X) :=
  Complex.exists_mem_extremePoints_norm_eq_sSup (theorem_main_dftUnitedSet_isPolytope h X)
    (dftUnitedSet_nonempty h X)

/-- Attainment of the maximum amplitude at a binary endpoint configuration
`x n ∈ {(X n).fst, (X n).snd}`. -/
theorem dftUnitedSet_exists_endpoint_max_amplitude {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    ∃ x : Fin N → ℝ, (∀ n, x n ∈ ({(X n).fst, (X n).snd} : Set ℝ)) ∧
      ‖dftReal h x‖ = sSup (norm '' dftUnitedSet h X) := by
  obtain ⟨v, hv_ext, hv_norm⟩ := dftUnitedSet_exists_extremePoint_max_amplitude h X
  rw [dftUnitedSet_eq_convexHull_endpoint_sums] at hv_ext
  obtain ⟨x, hx, rfl⟩ := extremePoints_convexHull_subset hv_ext
  exact ⟨x, fun n ↦ (hx n).elim Or.inl (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mpr h2)), hv_norm⟩

/-- Attainment of the minimum amplitude on `dftUnitedSet h X`. -/
theorem dftUnitedSet_exists_min_amplitude {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    ∃ z ∈ dftUnitedSet h X, ‖z‖ = sInf (norm '' dftUnitedSet h X) :=
  ((dftUnitedSet_isCompact h X).image continuous_norm).sInf_mem
    ((dftUnitedSet_nonempty h X).image norm)

/-- Exact amplitude interval: the image `norm '' dftUnitedSet h X` equals the closed interval
between its infimum and supremum amplitudes. -/
theorem dftUnitedSet_norm_image_eq_Icc {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    norm '' dftUnitedSet h X =
      Set.Icc (sInf (norm '' dftUnitedSet h X)) (sSup (norm '' dftUnitedSet h X)) := by
  have hcomp : IsCompact (norm '' dftUnitedSet h X) :=
    (dftUnitedSet_isCompact h X).image continuous_norm
  have hne : (norm '' dftUnitedSet h X).Nonempty := (dftUnitedSet_nonempty h X).image norm
  have hconn : IsPreconnected (norm '' dftUnitedSet h X) :=
    (dftUnitedSet_convex h X).isPreconnected.image norm continuous_norm.continuousOn
  refine Subset.antisymm ?_ ?_
  · rintro r hr
    exact ⟨csInf_le hcomp.bddBelow hr, le_csSup hcomp.bddAbove hr⟩
  · exact hconn.Icc_subset (hcomp.sInf_mem hne) (hcomp.sSup_mem hne)

/-- Vanishing of the minimum amplitude on `dftUnitedSet h X` is equivalent to
`(0 : ℂ) ∈ dftUnitedSet h X`. -/
theorem dftUnitedSet_min_amplitude_eq_zero_iff {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    sInf (norm '' dftUnitedSet h X) = 0 ↔ (0 : ℂ) ∈ dftUnitedSet h X := by
  constructor
  · intro hinf
    obtain ⟨z, hz, hznorm⟩ := dftUnitedSet_exists_min_amplitude h X
    rw [hinf, norm_eq_zero] at hznorm
    exact hznorm ▸ hz
  · intro h0
    refine le_antisymm ?_ (le_csInf ((dftUnitedSet_nonempty h X).image norm) ?_)
    · exact csInf_le ⟨0, fun r ⟨w, _, hw⟩ ↦ hw ▸ norm_nonneg w⟩ ⟨0, h0, norm_zero⟩
    · rintro _ ⟨w, _, rfl⟩
      exact norm_nonneg w

/-- When `(0 : ℂ) ∉ dftUnitedSet h X`, every minimum-amplitude point of `dftUnitedSet h X` lies on
the topological frontier `frontier (dftUnitedSet h X)`. -/
theorem dftUnitedSet_min_amplitude_mem_frontier {N : ℕ} (h : Fin N) (X : IntervalBox N)
    (h0 : (0 : ℂ) ∉ dftUnitedSet h X) {z : ℂ} (hz : z ∈ dftUnitedSet h X)
    (hmin : ‖z‖ = sInf (norm '' dftUnitedSet h X)) :
    z ∈ frontier (dftUnitedSet h X) := by
  rw [(dftUnitedSet_isCompact h X).isClosed.frontier_eq]
  refine ⟨hz, fun hz_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  have hzne : z ≠ 0 := fun h0z ↦ h0 (h0z ▸ hz)
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  let δ : ℝ := min (r / 2) (‖z‖ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hznorm)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_lt_norm : δ < ‖z‖ := (min_le_right _ _).trans_lt (half_lt_self hznorm)
  let w : ℂ := (1 - δ / ‖z‖) • z
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - z = (-(δ / ‖z‖)) • z := by
      dsimp only [w]
      module
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hδ_pos.le hznorm.le),
      div_mul_cancel₀ _ hznorm.ne']
    exact hδ_lt_r
  have hw_mem : w ∈ dftUnitedSet h X := hball hw_ball
  have hw_norm : ‖w‖ = ‖z‖ - δ := by
    have hcoeff_nonneg : 0 ≤ 1 - δ / ‖z‖ := sub_nonneg.mpr ((div_le_one hznorm).mpr hδ_lt_norm.le)
    rw [norm_smul, Real.norm_of_nonneg hcoeff_nonneg, sub_mul, one_mul,
      div_mul_cancel₀ _ hznorm.ne']
  have hle : ‖z‖ ≤ ‖w‖ := hmin ▸ csInf_le ⟨0, fun s ⟨u, _, hu⟩ ↦ hu ▸ norm_nonneg u⟩
    ⟨w, hw_mem, rfl⟩
  linarith

/-- Slit-plane exact phase interval: when `dftUnitedSet h X` avoids the nonpositive real ray
`(-∞, 0]`, `Complex.arg '' dftUnitedSet h X` is the closed interval between the minimum and
maximum arguments of the extreme points of `dftUnitedSet h X`. -/
theorem dftUnitedSet_arg_eq_Icc_extremePoints {N : ℕ} (h : Fin N) (X : IntervalBox N)
    (h0 : (0 : ℂ) ∉ dftUnitedSet h X)
    (hslit : ∀ z ∈ dftUnitedSet h X, 0 < z.re ∨ z.im ≠ 0) :
    Complex.arg '' dftUnitedSet h X =
      Set.Icc (sInf (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)))
        (sSup (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ))) :=
  Complex.arg_polytope_eq_Icc_extremePoints (theorem_main_dftUnitedSet_isPolytope h X)
    (dftUnitedSet_nonempty h X) h0 hslit

/-- Rotated exact phase interval: whenever `(0 : ℂ) ∉ dftUnitedSet h X`, there exists a unit
complex number `u` rotating `dftUnitedSet h X` into the open right half-plane `{w | 0 < w.re}`,
on which the argument set equals the closed interval between the rotated extreme-point
arguments. -/
theorem dftUnitedSet_rotated_arg_eq_Icc_extremePoints {N : ℕ} (h : Fin N)
    (X : IntervalBox N) (h0 : (0 : ℂ) ∉ dftUnitedSet h X) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      (∀ z ∈ dftUnitedSet h X, 0 < (z * starRingEnd ℂ u).re) ∧
      Complex.arg '' ((fun z : ℂ ↦ z * starRingEnd ℂ u) '' dftUnitedSet h X) =
        Set.Icc
          (sInf (Complex.arg ''
            ((fun z : ℂ ↦ z * starRingEnd ℂ u) '' (dftUnitedSet h X).extremePoints ℝ)))
          (sSup (Complex.arg ''
            ((fun z : ℂ ↦ z * starRingEnd ℂ u) '' (dftUnitedSet h X).extremePoints ℝ))) := by
  obtain ⟨u, hu_norm, hu_pos⟩ := Complex.exists_strict_halfplane_of_zero_notMem_polytope
    (theorem_main_dftUnitedSet_isPolytope h X) (dftUnitedSet_nonempty h X) h0
  have hu_mul : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
    norm_num
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ z * starRingEnd ℂ u
      invFun := fun w ↦ w * u
      left_inv := fun z ↦ by
        calc (z * starRingEnd ℂ u) * u = z * (u * starRingEnd ℂ u) := by ring
          _ = z := by rw [hu_mul, mul_one]
      right_inv := fun w ↦ by
        calc (w * u) * starRingEnd ℂ u = w * (u * starRingEnd ℂ u) := by ring
          _ = w := by rw [hu_mul, mul_one]
      map_add' := fun z₁ z₂ ↦ add_mul z₁ z₂ (starRingEnd ℂ u)
      map_smul' := fun r z ↦ by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring }
  have hQ_poly : Convex.IsPolytope (e '' dftUnitedSet h X) :=
    (theorem_main_dftUnitedSet_isPolytope h X).image_linearMap (e : ℂ →ₗ[ℝ] ℂ)
  have hQ_ne : (e '' dftUnitedSet h X).Nonempty := (dftUnitedSet_nonempty h X).image e
  have hQ_0 : (0 : ℂ) ∉ e '' dftUnitedSet h X := by
    rintro ⟨z, hz, hez⟩
    have hre := hu_pos z hz
    change 0 < (e z).re at hre
    rw [hez, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hQ_slit : ∀ w ∈ e '' dftUnitedSet h X, 0 < w.re ∨ w.im ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inl (hu_pos z hz)
  have harg := Complex.arg_polytope_eq_Icc_extremePoints hQ_poly hQ_ne hQ_0 hQ_slit
  rw [← image_extremePoints e (dftUnitedSet h X)] at harg
  exact ⟨u, hu_norm, hu_pos, harg⟩

/-- Full-circle phase realization: when `(0 : ℂ) ∈ interior (dftUnitedSet h X)`, every principal
argument `θ ∈ Set.Ioc (-Real.pi) Real.pi` is realized by some nonzero `z ∈ dftUnitedSet h X`. -/
theorem dftUnitedSet_arg_surj_of_zero_mem_interior {N : ℕ} (h : Fin N) (X : IntervalBox N)
    (h0 : (0 : ℂ) ∈ interior (dftUnitedSet h X)) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃ z ∈ dftUnitedSet h X, z ≠ 0 ∧ Complex.arg z = θ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hr2 : 0 < r / 2 := half_pos hr
  let z : ℂ := ((r / 2 : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)
  have hz_norm : ‖z‖ = r / 2 := by
    have hunit : ‖Complex.cos θ + Complex.sin θ * Complex.I‖ = 1 := by
      rw [← Complex.exp_mul_I]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le, hunit, mul_one]
  have hz_mem : z ∈ dftUnitedSet h X := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, hz_norm]
    exact half_lt_self hr
  have hz_ne : z ≠ 0 := fun h0z ↦ by
    rw [h0z, norm_zero] at hz_norm
    linarith
  exact ⟨z, hz_mem, hz_ne, Complex.arg_mul_cos_add_sin_mul_I hr2 hθ⟩

/-- Attainment of both lower and upper slit-plane phase bounds at binary endpoint configurations
`xMin n, xMax n ∈ {(X n).fst, (X n).snd}`. -/
theorem dftUnitedSet_exists_endpoint_arg_bounds {N : ℕ} (h : Fin N) (X : IntervalBox N)
    (h0 : (0 : ℂ) ∉ dftUnitedSet h X)
    (hslit : ∀ z ∈ dftUnitedSet h X, 0 < z.re ∨ z.im ≠ 0) :
    ∃ (xMin xMax : Fin N → ℝ),
      (∀ n, xMin n ∈ ({(X n).fst, (X n).snd} : Set ℝ)) ∧
      (∀ n, xMax n ∈ ({(X n).fst, (X n).snd} : Set ℝ)) ∧
      Complex.arg (dftReal h xMin) = sInf (Complex.arg '' dftUnitedSet h X) ∧
      Complex.arg (dftReal h xMax) = sSup (Complex.arg '' dftUnitedSet h X) := by
  classical
  have hcont : ContinuousOn Complex.arg (dftUnitedSet h X) :=
    fun z hz ↦ (Complex.continuousAt_arg (hslit z hz)).continuousWithinAt
  have hcomp : IsCompact (Complex.arg '' dftUnitedSet h X) :=
    (dftUnitedSet_isCompact h X).image_of_continuousOn hcont
  have hne : (Complex.arg '' dftUnitedSet h X).Nonempty :=
    (dftUnitedSet_nonempty h X).image Complex.arg
  have hIcc := dftUnitedSet_arg_eq_Icc_extremePoints h X h0 hslit
  have hab : sInf (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)) ≤
      sSup (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)) := by
    refine Set.nonempty_Icc.mp ?_
    rw [← hIcc]
    exact hne
  have hmin_eq : sInf (Complex.arg '' dftUnitedSet h X) =
      sInf (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le hcomp.bddBelow ?_
      rw [hIcc]
      exact Set.left_mem_Icc.mpr hab
    · have hmem : sInf (Complex.arg '' dftUnitedSet h X) ∈
          Set.Icc (sInf (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)))
            (sSup (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ))) :=
        hIcc ▸ hcomp.sInf_mem hne
      exact hmem.1
  have hmax_eq : sSup (Complex.arg '' dftUnitedSet h X) =
      sSup (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)) := by
    refine le_antisymm ?_ ?_
    · have hmem : sSup (Complex.arg '' dftUnitedSet h X) ∈
          Set.Icc (sInf (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)))
            (sSup (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ))) :=
        hIcc ▸ hcomp.sSup_mem hne
      exact hmem.2
    · refine le_csSup hcomp.bddAbove ?_
      rw [hIcc]
      exact Set.right_mem_Icc.mpr hab
  have hfin_endpoints :
      { z : ℂ | ∃ x : Fin N → ℝ,
        (∀ n, x n = (X n).fst ∨ x n = (X n).snd) ∧ dftReal h x = z }.Finite := by
    refine (Set.finite_range fun t : Finset (Fin N) ↦
      dftReal h (fun n ↦ if n ∈ t then (X n).snd else (X n).fst)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finset.univ.filter (fun n ↦ x n = (X n).snd), ?_⟩
    dsimp only
    congr 1
    funext n
    by_cases hn : x n = (X n).snd
    · simp [hn]
    · simp [hn, ((hx n).resolve_right hn).symm]
  have hfin_ext : ((dftUnitedSet h X).extremePoints ℝ).Finite :=
    hfin_endpoints.subset (by
      rw [dftUnitedSet_eq_convexHull_endpoint_sums]
      exact extremePoints_convexHull_subset)
  have hne_ext : ((dftUnitedSet h X).extremePoints ℝ).Nonempty := by
    obtain ⟨v, hv, _⟩ := dftUnitedSet_exists_extremePoint_max_amplitude h X
    exact ⟨v, hv⟩
  have hfin_arg : (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)).Finite :=
    hfin_ext.image Complex.arg
  have hne_arg : (Complex.arg '' ((dftUnitedSet h X).extremePoints ℝ)).Nonempty :=
    hne_ext.image Complex.arg
  obtain ⟨vMin, hvMin_ext, hvMin_arg⟩ := hfin_arg.isCompact.sInf_mem hne_arg
  obtain ⟨vMax, hvMax_ext, hvMax_arg⟩ := hfin_arg.isCompact.sSup_mem hne_arg
  rw [dftUnitedSet_eq_convexHull_endpoint_sums] at hvMin_ext hvMax_ext
  obtain ⟨xMin, hxMin, rfl⟩ := extremePoints_convexHull_subset hvMin_ext
  obtain ⟨xMax, hxMax, rfl⟩ := extremePoints_convexHull_subset hvMax_ext
  exact ⟨xMin, xMax,
    fun n ↦ (hxMin n).elim Or.inl (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mpr h2)),
    fun n ↦ (hxMax n).elim Or.inl (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mpr h2)),
    hvMin_arg.trans hmin_eq.symm, hvMax_arg.trans hmax_eq.symm⟩

/-- Attainment of both lower and upper rotated phase bounds at binary endpoint configurations
`xMin n, xMax n ∈ {(X n).fst, (X n).snd}` whenever `(0 : ℂ) ∉ dftUnitedSet h X`. -/
theorem dftUnitedSet_exists_rotated_endpoint_arg_bounds {N : ℕ} (h : Fin N)
    (X : IntervalBox N) (h0 : (0 : ℂ) ∉ dftUnitedSet h X) :
    ∃ (u : ℂ) (xMin xMax : Fin N → ℝ),
      ‖u‖ = 1 ∧
      (∀ z ∈ dftUnitedSet h X, 0 < (z * starRingEnd ℂ u).re) ∧
      (∀ n, xMin n ∈ ({(X n).fst, (X n).snd} : Set ℝ)) ∧
      (∀ n, xMax n ∈ ({(X n).fst, (X n).snd} : Set ℝ)) ∧
      Complex.arg (dftReal h xMin * starRingEnd ℂ u) =
        sInf (Complex.arg '' ((fun z : ℂ ↦ z * starRingEnd ℂ u) '' dftUnitedSet h X)) ∧
      Complex.arg (dftReal h xMax * starRingEnd ℂ u) =
        sSup (Complex.arg '' ((fun z : ℂ ↦ z * starRingEnd ℂ u) '' dftUnitedSet h X)) := by
  classical
  obtain ⟨u, hu_norm, hu_pos, hIcc⟩ := dftUnitedSet_rotated_arg_eq_Icc_extremePoints h X h0
  let rot : ℂ → ℂ := fun z ↦ z * starRingEnd ℂ u
  let S : Set ℂ := rot '' dftUnitedSet h X
  let E : Set ℂ := rot '' (dftUnitedSet h X).extremePoints ℝ
  have hS_comp : IsCompact S :=
    (dftUnitedSet_isCompact h X).image (continuous_id.mul continuous_const)
  have hS_ne : S.Nonempty := (dftUnitedSet_nonempty h X).image rot
  have hcont : ContinuousOn Complex.arg S := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Complex.continuousAt_arg (Or.inl (hu_pos z hz))).continuousWithinAt
  have hcomp : IsCompact (Complex.arg '' S) := hS_comp.image_of_continuousOn hcont
  have hne : (Complex.arg '' S).Nonempty := hS_ne.image Complex.arg
  have hab : sInf (Complex.arg '' E) ≤ sSup (Complex.arg '' E) := by
    refine Set.nonempty_Icc.mp ?_
    rw [← hIcc]
    exact hne
  have hmin_eq : sInf (Complex.arg '' S) = sInf (Complex.arg '' E) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le hcomp.bddBelow ?_
      rw [hIcc]
      exact Set.left_mem_Icc.mpr hab
    · have hmem : sInf (Complex.arg '' S) ∈
          Set.Icc (sInf (Complex.arg '' E)) (sSup (Complex.arg '' E)) :=
        hIcc ▸ hcomp.sInf_mem hne
      exact hmem.1
  have hmax_eq : sSup (Complex.arg '' S) = sSup (Complex.arg '' E) := by
    refine le_antisymm ?_ ?_
    · have hmem : sSup (Complex.arg '' S) ∈
          Set.Icc (sInf (Complex.arg '' E)) (sSup (Complex.arg '' E)) :=
        hIcc ▸ hcomp.sSup_mem hne
      exact hmem.2
    · refine le_csSup hcomp.bddAbove ?_
      rw [hIcc]
      exact Set.right_mem_Icc.mpr hab
  have hfin_endpoints :
      { z : ℂ | ∃ x : Fin N → ℝ,
        (∀ n, x n = (X n).fst ∨ x n = (X n).snd) ∧ dftReal h x = z }.Finite := by
    refine (Set.finite_range fun t : Finset (Fin N) ↦
      dftReal h (fun n ↦ if n ∈ t then (X n).snd else (X n).fst)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finset.univ.filter (fun n ↦ x n = (X n).snd), ?_⟩
    dsimp only
    congr 1
    funext n
    by_cases hn : x n = (X n).snd
    · simp [hn]
    · simp [hn, ((hx n).resolve_right hn).symm]
  have hfin_ext : ((dftUnitedSet h X).extremePoints ℝ).Finite :=
    hfin_endpoints.subset (by
      rw [dftUnitedSet_eq_convexHull_endpoint_sums]
      exact extremePoints_convexHull_subset)
  have hne_ext : ((dftUnitedSet h X).extremePoints ℝ).Nonempty := by
    obtain ⟨v, hv, _⟩ := dftUnitedSet_exists_extremePoint_max_amplitude h X
    exact ⟨v, hv⟩
  have hfin_arg : (Complex.arg '' E).Finite := (hfin_ext.image rot).image Complex.arg
  have hne_arg : (Complex.arg '' E).Nonempty := (hne_ext.image rot).image Complex.arg
  obtain ⟨_, ⟨vMin, hvMin_ext, rfl⟩, hvMin_arg⟩ := hfin_arg.isCompact.sInf_mem hne_arg
  obtain ⟨_, ⟨vMax, hvMax_ext, rfl⟩, hvMax_arg⟩ := hfin_arg.isCompact.sSup_mem hne_arg
  rw [dftUnitedSet_eq_convexHull_endpoint_sums] at hvMin_ext hvMax_ext
  obtain ⟨xMin, hxMin, rfl⟩ := extremePoints_convexHull_subset hvMin_ext
  obtain ⟨xMax, hxMax, rfl⟩ := extremePoints_convexHull_subset hvMax_ext
  exact ⟨u, xMin, xMax, hu_norm, hu_pos,
    fun n ↦ (hxMin n).elim Or.inl (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mpr h2)),
    fun n ↦ (hxMax n).elim Or.inl (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mpr h2)),
    hvMin_arg.trans hmin_eq.symm, hvMax_arg.trans hmax_eq.symm⟩

end Papers.arxiv_2205_13978
