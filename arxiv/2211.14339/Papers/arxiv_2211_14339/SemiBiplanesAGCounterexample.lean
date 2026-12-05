module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14339.SemiBiplanesAG

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight-One Binary Affine Semi-Biplane and Connected Complement-Matching Counterexample

Formalization of Remark `\label{RmkConnectedCounterexample}` in Section 6.3.3 of
*Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 1330–1333): the weight-one
generating set
`weightOneSet n` in `AG(n, 2)`, its connected semi-biplane `sbp(2 ^ (n - 1), n)`, the maximum
hyperplane intersection `n - 1`, the resulting spectral edge-domination lower bound, and the
equinumerous incidence-free pairs `(X', Y')` whose complement admits no perfect matching for all
`n ≥ 6` (and directly `(counterexampleX n, counterexampleY n)` for odd `n ≥ 7`).

## Main declarations

- `Papers.arxiv_2211_14339.weightOneSet`,
  `Papers.arxiv_2211_14339.mem_weightOneSet_iff_hammingWeight_eq_one`,
  `Papers.arxiv_2211_14339.card_weightOneSet`,
  `Papers.arxiv_2211_14339.weightOneSet_subset_odd`,
  `Papers.arxiv_2211_14339.affineSpan_weightOneSet`,
  `Papers.arxiv_2211_14339.isAffinePlaneFree_weightOneSet`,
  `Papers.arxiv_2211_14339.isSemiBiplane_ag_weightOneSet`: weight-one generating set and
  connected semi-biplane `sbp(2 ^ (n - 1), n)`.
- `Papers.arxiv_2211_14339.maxHyperplaneIntersection_weightOneSet`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_agWeightOneSet`: spectral edge-domination
  lower bound on the weight-one semi-biplane.
- `Papers.arxiv_2211_14339.counterexampleX`, `Papers.arxiv_2211_14339.counterexampleY`,
  `Papers.arxiv_2211_14339.isIncidenceFree_counterexample`,
  `Papers.arxiv_2211_14339.no_compl_neighbor_of_ge_ceil_add_two`,
  `Papers.arxiv_2211_14339.exists_isolated_compl_point_counterexample`,
  `Papers.arxiv_2211_14339.card_counterexampleX_eq_card_counterexampleY_of_odd`,
  `Papers.arxiv_2211_14339.not_exists_compl_matching_counterexample_of_odd`,
  `Papers.arxiv_2211_14339.exists_equinumerous_counterexample_no_compl_matching`: connected
  complement-matching counterexamples.

## Source correspondence

Corresponds to `main.tex`, Section 6.3.3
(`\label{RmkConnectedCounterexample}`, lines 1330–1333):
- Weight-one semi-biplane and spectral bound: `weightOneSet`, `isSemiBiplane_ag_weightOneSet`,
  `maxHyperplaneIntersection_weightOneSet`, `edgeDominationNumber_ge_agWeightOneSet`.
- Connected complement-matching counterexample: `counterexampleX`, `counterexampleY`,
  `isIncidenceFree_counterexample`, `no_compl_neighbor_of_ge_ceil_add_two`,
  `exists_isolated_compl_point_counterexample`,
  `card_counterexampleX_eq_card_counterexampleY_of_odd`,
  `not_exists_compl_matching_counterexample_of_odd`,
  `exists_equinumerous_counterexample_no_compl_matching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph
open scoped Matrix

/-! ### Weight-One Semi-Biplane and Connected Complement-Matching Counterexample -/

section WeightOneCounterexample

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma zmod2_sub_eq_add' (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_vec_add_self' {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self' (x i)

private lemma zmod2_vec_sub_eq_add' {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y :=
  funext fun i ↦ zmod2_sub_eq_add' (x i) (y i)

private lemma zmod2_vec_add_cancel_left' {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self', zero_add]

private lemma zmod2_vec_add_cancel_right' {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_vec_add_self', add_zero]

private lemma zmod2_eq_one_of_ne_zero' {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmod2_eq_zero_or_one' a).resolve_left ha

/-- The set of all weight-one vectors `Pi.single i 1` in `AG(n, 2)`. -/
def weightOneSet (n : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.image fun i : Fin n ↦ Pi.single i (1 : ZMod 2)

/-- Membership in `weightOneSet n` is equivalent to having Hamming weight `1`. -/
lemma mem_weightOneSet_iff_hammingWeight_eq_one {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ weightOneSet n ↔ hammingWeight x = 1 := by
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hammingWeight_def, show (Finset.univ.filter fun j : Fin n ↦
        (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j ≠ 0) = {i} by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [hji], Finset.card_singleton]
  · intro hw
    rw [hammingWeight_def, Finset.card_eq_one] at hw
    obtain ⟨i, hi⟩ := hw
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ 0) := by rw [hi]; simp
      simp [zmod2_eq_one_of_ne_zero' (Finset.mem_filter.mp hmem).2]
    · have hnot : j ∉ Finset.univ.filter (fun k : Fin n ↦ x k ≠ 0) := by rw [hi]; simp [hji]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [hji, hnot]

/-- There are exactly `n` weight-one vectors in `AG(n, 2)`. -/
@[simp] lemma card_weightOneSet (n : ℕ) : (weightOneSet n).card = n := by
  rw [weightOneSet, Finset.card_image_of_injective _ fun i j h ↦ by
    by_contra hne; have := congrFun h i; simp [Pi.single_eq_of_ne hne] at this,
    Finset.card_univ, Fintype.card_fin]

/-- Every weight-one vector has parity sum `1`. -/
lemma weightOneSet_subset_odd {n : ℕ} {s : Fin n → ZMod 2} (hs : s ∈ weightOneSet n) :
    paritySum s = 1 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs; exact paritySum_single i

/-- For `1 ≤ n`, the affine span of `weightOneSet n` is the odd-weight hyperplane `W`. -/
lemma affineSpan_weightOneSet {n : ℕ} (hn : 1 ≤ n) :
    affineSpan (ZMod 2) (weightOneSet n : Set (Fin n → ZMod 2)) = oddWeightHyperplane n := by
  refine le_antisymm (affineSpan_le.mpr fun _ hs ↦ weightOneSet_subset_odd hs) fun x hx ↦ ?_
  let e₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have he₀ : e₀ ∈ weightOneSet n := Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩
  have hpar : (∑ i : Fin n, x i) + (∑ i : Fin n, e₀ i) = 0 := by
    have : paritySum x + paritySum e₀ = 0 := by
      simp [mem_oddWeightHyperplane_iff.mp hx, e₀, zmod2_add_self']
    exact this
  have hdecomp : x -ᵥ e₀ = ∑ i : Fin n, (x + e₀) i • (Pi.single i (1 : ZMod 2) -ᵥ e₀) := by
    ext j
    have hsum_j : ∑ i : Fin n, (x i + e₀ i) * (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j =
        x j + e₀ j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [vsub_eq_sub, zmod2_vec_sub_eq_add', Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum_j, hpar, zero_mul, add_zero]
  have hdir : x -ᵥ e₀ ∈
      (affineSpan (ZMod 2) (weightOneSet n : Set (Fin n → ZMod 2))).direction := by
    rw [direction_affineSpan, hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ <| vsub_mem_vectorSpan (ZMod 2)
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      (Finset.mem_coe.mpr he₀)
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir
    (subset_affineSpan (ZMod 2) _ (Finset.mem_coe.mpr he₀))

/-- `weightOneSet n` contains no affine plane. -/
lemma isAffinePlaneFree_weightOneSet (n : ℕ) : IsAffinePlaneFree (weightOneSet n) := by
  rw [isAffinePlaneFree_iff_no_four_sum_zero]
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ s₄ hs₄ h12 h13 h14 _ _ _ hsum
  obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hs₁
  obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hs₂
  obtain ⟨i₃, -, rfl⟩ := Finset.mem_image.mp hs₃
  obtain ⟨i₄, -, rfl⟩ := Finset.mem_image.mp hs₄
  have h12' : i₁ ≠ i₂ := fun h ↦ h12 (by rw [h])
  have h13' : i₁ ≠ i₃ := fun h ↦ h13 (by rw [h])
  have h14' : i₁ ≠ i₄ := fun h ↦ h14 (by rw [h])
  have hval := congrFun hsum i₁
  simp [Pi.single_eq_of_ne h12', Pi.single_eq_of_ne h13', Pi.single_eq_of_ne h14'] at hval

/-- For `2 ≤ n`, the weight-one generators yield a connected semi-biplane of order
`(2 ^ (n - 1), n)`. -/
theorem isSemiBiplane_ag_weightOneSet {n : ℕ} (hn : 2 ≤ n) :
    IsSemiBiplane (EvenWeightPoint n) (AGSemiBiplaneBlock n (weightOneSet n)) (2 ^ (n - 1)) n := by
  simpa [card_weightOneSet] using
    isSemiBiplane_ag hn (weightOneSet n) (fun _ hs ↦ weightOneSet_subset_odd hs)
      (affineSpan_weightOneSet (by omega)) (isAffinePlaneFree_weightOneSet n)

/-- For `2 ≤ n`, the maximum intersection of `weightOneSet n` with an affine hyperplane of `W` is
`n - 1`. -/
theorem maxHyperplaneIntersection_weightOneSet {n : ℕ} (hn : 2 ≤ n) :
    maxHyperplaneIntersection n (weightOneSet n) = n - 1 := by
  have hle : maxHyperplaneIntersection n (weightOneSet n) ≤ n - 1 := by
    refine Finset.sup_le fun H hH ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hH
    obtain ⟨ha0, -⟩ := (Finset.mem_filter.mp ha).2
    dsimp only [Function.Embedding.coeFn_mk]
    rw [ncard_inter_oddAffineHyperplane (fun _ hs ↦ weightOneSet_subset_odd hs) a]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push Not at hall; exact ha0 (funext hall)
    have hss : ((weightOneSet n).filter fun s ↦ dotProduct a s = 0) ⊂ weightOneSet n :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
        have hmem : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ∈ weightOneSet n :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        rw [← h] at hmem
        have hdot := (Finset.mem_filter.mp hmem).2
        simp only [dotProduct_single, mul_one] at hdot
        exact hi hdot⟩
    have hlt := Finset.card_lt_card hss; rw [card_weightOneSet] at hlt; omega
  have hge : n - 1 ≤ maxHyperplaneIntersection n (weightOneSet n) := by
    let a : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    have ha0 : a ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [a] at this
    have ha1 : a ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h ⟨1, by omega⟩; simp [a] at this
    have hH : oddAffineHyperplane n a ∈ oddHyperplanesFinset n :=
      Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha1⟩, rfl⟩
    have hcard : ((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩
        (weightOneSet n : Set (Fin n → ZMod 2))).ncard = n - 1 := by
      rw [ncard_inter_oddAffineHyperplane (fun _ hs ↦ weightOneSet_subset_odd hs) a]
      have hfilt : ((weightOneSet n).filter fun s ↦ dotProduct a s = 0) =
          (weightOneSet n).erase (Pi.single ⟨0, by omega⟩ 1) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hs, hdot⟩
          exact ⟨fun h ↦ by rw [h] at hdot; simp [a, dotProduct_single] at hdot, hs⟩
        · rintro ⟨hne, hs⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
          have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hne (by rw [h])
          exact ⟨hs, by simp [a, dotProduct_single, Pi.single_eq_of_ne hi0]⟩
      have hmem0 : (Pi.single ⟨0, by omega⟩ (1 : ZMod 2) : Fin n → ZMod 2) ∈ weightOneSet n :=
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      rw [hfilt, Finset.card_erase_of_mem hmem0, card_weightOneSet]
    rw [← hcard]
    exact Finset.le_sup (f := fun (H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) ↦
      ((H : Set (Fin n → ZMod 2)) ∩ (weightOneSet n : Set (Fin n → ZMod 2))).ncard) hH
  omega

/-- Concrete instantiation of the spectral lower bound on the weight-one semi-biplane (`2 ≤ n`):
`(n / (n - 1)) * 2 ^ (n - 2) ≤ edgeDominationNumber`. -/
theorem edgeDominationNumber_ge_agWeightOneSet {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (n - 2) ≤
      (edgeDominationNumber (EvenWeightPoint n) (AGSemiBiplaneBlock n (weightOneSet n)) : ℝ) := by
  simpa [card_weightOneSet, maxHyperplaneIntersection_weightOneSet hn] using
    edgeDominationNumber_ge_of_agSemiBiplane hn (weightOneSet n)
      (fun _ hs ↦ weightOneSet_subset_odd hs) (affineSpan_weightOneSet (by omega))
      (isAffinePlaneFree_weightOneSet n)

private lemma hammingWeight_add_single {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    hammingWeight (x + Pi.single i (1 : ZMod 2)) = hammingWeight x + 1 ∨
      hammingWeight (x + Pi.single i (1 : ZMod 2)) + 1 = hammingWeight x := by
  let y : Fin n → ZMod 2 := x + Pi.single i (1 : ZMod 2)
  let Sx := Finset.univ.filter fun j : Fin n ↦ x j ≠ 0
  let Sy := Finset.univ.filter fun j : Fin n ↦ y j ≠ 0
  by_cases hi : x i = 0
  · left
    have hSy : Sy = insert i Sx := by
      ext j; by_cases hji : j = i
      · subst hji; simp [Sy, Sx, y, hi]
      · simp [Sy, Sx, y, hji]
    rw [hammingWeight_def, hammingWeight_def]
    change Sy.card = Sx.card + 1
    rw [hSy, Finset.card_insert_of_notMem (by simp [Sx, hi])]
  · right
    have hi1 : x i = 1 := zmod2_eq_one_of_ne_zero' hi
    have hSx : Sx = insert i Sy := by
      ext j; by_cases hji : j = i
      · subst hji; simp [Sy, Sx, y, hi1]
      · simp [Sy, Sx, y, hji]
    rw [hammingWeight_def, hammingWeight_def]
    change Sy.card + 1 = Sx.card
    rw [hSx, Finset.card_insert_of_notMem (by simp [Sy, y, hi1, zmod2_add_self'])]

/-- Even-weight points of Hamming weight at most `⌊n/2⌋ - 1` (written `wt + 1 ≤ n / 2`). -/
def counterexampleX (n : ℕ) : Finset (EvenWeightPoint n) :=
  Finset.univ.filter fun p ↦ hammingWeight p.val + 1 ≤ n / 2

/-- Blocks `y + S` of the weight-one semi-biplane with `y` of odd weight at least `⌈n/2⌉ + 1`. -/
def counterexampleY (n : ℕ) : Finset (AGSemiBiplaneBlock n (weightOneSet n)) :=
  Finset.univ.filter fun b ↦ (n + 1) / 2 + 1 ≤ hammingWeight b.center.val

/-- The pair `(counterexampleX n, counterexampleY n)` is incidence-free in the weight-one
semi-biplane. -/
theorem isIncidenceFree_counterexample (n : ℕ) :
    Configuration.IsIncidenceFree (EvenWeightPoint n)
      (AGSemiBiplaneBlock n (weightOneSet n))
      (counterexampleX n : Set (EvenWeightPoint n))
      (counterexampleY n : Set (AGSemiBiplaneBlock n (weightOneSet n))) := by
  intro p hp b hb hpb
  have hp' := (Finset.mem_filter.mp hp).2
  have hb' := (Finset.mem_filter.mp hb).2
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpb
  have hbc : b.center.val = p.val + Pi.single i (1 : ZMod 2) := by
    simpa [zmod2_vec_add_cancel_left'] using (congrArg (p.val + ·) hi).symm
  have hwt := hammingWeight_add_single p.val i
  rw [← hbc] at hwt; omega

/-- Every even-weight point `p` with Hamming weight at least `⌈n/2⌉ + 2` lies outside
`counterexampleX n` and has all of its incident blocks inside `counterexampleY n`. -/
theorem no_compl_neighbor_of_ge_ceil_add_two {n : ℕ} {p : EvenWeightPoint n}
    (hp : (n + 1) / 2 + 2 ≤ hammingWeight p.val) :
    p ∉ counterexampleX n ∧
      ∀ b : AGSemiBiplaneBlock n (weightOneSet n), p ∈ b → b ∈ counterexampleY n := by
  refine ⟨fun h ↦ by have := (Finset.mem_filter.mp h).2; omega, fun b hpb ↦ ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpb
  have hbc : b.center.val = p.val + Pi.single i (1 : ZMod 2) := by
    simpa [zmod2_vec_add_cancel_left'] using (congrArg (p.val + ·) hi).symm
  have hwt := hammingWeight_add_single p.val i
  rw [← hbc] at hwt; omega

/-- Whenever `n = 4` or `6 ≤ n`, there exists an even-weight point outside `counterexampleX n`
having no incident blocks outside `counterexampleY n`. -/
theorem exists_isolated_compl_point_counterexample {n : ℕ} (hn : n = 4 ∨ 6 ≤ n) :
    ∃ p : EvenWeightPoint n,
      p ∉ counterexampleX n ∧
        ∀ b : AGSemiBiplaneBlock n (weightOneSet n), p ∈ b → b ∈ counterexampleY n := by
  let v : Fin n → ZMod 2 := fun i ↦ if i.1 < 2 * (n / 2) then 1 else 0
  have hv_wt : hammingWeight v = 2 * (n / 2) := by
    rw [hammingWeight_def, show (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < 2 * (n / 2) by
      ext i; by_cases h : i.1 < 2 * (n / 2) <;> simp [v, h]]
    let e : { i : Fin n // i.1 < 2 * (n / 2) } ≃ Fin (2 * (n / 2)) :=
      ⟨fun i ↦ ⟨i.1.1, i.2⟩, fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩, j.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hv_par : paritySum v = 0 :=
    (paritySum_eq_zero_iff_even_hammingWeight v).mpr ⟨n / 2, by omega⟩
  refine ⟨⟨v, hv_par⟩, no_compl_neighbor_of_ge_ceil_add_two (p := ⟨v, hv_par⟩) ?_⟩
  change (n + 1) / 2 + 2 ≤ hammingWeight v; rw [hv_wt]; omega

/-- For odd `n`, coordinate complementation shows `|counterexampleX n| = |counterexampleY n|`. -/
theorem card_counterexampleX_eq_card_counterexampleY_of_odd {n : ℕ} (hn : Odd n) :
    (counterexampleX n).card = (counterexampleY n).card := by
  let ones : Fin n → ZMod 2 := fun _ ↦ 1
  have h1par : paritySum ones = 1 := by
    rw [paritySum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ := hn; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  have hwt_flip : ∀ x : Fin n → ZMod 2, hammingWeight (x + ones) = n - hammingWeight x := fun x ↦ by
    have hcomp : (Finset.univ.filter fun i : Fin n ↦ (x + ones) i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ ¬ x i ≠ 0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Pi.add_apply, ones]
      rcases zmod2_eq_zero_or_one' (x i) with hx | hx <;> simp [hx, zmod2_add_self']
    rw [hammingWeight_def, hammingWeight_def, hcomp]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ x i ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
  refine Finset.card_bij
    (fun p _ ↦ (⟨⟨p.val + ones, by simp [p.parity_eq_zero, h1par]⟩⟩ :
      AGSemiBiplaneBlock n (weightOneSet n)))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hp' := (Finset.mem_filter.mp hp).2; rw [hwt_flip]; obtain ⟨m, rfl⟩ := hn; omega⟩)
    (fun p₁ _ p₂ _ h ↦ EvenWeightPoint.ext (by
      have hv : p₁.val + ones = p₂.val + ones := congrArg (fun b ↦ b.center.val) h
      simpa [zmod2_vec_add_cancel_right'] using congrArg (· + ones) hv))
    (fun b hb ↦ ⟨⟨b.center.val + ones, by simp [b.center.parity_eq_one, h1par, zmod2_add_self']⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hb' := (Finset.mem_filter.mp hb).2
        have hle : hammingWeight b.center.val ≤ n := by
          simpa [hammingWeight_def] using Finset.card_le_univ
            (Finset.univ.filter fun i : Fin n ↦ b.center.val i ≠ 0)
        rw [hwt_flip]; obtain ⟨m, rfl⟩ := hn; omega⟩,
      AGSemiBiplaneBlock.ext (OddWeightPoint.ext (zmod2_vec_add_cancel_right' b.center.val _))⟩)

/-- For every odd `n ≥ 7`, `(counterexampleX n, counterexampleY n)` is an equinumerous
incidence-free pair in the connected semi-biplane `sbp(2 ^ (n - 1), n)` whose complement admits no
perfect matching. -/
theorem not_exists_compl_matching_counterexample_of_odd {n : ℕ} (hn : Odd n) (h7 : 7 ≤ n) :
    Configuration.IsEquinumerousIncidenceFree (counterexampleX n) (counterexampleY n) ∧
      ¬ ∃ e : { p : EvenWeightPoint n // p ∉ counterexampleX n } ≃
          { b : AGSemiBiplaneBlock n (weightOneSet n) // b ∉ counterexampleY n },
        ∀ p, p.1 ∈ (e p).1 := by
  refine ⟨⟨isIncidenceFree_counterexample n,
    card_counterexampleX_eq_card_counterexampleY_of_odd hn⟩, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨p, hpX, hpY⟩ := exists_isolated_compl_point_counterexample (n := n) (Or.inr (by omega))
  exact (e ⟨p, hpX⟩).2 (hpY (e ⟨p, hpX⟩).1 (he ⟨p, hpX⟩))

/-- For every `n ≥ 6`, there exist subsets `X' ⊆ counterexampleX n` and `Y' ⊆ counterexampleY n`
forming an equinumerous incidence-free pair of size `min |X| |Y|` in the connected semi-biplane
`sbp(2 ^ (n - 1), n)` whose complement admits no perfect matching. -/
theorem exists_equinumerous_counterexample_no_compl_matching {n : ℕ} (hn : 6 ≤ n) :
    ∃ (X' : Finset (EvenWeightPoint n)) (Y' : Finset (AGSemiBiplaneBlock n (weightOneSet n))),
      X' ⊆ counterexampleX n ∧ Y' ⊆ counterexampleY n ∧
      Configuration.IsEquinumerousIncidenceFree X' Y' ∧
      X'.card = min (counterexampleX n).card (counterexampleY n).card ∧
      ¬ ∃ e : { p : EvenWeightPoint n // p ∉ X' } ≃
          { b : AGSemiBiplaneBlock n (weightOneSet n) // b ∉ Y' },
        ∀ p, p.1 ∈ (e p).1 := by
  obtain ⟨p, hpX, hpY⟩ := exists_isolated_compl_point_counterexample (n := n) (Or.inr hn)
  by_cases hcard : (counterexampleY n).card ≤ (counterexampleX n).card
  · obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨X', counterexampleY n, hX'sub, Finset.Subset.rfl,
      ⟨(isIncidenceFree_counterexample n).mono (Finset.coe_subset.mpr hX'sub) Set.Subset.rfl,
        hX'card⟩,
      by rw [hX'card, min_eq_right hcard], ?_⟩
    rintro ⟨e, he⟩
    exact (e ⟨p, fun h ↦ hpX (hX'sub h)⟩).2 (hpY _ (he ⟨p, fun h ↦ hpX (hX'sub h)⟩))
  · have hXY : (counterexampleX n).card ≤ (counterexampleY n).card := by omega
    let Np : Finset (AGSemiBiplaneBlock n (weightOneSet n)) := Finset.univ.filter fun b ↦ p ∈ b
    have hNp_sub : Np ⊆ counterexampleY n := fun b hb ↦ hpY b (Finset.mem_filter.mp hb).2
    have hNp_card : Np.card = n := by
      have ht := (isSemiBiplane_ag_weightOneSet (by omega : 2 ≤ n)).isTactical.lineCount_eq p
      rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at ht; exact ht
    have hn_le_X : n ≤ (counterexampleX n).card := by
      let i₀ : Fin n := ⟨0, by omega⟩
      let e₀ : Fin n → ZMod 2 := Pi.single i₀ 1
      let f : Fin n → EvenWeightPoint n := fun i ↦
        ⟨e₀ + Pi.single i (1 : ZMod 2), by simp [e₀, zmod2_add_self']⟩
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
        have hv : (f i₁).val = (f i₂).val := congrArg EvenWeightPoint.val h
        dsimp only [f] at hv
        have hsing : (Pi.single i₁ (1 : ZMod 2) : Fin n → ZMod 2) = Pi.single i₂ 1 := by
          simpa [zmod2_vec_add_cancel_left'] using congrArg (e₀ + ·) hv
        by_contra hne; have := congrFun hsing i₁; simp [Pi.single_eq_of_ne hne] at this
      have hf_mem : ∀ i : Fin n, f i ∈ counterexampleX n := fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 : hammingWeight e₀ = 1 := mem_weightOneSet_iff_hammingWeight_eq_one.mp
            (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩)
          have hwt := hammingWeight_add_single e₀ i
          change hammingWeight (e₀ + Pi.single i (1 : ZMod 2)) + 1 ≤ n / 2; omega⟩
      calc n = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (counterexampleX n).card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem i
    have hdiff : (counterexampleX n).card - n ≤ ((counterexampleY n) \ Np).card := by
      rw [Finset.card_sdiff_of_subset hNp_sub, hNp_card]; omega
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hdiff
    let Y' : Finset (AGSemiBiplaneBlock n (weightOneSet n)) := Np ∪ Z
    have hY'sub : Y' ⊆ counterexampleY n :=
      Finset.union_subset hNp_sub (hZsub.trans Finset.sdiff_subset)
    have hY'card : Y'.card = (counterexampleX n).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hZsub), hNp_card, hZcard]
      omega
    refine ⟨counterexampleX n, Y', Finset.Subset.rfl, hY'sub,
      ⟨(isIncidenceFree_counterexample n).mono Set.Subset.rfl (Finset.coe_subset.mpr hY'sub),
        hY'card.symm⟩,
      by rw [min_eq_left hXY], ?_⟩
    rintro ⟨e, he⟩
    exact (e ⟨p, hpX⟩).2 (Finset.mem_union_left Z
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ⟨p, hpX⟩⟩))

end WeightOneCounterexample

end Papers.arxiv_2211_14339

end
