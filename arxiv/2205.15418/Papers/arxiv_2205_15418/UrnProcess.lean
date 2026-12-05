module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2205_15418.UrnDistributions

/-!
# Auxiliary Without-Replacement Urn Process $H(n_1, \dots, n_r)$

This module formalizes the auxiliary without-replacement urn-drawing process $H(n_1, \dots, n_r)$
from Section 4 of Pritchard and Wilson (`arXiv:2205.15418v1`, `arxiv.tex:783–826`) on uniform
random draw orders `Equiv.Perm (Fin n₁)` and gives a non-tautological proof of Lemma 4.4,
proving that the resulting probability mass function `urnDistProb` equals
the recursive formula `urnProb` for every strictly decreasing positive tuple
$n_1 > n_2 > \dots > n_r > 0$.

## Main declarations

* `Papers.arxiv_2205_15418.urnMeasure`: uniform probability measure on draw orders
  `Equiv.Perm (Fin n₁)`.
* `Papers.arxiv_2205_15418.urnGoodBalls`, `urnRemaining`, `urnStep`, `urnDrawCount`:
  the stage-by-stage urn-drawing process deeming the $n_i$ lowest-numbered remaining balls "good"
  and drawing without replacement until a good ball is drawn.
* `Papers.arxiv_2205_15418.urnDistProb`: the probability mass function
  $q(s; n_1, \dots, n_r) = P(X = s)$ of $X \sim H(n_1, \dots, n_r)$.
* `Papers.arxiv_2205_15418.urnDistProb_eq_urnProb`: proof that `urnDistProb ns s = urnProb ns s`
  for all strictly decreasing positive lists `ns`.
* `Papers.arxiv_2205_15418.urnDistProb_singleton_one`, `urnDistProb_singleton_of_gt_one`,
  `urnDistProb_eq_zero_of_lt_length`, `urnDistProb_eq_zero_of_gt`, `urnDistProb_recurrence`:
  non-tautological statements and proofs of all clauses of Lemma 4.4.

## Source correspondence

* `arxiv.tex`, Section 4 (`arxiv.tex:783–793`) and Lemma 4.4
  (, `arxiv.tex:805–826`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Uniform probability measure on all draw orders `Equiv.Perm (Fin n₁)` of `n₁` numbered balls
drawn without replacement, equipped with the discrete `σ`-algebra `⊤`. -/
noncomputable def urnMeasure (n₁ : ℕ) : @Measure (Equiv.Perm (Fin n₁)) ⊤ :=
  @ProbabilityTheory.uniformOn (Equiv.Perm (Fin n₁)) ⊤ Set.univ

instance instIsProbabilityMeasureUrnMeasure (n₁ : ℕ) :
    IsProbabilityMeasure (urnMeasure n₁) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n₁)) := ⊤
  refine ⟨?_⟩
  dsimp [urnMeasure]
  simp

private theorem urnMeasure_real_eq_card_div {n₁ : ℕ} (E : Set (Equiv.Perm (Fin n₁)))
    [DecidablePred (· ∈ E)] :
    (urnMeasure n₁).real E =
      ((Finset.univ.filter (· ∈ E)).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n₁)) : ℝ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n₁)) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n₁)) := ⟨fun _ ↦ trivial⟩
  dsimp [urnMeasure, Measure.real]
  rw [ProbabilityTheory.uniformOn_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Measure.count_apply_finite _ (Set.toFinite E), ENNReal.toReal_natCast]
  have hcard : (Set.toFinite E).toFinset.card = (Finset.univ.filter (· ∈ E)).card :=
    congr_arg Finset.card (by ext σ; simp)
  rw [hcard]

/-- The `m` lowest-numbered balls remaining in the urn `R ⊆ Fin n₁` deemed "good" in an iteration
of the auxiliary urn process (`arxiv.tex:788`). -/
def urnGoodBalls {n₁ : ℕ} (R : Finset (Fin n₁)) (m : ℕ) : Finset (Fin n₁) :=
  R.filter fun x ↦ (R.filter (· < x)).card < m

/-- The balls remaining in the urn after `t` draws `σ 0, ..., σ (t - 1)` without replacement
along draw order `σ : Equiv.Perm (Fin n₁)`. -/
def urnRemaining {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) (t : ℕ) : Finset (Fin n₁) :=
  Finset.univ.filter fun x ↦ t ≤ (σ.symm x : ℕ)

/-- One iteration of the auxiliary urn process (`arxiv.tex:786–791`): after `t` balls have been
drawn along `σ`, deem the `m` lowest-numbered remaining balls "good" and draw balls without
replacement until a good ball is drawn, returning the updated total number of balls drawn. -/
def urnStep {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) (t m : ℕ) : ℕ :=
  let G := urnGoodBalls (urnRemaining σ t) m
  let hits := Finset.univ.filter fun j : Fin n₁ ↦ t ≤ (j : ℕ) ∧ σ j ∈ G
  if h : hits.Nonempty then (hits.min' h : ℕ) + 1 else t

/-- Total number of balls drawn from an urn of `n₁` numbered balls across iterations with good-ball
counts `ns = [n₁, ..., nᵣ]` along draw order `σ : Equiv.Perm (Fin n₁)`. -/
def urnDrawCount (n₁ : ℕ) (ns : List ℕ) (σ : Equiv.Perm (Fin n₁)) : ℕ :=
  ns.foldl (fun t m ↦ urnStep σ t m) 0

/-- The probability mass function $q(s; n_1, \dots, n_r) = P(X = s)$ of the auxiliary
without-replacement urn distribution $H(n_1, \dots, n_r)$ (`arxiv.tex:783–793`), defined as the
probability under `urnMeasure n₁` that `urnDrawCount n₁ ns σ = s`. -/
noncomputable def urnDistProb (ns : List ℕ) (s : ℕ) : ℝ :=
  match ns with
  | [] => 0
  | n₁ :: rest =>
    (urnMeasure n₁).real {σ : Equiv.Perm (Fin n₁) | urnDrawCount n₁ (n₁ :: rest) σ = s}

private lemma card_fin_lt_eq (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m).card = m := by
  trans (Finset.range m).card
  · refine Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
        ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  · exact Finset.card_range m

private lemma card_fin_ge_eq (n t : ℕ) :
    (Finset.univ.filter fun j : Fin n ↦ t ≤ (j : ℕ)).card = n - t := by
  by_cases ht : t ≤ n
  · have h_disj : Disjoint (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < t)
        (Finset.univ.filter fun j : Fin n ↦ t ≤ (j : ℕ)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have h_uni : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < t) ∪
        (Finset.univ.filter fun j : Fin n ↦ t ≤ (j : ℕ)) = Finset.univ := by
      ext j; simp [lt_or_ge]
    have h_sum := Finset.card_union_of_disjoint h_disj
    rw [h_uni, Finset.card_univ, Fintype.card_fin, card_fin_lt_eq n t ht] at h_sum; omega
  · have h_emp : (Finset.univ.filter fun j : Fin n ↦ t ≤ (j : ℕ)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by omega
    rw [h_emp, Finset.card_empty]; omega

private lemma card_urnGoodBalls {n₁ : ℕ} (R : Finset (Fin n₁)) {m : ℕ} (hm : m ≤ R.card) :
    (urnGoodBalls R m).card = m := by
  let e : Fin R.card ↪o Fin n₁ := R.orderEmbOfFin rfl
  have h_img_univ : Finset.univ.image e = R := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.orderEmbOfFin_mem R rfl k
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have h_rank : ∀ k : Fin R.card, (R.filter (· < e k)).card = (k : ℕ) := fun k ↦ by
    have h_eq : R.filter (· < e k) =
        (Finset.univ.filter fun j : Fin R.card ↦ (j : ℕ) < (k : ℕ)).image e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hxR, hxlt⟩
        rw [← h_img_univ] at hxR
        rcases Finset.mem_image.mp hxR with ⟨j, _, rfl⟩
        exact ⟨j, e.lt_iff_lt.mp hxlt, rfl⟩
      · rintro ⟨j, hjk, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem R rfl j, e.lt_iff_lt.mpr hjk⟩
    rw [h_eq, Finset.card_image_of_injective _ e.injective,
      card_fin_lt_eq R.card (k : ℕ) (Nat.le_of_lt k.isLt)]
  have h_good : urnGoodBalls R m =
      (Finset.univ.filter fun j : Fin R.card ↦ (j : ℕ) < m).image e := by
    ext x
    simp only [urnGoodBalls, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxR, hcard⟩
      rw [← h_img_univ] at hxR
      rcases Finset.mem_image.mp hxR with ⟨k, _, rfl⟩
      rw [h_rank k] at hcard; exact ⟨k, hcard, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem R rfl k, by rw [h_rank k]; exact hk⟩
  rw [h_good, Finset.card_image_of_injective _ e.injective, card_fin_lt_eq R.card m hm]

private lemma card_urnRemaining {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) (t : ℕ) :
    (urnRemaining σ t).card = n₁ - t := by
  have h_eq : urnRemaining σ t = (Finset.univ.filter fun j : Fin n₁ ↦ t ≤ (j : ℕ)).image σ := by
    ext x
    simp only [urnRemaining, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ ⟨σ.symm x, ht, σ.apply_symm_apply x⟩,
      fun ⟨j, hj, hxj⟩ ↦ by subst hxj; simpa using hj⟩
  rw [h_eq, Finset.card_image_of_injective _ σ.injective, card_fin_ge_eq]

private lemma urnStep_hits_eq_image {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) (t m : ℕ) :
    (Finset.univ.filter fun j : Fin n₁ ↦
        t ≤ (j : ℕ) ∧ σ j ∈ urnGoodBalls (urnRemaining σ t) m) =
      (urnGoodBalls (urnRemaining σ t) m).image σ.symm := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ⟨_, hG⟩; exact ⟨σ j, hG, σ.symm_apply_apply j⟩
  · rintro ⟨x, hxG, rfl⟩
    have hxR : x ∈ urnRemaining σ t := (Finset.mem_filter.mp hxG).1
    exact ⟨(Finset.mem_filter.mp hxR).2, by simpa using hxG⟩

private lemma urnStep_ge {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) (t m : ℕ) : t ≤ urnStep σ t m := by
  dsimp only [urnStep]
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    have ht := (Finset.mem_filter.mp hmem).2.1
    omega
  · exact le_rfl

private lemma urnStep_bounds {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) {t m : ℕ}
    (hm : 1 ≤ m) (htm : t + m ≤ n₁) :
    t + 1 ≤ urnStep σ t m ∧ urnStep σ t m ≤ n₁ - m + 1 := by
  dsimp only [urnStep]
  have h_hits := urnStep_hits_eq_image σ t m
  have h_card_G : (urnGoodBalls (urnRemaining σ t) m).card = m :=
    card_urnGoodBalls _ (by rw [card_urnRemaining]; omega)
  have h_card_hits : (Finset.univ.filter fun j : Fin n₁ ↦
      t ≤ (j : ℕ) ∧ σ j ∈ urnGoodBalls (urnRemaining σ t) m).card = m := by
    rw [h_hits, Finset.card_image_of_injective _ σ.symm.injective, h_card_G]
  have hne : (Finset.univ.filter fun j : Fin n₁ ↦
      t ≤ (j : ℕ) ∧ σ j ∈ urnGoodBalls (urnRemaining σ t) m).Nonempty :=
    Finset.card_pos.mp (by omega)
  simp only [hne, ↓reduceDIte]
  set j₀ := (Finset.univ.filter fun j : Fin n₁ ↦
      t ≤ (j : ℕ) ∧ σ j ∈ urnGoodBalls (urnRemaining σ t) m).min' hne
  have hj₀_mem := Finset.min'_mem _ hne
  have hj₀_ge : t ≤ (j₀ : ℕ) := (Finset.mem_filter.mp hj₀_mem).2.1
  have h_sub : (Finset.univ.filter fun j : Fin n₁ ↦
      t ≤ (j : ℕ) ∧ σ j ∈ urnGoodBalls (urnRemaining σ t) m) ⊆
      Finset.univ.filter fun j : Fin n₁ ↦ (j₀ : ℕ) ≤ (j : ℕ) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le _ j hj⟩
  have h_le := Finset.card_le_card h_sub
  rw [h_card_hits, card_fin_ge_eq] at h_le
  exact ⟨by omega, by omega⟩

private lemma urnDrawCount_foldl_ge {n₁ : ℕ} (σ : Equiv.Perm (Fin n₁)) (l : List ℕ) (t : ℕ) :
    t ≤ l.foldl (fun u m ↦ urnStep σ u m) t := by
  induction l generalizing t with
  | nil => exact le_rfl
  | cons m rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (urnStep_ge σ t m) (ih (urnStep σ t m))

private lemma urnDrawCount_bounds {n₁ : ℕ} {ns : List ℕ} (hne : ns ≠ [])
    (hhead : ns.head hne = n₁) (hdec : ns.Pairwise (· > ·)) (hpos : ∀ m ∈ ns, 0 < m)
    (σ : Equiv.Perm (Fin n₁)) :
    ns.length ≤ urnDrawCount n₁ ns σ ∧ urnDrawCount n₁ ns σ ≤ n₁ - ns.getLast hne + 1 := by
  induction ns using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l nᵣ ih =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.head_cons, List.getLast_singleton] at hhead ⊢
      have hnᵣ : 1 ≤ nᵣ := hpos nᵣ (by simp)
      subst hhead
      have hb := urnStep_bounds σ (t := 0) hnᵣ (by omega)
      simp only [urnDrawCount, List.foldl_cons, List.foldl_nil, List.length_singleton]
      omega
    | cons a rest =>
      have hne_l : a :: rest ≠ [] := List.cons_ne_nil _ _
      have hhead_l : (a :: rest).head hne_l = n₁ := by simpa using hhead
      have hdec_l : (a :: rest).Pairwise (· > ·) :=
        hdec.sublist (List.sublist_append_left _ _)
      have hpos_l : ∀ m ∈ a :: rest, 0 < m := fun m hm ↦ hpos m (List.mem_append_left _ hm)
      have hb_l := ih hne_l hhead_l hdec_l hpos_l
      have hnr_pos : 1 ≤ nᵣ := hpos nᵣ (by simp)
      have h_prev_gt : (a :: rest).getLast hne_l > nᵣ :=
        (List.pairwise_append.mp hdec).2.2 _ (List.getLast_mem hne_l) _ (by simp)
      have h_n1_ge : (a :: rest).getLast hne_l ≤ n₁ := by
        have hmem := List.getLast_mem hne_l
        rw [← hhead_l, List.head_cons]
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · exact h_eq.le
        · exact le_of_lt ((List.pairwise_cons.mp hdec_l).1 _ hmem')
      have h_tm : urnDrawCount n₁ (a :: rest) σ + nᵣ ≤ n₁ := by omega
      have hb_step := urnStep_bounds σ hnr_pos h_tm
      simp only [urnDrawCount, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, List.length_singleton, List.getLast_append_singleton] at hb_l hb_step ⊢
      omega

private lemma urnRemaining_eq_of_eq_on_lt {n₁ t u : ℕ} (hut : u ≤ t)
    {σ τ : Equiv.Perm (Fin n₁)} (hagree : ∀ j : Fin n₁, (j : ℕ) < t → σ j = τ j) :
    urnRemaining σ u = urnRemaining τ u := by
  have h_iff : ∀ (ρ : Equiv.Perm (Fin n₁)) (x : Fin n₁),
      x ∈ urnRemaining ρ u ↔ ∀ j : Fin n₁, (j : ℕ) < u → ρ j ≠ x := fun ρ x ↦ by
    simp only [urnRemaining, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j hj hxj; subst hxj; rw [ρ.symm_apply_apply] at h; omega
    · intro h; by_contra hlt
      exact h (ρ.symm x) (Nat.lt_of_not_le hlt) (ρ.apply_symm_apply x)
  ext x; rw [h_iff σ x, h_iff τ x]
  exact forall₂_congr fun j hj ↦ by rw [hagree j (lt_of_lt_of_le hj hut)]

private lemma urnStep_eq_of_eq_on_lt {n₁ t u m : ℕ} (hut : u ≤ t)
    {σ τ : Equiv.Perm (Fin n₁)} (hagree : ∀ j : Fin n₁, (j : ℕ) < t → σ j = τ j)
    (hstep : urnStep σ u m ≤ t) :
    urnStep τ u m = urnStep σ u m := by
  have hR : urnRemaining σ u = urnRemaining τ u := urnRemaining_eq_of_eq_on_lt hut hagree
  have hG : urnGoodBalls (urnRemaining τ u) m = urnGoodBalls (urnRemaining σ u) m := by rw [hR]
  dsimp only [urnStep] at hstep ⊢
  set Hσ := Finset.univ.filter fun j : Fin n₁ ↦
    u ≤ (j : ℕ) ∧ σ j ∈ urnGoodBalls (urnRemaining σ u) m
  set Hτ := Finset.univ.filter fun j : Fin n₁ ↦
    u ≤ (j : ℕ) ∧ τ j ∈ urnGoodBalls (urnRemaining τ u) m
  have h_card_eq : Hτ.card = Hσ.card := by
    rw [show Hτ = (urnGoodBalls (urnRemaining τ u) m).image τ.symm from urnStep_hits_eq_image τ u m,
      show Hσ = (urnGoodBalls (urnRemaining σ u) m).image σ.symm from urnStep_hits_eq_image σ u m,
      Finset.card_image_of_injective _ τ.symm.injective,
      Finset.card_image_of_injective _ σ.symm.injective, hG]
  by_cases hneσ : Hσ.Nonempty
  · have hneτ : Hτ.Nonempty :=
      Finset.card_pos.mp (by rw [h_card_eq]; exact Finset.card_pos.mpr hneσ)
    simp only [hneσ, ↓reduceDIte] at hstep ⊢
    simp only [hneτ, ↓reduceDIte]
    set j₀ := Hσ.min' hneσ
    have hj₀_lt : (j₀ : ℕ) < t := by omega
    have hj₀_memσ := Finset.min'_mem Hσ hneσ
    have hj₀_memτ : j₀ ∈ Hτ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₀_memσ).2.1, ?_⟩
      rw [hG, ← hagree j₀ hj₀_lt]; exact (Finset.mem_filter.mp hj₀_memσ).2.2
    have h_min_eq : Hτ.min' hneτ = j₀ := by
      refine le_antisymm (Finset.min'_le Hτ j₀ hj₀_memτ) ?_
      set j₁ := Hτ.min' hneτ
      have hj₁_le : j₁ ≤ j₀ := Finset.min'_le Hτ j₀ hj₀_memτ
      have hj₁_lt : (j₁ : ℕ) < t := lt_of_le_of_lt hj₁_le hj₀_lt
      have hj₁_memτ := Finset.min'_mem Hτ hneτ
      have hj₁_memσ : j₁ ∈ Hσ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₁_memτ).2.1, ?_⟩
        rw [hagree j₁ hj₁_lt, ← hG]; exact (Finset.mem_filter.mp hj₁_memτ).2.2
      exact Finset.min'_le Hσ j₁ hj₁_memσ
    rw [h_min_eq]
  · have hneτ : ¬ Hτ.Nonempty := fun h ↦ hneσ (Finset.card_pos.mp (by
      rw [← h_card_eq]; exact Finset.card_pos.mpr h))
    simp only [hneσ, hneτ, ↓reduceDIte]

private lemma urnDrawCount_foldl_eq_of_eq_on_lt {n₁ t : ℕ} {σ τ : Equiv.Perm (Fin n₁)}
    (hagree : ∀ j : Fin n₁, (j : ℕ) < t → σ j = τ j) (l : List ℕ) (u : ℕ)
    (hle : l.foldl (fun v m ↦ urnStep σ v m) u ≤ t) :
    l.foldl (fun v m ↦ urnStep τ v m) u = l.foldl (fun v m ↦ urnStep σ v m) u := by
  induction l generalizing u with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.foldl_cons] at hle ⊢
    have hstep_le : urnStep σ u m ≤ t := le_trans (urnDrawCount_foldl_ge σ rest _) hle
    have hu_le : u ≤ t := le_trans (urnStep_ge σ u m) hstep_le
    rw [urnStep_eq_of_eq_on_lt hu_le hagree hstep_le]
    exact ih (urnStep σ u m) hle

private lemma urn_perm_map_powersetCard {α : Type*} [DecidableEq α] {m : ℕ}
    {S Q₁ Q₂ : Finset α} (h₁ : Q₁ ∈ Finset.powersetCard m S)
    (h₂ : Q₂ ∈ Finset.powersetCard m S) :
    ∃ μ : Equiv.Perm S, Q₁.image (Equiv.Perm.ofSubtype μ) = Q₂ := by
  rcases Finset.mem_powersetCard.mp h₁ with ⟨hQ₁S, hQ₁c⟩
  rcases Finset.mem_powersetCard.mp h₂ with ⟨hQ₂S, hQ₂c⟩
  let p₁ : S → Prop := fun x ↦ x.1 ∈ Q₁; let p₂ : S → Prop := fun x ↦ x.1 ∈ Q₂
  have hp_card : ∀ (Q : Finset α) (hQS : Q ⊆ S), Fintype.card {x : S // x.1 ∈ Q} = Q.card :=
    fun Q hQS ↦ by
      rw [← Fintype.card_coe Q]
      exact Fintype.card_of_bijective (f := fun x : {x : S // x.1 ∈ Q} ↦ (⟨x.1.1, x.2⟩ : Q))
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val h)),
          fun y ↦ ⟨⟨⟨y.1, hQS y.2⟩, y.2⟩, rfl⟩⟩
  have hp₁ : Fintype.card {x : S // p₁ x} = m := (hp_card Q₁ hQ₁S).trans hQ₁c
  have hp₂ : Fintype.card {x : S // p₂ x} = m := (hp_card Q₂ hQ₂S).trans hQ₂c
  have hc_sub : ∀ (p : S → Prop) [DecidablePred p],
      Fintype.card {x : S // p x} = m → Fintype.card {x : S // ¬ p x} = Fintype.card S - m := by
    intro p _ hp
    have := Fintype.card_sum (α := {x : S // p x}) (β := {x : S // ¬ p x})
    have := Fintype.card_congr (Equiv.sumCompl p); omega
  let e₁ := Fintype.equivOfCardEq (hp₁.trans hp₂.symm)
  let e₂ := Fintype.equivOfCardEq ((hc_sub p₁ hp₁).trans (hc_sub p₂ hp₂).symm)
  let μ : Equiv.Perm S :=
    (Equiv.sumCompl p₁).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p₂))
  refine ⟨μ, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective _ (Equiv.Perm.ofSubtype μ).injective, hQ₁c, hQ₂c])⟩
  rcases Finset.mem_image.mp hy with ⟨x, hxQ₁, rfl⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem μ (hQ₁S hxQ₁)]
  have h_sc : (Equiv.sumCompl p₁).symm ⟨x, hQ₁S hxQ₁⟩ = Sum.inl ⟨⟨x, hQ₁S hxQ₁⟩, hxQ₁⟩ :=
    (Equiv.sumCompl p₁).symm_apply_eq.mpr rfl
  change (Equiv.sumCompl p₂ ((Equiv.sumCongr e₁ e₂)
    ((Equiv.sumCompl p₁).symm ⟨x, hQ₁S hxQ₁⟩))).1 ∈ Q₂
  rw [h_sc]; exact (e₁ ⟨⟨x, hQ₁S hxQ₁⟩, hxQ₁⟩).2

private lemma urn_card_powersetCard_min_eq_choose {n t s m : ℕ} (hm : 1 ≤ m) (hts : t < s)
    (hsn : s + m ≤ n + 1) :
    let T_fin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t ≤ (i : ℕ)
    let idx_s : Fin n := ⟨s - 1, by omega⟩
    ((Finset.powersetCard m T_fin).filter fun Q ↦ idx_s ∈ Q ∧ ∀ j ∈ Q, idx_s ≤ j).card =
      Nat.choose (n - s) (m - 1) := by
  intro T_fin idx_s
  let S_fin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ (i : ℕ)
  rw [← card_fin_ge_eq n s, ← Finset.card_powersetCard (m - 1) S_fin]; symm
  have h_not_S : ∀ Q' ⊆ S_fin, idx_s ∉ Q' := fun Q' hQ'S h_in ↦ by
    have : s ≤ s - 1 := (Finset.mem_filter.mp (hQ'S h_in)).2; omega
  refine Finset.card_bij (fun Q' _ ↦ insert idx_s Q') (fun Q' hQ' ↦ ?_)
    (fun Q₁ hQ₁ Q₂ hQ₂ h_ins ↦ by
      simpa [Finset.erase_insert (h_not_S Q₁ (Finset.mem_powersetCard.mp hQ₁).1),
        Finset.erase_insert (h_not_S Q₂ (Finset.mem_powersetCard.mp hQ₂).1)] using
        congr_arg (fun X ↦ X.erase idx_s) h_ins) fun Q hQ ↦ ?_
  · rcases Finset.mem_powersetCard.mp hQ' with ⟨hQ'S, hQ'c⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_,
      by rw [Finset.card_insert_of_notMem (h_not_S Q' hQ'S), hQ'c]; omega⟩,
      Finset.mem_insert_self _ _, fun j hj ↦ ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjQ'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t ≤ s - 1; omega⟩
      · have := (Finset.mem_filter.mp (hQ'S hjQ')).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjQ'
      · exact le_rfl
      · have := (Finset.mem_filter.mp (hQ'S hjQ')).2
        rw [Fin.le_iff_val_le_val]; change s - 1 ≤ (j : ℕ); omega
  · rcases Finset.mem_filter.mp hQ with ⟨hQT, h_in, h_min⟩
    refine ⟨Q.erase idx_s, Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_,
      by rw [Finset.card_erase_of_mem h_in, (Finset.mem_powersetCard.mp hQT).2]⟩,
      Finset.insert_erase h_in⟩
    rcases Finset.mem_erase.mp hj with ⟨hne, hjQ⟩
    have hlt : s - 1 < (j : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne (h_min j hjQ) hne.symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private lemma urn_sum_comp_of_const_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (K : ℕ) (hK : ∀ b : β, (Finset.univ.filter fun a ↦ φ a = b).card = K)
    (g : β → ℝ) :
    (∑ a : α, g (φ a)) = (K : ℝ) * ∑ b : β, g b := by
  rw [Finset.mul_sum]
  calc ∑ a : α, g (φ a)
      = ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ φ a = b), g (φ a) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
            (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∑ b : β, (K : ℝ) * g b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
            Finset.sum_const, hK b, nsmul_eq_mul]

private lemma card_urnStep_right_ofSubtype {n₁ t s m : ℕ} (hm : 1 ≤ m) (hts : t < s)
    (hsn : s + m ≤ n₁ + 1) (σ : Equiv.Perm (Fin n₁)) :
    let T_fin : Finset (Fin n₁) := Finset.univ.filter fun i : Fin n₁ ↦ t ≤ (i : ℕ)
    ((Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦
        urnStep (σ * Equiv.Perm.ofSubtype ρ) t m = s).card : ℝ) =
      (Fintype.card (Equiv.Perm T_fin) : ℝ) * urnTransition n₁ m t s := by
  classical
  intro T_fin
  let G : Finset (Fin n₁) := urnGoodBalls (urnRemaining σ t) m
  have hG_card : G.card = m := card_urnGoodBalls _ (by rw [card_urnRemaining]; omega)
  let P_σ : Finset (Fin n₁) := G.image σ.symm
  have hP_sub : P_σ ⊆ T_fin := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨x, hxG, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hxG).1).2⟩
  have hP_card : P_σ.card = m := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, hG_card]
  have hP_mem : P_σ ∈ Finset.powersetCard m T_fin := Finset.mem_powersetCard.mpr ⟨hP_sub, hP_card⟩
  let idx_s : Fin n₁ := ⟨s - 1, by omega⟩
  let φ : Equiv.Perm T_fin → {Q // Q ∈ Finset.powersetCard m T_fin} := fun ρ ↦
    ⟨P_σ.image (Equiv.Perm.ofSubtype ρ.symm), Finset.mem_powersetCard.mpr ⟨fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨i, hiP, rfl⟩
      rw [Equiv.Perm.ofSubtype_apply_of_mem ρ.symm (hP_sub hiP)]
      exact (ρ.symm ⟨i, hP_sub hiP⟩).2,
      by rw [Finset.card_image_of_injective _ (Equiv.Perm.ofSubtype ρ.symm).injective, hP_card]⟩⟩
  let K_q := (Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦ φ ρ = ⟨P_σ, hP_mem⟩).card
  have hK_q : ∀ q : {Q // Q ∈ Finset.powersetCard m T_fin},
      (Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦ φ ρ = q).card = K_q := fun q ↦ by
    rcases urn_perm_map_powersetCard q.2 hP_mem with ⟨μ, hμ⟩
    have h_act : ∀ (ρ η : Equiv.Perm T_fin),
        (φ (ρ * η)).1 = (φ ρ).1.image (Equiv.Perm.ofSubtype η⁻¹) := fun ρ η ↦ by
      have h_ms : Equiv.Perm.ofSubtype (ρ * η).symm =
          Equiv.Perm.ofSubtype η⁻¹ * Equiv.Perm.ofSubtype ρ.symm := by
        change Equiv.Perm.ofSubtype ((ρ * η)⁻¹) = _; rw [mul_inv_rev, map_mul]; rfl
      change P_σ.image (Equiv.Perm.ofSubtype (ρ * η).symm) = _
      rw [h_ms, Equiv.Perm.coe_mul, ← Finset.image_image]
    refine Finset.card_bij (fun ρ _ ↦ ρ * μ⁻¹)
      (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
        rw [h_act, inv_inv, (Finset.mem_filter.mp hρ).2, hμ]⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h) fun ρ' hρ' ↦
        ⟨ρ' * μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
          rw [h_act, show (φ ρ').1 = P_σ from congr_arg Subtype.val (Finset.mem_filter.mp hρ').2,
            ← hμ, Finset.image_image,
            show ((Equiv.Perm.ofSubtype μ⁻¹ : Equiv.Perm (Fin n₁)) ∘ Equiv.Perm.ofSubtype μ) = id
              from funext fun x ↦ by
                change (Equiv.Perm.ofSubtype μ⁻¹ * Equiv.Perm.ofSubtype μ) x = x
                rw [← map_mul, inv_mul_cancel, map_one]; rfl, Finset.image_id]⟩,
          mul_inv_cancel_right ρ' μ⟩
  have h_ind_eq : ∀ ρ : Equiv.Perm T_fin,
      (urnStep (σ * Equiv.Perm.ofSubtype ρ) t m = s) ↔
        (idx_s ∈ (φ ρ).1 ∧ ∀ j ∈ (φ ρ).1, idx_s ≤ j) := fun ρ ↦ by
    have hagree : ∀ j : Fin n₁, (j : ℕ) < t → (σ * Equiv.Perm.ofSubtype ρ) j = σ j := fun j hj ↦ by
      have hnot : j ∉ T_fin := fun hmem ↦ by have := (Finset.mem_filter.mp hmem).2; omega
      change σ (Equiv.Perm.ofSubtype ρ j) = σ j
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ hnot]
    have hR : urnRemaining (σ * Equiv.Perm.ofSubtype ρ) t = urnRemaining σ t :=
      urnRemaining_eq_of_eq_on_lt le_rfl hagree
    have h_hits : (Finset.univ.filter fun j : Fin n₁ ↦
        t ≤ (j : ℕ) ∧ (σ * Equiv.Perm.ofSubtype ρ) j ∈
          urnGoodBalls (urnRemaining (σ * Equiv.Perm.ofSubtype ρ) t) m) = (φ ρ).1 := by
      rw [urnStep_hits_eq_image, hR]
      change G.image ((Equiv.Perm.ofSubtype ρ)⁻¹ * σ⁻¹) = P_σ.image (Equiv.Perm.ofSubtype ρ.symm)
      rw [Equiv.Perm.coe_mul, ← Finset.image_image]; rfl
    have hne : (φ ρ).1.Nonempty := Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp (φ ρ).2).2]; omega)
    dsimp only [urnStep]
    simp only [h_hits, hne, ↓reduceDIte]
    rw [show (((φ ρ).1.min' hne : ℕ) + 1 = s) ↔ (φ ρ).1.min' hne = idx_s from
        ⟨fun h ↦ Fin.ext (by dsimp [idx_s]; omega),
         fun h ↦ by have := congr_arg Fin.val h; dsimp [idx_s] at this; omega⟩,
      Finset.min'_eq_iff]
  let indQ : {Q // Q ∈ Finset.powersetCard m T_fin} → ℝ :=
    fun q ↦ if idx_s ∈ q.1 ∧ ∀ j ∈ q.1, idx_s ≤ j then 1 else 0
  have h_lhs : ((Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦
      urnStep (σ * Equiv.Perm.ofSubtype ρ) t m = s).card : ℝ) =
      ∑ ρ : Equiv.Perm T_fin, indQ (φ ρ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      dsimp only [indQ]; simp only [h_ind_eq ρ]; split_ifs <;> simp
  have h_rhs : (∑ q : {Q // Q ∈ Finset.powersetCard m T_fin}, indQ q) =
      (Nat.choose (n₁ - s) (m - 1) : ℝ) := by
    rw [← urn_card_powersetCard_min_eq_choose hm hts hsn, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_attach (Finset.powersetCard m T_fin)]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [indQ]; split_ifs <;> simp
  have h_tot : (Fintype.card (Equiv.Perm T_fin) : ℝ) =
      (K_q : ℝ) * (Nat.choose (n₁ - t) m : ℝ) := by
    have h1 := urn_sum_comp_of_const_fiber φ K_q hK_q (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe,
      Finset.card_powersetCard] at h1
    have hT : T_fin.card = n₁ - t := card_fin_ge_eq n₁ t
    rwa [hT] at h1
  have h_cne : (Nat.choose (n₁ - t) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [h_lhs, urn_sum_comp_of_const_fiber φ K_q hK_q indQ, h_rhs, h_tot,
    urnTransition_eq_choose_div hm hts hsn]
  field_simp [h_cne]

/-- For every strictly decreasing sequence of positive integers $n_1 > n_2 > \dots > n_r > 0$,
the probability mass function `urnDistProb ns s` of the auxiliary urn-drawing process
$H(n_1, \dots, n_r)$ equals the recursively defined `urnProb ns s` (`arxiv.tex:783–826`). -/
theorem urnDistProb_eq_urnProb {ns : List ℕ}
    (hdec : ns.Pairwise (· > ·)) (hpos : ∀ m ∈ ns, 0 < m) (s : ℕ) :
    urnDistProb ns s = urnProb ns s := by
  induction ns using List.reverseRecOn generalizing s with
  | nil => simp [urnDistProb]
  | append_singleton l nᵣ ih =>
    cases l with
    | nil =>
      simp only [List.nil_append] at hpos ⊢
      have h_all : ∀ σ : Equiv.Perm (Fin nᵣ), urnDrawCount nᵣ [nᵣ] σ = 1 := fun σ ↦ by
        have hb := urnDrawCount_bounds (n₁ := nᵣ) (List.cons_ne_nil nᵣ []) rfl hdec hpos σ
        simp only [List.length_singleton, List.getLast_singleton] at hb
        omega
      dsimp only [urnDistProb]
      rw [urnProb_singleton]
      by_cases hs : s = 1
      · subst hs
        have h_eq : {σ : Equiv.Perm (Fin nᵣ) | urnDrawCount nᵣ [nᵣ] σ = 1} = Set.univ := by
          ext σ; simp [h_all σ]
        simp only [↓reduceIte, h_eq, Measure.real_def, measure_univ, ENNReal.toReal_one]
      · have h_eq : {σ : Equiv.Perm (Fin nᵣ) | urnDrawCount nᵣ [nᵣ] σ = s} = ∅ := by
          ext σ; simp [h_all σ, Ne.symm hs]
        simp only [hs, ↓reduceIte, h_eq, Measure.real_def, measure_empty, ENNReal.toReal_zero]
    | cons n₁ rest =>
      have hne_l : n₁ :: rest ≠ [] := List.cons_ne_nil _ _
      have hne_all : (n₁ :: rest) ++ [nᵣ] ≠ [] := by simp
      have hdec_l : (n₁ :: rest).Pairwise (· > ·) :=
        hdec.sublist (List.sublist_append_left _ _)
      have hpos_l : ∀ m ∈ n₁ :: rest, 0 < m := fun m hm ↦ hpos m (List.mem_append_left _ hm)
      have hnr_pos : 1 ≤ nᵣ := hpos nᵣ (by simp)
      have h_prev_gt : (n₁ :: rest).getLast hne_l > nᵣ :=
        (List.pairwise_append.mp hdec).2.2 _ (List.getLast_mem hne_l) _ (by simp)
      have h_n1_ge : (n₁ :: rest).getLast hne_l ≤ n₁ := by
        rcases List.mem_cons.mp (List.getLast_mem hne_l) with h1 | h1
        · exact h1.le
        · exact le_of_lt ((List.pairwise_cons.mp hdec_l).1 _ h1)
      have hhead_all : ((n₁ :: rest) ++ [nᵣ]).head hne_all = n₁ := rfl
      by_cases hs_lt : s < ((n₁ :: rest) ++ [nᵣ]).length
      · rw [urnProb_eq_zero_of_lt_length hs_lt]
        have h_emp : {σ : Equiv.Perm (Fin n₁) |
            urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ = s} = ∅ := by
          ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have hb := urnDrawCount_bounds hne_all hhead_all hdec hpos σ; omega
        change (urnMeasure n₁).real {σ | urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ = s} = 0
        rw [h_emp, Measure.real_def, measure_empty, ENNReal.toReal_zero]
      · by_cases hs_gt : n₁ - nᵣ + 1 < s
        · have h_zero : urnProb ((n₁ :: rest) ++ [nᵣ]) s = 0 := by
            refine urnProb_eq_zero_of_gt hne_all ?_
            simpa [List.getLast_append_singleton] using hs_gt
          rw [h_zero]
          have h_emp : {σ : Equiv.Perm (Fin n₁) |
              urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ = s} = ∅ := by
            ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            have hb := urnDrawCount_bounds hne_all hhead_all hdec hpos σ
            simp only [List.getLast_append_singleton] at hb; omega
          change (urnMeasure n₁).real {σ | urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ = s} = 0
          rw [h_emp, Measure.real_def, measure_empty, ENNReal.toReal_zero]
        · have hs_ge' : ((n₁ :: rest) ++ [nᵣ]).length ≤ s := Nat.le_of_not_lt hs_lt
          have hs_le' : s ≤ n₁ - nᵣ + 1 := Nat.le_of_not_lt hs_gt
          have hlen2 : 2 ≤ ((n₁ :: rest) ++ [nᵣ]).length := by simp
          have h_headD : ((n₁ :: rest) ++ [nᵣ]).headD 0 = n₁ := rfl
          have h_lastD : ((n₁ :: rest) ++ [nᵣ]).getLastD 0 = nᵣ := by
            have h_aux : ∀ l : List ℕ, (l ++ [nᵣ]).getLastD 0 = nᵣ := fun l ↦ by
              induction l with
              | nil => rfl
              | cons a t iht =>
                cases t with
                | nil => rfl
                | cons b u => exact iht
            exact h_aux (n₁ :: rest)
          have h_drop : ((n₁ :: rest) ++ [nᵣ]).dropLast = n₁ :: rest := by
            have h_aux : ∀ l : List ℕ, (l ++ [nᵣ]).dropLast = l := fun l ↦ by
              induction l with
              | nil => rfl
              | cons a t iht =>
                cases t with
                | nil => rfl
                | cons b u =>
                  change a :: ((b :: u) ++ [nᵣ]).dropLast = a :: b :: u
                  rw [iht]
            exact h_aux (n₁ :: rest)
          rw [urnProb_recurrence hlen2 hs_ge' (by rw [h_headD, h_lastD]; exact hs_le'),
            h_drop, h_headD, h_lastD]
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          change (urnMeasure n₁).real {σ | urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ = s} = _
          rw [urnMeasure_real_eq_card_div]
          have h_fold : ∀ σ : Equiv.Perm (Fin n₁),
              urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ =
                urnStep σ (urnDrawCount n₁ (n₁ :: rest) σ) nᵣ := fun σ ↦ by
            simp [urnDrawCount]
          have h_part : (Finset.univ.filter fun σ : Equiv.Perm (Fin n₁) ↦
              σ ∈ {σ | urnDrawCount n₁ ((n₁ :: rest) ++ [nᵣ]) σ = s}).card =
              ∑ t ∈ Finset.Ico (n₁ :: rest).length s,
                (Finset.univ.filter fun σ : Equiv.Perm (Fin n₁) ↦
                  urnDrawCount n₁ (n₁ :: rest) σ = t ∧ urnStep σ t nᵣ = s).card := by
            rw [← Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ Finset.disjoint_filter.mpr
              fun σ _ h1 h2 ↦ hne (h1.1.symm.trans h2.1))]
            congr 1; ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_Ico, Set.mem_ofPred_eq]
            constructor
            · intro h
              have hb_l := urnDrawCount_bounds (n₁ := n₁) hne_l rfl hdec_l hpos_l σ
              have hb_st := urnStep_bounds σ hnr_pos
                (by omega : urnDrawCount n₁ (n₁ :: rest) σ + nᵣ ≤ n₁)
              refine ⟨urnDrawCount n₁ (n₁ :: rest) σ, ⟨hb_l.1, ?_⟩, rfl, ?_⟩
              · rw [h_fold σ] at h; omega
              · rwa [← h_fold σ]
            · rintro ⟨t, _, ht, hst⟩; rw [h_fold σ, ht]; exact hst
          rw [h_part, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_Ico] at ht
          rw [← ih hdec_l hpos_l t]
          change _ = (urnMeasure n₁).real {σ | urnDrawCount n₁ (n₁ :: rest) σ = t} * _
          rw [urnMeasure_real_eq_card_div, div_mul_eq_mul_div]
          congr 1
          let E_t : Finset (Equiv.Perm (Fin n₁)) :=
            Finset.univ.filter fun σ ↦ urnDrawCount n₁ (n₁ :: rest) σ = t
          have h_Et_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n₁) ↦
              σ ∈ {σ | urnDrawCount n₁ (n₁ :: rest) σ = t}) = E_t := by
            ext σ; simp [E_t]
          rw [h_Et_eq]
          let E_ts : Finset (Equiv.Perm (Fin n₁)) :=
            Finset.univ.filter fun σ ↦ urnDrawCount n₁ (n₁ :: rest) σ = t ∧ urnStep σ t nᵣ = s
          let T_fin : Finset (Fin n₁) := Finset.univ.filter fun i : Fin n₁ ↦ t ≤ (i : ℕ)
          have h_inv_Et : ∀ (σ : Equiv.Perm (Fin n₁)) (ρ : Equiv.Perm T_fin),
              σ * Equiv.Perm.ofSubtype ρ ∈ E_t ↔ σ ∈ E_t := fun σ ρ ↦ by
            have h_fwd : ∀ (σ : Equiv.Perm (Fin n₁)) (ρ : Equiv.Perm T_fin),
                σ ∈ E_t → σ * Equiv.Perm.ofSubtype ρ ∈ E_t := fun σ ρ hσ ↦ by
              have hagree : ∀ j : Fin n₁, (j : ℕ) < t →
                  σ j = (σ * Equiv.Perm.ofSubtype ρ) j := fun j hj ↦ by
                have hnot : j ∉ T_fin := fun hmem ↦ by have := (Finset.mem_filter.mp hmem).2; omega
                change σ j = σ (Equiv.Perm.ofSubtype ρ j)
                rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ hnot]
              have hval : urnDrawCount n₁ (n₁ :: rest) σ = t := (Finset.mem_filter.mp hσ).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [urnDrawCount] at hval ⊢
              rw [urnDrawCount_foldl_eq_of_eq_on_lt hagree (n₁ :: rest) 0 hval.le, hval]
            refine ⟨fun h ↦ ?_, h_fwd σ ρ⟩
            have h2 := h_fwd (σ * Equiv.Perm.ofSubtype ρ) ρ⁻¹ h
            simpa [mul_assoc, ← map_mul] using h2
          have h_dbl_lhs : (Fintype.card (Equiv.Perm T_fin) : ℝ) * (E_ts.card : ℝ) =
              ∑ σ ∈ E_t, ((Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦
                urnStep (σ * Equiv.Perm.ofSubtype ρ) t nᵣ = s).card : ℝ) := by
            have h_step1 : ∀ ρ : Equiv.Perm T_fin,
                (E_ts.card : ℝ) = ∑ σ ∈ E_t,
                  (if urnStep (σ * Equiv.Perm.ofSubtype ρ) t nᵣ = s then (1 : ℝ) else 0) :=
              fun ρ ↦ by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  nsmul_eq_mul, mul_one]
                norm_cast
                refine Finset.card_bij (fun σ _ ↦ σ * Equiv.Perm.ofSubtype ρ⁻¹)
                  (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_right_cancel h) fun σ' hσ' ↦ ?_
                · rcases Finset.mem_filter.mp hσ with ⟨_, h1, h2⟩
                  refine Finset.mem_filter.mpr ⟨(h_inv_Et σ ρ⁻¹).mpr
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), ?_⟩
                  simpa [mul_assoc, ← map_mul] using h2
                · rcases Finset.mem_filter.mp hσ' with ⟨hσ'E, hst⟩
                  refine ⟨σ' * Equiv.Perm.ofSubtype ρ,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (Finset.mem_filter.mp ((h_inv_Et σ' ρ).mpr hσ'E)).2, hst⟩, ?_⟩
                  simp [mul_assoc]
            calc (Fintype.card (Equiv.Perm T_fin) : ℝ) * (E_ts.card : ℝ)
                = ∑ _ρ : Equiv.Perm T_fin, (E_ts.card : ℝ) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ = ∑ ρ : Equiv.Perm T_fin, ∑ σ ∈ E_t,
                    (if urnStep (σ * Equiv.Perm.ofSubtype ρ) t nᵣ = s then (1 : ℝ) else 0) :=
                    Finset.sum_congr rfl fun ρ _ ↦ h_step1 ρ
              _ = ∑ σ ∈ E_t, ∑ ρ : Equiv.Perm T_fin,
                    (if urnStep (σ * Equiv.Perm.ofSubtype ρ) t nᵣ = s then (1 : ℝ) else 0) :=
                    Finset.sum_comm
              _ = ∑ σ ∈ E_t, ((Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦
                    urnStep (σ * Equiv.Perm.ofSubtype ρ) t nᵣ = s).card : ℝ) :=
                    Finset.sum_congr rfl fun σ _ ↦ by
                      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                        nsmul_eq_mul, mul_one]
          have h_dbl_rhs : (∑ σ ∈ E_t, ((Finset.univ.filter fun ρ : Equiv.Perm T_fin ↦
                urnStep (σ * Equiv.Perm.ofSubtype ρ) t nᵣ = s).card : ℝ)) =
              (E_t.card : ℝ) * ((Fintype.card (Equiv.Perm T_fin) : ℝ) *
                urnTransition n₁ nᵣ t s) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun σ _ ↦
              card_urnStep_right_ofSubtype hnr_pos ht.2 (by omega) σ
          have h_card_pos : (Fintype.card (Equiv.Perm T_fin) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          exact mul_left_cancel₀ h_card_pos (by linarith)

/-- Lemma 4.4, base case: $q(1; n_1) = 1$ for $n_1 > 0$. -/
theorem urnDistProb_singleton_one {n₁ : ℕ} (hn₁ : 0 < n₁) : urnDistProb [n₁] 1 = 1 := by
  rw [urnDistProb_eq_urnProb (by simp) (by simpa using hn₁), urnProb_singleton_one]

/-- Lemma 4.4, single-stage vanishing: $q(s; n_1) = 0$ for $s > 1$ and
$n_1 > 0$. -/
theorem urnDistProb_singleton_of_gt_one {n₁ : ℕ} (hn₁ : 0 < n₁) {s : ℕ} (hs : 1 < s) :
    urnDistProb [n₁] s = 0 := by
  rw [urnDistProb_eq_urnProb (by simp) (by simpa using hn₁), urnProb_singleton_of_gt_one _ hs]

/-- Lemma 4.4, lower boundary: $q(s; n_1, \dots, n_r) = 0$ for $s < r$. -/
theorem urnDistProb_eq_zero_of_lt_length {ns : List ℕ} (hdec : ns.Pairwise (· > ·))
    (hpos : ∀ m ∈ ns, 0 < m) {s : ℕ} (hs : s < ns.length) :
    urnDistProb ns s = 0 := by
  rw [urnDistProb_eq_urnProb hdec hpos, urnProb_eq_zero_of_lt_length hs]

/-- Lemma 4.4, upper boundary: $q(s; n_1, \dots, n_r) = 0$ for
$s > n_1 - n_r + 1$. -/
theorem urnDistProb_eq_zero_of_gt {ns : List ℕ} (hne : ns ≠ []) (hdec : ns.Pairwise (· > ·))
    (hpos : ∀ m ∈ ns, 0 < m) {s : ℕ} (hs : ns.head hne - ns.getLast hne + 1 < s) :
    urnDistProb ns s = 0 := by
  rw [urnDistProb_eq_urnProb hdec hpos, urnProb_eq_zero_of_gt hne hs]

/-- Lemma 4.4, recurrence for the auxiliary urn-drawing distribution
$H(n_1, \dots, n_r)$ when $n_1 > \dots > n_r > 0$, $r \ge 2$, and $r \le s \le n_1 - n_r + 1$. -/
theorem urnDistProb_recurrence {ns : List ℕ} (h2 : 2 ≤ ns.length) (hdec : ns.Pairwise (· > ·))
    (hpos : ∀ m ∈ ns, 0 < m) {s : ℕ} (hs_ge : ns.length ≤ s)
    (hs_le : s ≤ ns.headD 0 - ns.getLastD 0 + 1) :
    urnDistProb ns s =
      ∑ t ∈ Finset.Ico (ns.length - 1) s,
        urnDistProb ns.dropLast t * urnTransition (ns.headD 0) (ns.getLastD 0) t s := by
  rw [urnDistProb_eq_urnProb hdec hpos, urnProb_recurrence h2 hs_ge hs_le]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [urnDistProb_eq_urnProb (hdec.sublist (List.dropLast_sublist _))
    (fun m hm ↦ hpos m (List.dropLast_subset _ hm))]

end Papers.arxiv_2205_15418
