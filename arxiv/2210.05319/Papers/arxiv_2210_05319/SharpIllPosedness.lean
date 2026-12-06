module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr B Mucha, Jan Peszek, "A fuzzy
   q-closest alignment model", arXiv:2210.05319, https://arxiv.org/abs/2210.05319, DOI:
   https://doi.org/10.1088/1361-6544/ad5781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2210_05319.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp $q$-Closest Alignment System and Planar Ill-Posedness

Formalizes the sharp $q$-closest alignment ODE (`\eqref{qclosed}`, `\eqref{Ni}`), Cucker–Dong
lexicographic and tie-inclusive/non-strict tie-breaking rules, and the planar non-uniqueness and
instability of Example 1 (`\label{ex1}`, `\eqref{conf}`) for
`arXiv:2210.05319v1` under standard Lean axioms.

## Main declarations

- `strictClosestNeighbors`, `card_strictClosestNeighbors_eq`, `literalSelfCountedNeighbors`,
  `literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred`, `cuckerDongNeighbors`,
  `card_cuckerDongNeighbors_eq`, `tieInclusiveNeighbors`, `nonStrictClosestNeighbors`:
  sharp $q$-closest neighbor sets, self-counting discrepancy, and tie-breaking conventions.
- `sharpQClosestForce`, `tieNormalizedSharpForce`, `weightedSharpQClosestForce`,
  `IsSharpQClosestSolution`, `IsTieNormalizedSharpSolution`:
  sharp alignment forces and ODE trajectory predicates.
- `example1InitPos`, `example1InitVel`, `example1_literal_q_two_discrepancy`,
  `example1_self_counted_q_two_nonuniqueness_and_instability`,
  `example1_repaired_q_one_nonuniqueness_and_instability`,
  `example1_nonStrict_and_tieNormalized_instability`,
  `example1_repaired_q_two_seven_particles`:
  literal $q = 2, N = 5$ discrepancy and exact non-uniqueness and perturbation-jump theorems
  ($> 1/10$ at $t = 1$) across self-counted $q = 2$, self-excluded $q = 1$, non-strict /
  tie-normalized $q = 1$, and seven-agent $q = 2$ planar configurations.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - `\eqref{qclosed}` & `\eqref{Ni}` (lines 150–207): `strictClosestNeighbors`,
    `literalSelfCountedNeighbors`, `cuckerDongNeighbors`, `tieInclusiveNeighbors`,
    `sharpQClosestForce`, `tieNormalizedSharpForce`, `IsSharpQClosestSolution`.
  - Figure 1 (`\label{fig:circle}`, lines 377–403) & Example 1 (`\label{ex1}`, `\eqref{conf}`,
    lines 406–450): `example1InitPos`, `example1InitVel`, `example1_literal_q_two_discrepancy`,
    `example1_self_counted_q_two_nonuniqueness_and_instability`,
    `example1_repaired_q_one_nonuniqueness_and_instability`,
    `example1_nonStrict_and_tieNormalized_instability`, `example1_repaired_q_two_seven_particles`.
  - `\eqref{phi-sys}` force definition (lines 1072–1074): `weightedSharpQClosestForce`,
    `weightedSharpQClosestForce_const_one`.

## Formalization Notes

1. `\eqref{Ni}` (line 192) omits $k \neq i$ while line 198 states $\#\mathcal{N}_i = q$:
   self-counting gives $q - 1$ (`literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred`) vs.
   $q$ (`card_strictClosestNeighbors_eq`).
2. Example 1 (`\label{ex1}`, lines 407–445) sets $N = 5, q = 2$ on `\eqref{conf}`: under
   `strictClosestNeighbors 2` (`example1_literal_q_two_discrepancy`), agent $1$ has force
   $(0, -1/2) \neq 0$ and agent $0$ has unique neighbor set $\{1, 3\}$; self-counted $q = 2$
   (`example1_self_counted_q_two_nonuniqueness_and_instability`), $q = 1, N = 5$
   (`example1_repaired_q_one_nonuniqueness_and_instability`), and $q = 2, N = 7$
   (`example1_repaired_q_two_seven_particles`) recover non-uniqueness and jump $> 1/10$.
-/
public section
noncomputable section
open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2210_05319

/-! ### Part 1: Sharp $q$-Closest Neighbor Sets, Tie-Breaking Rules, and ODE System -/
section SharpNeighbors

private lemma card_filter_ncard_lt_eq {α : Type*} (S : Finset α) (r : α → α → Prop)
    (hirr : ∀ a ∈ S, ¬ r a a) (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) {q : ℕ} (hq : q ≤ S.card) :
    (@Finset.filter α (fun a ↦ {b : α | b ∈ S ∧ r b a}.ncard < q)
      (Classical.decPred _) S).card = q := by
  classical
  let rk : α → ℕ := fun a ↦ (S.filter fun b ↦ r b a).card
  rw [show @Finset.filter α (fun a ↦ {b : α | b ∈ S ∧ r b a}.ncard < q)
      (Classical.decPred _) S = S.filter fun a ↦ rk a < q by
    ext a; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hfin : ({b : α | b ∈ S ∧ r b a} : Set α).Finite := S.finite_toSet.subset fun _ h ↦ h.1
    rw [Set.ncard_eq_toFinset_card _ hfin,
      show hfin.toFinset = S.filter (fun b ↦ r b a) by ext b; simp]]
  have hrk_lt : ∀ a ∈ S, ∀ b ∈ S, r a b → rk a < rk b := fun a ha b hb hab ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
          htrans c (Finset.mem_filter.mp hc).1 a ha b hb (Finset.mem_filter.mp hc).2 hab⟩,
       fun hEq ↦ by
         have hm : a ∈ S.filter fun c ↦ r c b := Finset.mem_filter.mpr ⟨ha, hab⟩
         rw [← hEq, Finset.mem_filter] at hm; exact hirr a ha hm.2⟩)
  have hinj : Set.InjOn rk ↑S := fun a ha b hb hEq ↦ by
    by_contra hne; exact (htot a ha b hb hne).elim (fun hab ↦ (hrk_lt a ha b hb hab).ne hEq)
      fun hba ↦ (hrk_lt b hb a ha hba).ne hEq.symm
  have himg : S.image rk = Finset.range S.card := Finset.eq_of_subset_of_card_le (fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ S, fun hEq ↦ by
        have hm' : a ∈ S.filter fun b ↦ r b a := by rwa [hEq]
        exact hirr a ha (Finset.mem_filter.mp hm').2⟩)))
    (by rw [Finset.card_range, Finset.card_image_of_injOn hinj])
  have hsub : (S.filter fun a ↦ rk a < q).image rk = Finset.range q := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, ⟨_, hlt⟩, hEq⟩ ↦ hEq ▸ hlt, fun hm ↦ ?_⟩
    have hmS : m ∈ S.image rk := by rw [himg]; exact Finset.mem_range.mpr (hm.trans_le hq)
    rcases Finset.mem_image.mp hmS with ⟨a, ha, hEq⟩; exact ⟨a, ⟨ha, hEq ▸ hm⟩, hEq⟩
  rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))),
    hsub, Finset.card_range]

section MetricNeighbors
variable {ι : Type*} [Fintype ι] {X : Type*} [PseudoMetricSpace X]

/-- Self-excluded $q$-closest neighbor set of agent `i` (`j ≠ i` with fewer than `q` closer
agents `k ≠ i`). -/
def strictClosestNeighbors (q : ℕ) (x : ι → X) (i : ι) : Finset ι :=
  @Finset.filter ι
    (fun j ↦ j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)}.ncard < q)
    (Classical.decPred _) Finset.univ
theorem strictClosestNeighbors_def (q : ℕ) (x : ι → X) (i : ι) :
    strictClosestNeighbors q x i = @Finset.filter ι
      (fun j ↦ j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)}.ncard < q)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_strictClosestNeighbors {q : ℕ} {x : ι → X} {i j : ι} :
    j ∈ strictClosestNeighbors q x i ↔
      j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)}.ncard < q := by
  rw [strictClosestNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp
theorem notMem_strictClosestNeighbors_self (q : ℕ) (x : ι → X) (i : ι) :
    i ∉ strictClosestNeighbors q x i := by simp
@[simp, grind =] theorem strictClosestNeighbors_zero (x : ι → X) (i : ι) :
    strictClosestNeighbors 0 x i = ∅ := by ext j; simp

/-- When distances from `x i` to all `j ≠ i` are pairwise distinct and `q ≤ Fintype.card ι - 1`,
`strictClosestNeighbors q x i` has cardinality `q`. -/
theorem card_strictClosestNeighbors_eq {q : ℕ} {x : ι → X} {i : ι} (hq : q ≤ Fintype.card ι - 1)
    (hinj : Set.InjOn (fun j ↦ dist (x i) (x j)) {j : ι | j ≠ i}) :
    (strictClosestNeighbors q x i).card = q := by
  classical
  let S : Finset ι := Finset.univ.erase i
  have hS : S.card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  rw [show strictClosestNeighbors q x i = @Finset.filter ι
      (fun j ↦ {k : ι | k ∈ S ∧ dist (x i) (x k) < dist (x i) (x j)}.ncard < q)
      (Classical.decPred _) S by ext j; simp [mem_strictClosestNeighbors, S]]
  exact card_filter_ncard_lt_eq S (fun k j ↦ dist (x i) (x k) < dist (x i) (x j))
    (fun _ _ ↦ lt_irrefl _) (fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2)
    (fun a ha b hb hne ↦ lt_or_gt_of_ne fun hd ↦
      hne (hinj (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hd)) (hS ▸ hq)

/-- Literal self-counted neighbor set where `k = i` is not excluded from the comparison count. -/
def literalSelfCountedNeighbors (q : ℕ) (x : ι → X) (i : ι) : Finset ι :=
  @Finset.filter ι (fun j ↦ j ≠ i ∧ {k : ι | dist (x i) (x k) < dist (x i) (x j)}.ncard < q)
    (Classical.decPred _) Finset.univ
theorem literalSelfCountedNeighbors_def (q : ℕ) (x : ι → X) (i : ι) :
    literalSelfCountedNeighbors q x i = @Finset.filter ι
      (fun j ↦ j ≠ i ∧ {k : ι | dist (x i) (x k) < dist (x i) (x j)}.ncard < q)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_literalSelfCountedNeighbors {q : ℕ} {x : ι → X} {i j : ι} :
    j ∈ literalSelfCountedNeighbors q x i ↔
      j ≠ i ∧ {k : ι | dist (x i) (x k) < dist (x i) (x j)}.ncard < q := by
  rw [literalSelfCountedNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp
/-- When `x j ≠ x i` for all `j ≠ i`, `literalSelfCountedNeighbors q` equals
`strictClosestNeighbors (q - 1)`. -/
theorem literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred {Y : Type*} [MetricSpace Y]
    (q : ℕ) {x : ι → Y} {i : ι} (hsep : ∀ j ≠ i, x j ≠ x i) :
    literalSelfCountedNeighbors q x i = strictClosestNeighbors (q - 1) x i := by
  ext j; simp only [mem_literalSelfCountedNeighbors, mem_strictClosestNeighbors]
  refine and_congr_right fun hji ↦ ?_
  have hpos : 0 < dist (x i) (x j) := dist_pos.mpr (hsep j hji).symm
  rw [show {k : ι | dist (x i) (x k) < dist (x i) (x j)} =
      insert i {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)} by
    ext k; simp only [Set.mem_ofPred, Set.mem_insert_iff]
    exact ⟨fun hk ↦ by_cases Or.inl fun h ↦ Or.inr ⟨h, hk⟩,
      fun h ↦ h.elim (fun hEq ↦ by simpa [hEq] using hpos) And.right⟩,
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]; omega
/-- Under `literalSelfCountedNeighbors 1`, no separated agent satisfies `# < 1`. -/
theorem literalSelfCountedNeighbors_one_eq_empty {Y : Type*} [MetricSpace Y]
    {x : ι → Y} {i : ι} (hsep : ∀ j ≠ i, x j ≠ x i) :
    literalSelfCountedNeighbors 1 x i = ∅ := by
  rw [literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred 1 hsep]; simp
/-- Under distinct positive distances from `x i` and `1 ≤ q ≤ Fintype.card ι`,
`literalSelfCountedNeighbors q x i` has cardinality `q - 1`. -/
theorem card_literalSelfCountedNeighbors_eq {Y : Type*} [MetricSpace Y]
    {q : ℕ} {x : ι → Y} {i : ι} (hq_pos : 1 ≤ q) (hq : q ≤ Fintype.card ι)
    (hsep : ∀ j ≠ i, x j ≠ x i) (hinj : Set.InjOn (fun j ↦ dist (x i) (x j)) {j : ι | j ≠ i}) :
    (literalSelfCountedNeighbors q x i).card = q - 1 := by
  rw [literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred q hsep]
  exact card_strictClosestNeighbors_eq (by omega) hinj

/-- Cucker–Dong lexicographic $q$-closest neighbor set on `Fin N`. -/
def cuckerDongNeighbors {N : ℕ} (q : ℕ) (x : Fin N → X) (i : Fin N) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun j ↦ j ≠ i ∧ {k : Fin N | k ≠ i ∧
      (dist (x i) (x k) < dist (x i) (x j) ∨ (dist (x i) (x k) = dist (x i) (x j) ∧ k < j))}.ncard
      < q) (Classical.decPred _) Finset.univ
theorem cuckerDongNeighbors_def {N : ℕ} (q : ℕ) (x : Fin N → X) (i : Fin N) :
    cuckerDongNeighbors q x i = @Finset.filter (Fin N) (fun j ↦ j ≠ i ∧ {k : Fin N | k ≠ i ∧
      (dist (x i) (x k) < dist (x i) (x j) ∨ (dist (x i) (x k) = dist (x i) (x j) ∧ k < j))}.ncard
      < q) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_cuckerDongNeighbors {N : ℕ} {q : ℕ} {x : Fin N → X} {i j : Fin N} :
    j ∈ cuckerDongNeighbors q x i ↔ j ≠ i ∧ {k : Fin N | k ≠ i ∧
      (dist (x i) (x k) < dist (x i) (x j) ∨ (dist (x i) (x k) = dist (x i) (x j) ∧ k < j))}.ncard
      < q := by rw [cuckerDongNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp
/-- Every Cucker–Dong neighbor belongs to `strictClosestNeighbors`. -/
theorem cuckerDongNeighbors_subset_strictClosestNeighbors {N : ℕ}
    (q : ℕ) (x : Fin N → X) (i : Fin N) :
    cuckerDongNeighbors q x i ⊆ strictClosestNeighbors q x i := fun j hj ↦ by
  rw [mem_cuckerDongNeighbors] at hj; rw [mem_strictClosestNeighbors]
  have hsub : {k : Fin N | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)} ⊆
      {k : Fin N | k ≠ i ∧ (dist (x i) (x k) < dist (x i) (x j) ∨
        (dist (x i) (x k) = dist (x i) (x j) ∧ k < j))} := fun _ hk ↦ ⟨hk.1, Or.inl hk.2⟩
  exact ⟨hj.1, lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) hj.2⟩
/-- For `q ≤ N - 1`, `cuckerDongNeighbors q x i` unconditionally has cardinality `q`. -/
theorem card_cuckerDongNeighbors_eq {N : ℕ} {q : ℕ} (x : Fin N → X) (i : Fin N)
    (hq : q ≤ N - 1) : (cuckerDongNeighbors q x i).card = q := by
  let S : Finset (Fin N) := Finset.univ.erase i
  have hS : S.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  let lex : Fin N → Fin N → Prop := fun k j ↦
    dist (x i) (x k) < dist (x i) (x j) ∨ (dist (x i) (x k) = dist (x i) (x j) ∧ k < j)
  rw [show cuckerDongNeighbors q x i = @Finset.filter (Fin N)
      (fun j ↦ {k : Fin N | k ∈ S ∧ lex k j}.ncard < q) (Classical.decPred _) S by
    ext j; simp [mem_cuckerDongNeighbors, S, lex]]
  refine card_filter_ncard_lt_eq S lex
    (fun _ _ h ↦ by rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt)
    (fun _ _ _ _ _ _ h1 h2 ↦ ?_) (fun a _ b _ hne ↦ ?_) (hS ▸ hq)
  · rcases h1 with h1 | ⟨he1, hk1⟩ <;> rcases h2 with h2 | ⟨he2, hk2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hk1.trans hk2⟩
  · rcases lt_trichotomy (dist (x i) (x a)) (dist (x i) (x b)) with hlt | heq' | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (lt_or_gt_of_ne hne).elim (fun hab ↦ Or.inl (Or.inr ⟨heq', hab⟩))
        (fun hba ↦ Or.inr (Or.inr ⟨heq'.symm, hba⟩))
    · exact Or.inr (Or.inl hgt)
/-- When `strictClosestNeighbors q x i` has size at most `q` and `q ≤ N - 1`, Cucker–Dong
tie-breaking coincides with `strictClosestNeighbors`. -/
theorem cuckerDongNeighbors_eq_strictClosestNeighbors_of_card_le {N : ℕ} {q : ℕ}
    {x : Fin N → X} {i : Fin N} (hq : q ≤ N - 1)
    (hcard : (strictClosestNeighbors q x i).card ≤ q) :
    cuckerDongNeighbors q x i = strictClosestNeighbors q x i :=
  Finset.eq_of_subset_of_card_le (cuckerDongNeighbors_subset_strictClosestNeighbors q x i)
    (by rw [card_cuckerDongNeighbors_eq x i hq]; exact hcard)
/-- Under pairwise distinct distances from `x i`, Cucker–Dong neighbors equal
`strictClosestNeighbors`. -/
theorem cuckerDongNeighbors_eq_strictClosestNeighbors {N : ℕ} (q : ℕ) {x : Fin N → X} {i : Fin N}
    (hinj : Set.InjOn (fun j ↦ dist (x i) (x j)) {j : Fin N | j ≠ i}) :
    cuckerDongNeighbors q x i = strictClosestNeighbors q x i := by
  ext j; simp only [mem_cuckerDongNeighbors, mem_strictClosestNeighbors]
  refine and_congr_right fun hji ↦ ?_
  rw [show {k : Fin N | k ≠ i ∧ (dist (x i) (x k) < dist (x i) (x j) ∨
      (dist (x i) (x k) = dist (x i) (x j) ∧ k < j))} =
      {k : Fin N | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)} by
    ext k; simp only [Set.mem_ofPred]; refine and_congr_right fun hki ↦ ⟨?_, Or.inl⟩
    exact fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd (hinj hki hji heq) hlt.ne]

/-- Tie-inclusive $q$-closest neighbor set retaining all tied agents at the $q$-th threshold. -/
def tieInclusiveNeighbors (q : ℕ) (x : ι → X) (i : ι) : Finset ι := strictClosestNeighbors q x i
theorem tieInclusiveNeighbors_def (q : ℕ) (x : ι → X) (i : ι) :
    tieInclusiveNeighbors q x i = strictClosestNeighbors q x i := by rfl
@[simp, grind =] theorem mem_tieInclusiveNeighbors {q : ℕ} {x : ι → X} {i j : ι} :
    j ∈ tieInclusiveNeighbors q x i ↔
      j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j)}.ncard < q :=
  mem_strictClosestNeighbors
/-- For `q ≤ Fintype.card ι - 1`, `tieInclusiveNeighbors q x i` contains at least `q` agents. -/
theorem le_card_tieInclusiveNeighbors {q : ℕ} (x : ι → X) (i : ι)
    (hq : q ≤ Fintype.card ι - 1) : q ≤ (tieInclusiveNeighbors q x i).card := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsub : (cuckerDongNeighbors q (x ∘ e.symm) (e i)).map e.symm.toEmbedding ⊆
      tieInclusiveNeighbors q x i := fun j hj ↦ by
    rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
    have hj'm := mem_strictClosestNeighbors.mp
      (cuckerDongNeighbors_subset_strictClosestNeighbors q (x ∘ e.symm) (e i) hj')
    rw [mem_tieInclusiveNeighbors]
    have himg : {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x (e.symm j'))} =
        e.symm '' {k' : Fin (Fintype.card ι) | k' ≠ e i ∧
          dist ((x ∘ e.symm) (e i)) ((x ∘ e.symm) k') <
            dist ((x ∘ e.symm) (e i)) ((x ∘ e.symm) j')} := by
      ext k; simp only [Set.mem_ofPred, Set.mem_image, Function.comp_apply, e.symm_apply_apply]
      exact ⟨fun ⟨hki, hd⟩ ↦ ⟨e k, ⟨fun hk ↦ hki (e.injective hk), by simpa using hd⟩, by simp⟩,
        fun ⟨k', ⟨hk', hd⟩, hEq⟩ ↦ hEq ▸ ⟨fun h ↦ hk' (by simpa using congrArg e h), hd⟩⟩
    simp only [Equiv.coe_toEmbedding]; rw [himg, Set.ncard_image_of_injective _ e.symm.injective]
    exact ⟨fun hEq ↦ hj'm.1 (by simpa using congrArg e hEq), hj'm.2⟩
  calc q = ((cuckerDongNeighbors q (x ∘ e.symm) (e i)).map e.symm.toEmbedding).card := by
        rw [Finset.card_map, card_cuckerDongNeighbors_eq (x ∘ e.symm) (e i) hq]
    _ ≤ (tieInclusiveNeighbors q x i).card := Finset.card_le_card hsub
end MetricNeighbors

section SharpForces
variable {ι X V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Sharp $q$-closest alignment force `-(q : ℝ)⁻¹ • ∑ j ∈ neighbors x i, (v i - v j)`. -/
def sharpQClosestForce (neighbors : (ι → X) → ι → Finset ι) (q : ℕ)
    (x : ι → X) (v : ι → V) (i : ι) : V := -(q : ℝ)⁻¹ • ∑ j ∈ neighbors x i, (v i - v j)
theorem sharpQClosestForce_def (neighbors : (ι → X) → ι → Finset ι) (q : ℕ)
    (x : ι → X) (v : ι → V) (i : ι) :
    sharpQClosestForce neighbors q x v i = -(q : ℝ)⁻¹ • ∑ j ∈ neighbors x i, (v i - v j) := by rfl
/-- Cardinality-normalized sharp alignment force replacing `1 / q` by `1 / #(neighbors x i)`. -/
def tieNormalizedSharpForce (neighbors : (ι → X) → ι → Finset ι)
    (x : ι → X) (v : ι → V) (i : ι) : V :=
  -((neighbors x i).card : ℝ)⁻¹ • ∑ j ∈ neighbors x i, (v i - v j)
theorem tieNormalizedSharpForce_def (neighbors : (ι → X) → ι → Finset ι)
    (x : ι → X) (v : ι → V) (i : ι) : tieNormalizedSharpForce neighbors x v i =
      -((neighbors x i).card : ℝ)⁻¹ • ∑ j ∈ neighbors x i, (v i - v j) := by rfl
/-- When `(neighbors x i).card = q`, `tieNormalizedSharpForce` equals `sharpQClosestForce`. -/
theorem tieNormalizedSharpForce_eq_sharpQClosestForce (neighbors : (ι → X) → ι → Finset ι)
    {q : ℕ} (x : ι → X) (v : ι → V) (i : ι) (hcard : (neighbors x i).card = q) :
    tieNormalizedSharpForce neighbors x v i = sharpQClosestForce neighbors q x v i := by
  rw [tieNormalizedSharpForce_def, sharpQClosestForce_def, hcard]
/-- Communication-weighted sharp $q$-closest alignment force. -/
def weightedSharpQClosestForce [PseudoMetricSpace X] (neighbors : (ι → X) → ι → Finset ι)
    (ψ : ℝ → ℝ) (q : ℕ) (x : ι → X) (v : ι → V) (i : ι) : V :=
  -(q : ℝ)⁻¹ • ∑ j ∈ neighbors x i, ψ (dist (x i) (x j)) • (v i - v j)
theorem weightedSharpQClosestForce_def [PseudoMetricSpace X] (neighbors : (ι → X) → ι → Finset ι)
    (ψ : ℝ → ℝ) (q : ℕ) (x : ι → X) (v : ι → V) (i : ι) :
    weightedSharpQClosestForce neighbors ψ q x v i =
      -(q : ℝ)⁻¹ • ∑ j ∈ neighbors x i, ψ (dist (x i) (x j)) • (v i - v j) := by rfl
/-- For unit communication weight `ψ ≡ 1`, `weightedSharpQClosestForce` equals
`sharpQClosestForce`. -/
theorem weightedSharpQClosestForce_const_one [PseudoMetricSpace X]
    (neighbors : (ι → X) → ι → Finset ι) (q : ℕ) (x : ι → X) (v : ι → V) (i : ι) :
    weightedSharpQClosestForce neighbors (fun _ ↦ 1) q x v i =
      sharpQClosestForce neighbors q x v i := by
  simp [weightedSharpQClosestForce_def, sharpQClosestForce_def]
end SharpForces

/-- Trajectory `(x, v)` solving the sharp $q$-closest ODE system on `s ⊆ ℝ`, continuous on
`closure s` with `x'_i = v_i` and `v'_i = sharpQClosestForce` within `s`. -/
structure IsSharpQClosestSolution {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : (ι → V) → ι → Finset ι) (q : ℕ) (s : Set ℝ) (x v : ℝ → ι → V) : Prop where
  /-- Position trajectory is continuous on `closure s`. -/
  continuousOn_pos : ContinuousOn x (closure s)
  /-- Velocity trajectory is continuous on `closure s`. -/
  continuousOn_vel : ContinuousOn v (closure s)
  /-- Position derivative within `s` equals velocity. -/
  hasDerivWithinAt_pos : ∀ t ∈ s, ∀ i : ι, HasDerivWithinAt (fun τ ↦ x τ i) (v t i) s t
  /-- Velocity derivative within `s` equals `sharpQClosestForce`. -/
  hasDerivWithinAt_vel : ∀ t ∈ s, ∀ i : ι,
    HasDerivWithinAt (fun τ ↦ v τ i) (sharpQClosestForce neighbors q (x t) (v t) i) s t
end SharpNeighbors

/-! ### Part 2: Planar Ill-Posedness, Non-Uniqueness, and Perturbation Instability -/
section Example1IllPosedness

/-- Helper constructor for a planar vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
theorem planarVec_def (a b : ℝ) : planarVec a b = WithLp.toLp 2 ![a, b] := by rfl
@[simp, grind =] theorem planarVec_ofLp_zero (a b : ℝ) : (planarVec a b).ofLp 0 = a := by rfl
@[simp, grind =] theorem planarVec_ofLp_one (a b : ℝ) : (planarVec a b).ofLp 1 = b := by rfl
@[simp] theorem planarVec_zero : planarVec 0 0 = 0 := by
  ext i; fin_cases i <;> simp [planarVec_def]
@[simp] theorem planarVec_add (a₁ b₁ a₂ b₂ : ℝ) :
    planarVec a₁ b₁ + planarVec a₂ b₂ = planarVec (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp [planarVec_def]
@[simp] theorem planarVec_sub (a₁ b₁ a₂ b₂ : ℝ) :
    planarVec a₁ b₁ - planarVec a₂ b₂ = planarVec (a₁ - a₂) (b₁ - b₂) := by
  ext i; fin_cases i <;> simp [planarVec_def]
@[simp] theorem planarVec_neg (a b : ℝ) : -planarVec a b = planarVec (-a) (-b) := by
  ext i; fin_cases i <;> simp [planarVec_def]
@[simp] theorem planarVec_smul (c a b : ℝ) : c • planarVec a b = planarVec (c * a) (c * b) := by
  ext i; fin_cases i <;> simp [planarVec_def]
@[simp] theorem planarVec_eq_iff {a₁ b₁ a₂ b₂ : ℝ} :
    planarVec a₁ b₁ = planarVec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v ↦ v.ofLp 0) h, congrArg (fun v ↦ v.ofLp 1) h⟩,
    fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
theorem planarVec_decomp (a b : ℝ) : planarVec a b = a • planarVec 1 0 + b • planarVec 0 1 := by
  simp
theorem norm_planarVec_sq (a b : ℝ) : ‖planarVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
@[simp] theorem norm_planarVec_zero_left (b : ℝ) : ‖planarVec 0 b‖ = |b| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_; rw [norm_planarVec_sq, sq_abs]; ring
theorem dist_planarVec_sq (a₁ b₁ a₂ b₂ : ℝ) :
    dist (planarVec a₁ b₁) (planarVec a₂ b₂) ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [dist_eq_norm, planarVec_sub, norm_planarVec_sq]
theorem dist_planarVec_lt_iff {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} :
    dist (planarVec a₁ b₁) (planarVec a₂ b₂) < dist (planarVec c₁ d₁) (planarVec c₂ d₂) ↔
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 < (c₁ - c₂) ^ 2 + (d₁ - d₂) ^ 2 := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_planarVec_sq, dist_planarVec_sq]
theorem continuous_planarVec {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t ↦ planarVec (f t) (g t) :=
  (funext fun _ ↦ planarVec_decomp _ _ :
    (fun t ↦ planarVec (f t) (g t)) = fun t ↦ f t • planarVec 1 0 + g t • planarVec 0 1) ▸
    (hf.smul continuous_const).add (hg.smul continuous_const)
theorem hasDerivAt_planarVec {f g : ℝ → ℝ} {a' b' t : ℝ}
    (hf : HasDerivAt f a' t) (hg : HasDerivAt g b' t) :
    HasDerivAt (fun s ↦ planarVec (f s) (g s)) (planarVec a' b') t := by
  rw [show (fun s ↦ planarVec (f s) (g s)) = fun s ↦ f s • planarVec 1 0 + g s • planarVec 0 1 by
    ext s i; rw [planarVec_decomp], planarVec_decomp a' b']
  exact (hf.smul_const (planarVec 1 0)).add (hg.smul_const (planarVec 0 1))
/-- Equivariance of `strictClosestNeighbors` under distance-preserving index permutations. -/
theorem strictClosestNeighbors_eq_map_of_dist_eq {ι : Type*} [Fintype ι]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (q : ℕ) (e : ι ≃ ι)
    {x : ι → X} {y : ι → Y} (hdist : ∀ i j, dist (y i) (y j) = dist (x (e i)) (x (e j))) (i : ι) :
    strictClosestNeighbors q y i = (strictClosestNeighbors q x (e i)).map e.symm.toEmbedding := by
  have himg : ∀ j, {k : ι | k ≠ e i ∧ dist (x (e i)) (x k) < dist (x (e i)) (x (e j))} =
      e '' {k : ι | k ≠ i ∧ dist (y i) (y k) < dist (y i) (y j)} := fun j ↦ by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨hke, hd⟩ ↦ ⟨e.symm k, ⟨fun hk ↦ hke (by rw [← e.apply_symm_apply k, hk]),
        by simpa [hdist] using hd⟩, by simp⟩,
      fun ⟨k', ⟨hk', hd⟩, hEq⟩ ↦ hEq ▸ ⟨fun h ↦ hk' (e.injective h), by simpa [hdist] using hd⟩⟩
  ext j; simp only [mem_strictClosestNeighbors, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨hji, hlt⟩ ↦ ⟨e j, ⟨fun hEq ↦ hji (e.injective hEq), ?_⟩, e.symm_apply_apply j⟩, ?_⟩
  · rw [himg j, Set.ncard_image_of_injective _ e.injective]; exact hlt
  · rintro ⟨j', ⟨hj', hlt⟩, rfl⟩
    rw [← e.apply_symm_apply j', himg (e.symm j'),
      Set.ncard_image_of_injective _ e.injective] at hlt
    exact ⟨fun hEq ↦ hj' (by simpa using congrArg e hEq), hlt⟩
/-- Characterization of a unique strictly closest neighbor (`q = 1`). -/
theorem strictClosestNeighbors_one_eq_singleton {ι : Type*} [Fintype ι]
    {X : Type*} [PseudoMetricSpace X] {x : ι → X} {i : ι} (j₀ : ι) (hj₀ : j₀ ≠ i)
    (hlt : ∀ k, k ≠ i → k ≠ j₀ → dist (x i) (x j₀) < dist (x i) (x k)) :
    strictClosestNeighbors 1 x i = {j₀} := by
  classical
  ext u; simp only [mem_strictClosestNeighbors, Finset.mem_singleton]
  refine ⟨fun ⟨hui, hcard⟩ ↦ ?_, fun hu ↦ ?_⟩
  · by_contra hne
    have := Set.ncard_ne_zero_of_mem (a := j₀)
      (s := {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x u)}) ⟨hj₀, hlt u hui hne⟩
      (Set.toFinite _); omega
  · rw [hu]; refine ⟨hj₀, ?_⟩
    rw [show {k : ι | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x j₀)} = ∅ by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hki; exact if hkj : k = j₀ then hkj ▸ le_rfl else (hlt k hki hkj).le, Set.ncard_empty]
    omega
/-- Characterization of a strictly closest neighbor pair (`q = 2`) on `Fin N`. -/
theorem strictClosestNeighbors_two_eq_pair {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    {x : Fin N → X} {i : Fin N} (j₁ j₂ : Fin N) (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (h12 : j₁ ≠ j₂)
    (hlt : ∀ k, k ≠ i → k ≠ j₁ → k ≠ j₂ →
      dist (x i) (x j₁) < dist (x i) (x k) ∧ dist (x i) (x j₂) < dist (x i) (x k)) :
    strictClosestNeighbors 2 x i = {j₁, j₂} := by
  ext u; simp only [mem_strictClosestNeighbors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hui, hcard⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hsub : ({j₁, j₂} : Set (Fin N)) ⊆
        {k : Fin N | k ≠ i ∧ dist (x i) (x k) < dist (x i) (x u)} := fun k hk ↦
      hk.elim (fun h ↦ h ▸ ⟨hj₁, (hlt u hui (hne ∘ Or.inl) (hne ∘ Or.inr)).1⟩)
        fun h ↦ h ▸ ⟨hj₂, (hlt u hui (hne ∘ Or.inl) (hne ∘ Or.inr)).2⟩
    have := (Set.ncard_pair h12).symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _)); omega
  · rintro (hu | hu) <;> rw [hu]
    · refine ⟨hj₁, lt_of_le_of_lt (Set.ncard_le_ncard (t := {j₂}) (fun k ⟨hki, hk⟩ ↦ ?_)
        (Set.toFinite _)) (by simp)⟩
      by_contra hkj₂; exact not_lt_of_gt (hlt k hki (fun h ↦ lt_irrefl _ (h ▸ hk)) hkj₂).1 hk
    · refine ⟨hj₂, lt_of_le_of_lt (Set.ncard_le_ncard (t := {j₁}) (fun k ⟨hki, hk⟩ ↦ ?_)
        (Set.toFinite _)) (by simp)⟩
      by_contra hkj₁; exact not_lt_of_gt (hlt k hki hkj₁ (fun h ↦ lt_irrefl _ (h ▸ hk))).2 hk

private lemma exp_neg_half_jump_gt : 2 * (2 * Real.exp (-1 / 2) - 1) > 1 / 10 := by
  have h1 : (3 : ℝ) / 4 ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  rw [show (-1 / 2 : ℝ) = -1 / 4 + -1 / 4 by ring, Real.exp_add]; nlinarith
private lemma exp_neg_one_jump_gt : 2 * Real.exp (-1) > 1 / 10 := by
  have h1 : (3 : ℝ) / 4 ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h2 : (9 : ℝ) / 16 ≤ Real.exp (-1 / 2) := by
    rw [show (-1 / 2 : ℝ) = -1 / 4 + -1 / 4 by ring, Real.exp_add]; nlinarith
  rw [show (-1 : ℝ) = -1 / 2 + -1 / 2 by ring, Real.exp_add]; nlinarith

/-- Initial planar positions of the five-agent symmetric configuration. -/
def example1InitPos : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 0 | 1 => planarVec 1 0 | 2 => planarVec (11 / 10) 0
  | 3 => planarVec (-1) 0 | 4 => planarVec (-11 / 10) 0
theorem example1InitPos_def : example1InitPos = fun i : Fin 5 ↦ match i with
  | 0 => planarVec 0 0 | 1 => planarVec 1 0 | 2 => planarVec (11 / 10) 0
  | 3 => planarVec (-1) 0 | 4 => planarVec (-11 / 10) 0 := by rfl

/-- Initial planar velocities of the five-agent symmetric configuration. -/
def example1InitVel : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 0 | 1 => planarVec 0 1 | 2 => planarVec 0 1
  | 3 => planarVec 0 (-1) | 4 => planarVec 0 (-1)
theorem example1InitVel_def : example1InitVel = fun i : Fin 5 ↦ match i with
  | 0 => planarVec 0 0 | 1 => planarVec 0 1 | 2 => planarVec 0 1
  | 3 => planarVec 0 (-1) | 4 => planarVec 0 (-1) := by rfl

/-- Literal $q = 2, N = 5$ discrepancy on `(example1InitPos, example1InitVel)`: under
`strictClosestNeighbors 2` (and `cuckerDongNeighbors 2`), agent `1` has $2$-closest neighbor set
`{0, 2}` and nonzero initial force `(0, -1/2)`, while agent `0` has unique set `{1, 3}`. -/
theorem example1_literal_q_two_discrepancy :
    strictClosestNeighbors 2 example1InitPos 1 = {0, 2} ∧
      cuckerDongNeighbors 2 example1InitPos 1 = {0, 2} ∧
      sharpQClosestForce (strictClosestNeighbors 2) 2
        example1InitPos example1InitVel 1 = planarVec 0 (-1 / 2) ∧
      planarVec 0 (-1 / 2) ≠ 0 ∧
      strictClosestNeighbors 2 example1InitPos 0 = {1, 3} ∧
      cuckerDongNeighbors 2 example1InitPos 0 = {1, 3} ∧
      sharpQClosestForce (strictClosestNeighbors 2) 2 example1InitPos example1InitVel 0 = 0 := by
  have hN1 : strictClosestNeighbors 2 example1InitPos 1 = {0, 2} :=
    strictClosestNeighbors_two_eq_pair 0 2 (by decide) (by decide) (by decide) fun k _ _ _ ↦ by
      fin_cases k <;> first | contradiction |
        (simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num)
  have hN0 : strictClosestNeighbors 2 example1InitPos 0 = {1, 3} :=
    strictClosestNeighbors_two_eq_pair 1 3 (by decide) (by decide) (by decide) fun k _ _ _ ↦ by
      fin_cases k <;> first | contradiction |
        (simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num)
  refine ⟨hN1, (cuckerDongNeighbors_eq_strictClosestNeighbors_of_card_le (by omega)
      (by rw [hN1]; decide)).trans hN1, ?_,
    fun h ↦ by rw [← planarVec_zero, planarVec_eq_iff] at h; norm_num at h,
    hN0, (cuckerDongNeighbors_eq_strictClosestNeighbors_of_card_le (by omega)
      (by rw [hN0]; decide)).trans hN0, ?_⟩
  · rw [sharpQClosestForce_def, hN1, Finset.sum_pair (by decide)]
    simp [example1InitVel_def]; norm_num
  · rw [sharpQClosestForce_def, hN0, Finset.sum_pair (by decide)]; simp [example1InitVel_def]

/-- Parametric five-agent planar position trajectory with rate `r` and perturbation `(δx, δy)`. -/
def example1BranchPos (r σ_s δx δy t : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec δx (δy + σ_s * (t - r⁻¹ * (1 - Real.exp (-r * t))))
  | 1 => planarVec 1 t | 2 => planarVec (11 / 10) t
  | 3 => planarVec (-1) (-t) | 4 => planarVec (-11 / 10) (-t)

theorem example1BranchPos_def (r σ_s δx δy t : ℝ) :
    example1BranchPos r σ_s δx δy t = fun i : Fin 5 ↦ match i with
      | 0 => planarVec δx (δy + σ_s * (t - r⁻¹ * (1 - Real.exp (-r * t))))
      | 1 => planarVec 1 t | 2 => planarVec (11 / 10) t
      | 3 => planarVec (-1) (-t) | 4 => planarVec (-11 / 10) (-t) := by rfl
/-- Parametric five-agent planar velocity trajectory with rate `r` and branch sign `σ_s`. -/
def example1BranchVel (r σ_s t : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 (σ_s * (1 - Real.exp (-r * t)))
  | 1 => planarVec 0 1 | 2 => planarVec 0 1 | 3 => planarVec 0 (-1) | 4 => planarVec 0 (-1)
private def fiveTarget (j₀ : Fin 5) : Fin 5 → Finset (Fin 5)
  | 0 => {j₀} | 1 => {2} | 2 => {1} | 3 => {4} | 4 => {3}
private def swap5 : Fin 5 ≃ Fin 5 :=
  let f : Fin 5 → Fin 5 := ![0, 3, 4, 1, 2]
  ⟨f, f, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma disp_nonneg_of_rate_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ t - r⁻¹ * (1 - Real.exp (-r * t)) := by
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (-r * t)] : 1 - Real.exp (-r * t) ≤ r * t)
    (inv_nonneg.mpr hr.le)
  linarith [show r⁻¹ * (r * t) = t by field_simp [hr.ne']]
private lemma disp_pos_of_rate_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    0 < t - r⁻¹ * (1 - Real.exp (-r * t)) := by
  have hexp := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hr.ne') ht.ne')
  have hmul := mul_lt_mul_of_pos_left
    (by linarith : 1 - Real.exp (-r * t) < r * t) (inv_pos.mpr hr)
  linarith [show r⁻¹ * (r * t) = t by field_simp [hr.ne']]
private lemma hasDerivAt_branch_vel (r σ_s t : ℝ) :
    HasDerivAt (fun τ ↦ σ_s * (1 - Real.exp (-r * τ))) (σ_s * r * Real.exp (-r * t)) t := by
  have h0 : HasDerivAt (fun τ ↦ -r * τ) (-r) t := by
    convert (hasDerivAt_id' t).const_mul (-r) using 1; ring
  convert ((by convert (hasDerivAt_const t (1 : ℝ)).fun_sub h0.exp using 1; ring :
    HasDerivAt (fun τ ↦ 1 - Real.exp (-r * τ)) (r * Real.exp (-r * t)) t).const_mul σ_s) using 1
  ring
private lemma hasDerivAt_branch_pos {r : ℝ} (hr : r ≠ 0) (σ_s δy t : ℝ) :
    HasDerivAt (fun τ ↦ δy + σ_s * (τ - r⁻¹ * (1 - Real.exp (-r * τ))))
      (σ_s * (1 - Real.exp (-r * t))) t := by
  have hv : HasDerivAt (fun τ ↦ r⁻¹ * (1 - Real.exp (-r * τ))) (Real.exp (-r * t)) t := by
    convert (hasDerivAt_branch_vel r 1 t).const_mul r⁻¹ using 1; · ext τ; ring
    · field_simp [hr]
  convert (hasDerivAt_const t δy).fun_add (((hasDerivAt_id' t).fun_sub hv).const_mul σ_s) using 1
  ring

private lemma strictClosestNeighbors_one_branch_pos (r δx δy t : ℝ) (hr : 0 < r)
    (hδx : |δx| < 1 / 2) (hbias : 0 < δx + t * (δy + (t - r⁻¹ * (1 - Real.exp (-r * t)))))
    (i : Fin 5) :
    strictClosestNeighbors 1 (example1BranchPos r 1 δx δy t) i = fiveTarget 1 i := by
  set d := t - r⁻¹ * (1 - Real.exp (-r * t))
  have hdisp : 0 ≤ d := disp_nonneg_of_rate_pos hr t; obtain ⟨hδx_lo, hδx_hi⟩ := abs_lt.mp hδx
  have := sq_nonneg (t - (δy + 1 * d)); have := sq_nonneg (-t - (δy + 1 * d)); have := sq_nonneg t
  fin_cases i <;> dsimp only [fiveTarget] <;>
    (refine strictClosestNeighbors_one_eq_singleton _ (by decide) fun k _ _ ↦ ?_;
     fin_cases k <;> first | contradiction |
       (simp only [example1BranchPos, dist_planarVec_lt_iff]; nlinarith))
private lemma strictClosestNeighbors_one_branch_neg (r δx δy t : ℝ) (hr : 0 < r)
    (hδx : |δx| < 1 / 2) (hbias : δx + t * (δy - (t - r⁻¹ * (1 - Real.exp (-r * t)))) < 0)
    (i : Fin 5) :
    strictClosestNeighbors 1 (example1BranchPos r (-1) δx δy t) i = fiveTarget 3 i := by
  have hneg : ∀ j, example1BranchPos r (-1) δx δy t j =
      -example1BranchPos r 1 (-δx) (-δy) t (swap5 j) := fun j ↦ by
    fin_cases j <;> simp [example1BranchPos, swap5] <;> ring
  rw [strictClosestNeighbors_eq_map_of_dist_eq 1 swap5
      (fun a b ↦ by rw [hneg a, hneg b, dist_neg_neg]) i,
    strictClosestNeighbors_one_branch_pos r (-δx) (-δy) t hr (by simpa using hδx)
      (by linarith [show -δx + t * (-δy + (t - r⁻¹ * (1 - Real.exp (-r * t)))) =
        -(δx + t * (δy - (t - r⁻¹ * (1 - Real.exp (-r * t))))) by ring]) (swap5 i)]
  fin_cases i <;> decide

private lemma mk_example1_branch_solution
    (neighbors : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Finset (Fin 5))
    (q : ℕ) (r : ℝ) (hr_pos : r ≠ 0) (hr : (q : ℝ)⁻¹ = r) (σ_s δx δy : ℝ) (s : Set ℝ)
    (j₀ : Fin 5) (hj₀ : ∀ t, example1BranchVel r σ_s t j₀ = planarVec 0 σ_s)
    (hN : ∀ t ∈ s, ∀ i, neighbors (example1BranchPos r σ_s δx δy t) i = fiveTarget j₀ i) :
    IsSharpQClosestSolution neighbors q s
      (example1BranchPos r σ_s δx δy) (example1BranchVel r σ_s) := by
  refine ⟨(continuous_pi fun i ↦ by
      fin_cases i <;> exact continuous_planarVec continuous_const (by fun_prop)).continuousOn,
    (continuous_pi fun i ↦ by
      fin_cases i; · exact continuous_planarVec continuous_const (by fun_prop)
      all_goals exact continuous_const).continuousOn, fun t _ i ↦ ?_, fun t ht i ↦ ?_⟩
  · fin_cases i
    · exact (hasDerivAt_planarVec (hasDerivAt_const t δx)
        (hasDerivAt_branch_pos hr_pos σ_s δy t)).hasDerivWithinAt
    · exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hasDerivAt_id' t)).hasDerivWithinAt
    · exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hasDerivAt_id' t)).hasDerivWithinAt
    all_goals
      exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hasDerivAt_id' t).neg).hasDerivWithinAt
  · rw [sharpQClosestForce_def, hN t ht i]; fin_cases i <;> dsimp only [fiveTarget]
    · rw [Finset.sum_singleton, hj₀ t, hr,
        show example1BranchVel r σ_s t ⟨0, by omega⟩ =
          planarVec 0 (σ_s * (1 - Real.exp (-r * t))) from rfl,
        show (fun τ ↦ example1BranchVel r σ_s τ ⟨0, by omega⟩) =
          (fun τ ↦ planarVec 0 (σ_s * (1 - Real.exp (-r * τ)))) from rfl]
      convert (hasDerivAt_planarVec (hasDerivAt_const t 0)
        (hasDerivAt_branch_vel r σ_s t)).hasDerivWithinAt using 1
      rw [planarVec_sub, neg_smul, planarVec_smul, planarVec_neg, planarVec_eq_iff]
      exact ⟨by ring, by ring⟩
    all_goals
      rw [Finset.sum_singleton]; dsimp only [example1BranchVel]; rw [sub_self, smul_zero]
      exact (hasDerivAt_const t (planarVec _ _)).hasDerivWithinAt
private lemma example1Branch_init (r σ_s : ℝ) :
    example1BranchPos r σ_s 0 0 0 = example1InitPos ∧
      example1BranchVel r σ_s 0 = example1InitVel :=
  ⟨by ext i k; fin_cases i <;> fin_cases k <;> simp [example1BranchPos, example1InitPos_def],
   by ext i k; fin_cases i <;> fin_cases k <;> simp [example1BranchVel, example1InitVel_def]⟩

/-- Reconciliation 1 (self-counted $q = 2, N = 5$): under `literalSelfCountedNeighbors 2` with
prefactor `1 / 2`, both closed-form trajectories `v_0(t) = ±(1 - exp(-t/2))`,
`x_0(t) = ±(t - 2(1 - exp(-t/2)))` start at `(example1InitPos, example1InitVel)`, solve the sharp
ODE tie-free on `(0, ∞)`, and diverge at `t = 1` by `2 * (2 * Real.exp (-1 / 2) - 1) > 1 / 10`. -/
theorem example1_self_counted_q_two_nonuniqueness_and_instability :
    let x₁ := example1BranchPos (1 / 2) 1 0 0; let v₁ := example1BranchVel (1 / 2) 1
    let x₂ := example1BranchPos (1 / 2) (-1) 0 0; let v₂ := example1BranchVel (1 / 2) (-1)
    x₁ 0 = example1InitPos ∧ v₁ 0 = example1InitVel ∧
      x₂ 0 = example1InitPos ∧ v₂ 0 = example1InitVel ∧
      IsSharpQClosestSolution (literalSelfCountedNeighbors 2) 2 (Set.Ioi 0) x₁ v₁ ∧
      IsSharpQClosestSolution (literalSelfCountedNeighbors 2) 2 (Set.Ioi 0) x₂ v₂ ∧
      (∀ t > 0, ∀ i : Fin 5, (literalSelfCountedNeighbors 2 (x₁ t) i).card = 1 ∧
        (literalSelfCountedNeighbors 2 (x₂ t) i).card = 1) ∧
      ‖x₁ 1 0 - x₂ 1 0‖ = 2 * (2 * Real.exp (-1 / 2) - 1) ∧
      1 / 10 < ‖x₁ 1 0 - x₂ 1 0‖ := by
  intro x₁ v₁ x₂ v₂
  have hsep : ∀ σ_s t, ∀ i j : Fin 5, j ≠ i →
      example1BranchPos (1 / 2) σ_s 0 0 t j ≠ example1BranchPos (1 / 2) σ_s 0 0 t i := by
    intro σ_s t i j _ hEq; have h0 := congrArg (fun u ↦ u.ofLp 0) hEq
    fin_cases i <;> fin_cases j <;> dsimp only [example1BranchPos] at h0 <;>
      first | contradiction | (simp only [planarVec_ofLp_zero] at h0; norm_num at h0)
  have hN1 : ∀ t > 0, ∀ i, literalSelfCountedNeighbors 2 (x₁ t) i = fiveTarget 1 i := fun t ht i ↦
    by have := disp_pos_of_rate_pos (by norm_num : (0 : ℝ) < 1 / 2) ht
       rw [literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred 2 (hsep 1 t i)]
       exact strictClosestNeighbors_one_branch_pos (1 / 2) 0 0 t (by norm_num) (by norm_num)
         (by nlinarith) i
  have hN2 : ∀ t > 0, ∀ i, literalSelfCountedNeighbors 2 (x₂ t) i = fiveTarget 3 i := fun t ht i ↦
    by have := disp_pos_of_rate_pos (by norm_num : (0 : ℝ) < 1 / 2) ht
       rw [literalSelfCountedNeighbors_eq_strictClosestNeighbors_pred 2 (hsep (-1) t i)]
       exact strictClosestNeighbors_one_branch_neg (1 / 2) 0 0 t (by norm_num) (by norm_num)
         (by nlinarith) i
  have hjump : ‖x₁ 1 0 - x₂ 1 0‖ = 2 * (2 * Real.exp (-1 / 2) - 1) := by
    simp only [x₁, x₂, example1BranchPos, show (-(1 / 2 : ℝ) * 1) = -1 / 2 by ring,
      planarVec_sub, sub_self, norm_planarVec_zero_left]
    rw [show (0 + 1 * (1 - (1 / 2 : ℝ)⁻¹ * (1 - Real.exp (-1 / 2)))) -
        (0 + -1 * (1 - (1 / 2 : ℝ)⁻¹ * (1 - Real.exp (-1 / 2)))) =
        2 * (2 * Real.exp (-1 / 2) - 1) by ring, abs_of_pos (by linarith [exp_neg_half_jump_gt])]
  exact ⟨(example1Branch_init _ _).1, (example1Branch_init _ _).2, (example1Branch_init _ _).1,
    (example1Branch_init _ _).2, mk_example1_branch_solution _ 2 (1 / 2) (by norm_num)
      (by norm_num) 1 0 0 (Set.Ioi 0) 1 (fun _ ↦ rfl) (fun t ht ↦ hN1 t (Set.mem_Ioi.mp ht)),
    mk_example1_branch_solution _ 2 (1 / 2) (by norm_num) (by norm_num) (-1) 0 0 (Set.Ioi 0) 3
      (fun _ ↦ rfl) (fun t ht ↦ hN2 t (Set.mem_Ioi.mp ht)),
    fun t ht i ↦ by rw [hN1 t ht i, hN2 t ht i]; fin_cases i <;> decide,
    hjump, hjump ▸ exp_neg_half_jump_gt⟩

private lemma cuckerDong_one_init (j : Fin 5) :
    cuckerDongNeighbors 1 example1InitPos j = fiveTarget 1 j := by
  by_cases hj : j = 0
  · subst hj; dsimp only [fiveTarget]
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_)
      (by rw [card_cuckerDongNeighbors_eq _ _ (by omega)]; decide)
    rw [Finset.mem_singleton]; by_contra hu1; have hu' := mem_cuckerDongNeighbors.mp hu
    have h1 : (1 : Fin 5) ∈ {k : Fin 5 | k ≠ 0 ∧ (dist (example1InitPos 0) (example1InitPos k) <
          dist (example1InitPos 0) (example1InitPos u) ∨ dist (example1InitPos 0)
          (example1InitPos k) = dist (example1InitPos 0) (example1InitPos u) ∧ k < u)} := by
      refine ⟨by decide, ?_⟩; fin_cases u
      · exact absurd rfl hu'.1
      · exact absurd rfl hu1
      · left; simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num
      · right; refine ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_, by decide⟩
        simp only [example1InitPos_def, dist_planarVec_sq]; norm_num
      · left; simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num
    have := Set.ncard_ne_zero_of_mem h1 (Set.toFinite _); omega
  · have hs : strictClosestNeighbors 1 example1InitPos j = fiveTarget 1 j := by
      fin_cases j <;> first | exact absurd rfl hj |
        (dsimp only [fiveTarget]; refine strictClosestNeighbors_one_eq_singleton _ (by decide)
          fun k _ _ ↦ ?_; fin_cases k <;> first | contradiction |
            (simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num))
    exact (cuckerDongNeighbors_eq_strictClosestNeighbors_of_card_le (by omega)
      (by rw [hs]; fin_cases j <;> decide)).trans hs
private lemma tendsto_vertical_branch_jump {fPos fNeg : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hfP : fPos = fun ε ↦ planarVec 0 (ε + 1 * (1 - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * 1)))))
    (hfN : fNeg = fun ε ↦ planarVec 0 (ε + -1 * (1 - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * 1))))) :
    Tendsto fPos (nhdsWithin 0 (Set.Ioi 0)) (nhds (planarVec 0 (Real.exp (-1)))) ∧
      Tendsto fNeg (nhdsWithin 0 (Set.Iio 0)) (nhds (planarVec 0 (-Real.exp (-1)))) ∧
      ‖planarVec 0 (Real.exp (-1)) - planarVec 0 (-Real.exp (-1))‖ = 2 * Real.exp (-1) := by
  subst hfP; subst hfN; refine ⟨(show planarVec 0 (0 + 1 * (1 - (1 : ℝ)⁻¹ *
      (1 - Real.exp (-1 * 1)))) = planarVec 0 (Real.exp (-1)) by simp) ▸
      (continuous_planarVec continuous_const (by fun_prop : Continuous fun ε : ℝ ↦
        ε + 1 * (1 - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * 1))))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,
    (show planarVec 0 (0 + -1 * (1 - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * 1)))) =
      planarVec 0 (-Real.exp (-1)) by simp) ▸
      (continuous_planarVec continuous_const (by fun_prop : Continuous fun ε : ℝ ↦
        ε + -1 * (1 - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * 1))))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,
    by rw [planarVec_sub, sub_self, norm_planarVec_zero_left,
         show Real.exp (-1) - -Real.exp (-1) = 2 * Real.exp (-1) by ring,
         abs_of_pos (by positivity)]⟩

/-- Reconciliation 2 ($q = 1, N = 5$ on verbatim initial configuration): under standard
self-excluded `strictClosestNeighbors 1`, two distinct trajectories start at
`(example1InitPos, example1InitVel)` and solve the tie-free ODE on `(0, ∞)` (and `xPos 0 0` solves
the Cucker–Dong ODE on `[0, ∞)`), while both vertical perturbations `x_0(0) = (0, ε)` (`ε ≠ 0`,
tie-free on `(0, ∞)`) and horizontal perturbations `x_0(0) = (ε, 0)` (`0 < |ε| < 1/2`, tie-free on
`[0, ∞)`) exhibit a `t = 1` limit jump of `2 * Real.exp (-1) > 1 / 10`. -/
theorem example1_repaired_q_one_nonuniqueness_and_instability :
    let xPos := fun δx δy ↦ example1BranchPos 1 1 δx δy; let vPos := example1BranchVel 1 1
    let xNeg := fun δx δy ↦ example1BranchPos 1 (-1) δx δy; let vNeg := example1BranchVel 1 (-1)
    xPos 0 0 0 = example1InitPos ∧ vPos 0 = example1InitVel ∧
      xNeg 0 0 0 = example1InitPos ∧ vNeg 0 = example1InitVel ∧
      IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) (xPos 0 0) vPos ∧
      IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) (xNeg 0 0) vNeg ∧
      IsSharpQClosestSolution (cuckerDongNeighbors 1) 1 (Set.Ici 0) (xPos 0 0) vPos ∧
      (∀ ε > 0,
        IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) (xPos 0 ε) vPos) ∧
      (∀ ε < 0,
        IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) (xNeg 0 ε) vNeg) ∧
      (∀ ε, 0 < ε → ε < 1 / 2 →
        IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ici 0) (xPos ε 0) vPos ∧
        IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ici 0) (xNeg (-ε) 0) vNeg) ∧
      Tendsto (fun ε : ℝ ↦ xPos 0 ε 1 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (planarVec 0 (Real.exp (-1)))) ∧
      Tendsto (fun ε : ℝ ↦ xNeg 0 ε 1 0) (nhdsWithin 0 (Set.Iio 0))
        (nhds (planarVec 0 (-Real.exp (-1)))) ∧
      ‖planarVec 0 (Real.exp (-1)) - planarVec 0 (-Real.exp (-1))‖ = 2 * Real.exp (-1) ∧
      1 / 10 < ‖planarVec 0 (Real.exp (-1)) - planarVec 0 (-Real.exp (-1))‖ := by
  intro xPos vPos xNeg vNeg
  have hSolPosV : ∀ ε ≥ (0 : ℝ),
      IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) (xPos 0 ε) vPos :=
    fun ε _ ↦ mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) 1 0 ε (Set.Ioi 0) 1
      (fun _ ↦ rfl) fun t ht ↦ strictClosestNeighbors_one_branch_pos 1 0 ε t zero_lt_one
        (by norm_num)
        (by have := Set.mem_Ioi.mp ht; have := disp_pos_of_rate_pos zero_lt_one this; nlinarith)
  have hSolNegV : ∀ ε ≤ (0 : ℝ),
      IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) (xNeg 0 ε) vNeg :=
    fun ε _ ↦ mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) (-1) 0 ε (Set.Ioi 0) 3
      (fun _ ↦ rfl) fun t ht ↦ strictClosestNeighbors_one_branch_neg 1 0 ε t zero_lt_one
        (by norm_num)
        (by have := Set.mem_Ioi.mp ht; have := disp_pos_of_rate_pos zero_lt_one this; nlinarith)
  have hSolCD : IsSharpQClosestSolution (cuckerDongNeighbors 1) 1 (Set.Ici 0) (xPos 0 0) vPos :=
    mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) 1 0 0 (Set.Ici 0) 1 (fun _ ↦ rfl)
      fun t ht j ↦ (eq_or_lt_of_le (Set.mem_Ici.mp ht)).elim
        (fun h0 ↦ by subst h0; simpa [(example1Branch_init 1 1).1] using cuckerDong_one_init j)
        fun hpos ↦ by
          have := disp_pos_of_rate_pos zero_lt_one hpos
          have hs := strictClosestNeighbors_one_branch_pos 1 0 0 t zero_lt_one (by norm_num)
            (by nlinarith) j
          exact (cuckerDongNeighbors_eq_strictClosestNeighbors_of_card_le (by omega)
            (by rw [hs]; fin_cases j <;> decide)).trans hs
  obtain ⟨hLP, hLN, hN⟩ := tendsto_vertical_branch_jump (fPos := fun ε ↦ xPos 0 ε 1 0)
    (fNeg := fun ε ↦ xNeg 0 ε 1 0) rfl rfl
  exact ⟨(example1Branch_init 1 1).1, (example1Branch_init 1 1).2, (example1Branch_init 1 (-1)).1,
    (example1Branch_init 1 (-1)).2, hSolPosV 0 le_rfl, hSolNegV 0 le_rfl, hSolCD,
    fun ε hε ↦ hSolPosV ε hε.le, fun ε hε ↦ hSolNegV ε hε.le, fun ε hε_pos hε_lt ↦
      ⟨mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) 1 ε 0 (Set.Ici 0) 1
        (fun _ ↦ rfl) fun t ht ↦ strictClosestNeighbors_one_branch_pos 1 ε 0 t zero_lt_one
          (by rw [abs_of_pos hε_pos]; exact hε_lt)
          (by have := Set.mem_Ici.mp ht; have := disp_nonneg_of_rate_pos zero_lt_one t
              nlinarith),
      mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) (-1) (-ε) 0 (Set.Ici 0) 3
        (fun _ ↦ rfl) fun t ht ↦ strictClosestNeighbors_one_branch_neg 1 (-ε) 0 t zero_lt_one
          (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_lt)
          (by have := Set.mem_Ici.mp ht; have := disp_nonneg_of_rate_pos zero_lt_one t
              nlinarith)⟩,
    hLP, hLN, hN, hN ▸ exp_neg_one_jump_gt⟩

/-- Initial planar positions of the seven-agent $q = 2$ configuration with `x_0(0) = (0, ε)` and
symmetric three-agent clusters `{(±8/17, 15/17), (0, 18/17)}` and
`{(±8/17, -15/17), (0, -18/17)}`. -/
def example1SevenInitPos (ε : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 ε | 1 => planarVec (8 / 17) (15 / 17) | 2 => planarVec (-8 / 17) (15 / 17)
  | 3 => planarVec 0 (18 / 17) | 4 => planarVec (8 / 17) (-15 / 17)
  | 5 => planarVec (-8 / 17) (-15 / 17) | 6 => planarVec 0 (-18 / 17)
/-- Initial planar velocities of the seven-agent $q = 2$ configuration. -/
def example1SevenInitVel : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 0 | 1 => planarVec 0 1 | 2 => planarVec 0 1 | 3 => planarVec 0 1
  | 4 => planarVec 0 (-1) | 5 => planarVec 0 (-1) | 6 => planarVec 0 (-1)
/-- Parametric seven-agent planar position trajectory for $q = 2$. -/
def example1SevenBranchPos (σ_s ε t : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 (ε + σ_s * (t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t))))
  | 1 => planarVec (8 / 17) (15 / 17 + t) | 2 => planarVec (-8 / 17) (15 / 17 + t)
  | 3 => planarVec 0 (18 / 17 + t) | 4 => planarVec (8 / 17) (-15 / 17 - t)
  | 5 => planarVec (-8 / 17) (-15 / 17 - t) | 6 => planarVec 0 (-18 / 17 - t)
/-- Parametric seven-agent planar velocity trajectory for $q = 2$. -/
def example1SevenBranchVel (σ_s t : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 (σ_s * (1 - Real.exp (-1 * t)))
  | 1 => planarVec 0 1 | 2 => planarVec 0 1 | 3 => planarVec 0 1
  | 4 => planarVec 0 (-1) | 5 => planarVec 0 (-1) | 6 => planarVec 0 (-1)
private def sevenTarget (j₁ j₂ : Fin 7) : Fin 7 → Finset (Fin 7)
  | 0 => {j₁, j₂} | 1 => {2, 3} | 2 => {1, 3} | 3 => {1, 2}
  | 4 => {5, 6} | 5 => {4, 6} | 6 => {4, 5}
private def swap7 : Fin 7 ≃ Fin 7 :=
  let f : Fin 7 → Fin 7 := ![0, 4, 5, 6, 1, 2, 3]
  ⟨f, f, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
private def sevenPos (y₀ t : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 y₀
  | 1 => planarVec (8 / 17) (15 / 17 + t) | 2 => planarVec (-8 / 17) (15 / 17 + t)
  | 3 => planarVec 0 (18 / 17 + t) | 4 => planarVec (8 / 17) (-15 / 17 - t)
  | 5 => planarVec (-8 / 17) (-15 / 17 - t) | 6 => planarVec 0 (-18 / 17 - t)

private lemma seven_neighbors_pos_aux {y₀ t : ℝ} (ht : 0 ≤ t) (hy_pos : 0 < y₀)
    (hy_hi : y₀ < t + 1 / 17) (i : Fin 7) :
    strictClosestNeighbors 2 (sevenPos y₀ t) i = sevenTarget 1 2 i := by
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → a < b → a ^ 2 < b ^ 2 := fun ha hab ↦ by nlinarith
  have hside : ∀ {a b : ℝ}, 14 / 17 < |b| → (a = 8 / 17 ∨ a = -8 / 17) →
      (16 / 17 : ℝ) ^ 2 < a ^ 2 + b ^ 2 := fun {a b} hb ha ↦ by
    have h1 := hsq (by norm_num : (0 : ℝ) ≤ 14 / 17) hb
    rw [sq_abs] at h1; rcases ha with rfl | rfl <;> linarith
  have hgap : ∀ {a b : ℝ}, 16 / 17 < |b| → (16 / 17 : ℝ) ^ 2 < a ^ 2 + b ^ 2 := fun {a b} hb ↦ by
    have h1 := hsq (by norm_num : (0 : ℝ) ≤ 16 / 17) hb; rw [sq_abs] at h1; linarith [sq_nonneg a]
  have hin_top : ∀ a ∈ ({1, 2, 3} : Finset (Fin 7)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 7)),
      dist (sevenPos y₀ t a) (sevenPos y₀ t b) ^ 2 ≤ (16 / 17 : ℝ) ^ 2 := fun a ha b hb ↦ by
    fin_cases a <;> simp at ha
    all_goals
      fin_cases b <;> simp at hb
      all_goals
        simp only [sevenPos, dist_planarVec_sq]
        norm_num
  have hin_bot : ∀ a ∈ ({4, 5, 6} : Finset (Fin 7)), ∀ b ∈ ({4, 5, 6} : Finset (Fin 7)),
      dist (sevenPos y₀ t a) (sevenPos y₀ t b) ^ 2 ≤ (16 / 17 : ℝ) ^ 2 := fun a ha b hb ↦ by
    fin_cases a <;> simp at ha
    all_goals
      fin_cases b <;> simp at hb
      all_goals
        simp only [sevenPos, dist_planarVec_sq]
        norm_num
  have hcl : ∀ (a b c : Fin 7), a ≠ b → a ≠ c → b ≠ c →
      dist (sevenPos y₀ t a) (sevenPos y₀ t b) ^ 2 ≤ (16 / 17 : ℝ) ^ 2 →
      dist (sevenPos y₀ t a) (sevenPos y₀ t c) ^ 2 ≤ (16 / 17 : ℝ) ^ 2 →
      (∀ k, k ≠ a → k ≠ b → k ≠ c →
        (16 / 17 : ℝ) ^ 2 < dist (sevenPos y₀ t a) (sevenPos y₀ t k) ^ 2) →
      strictClosestNeighbors 2 (sevenPos y₀ t) a = {b, c} :=
    fun a b c hab hac hbc hb_in hc_in hout ↦
      strictClosestNeighbors_two_eq_pair b c hab.symm hac.symm hbc fun k hka hkb hkc ↦
        ⟨(sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hb_in.trans_lt (hout k hka hkb hkc)),
         (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hc_in.trans_lt (hout k hka hkb hkc))⟩
  have htop_out : ∀ {x_a y_a : ℝ} {k : Fin 7},
      (x_a = 8 / 17 ∨ x_a = -8 / 17 ∨ (x_a = 0 ∧ 18 / 17 + t ≤ y_a)) → 15 / 17 + t ≤ y_a →
      k ≠ 1 → k ≠ 2 → k ≠ 3 →
      (16 / 17 : ℝ) ^ 2 < dist (planarVec x_a y_a) (sevenPos y₀ t k) ^ 2 := by
    intro x_a y_a k hx hy hk1 hk2 hk3
    fin_cases k <;> first | contradiction | (simp only [sevenPos, dist_planarVec_sq])
    · rcases hx with rfl | rfl | ⟨rfl, _⟩
      · exact hside (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl (by ring))
      · exact hside (by rw [abs_of_pos (by linarith)]; linarith) (Or.inr (by ring))
      · exact hgap (by rw [abs_of_pos (by linarith)]; linarith)
    all_goals exact hgap (by rw [abs_of_pos (by linarith)]; linarith)
  have hbot_out : ∀ {x_a y_a : ℝ} {k : Fin 7},
      (x_a = 8 / 17 ∨ x_a = -8 / 17 ∨ (x_a = 0 ∧ y_a ≤ -18 / 17 - t)) → y_a ≤ -15 / 17 - t →
      k ≠ 4 → k ≠ 5 → k ≠ 6 →
      (16 / 17 : ℝ) ^ 2 < dist (planarVec x_a y_a) (sevenPos y₀ t k) ^ 2 := by
    intro x_a y_a k hx hy hk4 hk5 hk6
    fin_cases k <;> first | contradiction | (simp only [sevenPos, dist_planarVec_sq])
    · rcases hx with rfl | rfl | ⟨rfl, _⟩
      · exact hside (by rw [abs_of_neg (by linarith)]; linarith) (Or.inl (by ring))
      · exact hside (by rw [abs_of_neg (by linarith)]; linarith) (Or.inr (by ring))
      · exact hgap (by rw [abs_of_neg (by linarith)]; linarith)
    all_goals exact hgap (by rw [abs_of_neg (by linarith)]; linarith)
  fin_cases i
  · have h13 : (0 - 8 / 17 : ℝ) ^ 2 + (y₀ - (15 / 17 + t)) ^ 2 <
        (0 - 0) ^ 2 + (y₀ - (18 / 17 + t)) ^ 2 := by nlinarith
    have h14 : (0 - 8 / 17 : ℝ) ^ 2 + (y₀ - (15 / 17 + t)) ^ 2 <
        (0 - 8 / 17) ^ 2 + (y₀ - (-15 / 17 - t)) ^ 2 := by nlinarith
    have h16 : (0 - 8 / 17 : ℝ) ^ 2 + (y₀ - (15 / 17 + t)) ^ 2 <
        (0 - 0) ^ 2 + (y₀ - (-18 / 17 - t)) ^ 2 := by
      have ha : (y₀ - (15 / 17 + t)) ^ 2 < (15 / 17 + t) ^ 2 := by nlinarith
      have hb : (8 / 17 : ℝ) ^ 2 + (15 / 17 + t) ^ 2 < (y₀ - (-18 / 17 - t)) ^ 2 := by nlinarith
      linarith
    refine strictClosestNeighbors_two_eq_pair 1 2 (by decide) (by decide) (by decide)
      fun k _ _ _ ↦ ?_
    fin_cases k <;> first | contradiction | (simp only [sevenPos, dist_planarVec_lt_iff])
    · exact ⟨h13, by linarith [h13]⟩
    · exact ⟨h14, by linarith [h14]⟩
    · exact ⟨by linarith [h14], by linarith [h14]⟩
    · exact ⟨h16, by linarith [h16]⟩
  · exact hcl 1 2 3 (by decide) (by decide) (by decide) (hin_top 1 (by decide) 2 (by decide))
      (hin_top 1 (by decide) 3 (by decide)) (fun k h1 h2 h3 ↦ htop_out (Or.inl rfl) le_rfl h1 h2 h3)
  · exact hcl 2 1 3 (by decide) (by decide) (by decide) (hin_top 2 (by decide) 1 (by decide))
      (hin_top 2 (by decide) 3 (by decide))
      (fun k h2 h1 h3 ↦ htop_out (Or.inr (Or.inl rfl)) le_rfl h1 h2 h3)
  · exact hcl 3 1 2 (by decide) (by decide) (by decide) (hin_top 3 (by decide) 1 (by decide))
      (hin_top 3 (by decide) 2 (by decide))
      (fun k h3 h1 h2 ↦ htop_out (Or.inr (Or.inr ⟨rfl, le_rfl⟩)) (by linarith) h1 h2 h3)
  · exact hcl 4 5 6 (by decide) (by decide) (by decide) (hin_bot 4 (by decide) 5 (by decide))
      (hin_bot 4 (by decide) 6 (by decide)) (fun k h4 h5 h6 ↦ hbot_out (Or.inl rfl) le_rfl h4 h5 h6)
  · exact hcl 5 4 6 (by decide) (by decide) (by decide) (hin_bot 5 (by decide) 4 (by decide))
      (hin_bot 5 (by decide) 6 (by decide))
      (fun k h5 h4 h6 ↦ hbot_out (Or.inr (Or.inl rfl)) le_rfl h4 h5 h6)
  · exact hcl 6 4 5 (by decide) (by decide) (by decide) (hin_bot 6 (by decide) 4 (by decide))
      (hin_bot 6 (by decide) 5 (by decide))
      (fun k h6 h4 h5 ↦ hbot_out (Or.inr (Or.inr ⟨rfl, le_rfl⟩)) (by linarith) h4 h5 h6)
private lemma seven_neighbors_pos {ε t : ℝ} (ht : 0 ≤ t) (hε_hi : ε < 1 / 17)
    (hbias : 0 < ε + (t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t)))) (i : Fin 7) :
    strictClosestNeighbors 2 (example1SevenBranchPos 1 ε t) i = sevenTarget 1 2 i := by
  have hexp_le : Real.exp (-1 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [show example1SevenBranchPos 1 ε t =
      sevenPos (ε + 1 * (t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t)))) t by
    ext j k; fin_cases j <;> fin_cases k <;> rfl]
  exact seven_neighbors_pos_aux ht (by linarith) (by linarith) i
private lemma seven_neighbors_neg {ε t : ℝ} (ht : 0 ≤ t) (hε_lo : -1 / 17 < ε)
    (hbias : ε - (t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t))) < 0) (i : Fin 7) :
    strictClosestNeighbors 2 (example1SevenBranchPos (-1) ε t) i = sevenTarget 4 5 i := by
  have hflip : ∀ j, example1SevenBranchPos (-1) ε t j =
      planarVec ((example1SevenBranchPos 1 (-ε) t (swap7 j)).ofLp 0)
        (-(example1SevenBranchPos 1 (-ε) t (swap7 j)).ofLp 1) := fun j ↦ by
    fin_cases j <;> simp [example1SevenBranchPos, swap7] <;> ring
  have hdist : ∀ a b, dist (example1SevenBranchPos (-1) ε t a)
      (example1SevenBranchPos (-1) ε t b) =
      dist (example1SevenBranchPos 1 (-ε) t (swap7 a))
        (example1SevenBranchPos 1 (-ε) t (swap7 b)) := fun a b ↦ by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [hflip a, hflip b, dist_planarVec_sq, dist_eq_norm, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
  rw [strictClosestNeighbors_eq_map_of_dist_eq 2 swap7 hdist i,
    seven_neighbors_pos ht (by linarith) (by linarith) (swap7 i)]; fin_cases i <;> decide

/-- Repaired $q = 2, N = 7$ planar non-uniqueness and perturbation-instability theorem:
at `ε = 0` two distinct trajectories solve `strictClosestNeighbors 2` tie-free on `(0, ∞)` from
the same initial state, while for `0 < |ε| < 1/17` the vertical perturbation `x_0(0) = (0, ε)`
solves `strictClosestNeighbors 2` tie-free on all of `[0, ∞)` with `t = 1` limit jump
`2 * Real.exp (-1) > 1 / 10`. -/
theorem example1_repaired_q_two_seven_particles :
    let xPos := example1SevenBranchPos 1; let vPos := example1SevenBranchVel 1
    let xNeg := example1SevenBranchPos (-1); let vNeg := example1SevenBranchVel (-1)
    xPos 0 0 = example1SevenInitPos 0 ∧ vPos 0 = example1SevenInitVel ∧
      xNeg 0 0 = example1SevenInitPos 0 ∧ vNeg 0 = example1SevenInitVel ∧
      IsSharpQClosestSolution (strictClosestNeighbors 2) 2 (Set.Ioi 0) (xPos 0) vPos ∧
      IsSharpQClosestSolution (strictClosestNeighbors 2) 2 (Set.Ioi 0) (xNeg 0) vNeg ∧
      (∀ ε, 0 < ε → ε < 1 / 17 → xPos ε 0 = example1SevenInitPos ε ∧
        IsSharpQClosestSolution (strictClosestNeighbors 2) 2 (Set.Ici 0) (xPos ε) vPos ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 7, (strictClosestNeighbors 2 (xPos ε t) i).card = 2)) ∧
      (∀ ε, -1 / 17 < ε → ε < 0 → xNeg ε 0 = example1SevenInitPos ε ∧
        IsSharpQClosestSolution (strictClosestNeighbors 2) 2 (Set.Ici 0) (xNeg ε) vNeg ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 7, (strictClosestNeighbors 2 (xNeg ε t) i).card = 2)) ∧
      Tendsto (fun ε : ℝ ↦ xPos ε 1 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (planarVec 0 (Real.exp (-1)))) ∧
      Tendsto (fun ε : ℝ ↦ xNeg ε 1 0) (nhdsWithin 0 (Set.Iio 0))
        (nhds (planarVec 0 (-Real.exp (-1)))) ∧
      1 / 10 < ‖planarVec 0 (Real.exp (-1)) - planarVec 0 (-Real.exp (-1))‖ := by
  intro xPos vPos xNeg vNeg
  have hMk7 : ∀ σ_s ε s (j₁ j₂ : Fin 7) (h12 : j₁ ≠ j₂),
      (∀ t, example1SevenBranchVel σ_s t j₁ = planarVec 0 σ_s) →
      (∀ t, example1SevenBranchVel σ_s t j₂ = planarVec 0 σ_s) →
      (∀ t ∈ s, ∀ j, strictClosestNeighbors 2 (example1SevenBranchPos σ_s ε t) j =
        sevenTarget j₁ j₂ j) →
      IsSharpQClosestSolution (strictClosestNeighbors 2) 2 s
        (example1SevenBranchPos σ_s ε) (example1SevenBranchVel σ_s) := by
    intro σ_s ε s j₁ j₂ h12 hj₁ hj₂ hN
    refine ⟨(continuous_pi fun i ↦ by
        fin_cases i <;> exact continuous_planarVec continuous_const (by fun_prop)).continuousOn,
      (continuous_pi fun i ↦ by
        fin_cases i; · exact continuous_planarVec continuous_const (by fun_prop)
        all_goals exact continuous_const).continuousOn, fun t _ i ↦ ?_, fun t ht i ↦ ?_⟩
    · have hP : ∀ c : ℝ, HasDerivAt (fun τ ↦ c + τ) 1 t := fun c ↦ (hasDerivAt_id' t).const_add c
      have hM : ∀ c : ℝ, HasDerivAt (fun τ ↦ c - τ) (-1) t := fun c ↦ by
        simpa using (hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)
      fin_cases i
      · exact (hasDerivAt_planarVec (hasDerivAt_const t 0)
          (hasDerivAt_branch_pos one_ne_zero σ_s ε t)).hasDerivWithinAt
      · exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hP _)).hasDerivWithinAt
      · exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hP _)).hasDerivWithinAt
      · exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hP _)).hasDerivWithinAt
      all_goals exact (hasDerivAt_planarVec (hasDerivAt_const t _) (hM _)).hasDerivWithinAt
    · rw [sharpQClosestForce_def, hN t ht i]; fin_cases i <;> dsimp only [sevenTarget]
      · rw [Finset.sum_pair h12, hj₁ t, hj₂ t,
          show example1SevenBranchVel σ_s t ⟨0, by omega⟩ =
            planarVec 0 (σ_s * (1 - Real.exp (-1 * t))) from rfl,
          show (fun τ ↦ example1SevenBranchVel σ_s τ ⟨0, by omega⟩) =
            (fun τ ↦ planarVec 0 (σ_s * (1 - Real.exp (-1 * τ)))) from rfl]
        convert (hasDerivAt_planarVec (hasDerivAt_const t 0)
          (hasDerivAt_branch_vel 1 σ_s t)).hasDerivWithinAt using 1
        rw [planarVec_sub, planarVec_add, neg_smul, planarVec_smul, planarVec_neg,
          planarVec_eq_iff]; exact ⟨by ring, by ring⟩
      all_goals
        rw [Finset.sum_pair (by decide)]; dsimp only [example1SevenBranchVel]
        rw [sub_self, add_zero, smul_zero]; exact (hasDerivAt_const t _).hasDerivWithinAt
  have hx_init : ∀ σ_s ε, example1SevenBranchPos σ_s ε 0 = example1SevenInitPos ε :=
    fun σ_s ε ↦ by
      ext i k; fin_cases i <;> fin_cases k <;> simp [example1SevenBranchPos, example1SevenInitPos]
  have hv_init : ∀ σ_s, example1SevenBranchVel σ_s 0 = example1SevenInitVel := fun σ_s ↦ by
    ext i k; fin_cases i <;> fin_cases k <;> simp [example1SevenBranchVel, example1SevenInitVel]
  obtain ⟨hLimPos, hLimNeg, hNorm⟩ := tendsto_vertical_branch_jump (fPos := fun ε ↦ xPos ε 1 0)
    (fNeg := fun ε ↦ xNeg ε 1 0) rfl rfl
  exact ⟨hx_init 1 0, hv_init 1, hx_init (-1) 0, hv_init (-1),
    hMk7 1 0 (Set.Ioi 0) 1 2 (by decide) (fun _ ↦ rfl) (fun _ ↦ rfl) fun t ht ↦ by
      have hht := Set.mem_Ioi.mp ht; have := disp_pos_of_rate_pos zero_lt_one hht
      exact seven_neighbors_pos hht.le (by norm_num) (by linarith),
    hMk7 (-1) 0 (Set.Ioi 0) 4 5 (by decide) (fun _ ↦ rfl) (fun _ ↦ rfl) fun t ht ↦ by
      have hht := Set.mem_Ioi.mp ht; have := disp_pos_of_rate_pos zero_lt_one hht
      exact seven_neighbors_neg hht.le (by norm_num) (by linarith),
    fun ε hε_pos hε_lt ↦
      have hN : ∀ t : ℝ, 0 ≤ t → _ := fun t ht ↦ seven_neighbors_pos ht hε_lt
        (by have := disp_nonneg_of_rate_pos zero_lt_one t; linarith)
      ⟨hx_init 1 ε, hMk7 1 ε (Set.Ici 0) 1 2 (by decide) (fun _ ↦ rfl) (fun _ ↦ rfl)
        fun t ht ↦ hN t (Set.mem_Ici.mp ht),
        fun t ht i ↦ by rw [hN t ht i]; fin_cases i <;> decide⟩,
    fun ε hε_gt hε_neg ↦
      have hN : ∀ t : ℝ, 0 ≤ t → _ := fun t ht ↦ seven_neighbors_neg ht hε_gt
        (by have := disp_nonneg_of_rate_pos zero_lt_one t; linarith)
      ⟨hx_init (-1) ε, hMk7 (-1) ε (Set.Ici 0) 4 5 (by decide) (fun _ ↦ rfl) (fun _ ↦ rfl)
        fun t ht ↦ hN t (Set.mem_Ici.mp ht),
        fun t ht i ↦ by rw [hN t ht i]; fin_cases i <;> decide⟩,
    hLimPos, hLimNeg, hNorm ▸ exp_neg_one_jump_gt⟩
/-- Non-strict $q$-closest neighbor set replacing `<` in `\eqref{Ni}` by `≤` with threshold `≤ q`
(accounting for `k = j` itself). -/
def nonStrictClosestNeighbors {ι : Type*} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    (q : ℕ) (x : ι → X) (i : ι) : Finset ι :=
  @Finset.filter ι
    (fun j ↦ j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x j)}.ncard ≤ q)
    (Classical.decPred _) Finset.univ

theorem nonStrictClosestNeighbors_def {ι : Type*} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    (q : ℕ) (x : ι → X) (i : ι) :
    nonStrictClosestNeighbors q x i = @Finset.filter ι
      (fun j ↦ j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x j)}.ncard ≤ q)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_nonStrictClosestNeighbors {ι : Type*} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    {q : ℕ} {x : ι → X} {i j : ι} :
    j ∈ nonStrictClosestNeighbors q x i ↔
      j ≠ i ∧ {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x j)}.ncard ≤ q := by
  rw [nonStrictClosestNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- Whenever `strictClosestNeighbors 1 x i = {j₀}`, `nonStrictClosestNeighbors 1 x i` also equals
`{j₀}`. -/
theorem nonStrictClosestNeighbors_one_eq_of_strict_singleton {ι : Type*} [Fintype ι]
    {X : Type*} [PseudoMetricSpace X] {x : ι → X} {i j₀ : ι}
    (hs : strictClosestNeighbors 1 x i = {j₀}) :
    nonStrictClosestNeighbors 1 x i = {j₀} := by
  classical
  have hj₀_mem : j₀ ∈ strictClosestNeighbors 1 x i := by rw [hs]; exact Finset.mem_singleton_self j₀
  obtain ⟨hj₀, _⟩ := mem_strictClosestNeighbors.mp hj₀_mem
  have hlt : ∀ k, k ≠ i → k ≠ j₀ → dist (x i) (x j₀) < dist (x i) (x k) := by
    intro k hki hkj
    by_contra hnot
    push Not at hnot
    have hk_mem : k ∈ strictClosestNeighbors 1 x i := by
      rw [mem_strictClosestNeighbors]
      have hcard_le :
          {m : ι | m ≠ i ∧ dist (x i) (x m) < dist (x i) (x k)}.ncard ≤
            {m : ι | m ≠ i ∧ dist (x i) (x m) < dist (x i) (x j₀)}.ncard :=
        Set.ncard_le_ncard (fun m hm ↦ ⟨hm.1, hm.2.trans_le hnot⟩) (Set.toFinite _)
      exact ⟨hki, lt_of_le_of_lt hcard_le (mem_strictClosestNeighbors.mp hj₀_mem).2⟩
    rw [hs, Finset.mem_singleton] at hk_mem
    exact hkj hk_mem
  ext u; simp only [mem_nonStrictClosestNeighbors, Finset.mem_singleton]
  refine ⟨fun ⟨hui, hcard⟩ ↦ ?_, fun hu ↦ ?_⟩
  · by_contra hne
    have hsub : ({j₀, u} : Set ι) ⊆ {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x u)} := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨hj₀, (hlt u hui hne).le⟩
      · exact ⟨hui, le_rfl⟩
    have h2 : 2 ≤ {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x u)}.ncard := by
      calc 2 = ({j₀, u} : Set ι).ncard := (Set.ncard_pair (Ne.symm hne)).symm
        _ ≤ {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x u)}.ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · rw [hu]; refine ⟨hj₀, ?_⟩
    have heq :
        {k : ι | k ≠ i ∧ dist (x i) (x k) ≤ dist (x i) (x j₀)} = ({j₀} : Set ι) := by
      ext k
      exact ⟨fun ⟨hki, hle⟩ ↦ by_contra fun hkj ↦ not_lt_of_ge hle (hlt k hki hkj),
        fun hk ↦ by rw [Set.mem_singleton_iff] at hk; rw [hk]; exact ⟨hj₀, le_rfl⟩⟩
    rw [heq, Set.ncard_singleton]

/-- Trajectory `(x, v)` solving the cardinality-normalized sharp alignment ODE on `s ⊆ ℝ` driven by
`tieNormalizedSharpForce neighbors`. -/
structure IsTieNormalizedSharpSolution {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : (ι → V) → ι → Finset ι) (s : Set ℝ) (x v : ℝ → ι → V) : Prop where
  /-- Position trajectory is continuous on `closure s`. -/
  continuousOn_pos : ContinuousOn x (closure s)
  /-- Velocity trajectory is continuous on `closure s`. -/
  continuousOn_vel : ContinuousOn v (closure s)
  /-- Position derivative within `s` equals velocity. -/
  hasDerivWithinAt_pos : ∀ t ∈ s, ∀ i : ι, HasDerivWithinAt (fun τ ↦ x τ i) (v t i) s t
  /-- Velocity derivative within `s` equals `tieNormalizedSharpForce`. -/
  hasDerivWithinAt_vel : ∀ t ∈ s, ∀ i : ι,
    HasDerivWithinAt (fun τ ↦ v τ i) (tieNormalizedSharpForce neighbors (x t) (v t) i) s t

/-- Non-strict and tie-normalized variants of Example 1 (`q = 1, N = 5`): at the symmetric tie
`example1InitPos`, `nonStrictClosestNeighbors 1 example1InitPos 0 = ∅` while
`tieInclusiveNeighbors 1 example1InitPos 0 = {1, 3}`, and on `(0, ∞)` both opposite branches from
`(example1InitPos, example1InitVel)` solve
`IsSharpQClosestSolution (nonStrictClosestNeighbors 1) 1` and
`IsTieNormalizedSharpSolution (tieInclusiveNeighbors 1)` with jump `2 * Real.exp (-1) > 1 / 10`
at `t = 1`. -/
theorem example1_nonStrict_and_tieNormalized_instability :
    let xPos := example1BranchPos 1 1 0 0; let vPos := example1BranchVel 1 1
    let xNeg := example1BranchPos 1 (-1) 0 0; let vNeg := example1BranchVel 1 (-1)
    nonStrictClosestNeighbors 1 example1InitPos 0 = ∅ ∧
      tieInclusiveNeighbors 1 example1InitPos 0 = {1, 3} ∧
      IsSharpQClosestSolution (nonStrictClosestNeighbors 1) 1 (Set.Ioi 0) xPos vPos ∧
      IsSharpQClosestSolution (nonStrictClosestNeighbors 1) 1 (Set.Ioi 0) xNeg vNeg ∧
      IsTieNormalizedSharpSolution (tieInclusiveNeighbors 1) (Set.Ioi 0) xPos vPos ∧
      IsTieNormalizedSharpSolution (tieInclusiveNeighbors 1) (Set.Ioi 0) xNeg vNeg ∧
      1 / 10 < ‖xPos 1 0 - xNeg 1 0‖ := by
  intro xPos vPos xNeg vNeg
  have hns0 : nonStrictClosestNeighbors 1 example1InitPos 0 = ∅ := by
    ext u; simp only [mem_nonStrictClosestNeighbors, Finset.notMem_empty, iff_false, not_and,
      not_le]
    intro hu0
    have hsub : ({1, 3} : Set (Fin 5)) ⊆
        {k : Fin 5 | k ≠ 0 ∧
          dist (example1InitPos 0) (example1InitPos k) ≤
            dist (example1InitPos 0) (example1InitPos u)} := by
      intro k hk
      rcases hk with rfl | rfl
      all_goals
        refine ⟨by decide, (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
        fin_cases u <;> first | exact absurd rfl hu0 |
          (simp only [example1InitPos_def, dist_planarVec_sq]; norm_num)
    have h2 : 2 ≤ ({k : Fin 5 | k ≠ 0 ∧
        dist (example1InitPos 0) (example1InitPos k) ≤
          dist (example1InitPos 0) (example1InitPos u)} : Set (Fin 5)).ncard := by
      calc 2 = ({1, 3} : Set (Fin 5)).ncard := (Set.ncard_pair (by decide)).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hti0 : tieInclusiveNeighbors 1 example1InitPos 0 = {1, 3} := by
    have h_empty : ∀ u : Fin 5, (u = 1 ∨ u = 3) →
        {k : Fin 5 | k ≠ 0 ∧ dist (example1InitPos 0) (example1InitPos k) <
          dist (example1InitPos 0) (example1InitPos u)} = ∅ := by
      intro u hu
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hk0
      rcases hu with rfl | rfl <;>
        (fin_cases k <;> first | exact absurd rfl hk0 |
          (simp only [example1InitPos_def, ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_planarVec_sq]
           norm_num))
    ext u; simp only [mem_tieInclusiveNeighbors, Finset.mem_insert, Finset.mem_singleton]
    fin_cases u
    · simp
    · change ¬(1 : Fin 5) = 0 ∧ {k : Fin 5 | k ≠ 0 ∧
        dist (example1InitPos 0) (example1InitPos k) <
          dist (example1InitPos 0) (example1InitPos 1)}.ncard < 1 ↔
        (1 : Fin 5) = 1 ∨ (1 : Fin 5) = 3
      rw [h_empty 1 (Or.inl rfl), Set.ncard_empty]; decide
    · have h1mem : (1 : Fin 5) ∈ {k : Fin 5 | k ≠ 0 ∧
          dist (example1InitPos 0) (example1InitPos k) <
            dist (example1InitPos 0) (example1InitPos 2)} := by
        refine ⟨by decide, ?_⟩
        simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num
      have hpos : 0 < {k : Fin 5 | k ≠ 0 ∧
          dist (example1InitPos 0) (example1InitPos k) <
            dist (example1InitPos 0) (example1InitPos 2)}.ncard :=
        Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem h1mem (Set.toFinite _))
      change ¬(2 : Fin 5) = 0 ∧ {k : Fin 5 | k ≠ 0 ∧
        dist (example1InitPos 0) (example1InitPos k) <
          dist (example1InitPos 0) (example1InitPos 2)}.ncard < 1 ↔
        (2 : Fin 5) = 1 ∨ (2 : Fin 5) = 3
      refine ⟨fun ⟨_, hlt⟩ ↦ by omega, by decide⟩
    · change ¬(3 : Fin 5) = 0 ∧ {k : Fin 5 | k ≠ 0 ∧
        dist (example1InitPos 0) (example1InitPos k) <
          dist (example1InitPos 0) (example1InitPos 3)}.ncard < 1 ↔
        (3 : Fin 5) = 1 ∨ (3 : Fin 5) = 3
      rw [h_empty 3 (Or.inr rfl), Set.ncard_empty]; decide
    · have h1mem : (1 : Fin 5) ∈ {k : Fin 5 | k ≠ 0 ∧
          dist (example1InitPos 0) (example1InitPos k) <
            dist (example1InitPos 0) (example1InitPos 4)} := by
        refine ⟨by decide, ?_⟩
        simp only [example1InitPos_def, dist_planarVec_lt_iff]; norm_num
      have hpos : 0 < {k : Fin 5 | k ≠ 0 ∧
          dist (example1InitPos 0) (example1InitPos k) <
            dist (example1InitPos 0) (example1InitPos 4)}.ncard :=
        Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem h1mem (Set.toFinite _))
      change ¬(4 : Fin 5) = 0 ∧ {k : Fin 5 | k ≠ 0 ∧
        dist (example1InitPos 0) (example1InitPos k) <
          dist (example1InitPos 0) (example1InitPos 4)}.ncard < 1 ↔
        (4 : Fin 5) = 1 ∨ (4 : Fin 5) = 3
      refine ⟨fun ⟨_, hlt⟩ ↦ by omega, by decide⟩
  have hN_pos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 5,
      strictClosestNeighbors 1 (xPos t) i = fiveTarget 1 i := fun t ht i ↦ by
    have hht := Set.mem_Ioi.mp ht; have hd := disp_pos_of_rate_pos zero_lt_one hht
    exact strictClosestNeighbors_one_branch_pos 1 0 0 t zero_lt_one (by norm_num)
      (by simpa [zero_add, mul_pos_iff] using mul_pos hht hd) i
  have hN_neg : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 5,
      strictClosestNeighbors 1 (xNeg t) i = fiveTarget 3 i := fun t ht i ↦ by
    have hht := Set.mem_Ioi.mp ht; have hd := disp_pos_of_rate_pos zero_lt_one hht
    exact strictClosestNeighbors_one_branch_neg 1 0 0 t zero_lt_one (by norm_num)
      (by nlinarith) i
  have hns_pos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 5,
      nonStrictClosestNeighbors 1 (xPos t) i = fiveTarget 1 i := fun t ht i ↦ by
    have hs := hN_pos t ht i
    fin_cases i <;> dsimp only [fiveTarget] at hs ⊢ <;>
      exact nonStrictClosestNeighbors_one_eq_of_strict_singleton hs
  have hns_neg : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 5,
      nonStrictClosestNeighbors 1 (xNeg t) i = fiveTarget 3 i := fun t ht i ↦ by
    have hs := hN_neg t ht i
    fin_cases i <;> dsimp only [fiveTarget] at hs ⊢ <;>
      exact nonStrictClosestNeighbors_one_eq_of_strict_singleton hs
  have hsol_pos := (example1_repaired_q_one_nonuniqueness_and_instability).2.2.2.2.1
  have hsol_neg := (example1_repaired_q_one_nonuniqueness_and_instability).2.2.2.2.2.1
  have htie_sol : ∀ {x v : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 2)} (j₀ : Fin 5),
      IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0) x v →
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 5, strictClosestNeighbors 1 (x t) i = fiveTarget j₀ i) →
      IsTieNormalizedSharpSolution (tieInclusiveNeighbors 1) (Set.Ioi 0) x v :=
    fun {x v} j₀ hs hN ↦ ⟨hs.continuousOn_pos, hs.continuousOn_vel, hs.hasDerivWithinAt_pos,
      fun t ht i ↦ by
        have hcard : (tieInclusiveNeighbors 1 (x t) i).card = 1 := by
          rw [tieInclusiveNeighbors_def, hN t ht i]
          fin_cases j₀ <;> fin_cases i <;> decide
        rw [tieNormalizedSharpForce_eq_sharpQClosestForce _ _ _ i hcard]
        change HasDerivWithinAt (fun τ ↦ v τ i)
          (sharpQClosestForce (strictClosestNeighbors 1) 1 (x t) (v t) i) (Set.Ioi 0) t
        exact hs.hasDerivWithinAt_vel t ht i⟩
  have hjump : 1 / 10 < ‖xPos 1 0 - xNeg 1 0‖ := by
    have hEq : xPos 1 0 - xNeg 1 0 =
        planarVec 0 (Real.exp (-1)) - planarVec 0 (-Real.exp (-1)) := by
      simp only [xPos, xNeg, example1BranchPos, planarVec_sub, sub_self]
      rw [planarVec_eq_iff]; refine ⟨rfl, ?_⟩; ring
    rw [hEq]
    exact (example1_repaired_q_one_nonuniqueness_and_instability).2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hns0, hti0,
    mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) 1 0 0 (Set.Ioi 0) 1
      (fun _ ↦ rfl) hns_pos,
    mk_example1_branch_solution _ 1 1 one_ne_zero (by norm_num) (-1) 0 0 (Set.Ioi 0) 3
      (fun _ ↦ rfl) hns_neg,
    htie_sol 1 hsol_pos hN_pos, htie_sol 3 hsol_neg hN_neg, hjump⟩

end Example1IllPosedness

end Papers.arxiv_2210_05319
