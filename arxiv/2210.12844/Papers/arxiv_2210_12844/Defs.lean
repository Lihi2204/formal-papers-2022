module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, "Assorted inequalities for
   pattern occurrences", arXiv:2210.12844, https://arxiv.org/abs/2210.12844v4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Pattern Occurrence Sets, Reductions, Partition Identities, and Examples

Foundational definitions, partition identities, and concrete examples for pattern containment and
avoidance in finite permutations (`Equiv.Perm (Fin n)`), formalizing the notation, decompositions,
and illustrative benchmarks of Reza Rastegar, *Assorted inequalities for pattern occurrences*
(`arXiv:2210.12844`).

## Main declarations

- `Papers.arxiv_2210_12844.subseq`, `Papers.arxiv_2210_12844.redTuple`,
  `Papers.arxiv_2210_12844.redSubperm`, `Papers.arxiv_2210_12844.redSubpermOfCard`:
  ordered subsequences `π(A)` and kernel-reducible standardization `red` to `Equiv.Perm (Fin d)`
  for all `d : ℕ` (including `d = 0`), bridged to `PatternPerm.ofTuple`.
- `Papers.arxiv_2210_12844.occSets`, `Papers.arxiv_2210_12844.occOrderEmbEquiv`,
  `Papers.arxiv_2210_12844.occCount`, `Papers.arxiv_2210_12844.ContainsPerm`,
  `Papers.arxiv_2210_12844.AvoidsPerm`, `Papers.arxiv_2210_12844.subseqAvoids`:
  occurrence sets `ℬ_π(v) ⊆ [n]_d`, occurrence counts `occ_v(π)`, containment, and subsequence
  avoidance `π(A) avoids v`, bridged to `PatternPerm.embeddingCount`,
  `Equiv.Perm.ContainsPattern`, and `Equiv.Perm.AvoidsPattern`.
- `Papers.arxiv_2210_12844.permsWithOccCount`, `Papers.arxiv_2210_12844.cardPermsWithOccCount`,
  `Papers.arxiv_2210_12844.containedPatterns`, `Papers.arxiv_2210_12844.cardContainedPatterns`,
  `Papers.arxiv_2210_12844.permsWithOccSet`, `Papers.arxiv_2210_12844.cardPermsWithOccSet`,
  `Papers.arxiv_2210_12844.permsAvoidsContaining`,
  `Papers.arxiv_2210_12844.cardPermsAvoidsContaining`:
  enumerative families `F_r^v(S_n)`, `C_d(π)`, `F_ℬ^v(S_n)`, and `F_0^{w|u}(S_n)`.
- `Papers.arxiv_2210_12844.prod_occSets_eq_prod_Icc_powersetCard`,
  `Papers.arxiv_2210_12844.IsSubsetChain`,
  `Papers.arxiv_2210_12844.pairwiseDisjoint_permsAvoidsContaining_of_isSubsetChain`,
  `Papers.arxiv_2210_12844.biUnion_permsAvoidsContaining_eq_permsWithOccCount_zero`:
  product grouping of `S_n` by fixed occurrence-location sets and disjoint chain decomposition of
  `F_0^v(S_n)`.
- `Papers.arxiv_2210_12844.permOfOneLine`, `Papers.arxiv_2210_12844.occSets_perm12435_perm21`,
  `Papers.arxiv_2210_12844.containedPatterns_three_perm1324`,
  `Papers.arxiv_2210_12844.containedPatterns_three_perm1234`,
  `Papers.arxiv_2210_12844.isSubsetChain_exampleChain143265`:
  kernel-checked (`by decide`) benchmarks from the introduction.

## Source correspondence

Corresponds to `assorted_inequalities.tex` (`arXiv:2210.12844`):
- Section 1, lines 159–178: `subseq`, `redTuple`, `redSubperm`, `redSubpermOfCard`, `occSets`,
  `occCount`, `permsWithOccCount`, `cardPermsWithOccCount`, `containedPatterns`,
  `cardContainedPatterns`, and lines 171 and 175 examples.
- Section 1, lines 216–234 and 243–244: `permsWithOccSet`, `cardPermsWithOccSet`,
  `permsAvoidsContaining`, `cardPermsAvoidsContaining`, `IsSubsetChain`, and the `143265` subset
  chain example.
- Section 2, lines 313 and 317–320: `[d]_ℓ` partition across `C_ℓ(v)` and occurrence composition.
- Section 3, lines 336–358 (`\eqref{Sn_part}`) and 403–405: `subseqAvoids` characterization,
  `S_n` product-grouping identity, and `F_0^v(S_n)` chain avoidance partition.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12844

section SubseqAndReduction

/-- Ordered subsequence `π(A) = (π_{j_1}, ..., π_{j_{|A|}})` indexed via
`PatternPerm.enumFinset A`. -/
def subseq {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Fin A.card → Fin n :=
  fun k ↦ π (PatternPerm.enumFinset A k)

theorem subseq_def {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    subseq π A = fun k ↦ π (PatternPerm.enumFinset A k) := rfl
@[simp, grind =] theorem subseq_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (k : Fin A.card) : subseq π A k = π (PatternPerm.enumFinset A k) := rfl

/-- The subsequence `subseq π A` of a permutation `π` is injective. -/
theorem injective_subseq {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    Function.Injective (subseq π A) := π.injective.comp (PatternPerm.enumFinset A).injective

private theorem redRank_lt_iff {d : ℕ} {α : Type*} [LinearOrder α] {f : Fin d → α}
    (hf : Function.Injective f) (i j : Fin d) :
    ((List.finRange d).filter (fun k ↦ decide (f k < f i))).length <
      ((List.finRange d).filter (fun k ↦ decide (f k < f j))).length ↔ f i < f j := by
  have himp : ∀ a b : Fin d, f a < f b →
      ((List.finRange d).filter (fun k ↦ decide (f k < f a))).length <
        ((List.finRange d).filter (fun k ↦ decide (f k < f b))).length := fun a b hab ↦ by
    have hss : ((List.finRange d).filter (fun k ↦ decide (f k < f a))).toFinset ⊂
        ((List.finRange d).filter (fun k ↦ decide (f k < f b))).toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and] at hx ⊢
        exact hx.trans hab, fun heq ↦ by
          have ha : a ∈ ((List.finRange d).filter (fun k ↦ decide (f k < f a))).toFinset :=
            heq ▸ by simp [hab]
          simp at ha⟩
    simpa only [List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)] using
      Finset.card_lt_card hss
  refine ⟨fun h ↦ ?_, himp i j⟩
  rcases lt_trichotomy (f i) (f j) with h1 | h1 | h1
  · exact h1
  · exact absurd (hf h1) fun heq ↦ lt_irrefl _ (heq ▸ h)
  · exact absurd (himp j i h1) (not_lt_of_gt h)

/-- Standardize an injective tuple `f : Fin d → α` into the unique permutation in
`Equiv.Perm (Fin d)` order-isomorphic to `f`, valid for all `d : ℕ` (including `d = 0`) and
computed by rank counting on `List.finRange d` so concrete permutations reduce by `decide`. -/
def redTuple {d : ℕ} {α : Type*} [LinearOrder α] (f : Fin d → α)
    (hf : Function.Injective f) : Equiv.Perm (Fin d) :=
  let rk : Fin d → ℕ := fun i ↦ ((List.finRange d).filter (fun j ↦ decide (f j < f i))).length
  have hrk_lt : ∀ i, rk i < d := fun i ↦ by
    dsimp only [rk]; rw [← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)]
    have hss : ((List.finRange d).filter (fun j ↦ decide (f j < f i))).toFinset ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hi : i ∈ ((List.finRange d).filter (fun j ↦ decide (f j < f i))).toFinset :=
          h ▸ Finset.mem_univ i
        simp at hi⟩
    exact (Finset.card_lt_card hss).trans_eq (Finset.card_fin d)
  let toF : Fin d → Fin d := fun i ↦ ⟨rk i, hrk_lt i⟩
  have htoF_inj : Function.Injective toF := fun i j hij ↦ by
    have hval : rk i = rk j := congrArg Fin.val hij; dsimp only [rk] at hval
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact absurd ((redRank_lt_iff hf i j).mpr h) (by omega)
    · exact hf h
    · exact absurd ((redRank_lt_iff hf j i).mpr h) (by omega)
  have hfilt_pos : ∀ k : Fin d,
      0 < ((List.finRange d).filter (fun i ↦ decide (rk i = k.val))).length := fun k ↦
    let ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj k
    List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_finRange i, decide_eq_true (congrArg Fin.val hi)⟩)
  { toFun := toF
    invFun := fun k ↦ ((List.finRange d).filter (fun i ↦ decide (rk i = k.val)))[0]'(hfilt_pos k)
    left_inv := fun i ↦ htoF_inj <| Fin.ext <|
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos (toF i)))).2
    right_inv := fun k ↦ Fin.ext <|
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos k))).2 }

/-- The reduced permutation `redTuple f hf` is order-isomorphic to `f`. -/
theorem isOrderIsomorphic_redTuple {d : ℕ} {α : Type*} [LinearOrder α] (f : Fin d → α)
    (hf : Function.Injective f) : IsOrderIsomorphic (redTuple f hf) f :=
  fun p q ↦ redRank_lt_iff hf p q

/-- Pairwise strict comparisons of `redTuple f hf` match those of `f`. -/
theorem redTuple_lt_iff {d : ℕ} {α : Type*} [LinearOrder α] (f : Fin d → α)
    (hf : Function.Injective f) (p q : Fin d) :
    redTuple f hf p < redTuple f hf q ↔ f p < f q := redRank_lt_iff hf p q

/-- `redTuple f hf = v` iff `f` is order-isomorphic to `v`. -/
theorem redTuple_eq_iff_isOrderIsomorphic {d : ℕ} {α : Type*} [LinearOrder α] (f : Fin d → α)
    (hf : Function.Injective f) {v : Equiv.Perm (Fin d)} :
    redTuple f hf = v ↔ IsOrderIsomorphic f v :=
  ⟨fun h ↦ h ▸ (isOrderIsomorphic_redTuple f hf).symm, fun h ↦
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm ((isOrderIsomorphic_redTuple f hf).trans h)⟩

@[simp, grind =] theorem redTuple_self {d : ℕ} (v : Equiv.Perm (Fin d)) :
    redTuple v v.injective = v :=
  (redTuple_eq_iff_isOrderIsomorphic v v.injective).mpr (IsOrderIsomorphic.refl v)

/-- For `0 < d`, `PatternPerm.ofPerm hd (redTuple f hf)` agrees with `PatternPerm.ofTuple`. -/
theorem ofPerm_redTuple {d : ℕ} (hd : 0 < d) {α : Type*} [LinearOrder α] (f : Fin d → α)
    (hf : Function.Injective f) :
    PatternPerm.ofPerm hd (redTuple f hf) = PatternPerm.ofTuple hd f hf :=
  PatternPerm.ofTuple_eq_of_isOrderIsomorphic hd hf rfl (isOrderIsomorphic_redTuple f hf)

/-- The reduced permutation `red(π(A)) ∈ S_{|A|}` of the subsequence `π(A)`. -/
def redSubperm {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Equiv.Perm (Fin A.card) :=
  redTuple (subseq π A) (injective_subseq π A)

theorem redSubperm_def {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    redSubperm π A = redTuple (subseq π A) (injective_subseq π A) := rfl

/-- `redSubperm π A` is order-isomorphic to `subseq π A`. -/
theorem isOrderIsomorphic_redSubperm {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    IsOrderIsomorphic (redSubperm π A) (subseq π A) :=
  isOrderIsomorphic_redTuple (subseq π A) (injective_subseq π A)

/-- The reduced permutation `red(π(A)) ∈ S_d` transported to `Fin d` along `hA : A.card = d`. -/
def redSubpermOfCard {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (hA : A.card = d) :
    Equiv.Perm (Fin d) :=
  redTuple (fun p : Fin d ↦ subseq π A (p.cast hA.symm))
    ((injective_subseq π A).comp (Fin.cast_injective hA.symm))

theorem redSubpermOfCard_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (hA : A.card = d) :
    redSubpermOfCard π A hA = redTuple (fun p : Fin d ↦ subseq π A (p.cast hA.symm))
      ((injective_subseq π A).comp (Fin.cast_injective hA.symm)) := rfl
@[simp, grind =] theorem redSubpermOfCard_rfl {n : ℕ} (π : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) : redSubpermOfCard π A rfl = redSubperm π A := rfl

/-- `redSubpermOfCard π A hA` agrees with `redSubperm π A` transported along `finCongr hA`. -/
theorem redSubpermOfCard_eq_permCongr {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (hA : A.card = d) :
    redSubpermOfCard π A hA = (finCongr hA).permCongr (redSubperm π A) := by subst hA; ext; rfl

/-- `redSubpermOfCard π A hA = v` iff the ordered values of `π` on `A` are order-isomorphic to
`v`. -/
theorem redSubpermOfCard_eq_iff {n d : ℕ} {π : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    (hA : A.card = d) {v : Equiv.Perm (Fin d)} :
    redSubpermOfCard π A hA = v ↔
      IsOrderIsomorphic (fun p : Fin d ↦ π (PatternPerm.enumFinset A (p.cast hA.symm))) v :=
  redTuple_eq_iff_isOrderIsomorphic _ _

@[simp, grind =] theorem redSubpermOfCard_univ {n : ℕ} (π : Equiv.Perm (Fin n))
    (h : (Finset.univ : Finset (Fin n)).card = n) :
    redSubpermOfCard π Finset.univ h = π := by
  rw [redSubpermOfCard_eq_iff]
  have hid := StrictMono.eq_id fun a b (hab : a < b) ↦
    (PatternPerm.enumFinset Finset.univ).strictMono (show a.cast h.symm < b.cast h.symm from hab)
  intro p q; dsimp only; rw [congrFun hid p, congrFun hid q]; rfl

end SubseqAndReduction

section OccurrencesAndContainment

private theorem orderEmbedding_eq_of_map_univ_eq {d n : ℕ} {e₁ e₂ : Fin d ↪o Fin n}
    (h : Finset.univ.map e₁.toEmbedding = Finset.univ.map e₂.toEmbedding) : e₁ = e₂ := by
  let S : Finset (Fin n) := Finset.univ.map e₁.toEmbedding
  have hS : S.card = d := by simp [S]
  have hg₁ : StrictMono fun i : Fin d ↦
      (S.orderIsoOfFin hS).symm ⟨e₁ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ :=
    fun _ _ hij ↦ (S.orderIsoOfFin hS).symm.strictMono
      (show (⟨e₁ _, _⟩ : S) < ⟨e₁ _, _⟩ from e₁.strictMono hij)
  have hg₂ : StrictMono fun i : Fin d ↦ (S.orderIsoOfFin hS).symm ⟨e₂ i, by
      change e₂ i ∈ Finset.univ.map e₁.toEmbedding
      rw [h]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ :=
    fun _ _ hij ↦ (S.orderIsoOfFin hS).symm.strictMono
      (show (⟨e₂ _, _⟩ : S) < ⟨e₂ _, _⟩ from e₂.strictMono hij)
  exact DFunLike.ext _ _ fun i ↦ congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective
    ((congrFun hg₁.eq_id i).trans (congrFun hg₂.eq_id i).symm))

private def enumOrderEmbOfCard {n d : ℕ} (B : Finset (Fin n)) (hB : B.card = d) :
    Fin d ↪o Fin n :=
  (Fin.castOrderIso hB.symm).toOrderEmbedding.trans (PatternPerm.enumFinset B)

private theorem map_univ_enumOrderEmbOfCard {n d : ℕ} (B : Finset (Fin n)) (hB : B.card = d) :
    Finset.univ.map (enumOrderEmbOfCard B hB).toEmbedding = B := by
  ext x; simp only [enumOrderEmbOfCard, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ p : Fin d, PatternPerm.enumFinset B (p.cast hB.symm) = x) ↔ x ∈ B
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ PatternPerm.enumFinset_mem B _, fun hx ↦ ?_⟩
  have hx' : x ∈ Finset.univ.map (PatternPerm.enumFinset B).toEmbedding := by
    rwa [PatternPerm.map_univ_enumFinset]
  rcases Finset.mem_map.mp hx' with ⟨k, _, rfl⟩; exact ⟨k.cast hB, by simp⟩

/-- The finset `ℬ_π(v) ⊆ [n]_d` of `d`-element index subsets `B ⊆ Fin n` at which `π(B)` is
order-isomorphic to the pattern `v`. -/
def occSets {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard d).filter fun B ↦
    if hB : B.card = d then redSubpermOfCard π B hB = v else False

theorem occSets_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    occSets π v = ((Finset.univ : Finset (Fin n)).powersetCard d).filter fun B ↦
      if hB : B.card = d then redSubpermOfCard π B hB = v else False := rfl

/-- Every occurrence set of `v` in `π` belongs to `[n]_d`. -/
theorem occSets_subset_powersetCard {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    occSets π v ⊆ (Finset.univ : Finset (Fin n)).powersetCard d := Finset.filter_subset _ _

@[simp, grind =] theorem mem_occSets_iff {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {B : Finset (Fin n)} :
    B ∈ occSets π v ↔ ∃ hB : B.card = d, redSubpermOfCard π B hB = v := by
  simp only [occSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  split_ifs with hB
  · exact ⟨fun ⟨_, h⟩ ↦ ⟨hB, h⟩, fun ⟨_, h⟩ ↦ ⟨hB, h⟩⟩
  · simp [hB]

/-- Every `B ∈ occSets π v` has cardinality `d`. -/
theorem card_of_mem_occSets {n d : ℕ} {π : Equiv.Perm (Fin n)} {v : Equiv.Perm (Fin d)}
    {B : Finset (Fin n)} (hB : B ∈ occSets π v) : B.card = d := (mem_occSets_iff.mp hB).1

/-- For `B` of cardinality `d`, `B ∈ occSets π v` iff `redSubpermOfCard π B hB = v`. -/
theorem mem_occSets_iff_of_card_eq {n d : ℕ} {π : Equiv.Perm (Fin n)} {v : Equiv.Perm (Fin d)}
    {B : Finset (Fin n)} (hB : B.card = d) :
    B ∈ occSets π v ↔ redSubpermOfCard π B hB = v :=
  mem_occSets_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hB, h⟩⟩

/-- Order-isomorphism characterization of membership in `occSets π v`. -/
theorem mem_occSets_iff_isOrderIsomorphic {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {B : Finset (Fin n)} :
    B ∈ occSets π v ↔ ∃ hB : B.card = d,
      IsOrderIsomorphic (fun p : Fin d ↦ π (PatternPerm.enumFinset B (p.cast hB.symm))) v :=
  mem_occSets_iff.trans (exists_congr fun hB ↦ redSubpermOfCard_eq_iff hB)

/-- Order-embedding characterization of membership in `occSets π v`. -/
theorem mem_occSets_iff_exists_orderEmbedding {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {B : Finset (Fin n)} :
    B ∈ occSets π v ↔
      ∃ e : Fin d ↪o Fin n, Finset.univ.map e.toEmbedding = B ∧ IsOrderIsomorphic (π ∘ e) v := by
  rw [mem_occSets_iff_isOrderIsomorphic]
  refine ⟨fun ⟨hB, hiso⟩ ↦ ⟨enumOrderEmbOfCard B hB, map_univ_enumOrderEmbOfCard B hB, hiso⟩, ?_⟩
  rintro ⟨e, rfl, hiso⟩
  have hcard : (Finset.univ.map e.toEmbedding).card = d := by simp
  have heq : enumOrderEmbOfCard (Finset.univ.map e.toEmbedding) hcard = e :=
    orderEmbedding_eq_of_map_univ_eq (map_univ_enumOrderEmbOfCard _ hcard)
  refine ⟨hcard, fun p q ↦ ?_⟩
  have hp : PatternPerm.enumFinset (Finset.univ.map e.toEmbedding) (p.cast hcard.symm) = e p :=
    DFunLike.congr_fun heq p
  have hq : PatternPerm.enumFinset (Finset.univ.map e.toEmbedding) (q.cast hcard.symm) = e q :=
    DFunLike.congr_fun heq q
  dsimp only; rw [hp, hq]; exact hiso p q

/-- Canonical bijection between occurrence subsets `B ∈ occSets π v` and strictly increasing
position embeddings `e : Fin d ↪o Fin n` with `π ∘ e` order-isomorphic to `v`. -/
def occOrderEmbEquiv {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    {B : Finset (Fin n) // B ∈ occSets π v} ≃
      {e : Fin d ↪o Fin n // IsOrderIsomorphic (π ∘ e) v} where
  toFun B := ⟨(Fin.castOrderIso (card_of_mem_occSets B.2).symm).toOrderEmbedding.trans
    (PatternPerm.enumFinset B.1), by exact (mem_occSets_iff_isOrderIsomorphic.mp B.2).2⟩
  invFun e := ⟨Finset.univ.map e.1.toEmbedding, by
    exact mem_occSets_iff_exists_orderEmbedding.mpr ⟨e.1, rfl, e.2⟩⟩
  left_inv B := by exact Subtype.ext (map_univ_enumOrderEmbOfCard B.1 (card_of_mem_occSets B.2))
  right_inv e := by exact Subtype.ext (orderEmbedding_eq_of_map_univ_eq
    (map_univ_enumOrderEmbOfCard (Finset.univ.map e.1.toEmbedding) (by simp)))

@[simp, grind =] theorem occOrderEmbEquiv_apply {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (B : {B : Finset (Fin n) // B ∈ occSets π v}) (p : Fin d) :
    (occOrderEmbEquiv π v B : Fin d ↪o Fin n) p =
      PatternPerm.enumFinset B.1 (p.cast (card_of_mem_occSets B.2).symm) := rfl
@[simp, grind =] theorem occOrderEmbEquiv_symm_apply {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (e : {e : Fin d ↪o Fin n // IsOrderIsomorphic (π ∘ e) v}) :
    ((occOrderEmbEquiv π v).symm e : Finset (Fin n)) = Finset.univ.map e.1.toEmbedding := rfl

@[simp, grind =] theorem occSets_of_gt {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (hdn : n < d) : occSets π v = ∅ := by
  ext B; simp only [mem_occSets_iff, Finset.notMem_empty, iff_false, not_exists]
  intro hB _; have hle := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n); omega
@[simp, grind =] theorem occSets_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin 0)) :
    occSets π v = {∅} := by
  ext B; rw [mem_occSets_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hB, _⟩ ↦ Finset.card_eq_zero.mp hB, fun h ↦ ⟨by simp [h], Subsingleton.elim _ _⟩⟩
@[simp, grind =] theorem occSets_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    occSets π π = {Finset.univ} := by
  ext B; rw [mem_occSets_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hB, _⟩ ↦ Finset.eq_univ_of_card B (hB.trans (Fintype.card_fin n).symm),
    fun h ↦ h ▸ ⟨Finset.card_fin n, redSubpermOfCard_univ π (Finset.card_fin n)⟩⟩
@[simp, grind =] theorem occSets_one_one (n d : ℕ) :
    occSets (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin d)) =
      (Finset.univ : Finset (Fin n)).powersetCard d := by
  ext B; rw [mem_occSets_iff_isOrderIsomorphic, Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and, Equiv.Perm.coe_one, id_eq]
  exact ⟨fun ⟨hB, _⟩ ↦ hB, fun hB ↦ ⟨hB, fun _ _ ↦ by simp⟩⟩

/-- For fixed `π` and `d`, the occurrence sets `occSets π v` are pairwise disjoint across patterns
`v : Equiv.Perm (Fin d)`. -/
theorem pairwiseDisjoint_occSets {n d : ℕ} (π : Equiv.Perm (Fin n))
    (S : Set (Equiv.Perm (Fin d))) : S.PairwiseDisjoint (occSets π) := by
  intro v₁ _ v₂ _ hne; refine Finset.disjoint_left.mpr fun B h₁ h₂ ↦ ?_
  rcases mem_occSets_iff.mp h₁ with ⟨_, rfl⟩
  rcases mem_occSets_iff.mp h₂ with ⟨_, rfl⟩; exact hne rfl

/-- The occurrence sets `occSets π v` over all `v : Equiv.Perm (Fin d)` partition `[n]_d`. -/
theorem biUnion_univ_occSets {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Equiv.Perm (Fin d))).biUnion (occSets π) =
      (Finset.univ : Finset (Fin n)).powersetCard d := by
  ext B; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_occSets_iff,
    Finset.mem_powersetCard, Finset.subset_univ]
  exact ⟨fun ⟨_, hB, _⟩ ↦ hB, fun hB ↦ ⟨redSubpermOfCard π B hB, hB, rfl⟩⟩

/-- Disjoint-union form of the partition of `[n]_d` by `occSets π`. -/
theorem disjiUnion_univ_occSets {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Equiv.Perm (Fin d))).disjiUnion (occSets π)
      (pairwiseDisjoint_occSets π _) = (Finset.univ : Finset (Fin n)).powersetCard d := by
  rw [Finset.disjiUnion_eq_biUnion, biUnion_univ_occSets]

/-- Occurrence composition: if `e : Fin d ↪o Fin n` embeds `v` in `π` and `B ∈ occSets v w`, then
`B.map e.toEmbedding ∈ occSets π w`. -/
theorem map_mem_occSets_of_isOrderIsomorphic {n d l : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {w : Equiv.Perm (Fin l)} {e : Fin d ↪o Fin n}
    (he : IsOrderIsomorphic (π ∘ e) v) {B : Finset (Fin d)} (hB : B ∈ occSets v w) :
    B.map e.toEmbedding ∈ occSets π w := by
  rcases mem_occSets_iff_exists_orderEmbedding.mp hB with ⟨f, rfl, hf⟩
  exact mem_occSets_iff_exists_orderEmbedding.mpr ⟨f.trans e, by ext; simp, (he.comp f).trans hf⟩

/-- Occurrence composition via index subsets: if `A ∈ occSets π v` (`hcard : A.card = d`) and
`B ∈ occSets v w`, mapping `B` into `A` via `PatternPerm.enumFinset A` gives an occurrence of `w`
in `π`. -/
theorem map_enumFinset_mem_occSets {n d l : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {w : Equiv.Perm (Fin l)} {A : Finset (Fin n)}
    (hA : A ∈ occSets π v) (hcard : A.card = d) {B : Finset (Fin d)} (hB : B ∈ occSets v w) :
    B.map ((Fin.castOrderIso hcard.symm).toOrderEmbedding.trans
      (PatternPerm.enumFinset A)).toEmbedding ∈ occSets π w :=
  map_mem_occSets_of_isOrderIsomorphic
    ((redSubpermOfCard_eq_iff hcard).mp ((mem_occSets_iff_of_card_eq hcard).mp hA)) hB

/-- The number `occ_v(π) = #ℬ_π(v)` of occurrences of the pattern `v` in `π`. -/
def occCount {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) : ℕ :=
  (occSets π v).card

theorem occCount_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    occCount π v = (occSets π v).card := rfl

/-- The number of occurrences of `v` in `π` is at most `n.choose d`. -/
theorem occCount_le_choose {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    occCount π v ≤ n.choose d :=
  (Finset.card_le_card (occSets_subset_powersetCard π v)).trans_eq
    (by simp [Finset.card_powersetCard])

@[simp, grind =] theorem occCount_self {n : ℕ} (π : Equiv.Perm (Fin n)) : occCount π π = 1 := by
  simp [occCount]
@[simp, grind =] theorem occCount_of_gt {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (hdn : n < d) : occCount π v = 0 := by
  simp [occCount, occSets_of_gt π v hdn]
@[simp, grind =] theorem occCount_zero {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin 0)) : occCount π v = 1 := by simp [occCount]
@[simp, grind =] theorem occCount_one_one (n d : ℕ) :
    occCount (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin d)) = n.choose d := by
  simp [occCount, Finset.card_powersetCard]

/-- Summing `occCount π v` over all patterns `v : Equiv.Perm (Fin d)` yields `n.choose d`. -/
theorem sum_occCount_eq_choose {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (∑ v : Equiv.Perm (Fin d), occCount π v) = n.choose d := by
  have hcard := congrArg Finset.card (biUnion_univ_occSets (d := d) π)
  rw [Finset.card_biUnion (pairwiseDisjoint_occSets π _)] at hcard
  simpa [occCount, Finset.card_powersetCard] using hcard

/-- For `0 < n` and `0 < d`, `occCount π v` agrees with `PatternPerm.embeddingCount`. -/
theorem occCount_eq_embeddingCount {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    occCount π v = (PatternPerm.ofPerm hd v).embeddingCount (PatternPerm.ofPerm hn π) := by
  rw [occCount_def, ← Fintype.card_coe, PatternPerm.embeddingCount_eq_card]
  exact Fintype.card_congr ((occOrderEmbEquiv π v).trans
    ⟨fun e ↦ ⟨e.1, e.2⟩, fun f ↦ ⟨f.toOrderEmbedding, f.orderIso_values⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- A permutation `π` contains a pattern `v` when `occSets π v` is nonempty. -/
def ContainsPerm {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) : Prop :=
  (occSets π v).Nonempty
/-- A permutation `π` avoids a pattern `v` when `occSets π v` is empty. -/
def AvoidsPerm {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) : Prop :=
  occSets π v = ∅

/-- Computable decidability of `ContainsPerm`. -/
instance instDecidableContainsPerm {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    Decidable (ContainsPerm π v) := inferInstanceAs (Decidable (occSets π v).Nonempty)
/-- Computable decidability of `AvoidsPerm`. -/
instance instDecidableAvoidsPerm {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    Decidable (AvoidsPerm π v) := inferInstanceAs (Decidable (occSets π v = ∅))

theorem containsPerm_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    ContainsPerm π v ↔ (occSets π v).Nonempty := Iff.rfl
@[simp, grind =] theorem containsPerm_iff {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : ContainsPerm π v ↔ (occSets π v).Nonempty := Iff.rfl
theorem avoidsPerm_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    AvoidsPerm π v ↔ occSets π v = ∅ := Iff.rfl
@[simp, grind =] theorem avoidsPerm_iff {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : AvoidsPerm π v ↔ occSets π v = ∅ := Iff.rfl
theorem not_containsPerm_iff_avoidsPerm {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : ¬ ContainsPerm π v ↔ AvoidsPerm π v :=
  Finset.not_nonempty_iff_eq_empty
theorem not_avoidsPerm_iff_containsPerm {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : ¬ AvoidsPerm π v ↔ ContainsPerm π v :=
  Finset.nonempty_iff_ne_empty.symm
theorem containsPerm_iff_occCount_pos {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : ContainsPerm π v ↔ 0 < occCount π v := Finset.card_pos.symm
theorem avoidsPerm_iff_occCount_eq_zero {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : AvoidsPerm π v ↔ occCount π v = 0 := Finset.card_eq_zero.symm

/-- Order-embedding characterization of `ContainsPerm`. -/
theorem containsPerm_iff_exists_orderEmbedding {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) :
    ContainsPerm π v ↔ ∃ e : Fin d ↪o Fin n, IsOrderIsomorphic (π ∘ e) v :=
  (containsPerm_def π v).trans
    ⟨fun ⟨_, hB⟩ ↦ let ⟨e, _, he⟩ := mem_occSets_iff_exists_orderEmbedding.mp hB; ⟨e, he⟩,
     fun ⟨e, he⟩ ↦ ⟨_, mem_occSets_iff_exists_orderEmbedding.mpr ⟨e, rfl, he⟩⟩⟩

/-- Any length-1 pattern is contained in `π : Equiv.Perm (Fin n)` iff `1 ≤ n`. -/
theorem containsPerm_one_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin 1)) :
    ContainsPerm π v ↔ 1 ≤ n := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hn ↦ ⟨{⟨0, hn⟩}, mem_occSets_iff.mpr ⟨by simp,
    Equiv.ext fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
  have hcard := card_of_mem_occSets hB
  have hle : B.card ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n); omega

/-- Every permutation contains itself as a pattern. -/
theorem ContainsPerm.refl {n : ℕ} (π : Equiv.Perm (Fin n)) : ContainsPerm π π := by simp

/-- Pattern containment `ContainsPerm` is transitive. -/
theorem ContainsPerm.trans {n d l : ℕ} {π : Equiv.Perm (Fin n)} {v : Equiv.Perm (Fin d)}
    {w : Equiv.Perm (Fin l)} (hπv : ContainsPerm π v) (hvw : ContainsPerm v w) :
    ContainsPerm π w :=
  let ⟨e, he⟩ := (containsPerm_iff_exists_orderEmbedding π v).mp hπv
  let ⟨B, hB⟩ := hvw
  ⟨B.map e.toEmbedding, map_mem_occSets_of_isOrderIsomorphic he hB⟩

/-- Every permutation `π` contains the reduced pattern `redSubperm π A` of each index subset `A`. -/
theorem containsPerm_redSubperm {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    ContainsPerm π (redSubperm π A) := ⟨A, mem_occSets_iff.mpr ⟨rfl, rfl⟩⟩

private theorem orderEmb_subset_subseq_eq {n d : ℕ} (π : Equiv.Perm (Fin n))
    {A : Finset (Fin n)} (f : Fin d ↪o Fin n) (hfA : ∀ p, f p ∈ A) :
    ∃ g : Fin d ↪o Fin A.card, (subseq π A) ∘ g = π ∘ f := by
  let g0 : Fin d → Fin A.card := fun p ↦ (A.orderIsoOfFin rfl).symm ⟨f p, hfA p⟩
  have hg0 : StrictMono g0 := fun p q hpq ↦ (A.orderIsoOfFin rfl).symm.strictMono
    (show (⟨f p, _⟩ : A) < ⟨f q, _⟩ from f.strictMono hpq)
  refine ⟨OrderEmbedding.ofStrictMono g0 hg0, funext fun p ↦ congrArg π ?_⟩
  rw [OrderEmbedding.coe_ofStrictMono, PatternPerm.enumFinset_eq_orderEmbOfFin A]
  change ((A.orderIsoOfFin rfl (g0 p) : A) : Fin n) = f p; simp [g0]

/-- If `A ⊆ B`, then `redSubperm v B` contains `redSubperm v A`. -/
theorem containsPerm_redSubperm_of_subset {d : ℕ} (v : Equiv.Perm (Fin d))
    {A B : Finset (Fin d)} (hAB : A ⊆ B) :
    ContainsPerm (redSubperm v B) (redSubperm v A) := by
  obtain ⟨g, hg⟩ := orderEmb_subset_subseq_eq v (PatternPerm.enumFinset A)
    fun k ↦ hAB (PatternPerm.enumFinset_mem A k)
  exact (containsPerm_iff_exists_orderEmbedding _ _).mpr
    ⟨g, ((isOrderIsomorphic_redSubperm v B).comp g).trans
      (hg.symm ▸ (isOrderIsomorphic_redSubperm v A).symm)⟩

/-- Monotonicity of `ContainsPerm` on reduced subpermutations along `A ⊆ B`. -/
theorem ContainsPerm.redSubperm_subset {d l : ℕ} {v : Equiv.Perm (Fin d)} {u : Equiv.Perm (Fin l)}
    {A B : Finset (Fin d)} (hAB : A ⊆ B) (hAu : ContainsPerm (redSubperm v A) u) :
    ContainsPerm (redSubperm v B) u := (containsPerm_redSubperm_of_subset v hAB).trans hAu

/-- If `π` contains `redSubperm v B` and `A ⊆ B`, then `π` also contains `redSubperm v A`. -/
theorem ContainsPerm.of_redSubperm_subset {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {A B : Finset (Fin d)} (hAB : A ⊆ B)
    (hπB : ContainsPerm π (redSubperm v B)) : ContainsPerm π (redSubperm v A) :=
  hπB.trans (containsPerm_redSubperm_of_subset v hAB)

/-- For `0 < d`, `ContainsPerm π v` agrees with `Equiv.Perm.ContainsPattern`. -/
theorem containsPerm_iff_containsPattern {n d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) :
    ContainsPerm π v ↔ π.ContainsPattern (PatternPerm.ofPerm hd v) :=
  (containsPerm_iff_exists_orderEmbedding π v).trans
    (Equiv.Perm.containsPattern_iff_exists_orderEmbedding π (PatternPerm.ofPerm hd v)).symm

/-- For `0 < d`, `AvoidsPerm π v` agrees with `Equiv.Perm.AvoidsPattern`. -/
theorem avoidsPerm_iff_avoidsPattern {n d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) :
    AvoidsPerm π v ↔ π.AvoidsPattern (PatternPerm.ofPerm hd v) := by
  rw [← not_containsPerm_iff_avoidsPerm, containsPerm_iff_containsPattern hd,
    Equiv.Perm.avoidsPattern_iff]

/-- The subsequence `π(A)` avoids the pattern `v` when `red(π(A))` avoids `v`. -/
def subseqAvoids {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (A : Finset (Fin n)) : Prop := AvoidsPerm (redSubperm π A) v

/-- Computable decidability of `subseqAvoids`. -/
instance instDecidableSubseqAvoids {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (A : Finset (Fin n)) : Decidable (subseqAvoids π v A) :=
  inferInstanceAs (Decidable (AvoidsPerm (redSubperm π A) v))

theorem subseqAvoids_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (A : Finset (Fin n)) : subseqAvoids π v A ↔ AvoidsPerm (redSubperm π A) v := Iff.rfl

private theorem containsPerm_redSubperm_iff_exists_subset {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (A : Finset (Fin n)) :
    ContainsPerm (redSubperm π A) v ↔ ∃ B ∈ occSets π v, B ⊆ A := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C.map (PatternPerm.enumFinset A).toEmbedding,
    map_mem_occSets_of_isOrderIsomorphic (isOrderIsomorphic_redSubperm π A).symm hC,
    fun x hx ↦ let ⟨k, _, hk⟩ := Finset.mem_map.mp hx; hk ▸ PatternPerm.enumFinset_mem A k⟩, ?_⟩
  rintro ⟨B, hB, hBA⟩
  rcases mem_occSets_iff_exists_orderEmbedding.mp hB with ⟨f, rfl, hf⟩
  obtain ⟨g, hg⟩ := orderEmb_subset_subseq_eq π f
    fun p ↦ hBA (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩)
  exact (containsPerm_iff_exists_orderEmbedding _ _).mpr
    ⟨g, ((isOrderIsomorphic_redSubperm π A).comp g).trans (hg.symm ▸ hf)⟩

@[simp, grind =] theorem subseqAvoids_iff_forall_not_subset {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} {A : Finset (Fin n)} :
    subseqAvoids π v A ↔ ∀ B ∈ occSets π v, ¬ B ⊆ A := by
  rw [subseqAvoids_def, ← not_containsPerm_iff_avoidsPerm,
    containsPerm_redSubperm_iff_exists_subset]; push Not; rfl

/-- Subsequence avoidance is antitone in `A`: if `A ⊆ B` and `π(B)` avoids `v`, then `π(A)` avoids
`v`. -/
theorem subseqAvoids_anti {n d : ℕ} {π : Equiv.Perm (Fin n)} {v : Equiv.Perm (Fin d)}
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hB : subseqAvoids π v B) : subseqAvoids π v A := by
  rw [subseqAvoids_iff_forall_not_subset] at hB ⊢
  exact fun C hC hCA ↦ hB C hC (hCA.trans hAB)

/-- Any subsequence on fewer than `d` positions avoids every pattern of length `d`. -/
theorem subseqAvoids_of_card_lt {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    {A : Finset (Fin n)} (hA : A.card < d) : subseqAvoids π v A :=
  occSets_of_gt (redSubperm π A) v hA

/-- Whenever `d ≤ |A|`, there exists `π : Equiv.Perm (Fin n)` with `¬ subseqAvoids π v A`. -/
theorem exists_perm_not_subseqAvoids_of_le_card {n d : ℕ} (v : Equiv.Perm (Fin d))
    {A : Finset (Fin n)} (hA : d ≤ A.card) :
    ∃ π : Equiv.Perm (Fin n), ¬ subseqAvoids π v A := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hA
  let f : Fin d ≃ {x // x ∈ B} := (B.orderIsoOfFin hB).toEquiv
  refine ⟨v.extendDomain f, ?_⟩; rw [subseqAvoids_iff_forall_not_subset]; push Not
  refine ⟨B, mem_occSets_iff_exists_orderEmbedding.mpr
    ⟨B.orderEmbOfFin hB, Finset.map_orderEmbOfFin_univ B hB, fun p q ↦ ?_⟩, hBA⟩
  change (v.extendDomain f) (f p) < (v.extendDomain f) (f q) ↔ v p < v q
  rw [Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image]
  exact (B.orderEmbOfFin hB).lt_iff_lt

/-- Whenever `d ≤ |A|`, for every `π : Equiv.Perm (Fin n)` there exists `v : Equiv.Perm (Fin d)`
with `¬ subseqAvoids π v A`. -/
theorem exists_pattern_not_subseqAvoids_of_le_card {n d : ℕ} (π : Equiv.Perm (Fin n))
    {A : Finset (Fin n)} (hA : d ≤ A.card) :
    ∃ v : Equiv.Perm (Fin d), ¬ subseqAvoids π v A := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hA
  refine ⟨redSubpermOfCard π B hB, ?_⟩; rw [subseqAvoids_iff_forall_not_subset]; push Not
  exact ⟨B, mem_occSets_iff.mpr ⟨hB, rfl⟩, hBA⟩

end OccurrencesAndContainment

section EnumerationAndPartitions

/-- The set `F_r^v(S_n)` of permutations in `S_n` containing the pattern `v` exactly `r` times. -/
def permsWithOccCount (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d)) (r : ℕ) :
    Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ occCount π v = r
/-- The cardinality `f_r^v(S_n) = #F_r^v(S_n)`. -/
def cardPermsWithOccCount (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d)) (r : ℕ) : ℕ :=
  (permsWithOccCount n v r).card

theorem permsWithOccCount_def (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d)) (r : ℕ) :
    permsWithOccCount n v r = Finset.univ.filter (fun π ↦ occCount π v = r) := rfl
theorem cardPermsWithOccCount_def (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d)) (r : ℕ) :
    cardPermsWithOccCount n v r = (permsWithOccCount n v r).card := rfl
@[simp, grind =] theorem mem_permsWithOccCount_iff {n d : ℕ} {v : Equiv.Perm (Fin d)} {r : ℕ}
    {π : Equiv.Perm (Fin n)} : π ∈ permsWithOccCount n v r ↔ occCount π v = r := by
  simp [permsWithOccCount]
theorem mem_permsWithOccCount_zero_iff {n d : ℕ} {v : Equiv.Perm (Fin d)}
    {π : Equiv.Perm (Fin n)} : π ∈ permsWithOccCount n v 0 ↔ AvoidsPerm π v := by
  rw [mem_permsWithOccCount_iff, avoidsPerm_iff_occCount_eq_zero]

/-- The set `C_d(π)` of patterns `v ∈ S_d` that occur in `π`. -/
def containedPatterns (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin d)) :=
  Finset.univ.filter fun v ↦ ContainsPerm π v
/-- The cardinality `c_d(π) = #C_d(π)`. -/
def cardContainedPatterns (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (containedPatterns d π).card

theorem containedPatterns_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    containedPatterns d π = Finset.univ.filter (fun v ↦ ContainsPerm π v) := rfl
theorem cardContainedPatterns_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    cardContainedPatterns d π = (containedPatterns d π).card := rfl
@[simp, grind =] theorem mem_containedPatterns_iff {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {v : Equiv.Perm (Fin d)} : v ∈ containedPatterns d π ↔ ContainsPerm π v := by
  simp [containedPatterns]

/-- Whenever `d ≤ n`, every permutation `π ∈ S_n` contains at least one pattern of length `d`. -/
theorem containedPatterns_nonempty_of_le {n d : ℕ} (π : Equiv.Perm (Fin n)) (hdn : d ≤ n) :
    (containedPatterns d π).Nonempty := by
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
    (by simpa using hdn : d ≤ (Finset.univ : Finset (Fin n)).card)
  exact ⟨redSubpermOfCard π B hB, mem_containedPatterns_iff.mpr ⟨B, mem_occSets_iff.mpr ⟨hB, rfl⟩⟩⟩

/-- Whenever `d ≤ n`, `0 < c_d(π)`. -/
theorem cardContainedPatterns_pos_of_le {n d : ℕ} (π : Equiv.Perm (Fin n)) (hdn : d ≤ n) :
    0 < cardContainedPatterns d π := Finset.card_pos.mpr (containedPatterns_nonempty_of_le π hdn)

@[simp, grind =] theorem containedPatterns_of_gt {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hdn : n < d) : containedPatterns d π = ∅ := by ext v; simp [occSets_of_gt π v hdn]
@[simp, grind =] theorem cardContainedPatterns_of_gt {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hdn : n < d) : cardContainedPatterns d π = 0 := by
  simp [cardContainedPatterns, containedPatterns_of_gt π hdn]

/-- For `1 ≤ n`, `C_1(π)` is all of `S_1`. -/
theorem containedPatterns_one_eq_univ {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    containedPatterns 1 π = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun v ↦
    mem_containedPatterns_iff.mpr ((containsPerm_one_iff π v).mpr hn)

/-- For `1 ≤ n`, `c_1(π) = 1`. -/
theorem cardContainedPatterns_one {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    cardContainedPatterns 1 π = 1 := by
  rw [cardContainedPatterns_def, containedPatterns_one_eq_univ π hn, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]; rfl

/-- For `d ≤ n`, the identity permutation in `S_n` contains only the identity pattern in `S_d`. -/
theorem containedPatterns_one_perm {n d : ℕ} (hdn : d ≤ n) :
    containedPatterns d (1 : Equiv.Perm (Fin n)) = {1} := by
  ext v; rw [mem_containedPatterns_iff, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · rcases (containsPerm_iff_exists_orderEmbedding _ _).mp hv with ⟨e, he⟩
    exact (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun p q ↦ by
      simpa [Function.comp_apply] using (e.lt_iff_lt.symm.trans (he p q))).symm
  · subst h; rw [containsPerm_iff_occCount_pos, occCount_one_one]; exact Nat.choose_pos hdn

theorem cardContainedPatterns_one_perm {n d : ℕ} (hdn : d ≤ n) :
    cardContainedPatterns d (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [cardContainedPatterns_def, containedPatterns_one_perm hdn, Finset.card_singleton]

/-- `[d]_l` is partitioned by `occSets v w` as `w` ranges over `containedPatterns l v`. -/
theorem powersetCard_eq_biUnion_containedPatterns {d l : ℕ} (v : Equiv.Perm (Fin d)) :
    (Finset.univ : Finset (Fin d)).powersetCard l =
      (containedPatterns l v).biUnion (occSets v) := by
  ext B; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
    mem_containedPatterns_iff]
  exact ⟨fun hB ↦ ⟨redSubpermOfCard v B hB, ⟨B, mem_occSets_iff.mpr ⟨hB, rfl⟩⟩,
      mem_occSets_iff.mpr ⟨hB, rfl⟩⟩, fun ⟨_, _, hBw⟩ ↦ card_of_mem_occSets hBw⟩

/-- Disjoint-union form of the partition of `[d]_l` across `containedPatterns l v`. -/
theorem disjiUnion_containedPatterns_occSets {d l : ℕ} (v : Equiv.Perm (Fin d)) :
    (containedPatterns l v).disjiUnion (occSets v) (pairwiseDisjoint_occSets v _) =
      (Finset.univ : Finset (Fin d)).powersetCard l := by
  rw [Finset.disjiUnion_eq_biUnion, ← powersetCard_eq_biUnion_containedPatterns]

/-- Summing `occCount v w` over `w ∈ containedPatterns l v` equals `d.choose l`. -/
theorem sum_containedPatterns_occCount_eq_choose {d l : ℕ} (v : Equiv.Perm (Fin d)) :
    (∑ w ∈ containedPatterns l v, occCount v w) = d.choose l := by
  have hcard := congrArg Finset.card (powersetCard_eq_biUnion_containedPatterns (l := l) v)
  rw [Finset.card_biUnion (pairwiseDisjoint_occSets v _)] at hcard
  simpa [occCount, Finset.card_powersetCard] using hcard.symm

/-- The set `F_ℬ^v(S_n)` of permutations `π ∈ S_n` whose occurrence set `ℬ_π(v)` equals `ℬ`. -/
def permsWithOccSet (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d))
    (ℬ : Finset (Finset (Fin n))) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ occSets π v = ℬ
/-- The cardinality `f_ℬ^v(S_n) = #F_ℬ^v(S_n)`. -/
def cardPermsWithOccSet (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d))
    (ℬ : Finset (Finset (Fin n))) : ℕ := (permsWithOccSet n v ℬ).card

theorem permsWithOccSet_def (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d))
    (ℬ : Finset (Finset (Fin n))) :
    permsWithOccSet n v ℬ = Finset.univ.filter (fun π ↦ occSets π v = ℬ) := rfl
theorem cardPermsWithOccSet_def (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d))
    (ℬ : Finset (Finset (Fin n))) :
    cardPermsWithOccSet n v ℬ = (permsWithOccSet n v ℬ).card := rfl
@[simp, grind =] theorem mem_permsWithOccSet_iff {n d : ℕ} {v : Equiv.Perm (Fin d)}
    {ℬ : Finset (Finset (Fin n))} {π : Equiv.Perm (Fin n)} :
    π ∈ permsWithOccSet n v ℬ ↔ occSets π v = ℬ := by simp [permsWithOccSet]
@[simp, grind =] theorem permsWithOccSet_empty {n d : ℕ} (v : Equiv.Perm (Fin d)) :
    permsWithOccSet n v ∅ = permsWithOccCount n v 0 := by
  ext π; simp [Finset.card_eq_zero, occCount]

/-- Set-level decomposition of `S_n` into `F_0^v(S_n)` and the families `F_ℬ^v(S_n)` indexed by
nonempty `r`-subsets `ℬ` of `[n]_d` for `1 ≤ r ≤ n.choose d`. -/
theorem univ_eq_permsWithOccCount_zero_union_biUnion (n : ℕ) {d : ℕ} (v : Equiv.Perm (Fin d)) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      permsWithOccCount n v 0 ∪ (Finset.Icc 1 (n.choose d)).biUnion fun r ↦
        (((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard r).biUnion
          (permsWithOccSet n v) := by
  ext π; simp only [Finset.mem_univ, Finset.mem_union, mem_permsWithOccCount_iff,
    Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, mem_permsWithOccSet_iff, true_iff]
  exact (eq_or_ne (occCount π v) 0).elim Or.inl fun h0 ↦
    Or.inr ⟨occCount π v, ⟨Nat.pos_of_ne_zero h0, occCount_le_choose π v⟩,
      occSets π v, ⟨occSets_subset_powersetCard π v, rfl⟩, rfl⟩

/-- Product-grouping identity over `S_n`: for any commutative monoid `M` and `ψ` with `ψ ∅ = 1`,
`∏_{π ∈ S_n} ψ(ℬ_π(v))` groups by `r = #ℬ ∈ {1, ..., C(n, d)}` and `r`-element families
`ℬ ⊆ [n]_d` with multiplicity `f_ℬ^v(S_n)`. -/
theorem prod_occSets_eq_prod_Icc_powersetCard {M : Type*} [CommMonoid M] (n : ℕ) {d : ℕ}
    (v : Equiv.Perm (Fin d)) (ψ : Finset (Finset (Fin n)) → M) (hψ : ψ ∅ = 1) :
    (∏ π : Equiv.Perm (Fin n), ψ (occSets π v)) =
      ∏ r ∈ Finset.Icc 1 (n.choose d),
        ∏ ℬ ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard r,
          ψ ℬ ^ cardPermsWithOccSet n v ℬ := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
  have hPcard : P.card = n.choose d := by simp [P, Finset.card_powersetCard]
  have hstep1 : (∏ π : Equiv.Perm (Fin n), ψ (occSets π v)) =
      ∏ ℬ ∈ P.powerset, ψ ℬ ^ cardPermsWithOccSet n v ℬ := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) ↦ occSets π v)
      (t := P.powerset) (fun π _ ↦ Finset.mem_powerset.mpr (occSets_subset_powersetCard π v))]
    refine Finset.prod_congr rfl fun ℬ _ ↦ ?_
    change (∏ π ∈ permsWithOccSet n v ℬ, ψ (occSets π v)) = ψ ℬ ^ cardPermsWithOccSet n v ℬ
    exact (Finset.prod_congr rfl fun π hπ ↦ by rw [mem_permsWithOccSet_iff.mp hπ]).trans
      (by simp [cardPermsWithOccSet])
  have hstep2 : (∏ ℬ ∈ P.powerset, ψ ℬ ^ cardPermsWithOccSet n v ℬ) =
      ∏ r ∈ Finset.Iic P.card, ∏ ℬ ∈ P.powersetCard r, ψ ℬ ^ cardPermsWithOccSet n v ℬ := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic P.card)
      (fun ℬ hℬ ↦ Finset.mem_Iic.mpr (Finset.card_le_card (Finset.mem_powerset.mp hℬ)))]
    refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext ℬ; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  have hIic : Finset.Iic P.card = insert 0 (Finset.Icc 1 P.card) := by
    ext r; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hstep1, ← hPcard, hstep2, hIic, Finset.prod_insert (by simp)]; simp [hψ, P]

/-- The set `F_0^{w|u}(S_n)` of permutations in `S_n` avoiding `w` while containing `u`. -/
def permsAvoidsContaining (n : ℕ) {d₁ d₂ : ℕ} (w : Equiv.Perm (Fin d₁))
    (u : Equiv.Perm (Fin d₂)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ AvoidsPerm π w ∧ ContainsPerm π u
/-- The cardinality `f_0^{w|u}(S_n) = #F_0^{w|u}(S_n)`. -/
def cardPermsAvoidsContaining (n : ℕ) {d₁ d₂ : ℕ} (w : Equiv.Perm (Fin d₁))
    (u : Equiv.Perm (Fin d₂)) : ℕ := (permsAvoidsContaining n w u).card

theorem permsAvoidsContaining_def (n : ℕ) {d₁ d₂ : ℕ} (w : Equiv.Perm (Fin d₁))
    (u : Equiv.Perm (Fin d₂)) : permsAvoidsContaining n w u =
      Finset.univ.filter (fun π ↦ AvoidsPerm π w ∧ ContainsPerm π u) := rfl
theorem cardPermsAvoidsContaining_def (n : ℕ) {d₁ d₂ : ℕ} (w : Equiv.Perm (Fin d₁))
    (u : Equiv.Perm (Fin d₂)) :
    cardPermsAvoidsContaining n w u = (permsAvoidsContaining n w u).card := rfl
@[simp, grind =] theorem mem_permsAvoidsContaining_iff {n d₁ d₂ : ℕ} {w : Equiv.Perm (Fin d₁)}
    {u : Equiv.Perm (Fin d₂)} {π : Equiv.Perm (Fin n)} :
    π ∈ permsAvoidsContaining n w u ↔ AvoidsPerm π w ∧ ContainsPerm π u := by
  simp [permsAvoidsContaining]

/-- No permutation of `Fin 0` can contain a nonempty pattern `u` (`0 < d₂`). -/
theorem cardPermsAvoidsContaining_zero_of_pos {d₁ d₂ : ℕ} (w : Equiv.Perm (Fin d₁))
    (u : Equiv.Perm (Fin d₂)) (hu : 0 < d₂) : cardPermsAvoidsContaining 0 w u = 0 := by
  rw [cardPermsAvoidsContaining_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ; rcases mem_permsAvoidsContaining_iff.mp hπ with ⟨_, hcont⟩
  rw [containsPerm_def, occSets_of_gt π u hu] at hcont; exact Finset.not_nonempty_empty hcont

/-- A maximal strictly increasing chain `∅ = A 0 ⊂ A 1 ⊂ ⋯ ⊂ A d = Finset.univ` of subsets of
`Fin d`. -/
def IsSubsetChain (d : ℕ) (A : ℕ → Finset (Fin d)) : Prop :=
  A 0 = ∅ ∧ A d = Finset.univ ∧ ∀ i < d, A i ⊂ A (i + 1)

theorem isSubsetChain_def (d : ℕ) (A : ℕ → Finset (Fin d)) :
    IsSubsetChain d A ↔ A 0 = ∅ ∧ A d = Finset.univ ∧ ∀ i < d, A i ⊂ A (i + 1) := Iff.rfl
@[simp, grind =] theorem isSubsetChain_iff {d : ℕ} {A : ℕ → Finset (Fin d)} :
    IsSubsetChain d A ↔ A 0 = ∅ ∧ A d = Finset.univ ∧ ∀ i < d, A i ⊂ A (i + 1) := Iff.rfl

/-- Computable decidability of `IsSubsetChain`. -/
instance instDecidableIsSubsetChain (d : ℕ) (A : ℕ → Finset (Fin d)) :
    Decidable (IsSubsetChain d A) :=
  decidable_of_iff (A 0 = ∅ ∧ A d = Finset.univ ∧ ∀ i ∈ List.range d, A i ⊂ A (i + 1))
    ⟨fun ⟨h0, hd, hlt⟩ ↦ ⟨h0, hd, fun i hi ↦ hlt i (List.mem_range.mpr hi)⟩,
     fun ⟨h0, hd, hlt⟩ ↦ ⟨h0, hd, fun i hi ↦ hlt i (List.mem_range.mp hi)⟩⟩

/-- Strict monotonicity of a subset chain on `{0, ..., d}`. -/
theorem IsSubsetChain.strictMonoOn {d : ℕ} {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A)
    {i j : ℕ} (hij : i < j) (hjd : j ≤ d) : A i ⊂ A j := by
  induction j with
  | zero => omega
  | succ k ih =>
    exact (Nat.lt_succ_iff_lt_or_eq.mp hij).elim
      (fun hlt ↦ (ih hlt (by omega)).trans (hA.2.2 k (by omega)))
      fun heq ↦ heq ▸ hA.2.2 i (by omega)

/-- Monotonicity of a subset chain on `{0, ..., d}`. -/
theorem IsSubsetChain.mono {d : ℕ} {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A)
    {i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d) : A i ⊆ A j :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ Finset.Subset.rfl) fun hlt ↦
    (hA.strictMonoOn hlt hjd).subset

/-- Every level `A i` (`i ≤ d`) of a subset chain has cardinality `i`. -/
theorem IsSubsetChain.card_eq {d : ℕ} {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A)
    (i : ℕ) (hi : i ≤ d) : (A i).card = i := by
  have hadd : ∀ k m, m + k ≤ d → (A m).card + k ≤ (A (m + k)).card := by
    intro k; induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hmk; have h1 := ih m (by omega)
      have h2 := Finset.card_lt_card (hA.2.2 (m + k) (by omega))
      rw [show m + (k + 1) = m + k + 1 by omega]; omega
  have hlo : i ≤ (A i).card := by simpa [hA.1] using hadd i 0 (by omega)
  have hhi : (A i).card + (d - i) ≤ d := by
    have hd := hadd (d - i) i (by omega)
    rw [show i + (d - i) = d by omega, hA.2.1, Finset.card_univ, Fintype.card_fin] at hd; exact hd
  omega

private theorem containsPerm_redSubperm_univ_iff {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : ContainsPerm π (redSubperm v Finset.univ) ↔ ContainsPerm π v := by
  refine ⟨fun h ↦ h.trans ?_, fun h ↦ h.trans (containsPerm_redSubperm v Finset.univ)⟩
  have hcard : (Finset.univ : Finset (Fin d)).card = d := Finset.card_fin d
  exact (containsPerm_iff_exists_orderEmbedding _ _).mpr
    ⟨(Fin.castOrderIso hcard.symm).toOrderEmbedding,
      ((isOrderIsomorphic_redSubperm v Finset.univ).comp
        (Fin.castOrderIso hcard.symm).toOrderEmbedding).trans
        ((redSubpermOfCard_eq_iff hcard).mp (redSubpermOfCard_univ v hcard))⟩

private theorem containsPerm_of_card_eq_one {n k : ℕ} (π : Equiv.Perm (Fin n))
    (w : Equiv.Perm (Fin k)) (hk : k = 1) : ContainsPerm π w ↔ 1 ≤ n := by
  subst hk; exact containsPerm_one_iff π w
private theorem containsPerm_of_card_eq_zero {n k : ℕ} (π : Equiv.Perm (Fin n))
    (w : Equiv.Perm (Fin k)) (hk : k = 0) : ContainsPerm π w := by subst hk; simp

/-- Pairwise disjointness of `F_0^{v^l | v^{l-1}}(S_n)` across `l ∈ {2, ..., d}` for any subset
chain `A` of `Fin d`. -/
theorem pairwiseDisjoint_permsAvoidsContaining_of_isSubsetChain (n : ℕ) {d : ℕ}
    (v : Equiv.Perm (Fin d)) {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A) :
    (Finset.Icc 2 d : Set ℕ).PairwiseDisjoint
      (fun l ↦ permsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1)))) := by
  have haux : ∀ {l₁ l₂ : ℕ}, l₁ ∈ Finset.Icc 2 d → l₂ ∈ Finset.Icc 2 d → l₁ < l₂ →
      Disjoint (permsAvoidsContaining n (redSubperm v (A l₁)) (redSubperm v (A (l₁ - 1))))
        (permsAvoidsContaining n (redSubperm v (A l₂)) (redSubperm v (A (l₂ - 1)))) := by
    intro l₁ l₂ hl₁ hl₂ hlt; rw [Finset.mem_Icc] at hl₁ hl₂
    refine Finset.disjoint_left.mpr fun π hπ₁ hπ₂ ↦ ?_
    rcases mem_permsAvoidsContaining_iff.mp hπ₁ with ⟨hAvoid₁, _⟩
    rcases mem_permsAvoidsContaining_iff.mp hπ₂ with ⟨_, hCont₂⟩
    exact (not_containsPerm_iff_avoidsPerm _ _).mpr hAvoid₁
      (hCont₂.of_redSubperm_subset (hA.mono (by omega) (by omega)))
  intro l₁ hl₁ l₂ hl₂ hne
  exact (lt_trichotomy l₁ l₂).elim (haux hl₁ hl₂) fun h ↦
    h.elim (fun h ↦ absurd h hne) fun hgt ↦ (haux hl₂ hl₁ hgt).symm

/-- For `1 ≤ n` and any subset chain `A` of `Fin d`, `F_0^v(S_n)` decomposes as the union of
`F_0^{v^l | v^{l-1}}(S_n)` over `l ∈ {2, ..., d}`. -/
theorem biUnion_permsAvoidsContaining_eq_permsWithOccCount_zero {n d : ℕ} (hn : 1 ≤ n)
    (v : Equiv.Perm (Fin d)) {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A) :
    (Finset.Icc 2 d).biUnion
        (fun l ↦ permsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1)))) =
      permsWithOccCount n v 0 := by
  ext π; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_permsAvoidsContaining_iff,
    mem_permsWithOccCount_zero_iff]
  refine ⟨fun ⟨l, _, hAvoid, _⟩ ↦ ?_, fun hAvoid ↦ ?_⟩
  · rw [← not_containsPerm_iff_avoidsPerm] at hAvoid ⊢
    exact fun hπv ↦ hAvoid (hπv.trans (containsPerm_redSubperm v (A l)))
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact False.elim ((not_containsPerm_iff_avoidsPerm _ _).mpr hAvoid (by simp))
    · have hAd : AvoidsPerm π (redSubperm v (A d)) := by
        rw [hA.2.1, ← not_containsPerm_iff_avoidsPerm, containsPerm_redSubperm_univ_iff]
        exact (not_containsPerm_iff_avoidsPerm _ _).mpr hAvoid
      have hex : ∃ l, l ≤ d ∧ AvoidsPerm π (redSubperm v (A l)) := ⟨d, le_rfl, hAd⟩
      classical
      let l := Nat.find hex
      have hl_spec : l ≤ d ∧ AvoidsPerm π (redSubperm v (A l)) := Nat.find_spec hex
      have hl_ne_zero : l ≠ 0 := fun hl0 ↦
        (not_containsPerm_iff_avoidsPerm _ _).mpr (hl0 ▸ hl_spec.2)
          (containsPerm_of_card_eq_zero π _ (hA.card_eq 0 (Nat.zero_le d)))
      have hl_ne_one : l ≠ 1 := fun hl1 ↦
        (not_containsPerm_iff_avoidsPerm _ _).mpr (hl1 ▸ hl_spec.2)
          ((containsPerm_of_card_eq_one π _ (hA.card_eq 1 hd_pos)).mpr hn)
      have hl_ge_two : 2 ≤ l := by omega
      have hmin := Nat.find_min hex (m := l - 1) (by omega)
      exact ⟨l, ⟨hl_ge_two, hl_spec.1⟩, hl_spec.2,
        (not_avoidsPerm_iff_containsPerm _ _).mp fun hAv ↦ hmin ⟨by omega, hAv⟩⟩

/-- Cardinality corollary of the chain avoidance partition of `F_0^v(S_n)`. -/
theorem sum_cardPermsAvoidsContaining_eq_cardPermsWithOccCount_zero {n d : ℕ} (hn : 1 ≤ n)
    (v : Equiv.Perm (Fin d)) {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A) :
    (∑ l ∈ Finset.Icc 2 d,
      cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1)))) =
      cardPermsWithOccCount n v 0 := by
  have hcard := congrArg Finset.card
    (biUnion_permsAvoidsContaining_eq_permsWithOccCount_zero hn v hA)
  rwa [Finset.card_biUnion (pairwiseDisjoint_permsAvoidsContaining_of_isSubsetChain n v hA)]
    at hcard

end EnumerationAndPartitions

section ConcreteExamples

/-- Construct a permutation in `Equiv.Perm (Fin n)` from a duplicate-free 1-based list `L` of
length `n` with entries in `{1, ..., n}`. Computable so concrete examples reduce by `decide`. -/
def permOfOneLine {n : ℕ} (L : List ℕ) (hlen : L.length = n)
    (hmem : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) (hnodup : L.Nodup) : Equiv.Perm (Fin n) :=
  if hn : L = [] then (finCongr (by rw [← hlen, hn]; rfl : 0 = n)).permCongr 1
  else (finCongr hlen).permCongr
    (PatternPerm.ofList L hn (fun x hx ↦ hlen.symm ▸ hmem x hx) hnodup).perm

@[simp, grind =] theorem val_permOfOneLine_apply {n : ℕ} (L : List ℕ) (hlen : L.length = n)
    (hmem : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) (hnodup : L.Nodup) (i : Fin n) :
    (permOfOneLine L hlen hmem hnodup i).val = L[i.val]'(by omega) - 1 := by
  subst hlen; simp only [permOfOneLine]; split_ifs with hn
  · exact Fin.elim0 (by rw [hn] at i; exact i)
  · exact PatternPerm.val_perm_ofList L hn hmem hnodup i

/-- The permutation `1` in `S_1`. -/
def perm1 : Equiv.Perm (Fin 1) := permOfOneLine [1] rfl (by decide) (by decide)
/-- The inversion pattern `21` in `S_2`. -/
def perm21 : Equiv.Perm (Fin 2) := permOfOneLine [2, 1] rfl (by decide) (by decide)
/-- The identity pattern `123` in `S_3`. -/
def perm123 : Equiv.Perm (Fin 3) := permOfOneLine [1, 2, 3] rfl (by decide) (by decide)
/-- The pattern `132` in `S_3`. -/
def perm132 : Equiv.Perm (Fin 3) := permOfOneLine [1, 3, 2] rfl (by decide) (by decide)
/-- The pattern `213` in `S_3`. -/
def perm213 : Equiv.Perm (Fin 3) := permOfOneLine [2, 1, 3] rfl (by decide) (by decide)
/-- The identity permutation `1234` in `S_4`. -/
def perm1234 : Equiv.Perm (Fin 4) := permOfOneLine [1, 2, 3, 4] rfl (by decide) (by decide)
/-- The permutation `1324` in `S_4`. -/
def perm1324 : Equiv.Perm (Fin 4) := permOfOneLine [1, 3, 2, 4] rfl (by decide) (by decide)
/-- The pattern `2143` in `S_4`. -/
def perm2143 : Equiv.Perm (Fin 4) := permOfOneLine [2, 1, 4, 3] rfl (by decide) (by decide)
/-- The permutation `12435` in `S_5`. -/
def perm12435 : Equiv.Perm (Fin 5) := permOfOneLine [1, 2, 4, 3, 5] rfl (by decide) (by decide)
/-- The pattern `32154` in `S_5`. -/
def perm32154 : Equiv.Perm (Fin 5) := permOfOneLine [3, 2, 1, 5, 4] rfl (by decide) (by decide)
/-- The permutation `143265` in `S_6`. -/
def perm143265 : Equiv.Perm (Fin 6) := permOfOneLine [1, 4, 3, 2, 6, 5] rfl (by decide) (by decide)

/-- The word `284` reduces to the permutation `132` in `S_3`. -/
theorem redTuple_word284 :
    redTuple (![2, 8, 4] : Fin 3 → ℕ) (by decide) = perm132 := by decide

/-- For `v = 21` and `π = 12435`, `occSets π v = {{2, 3}}` (`{3, 4}` in 1-based indexing). -/
theorem occSets_perm12435_perm21 : occSets perm12435 perm21 = {{2, 3}} := by decide
/-- `12435` contains `21` exactly once. -/
theorem occCount_perm12435_perm21 : occCount perm12435 perm21 = 1 := by decide
/-- `12435` belongs to `F_1^{21}(S_5)`. -/
theorem perm12435_mem_permsWithOccCount : perm12435 ∈ permsWithOccCount 5 perm21 1 := by decide
/-- `C_3(1324) = {132, 123, 213}`. -/
theorem containedPatterns_three_perm1324 :
    containedPatterns 3 perm1324 = {perm132, perm123, perm213} := by decide
/-- `c_3(1324) = 3`. -/
theorem cardContainedPatterns_three_perm1324 : cardContainedPatterns 3 perm1324 = 3 := by decide
/-- `C_3(1234) = {123}`. -/
theorem containedPatterns_three_perm1234 : containedPatterns 3 perm1234 = {perm123} := by decide
/-- `c_3(1234) = 1`. -/
theorem cardContainedPatterns_three_perm1234 : cardContainedPatterns 3 perm1234 = 1 := by decide

/-- The 0-indexed subset chain `∅ ⊂ {1} ⊂ {1, 2} ⊂ {1, 2, 4} ⊂ {1, 2, 4, 5} ⊂ {1, 2, 3, 4, 5}
⊂ {0, 1, 2, 3, 4, 5}` of `Fin 6` (1-indexed `{2}, {2,3}, {2,3,5}, {2,3,5,6}, {2,3,4,5,6},
{1..6}`). -/
def exampleChain143265 : ℕ → Finset (Fin 6)
  | 0 => ∅ | 1 => {1} | 2 => {1, 2} | 3 => {1, 2, 4} | 4 => {1, 2, 4, 5}
  | 5 => {1, 2, 3, 4, 5} | _ => Finset.univ

/-- `exampleChain143265` is a maximal strictly increasing subset chain of `Fin 6`. -/
theorem isSubsetChain_exampleChain143265 : IsSubsetChain 6 exampleChain143265 := by decide

/-- At level `0`, the reduced subpermutation `v^0` of `v = 143265` along `exampleChain143265` is
the null permutation `ε ∈ S_0`. -/
theorem redSubpermOfCard_exampleChain143265_zero :
    redSubpermOfCard perm143265 (exampleChain143265 0) (by decide) =
      (1 : Equiv.Perm (Fin 0)) := by decide

/-- The reduced subpermutations `v^1, ..., v^6` of `v = 143265` along `exampleChain143265` equal
`1`, `21`, `213`, `2143`, `32154`, and `143265`. -/
theorem redSubpermOfCard_exampleChain143265 :
    redSubpermOfCard perm143265 (exampleChain143265 1) (by decide) = perm1 ∧
      redSubpermOfCard perm143265 (exampleChain143265 2) (by decide) = perm21 ∧
      redSubpermOfCard perm143265 (exampleChain143265 3) (by decide) = perm213 ∧
      redSubpermOfCard perm143265 (exampleChain143265 4) (by decide) = perm2143 ∧
      redSubpermOfCard perm143265 (exampleChain143265 5) (by decide) = perm32154 ∧
      redSubpermOfCard perm143265 (exampleChain143265 6) (by decide) = perm143265 := by decide

end ConcreteExamples

end Papers.arxiv_2210_12844
