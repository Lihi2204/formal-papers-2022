module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamaludin Dingle, "Optima and Simplicity in
   Nature", arXiv:2210.02564, https://arxiv.org/abs/2210.02564. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02564.ListEncodings
public import Papers.arxiv_2210_02564.RankComplexityBounds
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Vector.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.MeasurableSpace.List

import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.Symmetry
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Complexity of Discrete Configuration Sets and Typical Elements

Formalizes the algorithmic set-complexity bounds $K(\mathcal{X} \mid n)$ and $K(\mathcal{X})$ and
typical-element incompressibility results in Section 3 of Kamaludin Dingle's preprint *"Optima and
Simplicity in Nature"* (`arXiv:2210.02564`).

## Main declarations

- `{0,1}^n`: `canonicalWordEnum_stringsOfLength`, `wordListComplexityGivenNat_wordsOfLength_le`,
  `finsetWordComplexityGivenNat_stringsOfLength_le`, `wordListComplexity_wordsOfLength_le_two_log`,
  `finsetWordComplexity_stringsOfLength_le_two_log`, `uniformOn_stringsOfLength_singleton`,
  `uniformOn_stringsOfLength_incompressible`, `exists_mem_stringsOfLength_incompressible` (and
  unconditional variants).
- Binary strings: `nonemptyWordEnum`, `exists_nonemptyWordEnum_eq`,
  `funComplexity_nonemptyWordEnum_le`, `funComplexity_natToBits_le`.
- Graphs: `upperTriPairs`, `simpleGraphOfWord`, `wordOfSimpleGraph`, `simpleGraphEquivBits`,
  `card_simpleGraph`, `allSimpleGraphWords_complexityGivenNat_le`,
  `allSimpleGraphWords_complexity_le_two_log`, `allBoolVectors`,
  `allBoolVectors_listComplexityGivenNat_le`, `allBoolVectors_listComplexity_le_two_log`.
- Random $M$-subsets: `two_pow_mul_sub_le_choose`, `uniformOn_powersetCard_incompressible`,
  `exists_mem_powersetCard_incompressible`, `finsetWordComplexityGivenNat_le_of_mem_powersetCard`,
  `finsetWordComplexity_le_of_mem_powersetCard`, `card_filter_powersetCard_exists_compressible_le`,
  `uniformOn_powersetCard_forall_incompressible`.

## Source correspondence

Corresponds to Section 3 (`K(\mathcal{X} \mid n)` paragraph, lines 173-177 of
`PhysicsOptimaSimplicity.tex`) of `arXiv:2210.02564`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

open Computability Encodable InformationTheory MeasureTheory ProbabilityTheory

section FiniteUniformHelpers
private lemma real_uniformOn_eq_one_of_forall {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Finset Ω) (hs : s.Nonempty) (P : Ω → Prop)
    (hP : ∀ x ∈ s, P x) : (uniformOn (s : Set Ω)).real {x | P x} = 1 := by
  rw [measureReal_def, uniformOn_eq_one_of s.finite_toSet hs hP, ENNReal.toReal_one]

private lemma real_uniformOn_ge_one_sub_of_filter_card_le {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (s : Finset Ω) (hs : s.Nonempty)
    (P : Ω → Prop) [DecidablePred P] {bad : ℕ} (hbad : (s.filter (fun x ↦ ¬ P x)).card ≤ bad) :
    1 - (bad : ℝ) / (s.card : ℝ) ≤ (uniformOn (s : Set Ω)).real {x | P x} := by
  classical
  have hinter : (s : Set Ω) ∩ {x | P x} = ((s.filter P : Finset Ω) : Set Ω) := by ext; simp
  have hreal : (uniformOn (s : Set Ω)).real {x | P x} = ((s.filter P).card : ℝ) / (s.card : ℝ) :=
    by rw [measureReal_def, ← uniformOn_inter_self s.finite_toSet, hinter, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hsum : ((s.filter P).card : ℝ) + ((s.filter (fun x ↦ ¬ P x)).card : ℝ) = (s.card : ℝ) :=
    by exact_mod_cast Finset.card_filter_add_card_filter_not P
  have hbadR : ((s.filter (fun x ↦ ¬ P x)).card : ℝ) ≤ (bad : ℝ) := by exact_mod_cast hbad
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [hreal, le_div_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; linarith

private lemma card_filter_prefixComplexityCond_le {α : Type*}
    (s : Finset α) (g : α → List Bool) (hg : Function.Injective g) (y : List Bool) (r : ℕ)
    [DecidablePred fun a ↦ prefixComplexityCond (g a) y ≤ r] :
    (s.filter (fun a ↦ prefixComplexityCond (g a) y ≤ r)).card ≤ 2 ^ r := by
  have : Finite {w : List Bool | prefixComplexityCond w y ≤ r} :=
    (finite_prefixComplexityCond_le y r).to_subtype
  let f : {a : α // a ∈ s.filter (fun a ↦ prefixComplexityCond (g a) y ≤ r)} →
      {w : List Bool | prefixComplexityCond w y ≤ r} :=
    fun a ↦ ⟨g a.1, (Finset.mem_filter.mp a.2).2⟩
  have hle := (Nat.card_le_card_of_injective f fun _ _ h ↦
    Subtype.ext (hg (congr_arg Subtype.val h))).trans (card_prefixComplexityCond_le y r)
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle

private lemma two_pow_sub_div_two_pow {m d : ℕ} (hd : d ≤ m) :
    ((2 : ℝ) ^ (m - d)) / ((2 : ℝ) ^ m) = (2 : ℝ) ^ (-(d : ℤ)) := by
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hd, pow_add]
  rw [div_mul_eq_div_div, div_self (pow_ne_zero _ two_ne_zero), one_div, zpow_neg, zpow_natCast]

private lemma real_uniformOn_incompressible_of_le_card {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) (g : α → List Bool)
    (hg : Function.Injective g) (m : ℕ) (hcard : 2 ^ m ≤ s.card) (d : ℕ) (y : List Bool) :
    (uniformOn (s : Set α)).real {a | m < prefixComplexityCond (g a) y + d} ≥
      1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.one_le_two_pow hcard)
  by_cases hd : d ≤ m
  · have hprob := real_uniformOn_ge_one_sub_of_filter_card_le s hne
      (fun a ↦ m < prefixComplexityCond (g a) y + d)
      ((Finset.card_le_card fun _ ha ↦ by
        rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩).trans
        (card_filter_prefixComplexityCond_le s g hg y (m - d)))
    have hdiv : ((2 ^ (m - d) : ℕ) : ℝ) / (s.card : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← two_pow_sub_div_two_pow hd]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hcard)
    linarith
  · rw [ge_iff_le, real_uniformOn_eq_one_of_forall s hne _ (fun _ _ ↦ by omega)]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by positivity
    linarith

private lemma exists_mem_incompressible_of_le_card {α : Type*} (s : Finset α) (g : α → List Bool)
    (hg : Function.Injective g) (m : ℕ) (hcard : 2 ^ m ≤ s.card) (y : List Bool) :
    ∃ a ∈ s, m ≤ prefixComplexityCond (g a) y := by
  classical
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.one_le_two_pow hcard)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨a₀, ha₀, Nat.zero_le _⟩
  · by_contra h
    have hle := (Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨ha, by
      have : prefixComplexityCond (g a) y < m := Nat.lt_of_not_ge fun hge ↦ h ⟨a, ha, hge⟩
      omega⟩).trans (card_filter_prefixComplexityCond_le s g hg y (m - 1))
    have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (Nat.sub_lt hm Nat.one_pos)
    omega
end FiniteUniformHelpers

section StringsOfLength
private lemma wordShortLex_cons_cons (b : Bool) {u v : List Bool} (h : wordShortLex u v) :
    wordShortLex (b :: u) (b :: v) := by
  rw [wordShortLex_def] at h ⊢
  rcases h with hlt | ⟨hlen, hlex⟩
  · exact Or.inl (by simp [hlt])
  · exact Or.inr ⟨by simp [hlen], by rw [lexBoolLe_def]; simpa using hlex⟩

private lemma pairwise_wordShortLex_wordsOfLength (n : ℕ) :
    (wordsOfLength n).Pairwise wordShortLex := by
  induction n with
  | zero => simp [wordsOfLength_zero]
  | succ n ih =>
    rw [wordsOfLength_succ, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ih.imp fun h ↦ wordShortLex_cons_cons false h),
      List.pairwise_map.mpr (ih.imp fun h ↦ wordShortLex_cons_cons true h), fun x hx y hy ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
    rw [wordShortLex_def]
    exact Or.inr ⟨by simp [mem_wordsOfLength.mp hu, mem_wordsOfLength.mp hv],
      by rw [lexBoolLe_def]; simp⟩

/-- `canonicalWordEnum (stringsOfLength n)` coincides with `wordsOfLength n`. -/
theorem canonicalWordEnum_stringsOfLength (n : ℕ) :
    canonicalWordEnum (stringsOfLength n) = wordsOfLength n := by
  rw [canonicalWordEnum_def, ← toFinset_wordsOfLength]
  exact (List.toFinset_sort wordShortLex (nodup_wordsOfLength n)).mpr
    (pairwise_wordShortLex_wordsOfLength n)

/-- Conditional complexity $K(\{0,1\}^n \mid n)$ of `wordsOfLength n` is $O(1)$. -/
theorem wordListComplexityGivenNat_wordsOfLength_le :
    ∃ c : ℕ, ∀ n : ℕ, wordListComplexityGivenNat (wordsOfLength n) n ≤ c := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_computable_nat_le
    (primrec_encodeWordList.comp primrec_wordsOfLength).to_comp
  exact ⟨c, fun n ↦ by rw [wordListComplexityGivenNat_def]; exact hc n⟩

/-- Conditional complexity $K(\{0,1\}^n \mid n)$ of `stringsOfLength n` is $O(1)$. -/
theorem finsetWordComplexityGivenNat_stringsOfLength_le :
    ∃ c : ℕ, ∀ n : ℕ, finsetWordComplexityGivenNat (stringsOfLength n) n ≤ c := by
  obtain ⟨c, hc⟩ := wordListComplexityGivenNat_wordsOfLength_le
  exact ⟨c, fun n ↦ by
    rw [finsetWordComplexityGivenNat_def, canonicalWordEnum_stringsOfLength]; exact hc n⟩

/-- Unconditional complexity $K(\{0,1\}^n)$ of `wordsOfLength n` is at most
`2 * Nat.log2 n + c`. -/
theorem wordListComplexity_wordsOfLength_le_two_log :
    ∃ c : ℕ, ∀ n : ℕ, wordListComplexity (wordsOfLength n) ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_computable_nat_le
    (primrec_encodeWordList.comp primrec_wordsOfLength).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  exact ⟨c₁ + c₂, fun n ↦ by rw [wordListComplexity_def]; have := hc₁ n; have := hc₂ n; omega⟩

/-- Unconditional complexity $K(\{0,1\}^n)$ of `stringsOfLength n` is at most
`2 * Nat.log2 n + c`. -/
theorem finsetWordComplexity_stringsOfLength_le_two_log :
    ∃ c : ℕ, ∀ n : ℕ, finsetWordComplexity (stringsOfLength n) ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := wordListComplexity_wordsOfLength_le_two_log
  exact ⟨c, fun n ↦ by rw [finsetWordComplexity_def, canonicalWordEnum_stringsOfLength]; exact hc n⟩

/-- Singleton mass under the uniform distribution on `stringsOfLength n`. -/
theorem uniformOn_stringsOfLength_singleton (n : ℕ) (x : List Bool) :
    uniformOn (stringsOfLength n : Set (List Bool)) {x} =
      if x.length = n then ((2 ^ n : ℕ) : ENNReal)⁻¹ else 0 := by
  classical
  simp [Finset.uniformOn_coe_finset_apply_singleton, mem_stringsOfLength, card_stringsOfLength]

/-- At least a $1 - 2^{-d}$ fraction of $\{0,1\}^n$ satisfies $K(x \mid n) > n - d$. -/
theorem uniformOn_stringsOfLength_incompressible (n d : ℕ) :
    (uniformOn (stringsOfLength n : Set (List Bool))).real
        {x | n < prefixComplexityGivenNat x n + d} ≥ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  simpa only [prefixComplexityGivenNat_def, id_eq] using real_uniformOn_incompressible_of_le_card
    (stringsOfLength n) id Function.injective_id n (card_stringsOfLength n).ge d (natAsString n)

/-- At least a $1 - 2^{-d}$ fraction of $\{0,1\}^n$ satisfies $K(x) > n - d$. -/
theorem uniformOn_stringsOfLength_incompressible_uncond (n d : ℕ) :
    (uniformOn (stringsOfLength n : Set (List Bool))).real
        {x | n < prefixComplexity x + d} ≥ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  simpa only [prefixComplexity_def, id_eq] using real_uniformOn_incompressible_of_le_card
    (stringsOfLength n) id Function.injective_id n (card_stringsOfLength n).ge d []

/-- For every `n : ℕ`, some `x ∈ stringsOfLength n` has `n ≤ prefixComplexityGivenNat x n`. -/
theorem exists_mem_stringsOfLength_incompressible (n : ℕ) :
    ∃ x ∈ stringsOfLength n, n ≤ prefixComplexityGivenNat x n := by
  simpa only [prefixComplexityGivenNat_def, id_eq] using exists_mem_incompressible_of_le_card
    (stringsOfLength n) id Function.injective_id n (card_stringsOfLength n).ge (natAsString n)

/-- For every `n : ℕ`, some `x ∈ stringsOfLength n` has `n ≤ prefixComplexity x`. -/
theorem exists_mem_stringsOfLength_incompressible_uncond (n : ℕ) :
    ∃ x ∈ stringsOfLength n, n ≤ prefixComplexity x := by
  simpa only [prefixComplexity_def, id_eq] using exists_mem_incompressible_of_le_card
    (stringsOfLength n) id Function.injective_id n (card_stringsOfLength n).ge []
end StringsOfLength

section AllBinaryStrings
/-- Enumeration of all nonempty binary strings $\{0, 1, 00, 01, \dots\}$ via `natToBits (k + 1)`. -/
def nonemptyWordEnum (k : ℕ) : List Bool := natToBits (k + 1)

/-- Definitional characterization of `nonemptyWordEnum`. -/
lemma nonemptyWordEnum_def (k : ℕ) : nonemptyWordEnum k = natToBits (k + 1) := by rfl

/-- Every word produced by `nonemptyWordEnum` is nonempty. -/
lemma nonemptyWordEnum_ne_nil (k : ℕ) : nonemptyWordEnum k ≠ [] := by
  rw [nonemptyWordEnum_def, natToBits_succ]; simp

/-- `nonemptyWordEnum` is injective. -/
lemma nonemptyWordEnum_injective : Function.Injective nonemptyWordEnum := fun _ _ h ↦ by
  rw [nonemptyWordEnum_def, nonemptyWordEnum_def, natToBits_inj] at h; omega

/-- `nonemptyWordEnum` hits every nonempty binary string `w : List Bool`. -/
theorem exists_nonemptyWordEnum_eq (w : List Bool) (hw : w ≠ []) :
    ∃ k : ℕ, nonemptyWordEnum k = w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b bs => exact ⟨2 * bitsToNat bs + cond b 1 0,
      by rw [nonemptyWordEnum_def, ← bitsToNat_cons, natToBits_bitsToNat]⟩

/-- `nonemptyWordEnum` is primitive recursive. -/
theorem primrec_nonemptyWordEnum : Primrec nonemptyWordEnum := primrec_natToBits.comp Primrec.succ

/-- The enumeration `nonemptyWordEnum` of all nonempty binary strings has $O(1)$ complexity. -/
theorem funComplexity_nonemptyWordEnum_le : ∃ c : ℕ, funComplexity nonemptyWordEnum ≤ c :=
  funComplexity_le_const primrec_nonemptyWordEnum.to_comp

/-- The bijective enumeration `natToBits` of all binary strings has $O(1)$ complexity. -/
theorem funComplexity_natToBits_le : ∃ c : ℕ, funComplexity natToBits ≤ c :=
  funComplexity_le_const primrec_natToBits.to_comp
end AllBinaryStrings

section SimpleGraphs
/-- Canonical list of upper-triangular vertex index pairs `(i, j)` with `0 ≤ i < j < n`. -/
def upperTriPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j ↦ (List.range j).map (·, j)

/-- Definitional characterization of `upperTriPairs`. -/
lemma upperTriPairs_def (n : ℕ) :
    upperTriPairs n = (List.range n).flatMap fun j ↦ (List.range j).map (·, j) := by rfl

private lemma upperTriPairs_succ (n : ℕ) :
    upperTriPairs (n + 1) = upperTriPairs n ++ (List.range n).map (·, n) := by
  simp only [upperTriPairs_def, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- Length of `upperTriPairs n` equals `n * (n - 1) / 2`. -/
@[simp, grind =] lemma length_upperTriPairs (n : ℕ) :
    (upperTriPairs n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [upperTriPairs_def]
  | succ n ih => rw [upperTriPairs_succ, List.length_append, List.length_map, List.length_range, ih,
      Nat.triangle_succ]

/-- Membership characterization for `upperTriPairs n`. -/
@[simp, grind =] lemma mem_upperTriPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ upperTriPairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  simp only [upperTriPairs_def, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, i, hi, hp⟩ ↦ hp ▸ ⟨hi, hj⟩, fun ⟨h1, h2⟩ ↦ ⟨p.2, h2, p.1, h1, rfl⟩⟩

/-- `upperTriPairs n` has no duplicate elements. -/
lemma nodup_upperTriPairs (n : ℕ) : (upperTriPairs n).Nodup := by
  induction n with
  | zero => simp [upperTriPairs_def]
  | succ n ih =>
    rw [upperTriPairs_succ, List.nodup_append]
    refine ⟨ih, List.nodup_range.map fun _ _ h ↦ (Prod.mk.inj h).1, fun p hp₁ q hp₂ hpq ↦ ?_⟩
    subst hpq; rw [mem_upperTriPairs] at hp₁
    rcases List.mem_map.mp hp₂ with ⟨_, _, hq⟩; have := congr_arg Prod.snd hq; omega

/-- Simple graph on `Fin n` decoded from an upper-triangular adjacency bitstring `w`. -/
def simpleGraphOfWord (n : ℕ) (w : List Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ w[(upperTriPairs n).idxOf (min u.1 v.1, max u.1 v.1)]?.getD false = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `simpleGraphOfWord`. -/
@[simp, grind =] lemma simpleGraphOfWord_adj (n : ℕ) (w : List Bool) (u v : Fin n) :
    (simpleGraphOfWord n w).Adj u v ↔
      u ≠ v ∧ w[(upperTriPairs n).idxOf (min u.1 v.1, max u.1 v.1)]?.getD false = true :=
  Iff.rfl

/-- Decidability of adjacency for `simpleGraphOfWord`. -/
scoped instance instDecidableRelSimpleGraphOfWord (n : ℕ) (w : List Bool) :
    DecidableRel (simpleGraphOfWord n w).Adj := fun u v ↦ decidable_of_iff
  (u ≠ v ∧ w[(upperTriPairs n).idxOf (min u.1 v.1, max u.1 v.1)]?.getD false = true)
  (simpleGraphOfWord_adj n w u v).symm

/-- Upper-triangular adjacency bitstring encoding a decidable `SimpleGraph (Fin n)`. -/
def wordOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (upperTriPairs n).map fun p ↦
    if h : p.1 < p.2 ∧ p.2 < n then decide (G.Adj ⟨p.1, h.1.trans h.2⟩ ⟨p.2, h.2⟩) else false

/-- Definitional characterization of `wordOfSimpleGraph`. -/
lemma wordOfSimpleGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    wordOfSimpleGraph G = (upperTriPairs n).map fun p ↦
      if h : p.1 < p.2 ∧ p.2 < n then decide (G.Adj ⟨p.1, h.1.trans h.2⟩ ⟨p.2, h.2⟩) else false :=
  by rfl

/-- Length of `wordOfSimpleGraph G` equals `n * (n - 1) / 2`. -/
@[simp, grind =] lemma length_wordOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (wordOfSimpleGraph G).length = n * (n - 1) / 2 := by
  rw [wordOfSimpleGraph_def, List.length_map, length_upperTriPairs]

private lemma simpleGraphOfWord_wordOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : simpleGraphOfWord n (wordOfSimpleGraph G) = G := by
  ext u v; rw [simpleGraphOfWord_adj]
  by_cases huv : u = v
  · subst huv; simp
  · suffices H : ∀ a b : Fin n, a.1 < b.1 →
        ((wordOfSimpleGraph G)[(upperTriPairs n).idxOf (a.1, b.1)]?.getD false = true ↔
          G.Adj a b) by
      rcases lt_or_gt_of_ne (fun h ↦ huv (Fin.ext h)) with h | h
      · simp [huv, min_eq_left h.le, max_eq_right h.le, H u v h]
      · simp [huv, min_eq_right h.le, max_eq_left h.le, (H v u h).trans (G.adj_comm v u)]
    intro a b hab
    have hidx : (upperTriPairs n).idxOf (a.1, b.1) < (upperTriPairs n).length :=
      List.idxOf_lt_length_of_mem (mem_upperTriPairs.mpr ⟨hab, b.2⟩)
    rw [wordOfSimpleGraph_def, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
      List.getElem_idxOf hidx, Option.getD_some,
      dite_eq_left (⟨hab, b.2⟩ : a.1 < b.1 ∧ b.1 < n)]
    simp

private lemma wordOfSimpleGraph_simpleGraphOfWord (n : ℕ) (w : List Bool)
    [DecidableRel (simpleGraphOfWord n w).Adj] (hw : w.length = n * (n - 1) / 2) :
    wordOfSimpleGraph (simpleGraphOfWord n w) = w := by
  refine List.ext_getElem (by rw [length_wordOfSimpleGraph, hw]) fun k hk₁ hk₂ ↦ ?_
  have hk' : k < (upperTriPairs n).length := by rwa [length_upperTriPairs, ← hw]
  obtain ⟨h1, h2⟩ := mem_upperTriPairs.mp (List.getElem_mem hk')
  have hne : (⟨(upperTriPairs n)[k].1, h1.trans h2⟩ : Fin n) ≠ ⟨(upperTriPairs n)[k].2, h2⟩ :=
    fun heq ↦ Nat.ne_of_lt h1 (congr_arg Fin.val heq)
  simp only [wordOfSimpleGraph_def, List.getElem_map,
    dite_eq_left (⟨h1, h2⟩ : (upperTriPairs n)[k].1 < (upperTriPairs n)[k].2 ∧
      (upperTriPairs n)[k].2 < n), simpleGraphOfWord_adj, ne_eq, hne, not_false_eq_true,
    min_eq_left h1.le, max_eq_right h1.le, (nodup_upperTriPairs n).idxOf_getElem k hk', true_and,
    List.getElem?_eq_getElem hk₂, Option.getD_some]
  cases w[k] <;> simp

/-- Explicit bijection between `SimpleGraph (Fin n)` and binary words of length
`n * (n - 1) / 2`. -/
noncomputable def simpleGraphEquivBits (n : ℕ) :
    SimpleGraph (Fin n) ≃ {w : List Bool // w.length = n * (n - 1) / 2} where
  toFun G := ⟨@wordOfSimpleGraph n G (Classical.decRel G.Adj),
    @length_wordOfSimpleGraph n G (Classical.decRel G.Adj)⟩
  invFun w := simpleGraphOfWord n w.1
  left_inv G := @simpleGraphOfWord_wordOfSimpleGraph n G (Classical.decRel G.Adj)
  right_inv w :=
    Subtype.ext (@wordOfSimpleGraph_simpleGraphOfWord n w.1 (Classical.decRel _) w.2)

/-- Evaluating `simpleGraphEquivBits n` on a decidable graph recovers `wordOfSimpleGraph`. -/
@[simp, grind =] lemma simpleGraphEquivBits_apply (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (simpleGraphEquivBits n G).1 = wordOfSimpleGraph G := by
  simp only [simpleGraphEquivBits, Equiv.coe_fn_mk]
  exact congr_arg (@wordOfSimpleGraph n G) (Subsingleton.elim _ _)

/-- Evaluating `(simpleGraphEquivBits n).symm` recovers `simpleGraphOfWord`. -/
@[simp, grind =] lemma simpleGraphEquivBits_symm_apply (n : ℕ)
    (w : {w : List Bool // w.length = n * (n - 1) / 2}) :
    (simpleGraphEquivBits n).symm w = simpleGraphOfWord n w.1 := by rfl

/-- The cardinality of `SimpleGraph (Fin n)` is `2 ^ (n * (n - 1) / 2)`. -/
theorem card_simpleGraph (n : ℕ) :
    Nat.card (SimpleGraph (Fin n)) = 2 ^ (n * (n - 1) / 2) := by
  rw [Nat.card_congr (simpleGraphEquivBits n)]
  let e : {w : List Bool // w.length = n * (n - 1) / 2} ≃
      {w : List Bool // w ∈ stringsOfLength (n * (n - 1) / 2)} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_stringsOfLength.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_stringsOfLength]

private lemma primrec_simpleGraphLen : Primrec (fun n : ℕ ↦ n * (n - 1) / 2) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) (Primrec.const 2)

/-- Conditional complexity $K(\mathcal{G}_n \mid n)$ of all simple graphs on `n` nodes is
$O(1)$. -/
theorem allSimpleGraphWords_complexityGivenNat_le :
    ∃ c : ℕ, ∀ n : ℕ, wordListComplexityGivenNat (wordsOfLength (n * (n - 1) / 2)) n ≤ c := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_computable_nat_le
    (primrec_encodeWordList.comp (primrec_wordsOfLength.comp primrec_simpleGraphLen)).to_comp
  exact ⟨c, fun n ↦ by rw [wordListComplexityGivenNat_def]; exact hc n⟩

/-- Unconditional complexity $K(\mathcal{G}_n)$ of all simple graphs on `n` nodes is at most
`2 * Nat.log2 n + c`. -/
theorem allSimpleGraphWords_complexity_le_two_log :
    ∃ c : ℕ, ∀ n : ℕ,
      wordListComplexity (wordsOfLength (n * (n - 1) / 2)) ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_computable_nat_le
    (primrec_encodeWordList.comp (primrec_wordsOfLength.comp primrec_simpleGraphLen)).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  exact ⟨c₁ + c₂, fun n ↦ by rw [wordListComplexity_def]; have := hc₁ n; have := hc₂ n; omega⟩

private def toBoolVector (m : ℕ) (w : {w : List Bool // w ∈ wordsOfLength m}) :
    List.Vector Bool m := ⟨w.1, mem_wordsOfLength.mp w.2⟩

/-- Canonical list of all fixed-length boolean vectors `List.Vector Bool m`. -/
def allBoolVectors (m : ℕ) : List (List.Vector Bool m) :=
  (wordsOfLength m).attach.map (toBoolVector m)

/-- Mapping `List.Vector.toList` over `allBoolVectors m` recovers `wordsOfLength m`. -/
@[simp, grind =] lemma map_toList_allBoolVectors (m : ℕ) :
    (allBoolVectors m).map List.Vector.toList = wordsOfLength m := by
  rw [allBoolVectors, List.map_map]; simp [Function.comp_def, toBoolVector, List.Vector.toList]

private lemma encodeList_allBoolVectors (m : ℕ) :
    encodeList (allBoolVectors m) = encodeList (wordsOfLength m) := by
  rw [encodeList_def, encodeList_def]; congr 1
  rw [← map_toList_allBoolVectors m, List.map_map]
  exact List.map_congr_left fun v _ ↦ by rw [Function.comp_apply, toBits_def, toBits_def]; rfl

/-- Conditional complexity `listComplexityGivenNat` of `allBoolVectors (n * (n - 1) / 2)` is
$O(1)$. -/
theorem allBoolVectors_listComplexityGivenNat_le :
    ∃ c : ℕ, ∀ n : ℕ, listComplexityGivenNat (allBoolVectors (n * (n - 1) / 2)) n ≤ c := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_computable_nat_le
    (primrec_encodeList.comp (primrec_wordsOfLength.comp primrec_simpleGraphLen)).to_comp
  exact ⟨c, fun n ↦ by rw [listComplexityGivenNat_def, encodeList_allBoolVectors]; exact hc n⟩

/-- Unconditional complexity `listComplexity` of `allBoolVectors (n * (n - 1) / 2)` is at most
`2 * Nat.log2 n + c`. -/
theorem allBoolVectors_listComplexity_le_two_log :
    ∃ c : ℕ, ∀ n : ℕ,
      listComplexity (allBoolVectors (n * (n - 1) / 2)) ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_computable_nat_le
    (primrec_encodeList.comp (primrec_wordsOfLength.comp primrec_simpleGraphLen)).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  exact ⟨c₁ + c₂, fun n ↦ by
    rw [listComplexity_def, encodeList_allBoolVectors]; have := hc₁ n; have := hc₂ n; omega⟩
end SimpleGraphs

section RandomSubsetComplexity
private lemma descFactorial_eq_prod_range (N M : ℕ) :
    N.descFactorial M = ∏ j ∈ Finset.range M, (N - j) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

private lemma factorial_eq_prod_range_sub (M : ℕ) :
    M.factorial = ∏ j ∈ Finset.range M, (M - j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ', Nat.sub_zero, Nat.mul_comm (M + 1), ih]; simp

/-- Binomial lower bound `2 ^ (M * (n - k)) ≤ Nat.choose (2 ^ n) M` (`k ≤ n`, `M ≤ 2 ^ k`). -/
theorem two_pow_mul_sub_le_choose {n k M : ℕ} (hk : k ≤ n) (hM : M ≤ 2 ^ k) :
    2 ^ (M * (n - k)) ≤ Nat.choose (2 ^ n) M := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hM_le : M ≤ 2 ^ n := hM.trans (Nat.pow_le_pow_right (by omega) hk)
  have hprod : (2 ^ n) ^ M * M.factorial ≤ (2 ^ n).descFactorial M * M ^ M := by
    rw [descFactorial_eq_prod_range, factorial_eq_prod_range_sub,
      show (2 ^ n) ^ M = ∏ _j ∈ Finset.range M, 2 ^ n by simp,
      show M ^ M = ∏ _j ∈ Finset.range M, M by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm (2 ^ n) j]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j hM_le) (2 ^ n * M)
  have hbase : M * 2 ^ (n - k) ≤ 2 ^ n := (Nat.mul_le_mul_right _ hM).trans_eq
    ((Nat.pow_add 2 k (n - k)).symm.trans (by rw [Nat.add_sub_of_le hk]))
  have hpow : M ^ M * 2 ^ (M * (n - k)) ≤ (2 ^ n) ^ M := by
    rw [Nat.mul_comm M (n - k), Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hbase M
  have hmain : M.factorial * M ^ M * 2 ^ (M * (n - k)) ≤
      M.factorial * M ^ M * Nat.choose (2 ^ n) M := calc
    M.factorial * M ^ M * 2 ^ (M * (n - k)) ≤ M.factorial * (2 ^ n) ^ M := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpow
    _ ≤ (2 ^ n).descFactorial M * M ^ M := by rw [mul_comm]; exact hprod
    _ = M.factorial * M ^ M * Nat.choose (2 ^ n) M := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact Nat.le_of_mul_le_mul_left hmain
    (Nat.mul_pos (Nat.factorial_pos M) (Nat.pow_pos (Nat.pos_of_ne_zero hM0)))

private lemma two_pow_le_card_powersetCard {n k M : ℕ} (hk : k ≤ n) (hM : M ≤ 2 ^ k) :
    2 ^ (M * (n - k)) ≤ (Finset.powersetCard M (stringsOfLength n)).card := by
  rw [Finset.card_powersetCard, card_stringsOfLength]; exact two_pow_mul_sub_le_choose hk hM

/-- At least a $1 - 2^{-d}$ fraction of $M$-subsets satisfies $K(S \mid n) > M(n - k) - d$. -/
theorem uniformOn_powersetCard_incompressible {n k M : ℕ} (hk : k ≤ n) (hM : M ≤ 2 ^ k) (d : ℕ) :
    (uniformOn (Finset.powersetCard M (stringsOfLength n) : Set (Finset (List Bool)))).real
        {S | M * (n - k) < finsetWordComplexityGivenNat S n + d} ≥ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  simpa only [finsetWordComplexityGivenNat_def, wordListComplexityGivenNat_def,
    prefixComplexityGivenNat_def] using
    real_uniformOn_incompressible_of_le_card (Finset.powersetCard M (stringsOfLength n))
      (fun S ↦ encodeWordList (canonicalWordEnum S)) encodeCanonicalWordEnum_injective
      (M * (n - k)) (two_pow_le_card_powersetCard hk hM) d (natAsString n)

/-- At least a $1 - 2^{-d}$ fraction of $M$-subsets satisfies $K(S) > M(n - k) - d$. -/
theorem uniformOn_powersetCard_incompressible_uncond {n k M : ℕ} (hk : k ≤ n) (hM : M ≤ 2 ^ k)
    (d : ℕ) :
    (uniformOn (Finset.powersetCard M (stringsOfLength n) : Set (Finset (List Bool)))).real
        {S | M * (n - k) < finsetWordComplexity S + d} ≥ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  simpa only [finsetWordComplexity_def, wordListComplexity_def, prefixComplexity_def] using
    real_uniformOn_incompressible_of_le_card (Finset.powersetCard M (stringsOfLength n))
      (fun S ↦ encodeWordList (canonicalWordEnum S)) encodeCanonicalWordEnum_injective
      (M * (n - k)) (two_pow_le_card_powersetCard hk hM) d []

/-- Existence of an $M$-element subset with `M * (n - k) ≤ finsetWordComplexityGivenNat S n`. -/
theorem exists_mem_powersetCard_incompressible {n k M : ℕ} (hk : k ≤ n) (hM : M ≤ 2 ^ k) :
    ∃ S ∈ Finset.powersetCard M (stringsOfLength n),
      M * (n - k) ≤ finsetWordComplexityGivenNat S n := by
  simpa only [finsetWordComplexityGivenNat_def, wordListComplexityGivenNat_def,
    prefixComplexityGivenNat_def] using
    exists_mem_incompressible_of_le_card (Finset.powersetCard M (stringsOfLength n))
      (fun S ↦ encodeWordList (canonicalWordEnum S)) encodeCanonicalWordEnum_injective
      (M * (n - k)) (two_pow_le_card_powersetCard hk hM) (natAsString n)

/-- Existence of an $M$-element subset with `M * (n - k) ≤ finsetWordComplexity S`. -/
theorem exists_mem_powersetCard_incompressible_uncond {n k M : ℕ} (hk : k ≤ n) (hM : M ≤ 2 ^ k) :
    ∃ S ∈ Finset.powersetCard M (stringsOfLength n), M * (n - k) ≤ finsetWordComplexity S := by
  simpa only [finsetWordComplexity_def, wordListComplexity_def, prefixComplexity_def] using
    exists_mem_incompressible_of_le_card (Finset.powersetCard M (stringsOfLength n))
      (fun S ↦ encodeWordList (canonicalWordEnum S)) encodeCanonicalWordEnum_injective
      (M * (n - k)) (two_pow_le_card_powersetCard hk hM) []

private def splitChunks (n m : ℕ) (bs : List Bool) : List (List Bool) :=
  (List.range m).map fun i ↦ (bs.drop (i * n)).take n

private lemma primrec_splitChunks :
    Primrec (fun nmbs : (ℕ × ℕ) × List Bool ↦ splitChunks nmbs.1.1 nmbs.1.2 nmbs.2) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.list_take.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_drop.comp
        (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))).to₂

private lemma splitChunks_flatten {n : ℕ} :
    ∀ L : List (List Bool), (∀ w ∈ L, w.length = n) → splitChunks n L.length L.flatten = L
  | [], _ => by simp [splitChunks]
  | x :: xs, hL => by
    have hx := hL x List.mem_cons_self
    have ih := splitChunks_flatten xs fun w hw ↦ hL w (List.mem_cons_of_mem x hw)
    simp only [splitChunks, List.length_cons, List.flatten_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, Function.comp_def, Nat.zero_mul, List.drop_zero,
      List.take_left' hx]
    exact congrArg (x :: ·) ((List.map_congr_left fun i _ ↦ by
      rw [show i.succ * n = n + i * n by simp [Nat.succ_mul, Nat.add_comm],
        ← List.drop_drop, List.drop_left' hx]).trans ih)

private lemma length_flatten_of_forall_length {n : ℕ} :
    ∀ L : List (List Bool), (∀ w ∈ L, w.length = n) → L.flatten.length = L.length * n
  | [], _ => by simp
  | x :: xs, hL => by
    have hx := hL x List.mem_cons_self
    rw [List.flatten_cons, List.length_append, hx,
      length_flatten_of_forall_length xs (fun w hw ↦ hL w (List.mem_cons_of_mem x hw)),
      List.length_cons]; ring

private def decodeTaggedFixedLenWords (n : ℕ) (rest : List Bool) : Option (List Bool) :=
  (unpairStrings rest).bind fun mt ↦
    if mt.2.length = ofBits mt.1 * n then
      some (encodeWordList (splitChunks n (ofBits mt.1) mt.2))
    else none

private lemma primrec₂_decodeTaggedFixedLenWords : Primrec₂ decodeTaggedFixedLenWords := by
  have hunp := primrec_unpairStrings.comp (Primrec.snd : Primrec fun p : ℕ × List Bool ↦ p.2)
  have hm := primrec_ofBits.comp (Primrec.fst.comp
    (Primrec.snd : Primrec fun q : (ℕ × List Bool) × (List Bool × List Bool) ↦ q.2))
  have hcond := Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp hm (Primrec.fst.comp Primrec.fst))
  have hout := Primrec.option_some.comp (primrec_encodeWordList.comp
    (primrec_splitChunks.comp (((Primrec.fst.comp Primrec.fst).pair hm).pair
      (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.option_bind hunp (Primrec.ite hcond hout (Primrec.const none)).to₂).to₂

private lemma unpairStrings_prefix_eq {u₁ u₂ a₁ b₁ a₂ b₂ : List Bool}
    (h₁ : unpairStrings u₁ = some (a₁, b₁)) (h₂ : unpairStrings u₂ = some (a₂, b₂))
    (hpref : u₁ <+: u₂) : a₁ = a₂ ∧ b₁ <+: b₂ := by
  rw [unpairStrings_eq_some_iff] at h₁ h₂; subst h₁; subst h₂
  rw [pairStrings_def, pairStrings_def] at hpref
  rcases encodeWithIndex_isPrefix_iff.mp hpref with ⟨hlen, t, ht⟩
  rcases List.append_inj (by simpa [List.append_assoc] using ht) hlen with ⟨rfl, hb⟩
  exact ⟨rfl, ⟨t, hb⟩⟩

private lemma isPrefixFree_decodeTaggedFixedLenWords (n : ℕ) :
    IsPrefixFree {p : List Bool | (decodeTaggedFixedLenWords n p).isSome} := by
  intro p₁ hp₁ p₂ hp₂ hpref
  simp only [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hp₁ hp₂
  rcases hp₁ with ⟨o₁, h1⟩; rcases hp₂ with ⟨o₂, h2⟩
  dsimp only [decodeTaggedFixedLenWords] at h1 h2; rw [Option.bind_eq_some_iff] at h1 h2
  rcases h1 with ⟨⟨m₁, t₁⟩, hunp₁, hc₁⟩; rcases h2 with ⟨⟨m₂, t₂⟩, hunp₂, hc₂⟩
  dsimp only at hc₁ hc₂; split_ifs at hc₁ with hlen₁; split_ifs at hc₂ with hlen₂
  obtain ⟨rfl, t, ht⟩ := unpairStrings_prefix_eq hunp₁ hunp₂ hpref
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
    have := congr_arg List.length ht; rw [List.length_append, hlen₁, hlen₂] at this; omega)
  subst ht0; rw [List.append_nil] at ht; subst ht
  rw [unpairStrings_eq_some_iff.mp hunp₁, unpairStrings_eq_some_iff.mp hunp₂]

private lemma isPrefixFreeMachine_fixedLenCond :
    IsPrefixFreeMachine (fun p y ↦ Part.ofOption (decodeTaggedFixedLenWords y.length p)) :=
  isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr (primrec₂_decodeTaggedFixedLenWords.comp
      (Primrec.list_length.comp Primrec.snd) Primrec.fst).to_comp.ofOption,
    fun y ↦ by simpa [Set.mem_ofPred_eq, Part.ofOption_dom] using
      isPrefixFree_decodeTaggedFixedLenWords y.length⟩

private lemma isPrefixFreeMachine_fixedLenUncond :
    IsPrefixFreeMachine (fun p _ ↦ Part.ofOption ((unpairStrings p).bind fun nr ↦
      decodeTaggedFixedLenWords (ofBits nr.1) nr.2)) := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun _ p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  · have hprim := Primrec.option_bind primrec_unpairStrings
      (primrec₂_decodeTaggedFixedLenWords.comp
        (primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
    exact (hprim.comp Primrec.fst).to_comp.ofOption
  · simp only [Set.mem_ofPred_eq, Part.ofOption_dom, Option.isSome_iff_exists] at hp₁ hp₂
    rcases hp₁ with ⟨o₁, h1⟩; rcases hp₂ with ⟨o₂, h2⟩; rw [Option.bind_eq_some_iff] at h1 h2
    rcases h1 with ⟨⟨n₁, r₁⟩, hunp₁, hr₁⟩; rcases h2 with ⟨⟨n₂, r₂⟩, hunp₂, hr₂⟩
    obtain ⟨rfl, hr_pref⟩ := unpairStrings_prefix_eq hunp₁ hunp₂ hpref
    obtain rfl := isPrefixFree_decodeTaggedFixedLenWords (ofBits n₁) r₁
      (Option.isSome_iff_exists.mpr ⟨o₁, hr₁⟩) r₂ (Option.isSome_iff_exists.mpr ⟨o₂, hr₂⟩) hr_pref
    rw [unpairStrings_eq_some_iff.mp hunp₁, unpairStrings_eq_some_iff.mp hunp₂]

private lemma decodeTaggedFixedLenWords_canonicalWordEnum {n M : ℕ} {S : Finset (List Bool)}
    (hS : S ∈ Finset.powersetCard M (stringsOfLength n)) :
    decodeTaggedFixedLenWords n (pairStrings M.bits (canonicalWordEnum S).flatten) =
        some (encodeWordList (canonicalWordEnum S)) ∧
      (pairStrings M.bits (canonicalWordEnum S).flatten).length ≤ M * n + 2 * Nat.log2 M + 3 := by
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  have hLlen : (canonicalWordEnum S).length = M := by rw [canonicalWordEnum_length, hScard]
  have hLw : ∀ w ∈ canonicalWordEnum S, w.length = n := fun w hw ↦
    mem_stringsOfLength.mp (hSsub (mem_canonicalWordEnum.mp hw))
  have hflat : (canonicalWordEnum S).flatten.length = M * n := by
    rw [length_flatten_of_forall_length _ hLw, hLlen]
  refine ⟨?_, ?_⟩
  · simp only [decodeTaggedFixedLenWords, unpairStrings_pairStrings, Option.bind_some, ofBits_bits,
      hflat, ↓reduceIte]
    rw [← hLlen, splitChunks_flatten _ hLw]
  · have := length_bits_le_log2_add_one M; rw [length_pairStrings, hflat]; omega

/-- Conditional upper bound: `finsetWordComplexityGivenNat S n ≤ M * n + 2 * Nat.log2 M + c`. -/
theorem finsetWordComplexityGivenNat_le_of_mem_powersetCard :
    ∃ c : ℕ, ∀ (n M : ℕ) (S : Finset (List Bool)),
      S ∈ Finset.powersetCard M (stringsOfLength n) →
        finsetWordComplexityGivenNat S n ≤ M * n + 2 * Nat.log2 M + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine isPrefixFreeMachine_fixedLenCond
  refine ⟨c + 3, fun n M S hS ↦ ?_⟩
  obtain ⟨hdec, hlen⟩ := decodeTaggedFixedLenWords_canonicalWordEnum hS
  have hle := hc _ _ (natAsString n) (Part.mem_ofOption.mpr (by rwa [length_natAsString]))
  rw [finsetWordComplexityGivenNat_def, wordListComplexityGivenNat_def,
    prefixComplexityGivenNat_def]
  omega

/-- Unconditional upper bound:
`finsetWordComplexity S ≤ M * n + 2 * Nat.log2 M + 2 * Nat.log2 n + c`. -/
theorem finsetWordComplexity_le_of_mem_powersetCard :
    ∃ c : ℕ, ∀ (n M : ℕ) (S : Finset (List Bool)),
      S ∈ Finset.powersetCard M (stringsOfLength n) →
        finsetWordComplexity S ≤ M * n + 2 * Nat.log2 M + 2 * Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine isPrefixFreeMachine_fixedLenUncond
  refine ⟨c + 6, fun n M S hS ↦ ?_⟩
  obtain ⟨hdec, hlen⟩ := decodeTaggedFixedLenWords_canonicalWordEnum hS
  let p := pairStrings n.bits (pairStrings M.bits (canonicalWordEnum S).flatten)
  have hle := hc p (encodeWordList (canonicalWordEnum S))
    (Part.mem_ofOption.mpr (by simp [p, unpairStrings_pairStrings, hdec]))
  have hp : p.length =
      2 * n.bits.length + 1 + (pairStrings M.bits (canonicalWordEnum S).flatten).length := by
    simp only [p, length_pairStrings]; omega
  have hnbits := length_bits_le_log2_add_one n
  rw [finsetWordComplexity_def, wordListComplexity_def]; omega

/-- Counting upper bound for $M$-element subsets of $\{0,1\}^n$ containing a `d`-compressible
word. -/
theorem card_filter_powersetCard_exists_compressible_le {n M d : ℕ} (hM1 : 1 ≤ M)
    (hd : d ≤ n) (y : List Bool) :
    ((Finset.powersetCard M (stringsOfLength n)).filter
        (fun S ↦ ∃ x ∈ S, prefixComplexityCond x y + d ≤ n)).card ≤
      2 ^ (n - d) * Nat.choose (2 ^ n - 1) (M - 1) := by
  classical
  let U := stringsOfLength n
  let C := U.filter (fun x ↦ prefixComplexityCond x y + d ≤ n)
  have hBsub : (Finset.powersetCard M U).filter
        (fun S ↦ ∃ x ∈ S, prefixComplexityCond x y + d ≤ n) ⊆
      C.biUnion (fun x ↦ (Finset.powersetCard M U).filter (fun S ↦ x ∈ S)) := fun S hS ↦ by
    rw [Finset.mem_filter] at hS; rcases hS with ⟨hSM, x, hxS, hxC⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr
      ⟨(Finset.mem_powersetCard.mp hSM).1 hxS, hxC⟩, Finset.mem_filter.mpr ⟨hSM, hxS⟩⟩
  have hCcard : C.card ≤ 2 ^ (n - d) := (Finset.card_le_card fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by simp only [id_eq]; omega⟩).trans
    (card_filter_prefixComplexityCond_le U id Function.injective_id y (n - d))
  have hfiber : ∀ x ∈ C, ((Finset.powersetCard M U).filter (fun S ↦ x ∈ S)).card =
      Nat.choose (2 ^ n - 1) (M - 1) := fun x hx ↦ by
    rw [show (Finset.powersetCard M U).filter (fun S ↦ x ∈ S) =
          (Finset.powersetCard M U).filter ({x} ⊆ ·) from by
        ext; simp [Finset.singleton_subset_iff],
      Finset.card_filter_powersetCard_subset {x} U M
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hx).1) (by simpa using hM1)]
    simp [U, card_stringsOfLength]
  calc _ ≤ (C.biUnion fun x ↦ (Finset.powersetCard M U).filter (fun S ↦ x ∈ S)).card :=
          Finset.card_le_card hBsub
    _ ≤ ∑ x ∈ C, ((Finset.powersetCard M U).filter (fun S ↦ x ∈ S)).card := Finset.card_biUnion_le
    _ = C.card * Nat.choose (2 ^ n - 1) (M - 1) := by
        rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ (n - d) * Nat.choose (2 ^ n - 1) (M - 1) := Nat.mul_le_mul_right _ hCcard

/-- All elements of a random $M$-subset of $\{0,1\}^n$ have $K(x \mid n) > n - d$ with probability
at least $1 - M \cdot 2^{-d}$. -/
theorem uniformOn_powersetCard_forall_incompressible {n M : ℕ} (hM : M ≤ 2 ^ n) (d : ℕ) :
    (uniformOn (Finset.powersetCard M (stringsOfLength n) : Set (Finset (List Bool)))).real
        {S | ∀ x ∈ S, n < prefixComplexityGivenNat x n + d} ≥
      1 - (M : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
  have hne : (Finset.powersetCard M (stringsOfLength n)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rwa [card_stringsOfLength])
  by_cases hM0 : M = 0
  · subst hM0; rw [ge_iff_le, real_uniformOn_eq_one_of_forall _ hne _ (fun S hS ↦ by
      rw [Finset.powersetCard_zero, Finset.mem_singleton] at hS; subst hS; simp)]; simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    by_cases hd : d ≤ n
    · have hsub : (Finset.powersetCard M (stringsOfLength n)).filter
            (fun S ↦ ¬ ∀ x ∈ S, n < prefixComplexityGivenNat x n + d) ⊆
          (Finset.powersetCard M (stringsOfLength n)).filter
            (fun S ↦ ∃ x ∈ S, prefixComplexityCond x (natAsString n) + d ≤ n) := by
        intro S hS; rw [Finset.mem_filter] at hS ⊢; refine ⟨hS.1, ?_⟩
        push Not at hS; rcases hS.2 with ⟨x, hxS, hxle⟩
        rw [prefixComplexityGivenNat_def] at hxle; exact ⟨x, hxS, hxle⟩
      have hprob := real_uniformOn_ge_one_sub_of_filter_card_le
        (Finset.powersetCard M (stringsOfLength n)) hne
        (fun S ↦ ∀ x ∈ S, n < prefixComplexityGivenNat x n + d)
        ((Finset.card_le_card hsub).trans
          (card_filter_powersetCard_exists_compressible_le hM1 hd (natAsString n)))
      have hid : (2 : ℝ) ^ n * (Nat.choose (2 ^ n - 1) (M - 1) : ℝ) =
          (M : ℝ) * (Nat.choose (2 ^ n) M : ℝ) := by
        have h := Nat.add_one_mul_choose_eq (2 ^ n - 1) (M - 1)
        rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel hM1,
          Nat.mul_comm _ M] at h
        exact_mod_cast h
      have hpos : (0 : ℝ) < (Nat.choose (2 ^ n) M : ℝ) := by exact_mod_cast Nat.choose_pos hM
      have hratio : ((2 ^ (n - d) * Nat.choose (2 ^ n - 1) (M - 1) : ℕ) : ℝ) /
            ((Finset.powersetCard M (stringsOfLength n)).card : ℝ) =
          (M : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
        rw [Finset.card_powersetCard, card_stringsOfLength, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, mul_div_assoc,
          show (Nat.choose (2 ^ n - 1) (M - 1) : ℝ) / (Nat.choose (2 ^ n) M : ℝ) =
            (M : ℝ) / (2 : ℝ) ^ n from
            (div_eq_div_iff hpos.ne' (pow_ne_zero _ two_ne_zero)).mpr (by linarith [hid]),
          mul_div_left_comm, two_pow_sub_div_two_pow hd, mul_comm]
      linarith
    · rw [ge_iff_le, real_uniformOn_eq_one_of_forall _ hne _ (fun _ _ x _ ↦ by omega)]
      have : (0 : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by positivity
      linarith
end RandomSubsetComplexity

end Papers.arxiv_2210_02564

end
