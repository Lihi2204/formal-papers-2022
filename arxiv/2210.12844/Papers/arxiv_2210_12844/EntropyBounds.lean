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

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Papers.arxiv_2210_12844.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Entropy and Shearer Bounds for Pattern Containment and Occurrences

Formalization under standard Lean axioms of Section 2 and the main entropy inequalities of
Reza Rastegar, *Assorted inequalities for pattern occurrences* (`arXiv:2210.12844`):
support-cardinality entropy boundedness, indexed and multiset forms of Shearer's lemma, the
upper bound on the number of contained patterns `c_d(π)` in terms of `c_ℓ(π)`, the product bound on
pattern occurrence counts `occ_π(v)` over `w ∈ C_ℓ(v)`, the identity-permutation binomial
specialization, and non-vacuity and strict-inequality witnesses on finite permutations including
the benchmark patterns `5274316` and `1234765`.

## Main declarations

- `Papers.arxiv_2210_12844.pmfShannonEntropyReal_le_log_card_support`,
  `Papers.arxiv_2210_12844.shannonEntropyReal_shearer_indexed`,
  `Papers.arxiv_2210_12844.shannonEntropyReal_shearer_multiset`:
  support-based Shannon entropy boundedness and indexed / multiset Shearer inequalities.
- `Papers.arxiv_2210_12844.cardContainedPatternsOn`,
  `Papers.arxiv_2210_12844.containedPatternsSlice`,
  `Papers.arxiv_2210_12844.cardContainedPatternsOn_le`,
  `Papers.arxiv_2210_12844.cardContainedPatterns_rpow_le_prod_cardContainedPatternsOn`,
  `Papers.arxiv_2210_12844.cardContainedPatterns_le_rpow_of_le`,
  `Papers.arxiv_2210_12844.cardContainedPatterns_le_rpow`:
  projection decomposition and upper bound on `c_d(π)`.
- `Papers.arxiv_2210_12844.occTuples`,
  `Papers.arxiv_2210_12844.cardOccProjections`,
  `Papers.arxiv_2210_12844.cardOccProjections_le_occCount`,
  `Papers.arxiv_2210_12844.sum_cardOccProjections_le_occCount_mul`,
  `Papers.arxiv_2210_12844.occCount_le_prod_rpow_of_le`,
  `Papers.arxiv_2210_12844.occCount_le_prod_rpow`:
  occurrence-projection bounds, AM-GM grouping, and product bound on `occ_π(v)`.
- `Papers.arxiv_2210_12844.choose_le_choose_pred_rpow`,
  `Papers.arxiv_2210_12844.perm5274316`, `Papers.arxiv_2210_12844.perm1234765`,
  `Papers.arxiv_2210_12844.exists_strict_cardContainedPatterns_le_rpow`,
  `Papers.arxiv_2210_12844.exists_strict_occCount_le_prod_rpow`:
  binomial specialization, benchmark patterns, and strict-inequality witnesses.

## Source correspondence

Corresponds to `assorted_inequalities.tex` (`arXiv:2210.12844`):
- Section 1, lines 181–193: `cardContainedPatterns_le_rpow` (first inequality, part (a)) and
  `occCount_le_prod_rpow` (first inequality, part (b)).
- Section 1, lines 195–213: `choose_le_choose_pred_rpow`, `perm5274316`, `perm1234765`, and
  concrete instantiation witnesses.
- Section 2, lines 248–256: `pmfShannonEntropyReal_le_log_card_support`,
  `shannonEntropyReal_shearer_indexed`, and `shannonEntropyReal_shearer_multiset`.
- Section 2, lines 259–300 (`\eqref{sh_inst1}`, `\eqref{thm1_ine8}`, `\eqref{thm1_ine9}`,
  `\eqref{eq30}`, `\eqref{eq20}`): `shannonEntropy_uniform_containedPatterns`,
  `cardContainedPatterns_rpow_le_prod_cardContainedPatternsOn`, `containedPatternsSlice`,
  `cardContainedPatternsOn_le`, and `cardContainedPatterns_le_rpow_of_le`.
- Section 2, lines 302–322 (`\eqref{eq1_3}`, `\eqref{eq1_1}`): `shannonEntropy_uniform_occTuples`,
  `cardOccProjections`, `cardOccProjections_le_occCount`,
  `sum_cardOccProjections_le_occCount_mul`, `prod_cardOccProjections_le_avg_pow`, and
  `occCount_le_prod_rpow_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12844

open scoped BigOperators

section EntropyAndShearer

/-- Real-valued Shannon entropy of `PMF.uniformFintype Ω` equals `log (Fintype.card Ω)`. -/
theorem pmfShannonEntropyReal_uniformFintype (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype Ω) =
      Real.log (Fintype.card Ω : ℝ) :=
  (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Ω)).mpr rfl

/-- Boundedness of discrete Shannon entropy by the logarithm of the support cardinality of a `PMF`
on a finite type. -/
theorem pmfShannonEntropyReal_le_log_card_support {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    InformationTheory.pmfShannonEntropyReal p ≤
      Real.log ((Finset.univ.filter (fun x ↦ p x ≠ 0)).card : ℝ) := by
  classical
  let S : Finset Ω := Finset.univ.filter (fun x ↦ p x ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, (p.mem_support_iff x₀).mp hx₀⟩⟩
  have _ : Nonempty ↥S := hSne.coe_sort
  have hsumS : ∑ x : ↥S, p x.1 = 1 := by
    rw [Finset.sum_coe_sort S (fun x ↦ p x)]
    have hsub : ∑ x ∈ S, p x = ∑ x : Ω, p x :=
      Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxS ↦ by
        by_contra hne; exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    rw [hsub, ← tsum_fintype (L := SummationFilter.unconditional Ω), p.tsum_coe]
  let pS : PMF ↥S := ⟨fun x ↦ p x.1, hsumS ▸ hasSum_fintype (fun x : ↥S ↦ p x.1)⟩
  have hmap : pS.map Subtype.val = p := by
    ext y; rw [PMF.map_apply, tsum_fintype]
    change (∑ x : ↥S, if y = x.1 then p x.1 else 0) = p y
    rw [Finset.sum_coe_sort S (fun x ↦ if y = x then p x else 0)]
    by_cases hy : y ∈ S
    · exact (Finset.sum_eq_single y
        (fun x _ hxy ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hxy)
        (fun h ↦ absurd hy h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · have hpy : p y = 0 := by
        by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
      rw [hpy]
      exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hx) hy
  calc
    InformationTheory.pmfShannonEntropyReal p
      = InformationTheory.pmfShannonEntropyReal (pS.map Subtype.val) := by rw [hmap]
    _ = InformationTheory.pmfShannonEntropyReal pS :=
        InformationTheory.pmfShannonEntropyReal_map_of_injective pS Subtype.val_injective
    _ ≤ Real.log (Fintype.card ↥S : ℝ) := InformationTheory.pmfShannonEntropyReal_le_log_card pS
    _ = Real.log (S.card : ℝ) := by rw [Fintype.card_coe]

/-- Boundedness of the pushforward Shannon entropy `H(f_# p)` by `log #(f(supp p))`. -/
theorem pmfShannonEntropyReal_map_le_log_card_image_support {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    [DecidableEq Y] (p : PMF Ω) (f : Ω → Y) :
    InformationTheory.pmfShannonEntropyReal (p.map f) ≤
      Real.log (((Finset.univ.filter (fun x ↦ p x ≠ 0)).image f).card : ℝ) := by
  have himg : Finset.univ.filter (fun y ↦ p.map f y ≠ 0) =
      (Finset.univ.filter (fun x ↦ p x ≠ 0)).image f := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← (p.map f).mem_support_iff y, PMF.mem_support_map_iff]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, (p.mem_support_iff x).mp hx, hfx⟩,
      fun ⟨x, hx, hfx⟩ ↦ ⟨x, (p.mem_support_iff x).mpr hx, hfx⟩⟩
  exact (pmfShannonEntropyReal_le_log_card_support (p.map f)).trans_eq
    (congrArg (fun s : Finset Y ↦ Real.log (s.card : ℝ)) himg)

/-- Support-cardinality entropy bound for a probability measure on a finite space. -/
theorem shannonEntropyReal_le_log_card_support {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] :
    InformationTheory.shannonEntropyReal μ ≤
      Real.log ((Finset.univ.filter (fun x ↦ μ {x} ≠ 0)).card : ℝ) := by
  have hle := pmfShannonEntropyReal_le_log_card_support μ.toPMF
  rw [← InformationTheory.shannonEntropyReal_toMeasure, μ.toPMF_toMeasure] at hle
  refine hle.trans_eq (congrArg (fun k : ℕ ↦ Real.log (k : ℝ)) (congrArg Finset.card ?_))
  ext x; rw [Finset.mem_filter, Finset.mem_filter]; simp [MeasureTheory.Measure.toPMF_apply]

/-- Indexed Shearer's lemma for a finite family `(S a)_{a ∈ s}` (allowing repeated subsets via
indexing over `α`). -/
theorem shannonEntropyReal_shearer_indexed {I α : Type*} [DecidableEq I] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : MeasureTheory.Measure (∀ i : I, X i))
    [MeasureTheory.IsProbabilityMeasure μ] (s : Finset α) (S : α → Finset I) {t : ℕ}
    (hcov : ∀ i : I, t ≤ (s.filter (fun a ↦ i ∈ S a)).card) :
    (t : ℝ) * InformationTheory.shannonEntropyReal μ ≤
      ∑ a ∈ s, InformationTheory.subsetEntropyReal μ (S a) :=
  InformationTheory.natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal μ s S hcov

private lemma sum_fin_list {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (∑ j : Fin L.length, f L[j]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact (Fin.sum_univ_succ fun j : Fin (as.length + 1) ↦ f (a :: as)[j]).trans (by simp)

private lemma length_filter_eq_sum_map {α : Type*} (L : List α) (p : α → Prop)
    [DecidablePred p] :
    (L.map (fun x ↦ if p x then (1 : ℕ) else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases hp : p a <;> simp [hp, Nat.add_comm]

private lemma card_filter_getElem_list {α : Type*} (L : List α) (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun j : Fin L.length ↦ p L[j])).card =
      (Multiset.filter p (L : Multiset α)).card := by
  rw [Multiset.filter_coe, Multiset.coe_card, Finset.card_filter,
    sum_fin_list L (fun x ↦ if p x then (1 : ℕ) else 0), length_filter_eq_sum_map]

/-- Multiset Shearer's lemma for a multiset `𝒜` of coordinate subsets (possibly with repeats) in
which every coordinate `i : I` belongs to at least `t` subsets counted with multiplicity. -/
theorem shannonEntropyReal_shearer_multiset {I : Type*} [DecidableEq I] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : MeasureTheory.Measure (∀ i : I, X i))
    [MeasureTheory.IsProbabilityMeasure μ] (𝒜 : Multiset (Finset I)) {t : ℕ}
    (hcov : ∀ i : I, t ≤ (𝒜.filter (fun A ↦ i ∈ A)).card) :
    (t : ℝ) * InformationTheory.shannonEntropyReal μ ≤
      (𝒜.map (InformationTheory.subsetEntropyReal μ)).sum := by
  induction 𝒜 using Quot.inductionOn with
  | _ L =>
    have hcov' : ∀ i : I,
        t ≤ (Finset.univ.filter (fun j : Fin L.length ↦ i ∈ L[j])).card := fun i ↦ by
      rw [card_filter_getElem_list L (fun A ↦ i ∈ A)]; exact hcov i
    have hsh := shannonEntropyReal_shearer_indexed μ Finset.univ (fun j : Fin L.length ↦ L[j]) hcov'
    rw [sum_fin_list L (InformationTheory.subsetEntropyReal μ), ← Multiset.sum_coe,
      ← Multiset.map_coe] at hsh
    exact hsh

private lemma card_powersetCard_filter_mem {d l : ℕ} (hl : 1 ≤ l) (i : Fin d) :
    (((Finset.univ : Finset (Fin d)).powersetCard l).filter (fun A ↦ i ∈ A)).card =
      (d - 1).choose (l - 1) := by
  have hrhs : ((Finset.univ.erase i).powersetCard (l - 1)).card = (d - 1).choose (l - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [← hrhs]
  refine Finset.card_bij (fun A _ ↦ A.erase i) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA ⊢
    exact ⟨Finset.erase_subset_erase i (Finset.subset_univ A),
      by rw [Finset.card_erase_of_mem hA.2, hA.1]⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2, heq,
      Finset.insert_erase (Finset.mem_filter.mp hA₂).2]
  · intro B hB; simp only [Finset.mem_powersetCard] at hB
    have hiB : i ∉ B := fun hi ↦ (Finset.mem_erase.mp (hB.1 hi)).1 rfl
    refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.card_insert_of_notMem hiB, hB.2, true_and, Finset.mem_insert_self, and_true]; omega

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

private lemma measurable_finset_restrict_fin {d : ℕ} {α : Type*} [MeasurableSpace α]
    (A : Finset (Fin d)) : Measurable (A.restrict : (Fin d → α) → (↥A → α)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private lemma uniform_tuple_entropy_and_shearer {d l : ℕ} {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (A : Finset (Fin d → α))
    (hA : A.Nonempty) (hl : 1 ≤ l) :
    (A.card : ℝ) ^ ((d - 1).choose (l - 1) : ℝ) ≤
      ∏ B ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
        ((A.image B.restrict).card : ℝ) := by
  let _ : Fintype α := Fintype.ofFinite α
  have _ : Nonempty ↥A := hA.coe_sort
  let p : PMF (Fin d → α) := (PMF.uniformFintype ↥A).map Subtype.val
  let μ : MeasureTheory.Measure (Fin d → α) := p.toMeasure
  have hH_univ : InformationTheory.shannonEntropyReal μ = Real.log (A.card : ℝ) := by
    rw [InformationTheory.shannonEntropyReal_toMeasure,
      InformationTheory.pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective,
      pmfShannonEntropyReal_uniformFintype, Fintype.card_coe]
  have hH_sub : ∀ B : Finset (Fin d),
      InformationTheory.subsetEntropyReal μ B ≤ Real.log ((A.image B.restrict).card : ℝ) := by
    intro B
    rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map _ p (measurable_finset_restrict_fin B),
      InformationTheory.shannonEntropyReal_toMeasure, PMF.map_comp]
    have hle := pmfShannonEntropyReal_map_le_log_card_image_support (PMF.uniformFintype ↥A)
      (fun x : ↥A ↦ B.restrict x.1)
    have himg : (Finset.univ.filter (fun x : ↥A ↦ PMF.uniformFintype ↥A x ≠ 0)).image
        (fun x : ↥A ↦ B.restrict x.1) = A.image B.restrict := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      refine ⟨fun ⟨x, _, hxy⟩ ↦ ⟨x.1, x.2, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, ?_, hxy⟩⟩
      rw [PMF.uniformFintype_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    exact hle.trans_eq (congrArg (fun s : Finset (↥B → α) ↦ Real.log (s.card : ℝ)) himg)
  have hsh := shannonEntropyReal_shearer_indexed μ
    ((Finset.univ : Finset (Fin d)).powersetCard l) id
    fun i ↦ (card_powersetCard_filter_mem hl i).ge
  have hlog : (((d - 1).choose (l - 1) : ℕ) : ℝ) * Real.log (A.card : ℝ) ≤
      ∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
        Real.log ((A.image B.restrict).card : ℝ) :=
    hH_univ ▸ hsh.trans (Finset.sum_le_sum fun B _ ↦ hH_sub B)
  have hexp := Real.exp_le_exp.mpr hlog
  rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hA.card_pos), Real.exp_sum] at hexp
  exact hexp.trans_eq (Finset.prod_congr rfl fun B _ ↦
    Real.exp_log (Nat.cast_pos.mpr (hA.image B.restrict).card_pos))

end EntropyAndShearer

section PatternCountEntropyBound

private lemma eq_of_mem_filter_lt_card_eq {α : Type*} [LinearOrder α] {Y : Finset α}
    {x y : α} (hx : x ∈ Y) (hy : y ∈ Y)
    (hcard : (Y.filter (· < x)).card = (Y.filter (· < y)).card) : x = y := by
  have hlt : ∀ {a b : α}, a ∈ Y → b ∈ Y → a < b →
      (Y.filter (· < a)).card < (Y.filter (· < b)).card := fun {a b} ha _ hab ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hab⟩, fun heq ↦ ?_⟩)
    have ha_in : a ∈ Y.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at ha_in; exact lt_irrefl a (Finset.mem_filter.mp ha_in).2
  rcases lt_trichotomy x y with h | h | h
  · exact absurd (hlt hx hy h) (by omega)
  · exact h
  · exact absurd (hlt hy hx h) (by omega)

private lemma card_image_filter_lt_eq {ι α : Type*} [Fintype ι] [LinearOrder α]
    {f : ι → α} (hf : Function.Injective f) {Y : Finset α} (hY : Finset.univ.image f = Y)
    (p : ι) :
    (Y.filter (· < f p)).card = (Finset.univ.filter (fun q : ι ↦ f q < f p)).card := by
  rw [← hY, ← Finset.card_image_of_injective _ hf]
  congr 1; ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨q, hqx⟩, hlt⟩ ↦ ⟨q, hqx ▸ hlt, hqx⟩, ?_⟩
  rintro ⟨q, hlt, rfl⟩; exact ⟨⟨q, rfl⟩, hlt⟩

private lemma eq_of_strictMono_image_eq {ι α : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder α]
    {f₁ f₂ : ι → α} (h₁ : StrictMono f₁) (h₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  let Y := Finset.univ.image f₁
  funext p
  have hlt₁ := card_image_filter_lt_eq h₁.injective (rfl : Finset.univ.image f₁ = Y) p
  have hlt₂ := card_image_filter_lt_eq h₂.injective himg.symm p
  have hflt : Finset.univ.filter (fun q : ι ↦ f₁ q < f₁ p) =
      Finset.univ.filter (fun q : ι ↦ f₂ q < f₂ p) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h₁.lt_iff_lt.trans h₂.lt_iff_lt.symm
  have hp₂ : f₂ p ∈ Y := by
    dsimp only [Y]; rw [himg]; exact Finset.mem_image_of_mem f₂ (Finset.mem_univ p)
  exact eq_of_mem_filter_lt_card_eq (Y := Y)
    (Finset.mem_image_of_mem f₁ (Finset.mem_univ p)) hp₂
    (hlt₁.trans ((congrArg Finset.card hflt).trans hlt₂.symm))

/-- The set of restricted tuples `v|_A : A → Fin d` arising from `v ∈ containedPatterns d π`. -/
def containedPatternsOn {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin d)) :
    Finset (↥A → Fin d) :=
  (containedPatterns d π).image (fun v : Equiv.Perm (Fin d) ↦ A.restrict (v : Fin d → Fin d))

theorem containedPatternsOn_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin d)) :
    containedPatternsOn π A =
      (containedPatterns d π).image
        (fun v : Equiv.Perm (Fin d) ↦ A.restrict (v : Fin d → Fin d)) := rfl

@[simp, grind =] theorem mem_containedPatternsOn_iff {n d : ℕ} {π : Equiv.Perm (Fin n)}
    {A : Finset (Fin d)} {g : ↥A → Fin d} :
    g ∈ containedPatternsOn π A ↔
      ∃ v ∈ containedPatterns d π, A.restrict (v : Fin d → Fin d) = g := by
  rw [containedPatternsOn_def, Finset.mem_image]

/-- The cardinality `c_d(π; A) = #{v|_A : v ∈ C_d(π)}` of distinct `A`-restrictions among patterns
of length `d` occurring in `π`. -/
def cardContainedPatternsOn {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin d)) : ℕ :=
  ((containedPatterns d π).image (fun v : Equiv.Perm (Fin d) ↦ A.restrict (v : Fin d → Fin d))).card

theorem cardContainedPatternsOn_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin d)) :
    cardContainedPatternsOn π A =
      ((containedPatterns d π).image
        (fun v : Equiv.Perm (Fin d) ↦ A.restrict (v : Fin d → Fin d))).card := rfl

theorem cardContainedPatternsOn_eq_card {n d : ℕ} (π : Equiv.Perm (Fin n))
    (A : Finset (Fin d)) :
    cardContainedPatternsOn π A = (containedPatternsOn π A).card := rfl

/-- The slice of `containedPatternsOn π A` consisting of restricted tuples whose standardization
equals `η ∈ S_l`. -/
def containedPatternsSlice {n d l : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin d))
    (hA : A.card = l) (η : Equiv.Perm (Fin l)) : Finset (↥A → Fin d) :=
  (containedPatternsOn π A).filter fun g ↦
    ∀ p q : Fin l,
      g ⟨PatternPerm.enumFinset A (p.cast hA.symm), PatternPerm.enumFinset_mem A _⟩ <
        g ⟨PatternPerm.enumFinset A (q.cast hA.symm), PatternPerm.enumFinset_mem A _⟩ ↔
      η p < η q

theorem containedPatternsSlice_def {n d l : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin d))
    (hA : A.card = l) (η : Equiv.Perm (Fin l)) :
    containedPatternsSlice π A hA η =
      (containedPatternsOn π A).filter (fun g ↦
        ∀ p q : Fin l,
          g ⟨PatternPerm.enumFinset A (p.cast hA.symm), PatternPerm.enumFinset_mem A _⟩ <
            g ⟨PatternPerm.enumFinset A (q.cast hA.symm), PatternPerm.enumFinset_mem A _⟩ ↔
          η p < η q) := rfl

@[simp, grind =] theorem mem_containedPatternsSlice_iff {n d l : ℕ} {π : Equiv.Perm (Fin n)}
    {A : Finset (Fin d)} {hA : A.card = l} {η : Equiv.Perm (Fin l)} {g : ↥A → Fin d} :
    g ∈ containedPatternsSlice π A hA η ↔
      g ∈ containedPatternsOn π A ∧
        IsOrderIsomorphic
          (fun p : Fin l ↦ g ⟨PatternPerm.enumFinset A (p.cast hA.symm),
            PatternPerm.enumFinset_mem A _⟩) η := by
  rw [containedPatternsSlice_def, Finset.mem_filter, isOrderIsomorphic_def]

/-- Partition of `containedPatternsOn π A` into slices indexed by `η ∈ containedPatterns l π`. -/
theorem biUnion_containedPatternsSlice_eq {n d l : ℕ} (π : Equiv.Perm (Fin n))
    {A : Finset (Fin d)} (hA : A.card = l) :
    (containedPatterns l π).biUnion (containedPatternsSlice π A hA) =
      containedPatternsOn π A := by
  ext g; simp only [Finset.mem_biUnion, mem_containedPatternsSlice_iff]
  refine ⟨fun ⟨_, _, hg, _⟩ ↦ hg, fun hg ↦ ?_⟩
  rcases mem_containedPatternsOn_iff.mp hg with ⟨v, hv, rfl⟩
  have hη : redSubpermOfCard v A hA ∈ containedPatterns l π := by
    rw [mem_containedPatterns_iff] at hv ⊢
    exact hv.trans ⟨A, (mem_occSets_iff_of_card_eq hA).mpr rfl⟩
  exact ⟨redSubpermOfCard v A hA, hη, hg, (redSubpermOfCard_eq_iff (π := v) hA).mp rfl⟩

/-- Pairwise disjointness of the slices `containedPatternsSlice π A hA η` across `η`. -/
theorem pairwiseDisjoint_containedPatternsSlice {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (A : Finset (Fin d)) (hA : A.card = l) (S : Set (Equiv.Perm (Fin l))) :
    S.PairwiseDisjoint (containedPatternsSlice π A hA) := by
  intro η₁ _ η₂ _ hne
  refine Finset.disjoint_left.mpr fun g h₁ h₂ ↦ ?_
  rw [mem_containedPatternsSlice_iff] at h₁ h₂
  rcases mem_containedPatternsOn_iff.mp h₁.1 with ⟨v, _, rfl⟩
  exact hne (((redSubpermOfCard_eq_iff hA).mpr h₁.2).symm.trans
    ((redSubpermOfCard_eq_iff hA).mpr h₂.2))

/-- Each slice `containedPatternsSlice π A hA η` has cardinality at most `d.choose l`. -/
theorem card_containedPatternsSlice_le {n d l : ℕ} (π : Equiv.Perm (Fin n))
    {A : Finset (Fin d)} (hA : A.card = l) (η : Equiv.Perm (Fin l)) :
    (containedPatternsSlice π A hA η).card ≤ d.choose l := by
  have hle : (containedPatternsSlice π A hA η).card ≤
      ((Finset.univ : Finset (Fin d)).powersetCard l).card := by
    refine Finset.card_le_card_of_injOn (fun g ↦ Finset.univ.image g) ?_ ?_
    · intro g hg
      have hg' := Finset.mem_coe.mp hg
      rw [mem_containedPatternsSlice_iff] at hg'
      rcases mem_containedPatternsOn_iff.mp hg'.1 with ⟨v, _, rfl⟩
      have hinj : Function.Injective (A.restrict (v : Fin d → Fin d)) :=
        fun a₁ a₂ ha ↦ Subtype.ext (v.injective ha)
      dsimp only
      rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_image_of_injective _ hinj]
      exact ⟨Finset.subset_univ _, by simpa using hA⟩
    · intro g₁ hg₁ g₂ hg₂ himg
      dsimp only at himg
      have hg₁' := Finset.mem_coe.mp hg₁
      have hg₂' := Finset.mem_coe.mp hg₂
      rw [mem_containedPatternsSlice_iff] at hg₁' hg₂'
      rcases mem_containedPatternsOn_iff.mp hg₁'.1 with ⟨v₁, _, rfl⟩
      rcases mem_containedPatternsOn_iff.mp hg₂'.1 with ⟨v₂, _, rfl⟩
      let eA : Fin l → ↥A := fun p ↦
        ⟨PatternPerm.enumFinset A (p.cast hA.symm), PatternPerm.enumFinset_mem A _⟩
      have heA_inj : Function.Injective eA := fun _ _ hp ↦
        Fin.cast_injective hA.symm ((PatternPerm.enumFinset A).injective (congrArg Subtype.val hp))
      have heA_surj : Function.Surjective eA := by
        rintro ⟨a, haA⟩
        have ha' : a ∈ Finset.univ.map (PatternPerm.enumFinset A).toEmbedding := by
          rwa [PatternPerm.map_univ_enumFinset]
        rcases Finset.mem_map.mp ha' with ⟨k, _, rfl⟩
        exact ⟨k.cast hA, Subtype.ext (by simp [eA])⟩
      let f₁ : Fin l → Fin d := fun p ↦ v₁ (eA p).1
      let f₂ : Fin l → Fin d := fun p ↦ v₂ (eA p).1
      have himg_eq : ∀ v : Equiv.Perm (Fin d),
          Finset.univ.image (fun p ↦ v (eA p).1) =
            Finset.univ.image (A.restrict (v : Fin d → Fin d)) :=
        fun v ↦ by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨p, hp⟩ ↦ ⟨eA p, hp⟩,
            fun ⟨a, ha⟩ ↦ let ⟨p, hp⟩ := heA_surj a; ⟨p, hp.symm ▸ ha⟩⟩
      let Y : Finset (Fin d) := Finset.univ.image f₁
      have hY₂ : Finset.univ.image f₂ = Y := (himg_eq v₂).trans (himg.symm.trans (himg_eq v₁).symm)
      have hiso : IsOrderIsomorphic f₁ f₂ := hg₁'.2.trans hg₂'.2.symm
      have hf_eq : ∀ p : Fin l, f₁ p = f₂ p := fun p ↦ by
        have hlt₁ := card_image_filter_lt_eq (fun _ _ h ↦ heA_inj (Subtype.ext (v₁.injective h)))
          (rfl : Finset.univ.image f₁ = Y) p
        have hlt₂ := card_image_filter_lt_eq (fun _ _ h ↦ heA_inj (Subtype.ext (v₂.injective h)))
          hY₂ p
        have hflt : Finset.univ.filter (fun q : Fin l ↦ f₁ q < f₁ p) =
            Finset.univ.filter (fun q : Fin l ↦ f₂ q < f₂ p) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiso q p
        exact eq_of_mem_filter_lt_card_eq (Y := Y)
          (Finset.mem_image_of_mem f₁ (Finset.mem_univ p))
          (hY₂ ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ p))
          (hlt₁.trans ((congrArg Finset.card hflt).trans hlt₂.symm))
      funext a; obtain ⟨p, rfl⟩ := heA_surj a; exact hf_eq p
  simpa [Finset.card_powersetCard] using hle

/-- Bound `c_d(π; A) ≤ C(d, l) * c_l(π)` on the restriction projection onto an `l`-subset `A`. -/
theorem cardContainedPatternsOn_le {n d l : ℕ} (π : Equiv.Perm (Fin n))
    {A : Finset (Fin d)} (hA : A.card = l) :
    cardContainedPatternsOn π A ≤ d.choose l * cardContainedPatterns l π := by
  classical
  rw [cardContainedPatternsOn_eq_card, ← biUnion_containedPatternsSlice_eq π hA,
    Finset.card_biUnion (pairwiseDisjoint_containedPatternsSlice π A hA _),
    cardContainedPatterns_def]
  calc
    ∑ η ∈ containedPatterns l π, (containedPatternsSlice π A hA η).card
      ≤ ∑ _η ∈ containedPatterns l π, d.choose l :=
        Finset.sum_le_sum fun η _ ↦ card_containedPatternsSlice_le π hA η
    _ = d.choose l * (containedPatterns l π).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Uniform probability distribution on `containedPatterns d π` embedded into `Fin d → Fin d` when
`d ≤ n`. -/
noncomputable def uniformContainedPatternsPMF {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hdn : d ≤ n) : PMF (Fin d → Fin d) :=
  (@PMF.uniformFintype ↥(containedPatterns d π) _
    (containedPatterns_nonempty_of_le π hdn).coe_sort).map
    fun v ↦ (v.1 : Fin d → Fin d)

/-- Explicit uniform-entropy identity `H(v) = log c_d(π)` for a uniformly chosen pattern from
`C_d(π)` when `d ≤ n`. -/
theorem shannonEntropy_uniform_containedPatterns {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hdn : d ≤ n) :
    InformationTheory.shannonEntropyReal (uniformContainedPatternsPMF π hdn).toMeasure =
      Real.log (cardContainedPatterns d π : ℝ) := by
  have _ : Nonempty ↥(containedPatterns d π) := (containedPatterns_nonempty_of_le π hdn).coe_sort
  have hinj : Function.Injective (fun v : ↥(containedPatterns d π) ↦ (v.1 : Fin d → Fin d)) :=
    fun v₁ v₂ h ↦ Subtype.ext (Equiv.Perm.ext (congrFun h))
  rw [uniformContainedPatternsPMF, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ hinj,
    pmfShannonEntropyReal_uniformFintype, Fintype.card_coe, cardContainedPatterns_def]

private lemma cardContainedPatterns_rpow_le_prod_of_le_n {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (hl : 1 ≤ l) (hdn : d ≤ n) :
    (cardContainedPatterns d π : ℝ) ^ ((d - 1).choose (l - 1) : ℝ) ≤
      ∏ A ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
        (cardContainedPatternsOn π A : ℝ) := by
  let μ : MeasureTheory.Measure (Fin d → Fin d) := (uniformContainedPatternsPMF π hdn).toMeasure
  have hH_univ := shannonEntropy_uniform_containedPatterns π hdn
  have hH_sub : ∀ A : Finset (Fin d),
      InformationTheory.subsetEntropyReal μ A ≤ Real.log (cardContainedPatternsOn π A : ℝ) := by
    intro A
    have _ : Nonempty ↥(containedPatterns d π) :=
      (containedPatterns_nonempty_of_le π hdn).coe_sort
    rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map _ _ (measurable_finset_restrict_fin A),
      InformationTheory.shannonEntropyReal_toMeasure, uniformContainedPatternsPMF, PMF.map_comp]
    have hle := pmfShannonEntropyReal_map_le_log_card_image_support
      (@PMF.uniformFintype ↥(containedPatterns d π) _
        (containedPatterns_nonempty_of_le π hdn).coe_sort)
      (fun v : ↥(containedPatterns d π) ↦ A.restrict (v.1 : Fin d → Fin d))
    have himg : (Finset.univ.filter (fun v : ↥(containedPatterns d π) ↦
        (@PMF.uniformFintype ↥(containedPatterns d π) _
          (containedPatterns_nonempty_of_le π hdn).coe_sort) v ≠ 0)).image
        (fun v : ↥(containedPatterns d π) ↦ A.restrict (v.1 : Fin d → Fin d)) =
        containedPatternsOn π A := by
      ext g
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        mem_containedPatternsOn_iff]
      refine ⟨fun ⟨v, _, hvg⟩ ↦ ⟨v.1, v.2, hvg⟩, fun ⟨v, hv, hvg⟩ ↦ ⟨⟨v, hv⟩, ?_, hvg⟩⟩
      rw [PMF.uniformFintype_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    rw [cardContainedPatternsOn_eq_card]
    exact hle.trans_eq (congrArg (fun s : Finset (↥A → Fin d) ↦ Real.log (s.card : ℝ)) himg)
  have hsh := shannonEntropyReal_shearer_indexed μ
    ((Finset.univ : Finset (Fin d)).powersetCard l) id
    fun i ↦ (card_powersetCard_filter_mem hl i).ge
  have hlog : (((d - 1).choose (l - 1) : ℕ) : ℝ) * Real.log (cardContainedPatterns d π : ℝ) ≤
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
        Real.log (cardContainedPatternsOn π A : ℝ) :=
    hH_univ ▸ hsh.trans (Finset.sum_le_sum fun A _ ↦ hH_sub A)
  have hcd_pos : (0 : ℝ) < cardContainedPatterns d π :=
    Nat.cast_pos.mpr (cardContainedPatterns_pos_of_le π hdn)
  have hproj_pos : ∀ A ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
      (0 : ℝ) < cardContainedPatternsOn π A := fun A _ ↦ by
    obtain ⟨v, hv⟩ := containedPatterns_nonempty_of_le π hdn
    rw [cardContainedPatternsOn_eq_card]
    exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨A.restrict (v : Fin d → Fin d),
      mem_containedPatternsOn_iff.mpr ⟨v, hv, rfl⟩⟩)
  have hexp := Real.exp_le_exp.mpr hlog
  rw [mul_comm, ← Real.rpow_def_of_pos hcd_pos, Real.exp_sum] at hexp
  exact hexp.trans_eq (Finset.prod_congr rfl fun A hA ↦ Real.exp_log (hproj_pos A hA))

/-- Shearer-based projection bound on `c_d(π)` across all `l`-element subsets of `Fin d`. -/
theorem cardContainedPatterns_rpow_le_prod_cardContainedPatternsOn {n d l : ℕ}
    (π : Equiv.Perm (Fin n)) (hl : 1 ≤ l) (hld : l ≤ d) :
    (cardContainedPatterns d π : ℝ) ^ ((d - 1).choose (l - 1) : ℝ) ≤
      ∏ A ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
        (cardContainedPatternsOn π A : ℝ) := by
  rcases le_or_gt d n with hdn | hnd
  · exact cardContainedPatterns_rpow_le_prod_of_le_n π hl hdn
  · have hpos : ((d - 1).choose (l - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [cardContainedPatterns_of_gt π hnd, Nat.cast_zero, Real.zero_rpow hpos]
    exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma cardContainedPatterns_le_rpow_of_le_n {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (hl : 1 ≤ l) (hld : l ≤ d) (hdn : d ≤ n) :
    (cardContainedPatterns d π : ℝ) ≤
      ((cardContainedPatterns l π : ℝ) * (d.choose l : ℝ)) ^ ((d : ℝ) / (l : ℝ)) := by
  let k : ℝ := ((d - 1).choose (l - 1) : ℝ)
  let M : ℝ := (cardContainedPatterns l π : ℝ) * (d.choose l : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hM_nn : 0 ≤ M := by positivity
  have hprod_le :
      ∏ A ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
          (cardContainedPatternsOn π A : ℝ) ≤ M ^ (d.choose l : ℝ) := by
    calc
      ∏ A ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
          (cardContainedPatternsOn π A : ℝ)
        ≤ ∏ _A ∈ (Finset.univ : Finset (Fin d)).powersetCard l, M := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun A hA ↦ ?_
            have hle : (cardContainedPatternsOn π A : ℝ) ≤
                (d.choose l : ℝ) * (cardContainedPatterns l π : ℝ) := by
              exact_mod_cast cardContainedPatternsOn_le π (Finset.mem_powersetCard.mp hA).2
            simpa [M, mul_comm] using hle
      _ = M ^ ((Finset.univ : Finset (Fin d)).powersetCard l).card := Finset.prod_const _
      _ = M ^ (d.choose l : ℝ) := by
            rw [Finset.card_powersetCard, Finset.card_fin, ← Real.rpow_natCast]
  have hbase := (cardContainedPatterns_rpow_le_prod_of_le_n π hl hdn).trans hprod_le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbase
    (inv_pos.mpr hk_pos).le
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hk_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hM_nn] at hrpow
  have hbinom : d * (d - 1).choose (l - 1) = d.choose l * l := by
    have h := Nat.add_one_mul_choose_eq (d - 1) (l - 1)
    rwa [show (d - 1) + 1 = d by omega, show (l - 1) + 1 = l by omega] at h
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hexp_eq : (d.choose l : ℝ) * k⁻¹ = (d : ℝ) / (l : ℝ) := by
    have hbinom_r : (d : ℝ) * ((d - 1).choose (l - 1) : ℝ) = (d.choose l : ℝ) * (l : ℝ) := by
      exact_mod_cast hbinom
    dsimp only [k]; rw [← div_eq_mul_inv, div_eq_div_iff hk_pos.ne' hl_pos.ne']; linarith
  rwa [hexp_eq] at hrpow

/-- General upper bound `c_d(π) ≤ (c_l(π) * C(d, l)) ^ (d / l)` valid for all `1 ≤ l ≤ d` and
`n : ℕ`. -/
theorem cardContainedPatterns_le_rpow_of_le {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (hl : 1 ≤ l) (hld : l ≤ d) :
    (cardContainedPatterns d π : ℝ) ≤
      ((cardContainedPatterns l π : ℝ) * (d.choose l : ℝ)) ^ ((d : ℝ) / (l : ℝ)) := by
  rcases le_or_gt d n with hdn | hnd
  · exact cardContainedPatterns_le_rpow_of_le_n π hl hld hdn
  · rw [cardContainedPatterns_of_gt π hnd, Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _

/-- Upper bound `c_d(π) ≤ (c_l(π) * C(d, l)) ^ (d / l)` for all `1 ≤ l < d < n` and
`π ∈ S_n`. -/
theorem cardContainedPatterns_le_rpow {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (hl : 1 ≤ l) (hld : l < d) (hdn : d < n) :
    (cardContainedPatterns d π : ℝ) ≤
      ((cardContainedPatterns l π : ℝ) * (d.choose l : ℝ)) ^ ((d : ℝ) / (l : ℝ)) :=
  cardContainedPatterns_le_rpow_of_le_n π hl hld.le hdn.le

end PatternCountEntropyBound

section PatternOccEntropyBound

/-- Finset of all strictly increasing occurrence tuples `e : Fin d → Fin n` of the pattern `v` in
`π`. -/
def occTuples {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    Finset (Fin d → Fin n) :=
  (occSets π v).attach.image fun E ↦ ((occOrderEmbEquiv π v E).1 : Fin d → Fin n)

theorem occTuples_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    occTuples π v =
      (occSets π v).attach.image fun E ↦ ((occOrderEmbEquiv π v E).1 : Fin d → Fin n) := rfl

/-- Membership in `occTuples π v` characterizes the strictly increasing occurrence embeddings of
`v` in `π`. -/
theorem mem_occTuples_iff {n d : ℕ} {π : Equiv.Perm (Fin n)} {v : Equiv.Perm (Fin d)}
    {σ : Fin d → Fin n} :
    σ ∈ occTuples π v ↔
      ∃ e : Fin d ↪o Fin n, IsOrderIsomorphic (π ∘ e) v ∧ (e : Fin d → Fin n) = σ := by
  rw [occTuples_def, Finset.mem_image]
  refine ⟨fun ⟨E, _, hE⟩ ↦ ⟨(occOrderEmbEquiv π v E).1, (occOrderEmbEquiv π v E).2, hE⟩, ?_⟩
  rintro ⟨e, he, rfl⟩
  exact ⟨(occOrderEmbEquiv π v).symm ⟨e, he⟩, Finset.mem_attach _ _, by simp⟩

/-- The cardinality of `occTuples π v` equals `occCount π v`. -/
theorem card_occTuples {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    (occTuples π v).card = occCount π v := by
  have hinj : Function.Injective
      (fun E : {E : Finset (Fin n) // E ∈ occSets π v} ↦
        ((occOrderEmbEquiv π v E).1 : Fin d → Fin n)) := fun _ _ h ↦
    (occOrderEmbEquiv π v).injective (Subtype.ext (DFunLike.coe_injective h))
  rw [occTuples_def, Finset.card_image_of_injective _ hinj, Finset.card_attach, occCount_def]

/-- The support cardinality `#supp σ(B)` of the coordinate restriction of occurrence tuples
`σ ∈ occTuples π v` to `B : Finset (Fin d)`. -/
def cardOccProjections {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (B : Finset (Fin d)) : ℕ :=
  ((occTuples π v).image B.restrict).card

theorem cardOccProjections_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (B : Finset (Fin d)) :
    cardOccProjections π v B = ((occTuples π v).image B.restrict).card := rfl

/-- If `B ∈ occSets v w`, each restricted occurrence tuple `B.restrict e` determines an occurrence
subset `B.map e.toEmbedding ∈ occSets π w`, yielding `#supp σ(B) ≤ occ_π(w)`. -/
theorem cardOccProjections_le_occCount {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) {w : Equiv.Perm (Fin l)} {B : Finset (Fin d)}
    (hB : B ∈ occSets v w) :
    cardOccProjections π v B ≤ occCount π w := by
  rw [cardOccProjections_def, occCount_def]
  refine Finset.card_le_card_of_injOn (fun g ↦ Finset.univ.image g) ?_ ?_
  · intro g hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨σ, hσ, rfl⟩
    rcases mem_occTuples_iff.mp hσ with ⟨e, he, rfl⟩
    have himg : Finset.univ.image (B.restrict (e : Fin d → Fin n)) = B.map e.toEmbedding := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨b.1, b.2, hb⟩, fun ⟨b, hbB, hbx⟩ ↦ ⟨⟨b, hbB⟩, hbx⟩⟩
    dsimp only; rw [Finset.mem_coe, himg]
    exact map_mem_occSets_of_isOrderIsomorphic he hB
  · intro g₁ hg₁ g₂ hg₂ himg
    dsimp only at himg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg₁) with ⟨σ₁, hσ₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg₂) with ⟨σ₂, hσ₂, rfl⟩
    rcases mem_occTuples_iff.mp hσ₁ with ⟨e₁, _, rfl⟩
    rcases mem_occTuples_iff.mp hσ₂ with ⟨e₂, _, rfl⟩
    exact eq_of_strictMono_image_eq (fun _ _ ha ↦ e₁.strictMono ha)
      (fun _ _ ha ↦ e₂.strictMono ha) himg

/-- Sum of occurrence-projection cardinalities over `B ∈ ℬ_v(w)` is at most
`occ_v(w) * occ_π(w)`. -/
theorem sum_cardOccProjections_le_occCount_mul {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (w : Equiv.Perm (Fin l)) :
    ∑ B ∈ occSets v w, cardOccProjections π v B ≤ occCount v w * occCount π w := by
  calc
    ∑ B ∈ occSets v w, cardOccProjections π v B
      ≤ ∑ _B ∈ occSets v w, occCount π w :=
        Finset.sum_le_sum fun B hB ↦ cardOccProjections_le_occCount π v hB
    _ = occCount v w * occCount π w := by
        rw [Finset.sum_const, smul_eq_mul, ← occCount_def v w]

/-- Uniform probability distribution on `occTuples π v` when `0 < occCount π v`. -/
noncomputable def uniformOccTuplesPMF {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (hpos : 0 < occCount π v) : PMF (Fin d → Fin n) :=
  let hne : (occTuples π v).Nonempty := Finset.card_pos.mp (by rwa [card_occTuples])
  (@PMF.uniformFintype ↥(occTuples π v) _ hne.coe_sort).map Subtype.val

/-- Explicit uniform-entropy identity `H(σ) = log occ_π(v)` for a uniformly chosen occurrence of
`v` in `π` when `0 < occCount π v`. -/
theorem shannonEntropy_uniform_occTuples {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (hpos : 0 < occCount π v) :
    InformationTheory.shannonEntropyReal (uniformOccTuplesPMF π v hpos).toMeasure =
      Real.log (occCount π v : ℝ) := by
  have hne : (occTuples π v).Nonempty := Finset.card_pos.mp (by rwa [card_occTuples])
  have _ : Nonempty ↥(occTuples π v) := hne.coe_sort
  rw [uniformOccTuplesPMF, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective,
    pmfShannonEntropyReal_uniformFintype, Fintype.card_coe, card_occTuples]

/-- Shearer projection bound for occurrence tuples:
`occ_π(v) ^ C(d - 1, l - 1) ≤ ∏_{B ∈ [d]_l} #supp σ(B)`. -/
theorem occCount_rpow_le_prod_cardOccProjections {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (hl : 1 ≤ l) (hld : l ≤ d) :
    (occCount π v : ℝ) ^ ((d - 1).choose (l - 1) : ℝ) ≤
      ∏ B ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
        (cardOccProjections π v B : ℝ) := by
  rcases (occTuples π v).eq_empty_or_nonempty with hemp | hne
  · have hzero : occCount π v = 0 := by rw [← card_occTuples, hemp, Finset.card_empty]
    have hpos : ((d - 1).choose (l - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [hzero, Nat.cast_zero, Real.zero_rpow hpos]
    exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · have hsh := uniform_tuple_entropy_and_shearer (occTuples π v) hne hl
    simpa [card_occTuples, cardOccProjections_def] using hsh

/-- AM-GM bound on the product of occurrence-projection cardinalities over `B ∈ ℬ_v(w)` for
`w ∈ C_l(v)`. -/
theorem prod_cardOccProjections_le_avg_pow {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) {w : Equiv.Perm (Fin l)} (hw : w ∈ containedPatterns l v) :
    (∏ B ∈ occSets v w, (cardOccProjections π v B : ℝ)) ≤
      ((∑ B ∈ occSets v w, (cardOccProjections π v B : ℝ)) /
        (occCount v w : ℝ)) ^ occCount v w := by
  have hm_pos : (0 : ℝ) < occCount v w :=
    Nat.cast_pos.mpr ((containsPerm_iff_occCount_pos v w).mp (mem_containedPatterns_iff.mp hw))
  have hsum_wt : ∑ _B ∈ occSets v w, (occCount v w : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← occCount_def, mul_inv_cancel₀ hm_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (occSets v w)
    (fun _ ↦ (occCount v w : ℝ)⁻¹) (fun B ↦ (cardOccProjections π v B : ℝ))
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hsum_wt (fun _ _ ↦ Nat.cast_nonneg _)
  rw [← real_finset_prod_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Finset.mul_sum,
    ← div_eq_inv_mul] at hamgm
  have hprod_nn : 0 ≤ ∏ B ∈ occSets v w, (cardOccProjections π v B : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm (occCount v w)
  rwa [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hprod_nn,
    inv_mul_cancel₀ hm_pos.ne', Real.rpow_one] at hpow

/-- Combining AM-GM with the sum bound over `ℬ_v(w)` gives
`∏_{B ∈ ℬ_v(w)} #supp σ(B) ≤ occ_π(w) ^ occ_v(w)`. -/
theorem prod_cardOccProjections_le_occCount_pow {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) {w : Equiv.Perm (Fin l)} (hw : w ∈ containedPatterns l v) :
    (∏ B ∈ occSets v w, (cardOccProjections π v B : ℝ)) ≤
      (occCount π w : ℝ) ^ occCount v w := by
  have hm_pos : (0 : ℝ) < occCount v w :=
    Nat.cast_pos.mpr ((containsPerm_iff_occCount_pos v w).mp (mem_containedPatterns_iff.mp hw))
  have hsum_r : (∑ B ∈ occSets v w, (cardOccProjections π v B : ℝ)) ≤
      (occCount v w : ℝ) * (occCount π w : ℝ) := by
    exact_mod_cast sum_cardOccProjections_le_occCount_mul π v w
  have hdiv : (∑ B ∈ occSets v w, (cardOccProjections π v B : ℝ)) / (occCount v w : ℝ) ≤
      (occCount π w : ℝ) := by
    rw [div_le_iff₀ hm_pos]; simpa [mul_comm] using hsum_r
  have hdiv_nn : 0 ≤ (∑ B ∈ occSets v w, (cardOccProjections π v B : ℝ)) / (occCount v w : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hm_pos.le
  exact (prod_cardOccProjections_le_avg_pow π v hw).trans (pow_le_pow_left₀ hdiv_nn hdiv _)

/-- General product inequality `occ_π(v) ≤ ∏_{w ∈ C_l(v)} occ_π(w) ^ (occ_v(w) / C(d-1, l-1))`
valid for all `1 ≤ l ≤ d` and `n : ℕ`. -/
theorem occCount_le_prod_rpow_of_le {n d l : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (hl : 1 ≤ l) (hld : l ≤ d) :
    (occCount π v : ℝ) ≤
      ∏ w ∈ containedPatterns l v,
        (occCount π w : ℝ) ^ ((occCount v w : ℝ) / ((d - 1).choose (l - 1) : ℝ)) := by
  let k : ℝ := ((d - 1).choose (l - 1) : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpart :
      (∏ B ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
          (cardOccProjections π v B : ℝ)) =
        ∏ w ∈ containedPatterns l v,
          ∏ B ∈ occSets v w, (cardOccProjections π v B : ℝ) := by
    rw [← disjiUnion_containedPatterns_occSets (l := l) v, Finset.prod_disjiUnion]
  have hbound :
      (occCount π v : ℝ) ^ k ≤
        ∏ w ∈ containedPatterns l v, (occCount π w : ℝ) ^ (occCount v w : ℝ) := by
    calc
      (occCount π v : ℝ) ^ k
        ≤ ∏ B ∈ (Finset.univ : Finset (Fin d)).powersetCard l,
            (cardOccProjections π v B : ℝ) :=
          occCount_rpow_le_prod_cardOccProjections π v hl hld
      _ = ∏ w ∈ containedPatterns l v,
            ∏ B ∈ occSets v w, (cardOccProjections π v B : ℝ) := hpart
      _ ≤ ∏ w ∈ containedPatterns l v, (occCount π w : ℝ) ^ occCount v w :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            fun w hw ↦ prod_cardOccProjections_le_occCount_pow π v hw
      _ = ∏ w ∈ containedPatterns l v, (occCount π w : ℝ) ^ (occCount v w : ℝ) :=
          Finset.prod_congr rfl fun w _ ↦ (Real.rpow_natCast _ _).symm
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbound
    (inv_pos.mpr hk_pos).le
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hk_pos.ne', Real.rpow_one,
    real_finset_prod_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hrpow
  refine hrpow.trans_eq (Finset.prod_congr rfl fun w _ ↦ ?_)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← div_eq_mul_inv]

/-- Product inequality `occ_π(v) ≤ ∏_{w ∈ C_l(v)} occ_π(w) ^ (occ_v(w) / C(d-1, l-1))` for all
`v ∈ S_d`, `π ∈ S_n`, and `1 < l < d`. -/
theorem occCount_le_prod_rpow {n d l : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (hl : 1 < l) (hld : l < d) :
    (occCount π v : ℝ) ≤
      ∏ w ∈ containedPatterns l v,
        (occCount π w : ℝ) ^ ((occCount v w : ℝ) / ((d - 1).choose (l - 1) : ℝ)) :=
  occCount_le_prod_rpow_of_le π v hl.le hld.le

end PatternOccEntropyBound

section SpecializationsAndWitnesses

private lemma choose_pred_self {d : ℕ} (hd : 1 ≤ d) : d.choose (d - 1) = d := by
  have h := Nat.choose_symm (Nat.sub_le d 1)
  rw [show d - (d - 1) = 1 by omega, Nat.choose_one_right] at h; exact h.symm

/-- Binomial inequality `C(n, d) ≤ C(n, d - 1) ^ (d / (d - 1))` deduced from `occCount_le_prod_rpow`
for `2 < d` and `occCount_le_prod_rpow_of_le` for `2 ≤ d` on identity permutations. -/
theorem choose_le_choose_pred_rpow (n : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (n.choose d : ℝ) ≤ (n.choose (d - 1) : ℝ) ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  have hmain :=
    if hlt : 2 < d then
      occCount_le_prod_rpow (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin d)) (l := d - 1)
        (by omega) (by omega)
    else
      occCount_le_prod_rpow_of_le (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin d)) (l := d - 1)
        (by omega) (by omega)
  have hpat : containedPatterns (d - 1) (1 : Equiv.Perm (Fin d)) = {1} :=
    containedPatterns_one_perm (by omega)
  have hcd : (d - 1).choose ((d - 1) - 1) = d - 1 := choose_pred_self (by omega)
  rw [occCount_one_one, hpat, Finset.prod_singleton, occCount_one_one, occCount_one_one,
    choose_pred_self (by omega), hcd] at hmain
  exact hmain

/-- The decreasing pattern `321` in `S_3`. -/
def perm321 : Equiv.Perm (Fin 3) := permOfOneLine [3, 2, 1] rfl (by decide) (by decide)

/-- Left benchmark pattern `v = 5274316` in `S_7` from the simulation figure. -/
def perm5274316 : Equiv.Perm (Fin 7) :=
  permOfOneLine [5, 2, 7, 4, 3, 1, 6] rfl (by decide) (by decide)

/-- Right benchmark pattern `v = 1234765` in `S_7` from the simulation figure. -/
def perm1234765 : Equiv.Perm (Fin 7) :=
  permOfOneLine [1, 2, 3, 4, 7, 6, 5] rfl (by decide) (by decide)

/-- Ambient permutation `52843167` in `S_8` containing `5274316` twice. -/
def perm52843167 : Equiv.Perm (Fin 8) :=
  permOfOneLine [5, 2, 8, 4, 3, 1, 6, 7] rfl (by decide) (by decide)

/-- Ambient permutation `12345876` in `S_8` containing `1234765` five times. -/
def perm12345876 : Equiv.Perm (Fin 8) :=
  permOfOneLine [1, 2, 3, 4, 5, 8, 7, 6] rfl (by decide) (by decide)

/-- `5274316` contains both length-2 patterns `{12, 21}`. -/
theorem containedPatterns_two_perm5274316 :
    containedPatterns 2 perm5274316 = {1, perm21} := by decide

/-- `1234765` contains `{123, 132, 321}` of length 3. -/
theorem containedPatterns_three_perm1234765 :
    containedPatterns 3 perm1234765 = {perm123, perm132, perm321} := by decide

/-- Concrete non-vacuity and strict-inequality witness for `perm5274316` (`l = 2, d = 7`) in
`perm52843167 ∈ S_8`. -/
theorem perm5274316_bound_witness :
    occCount perm52843167 perm5274316 = 2 ∧
      cardContainedPatterns 2 perm5274316 = 2 ∧
      (occCount perm52843167 perm5274316 : ℝ) <
        ∏ w ∈ containedPatterns 2 perm5274316,
          (occCount perm52843167 w : ℝ) ^
            ((occCount perm5274316 w : ℝ) / ((7 - 1).choose (2 - 1) : ℝ)) := by
  have hocc : occCount perm52843167 perm5274316 = 2 := by decide
  have hcard : cardContainedPatterns 2 perm5274316 = 2 := by decide
  have h1 : (1 : Equiv.Perm (Fin 2)) ≠ perm21 := by decide
  have h1a : occCount perm5274316 (1 : Equiv.Perm (Fin 2)) = 9 := by decide
  have h1b : occCount perm5274316 perm21 = 12 := by decide
  have h2a : occCount perm52843167 (1 : Equiv.Perm (Fin 2)) = 15 := by decide
  have h2b : occCount perm52843167 perm21 = 13 := by decide
  have hch : (7 - 1).choose (2 - 1) = 6 := by decide
  refine ⟨hocc, hcard, ?_⟩
  rw [hocc, containedPatterns_two_perm5274316, Finset.prod_pair h1, h1a, h1b, h2a, h2b, hch]
  have hr1 : (15 : ℝ) ≤ (15 : ℝ) ^ ((9 : ℝ) / (6 : ℝ)) := by
    calc (15 : ℝ) = (15 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (15 : ℝ) ^ ((9 : ℝ) / (6 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h13 : (13 : ℝ) ^ ((12 : ℝ) / (6 : ℝ)) = 169 := by
    rw [show (12 : ℝ) / (6 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hmul : (15 : ℝ) * 169 ≤ (15 : ℝ) ^ ((9 : ℝ) / (6 : ℝ)) * 169 :=
    mul_le_mul_of_nonneg_right hr1 (by norm_num)
  norm_num [h13]; linarith

/-- Concrete non-vacuity and strict-inequality witness for `perm1234765` (`l = 3, d = 7`) in
`perm12345876 ∈ S_8`. -/
theorem perm1234765_bound_witness :
    occCount perm12345876 perm1234765 = 5 ∧
      cardContainedPatterns 3 perm1234765 = 3 ∧
      (occCount perm12345876 perm1234765 : ℝ) <
        ∏ w ∈ containedPatterns 3 perm1234765,
          (occCount perm12345876 w : ℝ) ^
            ((occCount perm1234765 w : ℝ) / ((7 - 1).choose (3 - 1) : ℝ)) := by
  have hocc : occCount perm12345876 perm1234765 = 5 := by decide
  have hcard : cardContainedPatterns 3 perm1234765 = 3 := by decide
  have h12 : perm123 ≠ perm132 := by decide
  have h13 : perm123 ≠ perm321 := by decide
  have h23 : perm132 ≠ perm321 := by decide
  have hv1 : occCount perm1234765 perm123 = 22 := by decide
  have hv2 : occCount perm1234765 perm132 = 12 := by decide
  have hv3 : occCount perm1234765 perm321 = 1 := by decide
  have hp1 : occCount perm12345876 perm123 = 40 := by decide
  have hp2 : occCount perm12345876 perm132 = 15 := by decide
  have hp3 : occCount perm12345876 perm321 = 1 := by decide
  have hch : (7 - 1).choose (3 - 1) = 15 := by decide
  refine ⟨hocc, hcard, ?_⟩
  rw [hocc, containedPatterns_three_perm1234765,
    Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23,
    hv1, hv2, hv3, hp1, hp2, hp3, hch]
  have hr1 : (40 : ℝ) ≤ (40 : ℝ) ^ ((22 : ℝ) / (15 : ℝ)) := by
    calc (40 : ℝ) = (40 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (40 : ℝ) ^ ((22 : ℝ) / (15 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hr2 : (1 : ℝ) ≤ (15 : ℝ) ^ ((12 : ℝ) / (15 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, mul_one]
  have hmul : (40 : ℝ) * 1 ≤ (40 : ℝ) ^ ((22 : ℝ) / (15 : ℝ)) * (15 : ℝ) ^ ((12 : ℝ) / (15 : ℝ)) :=
    mul_le_mul hr1 hr2 (by norm_num) (by positivity)
  norm_num at hmul ⊢; linarith

/-- Strict-inequality witness for the pattern-count bound on a non-identity permutation
(`n = 4, d = 3, l = 2, π = 1324`). -/
theorem exists_strict_cardContainedPatterns_le_rpow :
    ∃ (n d l : ℕ) (π : Equiv.Perm (Fin n)),
      1 < l ∧ l < d ∧ d < n ∧ π ≠ 1 ∧
        (cardContainedPatterns d π : ℝ) <
          ((cardContainedPatterns l π : ℝ) * (d.choose l : ℝ)) ^ ((d : ℝ) / (l : ℝ)) := by
  refine ⟨4, 3, 2, perm1324, by decide, by decide, by decide, by decide, ?_⟩
  have hc2 : cardContainedPatterns 2 perm1324 = 2 := by decide
  have hc3 : cardContainedPatterns 3 perm1324 = 3 := cardContainedPatterns_three_perm1324
  have hch : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc3, hc2, hch]
  have hge : (6 : ℝ) ≤ ((2 : ℝ) * (3 : ℝ)) ^ ((3 : ℝ) / (2 : ℝ)) := by
    calc (6 : ℝ) = ((2 : ℝ) * (3 : ℝ)) ^ (1 : ℝ) := by norm_num
      _ ≤ ((2 : ℝ) * (3 : ℝ)) ^ ((3 : ℝ) / (2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  linarith

/-- Strict-inequality witness for the occurrence-count product bound on non-identity permutations
with `1 < l < d < n` and `0 < occ_π(v)` (`n = 6, d = 3, l = 2, π = 143265, v = 132`). -/
theorem exists_strict_occCount_le_prod_rpow :
    ∃ (n d l : ℕ) (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)),
      1 < l ∧ l < d ∧ d < n ∧ π ≠ 1 ∧ v ≠ 1 ∧ 0 < occCount π v ∧
        (occCount π v : ℝ) <
          ∏ w ∈ containedPatterns l v,
            (occCount π w : ℝ) ^ ((occCount v w : ℝ) / ((d - 1).choose (l - 1) : ℝ)) := by
  refine ⟨6, 3, 2, perm143265, perm132,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hocc : occCount perm143265 perm132 = 7 := by decide
  have hpat : containedPatterns 2 perm132 = {1, perm21} := by decide
  have h1 : (1 : Equiv.Perm (Fin 2)) ≠ perm21 := by decide
  have hv1 : occCount perm132 (1 : Equiv.Perm (Fin 2)) = 2 := by decide
  have hv2 : occCount perm132 perm21 = 1 := by decide
  have hp1 : occCount perm143265 (1 : Equiv.Perm (Fin 2)) = 11 := by decide
  have hp2 : occCount perm143265 perm21 = 4 := by decide
  have hch : (3 - 1).choose (2 - 1) = 2 := by decide
  rw [hocc, hpat, Finset.prod_pair h1, hv1, hv2, hp1, hp2, hch]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  norm_num [h4]

end SpecializationsAndWitnesses

end Papers.arxiv_2210_12844
