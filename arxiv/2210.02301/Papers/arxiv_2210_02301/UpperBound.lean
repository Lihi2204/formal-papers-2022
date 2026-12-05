module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2210_02301.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Asymptotic Upper Bound on Non-Isomorphic Edge-Color Classes in `G(n, p)`

This module formalizes the deterministic counting estimate and probabilistic upper bound on the
maximum number `maxNonIsoColors G` ($\tau(G)$) of pairwise non-isomorphic edge-color classes in
binomial random graphs $G(n, p)$ for edge densities $p(n) \ge C / n$:

1. **Binomial law of the edge count (`hasLaw_ncard_edgeSet_binomialRandom`)**: establishes that
   the edge count `G.edgeSet.ncard` under `SimpleGraph.binomialRandom V p` has law
   `Bin((Fintype.card V).choose 2, p)`.
2. **Binomial coefficient bound (`choose_le_exp_mul_div_pow`)**: proves the elementary bound
   `(a.choose b : ℝ) ≤ (Real.exp 1 * a / b) ^ b` for `1 ≤ b`.
3. **Small color-class counting bound (`card_small_color_classes_le`)**: shows that in any
   pairwise non-isomorphic edge-coloring of a graph on `Fin n`, the number of color classes with
   at most `F ≥ 1` edges is at most `F * (2 * Real.exp 1 * F) ^ F`.
4. **Deterministic upper bound (`maxNonIsoColors_le_of_ncard_edgeSet_lt`)**: proves that if
   `G.edgeSet.ncard < (2 / 3) * p * n ^ 2` and the small-class bound up to `⌊f⌋₊` is at most
   `(1 / 3) * p * n ^ 2 / f`, then `maxNonIsoColors G ≤ p * n ^ 2 / f`.
5. **Asymptotic almost sure upper bound (`tendsto_upper_bound_binomialRandom`,
   `tendsto_upper_bound_asymptotic_binomialRandom`)**: combining the upper-tail binomial Chernoff
   bound (`δ = 1 / 4`) with `f(n) = Real.log n / (2 * Real.log (Real.log n))`, proves that
   whenever `p n ≥ C / n` eventually for some `C > 0`,
   `maxNonIsoColors G = O(p n ^ 2 * log (log n) / log n)` holds asymptotically almost surely.

## Main declarations

- `Papers.arxiv_2210_02301.hasLaw_ncard_edgeSet_binomialRandom`: binomial law of
  `G.edgeSet.ncard` under `SimpleGraph.binomialRandom V p`.
- `Papers.arxiv_2210_02301.choose_le_exp_mul_div_pow`: upper bound
  `(a.choose b : ℝ) ≤ (Real.exp 1 * a / b) ^ b` for `1 ≤ b`.
- `Papers.arxiv_2210_02301.card_small_color_classes_le`: upper bound on color classes with
  at most `F ≥ 1` edges in a pairwise non-isomorphic edge-coloring.
- `Papers.arxiv_2210_02301.maxNonIsoColors_le_of_ncard_edgeSet_lt`: deterministic upper bound
  on `maxNonIsoColors G` from edge-count and small-class estimates.
- `Papers.arxiv_2210_02301.tendsto_upper_bound_binomialRandom`,
  `Papers.arxiv_2210_02301.tendsto_upper_bound_asymptotic_binomialRandom`: a.a.s. upper bound
  for `p n ≥ C / n` (`C > 0`).

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 2.1 (lines 326–356)
  and Section 3.1 (lines 639–640).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ProbabilityTheory

/-! ### Binomial Law of the Edge Count -/

/-- Under the binomial random graph measure `SimpleGraph.binomialRandom V p` on a finite vertex
type `V`, the edge count `G ↦ G.edgeSet.ncard` follows the binomial distribution
`ProbabilityTheory.binomial ((Fintype.card V).choose 2) p`. -/
theorem hasLaw_ncard_edgeSet_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    ProbabilityTheory.HasLaw (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
      (ProbabilityTheory.binomial ((Fintype.card V).choose 2) p)
      (SimpleGraph.binomialRandom V p) := by
  have hcount : Countable (SimpleGraph V) := by
    classical
    exact Finite.to_countable
  have hmeas : Measurable (fun G : SimpleGraph V ↦ G.edgeSet.ncard) :=
    measurable_of_countable _
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hprob : IsProbabilityMeasure
      ((SimpleGraph.binomialRandom V p).map (fun G : SimpleGraph V ↦ G.edgeSet.ncard)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun m ↦ ?_
  rw [MeasureTheory.map_measureReal_apply hmeas (measurableSet_singleton m)]
  change (SimpleGraph.binomialRandom V p).real {G : SimpleGraph V | G.edgeSet.ncard = m} =
    (ProbabilityTheory.binomial ((Fintype.card V).choose 2) p).real {m}
  rw [SimpleGraph.binomialRandom_real_edgeSet_ncard_eq,
    ProbabilityTheory.binomial_real_singleton]
  split_ifs with hm
  · simp
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
    simp

/-! ### Elementary Binomial Bound and Small Color-Class Counting -/

/-- For all `a b : ℕ` with `1 ≤ b`, `(a.choose b : ℝ) ≤ (Real.exp 1 * a / b) ^ b`. -/
theorem choose_le_exp_mul_div_pow {a b : ℕ} (hb : 1 ≤ b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h1 : (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (Nat.factorial b : ℝ) :=
    Nat.choose_le_pow_div b a
  have h2 : (b : ℝ) ^ b / (Nat.factorial b : ℝ) ≤ Real.exp (b : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (b : ℝ)) (Nat.cast_nonneg b) b
  have hexp : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
    rw [← Real.exp_nat_mul 1 b, mul_one]
  have hfac_ne : (Nat.factorial b : ℝ) ≠ 0 := by positivity
  have hbpow_ne : (b : ℝ) ^ b ≠ 0 := by positivity
  have hrewrite : (a : ℝ) ^ b / (Nat.factorial b : ℝ) =
      ((a : ℝ) / (b : ℝ)) ^ b * ((b : ℝ) ^ b / (Nat.factorial b : ℝ)) := by
    rw [div_pow]
    field_simp
  have hnonneg : 0 ≤ ((a : ℝ) / (b : ℝ)) ^ b := by positivity
  calc
    (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (Nat.factorial b : ℝ) := h1
    _ = ((a : ℝ) / (b : ℝ)) ^ b * ((b : ℝ) ^ b / (Nat.factorial b : ℝ)) := hrewrite
    _ ≤ ((a : ℝ) / (b : ℝ)) ^ b * (Real.exp 1) ^ b := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_left h2 hnonneg
    _ = (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
        rw [← mul_pow]
        congr 1
        ring

private lemma ncard_induce_support_edgeSet {V : Type*} (H : SimpleGraph V) :
    (H.induce H.support).edgeSet.ncard = H.edgeSet.ncard := by
  have hsp := H.spanningCoe_induce_support
  have hedge : H.edgeSet =
      (Function.Embedding.subtype _).sym2Map '' (H.induce H.support).edgeSet := by
    conv_lhs => rw [← hsp]
    exact SimpleGraph.edgeSet_map _ (H.induce H.support)
  rw [hedge, Set.ncard_image_of_injective _ (Function.Embedding.subtype _).sym2Map.injective]

private lemma nonempty_iso_induce_support_map {V W : Type*} (H : SimpleGraph V)
    (ι : H.support ↪ W) :
    Nonempty (H.induce H.support ≃g
      ((H.induce H.support).map ι).induce ((H.induce H.support).map ι).support) := by
  let K : SimpleGraph H.support := H.induce H.support
  let K' : SimpleGraph W := K.map ι
  have hKsupp : K.support = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true, SimpleGraph.mem_support]
    obtain ⟨w, huw⟩ := H.mem_support.mp u.2
    exact ⟨⟨w, huw.right_mem_support⟩, huw⟩
  have hK'supp : K'.support = Set.range ι := by
    rw [SimpleGraph.support_map ι K, hKsupp, Set.image_univ]
  have he_bij : Function.Bijective
      (fun u : H.support ↦ (⟨ι u, hK'supp ▸ Set.mem_range_self u⟩ : K'.support)) := by
    refine ⟨fun _ _ h ↦ ι.injective (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ ?_⟩
    rw [hK'supp] at hw
    rcases hw with ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  let e : H.support ≃ K'.support := Equiv.ofBijective _ he_bij
  refine ⟨{
    toEquiv := e
    map_rel_iff' := fun {u v} ↦ by
      have he_val : ∀ x : H.support, (e x).1 = ι x := fun x ↦ rfl
      change K'.Adj (e u).1 (e v).1 ↔ K.Adj u v
      rw [he_val u, he_val v, SimpleGraph.map_adj_apply]
  }⟩

private lemma card_color_classes_edgeSet_ncard_eq_le {n k m : ℕ} {G : SimpleGraph (Fin n)}
    {C : G.EdgeLabeling (Fin k)} (hC : IsNonIsoEdgeColoring G C) :
    ((Finset.univ : Finset (Fin k)).filter
      (fun i ↦ (C.labelGraph i).edgeSet.ncard = m)).card ≤ ((2 * m).choose 2).choose m := by
  classical
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun i ↦ (C.labelGraph i).edgeSet.ncard = m)
  let _ : Fintype (SimpleGraph (Fin (2 * m))) := Fintype.ofFinite _
  let TSet : Set (SimpleGraph (Fin (2 * m))) :=
    {H' : SimpleGraph (Fin (2 * m)) | H'.edgeSet.ncard = m}
  let T : Finset (SimpleGraph (Fin (2 * m))) := TSet.toFinset
  have hcard_T : T.card = ((2 * m).choose 2).choose m := by
    rw [← Set.ncard_eq_toFinset_card' TSet]
    simp [TSet]
  have hex_emb : ∀ i : S, Nonempty ((C.labelGraph i.1).support ↪ Fin (2 * m)) := by
    intro i
    have hm : (C.labelGraph i.1).edgeSet.ncard = m := (Finset.mem_filter.mp i.2).2
    have hsupp_le : (C.labelGraph i.1).support.ncard ≤ 2 * m := by
      simpa [hm] using ncard_support_le_two_mul_ncard_edgeSet (C.labelGraph i.1)
    have hcard_le : Fintype.card (C.labelGraph i.1).support ≤ 2 * m := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hsupp_le
    exact ⟨(Fintype.equivFin (C.labelGraph i.1).support).toEmbedding.trans
      (Fin.castLEEmb hcard_le)⟩
  let ι : (i : S) → (C.labelGraph i.1).support ↪ Fin (2 * m) :=
    fun i ↦ Classical.choice (hex_emb i)
  let rep : S → T := fun i ↦
    ⟨((C.labelGraph i.1).induce (C.labelGraph i.1).support).map (ι i), by
      rw [Set.mem_toFinset]
      change (((C.labelGraph i.1).induce (C.labelGraph i.1).support).map (ι i)).edgeSet.ncard = m
      rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (ι i).sym2Map.injective,
        ncard_induce_support_edgeSet, (Finset.mem_filter.mp i.2).2]⟩
  have hinj : Function.Injective rep := by
    intro i j hij
    have hgraph : (rep i).1 = (rep j).1 := congrArg Subtype.val hij
    obtain ⟨φ₁⟩ := nonempty_iso_induce_support_map (C.labelGraph i.1) (ι i)
    obtain ⟨φ₂⟩ := nonempty_iso_induce_support_map (C.labelGraph j.1) (ι j)
    have hφ₂' : Nonempty ((C.labelGraph j.1).induce (C.labelGraph j.1).support ≃g
        (rep i).1.induce (rep i).1.support) := by
      rw [hgraph]
      exact ⟨φ₂⟩
    obtain ⟨ψ⟩ := hφ₂'
    have hiso_supp : Nonempty ((C.labelGraph i.1).induce (C.labelGraph i.1).support ≃g
        (C.labelGraph j.1).induce (C.labelGraph j.1).support) := ⟨φ₁.trans ψ.symm⟩
    obtain ⟨Φ⟩ := (nonempty_iso_iff_nonempty_induce_support_iso
      (C.labelGraph i.1) (C.labelGraph j.1)).mpr hiso_supp
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun heq ↦ hne (Subtype.ext heq)
    exact (((isNonIsoEdgeColoring_def G C).mp hC).2 hne').false Φ
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card T := Fintype.card_le_of_injective rep hinj
    _ = T.card := Fintype.card_coe T
    _ = ((2 * m).choose 2).choose m := hcard_T

private lemma choose_two_mul_choose_two_le (m : ℕ) : (2 * m).choose 2 ≤ 2 * m ^ 2 := by
  rw [Nat.choose_two_right]
  refine Nat.div_le_of_le_mul ?_
  have h1 : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
  calc
    2 * m * (2 * m - 1) ≤ 2 * m * (2 * m) := Nat.mul_le_mul_left (2 * m) h1
    _ = 2 * (2 * m ^ 2) := by ring

/-- In any pairwise non-isomorphic edge-coloring `C : G.EdgeLabeling (Fin k)` on `Fin n`,
the number of color classes with at most `F ≥ 1` edges is at most
`(F : ℝ) * (2 * Real.exp 1 * (F : ℝ)) ^ F`. -/
theorem card_small_color_classes_le {n k F : ℕ} (hF : 1 ≤ F) {G : SimpleGraph (Fin n)}
    {C : G.EdgeLabeling (Fin k)} (hC : IsNonIsoEdgeColoring G C) :
    (((Finset.univ : Finset (Fin k)).filter
        (fun i ↦ (C.labelGraph i).edgeSet.ncard ≤ F)).card : ℝ) ≤
      (F : ℝ) * (2 * Real.exp 1 * (F : ℝ)) ^ F := by
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun i ↦ (C.labelGraph i).edgeSet.ncard ≤ F)
  let f : Fin k → ℕ := fun i ↦ (C.labelGraph i).edgeSet.ncard
  have hmaps : ∀ i ∈ S, f i ∈ Finset.Icc 1 F := by
    intro i hi
    rw [Finset.mem_Icc]
    refine ⟨?_, (Finset.mem_filter.mp hi).2⟩
    exact (SimpleGraph.edgeSet_nonempty.mpr
      (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC i)).ncard_pos
  have hsum : S.card = ∑ m ∈ Finset.Icc 1 F, (S.filter (fun i ↦ f i = m)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ m ∈ Finset.Icc 1 F,
      ((S.filter (fun i ↦ f i = m)).card : ℝ) ≤ (2 * Real.exp 1 * (F : ℝ)) ^ F := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := hm.1
    have hmF : m ≤ F := hm.2
    have hsub : S.filter (fun i ↦ f i = m) ⊆ Finset.univ.filter (fun i ↦ f i = m) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have hle1 : ((S.filter (fun i ↦ f i = m)).card : ℝ) ≤ (((2 * m).choose 2).choose m : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_color_classes_edgeSet_ncard_eq_le hC)
    have hle2 : (((2 * m).choose 2).choose m : ℝ) ≤ ((2 * m ^ 2).choose m : ℝ) := by
      exact_mod_cast Nat.choose_le_choose m (choose_two_mul_choose_two_le m)
    have hle3 : ((2 * m ^ 2).choose m : ℝ) ≤
        (Real.exp 1 * ((2 * m ^ 2 : ℕ) : ℝ) / (m : ℝ)) ^ m :=
      choose_le_exp_mul_div_pow hm1
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have heq : Real.exp 1 * ((2 * m ^ 2 : ℕ) : ℝ) / (m : ℝ) = 2 * Real.exp 1 * (m : ℝ) := by
      push_cast
      field_simp [hm_ne]
    have hexp1_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hbase_le : 2 * Real.exp 1 * (m : ℝ) ≤ 2 * Real.exp 1 * (F : ℝ) := by
      have hmF_r : (m : ℝ) ≤ (F : ℝ) := by exact_mod_cast hmF
      gcongr
    have hbase_ge_one : (1 : ℝ) ≤ 2 * Real.exp 1 * (F : ℝ) := by
      have hF_r : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF
      nlinarith
    have hpow1 : (2 * Real.exp 1 * (m : ℝ)) ^ m ≤ (2 * Real.exp 1 * (F : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hbase_le m
    have hpow2 : (2 * Real.exp 1 * (F : ℝ)) ^ m ≤ (2 * Real.exp 1 * (F : ℝ)) ^ F :=
      pow_le_pow_right₀ hbase_ge_one hmF
    rw [heq] at hle3
    exact hle1.trans (hle2.trans (hle3.trans (hpow1.trans hpow2)))
  have hIcc_card : ((Finset.Icc 1 F).card : ℝ) = (F : ℝ) := by
    rw [Nat.card_Icc]
    have hsub : F + 1 - 1 = F := Nat.add_sub_cancel F 1
    rw [hsub]
  calc
    (S.card : ℝ) = ∑ m ∈ Finset.Icc 1 F, ((S.filter (fun i ↦ f i = m)).card : ℝ) := by
        exact_mod_cast hsum
    _ ≤ ∑ _m ∈ Finset.Icc 1 F, (2 * Real.exp 1 * (F : ℝ)) ^ F := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 F).card : ℝ) * (2 * Real.exp 1 * (F : ℝ)) ^ F := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (F : ℝ) * (2 * Real.exp 1 * (F : ℝ)) ^ F := by rw [hIcc_card]

/-! ### Deterministic Upper Bound on `maxNonIsoColors` -/

/-- **Deterministic upper bound on `maxNonIsoColors`**: if `G.edgeSet.ncard < (2 / 3) * p * n ^ 2`
and `(⌊f⌋₊ : ℝ) * (2 * Real.exp 1 * ⌊f⌋₊) ^ ⌊f⌋₊ ≤ (1 / 3) * p * n ^ 2 / f` for `f > 0`, then
`maxNonIsoColors G ≤ p * n ^ 2 / f`. -/
theorem maxNonIsoColors_le_of_ncard_edgeSet_lt {n : ℕ} {G : SimpleGraph (Fin n)} {p f : ℝ}
    (hf : 0 < f) (hedge : (G.edgeSet.ncard : ℝ) < (2 / 3 : ℝ) * p * (n : ℝ) ^ 2)
    (hsmall : (⌊f⌋₊ : ℝ) * (2 * Real.exp 1 * (⌊f⌋₊ : ℝ)) ^ ⌊f⌋₊ ≤
      (1 / 3 : ℝ) * p * (n : ℝ) ^ 2 / f) :
    (maxNonIsoColors G : ℝ) ≤ p * (n : ℝ) ^ 2 / f := by
  have hp_pos : 0 < p := by
    have hprod : 0 < (2 / 3 : ℝ) * p * (n : ℝ) ^ 2 := (Nat.cast_nonneg _).trans_lt hedge
    by_contra! hp_le
    have : (2 / 3 : ℝ) * p * (n : ℝ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp_le)
        (sq_nonneg _)
    linarith
  set k : ℕ := maxNonIsoColors G
  obtain ⟨C, hC⟩ := mem_colorCountSet_iff.mp (maxNonIsoColors_mem_colorCountSet G)
  let A_lt : Finset (Fin k) :=
    Finset.univ.filter (fun i ↦ ((C.labelGraph i).edgeSet.ncard : ℝ) < f)
  let A_ge : Finset (Fin k) :=
    Finset.univ.filter (fun i ↦ ¬ ((C.labelGraph i).edgeSet.ncard : ℝ) < f)
  have hsplit : k = A_lt.card + A_ge.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i ↦ ((C.labelGraph i).edgeSet.ncard : ℝ) < f)
    simpa [A_lt, A_ge, Finset.card_univ, Fintype.card_fin] using hcard.symm
  have hA_lt : (A_lt.card : ℝ) ≤ (1 / 3 : ℝ) * p * (n : ℝ) ^ 2 / f := by
    by_cases hf1 : f < 1
    · have hA_empty : A_lt = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hlt : ((C.labelGraph i).edgeSet.ncard : ℝ) < f := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ (C.labelGraph i).edgeSet.ncard :=
          (SimpleGraph.edgeSet_nonempty.mpr
            (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC i)).ncard_pos
        have hge1 : (1 : ℝ) ≤ ((C.labelGraph i).edgeSet.ncard : ℝ) := by exact_mod_cast hpos
        linarith
      rw [hA_empty, Finset.card_empty, Nat.cast_zero]
      positivity
    · rw [not_lt] at hf1
      have hsub : A_lt ⊆ Finset.univ.filter (fun i ↦ (C.labelGraph i).edgeSet.ncard ≤ ⌊f⌋₊) :=
        fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, Nat.le_floor ((Finset.mem_filter.mp hi).2.le)⟩
      have hcard_le : (A_lt.card : ℝ) ≤
          (⌊f⌋₊ : ℝ) * (2 * Real.exp 1 * (⌊f⌋₊ : ℝ)) ^ ⌊f⌋₊ :=
        (by exact_mod_cast Finset.card_le_card hsub : (A_lt.card : ℝ) ≤ _).trans
          (card_small_color_classes_le (Nat.le_floor (by exact_mod_cast hf1)) hC)
      exact hcard_le.trans hsmall
  have hA_ge_mul : (A_ge.card : ℝ) * f ≤ (G.edgeSet.ncard : ℝ) := by
    have hsum_eq : ∑ i : Fin k, ((C.labelGraph i).edgeSet.ncard : ℝ) = (G.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_ncard_edgeSet_labelGraph C
    calc
      (A_ge.card : ℝ) * f = ∑ _i ∈ A_ge, f := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A_ge, ((C.labelGraph i).edgeSet.ncard : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ not_lt.mp (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin k, ((C.labelGraph i).edgeSet.ncard : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ = (G.edgeSet.ncard : ℝ) := hsum_eq
  have hA_ge : (A_ge.card : ℝ) < (2 / 3 : ℝ) * p * (n : ℝ) ^ 2 / f :=
    (lt_div_iff₀ hf).mpr (hA_ge_mul.trans_lt hedge)
  have hsum_cast : (k : ℝ) = (A_lt.card : ℝ) + (A_ge.card : ℝ) := by exact_mod_cast hsplit
  have hrhs : (1 / 3 : ℝ) * p * (n : ℝ) ^ 2 / f + (2 / 3 : ℝ) * p * (n : ℝ) ^ 2 / f =
      p * (n : ℝ) ^ 2 / f := by ring
  linarith

/-! ### Asymptotic Almost Sure Upper Bound in `G(n, p)` -/

private lemma log_sq_le_mul_sqrt_eventually (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ 2 ≤ (C / 3) * Real.sqrt (n : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (Nat.ceil ((192 / C) ^ 4)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (192 / C) ^ 4 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 8)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy8 : y ^ (8 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hy4 : y ^ (4 : ℕ) = Real.sqrt (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
  have hlog_n : Real.log (n : ℝ) ≤ 8 * y := by
    have hlog_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    rw [← hy8, Real.log_pow]; norm_num; linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hy2_ge : 192 / C ≤ y ^ 2 := by
    have hpow4 : (192 / C) ^ 4 ≤ (y ^ 2) ^ 4 := by
      rw [show (y ^ 2) ^ 4 = y ^ 8 by ring, hy8]; exact hn_ge
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
  have hcy : 192 ≤ y ^ 2 * C := (div_le_iff₀ hC).mp hy2_ge
  calc
    Real.log (n : ℝ) ^ 2 ≤ (8 * y) ^ 2 := by gcongr
    _ = 64 * y ^ 2 := by ring
    _ ≤ (C / 3) * y ^ 4 := by nlinarith [sq_nonneg y]
    _ = (C / 3) * Real.sqrt (n : ℝ) := by rw [hy4]

private lemma small_color_classes_bound_eventually {C : ℝ} (hC : 0 < C) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, C / (n : ℝ) ≤ (p n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let f : ℝ := Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ)))
      1 ≤ f ∧
        (⌊f⌋₊ : ℝ) * (2 * Real.exp 1 * (⌊f⌋₊ : ℝ)) ^ ⌊f⌋₊ ≤
          (1 / 3 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2 / f := by
  have hN : ∀ᶠ n : ℕ in Filter.atTop, Nat.ceil (Real.exp 27) ≤ n :=
    Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp 27), fun _ h ↦ h⟩
  filter_upwards [hp, log_sq_le_mul_sqrt_eventually C hC, hN] with n hpn hlog_sqrt hn_exp
  dsimp only
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  set LLL : ℝ := Real.log LL
  set f : ℝ := L / (2 * LL)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    (Real.exp_pos 27).trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hn_exp))
  have hL_ge27 : (27 : ℝ) ≤ L := by
    have hn_ge : Real.exp 27 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_exp)
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 27) hn_ge
  have hexp_exp_lt : Real.exp (Real.exp 1) < (27 : ℝ) := by
    have hexp1_lt3 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr hexp1_lt3
    have h2 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h3 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1_lt3 (Real.exp_pos 1).le (by norm_num)
    norm_num at h3
    linarith
  have hLL_gt_exp : Real.exp 1 < LL := by
    simpa [LL, Real.log_exp] using
      Real.log_lt_log (Real.exp_pos _) (hexp_exp_lt.trans_le hL_ge27)
  have hLL_pos : 0 < LL := (Real.exp_pos 1).trans hLL_gt_exp
  have hLLL_ge1 : 1 ≤ LLL := by
    simpa [LLL, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLL_gt_exp.le
  have hf_ge1 : 1 ≤ f := by
    have hsqrtL_ge4 : (4 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
    have hL_sq : L = Real.sqrt L ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hlog_sqrtL : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < L))]
    have hLL_eq : LL = 2 * Real.log (Real.sqrt L) := by
      dsimp [LL]; conv_lhs => rw [hL_sq, Real.log_pow]; norm_num
    have h2LL : 2 * LL ≤ L := by nlinarith
    exact (one_le_div (by linarith : 0 < 2 * LL)).mpr h2LL
  refine ⟨hf_ge1, ?_⟩
  set F : ℕ := ⌊f⌋₊
  have hF_ge1 : 1 ≤ F := Nat.le_floor (by exact_mod_cast hf_ge1)
  have hF_le_f : (F : ℝ) ≤ f := Nat.floor_le (by linarith)
  have hF_pos : (0 : ℝ) < (F : ℝ) := by positivity
  have h2eF_pos : 0 < 2 * Real.exp 1 * (F : ℝ) := by positivity
  have hlog_arg : 2 * Real.exp 1 * f = Real.exp 1 * L / LL := by
    dsimp [f]; field_simp [hLL_pos.ne']
  have hlog_val : Real.log (2 * Real.exp 1 * f) = 1 + LL - LLL := by
    rw [hlog_arg, Real.log_div (by positivity) hLL_pos.ne',
      Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
  have hlog_2ef_le : Real.log (2 * Real.exp 1 * f) ≤ LL := by linarith
  have hlog_2eF_le : Real.log (2 * Real.exp 1 * (F : ℝ)) ≤ Real.log (2 * Real.exp 1 * f) :=
    Real.log_le_log h2eF_pos (by gcongr)
  have hlog_2eF_nonneg : 0 ≤ Real.log (2 * Real.exp 1 * (F : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF_ge1
    nlinarith
  have hpow_exp : (2 * Real.exp 1 * (F : ℝ)) ^ F =
      Real.exp ((F : ℝ) * Real.log (2 * Real.exp 1 * (F : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2eF_pos, mul_comm]
  have hexp_arg : (F : ℝ) * Real.log (2 * Real.exp 1 * (F : ℝ)) ≤ (1 / 2 : ℝ) * L := by
    calc
      (F : ℝ) * Real.log (2 * Real.exp 1 * (F : ℝ))
          ≤ (F : ℝ) * Real.log (2 * Real.exp 1 * f) :=
            mul_le_mul_of_nonneg_left hlog_2eF_le hF_pos.le
      _ ≤ f * Real.log (2 * Real.exp 1 * f) :=
            mul_le_mul_of_nonneg_right hF_le_f (hlog_2eF_nonneg.trans hlog_2eF_le)
      _ ≤ f * LL := mul_le_mul_of_nonneg_left hlog_2ef_le (by positivity)
      _ = (1 / 2 : ℝ) * L := by dsimp [f]; field_simp [hLL_pos.ne']
  have hexp_le_sqrt :
      Real.exp ((F : ℝ) * Real.log (2 * Real.exp 1 * (F : ℝ))) ≤ Real.sqrt (n : ℝ) := by
    calc
      Real.exp ((F : ℝ) * Real.log (2 * Real.exp 1 * (F : ℝ)))
          ≤ Real.exp ((1 / 2 : ℝ) * L) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
  have h2LL_ge1 : 1 ≤ 2 * LL := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hf_le_L : f ≤ L := div_le_self (by linarith) h2LL_ge1
  have hf_sq_le_L_sq : f ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hf_le_L 2
  have hmul_rhs : f * Real.sqrt (n : ℝ) ≤ (1 / 3 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2 / f := by
    rw [le_div_iff₀ (by linarith)]
    calc
      f * Real.sqrt (n : ℝ) * f = f ^ 2 * Real.sqrt (n : ℝ) := by ring
      _ ≤ L ^ 2 * Real.sqrt (n : ℝ) := by gcongr
      _ ≤ ((C / 3) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by gcongr
      _ = (C / 3) * (Real.sqrt (n : ℝ) ^ 2) := by ring
      _ = (1 / 3 : ℝ) * (C / (n : ℝ)) * (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      _ ≤ (1 / 3 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2 := by gcongr
  calc
    (F : ℝ) * (2 * Real.exp 1 * (F : ℝ)) ^ F
        = (F : ℝ) * Real.exp ((F : ℝ) * Real.log (2 * Real.exp 1 * (F : ℝ))) := by
          rw [hpow_exp]
    _ ≤ f * Real.sqrt (n : ℝ) :=
          mul_le_mul hF_le_f hexp_le_sqrt (Real.exp_pos _).le (by positivity)
    _ ≤ (1 / 3 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2 / f := hmul_rhs

/-- **Asymptotic upper bound for `maxNonIsoColors` in `G(n, p)`**: for any `C > 0` and
probability sequence `p : ℕ → unitInterval` satisfying `C / n ≤ p n` eventually as `n → ∞`,
`maxNonIsoColors G ≤ p n * n ^ 2 * (2 * Real.log (Real.log n)) / Real.log n` holds asymptotically
almost surely under `SimpleGraph.binomialRandom (Fin n) (p n)`. -/
theorem tendsto_upper_bound_binomialRandom {C : ℝ} (hC : 0 < C) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, C / (n : ℝ) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (maxNonIsoColors G : ℝ) ≤
              (p n : ℝ) * (n : ℝ) ^ 2 * (2 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have hN2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩
  have hlower_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.exp (-(C / 192) * (n : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              (maxNonIsoColors G : ℝ) ≤
                (p n : ℝ) * (n : ℝ) ^ 2 * (2 * Real.log (Real.log (n : ℝ))) /
                  Real.log (n : ℝ)} := by
    filter_upwards [hp, small_color_classes_bound_eventually hC hp, hN2] with n hpn hsmall hn2
    rcases hsmall with ⟨hf1, hsmall⟩
    set f : ℝ := Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ)))
    set E : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) |
        (maxNonIsoColors G : ℝ) ≤
          (p n : ℝ) * (n : ℝ) ^ 2 * (2 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)}
    have hf_pos : 0 < f := by linarith
    have heq_rhs :
        (p n : ℝ) * (n : ℝ) ^ 2 * (2 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) =
          (p n : ℝ) * (n : ℝ) ^ 2 / f := by
      have hL_ne : Real.log (n : ℝ) ≠ 0 := fun h0 ↦ by simp [f, h0] at hf1; linarith
      have hLL_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := fun h0 ↦ by
        simp [f, h0] at hf1; linarith
      dsimp [f]; field_simp [hL_ne, hLL_ne]
    have hcount : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
    have hcompl_prob :
        (SimpleGraph.binomialRandom (Fin n) (p n)).real E =
          1 - (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ := by
      rw [MeasureTheory.probReal_compl_eq_one_sub hE_meas]; ring
    set N : ℕ := n.choose 2
    set μ : ℝ := (N : ℝ) * (p n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_eq : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      dsimp [N]
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      norm_num
    have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      rw [hN_eq]; have : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
      nlinarith
    have hμ_le : μ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) := by
      dsimp [μ]; have hp0 : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n); nlinarith
    have hthresh_le : (1 + (1 / 4 : ℝ)) * μ ≤ (2 / 3 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2 := by
      have hpn0 : 0 ≤ (p n : ℝ) * (n : ℝ) ^ 2 :=
        mul_nonneg (unitInterval.nonneg (p n)) (sq_nonneg _)
      nlinarith
    have hsub :
        Eᶜ ⊆ {G : SimpleGraph (Fin n) | (1 + (1 / 4 : ℝ)) * μ ≤ (G.edgeSet.ncard : ℝ)} := by
      intro G hG
      change ¬ ((maxNonIsoColors G : ℝ) ≤ _) at hG
      rw [heq_rhs] at hG
      have hnot : ¬ ((G.edgeSet.ncard : ℝ) < (2 / 3 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2) :=
        fun hlt ↦ hG (maxNonIsoColors_le_of_ncard_edgeSet_lt hf_pos hlt hsmall)
      exact hthresh_le.trans (not_lt.mp hnot)
    have hlaw :
        ProbabilityTheory.HasLaw (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard)
          (ProbabilityTheory.binomial N (p n)) (SimpleGraph.binomialRandom (Fin n) (p n)) := by
      simpa [N, Fintype.card_fin] using hasLaw_ncard_edgeSet_binomialRandom (V := Fin n) (p n)
    have hchern := (chernoff_binomial_bounds hlaw).1 (1 / 4) (by norm_num) (by norm_num)
    have htail :
        (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ ≤
          Real.exp (-μ * (1 / 4 : ℝ) ^ 2 / 3) :=
      (MeasureTheory.measureReal_mono hsub).trans hchern.1
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      rw [hN_eq]; have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      nlinarith
    have hμ_ge : (C / 4) * (n : ℝ) ≤ μ := by
      dsimp [μ]
      calc
        (C / 4) * (n : ℝ) = ((n : ℝ) ^ 2 / 4) * (C / (n : ℝ)) := by field_simp [hn_pos.ne']
        _ ≤ (N : ℝ) * (p n : ℝ) := mul_le_mul hN_ge hpn (by positivity) (by positivity)
    have hexp_le : Real.exp (-μ * (1 / 4 : ℝ) ^ 2 / 3) ≤ Real.exp (-(C / 192) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hcompl_prob]
    linarith [htail.trans hexp_le]
  have hupper_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (maxNonIsoColors G : ℝ) ≤
              (p n : ℝ) * (n : ℝ) ^ 2 * (2 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)} ≤
          1 :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_le_one
  have htend_exp :
      Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(C / 192) * (n : ℝ))) Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -(C / 192) * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    have hexp0 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(C / 192) * (n : ℝ))) Filter.atTop
        (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.sub hexp0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_exp tendsto_const_nhds
    hlower_ev hupper_ev

/-- **Big-O asymptotic upper bound for `maxNonIsoColors` in `G(n, p)`**: for any `C > 0` and
probability sequence `p : ℕ → unitInterval` with `C / n ≤ p n` eventually, there exists a
constant `K > 0` such that `maxNonIsoColors G ≤ K * (p n * n ^ 2 * log (log n) / log n)` holds
asymptotically almost surely under `SimpleGraph.binomialRandom (Fin n) (p n)`. -/
theorem tendsto_upper_bound_asymptotic_binomialRandom {C : ℝ} (hC : 0 < C) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, C / (n : ℝ) ≤ (p n : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              (maxNonIsoColors G : ℝ) ≤
                K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))})
        Filter.atTop (nhds 1) := by
  refine ⟨2, by norm_num, ?_⟩
  simpa only [show ∀ x y z w : ℝ, 2 * (x * y * z / w) = x * y * (2 * z) / w by intros; ring] using
    tendsto_upper_bound_binomialRandom hC hp

end Papers.arxiv_2210_02301
