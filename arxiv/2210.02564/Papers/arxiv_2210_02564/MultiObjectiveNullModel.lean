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
public import Papers.arxiv_2210_02564.RankOrdering
public import Papers.arxiv_2210_02564.TriplePrefixMachine
public import Papers.arxiv_2210_02564.FunctionExamples
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn

import PaperLib.Computability.KolmogorovComplexity.Kraft
import Mathlib.Data.Fintype.EquivFin
import Papers.arxiv_2210_02564.RankComplexityBounds
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Multi-Objective Null Model and Simple-Geometry Localization

Formalizes Section 3 (lines 203–233) of Kamaludin Dingle's preprint *"Optima and Simplicity in
Nature"* (`arXiv:2210.02564`): uniform ranking (`Ranking`) and distinct-valued function
(`↥S ↪ Fin M`) null models (Eqs. (5), (7)), simple-geometry sublevel localization
`simpleSublevel` and amplification (Eqs. (6), (8)), and both caveats (`hammingWeight`, `-f₁`).

## Main declarations

- `Ranking`, `rankingOpt`, `rankingTop`, `card_rankingTop`, `uniformOn_rankingOpt_eq`,
  `prod_uniformOn_rankingOpt_eq`, `uniformOn_rankingTop_eq`, `prod_uniformOn_rankingTop_eq`.
- `distinctFnOpt`, `distinctFnTop`, `distinctFnOpt_eq_optimalElem`,
  `distinctFnTop_eq_topRankFinset`, `uniformOn_distinctFnOpt_eq`,
  `prod_uniformOn_distinctFnOpt_eq`, `uniformOn_distinctFnTop_eq`,
  `prod_uniformOn_distinctFnTop_eq`.
- `simpleSublevel`, `card_simpleSublevel_le`, `optimalElem_mem_simpleSublevel`,
  `rankElem_mem_simpleSublevel`, `topRankFinset_subset_simpleSublevel`,
  `topRankFinset_subset_simpleSublevel_of_rank_le`, `uniformOn_ranking_simpleSublevel_eq`,
  `uniformOn_distinctFn_simpleSublevel_eq`, `exists_nonempty_simpleSublevel_stringsOfLength_lt`,
  `uniformOn_rankingTop_simpleSublevel_eq`, `uniformOn_distinctFnTop_simpleSublevel_eq`.
- `neg_optimalElem_le`, `optimalElem_eq_worstElem_neg_iff_strict_max`,
  `exists_tie_optimalElem_ne_worstElem_neg`, `funComplexity_neg_le`,
  `exists_simple_nonoptimal_replicate_false`, `exists_simple_nonoptimal_one_false`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

open Computability MeasureTheory ProbabilityTheory

section UniformRankingNullModel

/-- Total ranking of a finite set `S`, represented as a rank bijection `↥S ≃ Fin S.card`. -/
abbrev Ranking {α : Type*} (S : Finset α) : Type _ := ↥S ≃ Fin S.card

/-- Top-ranked optimal element selected by a ranking `π : ↥S ≃ Fin S.card`. -/
def rankingOpt {α : Type*} (S : Finset α) (hS : S.Nonempty) (π : Ranking S) : ↥S :=
  π.symm ⟨0, hS.card_pos⟩

/-- Definitional characterization of `rankingOpt`. -/
lemma rankingOpt_def {α : Type*} (S : Finset α) (hS : S.Nonempty) (π : Ranking S) :
    rankingOpt S hS π = π.symm ⟨0, hS.card_pos⟩ := by rfl

/-- Evaluating `π` at `rankingOpt S hS π` yields rank `0`. -/
@[simp] lemma apply_rankingOpt {α : Type*} (S : Finset α) (hS : S.Nonempty) (π : Ranking S) :
    π (rankingOpt S hS π) = ⟨0, hS.card_pos⟩ := by simp [rankingOpt_def]

/-- `rankingOpt S hS π = x` if and only if `π` assigns rank `0` to `x`. -/
@[simp] lemma rankingOpt_eq_iff {α : Type*} (S : Finset α) (hS : S.Nonempty)
    {π : Ranking S} {x : ↥S} : rankingOpt S hS π = x ↔ π x = ⟨0, hS.card_pos⟩ := by
  rw [rankingOpt_def, Equiv.symm_apply_eq, eq_comm]

/-- Elements of `S` whose 0-based rank under `π` is strictly less than `r`. -/
def rankingTop {α : Type*} (S : Finset α) (r : ℕ) (π : Ranking S) : Finset ↥S :=
  Finset.univ.filter fun x ↦ (π x).val < r

/-- Definitional characterization of `rankingTop`. -/
lemma rankingTop_def {α : Type*} (S : Finset α) (r : ℕ) (π : Ranking S) :
    rankingTop S r π = Finset.univ.filter fun x ↦ (π x).val < r := by rfl

/-- Membership in `rankingTop S r π`. -/
@[simp, grind =] lemma mem_rankingTop {α : Type*} {S : Finset α} {r : ℕ} {π : Ranking S}
    {x : ↥S} : x ∈ rankingTop S r π ↔ (π x).val < r := by
  rw [rankingTop_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x)

/-- `rankingTop S 0 π` is empty. -/
@[simp, grind =] lemma rankingTop_zero {α : Type*} (S : Finset α) (π : Ranking S) :
    rankingTop S 0 π = ∅ := by ext x; simp

/-- For nonempty `S`, `rankingTop S 1 π` is `{rankingOpt S hS π}`. -/
@[simp, grind =] lemma rankingTop_one {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (π : Ranking S) : rankingTop S 1 π = {rankingOpt S hS π} := by
  ext x; rw [mem_rankingTop, Nat.lt_one_iff, Finset.mem_singleton, eq_comm (a := x),
    rankingOpt_eq_iff, Fin.ext_iff]

/-- The cardinality of `rankingTop S r π` equals `min r S.card`. -/
theorem card_rankingTop {α : Type*} (S : Finset α) (r : ℕ) (π : Ranking S) :
    (rankingTop S r π).card = min r S.card := by
  classical
  have h1 : (rankingTop S r π).card = (Finset.univ.filter fun i : Fin S.card ↦ i.val < r).card :=
    by rw [rankingTop_def]; exact Finset.card_equiv π fun _ ↦ by simp
  have himg : Finset.univ.map (Fin.castLEEmb (min_le_right r S.card)) =
      Finset.univ.filter fun i : Fin S.card ↦ i.val < r := by
    ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ lt_of_lt_of_le j.isLt (min_le_left _ _),
      fun hi ↦ ⟨⟨i.val, lt_min hi i.isLt⟩, rfl⟩⟩
  rw [h1, ← himg, Finset.card_map, Finset.card_fin]

private lemma uniformOn_equivariant_mem_real {α Ω : Type*} {S : Finset α} (hS : S.Nonempty)
    [Finite Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (top : Ω → Finset ↥S) {r : ℕ} (hcard : ∀ ω : Ω, (top ω).card = r)
    (hswap : ∀ x y : ↥S, ∃ Φ : Ω ≃ Ω, ∀ ω, x ∈ top (Φ ω) ↔ y ∈ top ω) (x₁ : ↥S) :
    (uniformOn (Set.univ : Set Ω)).real {ω | x₁ ∈ top ω} = (r : ℝ) / (S.card : ℝ) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  have hmeas_eq (x : ↥S) : (uniformOn (Set.univ : Set Ω)).real {ω | x ∈ top ω} =
      (uniformOn (Set.univ : Set Ω)).real {ω | x₁ ∈ top ω} := by
    obtain ⟨Φ, hΦ⟩ := hswap x x₁; nth_rw 1 [← Φ.map_uniformOn_univ]
    rw [measureReal_def, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      (by ext ω; exact hΦ ω : Φ ⁻¹' {ω | x ∈ top ω} = {ω | x₁ ∈ top ω}), ← measureReal_def]
  have hsum_nat : ∑ x : ↥S, (Finset.univ.filter fun ω : Ω ↦ x ∈ top ω).card =
      Fintype.card Ω * r := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [(fun ω ↦ by rw [← Finset.card_filter]; convert hcard ω using 2; ext x; simp :
      ∀ ω : Ω, (∑ x : ↥S, if x ∈ top ω then (1 : ℕ) else 0) = r)]; simp
  have hsum_real : ∑ x : ↥S, (uniformOn (Set.univ : Set Ω)).real {ω | x ∈ top ω} = (r : ℝ) := by
    simp_rw [(fun x ↦ by rw [← Finset.uniformOn_univ_real_finset]; congr 1; ext ω; simp :
      ∀ x : ↥S, (uniformOn (Set.univ : Set Ω)).real {ω | x ∈ top ω} =
        ((Finset.univ.filter fun ω : Ω ↦ x ∈ top ω).card : ℝ) / Fintype.card Ω)]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum_nat, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hmul := (Finset.sum_congr rfl fun x _ ↦ (hmeas_eq x).symm).trans hsum_real
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hmul
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hS.card_pos.ne')
    ((mul_comm _ _).trans hmul)

private lemma prod_uniformOn_mem_eq {α Ω : Type*} {S : Finset α} [Finite Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (opt : Ω → ↥S) (top : Ω → Finset ↥S)
    {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ x : ↥S, (uniformOn (Set.univ : Set Ω)).real {ω | x ∈ top ω} = q) :
    ((uniformOn (Set.univ : Set Ω)).prod (uniformOn (Set.univ : Set Ω))).real
      {p | opt p.1 ∈ top p.2} = q := by
  have hconst (ω₁ : Ω) : uniformOn (Set.univ : Set Ω)
      (Prod.mk ω₁ ⁻¹' {p : Ω × Ω | opt p.1 ∈ top p.2}) = ENNReal.ofReal q := by
    change uniformOn (Set.univ : Set Ω) {ω₂ | opt ω₁ ∈ top ω₂} = ENNReal.ofReal q
    rw [← hprob (opt ω₁), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, Measure.prod_apply (Set.toFinite _).measurableSet]
  simp_rw [hconst, lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal hq]

/-- Conditional top-`r` inclusion probability under uniform rankings (`r ≤ S.card`). -/
theorem uniformOn_rankingTop_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    [MeasurableSpace (Ranking S)] [MeasurableSingletonClass (Ranking S)]
    {r : ℕ} (hr : r ≤ S.card) (x₁ : ↥S) :
    (uniformOn (Set.univ : Set (Ranking S))).real {π | x₁ ∈ rankingTop S r π} =
      (r : ℝ) / (S.card : ℝ) := by
  classical
  have : Finite (Ranking S) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Nonempty (Ranking S) := ⟨Fintype.equivFinOfCardEq (Fintype.card_coe S)⟩
  refine uniformOn_equivariant_mem_real hS (rankingTop S r)
    (fun π ↦ by rw [card_rankingTop, min_eq_left hr]) (fun x y ↦
      ⟨Equiv.equivCongr (Equiv.swap y x) (Equiv.refl (Fin S.card)), fun π ↦ by
        simp only [mem_rankingTop, Equiv.equivCongr_apply_apply, Equiv.refl_apply,
          (by rw [Equiv.symm_apply_eq, Equiv.swap_apply_left] : (Equiv.swap y x).symm x = y)]⟩) x₁

/-- Joint top-`r` inclusion probability under two independent uniform rankings (`r ≤ S.card`). -/
theorem prod_uniformOn_rankingTop_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    [MeasurableSpace (Ranking S)] [MeasurableSingletonClass (Ranking S)]
    {r : ℕ} (hr : r ≤ S.card) :
    ((uniformOn (Set.univ : Set (Ranking S))).prod (uniformOn Set.univ)).real
      {p | rankingOpt S hS p.1 ∈ rankingTop S r p.2} = (r : ℝ) / (S.card : ℝ) := by
  have : Finite (Ranking S) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Nonempty (Ranking S) := ⟨Fintype.equivFinOfCardEq (Fintype.card_coe S)⟩
  exact prod_uniformOn_mem_eq (rankingOpt S hS) (rankingTop S r)
    (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg S.card)) (uniformOn_rankingTop_eq hS hr)

/-- Conditional coincidence probability under uniform rankings: `rankingOpt S hS π = x₁`. -/
theorem uniformOn_rankingOpt_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    [MeasurableSpace (Ranking S)] [MeasurableSingletonClass (Ranking S)] (x₁ : ↥S) :
    (uniformOn (Set.univ : Set (Ranking S))).real {π | rankingOpt S hS π = x₁} =
      1 / (S.card : ℝ) := by
  have h := uniformOn_rankingTop_eq hS hS.card_pos x₁
  rw [Nat.cast_one] at h; convert h using 2; ext π
  simp only [rankingTop_one S hS, Finset.mem_singleton]; exact eq_comm

/-- Joint coincidence probability under two independent uniform rankings. -/
theorem prod_uniformOn_rankingOpt_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    [MeasurableSpace (Ranking S)] [MeasurableSingletonClass (Ranking S)] :
    ((uniformOn (Set.univ : Set (Ranking S))).prod (uniformOn Set.univ)).real
      {p | rankingOpt S hS p.1 = rankingOpt S hS p.2} = 1 / (S.card : ℝ) := by
  have h := prod_uniformOn_rankingTop_eq hS hS.card_pos
  rw [Nat.cast_one] at h; convert h using 2; ext p
  simp only [rankingTop_one S hS, Finset.mem_singleton]

end UniformRankingNullModel

section DistinctFunctionNullModel

private lemma coe_finset_toList_ne_nil {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    (Finset.univ : Finset ↥S).toList ≠ [] :=
  List.ne_nil_of_length_pos (by simpa using hS.card_pos)

/-- Unique maximizer of a distinct-valued function `f : ↥S ↪ Fin M` over nonempty `S`. -/
noncomputable def distinctFnOpt {α : Type*} (S : Finset α) (hS : S.Nonempty) {M : ℕ}
    (f : ↥S ↪ Fin M) : ↥S :=
  optimalElem (fun x : ↥S ↦ f x) (Finset.univ : Finset ↥S).toList (coe_finset_toList_ne_nil hS)

/-- Definitional characterization of `distinctFnOpt`. -/
lemma distinctFnOpt_def {α : Type*} (S : Finset α) (hS : S.Nonempty) {M : ℕ}
    (f : ↥S ↪ Fin M) (hL : (Finset.univ : Finset ↥S).toList ≠ []) :
    distinctFnOpt S hS f =
      optimalElem (fun x : ↥S ↦ f x) (Finset.univ : Finset ↥S).toList hL := by rfl

/-- Maximality of `distinctFnOpt S hS f`: `f x ≤ f (distinctFnOpt S hS f)` for all `x : ↥S`. -/
theorem le_distinctFnOpt {α : Type*} {S : Finset α} (hS : S.Nonempty) {M : ℕ}
    (f : ↥S ↪ Fin M) (x : ↥S) : f x ≤ f (distinctFnOpt S hS f) := by
  rw [distinctFnOpt_def S hS f (coe_finset_toList_ne_nil hS)]
  exact le_optimalElem (fun y : ↥S ↦ f y) (Finset.univ : Finset ↥S).toList
    (coe_finset_toList_ne_nil hS) (Finset.mem_toList.mpr (Finset.mem_univ x))

/-- Strict maximality of `distinctFnOpt S hS f`: `x ≠ distinctFnOpt S hS f` implies `<`. -/
theorem lt_distinctFnOpt {α : Type*} {S : Finset α} (hS : S.Nonempty) {M : ℕ}
    (f : ↥S ↪ Fin M) {x : ↥S} (hx : x ≠ distinctFnOpt S hS f) :
    f x < f (distinctFnOpt S hS f) :=
  lt_of_le_of_ne (le_distinctFnOpt hS f x) (f.injective.ne hx)

/-- `distinctFnOpt S hS f = x` if and only if `x` maximizes `f` on `↥S`. -/
theorem distinctFnOpt_eq_iff {α : Type*} {S : Finset α} (hS : S.Nonempty) {M : ℕ}
    (f : ↥S ↪ Fin M) {x : ↥S} : distinctFnOpt S hS f = x ↔ ∀ y : ↥S, f y ≤ f x :=
  ⟨fun h y ↦ h ▸ le_distinctFnOpt hS f y,
    fun h ↦ f.injective (le_antisymm (h _) (le_distinctFnOpt hS f x))⟩

/-- Identification of `(distinctFnOpt S hS f).1` with `optimalElem g L hL`. -/
theorem distinctFnOpt_eq_optimalElem {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty)
    {M : ℕ} (f : ↥S ↪ Fin M) (L : List α) (hL : L ≠ []) (hLS : L.toFinset = S)
    (g : α → Fin M) (hg : ∀ x : ↥S, g x.1 = f x) :
    (distinctFnOpt S hS f).1 = optimalElem g L hL := by
  symm; refine optimalElem_eq_of_strict_max g L hL
    (List.mem_toFinset.mp (hLS.symm ▸ (distinctFnOpt S hS f).2)) fun y hy hne ↦ ?_
  rw [hg ⟨y, hLS ▸ List.mem_toFinset.mpr hy⟩, hg (distinctFnOpt S hS f)]
  exact lt_distinctFnOpt hS f fun heq ↦ hne (congr_arg Subtype.val heq)

/-- Top `r` elements of `S` maximizing a distinct-valued function `f : ↥S ↪ Fin M`. -/
noncomputable def distinctFnTop {α : Type*} (S : Finset α) {M : ℕ} (r : ℕ)
    (f : ↥S ↪ Fin M) : Finset ↥S :=
  Finset.univ.filter fun x ↦ (Finset.univ.filter fun y ↦ f x < f y).card < r

/-- Definitional characterization of `distinctFnTop`. -/
lemma distinctFnTop_def {α : Type*} (S : Finset α) {M : ℕ} (r : ℕ) (f : ↥S ↪ Fin M) :
    distinctFnTop S r f =
      Finset.univ.filter fun x ↦ (Finset.univ.filter fun y ↦ f x < f y).card < r := by rfl

/-- Membership in `distinctFnTop S r f`. -/
@[simp, grind =] lemma mem_distinctFnTop {α : Type*} {S : Finset α} {M : ℕ} {r : ℕ}
    {f : ↥S ↪ Fin M} {x : ↥S} :
    x ∈ distinctFnTop S r f ↔ (Finset.univ.filter fun y ↦ f x < f y).card < r := by
  rw [distinctFnTop_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x)

/-- `distinctFnTop S 0 f` is empty. -/
@[simp, grind =] lemma distinctFnTop_zero {α : Type*} (S : Finset α) {M : ℕ}
    (f : ↥S ↪ Fin M) : distinctFnTop S 0 f = ∅ := by ext x; simp

/-- For nonempty `S`, `distinctFnTop S 1 f` is `{distinctFnOpt S hS f}`. -/
@[simp, grind =] theorem distinctFnTop_one {α : Type*} (S : Finset α) (hS : S.Nonempty)
    {M : ℕ} (f : ↥S ↪ Fin M) : distinctFnTop S 1 f = {distinctFnOpt S hS f} := by
  ext x; simp only [mem_distinctFnTop, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_lt, Finset.mem_singleton]
  exact (distinctFnOpt_eq_iff hS f).symm.trans eq_comm

private lemma filter_lt_card_eq_topRankFinset {τ β : Type*} [DecidableEq τ] [LinearOrder β]
    {g : τ → β} {L : List τ} (hL : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b)
    (r : ℕ) :
    L.toFinset.filter (fun x ↦ (L.toFinset.filter fun y ↦ g x < g y).card < r) =
      topRankFinset g L r := by
  let R := rankedList g L; have hR_nodup := rankedList_nodup g hL
  have hR_perm := rankedList_perm g L
  have hcount {k : ℕ} (hk : k < R.length) :
      (L.toFinset.filter fun y : τ ↦ g R[k] < g y).card = k :=
    (Finset.card_bij (s := (Finset.univ : Finset (Fin k)))
      (fun i _ ↦ R[i.val]'(lt_trans i.isLt hk)) (fun i _ ↦ by
        have hiL := hR_perm.mem_iff.mp (List.getElem_mem (lt_trans i.isLt hk))
        have hkL := hR_perm.mem_iff.mp (List.getElem_mem hk)
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hiL, lt_of_le_of_ne
          (rankedList_antitone g L i.isLt.le hk)
          fun heq ↦ ((hR_nodup.getElem_inj_iff).ne.mpr i.isLt.ne) (hinj _ hiL _ hkL heq.symm)⟩)
      (fun _ _ _ _ h ↦ Fin.ext ((hR_nodup.getElem_inj_iff).mp h)) fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
          (hR_perm.mem_iff.mpr (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1))
        exact ⟨⟨j, lt_of_not_ge fun hkj ↦
          not_lt_of_ge (rankedList_antitone g L hkj hj) (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_univ _, rfl⟩).symm.trans (Finset.card_fin k)
  ext x; simp only [Finset.mem_filter, List.mem_toFinset, mem_topRankFinset, topRankList_def]
  refine ⟨fun ⟨hxL, hcard⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (hR_perm.mem_iff.mpr hxL)
    rw [← hkx, hcount hk] at hcard
    exact List.mem_iff_getElem.mpr
      ⟨k, by rw [List.length_take]; exact lt_min hcard hk, by rw [List.getElem_take, hkx]⟩
  · obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi; rw [List.getElem_take] at hix
    refine ⟨hR_perm.mem_iff.mp (List.mem_of_mem_take hx), ?_⟩
    rw [← hix, hcount (lt_of_lt_of_le hi (min_le_right _ _))]
    exact lt_of_lt_of_le hi (min_le_left _ _)

/-- The cardinality of `distinctFnTop S r f` equals `min r S.card`. -/
theorem card_distinctFnTop {α : Type*} (S : Finset α) {M : ℕ} (r : ℕ) (f : ↥S ↪ Fin M) :
    (distinctFnTop S r f).card = min r S.card := by
  classical
  let L := (Finset.univ : Finset ↥S).toList
  have htop : distinctFnTop S r f = topRankFinset f L r := by
    rw [← filter_lt_card_eq_topRankFinset (Finset.nodup_toList _)
      (fun _ _ _ _ h ↦ f.injective h) r, (by ext x; simp [L] : L.toFinset = Finset.univ)]; rfl
  rw [htop, topRankFinset_def, topRankList_def,
    List.toFinset_card_of_nodup (rankedList_nodup f (Finset.nodup_toList _)).take,
    List.length_take, rankedList_length, Finset.length_toList, Finset.card_univ, Fintype.card_coe]

/-- Identification of `distinctFnTop S r f` with `topRankFinset g L r`. -/
theorem distinctFnTop_eq_topRankFinset {α : Type*} [DecidableEq α] {S : Finset α} {M : ℕ}
    (r : ℕ) (f : ↥S ↪ Fin M) (L : List α) (hNodup : L.Nodup) (hL : L.toFinset = S)
    (g : α → Fin M) (hg : ∀ x : ↥S, g x.1 = f x) :
    (distinctFnTop S r f).map ⟨Subtype.val, Subtype.val_injective⟩ = topRankFinset g L r := by
  have hg_inj : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b := fun a ha b hb hab ↦
    congr_arg Subtype.val (f.injective ((hg ⟨a, hL ▸ List.mem_toFinset.mpr ha⟩).symm.trans
      (hab.trans (hg ⟨b, hL ▸ List.mem_toFinset.mpr hb⟩))))
  rw [← filter_lt_card_eq_topRankFinset hNodup hg_inj r]
  have hcard (x : ↥S) : (Finset.univ.filter fun z : ↥S ↦ f x < f z).card =
      (L.toFinset.filter fun z : α ↦ g x.1 < g z).card :=
    Finset.card_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_filter.mpr
        ⟨hL.symm ▸ z.2, by rw [hg x, hg z]; exact (Finset.mem_filter.mp hz).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ let hzL := (Finset.mem_filter.mp hz).1
        ⟨⟨z, hL ▸ hzL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← hg x, ← hg ⟨z, hL ▸ hzL⟩]; exact (Finset.mem_filter.mp hz).2⟩, rfl⟩
  ext y; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_distinctFnTop,
    Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨List.mem_toFinset.mp (hL.symm ▸ x.2), hcard x ▸ hx⟩,
    fun ⟨hyL, hy⟩ ↦ ⟨⟨y, hL ▸ List.mem_toFinset.mpr hyL⟩, (hcard _).symm ▸ hy, rfl⟩⟩

/-- Conditional top-`r` inclusion probability under distinct-valued random functions. -/
theorem uniformOn_distinctFnTop_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {M : ℕ} (hM : S.card ≤ M)
    [MeasurableSpace (↥S ↪ Fin M)] [MeasurableSingletonClass (↥S ↪ Fin M)]
    {r : ℕ} (hr : r ≤ S.card) (x₁ : ↥S) :
    (uniformOn (Set.univ : Set (↥S ↪ Fin M))).real {f | x₁ ∈ distinctFnTop S r f} =
      (r : ℝ) / (S.card : ℝ) := by
  classical
  have : Finite (↥S ↪ Fin M) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Nonempty (↥S ↪ Fin M) :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe S)).toEmbedding.trans (Fin.castLEEmb hM)⟩
  refine uniformOn_equivariant_mem_real hS (distinctFnTop S r)
    (fun f ↦ by rw [card_distinctFnTop, min_eq_left hr]) (fun x y ↦
      ⟨Equiv.embeddingCongr (Equiv.swap y x) (Equiv.refl (Fin M)), fun f ↦ by
        rw [mem_distinctFnTop, mem_distinctFnTop]
        have hcard := Finset.card_equiv (Equiv.swap y x).symm
          (s := Finset.univ.filter fun z : ↥S ↦
            f ((Equiv.swap y x).symm x) < f ((Equiv.swap y x).symm z))
          (t := Finset.univ.filter fun z : ↥S ↦ f ((Equiv.swap y x).symm x) < f z)
          fun _ ↦ by simp
        change (Finset.univ.filter fun z : ↥S ↦
            f ((Equiv.swap y x).symm x) < f ((Equiv.swap y x).symm z)).card < r ↔ _
        rw [hcard]; simp⟩) x₁

/-- Joint top-`r` inclusion probability under two independent distinct-valued random functions. -/
theorem prod_uniformOn_distinctFnTop_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {M : ℕ} (hM : S.card ≤ M)
    [MeasurableSpace (↥S ↪ Fin M)] [MeasurableSingletonClass (↥S ↪ Fin M)]
    {r : ℕ} (hr : r ≤ S.card) :
    ((uniformOn (Set.univ : Set (↥S ↪ Fin M))).prod
      (uniformOn (Set.univ : Set (↥S ↪ Fin M)))).real
      {p | distinctFnOpt S hS p.1 ∈ distinctFnTop S r p.2} = (r : ℝ) / (S.card : ℝ) := by
  have : Finite (↥S ↪ Fin M) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Nonempty (↥S ↪ Fin M) :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe S)).toEmbedding.trans (Fin.castLEEmb hM)⟩
  exact prod_uniformOn_mem_eq (distinctFnOpt S hS) (distinctFnTop S r)
    (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg S.card))
    (uniformOn_distinctFnTop_eq hS hM hr)

/-- Conditional coincidence probability under distinct-valued random functions. -/
theorem uniformOn_distinctFnOpt_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {M : ℕ} (hM : S.card ≤ M)
    [MeasurableSpace (↥S ↪ Fin M)] [MeasurableSingletonClass (↥S ↪ Fin M)] (x₁ : ↥S) :
    (uniformOn (Set.univ : Set (↥S ↪ Fin M))).real {f | distinctFnOpt S hS f = x₁} =
      1 / (S.card : ℝ) := by
  have h := uniformOn_distinctFnTop_eq hS hM hS.card_pos x₁
  rw [Nat.cast_one] at h; convert h using 2; ext f
  simp only [distinctFnTop_one S hS, Finset.mem_singleton]; exact eq_comm

/-- Joint coincidence probability under two independent distinct-valued random functions. -/
theorem prod_uniformOn_distinctFnOpt_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {M : ℕ} (hM : S.card ≤ M)
    [MeasurableSpace (↥S ↪ Fin M)] [MeasurableSingletonClass (↥S ↪ Fin M)] :
    ((uniformOn (Set.univ : Set (↥S ↪ Fin M))).prod
      (uniformOn (Set.univ : Set (↥S ↪ Fin M)))).real
      {p | distinctFnOpt S hS p.1 = distinctFnOpt S hS p.2} = 1 / (S.card : ℝ) := by
  have h := prod_uniformOn_distinctFnTop_eq hS hM hS.card_pos
  rw [Nat.cast_one] at h; convert h using 2; ext p
  simp only [distinctFnTop_one S hS, Finset.mem_singleton]

end DistinctFunctionNullModel

section SimpleSublevelLocalization

/-- Simple-geometry sublevel set $\mathcal{X}_{\le C}$ of elements in `S` with
`prefixComplexityGivenNat x n ≤ C`. -/
noncomputable def simpleSublevel (S : Finset (List Bool)) (n C : ℕ) : Finset (List Bool) :=
  S.filter fun x ↦ prefixComplexityGivenNat x n ≤ C

/-- Definitional characterization of `simpleSublevel`. -/
lemma simpleSublevel_def (S : Finset (List Bool)) (n C : ℕ) :
    simpleSublevel S n C = S.filter fun x ↦ prefixComplexityGivenNat x n ≤ C := by rfl

/-- Membership in `simpleSublevel S n C`. -/
@[simp, grind =] lemma mem_simpleSublevel {S : Finset (List Bool)} {n C : ℕ} {x : List Bool} :
    x ∈ simpleSublevel S n C ↔ x ∈ S ∧ prefixComplexityGivenNat x n ≤ C := by
  simp [simpleSublevel_def]

/-- `simpleSublevel S n C` is a subset of `S`. -/
theorem simpleSublevel_subset (S : Finset (List Bool)) (n C : ℕ) :
    simpleSublevel S n C ⊆ S := fun _ hx ↦ (mem_simpleSublevel.mp hx).1

/-- Counting bound on simple geometries: `(simpleSublevel S n C).card ≤ 2 ^ C`. -/
theorem card_simpleSublevel_le (S : Finset (List Bool)) (n C : ℕ) :
    (simpleSublevel S n C).card ≤ 2 ^ C := by
  have : Finite {x : List Bool | prefixComplexityCond x (natAsString n) ≤ C} :=
    (finite_prefixComplexityCond_le (natAsString n) C).to_subtype
  let emb : ↥(simpleSublevel S n C) →
      {x : List Bool | prefixComplexityCond x (natAsString n) ≤ C} := fun x ↦
    ⟨x.1, by dsimp only [Set.mem_ofPred_eq]; rw [← prefixComplexityGivenNat_def]
             exact (mem_simpleSublevel.mp x.2).2⟩
  have hcard := Nat.card_le_card_of_injective emb
    (fun _ _ h ↦ Subtype.ext (by simpa [emb] using congr_arg Subtype.val h))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hcard.trans (card_prefixComplexityCond_le (natAsString n) C)

/-- Localization of optima into `simpleSublevel L.toFinset n (A + B + c_opt)`. -/
theorem optimalElem_mem_simpleSublevel {β : Type*} [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c_opt : ℕ, ∀ (n A B : ℕ) (L : List (List Bool)) (f : List Bool → β)
      (hL : L ≠ []), Computable f → wordListComplexityGivenNat L n ≤ A → funComplexity f ≤ B →
      optimalElem f L hL ∈ simpleSublevel L.toFinset n (A + B + c_opt) := by
  obtain ⟨c_opt, hc_opt⟩ := prefixComplexityGivenNat_optimalElem_le hLe
  exact ⟨c_opt, fun n A B L f hL hf hLA hfB ↦ mem_simpleSublevel.mpr
    ⟨List.mem_toFinset.mpr (optimalElem_mem f L hL), by have := hc_opt n L f hL hf; omega⟩⟩

/-- Localization of a rank-`r` solution into `simpleSublevel L.toFinset n (A + B + R + c_rank)`. -/
theorem rankElem_mem_simpleSublevel {β : Type*} [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c_rank : ℕ, ∀ (n A B R : ℕ) (L : List (List Bool)) (f : List Bool → β)
      (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length), Computable f →
      wordListComplexityGivenNat L n ≤ A → funComplexity f ≤ B →
      prefixComplexityNatGivenNat r n ≤ R →
      rankElem f L r hr1 hr2 ∈ simpleSublevel L.toFinset n (A + B + R + c_rank) := by
  obtain ⟨c_rank, hc_rank⟩ := prefixComplexityGivenNat_rankElem_word_le hLe
  exact ⟨c_rank, fun n A B R L f r hr1 hr2 hf hLA hfB hrR ↦ mem_simpleSublevel.mpr
    ⟨List.mem_toFinset.mpr (rankElem_mem f L r hr1 hr2),
      by have := hc_rank n L f r hr1 hr2 hf; omega⟩⟩

/-- Localization of `topRankFinset f L r` when all ranks `1 ≤ k ≤ min r L.length` have `K ≤ R`. -/
theorem topRankFinset_subset_simpleSublevel {β : Type*} [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c_top : ℕ, ∀ (n A B R : ℕ) (L : List (List Bool)) (f : List Bool → β) (r : ℕ),
      Computable f → wordListComplexityGivenNat L n ≤ A → funComplexity f ≤ B →
      (∀ k : ℕ, 1 ≤ k → k ≤ min r L.length → prefixComplexityNatGivenNat k n ≤ R) →
      topRankFinset f L r ⊆ simpleSublevel L.toFinset n (A + B + R + c_top) := by
  obtain ⟨c_top, hc_top⟩ := prefixComplexityGivenNat_rankElem_word_le hLe
  refine ⟨c_top, fun n A B R L f r hf hLA hfB hkR x hx ↦ mem_simpleSublevel.mpr ?_⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := (mem_topRankList_iff_exists_rank f L r).mp (mem_topRankFinset.mp hx)
  have h1 := hc_top n L f k hk1 (hk2.trans (min_le_right r L.length)) hf
  have h2 := hkR k hk1 hk2; exact ⟨List.mem_toFinset.mpr (rankElem_mem f L k hk1 _), by omega⟩

/-- Uniform localization of `topRankFinset f L r` for bounded rank `r ≤ r₀`. -/
theorem topRankFinset_subset_simpleSublevel_of_rank_le
    {β : Type*} [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) (r₀ : ℕ) :
    ∃ c_top : ℕ, ∀ (n A B : ℕ) (L : List (List Bool)) (f : List Bool → β) (r : ℕ),
      r ≤ r₀ → Computable f → wordListComplexityGivenNat L n ≤ A → funComplexity f ≤ B →
      topRankFinset f L r ⊆ simpleSublevel L.toFinset n (A + B + c_top) := by
  obtain ⟨c₁, hc₁⟩ := topRankFinset_subset_simpleSublevel hLe
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_le_prefixComplexity
  let R := (Finset.range (r₀ + 1)).sup prefixComplexityNat + c₂
  refine ⟨R + c₁, fun n A B L f r hr hf hLA hfB x hx ↦ ?_⟩
  simpa [Nat.add_assoc] using hc₁ n A B R L f r hf hLA hfB (fun k hk1 hk2 ↦ by
    have hsup : prefixComplexityNat k ≤ (Finset.range (r₀ + 1)).sup prefixComplexityNat :=
      Finset.le_sup (Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((hk2.trans (min_le_left r L.length)).trans hr)))
    have hcond : prefixComplexityNatGivenNat k n ≤ prefixComplexityNat k + c₂ := by
      simpa [prefixComplexityNatGivenNat_def, prefixComplexityGivenNat_def, prefixComplexityNat_def]
        using hc₂ (natAsString k) (natAsString n)
    omega) hx

/-- Localized Eq. (6) probabilities on `simpleSublevel S n C` under rankings. -/
theorem uniformOn_ranking_simpleSublevel_eq (S : Finset (List Bool)) (n C : ℕ)
    (hX : (simpleSublevel S n C).Nonempty) [MeasurableSpace (Ranking (simpleSublevel S n C))]
    [MeasurableSingletonClass (Ranking (simpleSublevel S n C))] :
    (∀ x₁, (uniformOn (Set.univ : Set (Ranking (simpleSublevel S n C)))).real
        {π | rankingOpt (simpleSublevel S n C) hX π = x₁} =
      1 / ((simpleSublevel S n C).card : ℝ)) ∧
      ((uniformOn (Set.univ : Set (Ranking (simpleSublevel S n C)))).prod
        (uniformOn Set.univ)).real {p | rankingOpt (simpleSublevel S n C) hX p.1 =
          rankingOpt (simpleSublevel S n C) hX p.2} = 1 / ((simpleSublevel S n C).card : ℝ) :=
  ⟨uniformOn_rankingOpt_eq hX, prod_uniformOn_rankingOpt_eq hX⟩

/-- Localized Eq. (6) probabilities on `simpleSublevel S n C` under distinct-valued functions. -/
theorem uniformOn_distinctFn_simpleSublevel_eq (S : Finset (List Bool)) (n C : ℕ)
    (hX : (simpleSublevel S n C).Nonempty) {M : ℕ} (hM : (simpleSublevel S n C).card ≤ M)
    [MeasurableSpace (↥(simpleSublevel S n C) ↪ Fin M)]
    [MeasurableSingletonClass (↥(simpleSublevel S n C) ↪ Fin M)] :
    (∀ x₁, (uniformOn (Set.univ : Set (↥(simpleSublevel S n C) ↪ Fin M))).real
        {f | distinctFnOpt (simpleSublevel S n C) hX f = x₁} =
      1 / ((simpleSublevel S n C).card : ℝ)) ∧
      ((uniformOn (Set.univ : Set (↥(simpleSublevel S n C) ↪ Fin M))).prod
        (uniformOn (Set.univ : Set (↥(simpleSublevel S n C) ↪ Fin M)))).real
        {p | distinctFnOpt (simpleSublevel S n C) hX p.1 =
          distinctFnOpt (simpleSublevel S n C) hX p.2} =
        1 / ((simpleSublevel S n C).card : ℝ) :=
  ⟨uniformOn_distinctFnOpt_eq hX hM, prod_uniformOn_distinctFnOpt_eq hX hM⟩

/-- Eq. (6) lower bound `1 / 2 ^ C ≤ 1 / X.card` and strict amplification `1 / S.card < 1 / X.card`.
-/
theorem simpleSublevel_one_div_bounds (S : Finset (List Bool)) (n C : ℕ)
    (hX : (simpleSublevel S n C).Nonempty) :
    (1 : ℝ) / (2 ^ C : ℝ) ≤ 1 / ((simpleSublevel S n C).card : ℝ) ∧
      ((simpleSublevel S n C).card < S.card →
        (1 : ℝ) / (S.card : ℝ) < 1 / ((simpleSublevel S n C).card : ℝ)) :=
  ⟨one_div_le_one_div_of_le (Nat.cast_pos.mpr hX.card_pos)
    (by exact_mod_cast card_simpleSublevel_le S n C),
    fun hlt ↦ one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hX.card_pos) (Nat.cast_lt.mpr hlt)⟩

/-- Concrete separation on binary strings of length `n` when `C < n`. -/
theorem one_div_two_pow_lt_one_div_card_simpleSublevel_stringsOfLength (n C : ℕ)
    (hX : (simpleSublevel (stringsOfLength n) n C).Nonempty) (hCn : C < n) :
    (1 : ℝ) / (2 ^ n : ℝ) < 1 / ((simpleSublevel (stringsOfLength n) n C).card : ℝ) := by
  have hlt : (simpleSublevel (stringsOfLength n) n C).card < (stringsOfLength n).card := by
    rw [card_stringsOfLength]
    exact lt_of_le_of_lt (card_simpleSublevel_le _ n C) (Nat.pow_lt_pow_right (by norm_num) hCn)
  simpa [card_stringsOfLength] using (simpleSublevel_one_div_bounds _ n C hX).2 hlt

/-- Uniform threshold `C₀` witnessing nonemptiness and strict separation on `stringsOfLength n`. -/
theorem exists_nonempty_simpleSublevel_stringsOfLength_lt :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ n : ℕ, C < n →
      (simpleSublevel (stringsOfLength n) n C).Nonempty ∧
        (1 : ℝ) / (2 ^ n : ℝ) < 1 / ((simpleSublevel (stringsOfLength n) n C).card : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := prefixComplexityGivenNat_computable_nat_le computable_natAsString
  refine ⟨C₀, fun C hC n hCn ↦ ?_⟩
  have hX : (simpleSublevel (stringsOfLength n) n C).Nonempty := ⟨natAsString n,
    mem_simpleSublevel.mpr ⟨mem_stringsOfLength.mpr (length_natAsString n), (hC₀ n).trans hC⟩⟩
  exact ⟨hX, one_div_two_pow_lt_one_div_card_simpleSublevel_stringsOfLength n C hX hCn⟩

/-- Localized Eq. (8) top-`r` probabilities on `simpleSublevel S n C` under rankings. -/
theorem uniformOn_rankingTop_simpleSublevel_eq (S : Finset (List Bool)) (n C : ℕ)
    (hX : (simpleSublevel S n C).Nonempty) [MeasurableSpace (Ranking (simpleSublevel S n C))]
    [MeasurableSingletonClass (Ranking (simpleSublevel S n C))]
    {r : ℕ} (hr : r ≤ (simpleSublevel S n C).card) :
    (∀ x₁, (uniformOn (Set.univ : Set (Ranking (simpleSublevel S n C)))).real
        {π | x₁ ∈ rankingTop (simpleSublevel S n C) r π} =
      (r : ℝ) / ((simpleSublevel S n C).card : ℝ)) ∧
      ((uniformOn (Set.univ : Set (Ranking (simpleSublevel S n C)))).prod
        (uniformOn Set.univ)).real {p | rankingOpt (simpleSublevel S n C) hX p.1 ∈
          rankingTop (simpleSublevel S n C) r p.2} = (r : ℝ) / ((simpleSublevel S n C).card : ℝ) :=
  ⟨uniformOn_rankingTop_eq hX hr, prod_uniformOn_rankingTop_eq hX hr⟩

/-- Localized Eq. (8) top-`r` probabilities on `simpleSublevel S n C` under distinct functions. -/
theorem uniformOn_distinctFnTop_simpleSublevel_eq (S : Finset (List Bool)) (n C : ℕ)
    (hX : (simpleSublevel S n C).Nonempty) {M : ℕ} (hM : (simpleSublevel S n C).card ≤ M)
    [MeasurableSpace (↥(simpleSublevel S n C) ↪ Fin M)]
    [MeasurableSingletonClass (↥(simpleSublevel S n C) ↪ Fin M)]
    {r : ℕ} (hr : r ≤ (simpleSublevel S n C).card) :
    (∀ x₁, (uniformOn (Set.univ : Set (↥(simpleSublevel S n C) ↪ Fin M))).real
        {f | x₁ ∈ distinctFnTop (simpleSublevel S n C) r f} =
      (r : ℝ) / ((simpleSublevel S n C).card : ℝ)) ∧
      ((uniformOn (Set.univ : Set (↥(simpleSublevel S n C) ↪ Fin M))).prod
        (uniformOn (Set.univ : Set (↥(simpleSublevel S n C) ↪ Fin M)))).real
        {p | distinctFnOpt (simpleSublevel S n C) hX p.1 ∈
          distinctFnTop (simpleSublevel S n C) r p.2} =
        (r : ℝ) / ((simpleSublevel S n C).card : ℝ) :=
  ⟨uniformOn_distinctFnTop_eq hX hM hr, prod_uniformOn_distinctFnTop_eq hX hM hr⟩

/-- Eq. (8) lower bound `r / 2 ^ C ≤ r / X.card` and strict amplification `r / S.card < r / X.card`.
-/
theorem simpleSublevel_div_bounds (S : Finset (List Bool)) (n C r : ℕ)
    (hX : (simpleSublevel S n C).Nonempty) :
    (r : ℝ) / (2 ^ C : ℝ) ≤ (r : ℝ) / ((simpleSublevel S n C).card : ℝ) ∧
      (1 ≤ r → (simpleSublevel S n C).card < S.card →
        (r : ℝ) / (S.card : ℝ) < (r : ℝ) / ((simpleSublevel S n C).card : ℝ)) :=
  ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg r) (Nat.cast_pos.mpr hX.card_pos)
    (by exact_mod_cast card_simpleSublevel_le S n C),
    fun hr hlt ↦ div_lt_div_of_pos_left (Nat.cast_pos.mpr hr)
      (Nat.cast_pos.mpr hX.card_pos) (Nat.cast_lt.mpr hlt)⟩

end SimpleSublevelLocalization

section Section3Caveats

/-- Negating an objective sends the optimum of `f₁` to a minimizer of `-f₁` over `L`. -/
theorem neg_optimalElem_le {α β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f₁ : α → β) (L : List α) (hL : L ≠ []) {x : α} (hx : x ∈ L) :
    -f₁ (optimalElem f₁ L hL) ≤ -f₁ x := neg_le_neg (le_optimalElem f₁ L hL hx)

/-- If `optimalElem f₁ L hL` is strictly maximal on `L`, it equals `worstElem (-f₁) L hL`. -/
theorem optimalElem_eq_worstElem_neg_of_strict_max {α β : Type*}
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f₁ : α → β) (L : List α) (hL : L ≠ [])
    (hmax : ∀ y ∈ L, y ≠ optimalElem f₁ L hL → f₁ y < f₁ (optimalElem f₁ L hL)) :
    optimalElem f₁ L hL = worstElem (fun x ↦ -f₁ x) L hL :=
  (worstElem_eq_of_strict_min (fun x ↦ -f₁ x) L hL (optimalElem_mem f₁ L hL)
    fun y hy hne ↦ neg_lt_neg (hmax y hy hne)).symm

/-- On a duplicate-free list `L`, `optimalElem f₁ L hL = worstElem (-f₁) L hL` iff strict max. -/
theorem optimalElem_eq_worstElem_neg_iff_strict_max {α β : Type*}
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f₁ : α → β) (L : List α) (hL : L ≠ []) (hNodup : L.Nodup) :
    optimalElem f₁ L hL = worstElem (fun x ↦ -f₁ x) L hL ↔
      ∀ y ∈ L, y ≠ optimalElem f₁ L hL → f₁ y < f₁ (optimalElem f₁ L hL) := by
  refine ⟨fun heq y hy hne ↦ ?_, optimalElem_eq_worstElem_neg_of_strict_max f₁ L hL⟩
  by_contra hnot
  have hfeq := le_antisymm (le_optimalElem f₁ L hL hy) (not_lt.mp hnot)
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (optimalElem_mem f₁ L hL)
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  have hij_ne : i ≠ j := by rintro rfl; exact hne (hjy.symm.trans hix)
  rcases Nat.lt_or_gt_of_ne hij_ne with hij | hji
  · obtain ⟨p, q, hp, hq, hpq, hxp, _⟩ :=
      rankedList_tie_break (fun x ↦ -f₁ x) L hij hj (by rw [hix, hjy, hfeq])
    have hp_eq : (rankedList (fun x ↦ -f₁ x) L)[p]'(by simpa [rankedList_def] using hp) =
        worstElem (fun x ↦ -f₁ x) L hL :=
      (by simp only [rankedList_def, List.getElem_map]; rw [hxp, hix] :
        (rankedList (fun x ↦ -f₁ x) L)[p]'(by simpa [rankedList_def] using hp) =
          optimalElem f₁ L hL).trans heq
    rw [worstElem_def, rankElem_def, (rankedList_nodup _ hNodup).getElem_inj_iff] at hp_eq
    have hq' : q < L.length := by simpa [rankedList_def] using hq
    omega
  · obtain ⟨_, q, _, hq, hpq, _, hxq⟩ := rankedList_tie_break f₁ L hji hi (by rw [hjy, hix, hfeq])
    have hq_eq : (rankedList f₁ L)[q]'(by simpa [rankedList_def] using hq) =
        optimalElem f₁ L hL := by simp only [rankedList_def, List.getElem_map]; rw [hxq, hix]
    rw [optimalElem_def, rankElem_def, (rankedList_nodup _ hNodup).getElem_inj_iff] at hq_eq
    omega

/-- Explicit tie witness where `optimalElem f₁ L hL ≠ worstElem (fun x ↦ -f₁ x) L hL`. -/
theorem exists_tie_optimalElem_ne_worstElem_neg :
    ∃ (L : List (List Bool)) (hL : L ≠ []) (f₁ : List Bool → ℤ),
      optimalElem f₁ L hL ≠ worstElem (fun x ↦ -f₁ x) L hL := by
  let L : List (List Bool) := [[false], [true]]
  refine ⟨L, by simp [L], fun _ ↦ 0, fun heq ↦ ?_⟩
  have hs := (optimalElem_eq_worstElem_neg_iff_strict_max (fun _ ↦ (0 : ℤ)) L (by simp [L])
    (by decide)).mp heq
  by_cases hopt : optimalElem (fun _ ↦ (0 : ℤ)) L (by simp [L]) = [false]
  · exact lt_irrefl (0 : ℤ) (hs [true] (by simp [L]) (by simp [hopt]))
  · exact lt_irrefl (0 : ℤ) (hs [false] (by simp [L]) (Ne.symm hopt))

private lemma computable_int_neg : Computable (Neg.neg : ℤ → ℤ) := by
  let negCode : ℕ → ℕ := fun m ↦ if m = 0 then 0 else if m.bodd then m + 1 else m - 1
  have hnegCode : Primrec negCode :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp Primrec.nat_bodd (Primrec.const true))
        (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
        (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
  refine ((Primrec.option_getD.comp (Primrec.decode.comp (hnegCode.comp Primrec.encode))
    (Primrec.const (0 : ℤ))).of_eq fun x ↦ ?_).to_comp
  have henc : negCode (Encodable.encode x) = Encodable.encode (-x) := by
    cases x with
    | ofNat n => cases n with
      | zero => rfl
      | succ k => change negCode (2 * k + 2) = 2 * k + 1; simp [negCode, Nat.bodd_mul]
    | negSucc k => change negCode (2 * k + 1) = 2 * k + 2; simp [negCode, Nat.bodd_mul]
  rw [henc, Encodable.encodek, Option.getD_some]

/-- Negating an integer-valued computable objective adds at most `O(1)` to `funComplexity`. -/
theorem funComplexity_neg_le :
    ∃ c : ℕ, ∀ f : List Bool → ℤ, Computable f →
      funComplexity (fun x ↦ -f x) ≤ funComplexity f + c :=
  funComplexity_comp_le computable_int_neg

/-- `hammingWeight` of `List.replicate n false` is `0`. -/
@[simp, grind =] lemma hammingWeight_replicate_false (n : ℕ) :
    hammingWeight (List.replicate n false) = 0 := by simp [hammingWeight_def, List.count_replicate]

/-- `hammingWeight` of `List.replicate n true` is `n`. -/
@[simp, grind =] lemma hammingWeight_replicate_true (n : ℕ) :
    hammingWeight (List.replicate n true) = n := by simp [hammingWeight_def]

/-- `hammingWeight` of `true :: List.replicate (n - 1) false` is `1`. -/
lemma hammingWeight_true_cons_replicate_false (n : ℕ) :
    hammingWeight (true :: List.replicate (n - 1) false) = 1 := by
  simp [hammingWeight_def, List.count_replicate]

/-- Non-optimal simple geometry `0^n` (`O(1)` complexity given `n`, minimal Hamming weight). -/
theorem exists_simple_nonoptimal_replicate_false :
    ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n →
      List.replicate n false ∈ wordsOfLength n ∧
        prefixComplexityGivenNat (List.replicate n false) n ≤ c ∧
        ∀ hne : wordsOfLength n ≠ [],
          List.replicate n false ≠ optimalElem hammingWeight (wordsOfLength n) hne ∧
          hammingWeight (List.replicate n false) <
            hammingWeight (optimalElem hammingWeight (wordsOfLength n) hne) := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_computable_nat_le computable_natAsString
  refine ⟨c, fun n hn ↦ ⟨mem_wordsOfLength.mpr List.length_replicate, hc n, fun hne ↦ ?_⟩⟩
  have hopt : optimalElem hammingWeight (wordsOfLength n) hne = List.replicate n true :=
    optimalElem_hammingWeight_wordsOfLength n
  rw [hopt, hammingWeight_replicate_false, hammingWeight_replicate_true]
  exact ⟨fun heq ↦ by have := congr_arg hammingWeight heq; simp at this; omega, by omega⟩

/-- Non-optimal simple geometry `10^{n-1}` (`O(1)` complexity, intermediate value for `n ≥ 3`). -/
theorem exists_simple_nonoptimal_one_false :
    ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n →
      (true :: List.replicate (n - 1) false) ∈ wordsOfLength n ∧
        prefixComplexityGivenNat (true :: List.replicate (n - 1) false) n ≤ c ∧
        ∀ hne : wordsOfLength n ≠ [],
          (true :: List.replicate (n - 1) false) ≠ optimalElem hammingWeight (wordsOfLength n) hne ∧
          hammingWeight (true :: List.replicate (n - 1) false) <
            hammingWeight (optimalElem hammingWeight (wordsOfLength n) hne) ∧
          (3 ≤ n → 0 < hammingWeight (true :: List.replicate (n - 1) false) ∧
            hammingWeight (true :: List.replicate (n - 1) false) <
              hammingWeight (optimalElem hammingWeight (wordsOfLength n) hne)) := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_computable_nat_le
    (Primrec.list_cons.comp (Primrec.const true)
      (primrec_natAsString.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))).to_comp
  refine ⟨c, fun n hn ↦ ⟨mem_wordsOfLength.mpr (by simp; omega), hc n, fun hne ↦ ?_⟩⟩
  have hopt : optimalElem hammingWeight (wordsOfLength n) hne = List.replicate n true :=
    optimalElem_hammingWeight_wordsOfLength n
  rw [hopt, hammingWeight_true_cons_replicate_false, hammingWeight_replicate_true]
  exact ⟨fun heq ↦ by have := congr_arg hammingWeight heq; simp at this; omega, by omega,
    fun _ ↦ by omega⟩

end Section3Caveats

end Papers.arxiv_2210_02564

end
