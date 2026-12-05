module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason R. Calbert, Ryan E. Dougherty, "Upper
   Bounds for Covering Arrays of Higher Index", arXiv:2211.01209 (v1),
   https://arxiv.org/abs/2211.01209v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Finset.Powerset
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Covering Arrays of Higher Index, Basic Bounds, Alteration, and Uniform Random Arrays

This module formalizes under standard Lean axioms the foundational definitions, covering array
number inequalities, column-injectivity logarithmic lower bounds, deterministic two-stage
alteration bounds, and the uniform random array probability space with its independent-column
structure and binomial coverage laws for covering arrays of arbitrary index $\lambda$.

1. **$t$-way interactions, covering arrays, and orthogonal arrays**:
   - `Papers.arxiv_2211_01209.Interaction`: $t$-way interactions $(S, x)$ consisting of a
     $t$-subset $S \subseteq \mathrm{Fin}\;k$ of columns and a value assignment
     $x : S \to \mathrm{Fin}\;v$, with cardinality $\binom{k}{t} v^t$ (`card_interaction`) and
     explicit equivalence `interactionEquivFinsetPairs` to $t$-element sets of column-value pairs
     with $t$ distinct first coordinates.
   - `Papers.arxiv_2211_01209.RowCovers`, `Papers.arxiv_2211_01209.coverageCount`,
     `Papers.arxiv_2211_01209.IsExactlyCovered`, `Papers.arxiv_2211_01209.IsCovered`,
     `Papers.arxiv_2211_01209.IsCoveringArray`, and `Papers.arxiv_2211_01209.IsOrthogonalArray`,
     together with the fiber partition identity `sum_coverageCount_eq_rows`, equivalence
     `isCoveringArray_iff_forall_interaction`, orthogonal-array row count
     `IsOrthogonalArray.rows_eq_mul_pow`, and construction `exists_isOrthogonalArray_self`.
2. **Covering array number $\mathsf{CAN}_\lambda(t, k, v)$ and basic inequalities**:
   - `Papers.arxiv_2211_01209.coveringArrayNumber` and `Papers.arxiv_2211_01209.IsRowOptimal`,
     existence of covering arrays (`exists_isCoveringArray`) and row-optimal covering arrays
     (`exists_isRowOptimal`), exact value `coveringArrayNumber_self` ($\lambda v^t$ when $k = t$),
     and all six basic inequalities: $\lambda v^t \le \mathsf{CAN}_\lambda(t, k, v)$, monotonicity
     in $k$ and $\lambda$, column-symbol restriction
     $v \cdot \mathsf{CAN}_\lambda(t - 1, k - 1, v) \le \mathsf{CAN}_\lambda(t, k, v)$ (and real
     form), row-deletion bound
     $\mathsf{CAN}_1(t, k, v) + \lambda - 1 \le \mathsf{CAN}_\lambda(t, k, v)$, and vertical
     juxtaposition $\mathsf{CAN}_\lambda(t, k, v) \le \lambda \cdot \mathsf{CAN}_1(t, k, v)$.
3. **Column injectivity and deterministic two-stage alteration**:
   - Distinct columns in any covering array with $\lambda \ge 1$, $2 \le t \le k$, $v \ge 2$
     (`injective_col_of_isCoveringArray`), yielding $k \le v^{\mathsf{CAN}_\lambda(t, k, v)}$ and
     $\log k / \log v \le \mathsf{CAN}_\lambda(t, k, v)$, together with deterministic alteration
     row-completion bounds adding $\lambda$ rows per uncovered interaction
     (`coveringArrayNumber_le_add_mul_uncovered`) or $\lambda - \mathrm{coverageCount}(A, I)$ rows
     per interaction (`coveringArrayNumber_le_add_sum_deficit`).
4. **Uniform random array probability space and binomial coverage laws**:
   - `Papers.arxiv_2211_01209.uniformArrayMeasure`: pushforward of the $k$-fold product of
     uniform column measures along coordinate transposition, proved to be a probability measure
     with uniform point/event masses $|E| / v^{N k}$ (`uniformArrayMeasure_real_apply`), mutually
     independent columns (`iIndepFun_col_uniformArrayMeasure`), exact binomial coverage law
     (`uniformArrayMeasure_real_coverageCount_eq`) and uncovered tail probability
     (`uniformArrayMeasure_real_not_isCovered_eq`), first-moment covering array criterion
     (`coveringArrayNumber_le_of_binomialSum_lt_one`), and probabilistic alteration bounds
     (`coveringArrayNumber_le_add_mul_expected_uncovered`,
     `coveringArrayNumber_le_add_expected_deficit`).

## Main declarations

- `Papers.arxiv_2211_01209.Interaction`, `Papers.arxiv_2211_01209.card_interaction`,
  `Papers.arxiv_2211_01209.interactionEquivFinsetPairs`.
- `Papers.arxiv_2211_01209.RowCovers`, `Papers.arxiv_2211_01209.coverageCount`,
  `Papers.arxiv_2211_01209.sum_coverageCount_eq_rows`,
  `Papers.arxiv_2211_01209.IsExactlyCovered`, `Papers.arxiv_2211_01209.IsCovered`,
  `Papers.arxiv_2211_01209.IsCoveringArray`,
  `Papers.arxiv_2211_01209.isCoveringArray_iff_forall_interaction`,
  `Papers.arxiv_2211_01209.IsOrthogonalArray`,
  `Papers.arxiv_2211_01209.IsOrthogonalArray.rows_eq_mul_pow`,
  `Papers.arxiv_2211_01209.exists_isOrthogonalArray_self`.
- `Papers.arxiv_2211_01209.coveringArrayNumber`, `Papers.arxiv_2211_01209.IsRowOptimal`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_self`,
  `Papers.arxiv_2211_01209.mul_pow_le_coveringArrayNumber`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_succ_cols`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_mono_cols`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_succ_index`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_mono_index`,
  `Papers.arxiv_2211_01209.mul_coveringArrayNumber_pred_le`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_pred_le_div`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_one_add_pred_le`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_mul_coveringArrayNumber_one`.
- `Papers.arxiv_2211_01209.injective_col_of_isCoveringArray`,
  `Papers.arxiv_2211_01209.cols_le_pow_coveringArrayNumber`,
  `Papers.arxiv_2211_01209.log_cols_div_log_alphabet_le_coveringArrayNumber`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_add_mul_uncovered`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_add_sum_deficit`.
- `Papers.arxiv_2211_01209.uniformArrayMeasure`,
  `Papers.arxiv_2211_01209.isProbabilityMeasure_uniformArrayMeasure`,
  `Papers.arxiv_2211_01209.uniformArrayMeasure_real_apply`,
  `Papers.arxiv_2211_01209.iIndepFun_col_uniformArrayMeasure`,
  `Papers.arxiv_2211_01209.uniformArrayMeasure_real_coverageCount_eq`,
  `Papers.arxiv_2211_01209.uniformArrayMeasure_real_not_isCovered_eq`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_of_binomialSum_lt_one`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_add_mul_expected_uncovered`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_add_expected_deficit`.

## Source correspondence

Source file: `ex_article.tex` (`arXiv:2211.01209v1`):
- Section 1 (Introduction, lines 88–120): `Interaction`, `card_interaction`,
  `interactionEquivFinsetPairs`, `RowCovers`, `coverageCount`, `IsExactlyCovered`, `IsCovered`,
  `IsCoveringArray`, `isCoveringArray_iff_forall_interaction`, `coveringArrayNumber`,
  `IsRowOptimal`.
- Section 2 (`\label{sec:basic_facts}`, lines 141–154): `mul_pow_le_coveringArrayNumber`,
  `coveringArrayNumber_le_succ_cols`, `coveringArrayNumber_mono_cols`,
  `coveringArrayNumber_le_succ_index`, `coveringArrayNumber_mono_index`,
  `mul_coveringArrayNumber_pred_le`, `coveringArrayNumber_pred_le_div`,
  `coveringArrayNumber_one_add_pred_le`, `coveringArrayNumber_le_mul_coveringArrayNumber_one`.
- Section 4 (`\label{sec:slj}`,
  lines 250–262, 364–380): `IsOrthogonalArray`, `IsOrthogonalArray.rows_eq_mul_pow`,
  `exists_isOrthogonalArray_self`, `coveringArrayNumber_self`, `injective_col_of_isCoveringArray`,
  `cols_le_pow_coveringArrayNumber`, `log_cols_div_log_alphabet_le_coveringArrayNumber`,
  `uniformArrayMeasure`, `isProbabilityMeasure_uniformArrayMeasure`,
  `uniformArrayMeasure_real_apply`, `iIndepFun_col_uniformArrayMeasure`,
  `uniformArrayMeasure_real_coverageCount_eq`, `uniformArrayMeasure_real_not_isCovered_eq`,
  `coveringArrayNumber_le_of_binomialSum_lt_one`.
- Section 6 (`\label{sec:two_stage}`, lines 495–498, 632–637, 732–735):
  `coveringArrayNumber_le_add_mul_uncovered`, `coveringArrayNumber_le_add_sum_deficit`,
  `coveringArrayNumber_le_add_mul_expected_uncovered`,
  `coveringArrayNumber_le_add_expected_deficit`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2211_01209

/-! ### 1. Interactions, Covering Arrays, and Orthogonal Arrays -/

section Interactions

/-- A $t$-way interaction over $k$ columns and a $v$-ary alphabet $\mathrm{Fin}\;v$, represented as
a $t$-element column subset $S \subseteq \mathrm{Fin}\;k$ together with a tuple of values
$x : S \to \mathrm{Fin}\;v$. -/
abbrev Interaction (t k v : ℕ) : Type :=
  Σ S : {S : Finset (Fin k) // S.card = t}, (S.1 → Fin v)

/-- The number of $t$-way interactions over $k$ columns and a $v$-ary alphabet is
$\binom{k}{t} v^t$. -/
theorem card_interaction (t k v : ℕ) :
    Fintype.card (Interaction t k v) = k.choose t * v ^ t := by
  change Fintype.card (Σ S : {S : Finset (Fin k) // S.card = t}, (S.1 → Fin v)) = _
  rw [Fintype.card_sigma]
  have hsub :
      Fintype.card {S : Finset (Fin k) // S.card = t} = k.choose t := by
    let e : {S : Finset (Fin k) // S.card = t} ≃
        ((Finset.univ : Finset (Fin k)).powersetCard t) :=
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hval (S : {S : Finset (Fin k) // S.card = t}) :
      Fintype.card (S.1 → Fin v) = v ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, S.2]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]

private lemma mem_attach_map_pair_iff {k v : ℕ} (S : Finset (Fin k)) (x : S → Fin v)
    (p : Fin k × Fin v) :
    p ∈ S.attach.map ⟨fun c ↦ (c.1, x c), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩ ↔
      ∃ hc : p.1 ∈ S, x ⟨p.1, hc⟩ = p.2 := by
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨c, hc, h⟩
    have hc' : p.1 = c := (congrArg Prod.fst h).symm
    subst hc'
    exact ⟨hc, congrArg Prod.snd h⟩
  · rintro ⟨hc, hv⟩
    exact ⟨p.1, hc, Prod.ext rfl hv⟩

private lemma image_fst_attach_map_pair {k v : ℕ} (S : Finset (Fin k)) (x : S → Fin v) :
    (S.attach.map ⟨fun c ↦ (c.1, x c), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩).image
      Prod.fst = S := by
  ext c
  simp only [Finset.mem_image, mem_attach_map_pair_iff]
  exact ⟨fun ⟨p, ⟨hc, _⟩, hpc⟩ ↦ hpc ▸ hc, fun hc ↦ ⟨(c, x ⟨c, hc⟩), ⟨hc, rfl⟩, rfl⟩⟩

private lemma existsUnique_mem_of_mem_image_fst {t k v : ℕ}
    (P : {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t})
    (c : {c : Fin k // c ∈ P.1.image Prod.fst}) :
    ∃! p, p ∈ P.1 ∧ p.1 = c.1 := by
  obtain ⟨p₀, hp₀, hfst⟩ := Finset.mem_image.mp c.2
  refine ⟨p₀, ⟨hp₀, hfst⟩, ?_⟩
  rintro p₁ ⟨hp₁, hfst₁⟩
  have hinj := (Finset.card_image_iff (f := Prod.fst) (s := P.1)).mp (P.2.2.trans P.2.1.symm)
  exact hinj hp₁ hp₀ (hfst₁.trans hfst.symm)

private lemma eq_of_heq_subtype_eq {k : ℕ} {T₁ T₂ : Finset (Fin k)} (hT : T₁ = T₂)
    {c : T₁} {d : T₂} (hcd : HEq c d) : d.1 = c.1 := by
  subst hT
  exact congrArg Subtype.val (eq_of_heq hcd).symm

private lemma interactionEquivFinsetPairs_left_inv {t k v : ℕ} (I : Interaction t k v) :
    (⟨⟨(I.1.1.attach.map
        ⟨fun c ↦ (c.1, I.2 c), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩).image Prod.fst,
        by rw [image_fst_attach_map_pair, I.1.2]⟩,
      fun c ↦ ((I.1.1.attach.map
        ⟨fun d ↦ (d.1, I.2 d), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩).choose
          (fun p ↦ p.1 = c.1)
          (existsUnique_mem_of_mem_image_fst
            ⟨I.1.1.attach.map
              ⟨fun d ↦ (d.1, I.2 d), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩,
              by rw [Finset.card_map, Finset.card_attach, I.1.2],
              by rw [image_fst_attach_map_pair, I.1.2]⟩ c)).2⟩ : Interaction t k v) = I := by
  rcases I with ⟨⟨S, hS⟩, x⟩
  let P : {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t} :=
    ⟨S.attach.map ⟨fun d ↦ (d.1, x d), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩,
      by rw [Finset.card_map, Finset.card_attach, hS],
      by rw [image_fst_attach_map_pair, hS]⟩
  have himg : P.1.image Prod.fst = S := image_fst_attach_map_pair S x
  refine Sigma.ext (Subtype.ext himg) ?_
  refine Function.hfunext (congrArg (fun T : Finset (Fin k) ↦ {c // c ∈ T}) himg) ?_
  intro c d hcd
  apply heq_of_eq
  have hspec := P.1.choose_spec (fun p ↦ p.1 = c.1) (existsUnique_mem_of_mem_image_fst P c)
  obtain ⟨hcS, hv⟩ := (mem_attach_map_pair_iff S x _).mp hspec.1
  have hdc : (⟨_, hcS⟩ : {e // e ∈ S}) = d :=
    Subtype.ext (hspec.2.trans (eq_of_heq_subtype_eq himg hcd).symm)
  exact hv.symm.trans (congrArg x hdc)

private lemma interactionEquivFinsetPairs_right_inv {t k v : ℕ}
    (P : {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t}) :
    (⟨(P.1.image Prod.fst).attach.map
        ⟨fun c ↦ (c.1, (P.1.choose (fun p ↦ p.1 = c.1)
          (existsUnique_mem_of_mem_image_fst P c)).2),
          fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩,
      by rw [Finset.card_map, Finset.card_attach, P.2.2],
      by rw [image_fst_attach_map_pair, P.2.2]⟩ :
      {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t}) = P := by
  apply Subtype.ext
  ext ⟨c, a⟩
  rw [mem_attach_map_pair_iff]
  dsimp only
  constructor
  · rintro ⟨hc, ha⟩
    have hspec := P.1.choose_spec (fun p ↦ p.1 = c) (existsUnique_mem_of_mem_image_fst P ⟨c, hc⟩)
    have heq : P.1.choose (fun p ↦ p.1 = c) (existsUnique_mem_of_mem_image_fst P ⟨c, hc⟩) =
        (c, a) := Prod.ext hspec.2 ha
    exact heq ▸ hspec.1
  · intro hca
    have hc : c ∈ P.1.image Prod.fst := Finset.mem_image.mpr ⟨(c, a), hca, rfl⟩
    refine ⟨hc, ?_⟩
    have huniq := P.1.choose_eq_iff (fun p ↦ p.1 = c)
      (existsUnique_mem_of_mem_image_fst P ⟨c, hc⟩) |>.mpr ⟨hca, rfl⟩
    exact congrArg Prod.snd huniq

/-- Explicit equivalence between $t$-way interactions `Interaction t k v` and $t$-element sets of
column-value pairs `P : Finset (Fin k × Fin v)` whose $t$ first coordinates are pairwise
distinct. -/
def interactionEquivFinsetPairs (t k v : ℕ) :
    Interaction t k v ≃
      {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t} where
  toFun I :=
    ⟨I.1.1.attach.map ⟨fun c ↦ (c.1, I.2 c), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩,
      by rw [Finset.card_map, Finset.card_attach, I.1.2],
      by rw [image_fst_attach_map_pair, I.1.2]⟩
  invFun P :=
    ⟨⟨P.1.image Prod.fst, P.2.2⟩,
      fun c ↦ (P.1.choose (fun p ↦ p.1 = c.1) (by exact existsUnique_mem_of_mem_image_fst P c)).2⟩
  left_inv I := by exact interactionEquivFinsetPairs_left_inv I
  right_inv P := by exact interactionEquivFinsetPairs_right_inv P

@[simp]
theorem mem_interactionEquivFinsetPairs_apply {t k v : ℕ} (I : Interaction t k v)
    (p : Fin k × Fin v) :
    p ∈ (interactionEquivFinsetPairs t k v I).1 ↔
      ∃ hc : p.1 ∈ I.1.1, I.2 ⟨p.1, hc⟩ = p.2 :=
  mem_attach_map_pair_iff I.1.1 I.2 p

@[simp]
theorem fst_interactionEquivFinsetPairs_symm_apply {t k v : ℕ}
    (P : {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t}) :
    ((interactionEquivFinsetPairs t k v).symm P).1.1 = P.1.image Prod.fst := rfl

@[simp]
theorem snd_interactionEquivFinsetPairs_symm_apply {t k v : ℕ}
    (P : {P : Finset (Fin k × Fin v) // P.card = t ∧ (P.image Prod.fst).card = t})
    (c : {c : Fin k // c ∈ P.1.image Prod.fst}) (a : Fin v) :
    ((interactionEquivFinsetPairs t k v).symm P).2 c = a ↔ (c.1, a) ∈ P.1 := by
  change (P.1.choose (fun p ↦ p.1 = c.1) (existsUnique_mem_of_mem_image_fst P c)).2 = a ↔
    (c.1, a) ∈ P.1
  have hspec := P.1.choose_spec (fun p ↦ p.1 = c.1) (existsUnique_mem_of_mem_image_fst P c)
  constructor
  · rintro rfl
    have heq : P.1.choose (fun p ↦ p.1 = c.1) (existsUnique_mem_of_mem_image_fst P c) =
        (c.1, (P.1.choose (fun p ↦ p.1 = c.1) (existsUnique_mem_of_mem_image_fst P c)).2) :=
      Prod.ext hspec.2 rfl
    exact heq ▸ hspec.1
  · intro hca
    have huniq := P.1.choose_eq_iff (fun p ↦ p.1 = c.1)
      (existsUnique_mem_of_mem_image_fst P c) |>.mpr ⟨hca, rfl⟩
    exact congrArg Prod.snd huniq

/-- Row `r` of an $N \times k$ array `A` covers interaction `I` if `A r c = I.2 c` for every
column `c` in the support of `I`. -/
def RowCovers {N t k v : ℕ} (A : Fin N → Fin k → Fin v) (r : Fin N)
    (I : Interaction t k v) : Prop :=
  ∀ c : I.1.1, A r c.1 = I.2 c

/-- Definitional unfolding of `RowCovers`. -/
lemma rowCovers_def {N t k v : ℕ} (A : Fin N → Fin k → Fin v) (r : Fin N)
    (I : Interaction t k v) :
    RowCovers A r I = (∀ c : I.1.1, A r c.1 = I.2 c) := rfl

@[simp, grind =]
theorem rowCovers_iff {N t k v : ℕ} {A : Fin N → Fin k → Fin v} {r : Fin N}
    {I : Interaction t k v} :
    RowCovers A r I ↔ ∀ c : I.1.1, A r c.1 = I.2 c := Iff.rfl

/-- Decidability of `RowCovers`. -/
instance instDecidableRowCovers {N t k v : ℕ} (A : Fin N → Fin k → Fin v) (r : Fin N)
    (I : Interaction t k v) : Decidable (RowCovers A r I) :=
  decidable_of_iff (∀ c : I.1.1, A r c.1 = I.2 c) rowCovers_iff.symm

/-- The number of rows of `A` that cover interaction `I`. -/
def coverageCount {N t k v : ℕ} (A : Fin N → Fin k → Fin v) (I : Interaction t k v) : ℕ :=
  (Finset.univ.filter fun r : Fin N ↦ RowCovers A r I).card

/-- Definitional unfolding of `coverageCount`. -/
lemma coverageCount_def {N t k v : ℕ} (A : Fin N → Fin k → Fin v) (I : Interaction t k v) :
    coverageCount A I = (Finset.univ.filter fun r : Fin N ↦ RowCovers A r I).card := rfl

/-- The coverage count of any interaction in an $N \times k$ array is at most $N$. -/
theorem coverageCount_le_rows {N t k v : ℕ} (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) : coverageCount A I ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Partitioning the $N$ rows of `A` by their restriction to a fixed $t$-column subset `S` shows
that the coverage counts across all $v^t$ value tuples on `S` sum to $N$. -/
theorem sum_coverageCount_eq_rows {N t k v : ℕ} (A : Fin N → Fin k → Fin v)
    (S : {S : Finset (Fin k) // S.card = t}) :
    ∑ x : S.1 → Fin v, coverageCount A ⟨S, x⟩ = N := by
  have hcov : ∀ (x : S.1 → Fin v) (r : Fin N),
      RowCovers A r ⟨S, x⟩ ↔ (fun c : S.1 ↦ A r c.1) = x :=
    fun x r ↦ ⟨fun h ↦ funext h, fun h c ↦ congrFun h c⟩
  simp_rw [coverageCount_def, hcov]
  have hmaps : Set.MapsTo (fun r : Fin N ↦ fun c : S.1 ↦ A r c.1)
      (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (S.1 → Fin v)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, Fintype.card_fin]

/-- Interaction `I` is $i$-covered in array `A` if it appears in `A` exactly `i` times. -/
def IsExactlyCovered {N t k v : ℕ} (i : ℕ) (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) : Prop :=
  coverageCount A I = i

/-- Definitional unfolding of `IsExactlyCovered`. -/
lemma isExactlyCovered_def {N t k v : ℕ} (i : ℕ) (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) :
    IsExactlyCovered i A I = (coverageCount A I = i) := rfl

@[simp, grind =]
theorem isExactlyCovered_iff {N t k v : ℕ} {i : ℕ} {A : Fin N → Fin k → Fin v}
    {I : Interaction t k v} :
    IsExactlyCovered i A I ↔ coverageCount A I = i := Iff.rfl

/-- Decidability of `IsExactlyCovered`. -/
instance instDecidableIsExactlyCovered {N t k v : ℕ} (i : ℕ) (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) : Decidable (IsExactlyCovered i A I) :=
  decidable_of_iff (coverageCount A I = i) isExactlyCovered_iff.symm

/-- Interaction `I` is $\lambda$-covered in array `A` if it appears in `A` at least $\lambda$
times. -/
def IsCovered {N t k v : ℕ} (lam : ℕ) (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) : Prop :=
  lam ≤ coverageCount A I

/-- Definitional unfolding of `IsCovered`. -/
lemma isCovered_def {N t k v : ℕ} (lam : ℕ) (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) :
    IsCovered lam A I = (lam ≤ coverageCount A I) := rfl

@[simp, grind =]
theorem isCovered_iff {N t k v : ℕ} {lam : ℕ} {A : Fin N → Fin k → Fin v}
    {I : Interaction t k v} :
    IsCovered lam A I ↔ lam ≤ coverageCount A I := Iff.rfl

/-- Decidability of `IsCovered`. -/
instance instDecidableIsCovered {N t k v : ℕ} (lam : ℕ) (A : Fin N → Fin k → Fin v)
    (I : Interaction t k v) : Decidable (IsCovered lam A I) :=
  decidable_of_iff (lam ≤ coverageCount A I) isCovered_iff.symm

/-- An $N \times k$ array `A` over `Fin v` is a covering array $\mathsf{CA}_\lambda(N; t, k, v)$ of
index $\lambda$ and strength $t$ if for every $t$-column subset $S \subseteq \mathrm{Fin}\;k$ and
every tuple $x : S \to \mathrm{Fin}\;v$, at least $\lambda$ rows of `A` agree with `x` on `S`. -/
def IsCoveringArray {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (S : Finset (Fin k)), S.card = t → ∀ x : S → Fin v,
    lam ≤ (Finset.univ.filter fun r : Fin N ↦ ∀ c : S, A r c.1 = x c).card

/-- Definitional unfolding of `IsCoveringArray`. -/
lemma isCoveringArray_def {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    IsCoveringArray lam t A =
      (∀ (S : Finset (Fin k)), S.card = t → ∀ x : S → Fin v,
        lam ≤ (Finset.univ.filter fun r : Fin N ↦ ∀ c : S, A r c.1 = x c).card) := rfl

@[simp, grind =]
theorem isCoveringArray_iff {N k v : ℕ} {lam t : ℕ} {A : Fin N → Fin k → Fin v} :
    IsCoveringArray lam t A ↔
      ∀ (S : Finset (Fin k)), S.card = t → ∀ x : S → Fin v,
        lam ≤ (Finset.univ.filter fun r : Fin N ↦ ∀ c : S, A r c.1 = x c).card := Iff.rfl

/-- Equivalence between the subarray-restriction definition of a covering array and the condition
that every $t$-way interaction in `Interaction t k v` is $\lambda$-covered. -/
theorem isCoveringArray_iff_forall_interaction {N k v : ℕ} {lam t : ℕ}
    {A : Fin N → Fin k → Fin v} :
    IsCoveringArray lam t A ↔ ∀ I : Interaction t k v, IsCovered lam A I := by
  constructor
  · rintro h ⟨⟨S, hS⟩, x⟩
    exact h S hS x
  · intro h S hS x
    exact h ⟨⟨S, hS⟩, x⟩

/-- Decidability of `IsCoveringArray`. -/
instance instDecidableIsCoveringArray {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    Decidable (IsCoveringArray lam t A) :=
  decidable_of_iff (∀ I : Interaction t k v, IsCovered lam A I)
    isCoveringArray_iff_forall_interaction.symm

/-- An $N \times k$ array `A` over `Fin v` is an orthogonal array of index $\lambda$ and strength
$t$ if every $t$-way interaction appears in `A` exactly $\lambda$ times. -/
def IsOrthogonalArray {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ I : Interaction t k v, coverageCount A I = lam

/-- Definitional unfolding of `IsOrthogonalArray`. -/
lemma isOrthogonalArray_def {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    IsOrthogonalArray lam t A = (∀ I : Interaction t k v, coverageCount A I = lam) := rfl

@[simp, grind =]
theorem isOrthogonalArray_iff {N k v : ℕ} {lam t : ℕ} {A : Fin N → Fin k → Fin v} :
    IsOrthogonalArray lam t A ↔ ∀ I : Interaction t k v, coverageCount A I = lam := Iff.rfl

/-- Every orthogonal array of index $\lambda$ and strength $t$ is a covering array of index
$\lambda$ and strength $t$. -/
theorem IsOrthogonalArray.isCoveringArray {N k v lam t : ℕ} {A : Fin N → Fin k → Fin v}
    (hOA : IsOrthogonalArray lam t A) : IsCoveringArray lam t A :=
  isCoveringArray_iff_forall_interaction.mpr fun I ↦ (hOA I).ge

private lemma exists_finset_card_eq {k t : ℕ} (htk : t ≤ k) :
    ∃ S : Finset (Fin k), S.card = t := by
  have hcard : t ≤ (Finset.univ : Finset (Fin k)).card := by simpa using htk
  exact Finset.exists_subset_card_eq hcard |>.imp fun _ h ↦ h.2

/-- Any orthogonal array of index $\lambda$ and strength $t \le k$ over a nonempty alphabet
($1 \le v$) has exactly $N = \lambda v^t$ rows. -/
theorem IsOrthogonalArray.rows_eq_mul_pow {N k v lam t : ℕ} {A : Fin N → Fin k → Fin v}
    (htk : t ≤ k) (hv : 1 ≤ v) (hOA : IsOrthogonalArray lam t A) :
    N = lam * v ^ t := by
  have _ : NeZero v := ⟨by omega⟩
  obtain ⟨S, hS⟩ := exists_finset_card_eq htk
  have hsum := sum_coverageCount_eq_rows A ⟨S, hS⟩
  have hconst : ∀ x : S → Fin v, coverageCount A ⟨⟨S, hS⟩, x⟩ = lam :=
    fun x ↦ hOA ⟨⟨S, hS⟩, x⟩
  simp_rw [hconst] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    hS, smul_eq_mul, mul_comm (v ^ t) lam] at hsum
  exact hsum.symm

/-- When $k = t$ and $1 \le v$, repeating all $v^t$ tuples of length $t$ exactly $\lambda$ times
constructs an orthogonal array with $\lambda v^t$ rows. -/
theorem exists_isOrthogonalArray_self (lam t : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    ∃ A : Fin (lam * v ^ t) → Fin t → Fin v, IsOrthogonalArray lam t A := by
  have _ : NeZero v := ⟨by omega⟩
  have hcard : Fintype.card (Fin lam × (Fin t → Fin v)) = lam * v ^ t := by
    simp [Fintype.card_prod]
  let e : Fin (lam * v ^ t) ≃ Fin lam × (Fin t → Fin v) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun r c ↦ (e r).2 c, ?_⟩
  rintro ⟨⟨S, hS⟩, x⟩
  have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
  subst hSU
  change (Finset.univ.filter fun r : Fin (lam * v ^ t) ↦
    RowCovers (fun r c ↦ (e r).2 c) r ⟨⟨Finset.univ, hS⟩, x⟩).card = lam
  have hbij : (Finset.univ.filter fun r : Fin (lam * v ^ t) ↦
      RowCovers (fun r c ↦ (e r).2 c) r ⟨⟨Finset.univ, hS⟩, x⟩).card =
      (Finset.univ.filter fun p : Fin lam × (Fin t → Fin v) ↦
        p.2 = fun c ↦ x ⟨c, Finset.mem_univ c⟩).card := by
    refine Finset.card_bij (fun r _ ↦ e r) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowCovers_iff] at hr ⊢
      funext c
      exact hr ⟨c, Finset.mem_univ c⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowCovers_iff, e.apply_symm_apply]
        at hp ⊢
      intro c
      exact congrFun hp c.1
  rw [hbij]
  have hprod : (Finset.univ.filter fun p : Fin lam × (Fin t → Fin v) ↦
      p.2 = fun c ↦ x ⟨c, Finset.mem_univ c⟩) =
      (Finset.univ : Finset (Fin lam)) ×ˢ {(fun c ↦ x ⟨c, Finset.mem_univ c⟩)} := by
    ext ⟨i, f⟩
    simp [eq_comm]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
    mul_one]

end Interactions

/-! ### 2. Covering Array Number $\mathsf{CAN}_\lambda(t, k, v)$ and Basic Inequalities -/

section CoveringArrayNumber

/-- For any $\lambda, t, k \in \mathbb{N}$ and $1 \le v$, repeating all $v^k$ tuples of length $k$
over `Fin v` yields a covering array $\mathsf{CA}_\lambda(N; t, k, v)$ with $N = \lambda v^k$
rows. -/
theorem exists_isCoveringArray (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    ∃ N : ℕ, ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  by_cases htk : t ≤ k
  · obtain ⟨A₀, hOA⟩ := exists_isOrthogonalArray_self lam k hv
    refine ⟨lam * v ^ k, A₀, fun S hS x ↦ ?_⟩
    classical
    have hcard_compl : Fintype.card {c : Fin k // c ∉ S} = k - t := by
      let hcompl : {c : Fin k // c ∉ S} ≃ (Sᶜ : Finset (Fin k)) :=
        { toFun := fun c ↦ ⟨c.1, Finset.mem_compl.mpr c.2⟩
          invFun := fun c ↦ ⟨c.1, Finset.mem_compl.mp c.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
      rw [Fintype.card_congr hcompl, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]
    let extendTuple (y : {c : Fin k // c ∉ S} → Fin v) : Fin k → Fin v :=
      fun c ↦ if hc : c ∈ S then x ⟨c, hc⟩ else y ⟨c, hc⟩
    have huniv_card : (Finset.univ : Finset (Fin k)).card = k := by simp
    have hfib : (Finset.univ.filter fun r : Fin (lam * v ^ k) ↦ ∀ c : S, A₀ r c.1 = x c).card =
        ∑ y : {c : Fin k // c ∉ S} → Fin v,
          coverageCount A₀ (⟨⟨Finset.univ, huniv_card⟩, fun c ↦ extendTuple y c.1⟩ :
            Interaction k k v) := by
      have hmaps : Set.MapsTo (fun r : Fin (lam * v ^ k) ↦ fun c : {c : Fin k // c ∉ S} ↦ A₀ r c.1)
          (Finset.univ.filter fun r : Fin (lam * v ^ k) ↦ ∀ c : S, A₀ r c.1 = x c)
          (Finset.univ : Finset ({c : Fin k // c ∉ S} → Fin v)) := fun _ _ ↦ Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun y _ ↦ congrArg Finset.card ?_
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowCovers_iff, extendTuple]
      refine ⟨fun ⟨hx, hy⟩ ⟨c, _⟩ ↦ ?_, fun hr ↦ ⟨fun c ↦ ?_, funext fun c ↦ ?_⟩⟩
      · by_cases hc : c ∈ S <;> [simp [hc, hx ⟨c, hc⟩]; simp [hc, ← congrFun hy ⟨c, hc⟩]]
      · simpa [c.2] using hr ⟨c.1, Finset.mem_univ c.1⟩
      · simpa [c.2] using hr ⟨c.1, Finset.mem_univ c.1⟩
    calc
      lam = lam * 1 := (mul_one lam).symm
      _ ≤ lam * v ^ (k - t) := Nat.mul_le_mul_left lam (Nat.one_le_pow _ v hv)
      _ = ∑ _y : {c : Fin k // c ∉ S} → Fin v, lam := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              hcard_compl, smul_eq_mul, mul_comm]
      _ = (Finset.univ.filter fun r : Fin (lam * v ^ k) ↦ ∀ c : S, A₀ r c.1 = x c).card := by
            rw [hfib]; exact Finset.sum_congr rfl fun y _ ↦ (hOA _).symm
  · exact ⟨0, Fin.elim0, fun S hS _ ↦ absurd hS (by
      have := S.card_le_univ.trans_eq (Fintype.card_fin k); omega)⟩

private lemma nonempty_coveringArraySet (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    {N : ℕ | ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A}.Nonempty :=
  exists_isCoveringArray lam t k hv

/-- The covering array number $\mathsf{CAN}_\lambda(t, k, v)$, defined as the minimum number of
rows $N$ for which a covering array $\mathsf{CA}_\lambda(N; t, k, v)$ exists. -/
noncomputable def coveringArrayNumber (lam t k v : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A}

/-- Definitional unfolding of `coveringArrayNumber`. -/
lemma coveringArrayNumber_def (lam t k v : ℕ) :
    coveringArrayNumber lam t k v =
      sInf {N : ℕ | ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A} := rfl

/-- An $N \times k$ array `A` over `Fin v` is row-optimal for parameters $(\lambda, t, k, v)$ if it
is a covering array of index $\lambda$ and strength $t$ with $N = \mathsf{CAN}_\lambda(t, k, v)$
rows. -/
def IsRowOptimal {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) : Prop :=
  IsCoveringArray lam t A ∧ N = coveringArrayNumber lam t k v

/-- Definitional unfolding of `IsRowOptimal`. -/
lemma isRowOptimal_def {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    IsRowOptimal lam t A = (IsCoveringArray lam t A ∧ N = coveringArrayNumber lam t k v) := rfl

@[simp, grind =]
theorem isRowOptimal_iff {N k v : ℕ} {lam t : ℕ} {A : Fin N → Fin k → Fin v} :
    IsRowOptimal lam t A ↔ IsCoveringArray lam t A ∧ N = coveringArrayNumber lam t k v := Iff.rfl

/-- For $1 \le v$, there exists a covering array on $\mathsf{CAN}_\lambda(t, k, v)$ rows. -/
theorem exists_isCoveringArray_coveringArrayNumber (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    ∃ A : Fin (coveringArrayNumber lam t k v) → Fin k → Fin v, IsCoveringArray lam t A :=
  Nat.sInf_mem (nonempty_coveringArraySet lam t k hv)

/-- For $1 \le v$, there exists a row-optimal covering array for $(\lambda, t, k, v)$. -/
theorem exists_isRowOptimal (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    ∃ N : ℕ, ∃ A : Fin N → Fin k → Fin v, IsRowOptimal lam t A :=
  let ⟨A, hA⟩ := exists_isCoveringArray_coveringArrayNumber lam t k hv
  ⟨coveringArrayNumber lam t k v, A, hA, rfl⟩

/-- Every covering array $\mathsf{CA}_\lambda(N; t, k, v)$ has at least
$\mathsf{CAN}_\lambda(t, k, v)$ rows. -/
theorem coveringArrayNumber_le_of_isCoveringArray {N lam t k v : ℕ}
    {A : Fin N → Fin k → Fin v} (hA : IsCoveringArray lam t A) :
    coveringArrayNumber lam t k v ≤ N :=
  Nat.sInf_le ⟨A, hA⟩

/-- Characterization of upper bounds $\mathsf{CAN}_\lambda(t, k, v) \le M$ when $1 \le v$. -/
theorem coveringArrayNumber_le_iff {lam t k v M : ℕ} (hv : 1 ≤ v) :
    coveringArrayNumber lam t k v ≤ M ↔
      ∃ N ≤ M, ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A :=
  ⟨fun hle ↦ ⟨coveringArrayNumber lam t k v, hle,
    exists_isCoveringArray_coveringArrayNumber lam t k hv⟩,
   fun ⟨_, hNM, _, hA⟩ ↦ (coveringArrayNumber_le_of_isCoveringArray hA).trans hNM⟩

/-- Characterization of lower bounds $M \le \mathsf{CAN}_\lambda(t, k, v)$ when $1 \le v$. -/
theorem le_coveringArrayNumber_iff {lam t k v M : ℕ} (hv : 1 ≤ v) :
    M ≤ coveringArrayNumber lam t k v ↔
      ∀ (N : ℕ) (A : Fin N → Fin k → Fin v), IsCoveringArray lam t A → M ≤ N := by
  rw [coveringArrayNumber, le_csInf_iff' (nonempty_coveringArraySet lam t k hv)]
  exact ⟨fun h N A hA ↦ h N ⟨A, hA⟩, fun h N ⟨A, hA⟩ ↦ h N A hA⟩

/-- Trivial counting lower bound: every covering array $\mathsf{CA}_\lambda(N; t, k, v)$ with
$t \le k$ and $1 \le v$ has at least $\lambda v^t$ rows, so
$\lambda v^t \le \mathsf{CAN}_\lambda(t, k, v)$. -/
theorem mul_pow_le_coveringArrayNumber (lam : ℕ) {t k v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v) :
    lam * v ^ t ≤ coveringArrayNumber lam t k v := by
  rw [le_coveringArrayNumber_iff hv]
  intro N A hA
  obtain ⟨S, hS⟩ := exists_finset_card_eq htk
  have hge : ∀ x ∈ (Finset.univ : Finset (S → Fin v)), lam ≤ coverageCount A ⟨⟨S, hS⟩, x⟩ :=
    fun x _ ↦ isCoveringArray_iff_forall_interaction.mp hA ⟨⟨S, hS⟩, x⟩
  calc
    lam * v ^ t = (Finset.univ : Finset (S → Fin v)).card • lam := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS,
        smul_eq_mul, mul_comm]
    _ ≤ ∑ x : S → Fin v, coverageCount A ⟨⟨S, hS⟩, x⟩ := Finset.card_nsmul_le_sum _ _ _ hge
    _ = N := sum_coverageCount_eq_rows A ⟨S, hS⟩

/-- When $k = t$ and $1 \le v$, the covering array number equals the orthogonal array row count
$\mathsf{CAN}_\lambda(t, t, v) = \lambda v^t$. -/
@[simp]
theorem coveringArrayNumber_self (lam t : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    coveringArrayNumber lam t t v = lam * v ^ t := by
  obtain ⟨_, hOA⟩ := exists_isOrthogonalArray_self lam t hv
  exact le_antisymm (coveringArrayNumber_le_of_isCoveringArray hOA.isCoveringArray)
    (mul_pow_le_coveringArrayNumber lam le_rfl hv)

/-- Monotonicity of $\mathsf{CAN}_\lambda(t, k, v)$ in a single column increment:
$\mathsf{CAN}_\lambda(t, k, v) \le \mathsf{CAN}_\lambda(t, k + 1, v)$. -/
theorem coveringArrayNumber_le_succ_cols (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    coveringArrayNumber lam t k v ≤ coveringArrayNumber lam t (k + 1) v := by
  obtain ⟨A, hA⟩ := exists_isCoveringArray_coveringArrayNumber lam t (k + 1) hv
  refine coveringArrayNumber_le_of_isCoveringArray (A := fun r c ↦ A r c.castSucc) fun S hS x ↦ ?_
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  let S' : Finset (Fin (k + 1)) := S.map emb
  have hS' : S'.card = t := by rw [Finset.card_map, hS]
  have hlt (c : S') : c.1.val < k := by
    obtain ⟨d, _, hd_eq⟩ := Finset.mem_map.mp c.2
    have hval : d.val = c.1.val := by simpa [emb, Fin.val_castSucc] using congrArg Fin.val hd_eq
    exact hval ▸ d.isLt
  have hmem (c : S') : (⟨c.1.val, hlt c⟩ : Fin k) ∈ S := by
    obtain ⟨d, hd, hd_eq⟩ := Finset.mem_map.mp c.2
    have hdeq : (⟨c.1.val, hlt c⟩ : Fin k) = d :=
      Fin.ext (by simpa [emb, Fin.val_castSucc] using congrArg Fin.val hd_eq.symm)
    exact hdeq ▸ hd
  let x' : S' → Fin v := fun c ↦ x ⟨⟨c.1.val, hlt c⟩, hmem c⟩
  refine (hA S' hS' x').trans (le_of_eq (congrArg Finset.card ?_))
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hr c ↦ ?_, fun hr c' ↦ ?_⟩
  · simpa [x', Fin.val_castSucc] using hr ⟨c.1.castSucc, Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩⟩
  · obtain ⟨d, hd, hd_eq⟩ := Finset.mem_map.mp c'.2
    have hdeq : (⟨c'.1.val, hlt c'⟩ : Fin k) = d :=
      Fin.ext (by simpa [emb, Fin.val_castSucc] using congrArg Fin.val hd_eq.symm)
    have hcast : d.castSucc = c'.1 := hd_eq
    rw [← hcast, show x' c' = x ⟨d, hd⟩ from congrArg x (Subtype.ext hdeq)]
    exact hr ⟨d, hd⟩

/-- Monotonicity of $\mathsf{CAN}_\lambda(t, k, v)$ with respect to the number of columns
$k_1 \le k_2$. -/
theorem coveringArrayNumber_mono_cols (lam t : ℕ) {k₁ k₂ v : ℕ} (hk : k₁ ≤ k₂) (hv : 1 ≤ v) :
    coveringArrayNumber lam t k₁ v ≤ coveringArrayNumber lam t k₂ v := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (coveringArrayNumber_le_succ_cols lam t m hv)

/-- Monotonicity of $\mathsf{CAN}_\lambda(t, k, v)$ in a single index increment:
$\mathsf{CAN}_\lambda(t, k, v) \le \mathsf{CAN}_{\lambda + 1}(t, k, v)$. -/
theorem coveringArrayNumber_le_succ_index (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    coveringArrayNumber lam t k v ≤ coveringArrayNumber (lam + 1) t k v := by
  obtain ⟨_, hA⟩ := exists_isCoveringArray_coveringArrayNumber (lam + 1) t k hv
  exact coveringArrayNumber_le_of_isCoveringArray fun S hS x ↦ (Nat.le_succ lam).trans (hA S hS x)

/-- Monotonicity of $\mathsf{CAN}_\lambda(t, k, v)$ with respect to the coverage index
$\lambda_1 \le \lambda_2$. -/
theorem coveringArrayNumber_mono_index {lam₁ lam₂ : ℕ} (t k : ℕ) {v : ℕ}
    (hlam : lam₁ ≤ lam₂) (hv : 1 ≤ v) :
    coveringArrayNumber lam₁ t k v ≤ coveringArrayNumber lam₂ t k v := by
  induction hlam with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (coveringArrayNumber_le_succ_index m t k hv)

/-- Column-symbol restriction lower bound: choosing the least frequent symbol in the last column
and deleting both that column and all rows not carrying that symbol shows
$v \cdot \mathsf{CAN}_\lambda(t - 1, k - 1, v) \le \mathsf{CAN}_\lambda(t, k, v)$ for
$1 \le t \le k$ and $1 \le v$. -/
theorem mul_coveringArrayNumber_pred_le (lam : ℕ) {t k v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) :
    v * coveringArrayNumber lam (t - 1) (k - 1) v ≤ coveringArrayNumber lam t k v := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (ht.trans htk)
  simp only [Nat.add_sub_cancel]
  let N := coveringArrayNumber lam (t' + 1) (k' + 1) v
  obtain ⟨A, hA⟩ : ∃ A : Fin N → Fin (k' + 1) → Fin v, IsCoveringArray lam (t' + 1) A :=
    exists_isCoveringArray_coveringArrayNumber lam (t' + 1) (k' + 1) hv
  let lastCol : Fin (k' + 1) := Fin.last k'
  let rowFib (a : Fin v) : Finset (Fin N) := Finset.univ.filter fun r ↦ A r lastCol = a
  have hsum : ∑ a : Fin v, (rowFib a).card = N := by
    have hmaps : Set.MapsTo (fun r : Fin N ↦ A r lastCol)
        (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin v)) := fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, Fintype.card_fin]
  have hcov_a (a : Fin v) : coveringArrayNumber lam t' k' v ≤ (rowFib a).card := by
    let eR : Fin (rowFib a).card ≃ rowFib a :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (rowFib a))).symm
    let B : Fin (rowFib a).card → Fin k' → Fin v := fun r c ↦ A (eR r).1 c.castSucc
    refine coveringArrayNumber_le_of_isCoveringArray (A := B) fun S hS x ↦ ?_
    let emb : Fin k' ↪ Fin (k' + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k'⟩
    let S' : Finset (Fin (k' + 1)) := insert lastCol (S.map emb)
    have hnotMem : lastCol ∉ S.map emb := fun hm ↦
      let ⟨c, _, hc⟩ := Finset.mem_map.mp hm; (Fin.castSucc_lt_last c).ne hc
    have hS' : S'.card = t' + 1 := by rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, hS]
    have hlt (c : S') (hc : c.1 ≠ lastCol) : c.1.val < k' :=
      Nat.lt_of_le_of_ne (Fin.is_le c.1) fun hval ↦ hc (Fin.ext hval)
    have hmem (c : S') (hc : c.1 ≠ lastCol) : (⟨c.1.val, hlt c hc⟩ : Fin k') ∈ S := by
      rcases Finset.mem_insert.mp c.2 with hlast | hmap
      · exact (hc hlast).elim
      · obtain ⟨d, hd, hd_eq⟩ := Finset.mem_map.mp hmap
        have hdeq : (⟨c.1.val, hlt c hc⟩ : Fin k') = d :=
          Fin.ext (by simpa [emb, Fin.val_castSucc] using congrArg Fin.val hd_eq.symm)
        exact hdeq ▸ hd
    let x' : S' → Fin v := fun c ↦
      if hc : c.1 = lastCol then a else x ⟨⟨c.1.val, hlt c hc⟩, hmem c hc⟩
    refine (hA S' hS' x').trans ?_
    let E : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦ ∀ c : S', A r c.1 = x' c
    have hE_sub : E ⊆ rowFib a := fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      by simpa [x'] using (Finset.mem_filter.mp hr).2 ⟨lastCol, Finset.mem_insert_self _ _⟩⟩
    by_cases hrow_pos : 0 < (rowFib a).card
    · let g : Fin N → Fin (rowFib a).card := fun r ↦
        if hr : r ∈ rowFib a then eR.symm ⟨r, hr⟩ else ⟨0, hrow_pos⟩
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro r hr
        have hr_fib : r ∈ rowFib a := hE_sub hr
        have hr_cov := (Finset.mem_filter.mp hr).2
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        intro c
        have hc' : c.1.castSucc ∈ S' :=
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩)
        have hne : c.1.castSucc ≠ lastCol := (Fin.castSucc_lt_last c.1).ne
        have hgr : (eR (g r)).1 = r := by simp [g, hr_fib]
        have hx_eq : x' ⟨c.1.castSucc, hc'⟩ = x c := by
          simp only [x', dite_eq_right hne]
          exact congrArg x (Subtype.ext (Fin.ext (Fin.val_castSucc c.1)))
        simpa [B, hgr, hx_eq] using hr_cov ⟨c.1.castSucc, hc'⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [g, dite_eq_left (hE_sub hr₁), dite_eq_left (hE_sub hr₂),
          EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at heq
        exact heq
    · have hemp : rowFib a = ∅ := Finset.card_eq_zero.mp (by omega)
      have hE_zero : E.card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp (hemp ▸ hE_sub))
      change E.card ≤ _; omega
  calc
    v * coveringArrayNumber lam t' k' v =
        (Finset.univ : Finset (Fin v)).card • coveringArrayNumber lam t' k' v := by
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ a : Fin v, (rowFib a).card := Finset.card_nsmul_le_sum _ _ _ fun a _ ↦ hcov_a a
    _ = N := hsum

/-- Real division form of the column-symbol restriction inequality:
$\mathsf{CAN}_\lambda(t - 1, k - 1, v) \le \frac{1}{v} \mathsf{CAN}_\lambda(t, k, v)$. -/
theorem coveringArrayNumber_pred_le_div (lam : ℕ) {t k v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) :
    (coveringArrayNumber lam (t - 1) (k - 1) v : ℝ) ≤
      (1 / (v : ℝ)) * (coveringArrayNumber lam t k v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hv)
  have hnat : ((v * coveringArrayNumber lam (t - 1) (k - 1) v : ℕ) : ℝ) ≤
      (coveringArrayNumber lam t k v : ℝ) := by
    exact_mod_cast mul_coveringArrayNumber_pred_le lam ht htk hv
  rw [Nat.cast_mul] at hnat
  rwa [one_div, inv_mul_eq_div, le_div_iff₀' hv_pos]

/-- Row-deletion lower bound: deleting $\lambda - 1$ rows from a row-optimal
$\mathsf{CA}_\lambda(N; t, k, v)$ leaves every $t$-way interaction covered at least once, giving
$\mathsf{CAN}_1(t, k, v) + \lambda - 1 \le \mathsf{CAN}_\lambda(t, k, v)$. -/
theorem coveringArrayNumber_one_add_pred_le {lam t k v : ℕ} (hlam : 1 ≤ lam) (htk : t ≤ k)
    (hv : 1 ≤ v) :
    coveringArrayNumber 1 t k v + lam - 1 ≤ coveringArrayNumber lam t k v := by
  let N := coveringArrayNumber lam t k v
  obtain ⟨A, hA⟩ : ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A :=
    exists_isCoveringArray_coveringArrayNumber lam t k hv
  have hN : lam ≤ N := (mul_one lam ▸ Nat.mul_le_mul_left lam (Nat.one_le_pow t v hv)).trans
    (mul_pow_le_coveringArrayNumber lam htk hv)
  let M : ℕ := N - (lam - 1)
  let B : Fin M → Fin k → Fin v := fun r c ↦ A ⟨r.1, r.2.trans_le (Nat.sub_le _ _)⟩ c
  have hB : IsCoveringArray 1 t B := by
    intro S hS x
    let fullSet : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦ ∀ c : S, A r c.1 = x c
    have hfull : lam ≤ fullSet.card := hA S hS x
    let keptSet : Finset (Fin N) := fullSet.filter fun r : Fin N ↦ r.1 < M
    let dropSet : Finset (Fin N) := fullSet.filter fun r : Fin N ↦ ¬ r.1 < M
    have hsplit : fullSet.card = keptSet.card + dropSet.card :=
      (Finset.card_filter_add_card_filter_not (s := fullSet) (p := fun r : Fin N ↦ r.1 < M)).symm
    have hdrop : dropSet.card ≤ lam - 1 := by
      have hsub : dropSet ⊆ Finset.univ.filter (fun r : Fin N ↦ M ≤ r.1) := fun r hr ↦ by
        simp only [dropSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr ⊢
        exact hr.2
      refine (Finset.card_le_card hsub).trans ?_
      have hbij : (Finset.univ.filter fun r : Fin N ↦ M ≤ r.1).card =
          (Finset.range (N - M)).card :=
        Finset.card_bij (fun r _ ↦ r.1 - M)
          (fun r hr ↦ Finset.mem_range.mpr (by
            have hm := (Finset.mem_filter.mp hr).2; have hrlt := r.2; omega))
          (fun r₁ hr₁ r₂ hr₂ h ↦ Fin.ext (by
            have := (Finset.mem_filter.mp hr₁).2; have := (Finset.mem_filter.mp hr₂).2; omega))
          (fun j hj ↦ by
            have := Finset.mem_range.mp hj
            exact ⟨⟨M + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              show M ≤ M + j by omega⟩, show (M + j) - M = j by omega⟩)
      rw [hbij, Finset.card_range]; omega
    let g : Fin N → Fin M := fun r ↦ if hr : r.1 < M then ⟨r.1, hr⟩ else ⟨0, by omega⟩
    refine (show 1 ≤ keptSet.card by omega).trans (Finset.card_le_card_of_injOn g ?_ ?_)
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact fun c ↦ by simpa [B, g, hr'.2] using (Finset.mem_filter.mp hr'.1).2 c
    · intro r₁ hr₁ r₂ hr₂ heq
      have hval := congrArg Fin.val heq
      simp only [g, dite_eq_left (Finset.mem_filter.mp hr₁).2,
        dite_eq_left (Finset.mem_filter.mp hr₂).2] at hval
      exact Fin.ext hval
  have hle : coveringArrayNumber 1 t k v ≤ M := coveringArrayNumber_le_of_isCoveringArray hB
  omega

/-- Vertical juxtaposition upper bound: repeating a row-optimal $\mathsf{CA}_1(M; t, k, v)$
vertically $\lambda$ times covers every interaction at least $\lambda$ times, giving
$\mathsf{CAN}_\lambda(t, k, v) \le \lambda \cdot \mathsf{CAN}_1(t, k, v)$. -/
theorem coveringArrayNumber_le_mul_coveringArrayNumber_one (lam t k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    coveringArrayNumber lam t k v ≤ lam * coveringArrayNumber 1 t k v := by
  let M := coveringArrayNumber 1 t k v
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Fin M → Fin k → Fin v, IsCoveringArray 1 t A₁ :=
    exists_isCoveringArray_coveringArrayNumber 1 t k hv
  let e : Fin (lam * M) ≃ Fin lam × Fin M :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin lam × Fin M) = lam * M)).symm
  refine coveringArrayNumber_le_of_isCoveringArray (A := fun r c ↦ A₁ (e r).2 c) fun S hS x ↦ ?_
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA₁ S hS x))
  have hr₀_cov : ∀ c : S, A₁ r₀ c.1 = x c := (Finset.mem_filter.mp hr₀).2
  have hinj : Function.Injective (fun i : Fin lam ↦ e.symm (i, r₀)) :=
    fun _ _ h ↦ congrArg Prod.fst (e.symm.injective h)
  calc
    lam = (Finset.univ.map ⟨fun i : Fin lam ↦ e.symm (i, r₀), hinj⟩).card := by simp
    _ ≤ (Finset.univ.filter fun r : Fin (lam * M) ↦ ∀ c : S, A₁ (e r).2 c.1 = x c).card := by
      refine Finset.card_le_card fun r hr ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun c ↦ by simpa [e.apply_symm_apply] using hr₀_cov c

end CoveringArrayNumber

/-! ### 3. Column Injectivity and Deterministic Two-Stage Alteration -/

section ColumnInjectivityAndAlteration

/-- For $\lambda \ge 1$, $2 \le t \le k$, and $2 \le v$, no two distinct columns of a covering array
$\mathsf{CA}_\lambda(N; t, k, v)$ can be identical. -/
theorem injective_col_of_isCoveringArray {N lam t k v : ℕ} (hlam : 1 ≤ lam) (ht : 2 ≤ t)
    (htk : t ≤ k) (hv : 2 ≤ v) {A : Fin N → Fin k → Fin v} (hA : IsCoveringArray lam t A) :
    Function.Injective (fun c : Fin k ↦ fun r : Fin N ↦ A r c) := by
  intro c₁ c₂ hcol
  by_contra hne
  let pairSet : Finset (Fin k) := {c₁, c₂}
  have hpair_card : pairSet.card = 2 := Finset.card_pair hne
  have hsdiff_card : (Finset.univ \ pairSet).card = k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hpair_card]
  obtain ⟨T, hT_sub, hT_card⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ \ pairSet) (n := t - 2) (by omega)
  let S : Finset (Fin k) := pairSet ∪ T
  have hSt : S.card = t := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hT_sub disjoint_sdiff_self_right),
      hpair_card, hT_card]; omega
  have hc₁S : c₁ ∈ S := Finset.mem_union_left T (Finset.mem_insert_self c₁ {c₂})
  have hc₂S : c₂ ∈ S :=
    Finset.mem_union_left T (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))
  let v₀ : Fin v := ⟨0, by omega⟩
  let v₁ : Fin v := ⟨1, by omega⟩
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hlam.trans (hA S hSt fun c ↦ if c.1 = c₁ then v₀ else v₁)))
  have hr_eq := (Finset.mem_filter.mp hr).2
  have h1 : A r c₁ = v₀ := by simpa using hr_eq ⟨c₁, hc₁S⟩
  have h2 : A r c₂ = v₁ := by simpa [Ne.symm hne] using hr_eq ⟨c₂, hc₂S⟩
  exact absurd (congrArg Fin.val (h1.symm.trans ((congrFun hcol r).trans h2))) (by simp [v₀, v₁])

/-- Column-uniqueness cardinality bound: for $\lambda \ge 1$, $2 \le t \le k$, and $2 \le v$,
$k \le v^{\mathsf{CAN}_\lambda(t, k, v)}$. -/
theorem cols_le_pow_coveringArrayNumber {lam t k v : ℕ} (hlam : 1 ≤ lam) (ht : 2 ≤ t)
    (htk : t ≤ k) (hv : 2 ≤ v) :
    k ≤ v ^ coveringArrayNumber lam t k v := by
  let N := coveringArrayNumber lam t k v
  obtain ⟨A, hA⟩ : ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A :=
    exists_isCoveringArray_coveringArrayNumber lam t k (by omega)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _
    (@injective_col_of_isCoveringArray N lam t k v hlam ht htk hv A hA)

/-- Logarithmic lower bound on the covering array number: for $\lambda \ge 1$, $2 \le t \le k$, and
$2 \le v$, $\log k / \log v \le \mathsf{CAN}_\lambda(t, k, v)$. -/
theorem log_cols_div_log_alphabet_le_coveringArrayNumber {lam t k v : ℕ} (hlam : 1 ≤ lam)
    (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v) :
    Real.log (k : ℝ) / Real.log (v : ℝ) ≤ (coveringArrayNumber lam t k v : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hv_gt1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
  rw [div_le_iff₀ (Real.log_pos hv_gt1)]
  have hpow : (k : ℝ) ≤ (v : ℝ) ^ coveringArrayNumber lam t k v := by
    exact_mod_cast cols_le_pow_coveringArrayNumber hlam ht htk hv
  have hlog := Real.log_le_log hk_pos hpow
  rwa [Real.log_pow] at hlog

private lemma interaction_snd_congr {t k v : ℕ} {I₁ I₂ : Interaction t k v} (h : I₁ = I₂)
    (c : Fin k) (hc₁ : c ∈ I₁.1.1) (hc₂ : c ∈ I₂.1.1) :
    I₁.2 ⟨c, hc₁⟩ = I₂.2 ⟨c, hc₂⟩ := by subst h; rfl

/-- Deterministic deficit-completion upper bound: given any initial $N \times k$ array `A` over a
nonempty alphabet ($1 \le v$), appending $\lambda - \mathrm{coverageCount}(A, I)$ dedicated rows
for each interaction `I` produces a covering array of index $\lambda$, proving
$\mathsf{CAN}_\lambda(t, k, v) \le N + \sum_I (\lambda - \mathrm{coverageCount}(A, I))$. -/
theorem coveringArrayNumber_le_add_sum_deficit {N lam t k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) :
    coveringArrayNumber lam t k v ≤
      N + ∑ I : Interaction t k v, (lam - coverageCount A I) := by
  let v₀ : Fin v := ⟨0, by omega⟩
  let D : Type := Σ I : Interaction t k v, Fin (lam - coverageCount A I)
  have hcardD : Fintype.card D = ∑ I : Interaction t k v, (lam - coverageCount A I) := by
    simp [D, Fintype.card_sigma]
  set M : ℕ := ∑ I : Interaction t k v, (lam - coverageCount A I)
  let eD : Fin M ≃ D := (Fintype.equivFinOfCardEq hcardD).symm
  let rowD (j : Fin M) (c : Fin k) : Fin v :=
    if hc : c ∈ (eD j).1.1.1 then (eD j).1.2 ⟨c, hc⟩ else v₀
  let A' : Fin (N + M) → Fin k → Fin v := fun r ↦ Fin.addCases A rowD r
  refine coveringArrayNumber_le_of_isCoveringArray (A := A') ?_
  rw [isCoveringArray_iff_forall_interaction]
  intro I
  rw [isCovered_iff, coverageCount_def]
  by_cases hcov : lam ≤ coverageCount A I
  · refine hcov.trans (Finset.card_le_card_of_injOn (Fin.castAdd M) ?_
      fun _ _ _ _ h ↦ Fin.castAdd_injective N M h)
    intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, rowCovers_iff]
      at hr ⊢
    exact fun c ↦ by simpa [A', Fin.addCases_left] using hr c
  · let origEmb : Fin N ↪ Fin (N + M) := ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩
    let origSet := (Finset.univ.filter fun r : Fin N ↦ RowCovers A r I).map origEmb
    let extraEmb : Fin (lam - coverageCount A I) ↪ Fin (N + M) :=
      ⟨fun u ↦ Fin.natAdd N (eD.symm ⟨I, u⟩), fun u₁ u₂ h ↦ by
        have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv
        have h2 : (⟨I, u₁⟩ : D) = ⟨I, u₂⟩ := eD.symm.injective (Fin.ext (by omega))
        exact eq_of_heq (Sigma.ext_iff.mp h2).2⟩
    let extraSet := (Finset.univ : Finset (Fin (lam - coverageCount A I))).map extraEmb
    have hdisj : Disjoint origSet extraSet := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      obtain ⟨r₀, _, rfl⟩ := Finset.mem_map.mp hr₁
      obtain ⟨u, _, heq⟩ := Finset.mem_map.mp hr₂
      have hval : N + (eD.symm ⟨I, u⟩).val = r₀.val := congrArg Fin.val heq
      have hr₀_lt := r₀.2; omega
    have hsub : origSet ∪ extraSet ⊆
        Finset.univ.filter (fun r : Fin (N + M) ↦ RowCovers A' r I) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowCovers_iff]
      rcases Finset.mem_union.mp hr with horig | hextra
      · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp horig
        intro c; change A' (Fin.castAdd M r₀) c.1 = I.2 c
        simpa [A', Fin.addCases_left] using (Finset.mem_filter.mp hr₀).2 c
      · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hextra
        intro c; change A' (Fin.natAdd N (eD.symm ⟨I, u⟩)) c.1 = I.2 c
        have hadd : A' (Fin.natAdd N (eD.symm ⟨I, u⟩)) c.1 = rowD (eD.symm ⟨I, u⟩) c.1 := by
          simp [A']
        have hfst : (eD (eD.symm ⟨I, u⟩)).1 = I := congrArg Sigma.fst (eD.apply_symm_apply ⟨I, u⟩)
        have hcI : c.1 ∈ (eD (eD.symm ⟨I, u⟩)).1.1.1 := by rw [hfst]; exact c.2
        rw [hadd]; simp only [rowD, dite_eq_left hcI]
        exact interaction_snd_congr hfst c.1 hcI c.2
    have hcard_union : lam ≤ (origSet ∪ extraSet).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin, ← coverageCount_def]; omega
    exact hcard_union.trans (Finset.card_le_card hsub)

/-- Deterministic two-stage alteration bound: given any initial $N \times k$ array `A` over a
nonempty alphabet ($1 \le v$), adding $\lambda$ rows for each interaction not yet $\lambda$-covered
yields a covering array of index $\lambda$, proving
$\mathsf{CAN}_\lambda(t, k, v) \le N + \lambda \cdot
|\{I \mid \neg \mathrm{IsCovered}\;\lambda\;A\;I\}|$. -/
theorem coveringArrayNumber_le_add_mul_uncovered {N lam t k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) :
    coveringArrayNumber lam t k v ≤
      N + lam * (Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card := by
  refine (coveringArrayNumber_le_add_sum_deficit hv A).trans (Nat.add_le_add_left ?_ N)
  calc
    ∑ I : Interaction t k v, (lam - coverageCount A I) =
        ∑ I ∈ Finset.univ.filter (fun I : Interaction t k v ↦ ¬ IsCovered lam A I),
          (lam - coverageCount A I) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun I _ hnot ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, isCovered_iff] at hnot
      omega
    _ ≤ ∑ _I ∈ Finset.univ.filter (fun I : Interaction t k v ↦ ¬ IsCovered lam A I), lam :=
      Finset.sum_le_sum fun I _ ↦ Nat.sub_le lam (coverageCount A I)
    _ = lam * (Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

end ColumnInjectivityAndAlteration

/-! ### 4. Uniform Random Array Probability Space and Binomial Coverage Laws -/

section UniformRandomArray

/-- The uniform probability measure on $N \times k$ arrays over `Fin v`, defined as the pushforward
of the $k$-fold product measure of uniform column distributions along coordinate transposition
`(Fin k → Fin N → Fin v) → (Fin N → Fin k → Fin v)`. -/
noncomputable def uniformArrayMeasure (N k v : ℕ) : Measure (Fin N → Fin k → Fin v) :=
  (Measure.pi fun _ : Fin k ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v))).map
      (fun C r c ↦ C c r)

/-- Definitional unfolding of `uniformArrayMeasure`. -/
lemma uniformArrayMeasure_def (N k v : ℕ) :
    uniformArrayMeasure N k v =
      (Measure.pi fun _ : Fin k ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v))).map
          (fun C r c ↦ C c r) := rfl

private lemma isProbabilityMeasure_uniformCol {N v : ℕ} (hv : 1 ≤ v) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v))) := by
  have _ : Nonempty (Fin v) := ⟨⟨0, by omega⟩⟩
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- For $1 \le v$, `uniformArrayMeasure N k v` is a probability measure. -/
theorem isProbabilityMeasure_uniformArrayMeasure {N k v : ℕ} (hv : 1 ≤ v) :
    IsProbabilityMeasure (uniformArrayMeasure N k v) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v))) :=
    isProbabilityMeasure_uniformCol hv
  rw [uniformArrayMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
    inferInstance

/-- Singleton `ℝ≥0∞` mass of `uniformArrayMeasure N k v` at any array `A` for $1 \le v$:
each $N \times k$ array has probability $(v^{N k})^{-1}$. -/
@[simp]
theorem uniformArrayMeasure_singleton {N k v : ℕ} (hv : 1 ≤ v) (A : Fin N → Fin k → Fin v) :
    uniformArrayMeasure N k v {A} = (((v : ℝ≥0∞) ^ (N * k)))⁻¹ := by
  let colMeas : Measure (Fin N → Fin v) :=
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v))
  have _ : IsProbabilityMeasure colMeas := isProbabilityMeasure_uniformCol hv
  have hpre : (fun C : Fin k → Fin N → Fin v ↦ fun r c ↦ C c r) ⁻¹' {A} =
      Set.univ.pi (fun c : Fin k ↦ ({fun r ↦ A r c} : Set (Fin N → Fin v))) := by
    ext C
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h c ↦ funext fun r ↦ congrFun (congrFun h r) c,
      fun h ↦ funext fun r ↦ funext fun c ↦ congrFun (h c) r⟩
  have hcol_sing (f : Fin N → Fin v) : colMeas {f} = ((v : ℝ≥0∞) ^ N)⁻¹ := by
    change ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v)) {f} = _
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp
  rw [uniformArrayMeasure_def,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton A), hpre, Measure.pi_pi]
  have hprod : ∏ _c : Fin k, ((v : ℝ≥0∞) ^ N)⁻¹ = (((v : ℝ≥0∞) ^ (N * k)))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow, ← pow_mul]
  exact (Finset.prod_congr rfl fun c _ ↦ hcol_sing _).trans hprod

/-- Agreement with `ProbabilityTheory.uniformOn Set.univ`: for $1 \le v$, the independent-column
construction `uniformArrayMeasure N k v` equals the uniform distribution over all $v^{N k}$
arrays. -/
theorem uniformArrayMeasure_eq_uniformOn_univ {N k v : ℕ} (hv : 1 ≤ v) :
    uniformArrayMeasure N k v =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin k → Fin v)) := by
  apply Measure.ext_of_singleton
  intro A
  rw [uniformArrayMeasure_singleton hv A, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp [pow_mul, mul_comm N k]

/-- Singleton real probability of any array `A` under `uniformArrayMeasure N k v` for $1 \le v$. -/
@[simp]
theorem uniformArrayMeasure_real_singleton {N k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) :
    (uniformArrayMeasure N k v).real {A} = (((v : ℝ) ^ (N * k)))⁻¹ := by
  rw [measureReal_def, uniformArrayMeasure_singleton hv A, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- Exact real probability of any event `E` under `uniformArrayMeasure N k v` ($1 \le v$) as the
normalized cardinality $|E| / v^{N k}$. -/
theorem uniformArrayMeasure_real_apply {N k v : ℕ} (hv : 1 ≤ v)
    (E : Set (Fin N → Fin k → Fin v)) [DecidablePred (· ∈ E)] :
    (uniformArrayMeasure N k v).real E =
      ((Finset.univ.filter (· ∈ E)).card : ℝ) / (v : ℝ) ^ (N * k) := by
  let F : Finset (Fin N → Fin k → Fin v) := Finset.univ.filter (· ∈ E)
  have hcoe : E = (F : Set (Fin N → Fin k → Fin v)) := by ext A; simp [F]
  have hmeas : (uniformArrayMeasure N k v).real E = (uniformArrayMeasure N k v).real F :=
    congrArg _ hcoe
  rw [hmeas, uniformArrayMeasure_eq_uniformOn_univ hv, Finset.uniformOn_univ_real_finset]
  simp [F, pow_mul, mul_comm N k]

/-- Bochner expectation of any real observable on `Fin N → Fin k → Fin v` against
`uniformArrayMeasure N k v` ($1 \le v$). -/
theorem integral_uniformArrayMeasure {N k v : ℕ} (hv : 1 ≤ v)
    (f : (Fin N → Fin k → Fin v) → ℝ) :
    ∫ A, f A ∂uniformArrayMeasure N k v =
      ((v : ℝ) ^ (N * k))⁻¹ * ∑ A : Fin N → Fin k → Fin v, f A := by
  rw [uniformArrayMeasure_eq_uniformOn_univ hv, TauCeti.Probability.integral_uniformOn_univ]
  simp [pow_mul, mul_comm N k, smul_eq_mul]

/-- Under `uniformArrayMeasure N k v` ($1 \le v$), the $k$ column random variables
`c ↦ (A ↦ fun r ↦ A r c)` are mutually independent. -/
theorem iIndepFun_col_uniformArrayMeasure {N k v : ℕ} (hv : 1 ≤ v) :
    iIndepFun (fun (c : Fin k) (A : Fin N → Fin k → Fin v) ↦ fun r : Fin N ↦ A r c)
      (uniformArrayMeasure N k v) := by
  let colMeas : Measure (Fin N → Fin v) :=
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Fin v))
  have _ : IsProbabilityMeasure colMeas := isProbabilityMeasure_uniformCol hv
  have _ : IsProbabilityMeasure (uniformArrayMeasure N k v) :=
    isProbabilityMeasure_uniformArrayMeasure hv
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ (measurable_of_finite _).aemeasurable]
  have htr : (uniformArrayMeasure N k v).map (fun A c r ↦ A r c) =
      Measure.pi (fun _ : Fin k ↦ colMeas) := by
    rw [uniformArrayMeasure_def, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    exact Measure.map_id
  rw [htr]
  congr with c
  have hm : (uniformArrayMeasure N k v).map (fun A r ↦ A r c) =
      (Measure.pi fun _ : Fin k ↦ colMeas).map (Function.eval c) := by
    rw [uniformArrayMeasure_def, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    rfl
  rw [hm, (measurePreserving_eval (fun _ : Fin k ↦ colMeas) c).map_eq]

private lemma card_compl_finset {n : ℕ} (T : Finset (Fin n)) :
    Fintype.card {x : Fin n // x ∉ T} = n - T.card := by
  classical
  let e : {x : Fin n // x ∉ T} ≃ (Tᶜ : Finset (Fin n)) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

private lemma card_filter_coverageCount_eq {N t k v : ℕ}
    (I : Interaction t k v) (i : ℕ) :
    (Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦ coverageCount A I = i).card =
      N.choose i * (v ^ (k - t)) ^ i * (v ^ (k - t) * (v ^ t - 1)) ^ (N - i) := by
  classical
  by_cases hi : i ≤ N
  · rcases I with ⟨⟨S, hS⟩, x⟩
    have hcard_S : Fintype.card (S → Fin v) = v ^ t := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS]
    have hcard_compl : Fintype.card ({c : Fin k // c ∉ S} → Fin v) = v ^ (k - t) := by
      rw [Fintype.card_fun, Fintype.card_fin, card_compl_finset S, hS]
    let rowSplit : (Fin k → Fin v) ≃ (S → Fin v) × ({c : Fin k // c ∉ S} → Fin v) :=
      { toFun := fun row ↦ (fun c ↦ row c.1, fun c ↦ row c.1)
        invFun := fun p c ↦ if hc : c ∈ S then p.1 ⟨c, hc⟩ else p.2 ⟨c, hc⟩
        left_inv := fun row ↦ funext fun c ↦ by by_cases hc : c ∈ S <;> simp [hc]
        right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
          (funext fun c ↦ by simp [c.2]) (funext fun c ↦ by simp [c.2]) }
    let goodRow : Type := {row : Fin k → Fin v // ∀ c : S, row c.1 = x c}
    let badRow : Type := {row : Fin k → Fin v // ¬ ∀ c : S, row c.1 = x c}
    have hcard_good : Fintype.card goodRow = v ^ (k - t) := by
      let eG : goodRow ≃ ({c : Fin k // c ∉ S} → Fin v) :=
        { toFun := fun row c ↦ row.1 c.1
          invFun := fun y ↦ ⟨rowSplit.symm (x, y), fun c ↦ by simp [rowSplit, c.2]⟩
          left_inv := fun row ↦ Subtype.ext <| funext fun c ↦ by
            by_cases hc : c ∈ S
            · simpa [rowSplit, hc] using (row.2 ⟨c, hc⟩).symm
            · simp [rowSplit, hc]
          right_inv := fun y ↦ funext fun c ↦ by simp [rowSplit, c.2] }
      rw [Fintype.card_congr eG, hcard_compl]
    have hcard_bad : Fintype.card badRow = v ^ (k - t) * (v ^ t - 1) := by
      let eB : badRow ≃ {u : S → Fin v // u ≠ x} × ({c : Fin k // c ∉ S} → Fin v) :=
        { toFun := fun row ↦
            (⟨(rowSplit row.1).1, fun hu ↦ row.2 fun c ↦ congrFun hu c⟩, (rowSplit row.1).2)
          invFun := fun p ↦
            ⟨rowSplit.symm (p.1.1, p.2), fun hall ↦ p.1.2 (funext fun c ↦ by
              simpa [rowSplit, c.2] using hall c)⟩
          left_inv := fun row ↦ Subtype.ext (rowSplit.symm_apply_apply row.1)
          right_inv := fun ⟨u, y⟩ ↦ Prod.ext
            (Subtype.ext <| funext fun c ↦ by simp [rowSplit])
            (funext fun c ↦ by simp [rowSplit, c.2]) }
      have hcard_ne : Fintype.card {u : S → Fin v // u ≠ x} = v ^ t - 1 := by
        have hsub : {u : S → Fin v // u ≠ x} ≃ ((Finset.univ.erase x : Finset (S → Fin v))) :=
          { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
            invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
            left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
        rw [Fintype.card_congr hsub, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, hcard_S]
      rw [Fintype.card_congr eB, Fintype.card_prod, hcard_ne, hcard_compl, mul_comm]
    have hmaps : Set.MapsTo
        (fun A : Fin N → Fin k → Fin v ↦
          Finset.univ.filter fun r : Fin N ↦ RowCovers A r ⟨⟨S, hS⟩, x⟩)
        (Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦ coverageCount A ⟨⟨S, hS⟩, x⟩ = i)
        ((Finset.univ : Finset (Fin N)).powersetCard i) :=
      fun _ hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib_card (R : Finset (Fin N)) (hR : R ∈ (Finset.univ : Finset (Fin N)).powersetCard i) :
        ((Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦
            coverageCount A ⟨⟨S, hS⟩, x⟩ = i).filter
          fun A ↦ (Finset.univ.filter fun r : Fin N ↦ RowCovers A r ⟨⟨S, hS⟩, x⟩) = R).card =
          (v ^ (k - t)) ^ i * (v ^ (k - t) * (v ^ t - 1)) ^ (N - i) := by
      have hR_card : R.card = i := (Finset.mem_powersetCard.mp hR).2
      have hR_compl : Fintype.card {r : Fin N // r ∉ R} = N - i := by
        rw [card_compl_finset R, hR_card]
      let fibSet := Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦
        (Finset.univ.filter fun r : Fin N ↦ RowCovers A r ⟨⟨S, hS⟩, x⟩) = R
      have hsimp : ((Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦
            coverageCount A ⟨⟨S, hS⟩, x⟩ = i).filter fun A ↦
          (Finset.univ.filter fun r : Fin N ↦ RowCovers A r ⟨⟨S, hS⟩, x⟩) = R) = fibSet := by
        ext A
        simp only [fibSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [coverageCount_def, h, hR_card]
      rw [hsimp]
      let eFib : fibSet ≃ (R → goodRow) × ({r : Fin N // r ∉ R} → badRow) :=
        { toFun := fun A ↦
            (fun r ↦ ⟨A.1 r.1, by
                have hA : (Finset.univ.filter fun r' ↦ RowCovers A.1 r' ⟨⟨S, hS⟩, x⟩) = R :=
                  (Finset.mem_filter.mp A.2).2
                have hr : r.1 ∈ Finset.univ.filter (fun r' ↦ RowCovers A.1 r' ⟨⟨S, hS⟩, x⟩) :=
                  hA.symm ▸ r.2
                exact (Finset.mem_filter.mp hr).2⟩,
              fun r ↦ ⟨A.1 r.1, fun hcov ↦ r.2 <| by
                have hA : (Finset.univ.filter fun r' ↦ RowCovers A.1 r' ⟨⟨S, hS⟩, x⟩) = R :=
                  (Finset.mem_filter.mp A.2).2
                have hmemF : r.1 ∈ Finset.univ.filter (fun r' ↦ RowCovers A.1 r' ⟨⟨S, hS⟩, x⟩) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩
                exact Eq.mp (congrArg (r.1 ∈ ·) hA) hmemF⟩)
          invFun := fun fg ↦
            ⟨fun r ↦ if hr : r ∈ R then (fg.1 ⟨r, hr⟩).1 else (fg.2 ⟨r, hr⟩).1, by
              simp only [fibSet, Finset.mem_filter, Finset.mem_univ, true_and]
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowCovers_iff]
              split_ifs with hr
              · simpa [hr] using (fg.1 ⟨r, hr⟩).2
              · simpa [hr] using (fg.2 ⟨r, hr⟩).2⟩
          left_inv := fun A ↦ Subtype.ext <| funext fun r ↦ by
            by_cases hr : r ∈ R <;> simp [hr]
          right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
            (funext fun r ↦ Subtype.ext <| by simp [r.2])
            (funext fun r ↦ Subtype.ext <| by simp [r.2]) }
      rw [← Fintype.card_coe, Fintype.card_congr eFib, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, hcard_good, hcard_bad, Fintype.card_coe, hR_card, hR_compl]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  · have hemp : (Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦ coverageCount A I = i) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hle := coverageCount_le_rows A I
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul]

/-- **Exact binomial coverage law**: in a uniform random $N \times k$ array over `Fin v` ($1 \le v$)
with $t \le k$, the probability that a given $t$-way interaction `I` is covered exactly `i` times
equals $\binom{N}{i} p^i (1 - p)^{N - i}$ where $p = 1 / v^t$. -/
theorem uniformArrayMeasure_real_coverageCount_eq {N t k v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v)
    (I : Interaction t k v) (i : ℕ) :
    (uniformArrayMeasure N k v).real {A | coverageCount A I = i} =
      (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
  classical
  rw [uniformArrayMeasure_real_apply hv]
  simp only [Set.mem_ofPred_eq]
  rw [card_filter_coverageCount_eq I i]
  by_cases hi : i ≤ N
  · have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hvt_ne : (v : ℝ) ^ t ≠ 0 := pow_ne_zero t hv_pos.ne'
    have hpow_ge1 : 1 ≤ v ^ t := Nat.one_le_pow t v hv
    push_cast [hpow_ge1]
    have hsplit_k : (v : ℝ) ^ (N * k) =
        ((v : ℝ) ^ (k - t)) ^ i * ((v : ℝ) ^ (k - t)) ^ (N - i) *
          ((v : ℝ) ^ t) ^ i * ((v : ℝ) ^ t) ^ (N - i) := by
      have hk_eq : N * k = (k - t) * i + (k - t) * (N - i) + t * i + t * (N - i) := by
        have h1 : (k - t) * i + (k - t) * (N - i) = (k - t) * N := by
          rw [← mul_add, Nat.add_sub_of_le hi]
        have h2 : t * i + t * (N - i) = t * N := by
          rw [← mul_add, Nat.add_sub_of_le hi]
        rw [add_assoc ((k - t) * i + (k - t) * (N - i)), h1, h2, ← add_mul,
          Nat.sub_add_cancel htk, mul_comm]
      rw [hk_eq]; simp only [pow_add, pow_mul]
    have hsub_term : ((v : ℝ) ^ t - 1) / (v : ℝ) ^ t = 1 - 1 / (v : ℝ) ^ t := by
      rw [sub_div, div_self hvt_ne]
    rw [hsplit_k, ← hsub_term]
    have h1mk : ((v : ℝ) ^ (k - t)) ^ i ≠ 0 := pow_ne_zero i (pow_ne_zero _ hv_pos.ne')
    have h2mk : ((v : ℝ) ^ (k - t)) ^ (N - i) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hv_pos.ne')
    have h3vt : ((v : ℝ) ^ t) ^ i ≠ 0 := pow_ne_zero i hvt_ne
    have h4vt : ((v : ℝ) ^ t) ^ (N - i) ≠ 0 := pow_ne_zero _ hvt_ne
    rw [mul_pow, one_div_pow, div_pow]
    field_simp [h1mk, h2mk, h3vt, h4vt]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Exact uncovered binomial tail probability**: in a uniform random $N \times k$ array over
`Fin v` ($1 \le v$) with $t \le k$, the probability that a fixed $t$-way interaction `I` is not
$\lambda$-covered equals
$\sum_{i = 0}^{\lambda - 1} \binom{N}{i} (1 / v^t)^i (1 - 1 / v^t)^{N - i}$. -/
theorem uniformArrayMeasure_real_not_isCovered_eq {N lam t k v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v)
    (I : Interaction t k v) :
    (uniformArrayMeasure N k v).real {A | ¬ IsCovered lam A I} =
      ∑ i ∈ Finset.range lam,
        (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
  have hunion : {A : Fin N → Fin k → Fin v | ¬ IsCovered lam A I} =
      ⋃ i ∈ Finset.range lam, {A : Fin N → Fin k → Fin v | coverageCount A I = i} := by
    ext A
    simp only [Set.mem_ofPred_eq, isCovered_iff, not_le, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨coverageCount A I, h, rfl⟩, fun ⟨_, hi, heq⟩ ↦ heq ▸ hi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range lam : Set ℕ)
      (fun i ↦ {A : Fin N → Fin k → Fin v | coverageCount A I = i}) :=
    fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hAi hAj ↦ hij (hAi.symm.trans hAj)
  let _ : IsProbabilityMeasure (uniformArrayMeasure N k v) :=
    isProbabilityMeasure_uniformArrayMeasure hv
  have hsum_meas :
      (uniformArrayMeasure N k v).real
          (⋃ i ∈ Finset.range lam, {A : Fin N → Fin k → Fin v | coverageCount A I = i}) =
        ∑ i ∈ Finset.range lam,
          (uniformArrayMeasure N k v).real {A | coverageCount A I = i} := by
    rw [measureReal_def, measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  rw [hunion, hsum_meas]
  exact Finset.sum_congr rfl fun i _ ↦ uniformArrayMeasure_real_coverageCount_eq htk hv I i

/-- Expected number of interactions in `Interaction t k v` that are not $\lambda$-covered in a
uniform random $N \times k$ array ($t \le k$, $1 \le v$). -/
theorem integral_card_uncovered_uniformArrayMeasure {N lam t k v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v) :
    ∫ A, ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ)
        ∂uniformArrayMeasure N k v =
      (k.choose t : ℝ) * (v : ℝ) ^ t *
        ∑ i ∈ Finset.range lam,
          (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
  let _ : IsProbabilityMeasure (uniformArrayMeasure N k v) :=
    isProbabilityMeasure_uniformArrayMeasure hv
  have hind (A : Fin N → Fin k → Fin v) :
      ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ) =
        ∑ I : Interaction t k v,
          ({B : Fin N → Fin k → Fin v | ¬ IsCovered lam B I}.indicator
            (fun _ ↦ (1 : ℝ)) A) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun I _ ↦ by simp [Set.indicator]
  simp_rw [hind]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm (I : Interaction t k v) :
      ∫ A, {B : Fin N → Fin k → Fin v | ¬ IsCovered lam B I}.indicator (fun _ ↦ (1 : ℝ)) A
        ∂uniformArrayMeasure N k v =
        ∑ i ∈ Finset.range lam,
          (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
    rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one,
      uniformArrayMeasure_real_not_isCovered_eq htk hv I]
  rw [Finset.sum_congr rfl fun I _ ↦ hterm I, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_interaction]
  push_cast; ring

/-- **Stein–Lovász–Johnson / first-moment covering array existence criterion**: if the union-bound
sum $\binom{k}{t} v^t \sum_{i = 0}^{\lambda - 1} \binom{N}{i} (1 / v^t)^i (1 - 1 / v^t)^{N - i} < 1$
holds for $t \le k$ and $1 \le v$, then there exists a covering array
$\mathsf{CA}_\lambda(N; t, k, v)$ and hence $\mathsf{CAN}_\lambda(t, k, v) \le N$. -/
theorem exists_isCoveringArray_of_binomialSum_lt_one {N lam t k v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v)
    (hlt : (k.choose t : ℝ) * (v : ℝ) ^ t *
      (∑ i ∈ Finset.range lam,
        (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i)) < 1) :
    ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  let μ := uniformArrayMeasure N k v
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformArrayMeasure hv
  have hprob : μ.real (⋃ I : Interaction t k v, {A | ¬ IsCovered lam A I}) < 1 := by
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    rw [Finset.sum_congr rfl fun I _ ↦ uniformArrayMeasure_real_not_isCovered_eq htk hv I,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_interaction]
    convert hlt using 1; push_cast; ring
  have hcompl_pos : 0 < μ.real (⋃ I : Interaction t k v, {A | ¬ IsCovered lam A I})ᶜ := by
    have hadd := measureReal_add_measureReal_compl (μ := μ) (s := ⋃ I : Interaction t k v,
      {A | ¬ IsCovered lam A I}) .of_discrete
    have huniv : μ.real Set.univ = 1 := probReal_univ
    linarith
  obtain ⟨A, hA⟩ := nonempty_of_measureReal_ne_zero hcompl_pos.ne'
  exact ⟨A, isCoveringArray_iff_forall_interaction.mpr fun I ↦
    by_contra fun hnot ↦ hA (Set.mem_iUnion.mpr ⟨I, hnot⟩)⟩

/-- **First-moment upper bound on $\mathsf{CAN}_\lambda(t, k, v)$**: whenever
$\binom{k}{t} v^t \sum_{i = 0}^{\lambda - 1} \binom{N}{i} (1 / v^t)^i (1 - 1 / v^t)^{N - i} < 1$
with $t \le k$ and $1 \le v$, we have $\mathsf{CAN}_\lambda(t, k, v) \le N$. -/
theorem coveringArrayNumber_le_of_binomialSum_lt_one {N lam t k v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v)
    (hlt : (k.choose t : ℝ) * (v : ℝ) ^ t *
      (∑ i ∈ Finset.range lam,
        (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i)) < 1) :
    coveringArrayNumber lam t k v ≤ N := by
  obtain ⟨_, hA⟩ := exists_isCoveringArray_of_binomialSum_lt_one htk hv hlt
  exact coveringArrayNumber_le_of_isCoveringArray hA

/-- **Probabilistic two-stage alteration upper bound**: for any integer initial row count
$N \in \mathbb{N}$ with $t \le k$ and $1 \le v$, sampling a uniform $N \times k$ array and adding
$\lambda$ rows per uncovered interaction yields
$\mathsf{CAN}_\lambda(t, k, v) \le N + \lambda \binom{k}{t} v^t
\sum_{i = 0}^{\lambda - 1} \binom{N}{i} (1 / v^t)^i (1 - 1 / v^t)^{N - i}$. -/
theorem coveringArrayNumber_le_add_mul_expected_uncovered (N lam : ℕ) {t k v : ℕ} (htk : t ≤ k)
    (hv : 1 ≤ v) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      (N : ℝ) + (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t *
        ∑ i ∈ Finset.range lam,
          (N.choose i : ℝ) * (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
  let μ := uniformArrayMeasure N k v
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformArrayMeasure hv
  have hpointwise : ∀ A : Fin N → Fin k → Fin v,
      (coveringArrayNumber lam t k v : ℝ) ≤
        (N : ℝ) + (lam : ℝ) *
          ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ) :=
    fun A ↦ by exact_mod_cast coveringArrayNumber_le_add_mul_uncovered hv A
  have hint := integral_mono (μ := μ) (integrable_const _) Integrable.of_finite hpointwise
  rw [integral_const, probReal_univ, one_smul,
    integral_add (integrable_const _) Integrable.of_finite,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_card_uncovered_uniformArrayMeasure htk hv] at hint
  linarith

/-- **Refined probabilistic deficit alteration bound**: for any integer initial row count $N$ with
$t \le k$ and $1 \le v$, adding only $\lambda - i$ rows per $i$-covered interaction yields
$\mathsf{CAN}_\lambda(t, k, v) \le N + \binom{k}{t} v^t \sum_{i = 0}^{\lambda - 1} (\lambda - i)
\binom{N}{i} (1 / v^t)^i (1 - 1 / v^t)^{N - i}$. -/
theorem coveringArrayNumber_le_add_expected_deficit (N lam : ℕ) {t k v : ℕ} (htk : t ≤ k)
    (hv : 1 ≤ v) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      (N : ℝ) + (k.choose t : ℝ) * (v : ℝ) ^ t *
        ∑ i ∈ Finset.range lam,
          ((lam - i : ℕ) : ℝ) * (N.choose i : ℝ) *
            (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
  let μ := uniformArrayMeasure N k v
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformArrayMeasure hv
  have hpointwise : ∀ A : Fin N → Fin k → Fin v,
      (coveringArrayNumber lam t k v : ℝ) ≤
        (N : ℝ) + ∑ I : Interaction t k v, ((lam - coverageCount A I : ℕ) : ℝ) :=
    fun A ↦ by exact_mod_cast coveringArrayNumber_le_add_sum_deficit hv A
  have hint := integral_mono (μ := μ) (integrable_const _) Integrable.of_finite hpointwise
  rw [integral_const, probReal_univ, one_smul,
    integral_add (integrable_const _) Integrable.of_finite,
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite] at hint
  have hI (I : Interaction t k v) :
      ∫ A, ((lam - coverageCount A I : ℕ) : ℝ) ∂μ =
        ∑ i ∈ Finset.range lam,
          ((lam - i : ℕ) : ℝ) * (N.choose i : ℝ) *
            (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by
    have hdecomp (A : Fin N → Fin k → Fin v) :
        ((lam - coverageCount A I : ℕ) : ℝ) =
          ∑ i ∈ Finset.range lam,
            {B : Fin N → Fin k → Fin v | coverageCount B I = i}.indicator
              (fun _ ↦ ((lam - i : ℕ) : ℝ)) A := by
      by_cases hlt : coverageCount A I < lam
      · rw [Finset.sum_eq_single (coverageCount A I)]
        · simp [Set.indicator]
        · intro j _ hne; simp [Set.indicator, hne.symm]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hlt)).elim
      · rw [show lam - coverageCount A I = 0 by omega, Nat.cast_zero, eq_comm]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : coverageCount A I ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [Set.indicator, hne]
    simp_rw [hdecomp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ .of_discrete, smul_eq_mul,
      uniformArrayMeasure_real_coverageCount_eq htk hv I i]; ring
  rw [Finset.sum_congr rfl fun I _ ↦ hI I, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_interaction] at hint
  calc
    (coveringArrayNumber lam t k v : ℝ) ≤ _ := hint
    _ = (N : ℝ) + (k.choose t : ℝ) * (v : ℝ) ^ t *
        ∑ i ∈ Finset.range lam,
          ((lam - i : ℕ) : ℝ) * (N.choose i : ℝ) *
            (1 / (v : ℝ) ^ t) ^ i * (1 - 1 / (v : ℝ) ^ t) ^ (N - i) := by push_cast; ring

end UniformRandomArray

end Papers.arxiv_2211_01209
