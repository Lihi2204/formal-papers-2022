module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Oliver Roche-Newton,
   "Counting arcs in $\mathbb F_q^2$", arXiv:2209.03064, https://arxiv.org/abs/2209.03064.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.Positivity

/-!
# Arcs in $\mathbb F_q^2$, Collinear Triples, and the Collinearity Hypergraph

This module establishes the foundational definitions and basic incidence/hypergraph bounds for
*Counting arcs in $\mathbb F_q^2$* (`arXiv:2209.03064`, Sections 1, 2.2, and 3.1):

1. **Planar arcs (`IsArc`, `arcs`, `arcsCard`)**:
   A finite point set `P ⊆ F × F` is an *arc* (`IsArc P`) if no three distinct points of `P` are
   collinear (`Collinear F`). We prove equivalence with having at most two points on every affine
   line (`isArc_iff_forall_line_card_le_two`), construct the parabola arc `parabolaArc F` of size
   `|F|` (`\eqref{largearc}`), and deduce the lower bounds `2 ^ |F| ≤ #(arcs F)`
   (`\eqref{arcstriv}`) and `(|F|).choose k ≤ #(arcsCard F k)`.
2. **Collinear triples and point weights (`collinearTriples`, `collinearTripleCount`)**:
   For `P ⊆ F × F`, `collinearTripleCount P` ($T(P)$) counts `3`-element collinear subsets of `P`.
   We express `collinearTripleCount P` as `∑ ℓ, (P ∩ lineFinset ℓ).card.choose 3`, evaluate
   `collinearTripleCount univ = |F| * (|F| + 1) * (|F|).choose 3 < |F| ^ 5` (`|F| ≥ 2`), and
   establish the point-weight identity `\eqref{eq:P}` summing over lines through each `v ∈ P`.
3. **Collinearity `3`-uniform hypergraph (`collinearHypergraph`, `inducedCollinearHypergraph`)**:
   We define the `3`-uniform hypergraph `collinearHypergraph F` on `F × F` and its vertex-induced
   subhypergraph `inducedCollinearHypergraph A` on `↥A`, relating strong independent sets to arcs,
   average degree to `3 * T(A) / #A` (`\eqref{ddefn}`), and maximum pair codegree `Δ₂(H[A])` to
   `|F| - 2` (`\eqref{Delta21}`) and `2 * T(A) ^ (1 / 3)` (`\eqref{Delta22}`).

## Main declarations

- `Papers.arxiv_2209_03064.IsArc`, `arcs`, `arcsCard`, `parabolaArc`, `isArc_parabolaArc`,
  `two_pow_card_le_card_arcs`, `choose_card_le_card_arcsCard`
- `Papers.arxiv_2209_03064.collinearTriples`, `collinearTripleCount`,
  `collinearTripleCount_eq_sum_lines`, `card_collinearTriples_univ`,
  `collinearTripleCount_univ_lt_pow_five`, `three_mul_collinearTripleCount_eq_sum_points`
- `Papers.arxiv_2209_03064.collinearHypergraph`, `inducedCollinearHypergraph`,
  `avgDegree_inducedCollinearHypergraph`, `maxCodegree_two_inducedCollinearHypergraph_le_sub_two`,
  `maxCodegree_two_inducedCollinearHypergraph_le_two_rpow`
-/

public section

open Finset

namespace Papers.arxiv_2209_03064

section CollinearityBridge

variable {F : Type*} [Field F]

private lemma exists_smul_of_mem_lineThrough [DecidableEq F] {p₀ p₁ p : F × F} (hne : p₀ ≠ p₁)
    (hmem : FiniteFieldIncidence.AffineLine.mem p (FiniteFieldIncidence.lineThrough p₀ p₁)) :
    ∃ r : F, p = r • (p₁ - p₀) +ᵥ p₀ := by
  rw [FiniteFieldIncidence.lineThrough_def] at hmem
  split_ifs at hmem with hx
  · simp only [FiniteFieldIncidence.AffineLine.mem_vertical] at hmem
    have hy : p₁.2 - p₀.2 ≠ 0 := fun h ↦ hne (Prod.ext hx.symm (sub_eq_zero.mp h).symm)
    refine ⟨(p.2 - p₀.2) / (p₁.2 - p₀.2), Prod.ext ?_ ?_⟩
    · simp [hx, hmem]
    · simp [div_mul_cancel₀ _ hy]
  · simp only [FiniteFieldIncidence.AffineLine.mem_nonVertical] at hmem
    have hxne : p₁.1 - p₀.1 ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨(p.1 - p₀.1) / (p₁.1 - p₀.1), Prod.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ hxne]
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rw [hmem]
      field_simp [hxne]
      ring

private lemma mem_lineThrough_of_collinear_triple [DecidableEq F] {p₀ p₁ p : F × F}
    (hne : p₀ ≠ p₁) (hcol : Collinear F ({p₀, p₁, p} : Set (F × F))) :
    FiniteFieldIncidence.AffineLine.mem p (FiniteFieldIncidence.lineThrough p₀ p₁) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : p₀ ∈ ({p₀, p₁, p} : Set (F × F)))).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv p₁ (by simp)
  obtain ⟨r, hr⟩ := hv p (by simp)
  have hr₁_ne : r₁ ≠ 0 := by
    rintro rfl
    apply hne
    simpa using hr₁.symm
  have hdiff₁ : p₁ - p₀ = r₁ • v := sub_eq_iff_eq_add.mpr (by simpa [vadd_eq_add] using hr₁)
  have hdiff : p - p₀ = r • v := sub_eq_iff_eq_add.mpr (by simpa [vadd_eq_add] using hr)
  have hrel : p - p₀ = (r / r₁) • (p₁ - p₀) := by
    rw [hdiff, hdiff₁, smul_smul, div_mul_cancel₀ _ hr₁_ne]
  have hf : p.1 - p₀.1 = (r / r₁) * (p₁.1 - p₀.1) := congrArg Prod.fst hrel
  have hs : p.2 - p₀.2 = (r / r₁) * (p₁.2 - p₀.2) := congrArg Prod.snd hrel
  rw [FiniteFieldIncidence.lineThrough_def]
  split_ifs with hx
  · simp only [FiniteFieldIncidence.AffineLine.mem_vertical]
    rw [hx, sub_self, mul_zero] at hf
    exact sub_eq_zero.mp hf
  · simp only [FiniteFieldIncidence.AffineLine.mem_nonVertical]
    have hxne : p₁.1 - p₀.1 ≠ 0 := sub_ne_zero.mpr hx
    have hmul : (p.2 - p₀.2) * (p₁.1 - p₀.1) = (p₁.2 - p₀.2) * (p.1 - p₀.1) := by
      rw [hf, hs]
      ring
    field_simp [hxne]
    linear_combination hmul

/-- A finite subset `S ⊆ F × F` is collinear if and only if all points of `S` lie on a common
affine line of `FiniteFieldIncidence.AffineLine F`. -/
theorem collinear_iff_exists_affineLine_mem (S : Finset (F × F)) :
    Collinear F (S : Set (F × F)) ↔
      ∃ ℓ : FiniteFieldIncidence.AffineLine F,
        ∀ p ∈ S, FiniteFieldIncidence.AffineLine.mem p ℓ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ ↦ ⟨.vertical 0, by simp⟩, fun _ ↦ by simpa using collinear_empty F (F × F)⟩
  · by_cases hsingle : ∀ p ∈ S, p = p₀
    · constructor
      · intro _
        refine ⟨.vertical p₀.1, fun p hp ↦ ?_⟩
        rw [hsingle p hp]
        rfl
      · intro _
        have hsub : (S : Set (F × F)) ⊆ {p₀} := fun p hp ↦ by
          rw [Set.mem_singleton_iff]
          exact hsingle p (mem_coe.mp hp)
        exact (collinear_singleton F p₀).subset hsub
    · push Not at hsingle
      rcases hsingle with ⟨p₁, hp₁, hp₁₀⟩
      have hne : p₀ ≠ p₁ := hp₁₀.symm
      constructor
      · intro hcol
        refine ⟨FiniteFieldIncidence.lineThrough p₀ p₁, fun p hp ↦ ?_⟩
        by_cases h0 : p = p₀
        · rw [h0]
          exact FiniteFieldIncidence.left_mem_lineThrough p₀ p₁
        · by_cases h1 : p = p₁
          · rw [h1]
            exact FiniteFieldIncidence.right_mem_lineThrough p₀ p₁
          · have hsub : ({p₀, p₁, p} : Set (F × F)) ⊆ (S : Set (F × F)) := by
              intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with hx0 | hx1 | hxp
              · rw [hx0]; exact mem_coe.mpr hp₀
              · rw [hx1]; exact mem_coe.mpr hp₁
              · rw [hxp]; exact mem_coe.mpr hp
            exact mem_lineThrough_of_collinear_triple hne (hcol.subset hsub)
      · rintro ⟨ℓ, hℓ⟩
        have hℓ_eq : ℓ = FiniteFieldIncidence.lineThrough p₀ p₁ :=
          FiniteFieldIncidence.eq_lineThrough_of_mem hne (hℓ p₀ hp₀) (hℓ p₁ hp₁)
        rw [collinear_iff_of_mem (mem_coe.mpr hp₀)]
        refine ⟨p₁ - p₀, fun p hp ↦ ?_⟩
        have hmem := hℓ p (mem_coe.mp hp)
        rw [hℓ_eq] at hmem
        exact exists_smul_of_mem_lineThrough hne hmem

end CollinearityBridge

section Arcs

/-- An arc in `F × F` is a finite subset containing no three distinct collinear points. -/
@[expose] def IsArc {F : Type*} [Field F] (P : Finset (F × F)) : Prop :=
  ∀ S : Finset (F × F), S ⊆ P → #S = 3 → ¬ Collinear F (S : Set (F × F))

theorem isArc_def {F : Type*} [Field F] (P : Finset (F × F)) :
    IsArc P ↔ ∀ S : Finset (F × F), S ⊆ P → #S = 3 → ¬ Collinear F (S : Set (F × F)) :=
  Iff.rfl

/-- An arc is preserved under passing to subsets. -/
theorem IsArc.subset {F : Type*} [Field F] {P Q : Finset (F × F)} (hQ : IsArc Q) (hPQ : P ⊆ Q) :
    IsArc P :=
  fun S hSP hS3 hcol ↦ hQ S (hSP.trans hPQ) hS3 hcol

/-- Equivalence between `IsArc P` and the absence of three pairwise distinct collinear points
in `P`. -/
theorem isArc_iff_forall_triple {F : Type*} [Field F] (P : Finset (F × F)) :
    IsArc P ↔
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P,
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear F ({p₁, p₂, p₃} : Set (F × F)) := by
  classical
  constructor
  · intro hP p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23 hcol
    have hsub : ({p₁, p₂, p₃} : Finset (F × F)) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : #({p₁, p₂, p₃} : Finset (F × F)) = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    exact hP {p₁, p₂, p₃} hsub hcard (by simpa using hcol)
  · intro htriple S hSP hS3 hcol
    rcases card_eq_three.mp hS3 with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
    refine htriple p₁ (hSP (by simp)) p₂ (hSP (by simp)) p₃ (hSP (by simp)) h12 h13 h23 ?_
    simpa using hcol

/-- A finite point set `P ⊆ F × F` is an arc if and only if every affine line meets `P` in at
most two points. -/
theorem isArc_iff_forall_line_card_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Finset (F × F)) :
    IsArc P ↔
      ∀ ℓ : FiniteFieldIncidence.AffineLine F,
        (P ∩ FiniteFieldIncidence.lineFinset ℓ).card ≤ 2 := by
  constructor
  · intro hP ℓ
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hSsub, hS3⟩ :=
      exists_subset_card_eq (by omega : 3 ≤ (P ∩ FiniteFieldIncidence.lineFinset ℓ).card)
    have hSP : S ⊆ P := hSsub.trans inter_subset_left
    have hSℓ : S ⊆ FiniteFieldIncidence.lineFinset ℓ := hSsub.trans inter_subset_right
    have hcol : Collinear F (S : Set (F × F)) :=
      (collinear_iff_exists_affineLine_mem S).mpr
        ⟨ℓ, fun p hp ↦ FiniteFieldIncidence.mem_lineFinset_iff.mp (hSℓ hp)⟩
    exact hP S hSP hS3 hcol
  · intro hline S hSP hS3 hcol
    rcases (collinear_iff_exists_affineLine_mem S).mp hcol with ⟨ℓ, hℓ⟩
    have hsub : S ⊆ P ∩ FiniteFieldIncidence.lineFinset ℓ :=
      fun p hp ↦ mem_inter.mpr ⟨hSP hp, FiniteFieldIncidence.mem_lineFinset_iff.mpr (hℓ p hp)⟩
    have hle := card_le_card hsub
    have := hline ℓ
    omega

/-- The family `𝒜(q)` of all arcs in `F × F`. -/
@[expose] noncomputable def arcs (F : Type*) [Field F] [Fintype F] :
    Finset (Finset (F × F)) :=
  @Finset.filter _ IsArc (Classical.decPred IsArc) Finset.univ

theorem mem_arcs_iff {F : Type*} [Field F] [Fintype F] {P : Finset (F × F)} :
    P ∈ arcs F ↔ IsArc P := by
  simp [arcs]

/-- The family `𝒜(q, k)` of all arcs in `F × F` of cardinality `k`. -/
@[expose] noncomputable def arcsCard (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Finset (Finset (F × F)) :=
  (arcs F).filter (fun P ↦ #P = k)

theorem mem_arcsCard_iff {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {P : Finset (F × F)} :
    P ∈ arcsCard F k ↔ IsArc P ∧ #P = k := by
  simp [arcsCard, mem_arcs_iff]

/-- The parabola arc `{(x, x ^ 2) | x ∈ F}` of size `|F|` (`\eqref{largearc}`). -/
@[expose] def parabolaArc (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (F × F) :=
  Finset.univ.image (fun x : F ↦ (x, x ^ 2))

theorem card_parabolaArc (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    #(parabolaArc F) = Fintype.card F := by
  rw [parabolaArc, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_univ]

/-- The parabola `{(x, x ^ 2) | x ∈ F}` is an arc over every finite field `F` (including
characteristic `2`). -/
theorem isArc_parabolaArc (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsArc (parabolaArc F) := by
  rw [isArc_iff_forall_line_card_le_two]
  intro ℓ
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSsub, hS3⟩ :=
    exists_subset_card_eq (by omega : 3 ≤ (parabolaArc F ∩ FiniteFieldIncidence.lineFinset ℓ).card)
  rcases card_eq_three.mp hS3 with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
  have hp₁ := hSsub (mem_insert_self p₁ {p₂, p₃})
  have hp₂ := hSsub (mem_insert_of_mem (mem_insert_self p₂ {p₃}))
  have hp₃ := hSsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self p₃)))
  rcases mem_image.mp (mem_inter.mp hp₁).1 with ⟨x₁, _, rfl⟩
  rcases mem_image.mp (mem_inter.mp hp₂).1 with ⟨x₂, _, rfl⟩
  rcases mem_image.mp (mem_inter.mp hp₃).1 with ⟨x₃, _, rfl⟩
  have h1 := FiniteFieldIncidence.mem_lineFinset_iff.mp (mem_inter.mp hp₁).2
  have h2 := FiniteFieldIncidence.mem_lineFinset_iff.mp (mem_inter.mp hp₂).2
  have h3 := FiniteFieldIncidence.mem_lineFinset_iff.mp (mem_inter.mp hp₃).2
  cases ℓ with
  | vertical x₀ =>
    simp only [FiniteFieldIncidence.AffineLine.mem_vertical] at h1 h2 h3
    exact h12 (Prod.ext (h1.trans h2.symm) (by rw [h1, h2]))
  | nonVertical m b =>
    simp only [FiniteFieldIncidence.AffineLine.mem_nonVertical] at h1 h2 h3
    have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (Prod.ext h (by rw [h]))
    have hx13 : x₁ ≠ x₃ := fun h ↦ h13 (Prod.ext h (by rw [h]))
    have hx23 : x₂ ≠ x₃ := fun h ↦ h23 (Prod.ext h (by rw [h]))
    have hd12 : (x₁ - x₂) * (x₁ + x₂ - m) = 0 := by linear_combination h1 - h2
    have hd13 : (x₁ - x₃) * (x₁ + x₃ - m) = 0 := by linear_combination h1 - h3
    have hs12 : x₁ + x₂ - m = 0 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hx12)
    have hs13 : x₁ + x₃ - m = 0 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hx13)
    exact hx23 (by linear_combination hs12 - hs13)

/-- Trivial exponential lower bound `2 ^ |F| ≤ #𝒜(q)` (`\eqref{arcstriv}`). -/
theorem two_pow_card_le_card_arcs (F : Type*) [Field F] [Fintype F] :
    2 ^ Fintype.card F ≤ #(arcs F) := by
  classical
  have hsub : (parabolaArc F).powerset ⊆ arcs F := fun P hP ↦
    mem_arcs_iff.mpr ((isArc_parabolaArc F).subset (mem_powerset.mp hP))
  calc 2 ^ Fintype.card F
      = 2 ^ #(parabolaArc F) := by rw [card_parabolaArc]
    _ = #(parabolaArc F).powerset := (card_powerset _).symm
    _ ≤ #(arcs F) := card_le_card hsub

/-- Binomial lower bound `(|F|).choose k ≤ #𝒜(q, k)`. -/
theorem choose_card_le_card_arcsCard (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (Fintype.card F).choose k ≤ #(arcsCard F k) := by
  classical
  have hsub : (parabolaArc F).powersetCard k ⊆ arcsCard F k := fun P hP ↦ by
    rcases mem_powersetCard.mp hP with ⟨hPsub, hPk⟩
    exact mem_arcsCard_iff.mpr ⟨(isArc_parabolaArc F).subset hPsub, hPk⟩
  calc (Fintype.card F).choose k
      = #((parabolaArc F).powersetCard k) := by rw [card_powersetCard, card_parabolaArc]
    _ ≤ #(arcsCard F k) := card_le_card hsub

end Arcs

section CollinearTriples

variable {F : Type*} [Field F]

/-- The finite set of collinear `3`-element subsets of `P ⊆ F × F`. -/
@[expose] noncomputable def collinearTriples (P : Finset (F × F)) : Finset (Finset (F × F)) :=
  @Finset.filter _ (fun S : Finset (F × F) ↦ Collinear F (S : Set (F × F)))
    (Classical.decPred _) (P.powersetCard 3)

theorem mem_collinearTriples_iff {P S : Finset (F × F)} :
    S ∈ collinearTriples P ↔ S ⊆ P ∧ #S = 3 ∧ Collinear F (S : Set (F × F)) := by
  simp [collinearTriples, mem_powersetCard, and_assoc]

/-- The number `T(P)` of collinear triples in `P ⊆ F × F`. -/
@[expose] noncomputable def collinearTripleCount (P : Finset (F × F)) : ℕ :=
  #(collinearTriples P)

theorem collinearTripleCount_def (P : Finset (F × F)) :
    collinearTripleCount P = #(collinearTriples P) := rfl

/-- `T(P) = 0` if and only if `P` is an arc. -/
theorem collinearTripleCount_eq_zero_iff_isArc (P : Finset (F × F)) :
    collinearTripleCount P = 0 ↔ IsArc P := by
  rw [collinearTripleCount_def, card_eq_zero, eq_empty_iff_forall_notMem, isArc_def]
  simp only [mem_collinearTriples_iff, not_and]

/-- `T(P)` is monotone with respect to subset inclusion. -/
theorem collinearTripleCount_mono {P Q : Finset (F × F)} (hPQ : P ⊆ Q) :
    collinearTripleCount P ≤ collinearTripleCount Q := by
  rw [collinearTripleCount_def, collinearTripleCount_def]
  refine card_le_card fun S hS ↦ ?_
  rcases mem_collinearTriples_iff.mp hS with ⟨hSP, hS3, hcol⟩
  exact mem_collinearTriples_iff.mpr ⟨hSP.trans hPQ, hS3, hcol⟩

/-- Every collinear triple in `P` lies on a unique affine line, yielding
`T(P) = ∑ ℓ, #(P ∩ lineFinset ℓ).choose 3`. -/
theorem collinearTripleCount_eq_sum_lines [Fintype F] [DecidableEq F] (P : Finset (F × F)) :
    collinearTripleCount P =
      ∑ ℓ : FiniteFieldIncidence.AffineLine F,
        (P ∩ FiniteFieldIncidence.lineFinset ℓ).card.choose 3 := by
  have hpart :
      collinearTriples P =
        (Finset.univ : Finset (FiniteFieldIncidence.AffineLine F)).biUnion
          (fun ℓ ↦ (P ∩ FiniteFieldIncidence.lineFinset ℓ).powersetCard 3) := by
    ext S
    rw [mem_collinearTriples_iff, mem_biUnion]
    constructor
    · rintro ⟨hSP, hS3, hcol⟩
      rcases (collinear_iff_exists_affineLine_mem S).mp hcol with ⟨ℓ, hℓ⟩
      refine ⟨ℓ, mem_univ ℓ, mem_powersetCard.mpr ⟨fun p hp ↦ ?_, hS3⟩⟩
      exact mem_inter.mpr ⟨hSP hp, FiniteFieldIncidence.mem_lineFinset_iff.mpr (hℓ p hp)⟩
    · rintro ⟨ℓ, _, hS⟩
      rcases mem_powersetCard.mp hS with ⟨hsub, hS3⟩
      refine ⟨hsub.trans inter_subset_left, hS3, (collinear_iff_exists_affineLine_mem S).mpr ?_⟩
      exact ⟨ℓ, fun p hp ↦ FiniteFieldIncidence.mem_lineFinset_iff.mp (mem_inter.mp (hsub hp)).2⟩
  have hdisj :
      ((Finset.univ : Finset (FiniteFieldIncidence.AffineLine F)) :
        Set (FiniteFieldIncidence.AffineLine F)).PairwiseDisjoint
        (fun ℓ ↦ (P ∩ FiniteFieldIncidence.lineFinset ℓ).powersetCard 3) := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro S hS₁ hS₂
    rcases mem_powersetCard.mp hS₁ with ⟨h1, hS3⟩
    rcases mem_powersetCard.mp hS₂ with ⟨h2, _⟩
    rcases card_eq_three.mp hS3 with ⟨p₁, p₂, p₃, h12, _, _, rfl⟩
    have hp₁₁ := FiniteFieldIncidence.mem_lineFinset_iff.mp
      (mem_inter.mp (h1 (mem_insert_self p₁ {p₂, p₃}))).2
    have hp₂₁ := FiniteFieldIncidence.mem_lineFinset_iff.mp
      (mem_inter.mp (h1 (mem_insert_of_mem (mem_insert_self p₂ {p₃})))).2
    have hp₁₂ := FiniteFieldIncidence.mem_lineFinset_iff.mp
      (mem_inter.mp (h2 (mem_insert_self p₁ {p₂, p₃}))).2
    have hp₂₂ := FiniteFieldIncidence.mem_lineFinset_iff.mp
      (mem_inter.mp (h2 (mem_insert_of_mem (mem_insert_self p₂ {p₃})))).2
    exact hne (FiniteFieldIncidence.eq_of_mem_of_mem_of_ne h12 hp₁₁ hp₂₁ hp₁₂ hp₂₂)
  rw [collinearTripleCount_def, hpart, card_biUnion hdisj]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [card_powersetCard]

/-- Exact total count of collinear triples in `F × F`: `T(F × F) = q(q + 1) * q.choose 3`
(Section 3.1). -/
theorem card_collinearTriples_univ [Fintype F] :
    collinearTripleCount (Finset.univ : Finset (F × F)) =
      (Fintype.card F * (Fintype.card F + 1)) * (Fintype.card F).choose 3 := by
  classical
  rw [collinearTripleCount_eq_sum_lines]
  have hterm :
      ∀ ℓ : FiniteFieldIncidence.AffineLine F,
        ((Finset.univ : Finset (F × F)) ∩ FiniteFieldIncidence.lineFinset ℓ).card.choose 3 =
          (Fintype.card F).choose 3 := fun ℓ ↦ by
    rw [univ_inter, FiniteFieldIncidence.card_lineFinset]
  rw [sum_congr rfl (fun ℓ _ ↦ hterm ℓ), sum_const, card_univ,
    FiniteFieldIncidence.card_affineLine, nsmul_eq_mul, Nat.cast_id]
  ring

/-- For `|F| ≥ 2`, the total number of collinear triples satisfies `T(F × F) < |F| ^ 5`
(Section 3.1). -/
theorem collinearTripleCount_univ_lt_pow_five [Fintype F] (hq : 2 ≤ Fintype.card F) :
    collinearTripleCount (Finset.univ : Finset (F × F)) < Fintype.card F ^ 5 := by
  rw [card_collinearTriples_univ]
  set q := Fintype.card F
  rcases eq_or_lt_of_le hq with hq2 | hq3
  · rw [← hq2]
    decide
  · obtain ⟨m, hm⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
    rw [hm]
    have hchoose : (m + 3).choose 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
      have h1 : (m + 3).choose 3 * Nat.factorial 3 * Nat.factorial m = Nat.factorial (m + 3) := by
        simpa using Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ m + 3)
      have h2 : Nat.factorial (m + 3) = (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have h3 : Nat.factorial 3 = 6 := rfl
      rw [h3, h2] at h1
      have h4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) h1
      simpa using h4
    have hmul :
        ((m + 3) * (m + 3 + 1) * (m + 3).choose 3) * 6 =
          (m + 3) ^ 2 * (m ^ 3 + 7 * m ^ 2 + 14 * m + 8) := by
      calc ((m + 3) * (m + 3 + 1) * (m + 3).choose 3) * 6
          = (m + 3) * (m + 4) * ((m + 3).choose 3 * 6) := by ring
        _ = (m + 3) * (m + 4) * ((m + 3) * (m + 2) * (m + 1)) := by rw [hchoose]
        _ = (m + 3) ^ 2 * (m ^ 3 + 7 * m ^ 2 + 14 * m + 8) := by ring
    have hrhs : (m + 3) ^ 5 * 6 = (m + 3) ^ 2 * (6 * m ^ 3 + 54 * m ^ 2 + 162 * m + 162) := by
      ring
    have hpoly :
        (m + 3) ^ 2 * (m ^ 3 + 7 * m ^ 2 + 14 * m + 8) <
          (m + 3) ^ 2 * (6 * m ^ 3 + 54 * m ^ 2 + 162 * m + 162) := by
      nlinarith
    omega

private lemma mul_pred_choose_two_eq_three_mul_choose_three (m : ℕ) (hm : 1 ≤ m) :
    m * (m - 1).choose 2 = 3 * m.choose 3 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · decide
  · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
    · decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have hchoose2 : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
        have h1 : (k + 2).choose 2 * Nat.factorial 2 * Nat.factorial k = Nat.factorial (k + 2) := by
          simpa using Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ k + 2)
        have h2 : Nat.factorial (k + 2) = (k + 2) * (k + 1) * Nat.factorial k := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          ring
        have h3 : Nat.factorial 2 = 2 := rfl
        rw [h3, h2] at h1
        have h4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h1
        simpa using h4
      have hchoose3 : (k + 3).choose 3 * 6 = (k + 3) * (k + 2) * (k + 1) := by
        have h1 : (k + 3).choose 3 * Nat.factorial 3 * Nat.factorial k = Nat.factorial (k + 3) := by
          simpa using Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ k + 3)
        have h2 : Nat.factorial (k + 3) = (k + 3) * (k + 2) * (k + 1) * Nat.factorial k := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have h3 : Nat.factorial 3 = 6 := rfl
        rw [h3, h2] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h1
      rw [show k + 3 - 1 = k + 2 by omega]
      have hmul : ((k + 3) * (k + 2).choose 2) * 2 = (3 * (k + 3).choose 3) * 2 := by
        calc ((k + 3) * (k + 2).choose 2) * 2
            = (k + 3) * ((k + 2).choose 2 * 2) := by ring
          _ = (k + 3) * ((k + 2) * (k + 1)) := by rw [hchoose2]
          _ = (k + 3).choose 3 * 6 := by rw [← mul_assoc]; exact hchoose3.symm
          _ = (3 * (k + 3).choose 3) * 2 := by ring
      omega

/-- Double-counting identity `\eqref{eq:P}`:
`3 * T(P) = ∑ v ∈ P, ∑ ℓ ∈ linesThrough v, (#(P ∩ lineFinset ℓ) - 1).choose 2`. -/
theorem three_mul_collinearTripleCount_eq_sum_points [Fintype F] [DecidableEq F]
    (P : Finset (F × F)) :
    3 * collinearTripleCount P =
      ∑ v ∈ P,
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
          FiniteFieldIncidence.AffineLine.mem v ℓ),
          ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2 := by
  have hswap :
      (∑ v ∈ P,
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
          FiniteFieldIncidence.AffineLine.mem v ℓ),
          ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2) =
      ∑ ℓ : FiniteFieldIncidence.AffineLine F,
        ∑ _v ∈ P ∩ FiniteFieldIncidence.lineFinset ℓ,
          ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2 := by
    rw [sum_congr rfl (fun v _ ↦ sum_filter _ _), sum_comm]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [← sum_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_inter, FiniteFieldIncidence.mem_lineFinset_iff]
  rw [hswap, collinearTripleCount_eq_sum_lines, mul_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [sum_const, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (P ∩ FiniteFieldIncidence.lineFinset ℓ).card with h0 | hpos
  · simp [h0]
  · exact (mul_pred_choose_two_eq_three_mul_choose_three _ hpos).symm

end CollinearTriples

section CollinearityHypergraph

/-- Canonical subtype embedding `↥A ↪ F × F`. -/
@[expose] def subtypeEmb {F : Type*} (A : Finset (F × F)) : ↥A ↪ F × F :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma map_subtypeEmb_subtype {F : Type*} [DecidableEq F] (A S : Finset (F × F))
    (hSA : S ⊆ A) :
    (S.subtype (· ∈ A)).map (subtypeEmb A) = S := by
  ext x
  simp only [mem_map, subtypeEmb, Function.Embedding.coeFn_mk, mem_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hSA hx, hx⟩⟩

/-- The `3`-uniform collinearity hypergraph `ℋ` on `F × F` (Section 3.1). -/
@[expose] noncomputable def collinearHypergraph (F : Type*) [Field F] [Fintype F] :
    TauCeti.UniformHypergraph 3 (F × F) where
  edges := collinearTriples Finset.univ
  edge_card _ hS := (mem_collinearTriples_iff.mp hS).2.1

theorem edges_collinearHypergraph (F : Type*) [Field F] [Fintype F] :
    (collinearHypergraph F).edges = collinearTriples Finset.univ := rfl

/-- Strong independent sets of `collinearHypergraph F` coincide with arcs in `F × F`. -/
theorem isStrongIndep_collinearHypergraph_iff (F : Type*) [Field F] [Fintype F]
    (P : Finset (F × F)) :
    (collinearHypergraph F).IsStrongIndep P ↔ IsArc P := by
  rw [TauCeti.UniformHypergraph.isStrongIndep_iff, edges_collinearHypergraph, isArc_def]
  constructor
  · intro h S hSP hS3 hcol
    exact h S (mem_collinearTriples_iff.mpr ⟨subset_univ S, hS3, hcol⟩) hSP
  · intro h S hS hSP
    rcases mem_collinearTriples_iff.mp hS with ⟨_, hS3, hcol⟩
    exact h S hSP hS3 hcol

/-- The vertex-induced `3`-uniform collinearity hypergraph `ℋ[A]` on vertex set `↥A`
(Section 3.1). -/
@[expose] noncomputable def inducedCollinearHypergraph {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) :
    TauCeti.UniformHypergraph 3 ↥A where
  edges := (collinearTriples A).attach.image (fun ⟨S, _⟩ ↦ S.subtype (· ∈ A))
  edge_card e he := by
    rcases mem_image.mp he with ⟨⟨S, hS⟩, _, rfl⟩
    rcases mem_collinearTriples_iff.mp hS with ⟨hSA, hS3, _⟩
    rw [card_subtype]
    have hfilt : S.filter (· ∈ A) = S := filter_true_of_mem fun x hx ↦ hSA hx
    rwa [hfilt]

theorem mem_inducedCollinearHypergraph_edges_iff {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) (e : Finset ↥A) :
    e ∈ (inducedCollinearHypergraph A).edges ↔
      e.map (subtypeEmb A) ∈ collinearTriples A := by
  constructor
  · intro he
    rcases mem_image.mp he with ⟨⟨S, hS⟩, _, rfl⟩
    rwa [map_subtypeEmb_subtype A S (mem_collinearTriples_iff.mp hS).1]
  · intro he
    have hsub : (e.map (subtypeEmb A)).subtype (· ∈ A) = e := by
      ext ⟨x, hx⟩
      simp only [mem_subtype, mem_map, subtypeEmb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨y, hy⟩, hye, hxy⟩ ↦ by subst hxy; exact hye, fun hxe ↦ ⟨⟨x, hx⟩, hxe, rfl⟩⟩
    exact mem_image.mpr ⟨⟨e.map (subtypeEmb A), he⟩, mem_attach _ _, hsub⟩

/-- The hyperedge count of `inducedCollinearHypergraph A` equals `T(A)`. -/
theorem card_edges_inducedCollinearHypergraph {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) :
    #(inducedCollinearHypergraph A).edges = collinearTripleCount A := by
  rw [collinearTripleCount_def]
  refine card_bij (fun e _ ↦ e.map (subtypeEmb A))
    (fun e he ↦ (mem_inducedCollinearHypergraph_edges_iff A e).mp he)
    (fun _ _ _ _ hEq ↦ (map_injective (subtypeEmb A)) hEq)
    (fun S hS ↦ ⟨S.subtype (· ∈ A),
      (mem_inducedCollinearHypergraph_edges_iff A _).mpr
        (by rwa [map_subtypeEmb_subtype A S (mem_collinearTriples_iff.mp hS).1]),
      map_subtypeEmb_subtype A S (mem_collinearTriples_iff.mp hS).1⟩)

/-- For any `C : Finset ↥A`, the induced subhypergraph `(inducedCollinearHypergraph A).induce C`
has hyperedge count `T(C.map (subtypeEmb A))`. -/
theorem card_edges_induce_inducedCollinearHypergraph {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) (C : Finset ↥A) :
    #((inducedCollinearHypergraph A).induce C).edges =
      collinearTripleCount (C.map (subtypeEmb A)) := by
  rw [TauCeti.UniformHypergraph.edges_induce, collinearTripleCount_def]
  refine card_bij (fun e _ ↦ e.map (subtypeEmb A))
    (fun e he ↦ ?_)
    (fun _ _ _ _ hEq ↦ (map_injective (subtypeEmb A)) hEq)
    (fun S hS ↦ ?_)
  · rcases mem_filter.mp he with ⟨heA, heC⟩
    rcases mem_collinearTriples_iff.mp ((mem_inducedCollinearHypergraph_edges_iff A e).mp heA) with
      ⟨_, h3, hcol⟩
    exact mem_collinearTriples_iff.mpr ⟨map_subset_map.mpr heC, h3, hcol⟩
  · rcases mem_collinearTriples_iff.mp hS with ⟨hSC, hS3, hcol⟩
    have hSA : S ⊆ A := hSC.trans fun x hx ↦ by
      rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    refine ⟨S.subtype (· ∈ A), mem_filter.mpr ⟨?_, ?_⟩, map_subtypeEmb_subtype A S hSA⟩
    · rw [mem_inducedCollinearHypergraph_edges_iff, map_subtypeEmb_subtype A S hSA]
      exact mem_collinearTriples_iff.mpr ⟨hSA, hS3, hcol⟩
    · intro ⟨x, hxA⟩ hx
      rcases mem_map.mp (hSC (mem_subtype.mp hx)) with ⟨⟨y, hyA⟩, hyC, hxy⟩
      have : (⟨x, hxA⟩ : ↥A) = ⟨y, hyA⟩ := Subtype.ext hxy.symm
      rwa [this]

/-- Strong independent sets in `inducedCollinearHypergraph A` correspond to arcs contained
in `A`. -/
theorem isStrongIndep_inducedCollinearHypergraph_iff {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) (P : Finset ↥A) :
    (inducedCollinearHypergraph A).IsStrongIndep P ↔ IsArc (P.map (subtypeEmb A)) := by
  rw [TauCeti.UniformHypergraph.isStrongIndep_iff, isArc_def]
  constructor
  · intro h S hSP hS3 hcol
    have hSA : S ⊆ A := hSP.trans fun x hx ↦ by
      rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    refine h (S.subtype (· ∈ A)) ?_ ?_
    · rw [mem_inducedCollinearHypergraph_edges_iff, map_subtypeEmb_subtype A S hSA]
      exact mem_collinearTriples_iff.mpr ⟨hSA, hS3, hcol⟩
    · intro ⟨x, hxA⟩ hx
      rcases mem_map.mp (hSP (mem_subtype.mp hx)) with ⟨⟨y, hyA⟩, hyP, hxy⟩
      have : (⟨x, hxA⟩ : ↥A) = ⟨y, hyA⟩ := Subtype.ext hxy.symm
      rwa [this]
  · intro h e he heP
    rcases mem_collinearTriples_iff.mp ((mem_inducedCollinearHypergraph_edges_iff A e).mp he) with
      ⟨_, h3, hcol⟩
    exact h (e.map (subtypeEmb A)) (map_subset_map.mpr heP) h3 hcol

/-- An arc `P ⊆ A` induces a strong independent set `P.subtype (· ∈ A)` in
`inducedCollinearHypergraph A`. -/
theorem isStrongIndep_subtype_of_isArc {F : Type*} [Field F] [DecidableEq F]
    {A P : Finset (F × F)} (hP : IsArc P) (hPA : P ⊆ A) :
    (inducedCollinearHypergraph A).IsStrongIndep (P.subtype (· ∈ A)) := by
  rw [isStrongIndep_inducedCollinearHypergraph_iff, map_subtypeEmb_subtype A P hPA]
  exact hP

/-- Average vertex degree formula `\eqref{ddefn}`: `d(ℋ[A]) = 3 * T(A) / #A`. -/
theorem avgDegree_inducedCollinearHypergraph {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) :
    (inducedCollinearHypergraph A).avgDegree =
      (3 * (collinearTripleCount A : ℝ)) / (#A : ℝ) := by
  rw [TauCeti.UniformHypergraph.avgDegree_def, card_edges_inducedCollinearHypergraph,
    Fintype.card_coe]
  norm_num

private lemma codegree_two_inducedCollinearHypergraph_le {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) {T : Finset ↥A} (hT : #T = 2) :
    ∃ ℓ : FiniteFieldIncidence.AffineLine F,
      (inducedCollinearHypergraph A).codegree T ≤
        (A.filter (fun p ↦ FiniteFieldIncidence.AffineLine.mem p ℓ)).card - 2 := by
  rcases card_eq_two.mp hT with ⟨u, v, huv, rfl⟩
  have hpuv : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
  let ℓ := FiniteFieldIncidence.lineThrough u.1 v.1
  refine ⟨ℓ, ?_⟩
  rw [TauCeti.UniformHypergraph.codegree_def]
  have hsub_card :
      ((inducedCollinearHypergraph A).edges.filter ({u, v} ⊆ ·)).card ≤
        ((A.filter (fun p ↦ FiniteFieldIncidence.AffineLine.mem p ℓ)) \ {u.1, v.1}).card := by
    refine card_le_card_of_injOn
      (fun e ↦ ((e \ {u, v}).image Subtype.val).sum id)
      ?_ ?_
    · intro e he
      dsimp only
      rcases mem_filter.mp he with ⟨heA, huv_e⟩
      have he3 : #e = 3 := (inducedCollinearHypergraph A).edge_card e heA
      have hdiff_card : #(e \ {u, v}) = 1 := by
        rw [card_sdiff_of_subset huv_e, he3, card_pair huv]
      rcases card_eq_one.mp hdiff_card with ⟨w, hw⟩
      have hw_img : ((e \ {u, v}).image Subtype.val).sum id = w.1 := by
        rw [hw, image_singleton, sum_singleton, id_eq]
      rw [hw_img]
      have hw_sdiff : w ∈ e \ {u, v} := hw ▸ mem_singleton_self w
      rcases mem_sdiff.mp hw_sdiff with ⟨hwe, hw_not⟩
      have hw_ne : w.1 ≠ u.1 ∧ w.1 ≠ v.1 := by
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact ⟨Subtype.coe_ne_coe.mpr hw_not.1, Subtype.coe_ne_coe.mpr hw_not.2⟩
      rcases mem_collinearTriples_iff.mp ((mem_inducedCollinearHypergraph_edges_iff A e).mp heA)
        with ⟨_, _, hcol⟩
      rcases (collinear_iff_exists_affineLine_mem (e.map (subtypeEmb A))).mp hcol with ⟨ℓ', hℓ'⟩
      have hu_mem : FiniteFieldIncidence.AffineLine.mem u.1 ℓ' :=
        hℓ' u.1 (mem_map.mpr ⟨u, huv_e (by simp), rfl⟩)
      have hv_mem : FiniteFieldIncidence.AffineLine.mem v.1 ℓ' :=
        hℓ' v.1 (mem_map.mpr ⟨v, huv_e (by simp), rfl⟩)
      have hℓ'_eq : ℓ' = ℓ :=
        FiniteFieldIncidence.eq_lineThrough_of_mem hpuv hu_mem hv_mem
      have hw_mem : FiniteFieldIncidence.AffineLine.mem w.1 ℓ :=
        hℓ'_eq ▸ hℓ' w.1 (mem_map.mpr ⟨w, hwe, rfl⟩)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨w.2, hw_mem⟩, by simp [hw_ne.1, hw_ne.2]⟩
    · intro e₁ he₁ e₂ he₂ hEq
      dsimp only at hEq
      rcases mem_filter.mp he₁ with ⟨he₁A, huv_e₁⟩
      rcases mem_filter.mp he₂ with ⟨he₂A, huv_e₂⟩
      rcases card_eq_one.mp (by rw [card_sdiff_of_subset huv_e₁,
        (inducedCollinearHypergraph A).edge_card e₁ he₁A, card_pair huv]) with ⟨w₁, hw₁⟩
      rcases card_eq_one.mp (by rw [card_sdiff_of_subset huv_e₂,
        (inducedCollinearHypergraph A).edge_card e₂ he₂A, card_pair huv]) with ⟨w₂, hw₂⟩
      have h1 : ((e₁ \ {u, v}).image Subtype.val).sum id = w₁.1 := by
        rw [hw₁, image_singleton, sum_singleton, id_eq]
      have h2 : ((e₂ \ {u, v}).image Subtype.val).sum id = w₂.1 := by
        rw [hw₂, image_singleton, sum_singleton, id_eq]
      rw [h1, h2] at hEq
      have hw₁₂ : w₁ = w₂ := Subtype.ext hEq
      have he₁_eq : e₁ = {w₁} ∪ {u, v} := by
        rw [← hw₁, sdiff_union_of_subset huv_e₁]
      have he₂_eq : e₂ = {w₂} ∪ {u, v} := by
        rw [← hw₂, sdiff_union_of_subset huv_e₂]
      rw [he₁_eq, he₂_eq, hw₁₂]
  have hpair_sub :
      ({u.1, v.1} : Finset (F × F)) ⊆
        A.filter (fun p ↦ FiniteFieldIncidence.AffineLine.mem p ℓ) := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_filter.mpr ⟨u.2, FiniteFieldIncidence.left_mem_lineThrough u.1 v.1⟩
    · exact mem_filter.mpr ⟨v.2, FiniteFieldIncidence.right_mem_lineThrough u.1 v.1⟩
  rw [card_sdiff_of_subset hpair_sub, card_pair hpuv] at hsub_card
  exact hsub_card

/-- First codegree bound `\eqref{Delta21}`: `Δ₂(ℋ[A]) ≤ |F| - 2`. -/
theorem maxCodegree_two_inducedCollinearHypergraph_le_sub_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (A : Finset (F × F)) :
    (inducedCollinearHypergraph A).maxCodegree 2 ≤ Fintype.card F - 2 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine Finset.sup_le fun T hT ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := codegree_two_inducedCollinearHypergraph_le A (mem_powersetCard.mp hT).2
  have hsub :
      A.filter (fun p ↦ FiniteFieldIncidence.AffineLine.mem p ℓ) ⊆
        FiniteFieldIncidence.lineFinset ℓ := fun p hp ↦
    FiniteFieldIncidence.mem_lineFinset_iff.mpr (mem_filter.mp hp).2
  have hle :
      (A.filter (fun p ↦ FiniteFieldIncidence.AffineLine.mem p ℓ)).card ≤ Fintype.card F :=
    (card_le_card hsub).trans_eq (FiniteFieldIncidence.card_lineFinset ℓ)
  omega

/-- Second codegree bound `\eqref{Delta22}`: `Δ₂(ℋ[A]) ≤ 2 * T(A) ^ (1 / 3)`. -/
theorem maxCodegree_two_inducedCollinearHypergraph_le_two_rpow {F : Type*} [Field F]
    [DecidableEq F] (A : Finset (F × F)) :
    ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) ≤
      2 * (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
  have hrhs_nn : 0 ≤ 2 * (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  by_cases hemp : ((Finset.univ : Finset ↥A).powersetCard 2) = ∅
  · rw [hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact hrhs_nn
  · have hne : ((Finset.univ : Finset ↥A).powersetCard 2).Nonempty :=
      nonempty_iff_ne_empty.mpr hemp
    obtain ⟨T₀, hT₀, hmax⟩ := exists_mem_eq_sup _ hne (inducedCollinearHypergraph A).codegree
    rw [hmax]
    obtain ⟨ℓ, hℓ⟩ := codegree_two_inducedCollinearHypergraph_le A (mem_powersetCard.mp hT₀).2
    set M : ℕ := (A.filter (fun p ↦ FiniteFieldIncidence.AffineLine.mem p ℓ)).card
    have hM_choose : M.choose 3 ≤ collinearTripleCount A := by
      rw [collinearTripleCount_def, ← card_powersetCard]
      refine card_le_card fun S hS ↦ ?_
      rcases mem_powersetCard.mp hS with ⟨hsub, hS3⟩
      refine mem_collinearTriples_iff.mpr ⟨fun p hp ↦ (mem_filter.mp (hsub hp)).1, hS3, ?_⟩
      exact (collinear_iff_exists_affineLine_mem S).mpr
        ⟨ℓ, fun p hp ↦ (mem_filter.mp (hsub hp)).2⟩
    rcases le_or_gt M 2 with hM2 | hM3
    · have h0 : (inducedCollinearHypergraph A).codegree T₀ = 0 := by omega
      rw [h0, Nat.cast_zero]
      exact hrhs_nn
    · obtain ⟨k, hk⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
      have hchoose3 : M.choose 3 * 6 = M * (M - 1) * (M - 2) := by
        rw [hk]
        have h1 : (k + 3).choose 3 * Nat.factorial 3 * Nat.factorial k = Nat.factorial (k + 3) := by
          simpa using Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ k + 3)
        have h2 : Nat.factorial (k + 3) = (k + 3) * (k + 2) * (k + 1) * Nat.factorial k := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have h3 : Nat.factorial 3 = 6 := rfl
        rw [h3, h2] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h1
      have hcube_nat : (M - 2) ^ 3 ≤ 6 * collinearTripleCount A := by
        have h1 : (M - 2) ^ 3 ≤ M * (M - 1) * (M - 2) := by
          rw [hk, show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
          nlinarith
        omega
      have hcube_real : ((M - 2 : ℕ) : ℝ) ^ (3 : ℕ) ≤ 8 * (collinearTripleCount A : ℝ) := by
        have hc : (((M - 2) ^ 3 : ℕ) : ℝ) ≤ ((6 * collinearTripleCount A : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcube_nat
        push_cast at hc
        linarith [show (0 : ℝ) ≤ (collinearTripleCount A : ℝ) from Nat.cast_nonneg _]
      have hrpow_le :
          (((M - 2 : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤
            (8 * (collinearTripleCount A : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hcube_real (by positivity)
      have hlhs : (((M - 2 : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = ((M - 2 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      have hrhs :
          (8 * (collinearTripleCount A : ℝ)) ^ ((1 : ℝ) / 3) =
            2 * (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
        have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h8]
      have hcodeg_real : ((inducedCollinearHypergraph A).codegree T₀ : ℝ) ≤ ((M - 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hℓ
      exact hcodeg_real.trans (by linarith [hrpow_le, hlhs, hrhs])

end CollinearityHypergraph

end Papers.arxiv_2209_03064
