module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_05532.Covering
public import Papers.arxiv_2203_05532.Univariate
public import Papers.arxiv_2203_05532.XYPrimary

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous


/-!
# Configuration Partition and Pairwise Relation Sets (`sg-proof.tex`, §5)

Formalizes the setup of Section 5 of `arXiv:2203.05532` on standard Lean axioms (`0` megatheorems):

* Partition of `F = F_1 ⊔ F_2`, pairwise relation sets `F2Rel`, `F1Rel`, `FSpanRel`, `FSquareRel`,
  `FLinearRel`, and the 4-way partition `F_2 = FSpan ⊔ FLinear ⊔ FDeg ⊔ FSquare`.
* Coverage lemmas `F1_F2_partition`, `F2Rel_partition`, `not_isRadical_and_no_sq_of_mem_FLinearRel`,
  `card_FSquareRel_ge_of_mem_FSquare`, `exists_third_in_span_of_mem_FSpanRel`, and
  `quadRank_eq_two_of_mem_FLinearRel`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section PartitionDefs

/-- Degree-`1` subset `F_1 = F ∩ S_1` (`sg-proof.tex:6`). -/
@[expose]
def F1 {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) :
    Finset (MvPolynomial σ K) := by
  classical
  exact F.filter (· ∈ linearForms σ K)

/-- Degree-`2` subset `F_2 = F ∩ S_2` (`sg-proof.tex:6`). -/
@[expose]
def F2 {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) :
    Finset (MvPolynomial σ K) := by
  classical
  exact F.filter (· ∈ quadForms σ K)

/-- Quadratic SG neighbors `F_2(Q)` of `Q` (`sg-proof.tex:11`): `Q' ∈ F_2 \ {Q}` with a third form
`R ∈ F \ {Q, Q'}` in `√(Q, Q')`. -/
@[expose]
def F2Rel {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : Finset (MvPolynomial σ K) := by
  classical
  exact (F2 F).filter fun Q' ↦
    Q' ≠ Q ∧ ∃ R ∈ F, R ≠ Q ∧ R ≠ Q' ∧
      R ∈ (Ideal.span ({Q, Q'} : Set (MvPolynomial σ K))).radical

/-- Linear SG neighbors `F_1(Q)` of `Q` (`sg-proof.tex:12`): `x ∈ F_1 \ {Q}` with a third form
`R ∈ F \ {Q, x}` in `√(Q, x)`. -/
@[expose]
def F1Rel {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : Finset (MvPolynomial σ K) := by
  classical
  exact (F1 F).filter fun x ↦
    x ≠ Q ∧ ∃ R ∈ F, R ≠ Q ∧ R ≠ x ∧
      R ∈ (Ideal.span ({Q, x} : Set (MvPolynomial σ K))).radical

/-- Span-case neighbors `F_span(Q)` of `Q` (`sg-proof.tex:19`): `Q' ∈ F_2(Q)` with a third form
`R ∈ F \ {Q, Q'}` in `Ideal.span {Q, Q'}`. -/
@[expose]
def FSpanRel {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : Finset (MvPolynomial σ K) := by
  classical
  exact (F2Rel F Q).filter fun Q' ↦
    ∃ R ∈ F, R ≠ Q ∧ R ≠ Q' ∧ R ∈ Ideal.span ({Q, Q'} : Set (MvPolynomial σ K))

/-- Square-case neighbors `F_square(Q)` of `Q` (`sg-proof.tex:20`): `Q' ∈ F_2(Q) \ F_span(Q)` such
that `span {Q, Q'}` contains a nonzero square `ℓ ^ 2` (`ℓ ∈ S_1`). -/
@[expose]
def FSquareRel {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : Finset (MvPolynomial σ K) := by
  classical
  exact (F2Rel F Q \ FSpanRel F Q).filter fun Q' ↦
    ∃ ℓ ∈ linearForms σ K, ℓ ≠ 0 ∧
      ℓ ^ 2 ∈ Submodule.span K ({Q, Q'} : Set (MvPolynomial σ K))

/-- Linear-ideal neighbors `F_linear(Q)` of `Q` (`sg-proof.tex:21`):
`Q' ∈ F_2(Q) \ (F_span(Q) ∪ F_square(Q))` with linearly independent `x, y ∈ S_1` such that
`Q, Q' ∈ Ideal.span {x, y}`. -/
@[expose]
def FLinearRel {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : Finset (MvPolynomial σ K) := by
  classical
  exact (F2Rel F Q \ (FSpanRel F Q ∪ FSquareRel F Q)).filter fun Q' ↦
    ∃ x y : MvPolynomial σ K, x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      LinearIndependent K ![x, y] ∧
      Q ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∧
      Q' ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K))

/-- `F_span` (`sg-proof.tex:30`): quadratics `Q ∈ F_2` with `|F_span(Q)| ≥ ε m`. -/
@[expose]
def FSpan {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (F2 F).filter fun Q ↦ ε * (F.card : ℝ) ≤ ((FSpanRel F Q).card : ℝ)

/-- `F_linear` (`sg-proof.tex:31`): quadratics `Q ∈ F_2 \ F_span` with `|F_linear(Q)| ≥ ε m`. -/
@[expose]
def FLinear {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (F2 F \ FSpan F ε).filter fun Q ↦ ε * (F.card : ℝ) ≤ ((FLinearRel F Q).card : ℝ)

/-- `F_deg` (`sg-proof.tex:32`): quadratics `Q ∈ F_2 \ (F_span ∪ F_linear)` with
`|F_1(Q)| ≥ ε m`. -/
@[expose]
def FDeg {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (F2 F \ (FSpan F ε ∪ FLinear F ε)).filter fun Q ↦
    ε * (F.card : ℝ) ≤ ((F1Rel F Q).card : ℝ)

/-- `F_square` (`sg-proof.tex:33`): remaining quadratics `F_2 \ (F_span ∪ F_linear ∪ F_deg)`. -/
@[expose]
def FSquare {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact F2 F \ (FSpan F ε ∪ FLinear F ε ∪ FDeg F ε)

/-- Every element of `F2 F` belongs to `F`. -/
theorem mem_F_of_mem_F2 {σ K : Type*} [CommRing K] {F : Finset (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} (hQ : Q ∈ F2 F) : Q ∈ F := by
  classical
  simp only [F2, Finset.mem_filter] at hQ
  exact hQ.1

/-- Every element of `FSquareRel F Q` belongs to `F`. -/
theorem mem_F_of_mem_FSquareRel {σ K : Type*} [CommRing K] {F : Finset (MvPolynomial σ K)}
    {Q R : MvPolynomial σ K} (hR : R ∈ FSquareRel F Q) : R ∈ F := by
  classical
  simp only [FSquareRel, F2Rel, F2, Finset.mem_filter, Finset.mem_sdiff] at hR
  exact hR.1.1.1.1

/-- Every element of `FLinear F ε` belongs to `F2 F`. -/
theorem mem_F2_of_mem_FLinear {σ K : Type*} [CommRing K] {F : Finset (MvPolynomial σ K)}
    {ε : ℝ} {Q : MvPolynomial σ K} (hQ : Q ∈ FLinear F ε) : Q ∈ F2 F := by
  classical
  simp only [FLinear, Finset.mem_filter, Finset.mem_sdiff] at hQ
  exact hQ.1.1

/-- Every element of `FDeg F ε` belongs to `F2 F`. -/
theorem mem_F2_of_mem_FDeg {σ K : Type*} [CommRing K] {F : Finset (MvPolynomial σ K)}
    {ε : ℝ} {Q : MvPolynomial σ K} (hQ : Q ∈ FDeg F ε) : Q ∈ F2 F := by
  classical
  simp only [FDeg, Finset.mem_filter, Finset.mem_sdiff] at hQ
  exact hQ.1.1

/-- Every element of `FSquare F ε` belongs to `F2 F`. -/
theorem mem_F2_of_mem_FSquare {σ K : Type*} [CommRing K] {F : Finset (MvPolynomial σ K)}
    {ε : ℝ} {Q : MvPolynomial σ K} (hQ : Q ∈ FSquare F ε) : Q ∈ F2 F := by
  classical
  simp only [FSquare, Finset.mem_sdiff] at hQ
  exact hQ.1

/-- An element of `F2 F` outside `FSpan`, `FLinear`, and `FDeg` belongs to `FSquare`. -/
theorem mem_FSquare_of_not_mem {σ K : Type*} [CommRing K] {F : Finset (MvPolynomial σ K)}
    {ε : ℝ} {Q : MvPolynomial σ K} (hQ : Q ∈ F2 F) (hsp : Q ∉ FSpan F ε)
    (hlin : Q ∉ FLinear F ε) (hdeg : Q ∉ FDeg F ε) : Q ∈ FSquare F ε := by
  classical
  simp only [FSquare, Finset.mem_sdiff, Finset.mem_union]
  exact ⟨hQ, by simp [hsp, hlin, hdeg]⟩

/-- Distinct elements of a `(δ, 2)`-rad-SG configuration are pairwise linearly independent. -/
theorem pairwise_linearIndependent_of_isDeltaRadSG2Config {σ K : Type*} [Field K] {δ : ℝ}
    {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {f g : MvPolynomial σ K} (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g) :
    LinearIndependent K ![f, g] := by
  have hf0 : f ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 f hf).ne_zero
  rw [linearIndependent_pair_iff_not_proportional hf0]
  intro c hc
  apply (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.1 g hg f hf hfg.symm
  rw [hc, MvPolynomial.smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))

/-- In a `(δ, 2)`-rad-SG configuration, `F_1` and `F_2` are disjoint and cover `F`. -/
theorem F1_F2_partition {σ K : Type*} [Field K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F) :
    Disjoint (F1 F) (F2 F) ∧ ∀ f, f ∈ F ↔ f ∈ F1 F ∨ f ∈ F2 F := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro f hf1 hf2
    have hfF : f ∈ F := (Finset.mem_filter.mp hf1).1
    have h1 : f ∈ linearForms σ K := (Finset.mem_filter.mp hf1).2
    have h2 : f ∈ quadForms σ K := (Finset.mem_filter.mp hf2).2
    have h0 : f = 0 := by
      have hm : f ∈ linearForms σ K ⊓ quadForms σ K := ⟨h1, h2⟩
      rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
    exact ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 f hfF).ne_zero h0
  · intro f
    simp only [F1, F2, Finset.mem_filter]
    constructor
    · intro hf
      rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 f hf with h1 | h2
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, h2⟩
    · rintro (⟨hf, -⟩ | ⟨hf, -⟩) <;> exact hf

/-- For `Q ∈ F_2`, `F_2(Q)` is partitioned into
`F_span(Q) ⊔ F_square(Q) ⊔ F_linear(Q)` (`sg-proof.tex:15-22`). -/
theorem F2Rel_partition {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {F : Finset (MvPolynomial σ K)} {Q : MvPolynomial σ K} (hQ : Q ∈ F2 F) :
    (∀ Q', Q' ∈ F2Rel F Q ↔
        Q' ∈ FSpanRel F Q ∨ Q' ∈ FSquareRel F Q ∨ Q' ∈ FLinearRel F Q) ∧
      Disjoint (FSpanRel F Q) (FSquareRel F Q) ∧
      Disjoint (FSpanRel F Q) (FLinearRel F Q) ∧
      Disjoint (FSquareRel F Q) (FLinearRel F Q) := by
  classical
  have hQ_quad : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQ).2
  have : Fintype σ := Fintype.ofFinite σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q'
    constructor
    · intro hQ'
      by_cases hsp : Q' ∈ FSpanRel F Q
      · exact Or.inl hsp
      · by_cases hsq : Q' ∈ FSquareRel F Q
        · exact Or.inr (Or.inl hsq)
        · refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQ', ?_⟩, ?_⟩))
          · simp [hsp, hsq]
          · have hQ'_F2 : Q' ∈ F2 F := (Finset.mem_filter.mp hQ').1
            have hQ'_quad : Q' ∈ quadForms σ K := (Finset.mem_filter.mp hQ'_F2).2
            obtain ⟨-, R, hRF, hRQ, hRQ', hRrad⟩ := (Finset.mem_filter.mp hQ').2
            rcases radical_structure_quadForms hQ_quad hQ'_quad with hprime | ⟨hrad, -⟩ | ⟨-, h3⟩
            · exfalso
              rw [hprime.isRadical.radical] at hRrad
              exact hsp (Finset.mem_filter.mpr ⟨hQ', R, hRF, hRQ, hRQ', hRrad⟩)
            · exfalso
              rw [hrad.radical] at hRrad
              exact hsp (Finset.mem_filter.mpr ⟨hQ', R, hRF, hRQ, hRQ', hRrad⟩)
            · rcases h3 with ⟨-, x, -, hx, -, hx0, hx2, -⟩ | ⟨-, -, -, x, -, hx, hx0, -, -, -,
              hx2⟩ |
                ⟨-, p, hp, x, y, hx, hy, hind, hp_eq, -, -⟩
              · exfalso
                exact hsq (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQ', hsp⟩, x, hx, hx0, hx2⟩)
              · exfalso
                exact hsq (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQ', hsp⟩, x, hx, hx0, hx2⟩)
              · have hle : Ideal.span ({Q, Q'} : Set (MvPolynomial σ K)) ≤ Ideal.span {x, y} :=
                  hp_eq ▸ hp.1.2
                exact ⟨x, y, hx, hy, hind,
                  hle (Ideal.subset_span (Set.mem_insert Q {Q'})),
                  hle (Ideal.subset_span (Set.mem_insert_of_mem Q (Set.mem_singleton Q')))⟩
    · intro hQ'
      simp only [FSpanRel, FSquareRel, FLinearRel, Finset.mem_filter, Finset.mem_sdiff] at hQ'
      rcases hQ' with ⟨h1, -⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨⟨h1, -⟩, -⟩ <;> exact h1
  · rw [Finset.disjoint_left]
    intro Q' h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
  · rw [Finset.disjoint_left]
    intro Q' h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_union_left _ h1)
  · rw [Finset.disjoint_left]
    intro Q' h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_union_right _ h1)

/-- Every `Q' ∈ FLinearRel F Q` satisfies `¬ (Ideal.span {Q, Q'}).IsRadical` and no nonzero square
`ℓ ^ 2` lies in `span {Q, Q'}`. -/
theorem not_isRadical_and_no_sq_of_mem_FLinearRel {σ K : Type*} [CommRing K]
    {F : Finset (MvPolynomial σ K)} {Q Q' : MvPolynomial σ K}
    (hQ' : Q' ∈ FLinearRel F Q) :
    ¬ (Ideal.span ({Q, Q'} : Set (MvPolynomial σ K))).IsRadical ∧
      ∀ ℓ ∈ linearForms σ K, ℓ ≠ 0 →
        ℓ ^ 2 ∉ Submodule.span K ({Q, Q'} : Set (MvPolynomial σ K)) := by
  classical
  have hsdiff := (Finset.mem_filter.mp hQ').1
  have hrel : Q' ∈ F2Rel F Q := (Finset.mem_sdiff.mp hsdiff).1
  have hnot_u : Q' ∉ FSpanRel F Q ∪ FSquareRel F Q := (Finset.mem_sdiff.mp hsdiff).2
  have hnot_sp : Q' ∉ FSpanRel F Q := fun h ↦ hnot_u (Finset.mem_union_left _ h)
  have hnot_sq : Q' ∉ FSquareRel F Q := fun h ↦ hnot_u (Finset.mem_union_right _ h)
  refine ⟨fun hrad ↦ ?_, fun ℓ hℓ hℓ0 hsq ↦ ?_⟩
  · obtain ⟨-, R, hRF, hRQ, hRQ', hRrad⟩ := (Finset.mem_filter.mp hrel).2
    exact hnot_sp (Finset.mem_filter.mpr ⟨hrel, R, hRF, hRQ, hRQ', hrad hRrad⟩)
  · exact hnot_sq (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrel, hnot_sp⟩, ℓ, hℓ, hℓ0, hsq⟩)

/-- Every `Q ∈ FSquare F ε` (with `ε = δ / 10` and `2 ≤ F.card`) has `|FSquareRel F Q| ≥ ε * |F|`
(`sg-proof.tex:25, 33`). -/
theorem card_FSquareRel_ge_of_mem_FSquare {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Finite σ] {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    (hm2 : 2 ≤ F.card) {Q : MvPolynomial σ K} (hQ : Q ∈ FSquare F (δ / 10)) :
    (δ / 10) * (F.card : ℝ) ≤ ((FSquareRel F Q).card : ℝ) := by
  classical
  set ε := δ / 10
  have hQF2 : Q ∈ F2 F := (Finset.mem_sdiff.mp hQ).1
  have hQF : Q ∈ F := (Finset.mem_filter.mp hQF2).1
  have hnot : Q ∉ FSpan F ε ∪ FLinear F ε ∪ FDeg F ε := (Finset.mem_sdiff.mp hQ).2
  have hnot_sp : Q ∉ FSpan F ε := fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot_lin : Q ∉ FLinear F ε :=
    fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot_deg : Q ∉ FDeg F ε := fun h ↦ hnot (Finset.mem_union_right _ h)
  have hlt_sp : ((FSpanRel F Q).card : ℝ) < ε * (F.card : ℝ) := by
    by_contra! hge
    exact hnot_sp (Finset.mem_filter.mpr ⟨hQF2, hge⟩)
  have hlt_lin : ((FLinearRel F Q).card : ℝ) < ε * (F.card : ℝ) := by
    by_contra! hge
    exact hnot_lin (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQF2, hnot_sp⟩, hge⟩)
  have hlt_deg : ((F1Rel F Q).card : ℝ) < ε * (F.card : ℝ) := by
    by_contra! hge
    exact hnot_deg (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hQF2, by simp [hnot_sp, hnot_lin]⟩, hge⟩)
  obtain ⟨S, hSF, hQS, hScard, hSrad⟩ := (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.2 Q hQF
  have hS_sub : S ⊆ F2Rel F Q ∪ F1Rel F Q := by
    intro g hg
    have hgF : g ∈ F := hSF hg
    have hgQ : g ≠ Q := fun h0 ↦ hQS (h0 ▸ hg)
    obtain ⟨h, hhF, hhQ, hhg, hhrad⟩ := hSrad g hg
    rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 g hgF with hg1 | hg2
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgF, hg1⟩, hgQ, h, hhF, hhQ, hhg, hhrad⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgF, hg2⟩, hgQ, h, hhF, hhQ, hhg, hhrad⟩)
  have hpart := F2Rel_partition hQF2
  have hcard_F2Rel : (F2Rel F Q).card =
      (FSpanRel F Q).card + (FSquareRel F Q).card + (FLinearRel F Q).card := by
    have hunion : FSpanRel F Q ∪ FSquareRel F Q ∪ FLinearRel F Q = F2Rel F Q := by
      ext Q'
      simp only [Finset.mem_union, hpart.1 Q']
      tauto
    have hdisj12 : Disjoint (FSpanRel F Q ∪ FSquareRel F Q) (FLinearRel F Q) :=
      Finset.disjoint_union_left.mpr ⟨hpart.2.2.1, hpart.2.2.2⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj12,
      Finset.card_union_of_disjoint hpart.2.1]
  have hS_le : S.card ≤ (F2Rel F Q).card + (F1Rel F Q).card :=
    (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
  have hS_le_r : (S.card : ℝ) ≤ ((FSpanRel F Q).card : ℝ) + ((FSquareRel F Q).card : ℝ) +
      ((FLinearRel F Q).card : ℝ) + ((F1Rel F Q).card : ℝ) := by
    have : S.card ≤ (FSpanRel F Q).card + (FSquareRel F Q).card + (FLinearRel F Q).card +
        (F1Rel F Q).card := by omega
    exact_mod_cast this
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hm_r : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hm2
  have h4ε : 4 * ε * (F.card : ℝ) ≤ δ * ((F.card : ℝ) - 1) := by
    dsimp only [ε]; nlinarith
  linarith

/-- For `Q' ∈ FSpanRel F Q` (`Q ∈ F_2`), the third form `R ∈ (Q, Q') ∩ F` lies in `F_2` and in
`Submodule.span K {Q, Q'}`. -/
theorem exists_third_in_span_of_mem_FSpanRel {σ K : Type*} [Field K] {δ : ℝ}
    {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {Q Q' : MvPolynomial σ K} (hQ : Q ∈ F2 F) (hQ' : Q' ∈ FSpanRel F Q) :
    ∃ R ∈ F2 F, R ≠ Q ∧ R ≠ Q' ∧ R ∈ Submodule.span K ({Q, Q'} : Set (MvPolynomial σ K)) := by
  classical
  have hQ_quad : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQ).2
  have hrel : Q' ∈ F2Rel F Q := (Finset.mem_filter.mp hQ').1
  have hQ'_quad : Q' ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hrel).1).2
  obtain ⟨R, hRF, hRQ, hRQ', hR_id⟩ := (Finset.mem_filter.mp hQ').2
  rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 R hRF with hR1 | hR2
  · exfalso
    exact not_mem_ideal_span_pair_quadForms_of_mem_linearForms hQ_quad hQ'_quad hR1
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF).ne_zero hR_id
  · exact ⟨R, Finset.mem_filter.mpr ⟨hRF, hR2⟩, hRQ, hRQ',
      (mem_ideal_span_pair_quadForms_iff_mem_span hQ_quad hQ'_quad hR2).mp hR_id⟩


/-- Helper: every `Q ∈ FLinearRel F P` (and `P` itself if `FLinearRel F P` is nonempty) has
`quadRank = 2` and `finrank (linSpace Q) ≤ 4`. -/
theorem quadRank_eq_two_of_mem_FLinearRel {σ K : Type*} [Field K] {δ : ℝ}
    {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P Q : MvPolynomial σ K} (hP : P ∈ F2 F) (hQ : Q ∈ FLinearRel F P) :
    quadRank P = 2 ∧ quadRank Q = 2 ∧
      linSpace P = linSpaceOld P ∧ linSpace Q = linSpaceOld Q ∧
      Module.Finite K (linSpace P) ∧ Module.finrank K (linSpace P) ≤ 4 := by
  classical
  have hP_quad : P ∈ quadForms σ K := (Finset.mem_filter.mp hP).2
  have hP_irr : Irreducible P :=
    (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P (Finset.mem_filter.mp hP).1
  have hQ_F2 : Q ∈ F2 F :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ).1).1).1
  have hQ_quad : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQ_F2).2
  have hQ_irr : Irreducible Q :=
    (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q (Finset.mem_filter.mp hQ_F2).1
  obtain ⟨x, y, hx, hy, -, hP_xy, hQ_xy⟩ := (Finset.mem_filter.mp hQ).2
  have hrk_le2 : ∀ {A : MvPolynomial σ K}, A ∈ quadForms σ K →
      A ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) → quadRank A ≤ 2 := by
    intro A hA hAxy
    obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hAxy
    have hcomp := congrArg (homogeneousComponent 2) hr
    have hx' : x.IsHomogeneous 1 := hx
    have hy' : y.IsHomogeneous 1 := hy
    have hA' : A.IsHomogeneous 2 := hA
    rw [map_add, hx'.homogeneousComponent_mul_right r₁ 2,
      hy'.homogeneousComponent_mul_right r₂ 2, homogeneousComponent_eq_self hA'] at hcomp
    simp only [show 1 ≤ 2 by omega, ↓reduceIte] at hcomp
    exact quadRank_le_of_repr (a := ![homogeneousComponent 1 r₁, homogeneousComponent 1 r₂])
      (b := ![x, y]) ⟨fun i ↦ by fin_cases i <;> exact homogeneousComponent_isHomogeneous 1 _,
        fun i ↦ by fin_cases i <;> assumption, by simpa [Fin.sum_univ_two] using hcomp.symm⟩
  have hrP : quadRank P = 2 := le_antisymm (hrk_le2 hP_quad hP_xy)
    (two_le_quadRank_of_irreducible hP_quad hP_irr)
  have hrQ : quadRank Q = 2 := le_antisymm (hrk_le2 hQ_quad hQ_xy)
    (two_le_quadRank_of_irreducible hQ_quad hQ_irr)
  have hLP : linSpace P = linSpaceOld P := by
    rw [linSpace_of_mem_quadForms hP_quad, hrP]; simp
  have hLQ : linSpace Q = linSpaceOld Q := by
    rw [linSpace_of_mem_quadForms hQ_quad, hrQ]; simp
  have hfinP : Module.Finite K (linSpace P) := hLP ▸ finiteDimensional_linSpaceOld hP_quad
  have hdimP : Module.finrank K (linSpace P) ≤ 4 := by
    rw [hLP]; exact (finrank_linSpaceOld_le hP_quad).trans (by omega)
  exact ⟨hrP, hrQ, hLP, hLQ, hfinP, hdimP⟩

/-- Every quadratic form `Q ∈ S_2` lies in `Algebra.adjoin K (linSpace Q)`. -/
theorem mem_adjoin_linSpace {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) : Q ∈ Algebra.adjoin K (linSpace Q : Set (MvPolynomial σ K)) := by
  rw [linSpace_of_mem_quadForms hQ]
  by_cases hrk : 5 ≤ quadRank Q
  · simp only [hrk, ↓reduceIte]
    exact Algebra.subset_adjoin (Submodule.mem_span_singleton_self Q)
  · simp only [hrk, ↓reduceIte]
    exact mem_adjoin_linSpaceOld hQ

/-- `quadDist V Q ≤ quadRank Q` for every quadratic form `Q ∈ S_2`. -/
theorem quadDist_le_quadRank {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {Q : MvPolynomial σ K} (_ : Q ∈ quadForms σ K) : quadDist V Q ≤ quadRank Q := by
  have h := quadDist_le_of_mem V Q (Subalgebra.zero_mem _) (Submodule.zero_mem _)
  rwa [sub_zero] at h

/-- If `Q ∈ S_2` satisfies `quadDist V Q = 0`, then `relLinQuot V Q = ⊥`. -/
theorem relLinQuot_of_quadDist_eq_zero {σ K : Type*} [Field K] (V : GradedPair σ K)
    {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) (hd0 : quadDist V Q = 0) :
    relLinQuot V Q = ⊥ := by
  have : Module.Finite K (relLinQuot V Q) := (finrank_relLinQuot_le_eight V Q).1
  apply Submodule.finrank_eq_zero.mp
  by_contra hne
  have hge1 : 1 ≤ Module.finrank K (relLinQuot V Q) := Nat.pos_of_ne_zero hne
  obtain ⟨s, hs1, -, hcl⟩ := (one_le_finrank_relLinQuot_iff V (Or.inr hQ)).mp hge1
  rcases isFormClose_iff.mp hcl with ⟨hlin, (⟨-, rfl⟩ | ⟨hnot, -⟩)⟩ | hq
  · omega
  · have hQ0 : Q = 0 := by
      have hm : Q ∈ linearForms σ K ⊓ quadForms σ K := ⟨hlin, hQ⟩
      rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
    exact hnot (hQ0 ▸ V.V₁.zero_mem)
  · have hds := ((isQuadClose_iff_quadDist_eq V s Q).mp hq).2
    omega

/-- Cardinality partition `|{x ∈ s | p x}| + |{x ∈ s | ¬ p x}| = |s|`. -/
theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

/-- Finite-dimensionality and dimension bound for a finite `Finset.sup` of submodules. -/
theorem fin_sup_finite_and_finrank_le {σ K α : Type*} [Field K]
    (s : Finset α) (f : α → Submodule K (MvPolynomial σ K)) (B : ℕ)
    (hf : ∀ a ∈ s, Module.Finite K (f a) ∧ Module.finrank K (f a) ≤ B) :
    Module.Finite K ↥(s.sup f) ∧ Module.finrank K ↥(s.sup f) ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.card_empty, zero_mul]
    exact ⟨inferInstance, by simp⟩
  | @insert a s ha ih =>
    have ha_prop := hf a (Finset.mem_insert_self a s)
    have ih_prop := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    have : FiniteDimensional K (f a) := ha_prop.1
    have : FiniteDimensional K ↥(s.sup f) := ih_prop.1
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨inferInstance, ?_⟩
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (f a) (s.sup f)
    have h2 : (s.card + 1) * B = B + s.card * B := by ring
    omega

end PartitionDefs

end Papers.arxiv_2203_05532

end
