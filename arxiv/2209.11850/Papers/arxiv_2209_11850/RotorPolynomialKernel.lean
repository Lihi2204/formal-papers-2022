module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.RotorGriffiths

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Polynomial Inner-Product Kernel Preservation of the Rotor Cone

Iterating the single-site spherical Isserlis–Wick contraction (`RotorGriffiths.lean`) over
sites $r = 1, \dots, N$, we prove that integrating any $g \in \mathcal{E}$ against a
product of site inner-product powers $\prod_{r=1}^N \langle \sigma_r, \sigma'_r\rangle^{p_r}$
yields a function in $\mathcal{E}$ (Ira Herbst, *Griffiths inequalities for non-interacting
rotors*, `arXiv:2209.11850v1`, Section 2, lines 466–475).

## Main declarations

- `integral_prod_inner_mul_mem_rotorCone`: polynomial kernel preservation of $\mathcal{E}$
  (Section 2, lines 466–475).

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2, lines 466–475):
  - Polynomial kernel preservation $J \in \mathcal{E}$: `integral_prod_inner_mul_mem_rotorCone`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2209_11850

/-! ### 1. Polynomial Inner-Product Kernel Preservation of $\mathcal{E}$ -/

private abbrev SiteWickIndex {N : ℕ} (R : Finset (Fin N)) (p : Fin N → ℕ) (q : R → ℕ) : Type :=
  (Σ k : Fin N, Fin (p k)) ⊕ (Σ j : R, Fin (q j))

private def siteWickVecs (d N : ℕ) (R : Finset (Fin N)) (p : Fin N → ℕ) (q : R → ℕ)
    (σ : RotorConfig (d + 1) N) (ξ : R → RotorSphere (d + 1)) :
    SiteWickIndex R p q → EuclideanSpace ℝ (Fin (d + 1))
  | Sum.inl ⟨k, _⟩ => (σ k : EuclideanSpace ℝ (Fin (d + 1)))
  | Sum.inr ⟨j, _⟩ => (ξ j : EuclideanSpace ℝ (Fin (d + 1)))

private def wickBlockEdge {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    (B : Finset (SiteWickIndex R p q)) (k₁ k₂ : Fin N) : ℕ := by
  classical
  exact if k₁ < k₂ ∧ ∃ u ∈ B, ∃ v ∈ B,
    (∃ a, u = Sum.inl ⟨k₁, a⟩) ∧ (∃ b, v = Sum.inl ⟨k₂, b⟩) then 1 else 0

private def wickBlockCross {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    (B : Finset (SiteWickIndex R p q)) (k : Fin N) (j : Fin N) : ℕ := by
  classical
  exact if ∃ (hj : j ∈ R) (u : SiteWickIndex R p q) (_ : u ∈ B) (v : SiteWickIndex R p q)
      (_ : v ∈ B) (a : Fin (p k)) (b : Fin (q ⟨j, hj⟩)),
      u = Sum.inl ⟨k, a⟩ ∧ v = Sum.inr ⟨⟨j, hj⟩, b⟩ then 1 else 0

private def wickBlockIntern {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    (B : Finset (SiteWickIndex R p q)) (j₁ j₂ : Fin N) : ℕ := by
  classical
  exact if j₁ < j₂ ∧ ∃ (hj₁ : j₁ ∈ R) (hj₂ : j₂ ∈ R) (u : SiteWickIndex R p q) (_ : u ∈ B)
      (v : SiteWickIndex R p q) (_ : v ∈ B)
      (a : Fin (q ⟨j₁, hj₁⟩)) (b : Fin (q ⟨j₂, hj₂⟩)),
      u = Sum.inr ⟨⟨j₁, hj₁⟩, a⟩ ∧ v = Sum.inr ⟨⟨j₂, hj₂⟩, b⟩ then 1 else 0

private lemma hinl_fst_eq {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    {k₁ k₂ : Fin N} {a₁ : Fin (p k₁)} {a₂ : Fin (p k₂)}
    (h : (Sum.inl ⟨k₁, a₁⟩ : SiteWickIndex R p q) = Sum.inl ⟨k₂, a₂⟩) : k₂ = k₁ :=
  (congrArg Sigma.fst (Sum.inl.inj h)).symm

private lemma hinr_fst_eq {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    {j₁ j₂ : R} {b₁ : Fin (q j₁)} {b₂ : Fin (q j₂)}
    (h : (Sum.inr ⟨j₁, b₁⟩ : SiteWickIndex R p q) = Sum.inr ⟨j₂, b₂⟩) : j₂ = j₁ :=
  Subtype.ext (congrArg (fun z : Σ j : R, Fin (q j) ↦ z.1.1) (Sum.inr.inj h)).symm

private lemma wickBlockEdge_pair_eq_zero {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    {x y : SiteWickIndex R p q} {k₁ k₂ : Fin N}
    (h : ∀ a b, ¬ ((x = Sum.inl ⟨k₁, a⟩ ∧ y = Sum.inl ⟨k₂, b⟩) ∨
                   (y = Sum.inl ⟨k₁, a⟩ ∧ x = Sum.inl ⟨k₂, b⟩))) :
    wickBlockEdge ({x, y} : Finset (SiteWickIndex R p q)) k₁ k₂ = 0 := by
  classical
  dsimp only [wickBlockEdge]; rw [ite_eq_right_iff]
  rintro ⟨hlt, u, hu, v, hv, ⟨a, hu_eq⟩, ⟨b, hv_eq⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · have hk := hinl_fst_eq (hu_eq.symm.trans hv_eq); omega
  · exact (h a b (Or.inl ⟨hu_eq, hv_eq⟩)).elim
  · exact (h a b (Or.inr ⟨hu_eq, hv_eq⟩)).elim
  · have hk := hinl_fst_eq (hu_eq.symm.trans hv_eq); omega

private lemma wickBlockCross_pair_eq_zero {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    {x y : SiteWickIndex R p q} {k j : Fin N}
    (h : ∀ (hj : j ∈ R) a b,
      ¬ ((x = Sum.inl ⟨k, a⟩ ∧ y = Sum.inr ⟨⟨j, hj⟩, b⟩) ∨
         (y = Sum.inl ⟨k, a⟩ ∧ x = Sum.inr ⟨⟨j, hj⟩, b⟩))) :
    wickBlockCross ({x, y} : Finset (SiteWickIndex R p q)) k j = 0 := by
  classical
  dsimp only [wickBlockCross]; rw [ite_eq_right_iff]
  rintro ⟨hj, u, hu, v, hv, a, b, hu_eq, hv_eq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact nomatch hu_eq.symm.trans hv_eq
  · exact (h hj a b (Or.inl ⟨hu_eq, hv_eq⟩)).elim
  · exact (h hj a b (Or.inr ⟨hu_eq, hv_eq⟩)).elim
  · exact nomatch hu_eq.symm.trans hv_eq

private lemma wickBlockIntern_pair_eq_zero {N : ℕ} {R : Finset (Fin N)} {p : Fin N → ℕ} {q : R → ℕ}
    {x y : SiteWickIndex R p q} {j₁ j₂ : Fin N}
    (h : ∀ (hj₁ : j₁ ∈ R) (hj₂ : j₂ ∈ R) a b,
      ¬ ((x = Sum.inr ⟨⟨j₁, hj₁⟩, a⟩ ∧ y = Sum.inr ⟨⟨j₂, hj₂⟩, b⟩) ∨
         (y = Sum.inr ⟨⟨j₁, hj₁⟩, a⟩ ∧ x = Sum.inr ⟨⟨j₂, hj₂⟩, b⟩))) :
    wickBlockIntern ({x, y} : Finset (SiteWickIndex R p q)) j₁ j₂ = 0 := by
  classical
  dsimp only [wickBlockIntern]; rw [ite_eq_right_iff]
  rintro ⟨hlt, hj₁, hj₂, u, hu, v, hv, a, b, hu_eq, hv_eq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · have hj := congrArg Subtype.val (hinr_fst_eq (hu_eq.symm.trans hv_eq))
    dsimp only at hj; omega
  · exact (h hj₁ hj₂ a b (Or.inl ⟨hu_eq, hv_eq⟩)).elim
  · exact (h hj₁ hj₂ a b (Or.inr ⟨hu_eq, hv_eq⟩)).elim
  · have hj := congrArg Subtype.val (hinr_fst_eq (hu_eq.symm.trans hv_eq))
    dsimp only at hj; omega

private lemma rotorMonomial_wickBlockEdge_pair (d N : ℕ)
    (R : Finset (Fin N)) (p : Fin N → ℕ) (q : R → ℕ)
    (x y : SiteWickIndex R p q) (σ : RotorConfig (d + 1) N) :
    rotorMonomial (wickBlockEdge ({x, y} : Finset (SiteWickIndex R p q))) σ =
      match x, y with
      | Sum.inl ⟨k₁, _⟩, Sum.inl ⟨k₂, _⟩ =>
          if k₁ = k₂ then 1
          else ⟪(σ k₁ : EuclideanSpace ℝ (Fin (d + 1))), (σ k₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫
      | _, _ => 1 := by
  classical
  have hedge_lt {u₁ u₂ : Fin N} {c₁ : Fin (p u₁)} {c₂ : Fin (p u₂)} (hlt : u₁ < u₂)
      (hxy_eq : ({x, y} : Finset (SiteWickIndex R p q)) = {Sum.inl ⟨u₁, c₁⟩, Sum.inl ⟨u₂, c₂⟩}) :
      rotorMonomial (wickBlockEdge ({x, y} : Finset (SiteWickIndex R p q))) σ =
        ⟪(σ u₁ : EuclideanSpace ℝ (Fin (d + 1))), (σ u₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    rw [hxy_eq, rotorMonomial_def, Finset.prod_eq_single (u₁, u₂)]
    · have hc : wickBlockEdge ({Sum.inl ⟨u₁, c₁⟩, Sum.inl ⟨u₂, c₂⟩} :
          Finset (SiteWickIndex R p q)) u₁ u₂ = 1 := by
        dsimp only [wickBlockEdge]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hlt, Sum.inl ⟨u₁, c₁⟩, by simp,
          Sum.inl ⟨u₂, c₂⟩, by simp, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩⟩ hnot
      rw [hc, pow_one]
    · intro e _ he
      rw [wickBlockEdge_pair_eq_zero, pow_zero]
      rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact he (Prod.ext (hinl_fst_eq h1) (hinl_fst_eq h2))
      · have hlt' := (Finset.mem_filter.mp ‹_›).2
        have h1' := hinl_fst_eq h1; have h2' := hinl_fst_eq h2; omega
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).elim
  rcases x with ⟨k₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨k₂, a₂⟩ | ⟨j₂, b₂⟩
  · dsimp only
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne]; exact hedge_lt hlt rfl
    · rw [ite_eq_left rfl, rotorMonomial_def]
      refine Finset.prod_eq_one fun e he ↦ ?_
      rw [wickBlockEdge_pair_eq_zero, pow_zero]
      have hlt := (Finset.mem_filter.mp he).2
      rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        { have h1' := hinl_fst_eq h1; have h2' := hinl_fst_eq h2; omega }
    · rw [ite_eq_right hgt.ne', real_inner_comm]; exact hedge_lt hgt (Finset.pair_comm _ _)
  all_goals
    rw [rotorMonomial_def]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    rw [wickBlockEdge_pair_eq_zero, pow_zero]
    rintro _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp at h1 h2
    · simp at h1 h2

private lemma prod_wickBlockCross_pair (d N : ℕ)
    (R : Finset (Fin N)) (p : Fin N → ℕ) (q : R → ℕ)
    (x y : SiteWickIndex R p q) (σ : RotorConfig (d + 1) N) (ξ : R → RotorSphere (d + 1)) :
    (∏ k : Fin N, ∏ j : R,
      ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
        wickBlockCross ({x, y} : Finset (SiteWickIndex R p q)) k j.1) =
      match x, y with
      | Sum.inl ⟨k, _⟩, Sum.inr ⟨j, _⟩ =>
          ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫
      | Sum.inr ⟨j, _⟩, Sum.inl ⟨k, _⟩ =>
          ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫
      | _, _ => 1 := by
  classical
  have hmixed (k₀ : Fin N) (j₀ : R) (a₀ : Fin (p k₀)) (b₀ : Fin (q j₀))
      (hxy_eq : ({x, y} : Finset (SiteWickIndex R p q)) = {Sum.inl ⟨k₀, a₀⟩, Sum.inr ⟨j₀, b₀⟩}) :
      (∏ k : Fin N, ∏ j : R,
        ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
          wickBlockCross ({x, y} : Finset (SiteWickIndex R p q)) k j.1) =
        ⟪(σ k₀ : EuclideanSpace ℝ (Fin (d + 1))), (ξ j₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    rw [hxy_eq, Finset.prod_eq_single k₀, Finset.prod_eq_single j₀]
    · have hc : wickBlockCross ({Sum.inl ⟨k₀, a₀⟩, Sum.inr ⟨j₀, b₀⟩} :
          Finset (SiteWickIndex R p q)) k₀ j₀.1 = 1 := by
        dsimp only [wickBlockCross]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨j₀.2, Sum.inl ⟨k₀, a₀⟩, by simp,
          Sum.inr ⟨j₀, b₀⟩, by simp, a₀, b₀, rfl, rfl⟩ hnot
      rw [hc, pow_one]
    · intro j _ hj
      rw [wickBlockCross_pair_eq_zero, pow_zero]
      rintro _ _ _ (⟨_, h2⟩ | ⟨_, h2⟩) <;> [exact hj (hinr_fst_eq h2); cases h2]
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    · intro k _ hk; refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [wickBlockCross_pair_eq_zero, pow_zero]
      rintro _ _ _ (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hk (hinl_fst_eq h1); cases h1]
    · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
  rcases x with ⟨k₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨k₂, a₂⟩ | ⟨j₂, b₂⟩
  · exact Finset.prod_eq_one fun k _ ↦ Finset.prod_eq_one fun j _ ↦ by
      rw [wickBlockCross_pair_eq_zero, pow_zero]; rintro _ _ _ (⟨_, h2⟩ | ⟨_, h2⟩) <;> cases h2
  · exact hmixed k₁ j₂ a₁ b₂ rfl
  · exact hmixed k₂ j₁ a₂ b₁ (Finset.pair_comm _ _)
  · exact Finset.prod_eq_one fun k _ ↦ Finset.prod_eq_one fun j _ ↦ by
      rw [wickBlockCross_pair_eq_zero, pow_zero]; rintro _ _ _ (⟨h1, _⟩ | ⟨h1, _⟩) <;> cases h1

private lemma prod_wickBlockIntern_pair (d N : ℕ)
    (R : Finset (Fin N)) (p : Fin N → ℕ) (q : R → ℕ)
    (x y : SiteWickIndex R p q) (ξ : R → RotorSphere (d + 1)) :
    (∏ e ∈ Finset.univ.filter (fun e : R × R ↦ e.1.1 < e.2.1),
      ⟪(ξ e.1 : EuclideanSpace ℝ (Fin (d + 1))), (ξ e.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
        wickBlockIntern ({x, y} : Finset (SiteWickIndex R p q)) e.1.1 e.2.1) =
      match x, y with
      | Sum.inr ⟨j₁, _⟩, Sum.inr ⟨j₂, _⟩ =>
          if j₁ = j₂ then 1
          else ⟪(ξ j₁ : EuclideanSpace ℝ (Fin (d + 1))), (ξ j₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫
      | _, _ => 1 := by
  classical
  have hintern_lt {u₁ u₂ : R} {c₁ : Fin (q u₁)} {c₂ : Fin (q u₂)} (hlt : u₁.1 < u₂.1)
      (hxy_eq : ({x, y} : Finset (SiteWickIndex R p q)) = {Sum.inr ⟨u₁, c₁⟩, Sum.inr ⟨u₂, c₂⟩}) :
      (∏ e ∈ Finset.univ.filter (fun e : R × R ↦ e.1.1 < e.2.1),
        ⟪(ξ e.1 : EuclideanSpace ℝ (Fin (d + 1))), (ξ e.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
          wickBlockIntern ({x, y} : Finset (SiteWickIndex R p q)) e.1.1 e.2.1) =
        ⟪(ξ u₁ : EuclideanSpace ℝ (Fin (d + 1))), (ξ u₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    rw [hxy_eq, Finset.prod_eq_single (u₁, u₂)]
    · have hc : wickBlockIntern ({Sum.inr ⟨u₁, c₁⟩, Sum.inr ⟨u₂, c₂⟩} :
          Finset (SiteWickIndex R p q)) u₁.1 u₂.1 = 1 := by
        dsimp only [wickBlockIntern]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hlt, u₁.2, u₂.2, Sum.inr ⟨u₁, c₁⟩, by simp,
          Sum.inr ⟨u₂, c₂⟩, by simp, c₁, c₂, rfl, rfl⟩ hnot
      rw [hc, pow_one]
    · intro e _ he
      rw [wickBlockIntern_pair_eq_zero, pow_zero]
      rintro _ _ a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact he (Prod.ext (hinr_fst_eq h1) (hinr_fst_eq h2))
      · have hlt' := (Finset.mem_filter.mp ‹_›).2
        have h1' := congrArg Subtype.val (hinr_fst_eq h1)
        have h2' := congrArg Subtype.val (hinr_fst_eq h2); dsimp only at h1' h2'; omega
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).elim
  rcases x with ⟨k₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨k₂, a₂⟩ | ⟨j₂, b₂⟩
  any_goals
    refine Finset.prod_eq_one fun e _ ↦ ?_
    rw [wickBlockIntern_pair_eq_zero, pow_zero]
    rintro _ _ _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp at h1 h2
    · simp at h1 h2
  dsimp only
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq_val | hgt
  · rw [ite_eq_right (fun h ↦ hlt.ne (congrArg Subtype.val h))]; exact hintern_lt hlt rfl
  · have hj_eq : j₁ = j₂ := Subtype.ext heq_val; subst hj_eq
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun e he ↦ ?_
    rw [wickBlockIntern_pair_eq_zero, pow_zero]
    have hlt := (Finset.mem_filter.mp he).2
    rintro _ _ a b (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      { have h1' := congrArg Subtype.val (hinr_fst_eq h1)
        have h2' := congrArg Subtype.val (hinr_fst_eq h2); dsimp only at h1' h2'; omega }
  · rw [ite_eq_right (fun h ↦ hgt.ne' (congrArg Subtype.val h)), real_inner_comm]
    exact hintern_lt hgt (Finset.pair_comm _ _)

private lemma pairBlockWeight_siteWickVecs_of_card_eq_two (d N : ℕ)
    (R : Finset (Fin N)) (p : Fin N → ℕ) (q : R → ℕ)
    {B : Finset (SiteWickIndex R p q)} (hB : B.card = 2)
    (σ : RotorConfig (d + 1) N) (ξ : R → RotorSphere (d + 1)) :
    pairBlockWeight
        (fun u v ↦ ⟪siteWickVecs d N R p q σ ξ u, siteWickVecs d N R p q σ ξ v⟫) B =
      rotorMonomial (wickBlockEdge B) σ *
        (∏ k : Fin N, ∏ j : R,
          ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
            wickBlockCross B k j.1) *
        (∏ e ∈ Finset.univ.filter (fun e : R × R ↦ e.1.1 < e.2.1),
          ⟪(ξ e.1 : EuclideanSpace ℝ (Fin (d + 1))), (ξ e.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
            wickBlockIntern B e.1.1 e.2.1) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
  rw [pairBlockWeight_pair hxy
      (real_inner_comm (siteWickVecs d N R p q σ ξ x) (siteWickVecs d N R p q σ ξ y)).symm,
    rotorMonomial_wickBlockEdge_pair, prod_wickBlockCross_pair, prod_wickBlockIntern_pair]
  rcases x with ⟨k₁, _⟩ | ⟨j₁, _⟩ <;> rcases y with ⟨k₂, _⟩ | ⟨j₂, _⟩ <;>
    simp only [siteWickVecs, mul_one, one_mul]
  · split_ifs with hk
    · subst hk; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    · rfl
  · exact real_inner_comm _ _
  · split_ifs with hj
    · subst hj; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    · rfl

private def wickKernelIntegrand (d N : ℕ) (R : Finset (Fin N))
    (m n : Fin N → Fin N → ℕ) (σ : RotorConfig (d + 1) N)
    (ξ : R → RotorSphere (d + 1)) : ℝ :=
  (∏ k : Fin N, ∏ j : R,
      ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
        m k j.1) *
    (∏ e ∈ Finset.univ.filter (fun e : R × R ↦ e.1.1 < e.2.1),
      ⟪(ξ e.1 : EuclideanSpace ℝ (Fin (d + 1))), (ξ e.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
        n e.1.1 e.2.1)

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC x trivial)

private theorem continuous_wickKernelIntegrand (d N : ℕ) (R : Finset (Fin N))
    (m n : Fin N → Fin N → ℕ) (σ : RotorConfig (d + 1) N) :
    Continuous (wickKernelIntegrand d N R m n σ) := by
  unfold wickKernelIntegrand
  fun_prop

private theorem integral_wickKernelIntegrand_mem_rotorCone (d N : ℕ) (R : Finset (Fin N)) :
    ∀ (m n : Fin N → Fin N → ℕ),
      (fun σ : RotorConfig (d + 1) N ↦
        ∫ ξ : R → RotorSphere (d + 1), wickKernelIntegrand d N R m n σ ξ
          ∂Measure.pi (fun _ : R ↦ rotorSphereMeasure (d + 1))) ∈ RotorCone (d + 1) N := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro m n
    have heq : (fun σ : RotorConfig (d + 1) N ↦
        ∫ ξ : (∅ : Finset (Fin N)) → RotorSphere (d + 1),
          wickKernelIntegrand d N ∅ m n σ ξ
          ∂Measure.pi (fun _ : (∅ : Finset (Fin N)) ↦ rotorSphereMeasure (d + 1))) = 1 := by
      ext σ
      have h1 : (fun ξ : (∅ : Finset (Fin N)) → RotorSphere (d + 1) ↦
          wickKernelIntegrand d N ∅ m n σ ξ) = fun _ ↦ 1 := by
        ext ξ; simp [wickKernelIntegrand]
      rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one, Pi.one_apply]
    rw [heq]
    exact one_mem_rotorCone (d + 1) N
  | @insert r₀ R' hr₀ ih =>
    intro m n
    let μ := rotorSphereMeasure (d + 1)
    let i₀ : ↥(insert r₀ R') := ⟨r₀, Finset.mem_insert_self r₀ R'⟩
    let e_rem : R' ≃ {j : ↥(insert r₀ R') // j ≠ i₀} :=
      { toFun := fun j ↦ ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, fun h ↦ by
          have hj_eq : j.1 = r₀ := congrArg Subtype.val h
          exact hr₀ (hj_eq ▸ j.2)⟩
        invFun := fun j ↦ ⟨j.1.1, (Finset.mem_insert.mp j.1.2).resolve_left
          fun h ↦ j.2 (Subtype.ext h)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    let recon : RotorSphere (d + 1) × (R' → RotorSphere (d + 1)) →
        ↥(insert r₀ R') → RotorSphere (d + 1) :=
      fun q ↦ (Equiv.piSplitAt i₀ (fun _ ↦ RotorSphere (d + 1))).symm
        (q.1, MeasurableEquiv.piCongrLeft (fun _ ↦ RotorSphere (d + 1)) e_rem q.2)
    have hrecon_i₀ (u : RotorSphere (d + 1)) (ξ' : R' → RotorSphere (d + 1)) :
        recon (u, ξ') i₀ = u := by
      simp [recon, Equiv.piSplitAt_symm_apply]
    have hrecon_of_mem (u : RotorSphere (d + 1)) (ξ' : R' → RotorSphere (d + 1)) (j : R') :
        recon (u, ξ') ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = ξ' j := by
      have hne : (⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert r₀ R')) ≠ i₀ := (e_rem j).2
      dsimp only [recon]
      rw [Equiv.piSplitAt_symm_apply]
      split_ifs with h
      · exact absurd h hne
      · exact congrArg ξ' (e_rem.symm_apply_apply j)
    have hrecon_cont : Continuous recon := by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = i₀
      · subst hj
        have h1 : (fun q : RotorSphere (d + 1) × (R' → RotorSphere (d + 1)) ↦ recon q i₀) =
            Prod.fst := funext fun q ↦ hrecon_i₀ q.1 q.2
        rw [h1]; exact continuous_fst
      · have hjR : j.1 ∈ R' := (Finset.mem_insert.mp j.2).resolve_left fun h ↦ hj (Subtype.ext h)
        have h1 : (fun q : RotorSphere (d + 1) × (R' → RotorSphere (d + 1)) ↦ recon q j) =
            fun q ↦ q.2 ⟨j.1, hjR⟩ := funext fun q ↦ by
          have hj_eq : j = ⟨j.1, Finset.mem_insert_of_mem hjR⟩ := Subtype.ext rfl
          conv_lhs => rw [hj_eq]
          exact hrecon_of_mem q.1 q.2 ⟨j.1, hjR⟩
        rw [h1]; exact (continuous_apply _).comp continuous_snd
    have hmp_recon : MeasurePreserving recon
        (μ.prod (Measure.pi (fun _ : R' ↦ μ)))
        (Measure.pi (fun _ : ↥(insert r₀ R') ↦ μ)) := by
      refine ⟨hrecon_cont.measurable, ?_⟩
      let split := Equiv.piSplitAt i₀ (fun _ ↦ RotorSphere (d + 1))
      let f₁ := Prod.map (id : RotorSphere (d + 1) → RotorSphere (d + 1))
        (MeasurableEquiv.piCongrLeft (fun _ ↦ RotorSphere (d + 1)) e_rem)
      have hf₁ : MeasurePreserving f₁
          (μ.prod (Measure.pi (fun _ : R' ↦ μ)))
          (μ.prod (Measure.pi (fun _ : {j : ↥(insert r₀ R') // j ≠ i₀} ↦ μ))) :=
        (MeasurePreserving.id μ).prod (measurePreserving_piCongrLeft (fun _ ↦ μ) e_rem)
      have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ ↦ μ) i₀
      have hsplit_symm_meas : Measurable split.symm := by
        rw [measurable_pi_iff]
        intro j
        by_cases hj : j = i₀
        · subst hj
          have h1 : (fun q : RotorSphere (d + 1) ×
              ({j : ↥(insert r₀ R') // j ≠ i₀} → RotorSphere (d + 1)) ↦
              split.symm q i₀) = Prod.fst :=
            funext fun q ↦ by simp [split, Equiv.piSplitAt_symm_apply]
          rw [h1]; exact measurable_fst
        · have h1 : (fun q : RotorSphere (d + 1) ×
              ({j : ↥(insert r₀ R') // j ≠ i₀} → RotorSphere (d + 1)) ↦
              split.symm q j) = fun q ↦ q.2 ⟨j, hj⟩ :=
            funext fun q ↦ by
              dsimp only [split]
              rw [Equiv.piSplitAt_symm_apply]
              split_ifs; rfl
          rw [h1]; exact (measurable_pi_apply _).comp measurable_snd
      have hcomp : recon = split.symm ∘ f₁ := rfl
      rw [hcomp, ← Measure.map_map hsplit_symm_meas hf₁.measurable, hf₁.map_eq, ← hsplit.map_eq,
        Measure.map_map hsplit_symm_meas hsplit.measurable]
      have hid : (split.symm ∘ split) = id := funext fun w ↦ split.symm_apply_apply w
      rw [hid, Measure.map_id]
    let p_vec : Fin N → ℕ := fun k ↦ m k r₀
    let q_vec : R' → ℕ := fun j ↦
      if r₀ < j.1 then n r₀ j.1 else if j.1 < r₀ then n j.1 r₀ else 0
    have hfactor : ∀ (σ : RotorConfig (d + 1) N) (u : RotorSphere (d + 1))
        (ξ' : R' → RotorSphere (d + 1)),
        wickKernelIntegrand d N (insert r₀ R') m n σ (recon (u, ξ')) =
          (∏ w : SiteWickIndex R' p_vec q_vec,
            ⟪siteWickVecs d N R' p_vec q_vec σ ξ' w,
              (u : EuclideanSpace ℝ (Fin (d + 1)))⟫) *
          wickKernelIntegrand d N R' m n σ ξ' := by
      intro σ u ξ'
      let E := EuclideanSpace ℝ (Fin (d + 1))
      have hpart1 : (∏ k : Fin N, ∏ j : ↥(insert r₀ R'),
          ⟪(σ k : E), (recon (u, ξ') j : E)⟫ ^ m k j.1) =
          (∏ k : Fin N, ⟪(σ k : E), (u : E)⟫ ^ p_vec k) *
            (∏ k : Fin N, ∏ j : ↥R', ⟪(σ k : E), (ξ' j : E)⟫ ^ m k j.1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · change ⟪(σ k : E), (recon (u, ξ') i₀ : E)⟫ ^ m k r₀ = _; rw [hrecon_i₀]
        · refine (Finset.prod_bij (fun (j : ↥R') _ ↦ ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
            (fun j _ ↦ Finset.mem_erase.mpr ⟨(e_rem j).2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(insert r₀ R') ↦ x.1) h))
            (fun j hj ↦ ⟨e_rem.symm ⟨j, (Finset.mem_erase.mp hj).1⟩,
              Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun j _ ↦ by rw [hrecon_of_mem])).symm
      let S_all : Finset (↥(insert r₀ R') × ↥(insert r₀ R')) :=
        Finset.univ.filter (fun e ↦ e.1.1 < e.2.1)
      let S_left := S_all.filter (fun e ↦ e.1 = i₀)
      let S_right := S_all.filter (fun e ↦ e.1 ≠ i₀ ∧ e.2 = i₀)
      let S_rem := S_all.filter (fun e ↦ e.1 ≠ i₀ ∧ e.2 ≠ i₀)
      have hS_split : (∏ e ∈ S_all,
          ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) =
          (∏ e ∈ S_left, ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) *
          (∏ e ∈ S_right, ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) *
          (∏ e ∈ S_rem, ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) := by
        have h1 := (Finset.prod_filter_mul_prod_filter_not S_all (fun e ↦ e.1 = i₀)
          (fun e ↦ ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1)).symm
        have h2 := (Finset.prod_filter_mul_prod_filter_not
          (S_all.filter (fun e ↦ e.1 ≠ i₀)) (fun e ↦ e.2 = i₀)
          (fun e ↦ ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1)).symm
        simp only [Finset.filter_filter] at h2; rw [h1, h2, mul_assoc]
      have hleft_eq : (∏ e ∈ S_left,
          ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) =
          ∏ j ∈ Finset.univ.filter (fun j : ↥R' ↦ r₀ < j.1), ⟪(ξ' j : E), (u : E)⟫ ^ n r₀ j.1 := by
        refine Finset.prod_bij (fun e he ↦ e_rem.symm ⟨e.2, fun h ↦ by
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
            have hlt := (Finset.mem_filter.mp he1).2; rw [he2, h] at hlt; exact lt_irrefl _ hlt⟩)
          (fun e he ↦ by
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
            have hlt := (Finset.mem_filter.mp he1).2; rw [he2] at hlt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          (fun e₁ he₁ e₂ he₂ h ↦ Prod.ext
            ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
            (Subtype.ext (congrArg (fun j : ↥R' ↦ j.1) h)))
          (fun j hj ↦ ⟨(i₀, ⟨j.1, Finset.mem_insert_of_mem j.2⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hj).2⟩, rfl⟩, Subtype.ext rfl⟩)
          (fun e he ↦ by
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
            rcases e with ⟨e₁, e₂⟩
            dsimp only at he2
            subst he2
            dsimp only
            have hne : e₂ ≠ i₀ := fun h ↦ by
              have hlt := (Finset.mem_filter.mp he1).2; rw [h] at hlt; exact lt_irrefl _ hlt
            have he2_eq : e₂ =
                ⟨(e_rem.symm ⟨e₂, hne⟩).1, Finset.mem_insert_of_mem (e_rem.symm ⟨e₂, hne⟩).2⟩ :=
              Subtype.ext rfl
            conv_lhs => rw [hrecon_i₀, he2_eq, hrecon_of_mem]
            rw [real_inner_comm])
      have hright_eq : (∏ e ∈ S_right,
          ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) =
          ∏ j ∈ Finset.univ.filter (fun j : ↥R' ↦ j.1 < r₀), ⟪(ξ' j : E), (u : E)⟫ ^ n j.1 r₀ := by
        refine Finset.prod_bij (fun e he ↦ e_rem.symm ⟨e.1, (Finset.mem_filter.mp he).2.1⟩)
          (fun e he ↦ by
            obtain ⟨he1, _, he2⟩ := Finset.mem_filter.mp he
            have hlt := (Finset.mem_filter.mp he1).2; rw [he2] at hlt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          (fun e₁ he₁ e₂ he₂ h ↦ Prod.ext (Subtype.ext (congrArg (fun j : ↥R' ↦ j.1) h))
            ((Finset.mem_filter.mp he₁).2.2.trans (Finset.mem_filter.mp he₂).2.2.symm))
          (fun j hj ↦ ⟨(⟨j.1, Finset.mem_insert_of_mem j.2⟩, i₀),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hj).2⟩, (e_rem j).2, rfl⟩, Subtype.ext rfl⟩)
          (fun e he ↦ by
            obtain ⟨_, hne, he2⟩ := Finset.mem_filter.mp he
            rcases e with ⟨e₁, e₂⟩
            dsimp only at hne he2
            subst he2
            dsimp only
            have he1_eq : e₁ =
                ⟨(e_rem.symm ⟨e₁, hne⟩).1, Finset.mem_insert_of_mem (e_rem.symm ⟨e₁, hne⟩).2⟩ :=
              Subtype.ext rfl
            conv_lhs => rw [hrecon_i₀, he1_eq, hrecon_of_mem]; rfl)
      have hrem_eq : (∏ e ∈ S_rem,
          ⟪(recon (u, ξ') e.1 : E), (recon (u, ξ') e.2 : E)⟫ ^ n e.1.1 e.2.1) =
          ∏ e ∈ Finset.univ.filter (fun e : ↥R' × ↥R' ↦ e.1.1 < e.2.1),
            ⟪(ξ' e.1 : E), (ξ' e.2 : E)⟫ ^ n e.1.1 e.2.1 := by
        refine (Finset.prod_bij
          (fun (e : ↥R' × ↥R') _ ↦
            ((⟨e.1.1, Finset.mem_insert_of_mem e.1.2⟩ : ↥(insert r₀ R')),
             (⟨e.2.1, Finset.mem_insert_of_mem e.2.2⟩ : ↥(insert r₀ R'))))
          (fun e he ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩,
              (e_rem e.1).2, (e_rem e.2).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext
            (Subtype.ext (congrArg (fun x : ↥(insert r₀ R') ↦ x.1) (Prod.mk.inj h).1))
            (Subtype.ext (congrArg (fun x : ↥(insert r₀ R') ↦ x.1) (Prod.mk.inj h).2)))
          (fun e he ↦ ⟨(e_rem.symm ⟨e.1, (Finset.mem_filter.mp he).2.1⟩,
              e_rem.symm ⟨e.2, (Finset.mem_filter.mp he).2.2⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩,
            Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩)
          (fun _ _ ↦ by rw [hrecon_of_mem, hrecon_of_mem])).symm
      have hwick_prod : (∏ w : SiteWickIndex R' p_vec q_vec,
          ⟪siteWickVecs d N R' p_vec q_vec σ ξ' w, (u : E)⟫) =
          (∏ k : Fin N, ⟪(σ k : E), (u : E)⟫ ^ p_vec k) *
            ((∏ j ∈ Finset.univ.filter (fun j : ↥R' ↦ r₀ < j.1), ⟪(ξ' j : E), (u : E)⟫ ^ n r₀ j.1) *
             (∏ j ∈ Finset.univ.filter (fun j : ↥R' ↦ j.1 < r₀),
               ⟪(ξ' j : E), (u : E)⟫ ^ n j.1 r₀)) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
        congr 1
        · exact Finset.prod_congr rfl fun k _ ↦ by simp [siteWickVecs]
        · have hdisj : Disjoint (Finset.univ.filter (fun j : ↥R' ↦ r₀ < j.1))
              (Finset.univ.filter (fun j : ↥R' ↦ j.1 < r₀)) :=
            Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
          have hunion : Finset.univ.filter (fun j : ↥R' ↦ r₀ < j.1) ∪
              Finset.univ.filter (fun j : ↥R' ↦ j.1 < r₀) = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hne : j.1 ≠ r₀ := fun h ↦ hr₀ (h ▸ j.2); omega
          conv_lhs => rw [← hunion, Finset.prod_union hdisj]
          congr 1
          · exact Finset.prod_congr rfl fun j hj ↦ by
              simp [siteWickVecs, q_vec, (Finset.mem_filter.mp hj).2]
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hlt : j.1 < r₀ := (Finset.mem_filter.mp hj).2
            have hnot : ¬ r₀ < j.1 := by omega
            simp [siteWickVecs, q_vec, hlt, hnot]
      rw [wickKernelIntegrand, wickKernelIntegrand, hpart1, hS_split, hleft_eq, hright_eq, hrem_eq,
        hwick_prod]
      ring
    let L := Fintype.card (SiteWickIndex R' p_vec q_vec)
    let C_L := sphereGaussianMomentRatio d L
    let Pairings := Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (SiteWickIndex R' p_vec q_vec)) ↦ P.IsPairing)
    have hstep_eq : (fun σ : RotorConfig (d + 1) N ↦
        ∫ ξ : ↥(insert r₀ R') → RotorSphere (d + 1),
          wickKernelIntegrand d N (insert r₀ R') m n σ ξ
          ∂Measure.pi (fun _ : ↥(insert r₀ R') ↦ μ)) =
        C_L • ∑ P ∈ Pairings,
          (rotorMonomial (∑ B ∈ P.parts, wickBlockEdge B) *
            fun σ : RotorConfig (d + 1) N ↦
              ∫ ξ' : R' → RotorSphere (d + 1),
                wickKernelIntegrand d N R'
                  (m + ∑ B ∈ P.parts, wickBlockCross B)
                  (n + ∑ B ∈ P.parts, wickBlockIntern B) σ ξ'
                ∂Measure.pi (fun _ : R' ↦ μ)) := by
      ext σ
      have hint_comp : Integrable
          (fun q : RotorSphere (d + 1) × (R' → RotorSphere (d + 1)) ↦
            wickKernelIntegrand d N (insert r₀ R') m n σ (recon q))
          (μ.prod (Measure.pi (fun _ : R' ↦ μ))) :=
        integrable_of_continuous_compact
          ((continuous_wickKernelIntegrand d N (insert r₀ R') m n σ).comp hrecon_cont)
      rw [← hmp_recon.map_eq,
        integral_map hmp_recon.measurable.aemeasurable
          (continuous_wickKernelIntegrand d N (insert r₀ R') m n σ).aestronglyMeasurable,
        integral_prod _ hint_comp, integral_integral_swap hint_comp]
      have hinner_eq : ∀ ξ' : R' → RotorSphere (d + 1),
          (∫ u : RotorSphere (d + 1),
            wickKernelIntegrand d N (insert r₀ R') m n σ (recon (u, ξ')) ∂μ) =
          C_L * ∑ P ∈ Pairings,
            (rotorMonomial (∑ B ∈ P.parts, wickBlockEdge B) σ *
              wickKernelIntegrand d N R'
                (m + ∑ B ∈ P.parts, wickBlockCross B)
                (n + ∑ B ∈ P.parts, wickBlockIntern B) σ ξ') := by
        intro ξ'
        simp_rw [hfactor σ _ ξ']
        rw [integral_mul_const,
          integral_sphere_prod_inner_eq_sum_isPairing d Finset.univ
            (siteWickVecs d N R' p_vec q_vec σ ξ'), mul_assoc]
        simp only [Finset.card_univ]
        change C_L * ((∑ P ∈ Pairings, ∏ B ∈ P.parts,
          pairBlockWeight
            (fun u v ↦ ⟪siteWickVecs d N R' p_vec q_vec σ ξ' u,
              siteWickVecs d N R' p_vec q_vec σ ξ' v⟫) B) *
          wickKernelIntegrand d N R' m n σ ξ') = _
        congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        have hP_pair := (Finset.mem_filter.mp hP).2
        have hblock_prod : (∏ B ∈ P.parts,
            pairBlockWeight
              (fun u v ↦ ⟪siteWickVecs d N R' p_vec q_vec σ ξ' u,
                siteWickVecs d N R' p_vec q_vec σ ξ' v⟫) B) =
            ∏ B ∈ P.parts,
              (rotorMonomial (wickBlockEdge B) σ *
                (∏ k : Fin N, ∏ j : ↥R',
                  ⟪(σ k : EuclideanSpace ℝ (Fin (d + 1))),
                    (ξ' j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ wickBlockCross B k j.1) *
                (∏ e ∈ Finset.univ.filter (fun e : ↥R' × ↥R' ↦ e.1.1 < e.2.1),
                  ⟪(ξ' e.1 : EuclideanSpace ℝ (Fin (d + 1))),
                    (ξ' e.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^
                    wickBlockIntern B e.1.1 e.2.1)) :=
          Finset.prod_congr rfl fun B hB ↦
            pairBlockWeight_siteWickVecs_of_card_eq_two d N R' p_vec q_vec
              ((Finpartition.isPairing_iff.mp hP_pair) B hB) σ ξ'
        rw [hblock_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have he_prod : (∏ B ∈ P.parts, rotorMonomial (wickBlockEdge B) σ) =
            rotorMonomial (∑ B ∈ P.parts, wickBlockEdge B) σ := by
          induction P.parts using Finset.induction_on with
          | empty => rw [Finset.prod_empty, Finset.sum_empty, rotorMonomial_zero]
          | @insert B s hB ihB =>
            rw [Finset.prod_insert hB, Finset.sum_insert hB, rotorMonomial_add, ihB]
        rw [he_prod]
        simp only [wickKernelIntegrand, Finset.sum_apply, Pi.add_apply,
          ← Finset.prod_pow_eq_pow_sum, pow_add, Finset.prod_mul_distrib]
        rw [Finset.prod_comm]
        conv_lhs => enter [1, 1, 2, 2, k]; rw [Finset.prod_comm]
        nth_rw 2 [Finset.prod_comm]
        ring
      simp_rw [hinner_eq, integral_const_mul,
        integral_finsetSum _ fun P _ ↦
          (integrable_of_continuous_compact
            (continuous_wickKernelIntegrand d N R' _ _ σ)).const_mul _]
      simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun P _ ↦ integral_const_mul _ _
    rw [hstep_eq]
    refine smul_mem_rotorCone (sphereGaussianMomentRatio_pos d L).le ?_
    exact sum_mem_rotorCone Pairings fun P _ ↦
      mul_mem_rotorCone (rotorMonomial_mem_rotorCone _) (ih _ _)

/-- **Preservation of $\mathcal{E}$ under polynomial inner-product kernels** (Section 2,
lines 466–475): for any $p : \mathrm{Fin}\, N \to \mathbb{N}$ and $g \in \mathcal{E}$,
$$\sigma \mapsto \int_{(\mathbb{S}^d)^N}
\left(\prod_{r=1}^N \langle \sigma_r, \sigma'_r\rangle^{p_r}\right) g(\sigma')\,
d\sigma'_1 \cdots d\sigma'_N \in \mathcal{E}.$$ -/
theorem integral_prod_inner_mul_mem_rotorCone {d N : ℕ} (p : Fin N → ℕ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N) :
    (fun σ : RotorConfig (d + 1) N ↦
      ∫ σ' : RotorConfig (d + 1) N,
        (∏ r : Fin N,
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ p r) * g σ'
        ∂rotorProductMeasure (d + 1) N) ∈ RotorCone (d + 1) N := by
  classical
  obtain ⟨ι, _, c, m, hc, hgeq⟩ := hg
  let μ := rotorSphereMeasure (d + 1)
  let e_univ : ↥(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ RotorSphere (d + 1)) e_univ)
      (Measure.pi (fun _ : ↥(Finset.univ : Finset (Fin N)) ↦ μ))
      (rotorProductMeasure (d + 1) N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) e_univ
  have heq : (fun σ : RotorConfig (d + 1) N ↦
      ∫ σ' : RotorConfig (d + 1) N,
        (∏ r : Fin N,
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ p r) * g σ'
        ∂rotorProductMeasure (d + 1) N) =
      ∑ k : ι, c k • fun σ : RotorConfig (d + 1) N ↦
        ∫ ξ : ↥(Finset.univ : Finset (Fin N)) → RotorSphere (d + 1),
          wickKernelIntegrand d N Finset.univ
            (fun r j ↦ if r = j then p r else 0) (m k) σ ξ
          ∂Measure.pi (fun _ : ↥(Finset.univ : Finset (Fin N)) ↦ μ) := by
    ext σ
    simp_rw [hgeq, Finset.mul_sum]
    have hint_k : ∀ k : ι, Integrable (fun σ' : RotorConfig (d + 1) N ↦
        (∏ r : Fin N,
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ p r) *
        (c k * rotorMonomial (m k) σ')) (rotorProductMeasure (d + 1) N) := fun k ↦ by
      refine integrable_of_continuous_rotorConfig ?_
      have hmon_c := continuous_rotorMonomial (n := d + 1) (m k)
      fun_prop
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : (fun σ' : RotorConfig (d + 1) N ↦
        (∏ r : Fin N,
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ p r) *
        (c k * rotorMonomial (m k) σ')) =
        fun σ' ↦ c k * ((∏ r : Fin N,
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ p r) * rotorMonomial (m k) σ') := by
      ext σ'; ring
    rw [hcomm, integral_const_mul]
    congr 1
    rw [← hmp.integral_comp' _]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [wickKernelIntegrand]
    congr 1
    · conv_rhs => enter [2, k]; rw [Finset.prod_coe_sort_eq_attach]
      have hattach : (∏ r : Fin N, ∏ j ∈ (Finset.univ : Finset (Fin N)).attach,
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (if r = j.1 then p r else 0)) =
          ∏ r : Fin N, ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (ξ ⟨r, Finset.mem_univ r⟩ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ p r := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Finset.prod_eq_single ⟨r, Finset.mem_univ r⟩]
        · simp
        · intro j _ hj
          have hne : r ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
      rw [hattach]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 2
    · rw [rotorMonomial_def]
      refine Finset.prod_bij
        (fun (q : Fin N × Fin N) _ ↦
          ((⟨q.1, Finset.mem_univ q.1⟩ : ↥(Finset.univ : Finset (Fin N))),
           (⟨q.2, Finset.mem_univ q.2⟩ : ↥(Finset.univ : Finset (Fin N)))))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
        (fun q₁ _ q₂ _ h ↦ Prod.ext
          (congrArg Subtype.val (Prod.mk.inj h).1) (congrArg Subtype.val (Prod.mk.inj h).2))
        (fun e he ↦ ⟨(e.1.1, e.2.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩,
          Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩)
        (fun _ _ ↦ by congr 2)
  rw [heq]
  exact sum_mem_rotorCone Finset.univ fun k _ ↦
    smul_mem_rotorCone (hc k) (integral_wickKernelIntegrand_mem_rotorCone d N Finset.univ _ _)


end Papers.arxiv_2209_11850
end
