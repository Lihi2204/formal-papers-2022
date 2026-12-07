module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.AnomalySystem
public import Mathlib.Analysis.Real.Sqrt

/-!
# Concrete Unitary Representations of `𝔰𝔲(N)` (`Λ²`, `Sym²`, `adj`)

Constructs the exterior-square (`Λ²(N)`), symmetric-square (`Sym²(N)`), and adjoint (`adj(N)`)
unitary representations of `𝔰𝔲(N)` and proves their complex dimensions (`N(N-1)/2`, `N(N+1)/2`,
`N² - 1`) and normalized Dynkin indices (`N - 2`, `N + 2`, `2N`) relative to `suFundTraceForm N`,
covering every representation appearing in Tables 2 and 3 and Appendix A of
`arXiv:2205.03428v3` (`SU(3)`: `1, 3, 3̄, 6, 8`; `SU(4)`: `1, 4, 6`; `SU(5)`:
`1, 5, 5̄, 10, 15, 24`).

## Main declarations

- `Papers.arxiv_2205_03428.suAntisymRep`, `Papers.arxiv_2205_03428.repDim_suAntisymRep`,
  `Papers.arxiv_2205_03428.hasDynkinIndex_suAntisymRep`: exterior-square `Λ²(N)` with
  `dim = N.choose 2` and `T = N - 2`.
- `Papers.arxiv_2205_03428.suSymRep`, `Papers.arxiv_2205_03428.repDim_suSymRep`,
  `Papers.arxiv_2205_03428.hasDynkinIndex_suSymRep`: symmetric-square `Sym²(N)` with
  `dim = (N + 1).choose 2` and `T = N + 2`.
- `Papers.arxiv_2205_03428.suAdjointRep`, `Papers.arxiv_2205_03428.repDim_suAdjointRep`,
  `Papers.arxiv_2205_03428.hasDynkinIndex_suAdjointRep`: adjoint representation `adj(N)` on
  traceless matrices with `dim = N^2 - 1` and `T = 2N`.

## Source correspondence

- `integers.tex`, Section 2 (`\label{eq:dimT}`, line 115),
  Table 2 (`\label{tab:nf2}`, lines 589–611), Table 3 (`\label{tab:nf3}`, lines 663–680),
  and Appendix A (`\label{app:A}`, lines 769–808).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_03428

open Matrix LieAlgebra.Unitary
open scoped Matrix BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Exterior-square representation `Λ²(N)` -/

private lemma sum_ite_eq_11 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (x y z w : Fin N) :
    (∑ p₁ : Fin N, ∑ p₂ : Fin N,
      (if x = p₁ then A y p₂ else 0) * (if p₁ = z then B p₂ w else 0)) =
    if x = z then ∑ p₂ : Fin N, A y p₂ * B p₂ w else 0 := by
  split_ifs with h
  · subst h
    exact Finset.sum_eq_single x (fun p₁ _ hp₁ ↦ by simp [hp₁.symm])
      (fun hx ↦ absurd (Finset.mem_univ x) hx) |>.trans (by simp)
  · refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) h
    · simp
    · simp
    · simp

private lemma sum_ite_eq_12 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (x y z w : Fin N) :
    (∑ p₁ : Fin N, ∑ p₂ : Fin N,
      (if x = p₁ then A y p₂ else 0) * (if p₂ = z then B p₁ w else 0)) =
    A y z * B x w := by
  rw [Finset.sum_eq_single x (fun p₁ _ hp₁ ↦ by simp [hp₁.symm])
    (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  rw [Finset.sum_eq_single z (fun p₂ _ hp₂ ↦ by simp [hp₂])
    (fun hz ↦ absurd (Finset.mem_univ z) hz)]
  simp

private lemma sum_ite_eq_21 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (x y z w : Fin N) :
    (∑ p₁ : Fin N, ∑ p₂ : Fin N,
      (if x = p₂ then A y p₁ else 0) * (if p₁ = z then B p₂ w else 0)) =
    A y z * B x w := by
  rw [Finset.sum_eq_single z (fun p₁ _ hp₁ ↦ by simp [hp₁])
    (fun hz ↦ absurd (Finset.mem_univ z) hz)]
  rw [Finset.sum_eq_single x (fun p₂ _ hp₂ ↦ by simp [hp₂.symm])
    (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp

private lemma sum_ite_eq_22 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (x y z w : Fin N) :
    (∑ p₁ : Fin N, ∑ p₂ : Fin N,
      (if x = p₂ then A y p₁ else 0) * (if p₂ = z then B p₁ w else 0)) =
    if x = z then ∑ p₁ : Fin N, A y p₁ * B p₁ w else 0 := by
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_eq_single x (fun p₂ _ hp₂ ↦ by simp [hp₂])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp
  · refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) h
    · simp
    · simp
    · simp

/-- Index type `{p : Fin N × Fin N // p.1 < p.2}` for the exterior square `Λ²(ℂ^N)`. -/
abbrev AntisymIdx (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

private lemma double_sum_antisymIdx {N : ℕ} (a₀ : AntisymIdx N) (g : Fin N → Fin N → ℂ)
    (hg_sym : ∀ p₁ p₂, g p₂ p₁ = g p₁ p₂) (hg_diag : ∀ p, g p p = 0) :
    2 * (∑ c : AntisymIdx N, g c.1.1 c.1.2) = ∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂ := by
  have h1 : (∑ c : AntisymIdx N, g c.1.1 c.1.2) =
      ∑ p₁ : Fin N, ∑ p₂ : Fin N, if p₁ < p₂ then g p₁ p₂ else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun c ↦ c.1)
      (fun p ↦ if h : p.1 < p.2 then ⟨p, h⟩ else a₀)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c _ ↦ by simp [c.2])
      (fun p hp ↦ by have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2; simp [hlt])
      (fun _ _ ↦ rfl)
  have h2 : (∑ c : AntisymIdx N, g c.1.1 c.1.2) =
      ∑ p₁ : Fin N, ∑ p₂ : Fin N, if p₂ < p₁ then g p₁ p₂ else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    split_ifs <;> simp [hg_sym]
  rw [two_mul]
  conv_lhs => arg 1; rw [h1]
  conv_lhs => arg 2; rw [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · simp [hlt, hlt.asymm]
  · simp [hg_diag]
  · simp [hgt, hgt.asymm]

private def antisymMatrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (AntisymIdx N) (AntisymIdx N) ℂ :=
  Matrix.of fun a b ↦
    (if a.1.1 = b.1.1 then X a.1.2 b.1.2 else 0) +
    (if a.1.2 = b.1.2 then X a.1.1 b.1.1 else 0) -
    (if a.1.1 = b.1.2 then X a.1.2 b.1.1 else 0) -
    (if a.1.2 = b.1.1 then X a.1.1 b.1.2 else 0)

private lemma antisymMatrix_mem_u {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ u (Fin N)) :
    antisymMatrix X ∈ u (AntisymIdx N) := by
  rw [mem_u_iff_entry] at hX ⊢
  intro a b
  simp only [antisymMatrix, Matrix.of_apply, star_sub, star_add]
  have h1 : star (if b.1.1 = a.1.1 then X b.1.2 a.1.2 else 0) =
      if a.1.1 = b.1.1 then -X a.1.2 b.1.2 else 0 := by
    by_cases h : a.1.1 = b.1.1
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  have h2 : star (if b.1.2 = a.1.2 then X b.1.1 a.1.1 else 0) =
      if a.1.2 = b.1.2 then -X a.1.1 b.1.1 else 0 := by
    by_cases h : a.1.2 = b.1.2
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  have h3 : star (if b.1.1 = a.1.2 then X b.1.2 a.1.1 else 0) =
      if a.1.2 = b.1.1 then -X a.1.1 b.1.2 else 0 := by
    by_cases h : a.1.2 = b.1.1
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  have h4 : star (if b.1.2 = a.1.1 then X b.1.1 a.1.2 else 0) =
      if a.1.1 = b.1.2 then -X a.1.2 b.1.1 else 0 := by
    by_cases h : a.1.1 = b.1.2
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  rw [h1, h2, h3, h4]
  split_ifs <;> ring

private lemma antisymMatrix_add {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    antisymMatrix (X + Y) = antisymMatrix X + antisymMatrix Y := by
  ext a b
  simp only [antisymMatrix, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma antisymMatrix_smul {N : ℕ} (c : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    antisymMatrix (c • X) = c • antisymMatrix X := by
  ext a b
  simp only [antisymMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma antisymMatrix_mul_commutator {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    antisymMatrix (X * Y - Y * X) =
      antisymMatrix X * antisymMatrix Y - antisymMatrix Y * antisymMatrix X := by
  ext a b
  rcases a with ⟨⟨i₁, i₂⟩, hi⟩
  rcases b with ⟨⟨j₁, j₂⟩, hj⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, antisymMatrix, Matrix.of_apply]
  have hasym : ∀ (A B : Matrix (Fin N) (Fin N) ℂ),
      (∑ c : AntisymIdx N,
        ((if i₁ = c.1.1 then A i₂ c.1.2 else 0) + (if i₂ = c.1.2 then A i₁ c.1.1 else 0) -
          (if i₁ = c.1.2 then A i₂ c.1.1 else 0) - (if i₂ = c.1.1 then A i₁ c.1.2 else 0)) *
        ((if c.1.1 = j₁ then B c.1.2 j₂ else 0) + (if c.1.2 = j₂ then B c.1.1 j₁ else 0) -
          (if c.1.1 = j₂ then B c.1.2 j₁ else 0) - (if c.1.2 = j₁ then B c.1.1 j₂ else 0))) =
      (if i₁ = j₁ then ∑ p : Fin N, A i₂ p * B p j₂ else 0) +
        (if i₂ = j₂ then ∑ p : Fin N, A i₁ p * B p j₁ else 0) -
        (if i₁ = j₂ then ∑ p : Fin N, A i₂ p * B p j₁ else 0) -
        (if i₂ = j₁ then ∑ p : Fin N, A i₁ p * B p j₂ else 0) +
        (A i₁ j₁ * B i₂ j₂ + A i₂ j₂ * B i₁ j₁ - A i₁ j₂ * B i₂ j₁ - A i₂ j₁ * B i₁ j₂) := by
    intro A B
    let g : Fin N → Fin N → ℂ := fun p₁ p₂ ↦
      ((if i₁ = p₁ then A i₂ p₂ else 0) + (if i₂ = p₂ then A i₁ p₁ else 0) -
        (if i₁ = p₂ then A i₂ p₁ else 0) - (if i₂ = p₁ then A i₁ p₂ else 0)) *
      ((if p₁ = j₁ then B p₂ j₂ else 0) + (if p₂ = j₂ then B p₁ j₁ else 0) -
        (if p₁ = j₂ then B p₂ j₁ else 0) - (if p₂ = j₁ then B p₁ j₂ else 0))
    have hg_sym : ∀ p₁ p₂, g p₂ p₁ = g p₁ p₂ := fun p₁ p₂ ↦ by simp only [g]; ring
    have hg_diag : ∀ p, g p p = 0 := fun p ↦ by simp only [g]; ring
    have hdouble : 2 * (∑ c : AntisymIdx N, g c.1.1 c.1.2) =
        ∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂ :=
      double_sum_antisymIdx ⟨(i₁, i₂), hi⟩ g hg_sym hg_diag
    have hfull : (∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂) =
        2 * ((if i₁ = j₁ then ∑ p : Fin N, A i₂ p * B p j₂ else 0) +
          (if i₂ = j₂ then ∑ p : Fin N, A i₁ p * B p j₁ else 0) -
          (if i₁ = j₂ then ∑ p : Fin N, A i₂ p * B p j₁ else 0) -
          (if i₂ = j₁ then ∑ p : Fin N, A i₁ p * B p j₂ else 0) +
          (A i₁ j₁ * B i₂ j₂ + A i₂ j₂ * B i₁ j₁ - A i₁ j₂ * B i₂ j₁ - A i₂ j₁ * B i₁ j₂)) := by
      simp only [g, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      rw [sum_ite_eq_11 A B i₁ i₂ j₁ j₂, sum_ite_eq_12 A B i₁ i₂ j₂ j₁,
        sum_ite_eq_11 A B i₁ i₂ j₂ j₁, sum_ite_eq_12 A B i₁ i₂ j₁ j₂,
        sum_ite_eq_21 A B i₂ i₁ j₁ j₂, sum_ite_eq_22 A B i₂ i₁ j₂ j₁,
        sum_ite_eq_21 A B i₂ i₁ j₂ j₁, sum_ite_eq_22 A B i₂ i₁ j₁ j₂,
        sum_ite_eq_21 A B i₁ i₂ j₁ j₂, sum_ite_eq_22 A B i₁ i₂ j₂ j₁,
        sum_ite_eq_21 A B i₁ i₂ j₂ j₁, sum_ite_eq_22 A B i₁ i₂ j₁ j₂,
        sum_ite_eq_11 A B i₂ i₁ j₁ j₂, sum_ite_eq_12 A B i₂ i₁ j₂ j₁,
        sum_ite_eq_11 A B i₂ i₁ j₂ j₁, sum_ite_eq_12 A B i₂ i₁ j₁ j₂]
      ring
    exact mul_left_cancel₀ two_ne_zero (hdouble.trans hfull)
  rw [hasym X Y, hasym Y X]
  split_ifs <;> ring

/-- Exterior-square representation `Λ²(N)` of `𝔰𝔲(N)` on `ℂ^{N(N-1)/2}`, giving `3̄` for
`SU(3)`, `6` for `SU(4)`, and `10` for `SU(5)`. -/
def suAntisymRep (N : ℕ) : UnitaryRep (su (Fin N)) (AntisymIdx N) where
  toFun X := ⟨antisymMatrix (X : Matrix (Fin N) (Fin N) ℂ),
    antisymMatrix_mem_u (su_le_u (Fin N) X.2)⟩
  map_add' X Y := Subtype.ext <| by
    simpa [AddMemClass.coe_add] using
      antisymMatrix_add (X : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)
  map_smul' r X := Subtype.ext <| by
    simpa [SetLike.val_smul, Complex.real_smul] using
      antisymMatrix_smul (r : ℂ) (X : Matrix (Fin N) (Fin N) ℂ)
  map_lie' {X Y} := Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    exact antisymMatrix_mul_commutator (X : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)

@[simp]
theorem repDim_suAntisymRep (N : ℕ) : repDim (suAntisymRep N) = N.choose 2 := by
  rw [repDim_eq]
  have hcard : Fintype.card (AntisymIdx N) = (Finset.univ.filter fun p : Fin N × Fin N ↦
      p.1 < p.2).card := Fintype.card_subtype _
  rw [hcard]
  have hbij : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card := by
    refine Finset.card_nbij (fun p ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hp ⊢
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p hp q hq heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h1 : p.1 = q.1 := by
        have := congrArg (fun s : Finset (Fin N) ↦ if h : s.Nonempty then s.min' h else p.1) heq
        simpa [Finset.insert_nonempty, Finset.min'_insert, min_eq_left hp.le,
          min_eq_left hq.le] using this
      have h2 : p.2 = q.2 := by
        have := congrArg (fun s : Finset (Fin N) ↦ if h : s.Nonempty then s.max' h else p.2) heq
        simpa [Finset.insert_nonempty, Finset.max'_insert, max_eq_right hp.le,
          max_eq_right hq.le] using this
      exact Prod.ext h1 h2
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩), rfl⟩
      · exact ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩),
          Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Normalized Dynkin index of `Λ²(N)` is `N - 2` (`1` for `SU(3)`, `2` for `SU(4)`, `3` for
`SU(5)`). -/
theorem hasDynkinIndex_suAntisymRep (N : ℕ) (hN : 2 ≤ N) :
    HasDynkinIndex (suAntisymRep N) (suFundTraceForm N) ((N : ℤ) - 2) := by
  rw [hasDynkinIndex_iff]
  intro X Y
  rw [quadTrace_apply, suFundTraceForm_apply]
  set A : Matrix (Fin N) (Fin N) ℂ := X.1
  set B : Matrix (Fin N) (Fin N) ℂ := Y.1
  have htrA : Matrix.trace A = 0 := (mem_su.mp X.2).2
  have htrB : Matrix.trace B = 0 := (mem_su.mp Y.2).2
  have htr_eq : Matrix.trace ((suAntisymRep N X : Matrix (AntisymIdx N) (AntisymIdx N) ℂ) *
      (suAntisymRep N Y : Matrix (AntisymIdx N) (AntisymIdx N) ℂ)) =
      ((N : ℂ) - 2) * Matrix.trace (A * B) := by
    have hasym_diag : ∀ (a : AntisymIdx N),
        ((suAntisymRep N X : Matrix (AntisymIdx N) (AntisymIdx N) ℂ) *
          (suAntisymRep N Y : Matrix (AntisymIdx N) (AntisymIdx N) ℂ)) a a =
        ((A * B) a.1.2 a.1.2 + (A * B) a.1.1 a.1.1) +
          (A a.1.1 a.1.1 * B a.1.2 a.1.2 + A a.1.2 a.1.2 * B a.1.1 a.1.1 -
            A a.1.1 a.1.2 * B a.1.2 a.1.1 - A a.1.2 a.1.1 * B a.1.1 a.1.2) := by
      intro a
      rcases a with ⟨⟨i₁, i₂⟩, hi⟩
      change (∑ c : AntisymIdx N,
        ((if i₁ = c.1.1 then A i₂ c.1.2 else 0) + (if i₂ = c.1.2 then A i₁ c.1.1 else 0) -
          (if i₁ = c.1.2 then A i₂ c.1.1 else 0) - (if i₂ = c.1.1 then A i₁ c.1.2 else 0)) *
        ((if c.1.1 = i₁ then B c.1.2 i₂ else 0) + (if c.1.2 = i₂ then B c.1.1 i₁ else 0) -
          (if c.1.1 = i₂ then B c.1.2 i₁ else 0) - (if c.1.2 = i₁ then B c.1.1 i₂ else 0))) = _
      let g : Fin N → Fin N → ℂ := fun p₁ p₂ ↦
        ((if i₁ = p₁ then A i₂ p₂ else 0) + (if i₂ = p₂ then A i₁ p₁ else 0) -
          (if i₁ = p₂ then A i₂ p₁ else 0) - (if i₂ = p₁ then A i₁ p₂ else 0)) *
        ((if p₁ = i₁ then B p₂ i₂ else 0) + (if p₂ = i₂ then B p₁ i₁ else 0) -
          (if p₁ = i₂ then B p₂ i₁ else 0) - (if p₂ = i₁ then B p₁ i₂ else 0))
      have hg_sym : ∀ p₁ p₂, g p₂ p₁ = g p₁ p₂ := fun p₁ p₂ ↦ by simp only [g]; ring
      have hg_diag : ∀ p, g p p = 0 := fun p ↦ by simp only [g]; ring
      have hdouble : 2 * (∑ c : AntisymIdx N, g c.1.1 c.1.2) =
          ∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂ :=
        double_sum_antisymIdx ⟨(i₁, i₂), hi⟩ g hg_sym hg_diag
      have hfull : (∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂) =
          2 * (((A * B) i₂ i₂ + (A * B) i₁ i₁) +
            (A i₁ i₁ * B i₂ i₂ + A i₂ i₂ * B i₁ i₁ - A i₁ i₂ * B i₂ i₁ - A i₂ i₁ * B i₁ i₂)) := by
        simp only [g, Matrix.mul_apply, add_mul, sub_mul, mul_add, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [sum_ite_eq_11 A B i₁ i₂ i₁ i₂, sum_ite_eq_12 A B i₁ i₂ i₂ i₁,
          sum_ite_eq_11 A B i₁ i₂ i₂ i₁, sum_ite_eq_12 A B i₁ i₂ i₁ i₂,
          sum_ite_eq_21 A B i₂ i₁ i₁ i₂, sum_ite_eq_22 A B i₂ i₁ i₂ i₁,
          sum_ite_eq_21 A B i₂ i₁ i₂ i₁, sum_ite_eq_22 A B i₂ i₁ i₁ i₂,
          sum_ite_eq_21 A B i₁ i₂ i₁ i₂, sum_ite_eq_22 A B i₁ i₂ i₂ i₁,
          sum_ite_eq_21 A B i₁ i₂ i₂ i₁, sum_ite_eq_22 A B i₁ i₂ i₁ i₂,
          sum_ite_eq_11 A B i₂ i₁ i₁ i₂, sum_ite_eq_12 A B i₂ i₁ i₂ i₁,
          sum_ite_eq_11 A B i₂ i₁ i₂ i₁, sum_ite_eq_12 A B i₂ i₁ i₁ i₂]
        simp [hi.ne, hi.ne']
        ring
      exact mul_left_cancel₀ two_ne_zero (hdouble.trans hfull)
    let k : Fin N → Fin N → ℂ := fun i₁ i₂ ↦
      ((A * B) i₂ i₂ + (A * B) i₁ i₁) +
        (A i₁ i₁ * B i₂ i₂ + A i₂ i₂ * B i₁ i₁ - A i₁ i₂ * B i₂ i₁ - A i₂ i₁ * B i₁ i₂)
    have hk_sym : ∀ i₁ i₂, k i₂ i₁ = k i₁ i₂ := fun i₁ i₂ ↦ by simp only [k]; ring
    have htr_sum : Matrix.trace ((suAntisymRep N X : Matrix (AntisymIdx N) (AntisymIdx N) ℂ) *
        (suAntisymRep N Y : Matrix (AntisymIdx N) (AntisymIdx N) ℂ)) =
        ∑ a : AntisymIdx N, k a.1.1 a.1.2 := by
      rw [Matrix.trace]
      exact Finset.sum_congr rfl fun a _ ↦ hasym_diag a
    have hdouble2 : 2 * (∑ a : AntisymIdx N, k a.1.1 a.1.2) =
        (∑ i₁ : Fin N, ∑ i₂ : Fin N, k i₁ i₂) - ∑ i : Fin N, k i i := by
      have h1 : (∑ a : AntisymIdx N, k a.1.1 a.1.2) =
          ∑ i₁ : Fin N, ∑ i₂ : Fin N, if i₁ < i₂ then k i₁ i₂ else 0 := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun c ↦ c.1)
          (fun p ↦ if h : p.1 < p.2 then ⟨p, h⟩ else ⟨⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Nat.le_trans Nat.one_lt_two.le hN)⟩,
            ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hN⟩⟩, Fin.lt_def.mpr Nat.zero_lt_one⟩)
          (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun c _ ↦ by simp [c.2])
          (fun p hp ↦ by have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2; simp [hlt])
          (fun _ _ ↦ rfl)
      have h2 : (∑ a : AntisymIdx N, k a.1.1 a.1.2) =
          ∑ i₁ : Fin N, ∑ i₂ : Fin N, if i₂ < i₁ then k i₁ i₂ else 0 := by
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        split_ifs <;> simp [hk_sym]
      have hdiag_split : (∑ i₁ : Fin N, ∑ i₂ : Fin N, k i₁ i₂) =
          (∑ i₁ : Fin N, ∑ i₂ : Fin N, ((if i₁ < i₂ then k i₁ i₂ else 0) +
            if i₂ < i₁ then k i₁ i₂ else 0)) + ∑ i : Fin N, k i i := by
        have hrow : ∀ i₁ : Fin N, (∑ i₂ : Fin N, k i₁ i₂) =
            (∑ i₂ : Fin N, ((if i₁ < i₂ then k i₁ i₂ else 0) +
              if i₂ < i₁ then k i₁ i₂ else 0)) + k i₁ i₁ := by
          intro i₁
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
          have hrest : (∑ i₂ ∈ Finset.univ.erase i₁, k i₁ i₂) =
              ∑ i₂ : Fin N, ((if i₁ < i₂ then k i₁ i₂ else 0) +
                if i₂ < i₁ then k i₁ i₂ else 0) := by
            symm
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₁)]
            simp only [lt_irrefl, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
            have hne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
            rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
            · simp [hlt, hlt.asymm]
            · exact absurd rfl hne
            · simp [hgt, hgt.asymm]
          rw [hrest, add_comm]
        simp_rw [hrow, Finset.sum_add_distrib]
      rw [two_mul]
      conv_lhs =>
        arg 1
        rw [h1]
      conv_lhs =>
        arg 2
        rw [h2]
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      rw [hdiag_split, add_sub_cancel_right]
    have hfull_k : (∑ i₁ : Fin N, ∑ i₂ : Fin N, k i₁ i₂) - ∑ i : Fin N, k i i =
        2 * (((N : ℂ) - 2) * Matrix.trace (A * B)) := by
      dsimp only [k]
      have htr1 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, (A * B) i₂ i₂) =
          (N : ℂ) * Matrix.trace (A * B) := by
        simp [Matrix.trace]
      have htr2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, (A * B) i₁ i₁) =
          (N : ℂ) * Matrix.trace (A * B) := by
        rw [Finset.sum_comm]
        simp [Matrix.trace]
      have hprod1 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₁ i₁ * B i₂ i₂) =
          Matrix.trace A * Matrix.trace B := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace]; rfl
      have hprod2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₂ i₂ * B i₁ i₁) =
          Matrix.trace B * Matrix.trace A := by
        rw [Finset.sum_comm, hprod1, mul_comm]
      have htr3 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₁ i₂ * B i₂ i₁) = Matrix.trace (A * B) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have htr4 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₂ i₁ * B i₁ i₂) = Matrix.trace (A * B) := by
        rw [Finset.sum_comm]
        exact htr3
      have hdiag_sum : (∑ i : Fin N, ((A * B) i i + (A * B) i i +
          (A i i * B i i + A i i * B i i - A i i * B i i - A i i * B i i))) =
          2 * Matrix.trace (A * B) := by
        have hitem : ∀ i : Fin N, ((A * B) i i + (A * B) i i +
            (A i i * B i i + A i i * B i i - A i i * B i i - A i i * B i i)) =
            2 * (A * B) i i := fun i ↦ by ring
        simp_rw [hitem, ← Finset.mul_sum]; rfl
      have hsum_k : (∑ i₁ : Fin N, ∑ i₂ : Fin N,
          ((A * B) i₂ i₂ + (A * B) i₁ i₁ +
            (A i₁ i₁ * B i₂ i₂ + A i₂ i₂ * B i₁ i₁ - A i₁ i₂ * B i₂ i₁ - A i₂ i₁ * B i₁ i₂))) =
          (∑ i₁ : Fin N, ∑ i₂ : Fin N, (A * B) i₂ i₂) +
          (∑ i₁ : Fin N, ∑ i₂ : Fin N, (A * B) i₁ i₁) +
          ((∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₁ i₁ * B i₂ i₂) +
           (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₂ i₂ * B i₁ i₁) -
           (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₁ i₂ * B i₂ i₁) -
           (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₂ i₁ * B i₁ i₂)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_k, htr1, htr2, hprod1, hprod2, htr3, htr4, htrA, htrB, hdiag_sum]
      ring
    rw [htr_sum]
    exact mul_left_cancel₀ two_ne_zero (hdouble2.trans hfull_k)
  rw [htr_eq]
  have hre : (((N : ℂ) - 2) * Matrix.trace (A * B)).re =
      ((N : ℝ) - 2) * (Matrix.trace (A * B)).re := by
    have hcast : ((N : ℂ) - 2) = (((N : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre]
  push_cast
  ring

/-! ### Symmetric-square representation `Sym²(N)` -/

/-- Index type `{p : Fin N × Fin N // p.1 ≤ p.2}` for the symmetric square `Sym²(ℂ^N)`. -/
abbrev SymIdx (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≤ p.2}

private noncomputable def symWeight {N : ℕ} (a : SymIdx N) : ℂ :=
  if a.1.1 = a.1.2 then (1 / Real.sqrt 2 : ℝ) else 1

private noncomputable def symMatrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (SymIdx N) (SymIdx N) ℂ :=
  Matrix.of fun a b ↦
    symWeight a * symWeight b *
      ((if a.1.1 = b.1.1 then X a.1.2 b.1.2 else 0) +
       (if a.1.2 = b.1.2 then X a.1.1 b.1.1 else 0) +
       (if a.1.1 = b.1.2 then X a.1.2 b.1.1 else 0) +
       (if a.1.2 = b.1.1 then X a.1.1 b.1.2 else 0))

private lemma symWeight_star {N : ℕ} (a : SymIdx N) : star (symWeight a) = symWeight a := by
  simp only [symWeight]
  split_ifs <;> simp

private lemma symMatrix_mem_u {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ u (Fin N)) :
    symMatrix X ∈ u (SymIdx N) := by
  rw [mem_u_iff_entry] at hX ⊢
  intro a b
  simp only [symMatrix, Matrix.of_apply, star_mul, star_add, symWeight_star]
  have h1 : star (if b.1.1 = a.1.1 then X b.1.2 a.1.2 else 0) =
      if a.1.1 = b.1.1 then -X a.1.2 b.1.2 else 0 := by
    by_cases h : a.1.1 = b.1.1
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  have h2 : star (if b.1.2 = a.1.2 then X b.1.1 a.1.1 else 0) =
      if a.1.2 = b.1.2 then -X a.1.1 b.1.1 else 0 := by
    by_cases h : a.1.2 = b.1.2
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  have h3 : star (if b.1.1 = a.1.2 then X b.1.2 a.1.1 else 0) =
      if a.1.2 = b.1.1 then -X a.1.1 b.1.2 else 0 := by
    by_cases h : a.1.2 = b.1.1
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  have h4 : star (if b.1.2 = a.1.1 then X b.1.1 a.1.2 else 0) =
      if a.1.1 = b.1.2 then -X a.1.2 b.1.1 else 0 := by
    by_cases h : a.1.1 = b.1.2
    · rw [ite_eq_left h.symm, ite_eq_left h, hX]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  rw [h1, h2, h3, h4]
  split_ifs <;> ring

private lemma symMatrix_add {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    symMatrix (X + Y) = symMatrix X + symMatrix Y := by
  ext a b
  simp only [symMatrix, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma symMatrix_smul {N : ℕ} (c : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    symMatrix (c • X) = c • symMatrix X := by
  ext a b
  simp only [symMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma symMatrix_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (a b : SymIdx N) :
    (symMatrix A * symMatrix B) a b = symWeight a * symWeight b *
      ((if a.1.1 = b.1.1 then (A * B) a.1.2 b.1.2 else 0) +
       (if a.1.2 = b.1.2 then (A * B) a.1.1 b.1.1 else 0) +
       (if a.1.1 = b.1.2 then (A * B) a.1.2 b.1.1 else 0) +
       (if a.1.2 = b.1.1 then (A * B) a.1.1 b.1.2 else 0) +
       (A a.1.1 b.1.1 * B a.1.2 b.1.2 + A a.1.2 b.1.2 * B a.1.1 b.1.1 +
        A a.1.1 b.1.2 * B a.1.2 b.1.1 + A a.1.2 b.1.1 * B a.1.1 b.1.2)) := by
  rcases a with ⟨⟨i₁, i₂⟩, hi⟩
  rcases b with ⟨⟨j₁, j₂⟩, hj⟩
  simp only [Matrix.mul_apply, symMatrix, Matrix.of_apply]
  let g : Fin N → Fin N → ℂ := fun p₁ p₂ ↦
    ((if i₁ = p₁ then A i₂ p₂ else 0) + (if i₂ = p₂ then A i₁ p₁ else 0) +
     (if i₁ = p₂ then A i₂ p₁ else 0) + (if i₂ = p₁ then A i₁ p₂ else 0)) *
    ((if p₁ = j₁ then B p₂ j₂ else 0) + (if p₂ = j₂ then B p₁ j₁ else 0) +
     (if p₁ = j₂ then B p₂ j₁ else 0) + (if p₂ = j₁ then B p₁ j₂ else 0))
  have hg_sym : ∀ p₁ p₂, g p₂ p₁ = g p₁ p₂ := fun p₁ p₂ ↦ by simp only [g]; ring
  have hterm : ∀ c : SymIdx N,
      (symWeight ⟨(i₁, i₂), hi⟩ * symWeight c *
        ((if i₁ = c.1.1 then A i₂ c.1.2 else 0) + (if i₂ = c.1.2 then A i₁ c.1.1 else 0) +
         (if i₁ = c.1.2 then A i₂ c.1.1 else 0) + (if i₂ = c.1.1 then A i₁ c.1.2 else 0))) *
      (symWeight c * symWeight ⟨(j₁, j₂), hj⟩ *
        ((if c.1.1 = j₁ then B c.1.2 j₂ else 0) + (if c.1.2 = j₂ then B c.1.1 j₁ else 0) +
         (if c.1.1 = j₂ then B c.1.2 j₁ else 0) + (if c.1.2 = j₁ then B c.1.1 j₂ else 0))) =
      symWeight ⟨(i₁, i₂), hi⟩ * symWeight ⟨(j₁, j₂), hj⟩ *
        (if c.1.1 = c.1.2 then (1 / 2 : ℂ) * g c.1.1 c.1.2 else g c.1.1 c.1.2) := by
    intro c
    have hw : symWeight c * symWeight c = if c.1.1 = c.1.2 then (1 / 2 : ℂ) else 1 := by
      simp only [symWeight]
      split_ifs
      · rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        push_cast; norm_num
      · ring
    calc _ = symWeight ⟨(i₁, i₂), hi⟩ * symWeight ⟨(j₁, j₂), hj⟩ *
          ((symWeight c * symWeight c) * g c.1.1 c.1.2) := by simp only [g]; ring
      _ = symWeight ⟨(i₁, i₂), hi⟩ * symWeight ⟨(j₁, j₂), hj⟩ *
          (if c.1.1 = c.1.2 then (1 / 2 : ℂ) * g c.1.1 c.1.2 else g c.1.1 c.1.2) := by
        rw [hw]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hdouble : 2 * (∑ c : SymIdx N,
      if c.1.1 = c.1.2 then (1 / 2 : ℂ) * g c.1.1 c.1.2 else g c.1.1 c.1.2) =
      ∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂ := by
    have h1 : (∑ c : SymIdx N,
        if c.1.1 = c.1.2 then (1 / 2 : ℂ) * g c.1.1 c.1.2 else g c.1.1 c.1.2) =
        ∑ p₁ : Fin N, ∑ p₂ : Fin N, if p₁ ≤ p₂ then
          (if p₁ = p₂ then (1 / 2 : ℂ) * g p₁ p₂ else g p₁ p₂) else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun c ↦ c.1)
        (fun p ↦ if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(i₁, i₂), hi⟩)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun c _ ↦ by simp [c.2])
        (fun p hp ↦ by have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2; simp [hle])
        (fun _ _ ↦ rfl)
    have h2 : (∑ c : SymIdx N,
        if c.1.1 = c.1.2 then (1 / 2 : ℂ) * g c.1.1 c.1.2 else g c.1.1 c.1.2) =
        ∑ p₁ : Fin N, ∑ p₂ : Fin N, if p₂ ≤ p₁ then
          (if p₁ = p₂ then (1 / 2 : ℂ) * g p₁ p₂ else g p₁ p₂) else 0 := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
      · simp [not_le.mpr hlt]
      · rfl
      · simp [hgt.le, hgt.ne, hgt.ne', hg_sym]
    rw [two_mul]
    conv_lhs =>
      arg 1
      rw [h1]
    conv_lhs =>
      arg 2
      rw [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · have hne : p₁ ≠ p₂ := hlt.ne
      have hnle : ¬(p₂ ≤ p₁) := not_le.mpr hlt
      simp [hlt.le, hne, hnle]
    · simp; ring
    · have hne : p₁ ≠ p₂ := hgt.ne'
      have hnle : ¬(p₁ ≤ p₂) := not_le.mpr hgt
      simp [hgt.le, hne, hnle]
  have hfull : (∑ p₁ : Fin N, ∑ p₂ : Fin N, g p₁ p₂) =
      2 * ((if i₁ = j₁ then (A * B) i₂ j₂ else 0) + (if i₂ = j₂ then (A * B) i₁ j₁ else 0) +
        (if i₁ = j₂ then (A * B) i₂ j₁ else 0) + (if i₂ = j₁ then (A * B) i₁ j₂ else 0) +
        (A i₁ j₁ * B i₂ j₂ + A i₂ j₂ * B i₁ j₁ + A i₁ j₂ * B i₂ j₁ + A i₂ j₁ * B i₁ j₂)) := by
    simp only [g, Matrix.mul_apply, add_mul, mul_add, Finset.sum_add_distrib]
    rw [sum_ite_eq_11 A B i₁ i₂ j₁ j₂, sum_ite_eq_12 A B i₁ i₂ j₂ j₁,
      sum_ite_eq_11 A B i₁ i₂ j₂ j₁, sum_ite_eq_12 A B i₁ i₂ j₁ j₂,
      sum_ite_eq_21 A B i₂ i₁ j₁ j₂, sum_ite_eq_22 A B i₂ i₁ j₂ j₁,
      sum_ite_eq_21 A B i₂ i₁ j₂ j₁, sum_ite_eq_22 A B i₂ i₁ j₁ j₂,
      sum_ite_eq_21 A B i₁ i₂ j₁ j₂, sum_ite_eq_22 A B i₁ i₂ j₂ j₁,
      sum_ite_eq_21 A B i₁ i₂ j₂ j₁, sum_ite_eq_22 A B i₁ i₂ j₁ j₂,
      sum_ite_eq_11 A B i₂ i₁ j₁ j₂, sum_ite_eq_12 A B i₂ i₁ j₂ j₁,
      sum_ite_eq_11 A B i₂ i₁ j₂ j₁, sum_ite_eq_12 A B i₂ i₁ j₁ j₂]
    ring
  exact mul_left_cancel₀ two_ne_zero (hdouble.trans hfull)

private lemma symMatrix_mul_commutator {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    symMatrix (X * Y - Y * X) =
      symMatrix X * symMatrix Y - symMatrix Y * symMatrix X := by
  ext a b
  rw [Matrix.sub_apply, symMatrix_mul X Y a b, symMatrix_mul Y X a b]
  simp only [symMatrix, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> ring

/-- Symmetric-square representation `Sym²(N)` of `𝔰𝔲(N)` on `ℂ^{N(N+1)/2}`, giving `6` for
`SU(3)` and `15` for `SU(5)`. -/
noncomputable def suSymRep (N : ℕ) : UnitaryRep (su (Fin N)) (SymIdx N) where
  toFun X := ⟨symMatrix (X : Matrix (Fin N) (Fin N) ℂ),
    symMatrix_mem_u (su_le_u (Fin N) X.2)⟩
  map_add' X Y := Subtype.ext <| by
    simpa [AddMemClass.coe_add] using
      symMatrix_add (X : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)
  map_smul' r X := Subtype.ext <| by
    simpa [SetLike.val_smul, Complex.real_smul] using
      symMatrix_smul (r : ℂ) (X : Matrix (Fin N) (Fin N) ℂ)
  map_lie' {X Y} := Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    exact symMatrix_mul_commutator (X : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)

private def symIdxEquivAntisymIdx (N : ℕ) : SymIdx N ≃ AntisymIdx (N + 1) where
  toFun p := ⟨(p.1.1.castSucc, p.1.2.succ), by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    have hle : p.1.1.1 ≤ p.1.2.1 := p.2
    omega⟩
  invFun q := ⟨(⟨q.1.1.1, by
    have hlt : q.1.1.1 < q.1.2.1 := q.2
    have hlt2 : q.1.2.1 < N + 1 := q.1.2.2
    omega⟩, ⟨q.1.2.1 - 1, by
    have hlt2 : q.1.2.1 < N + 1 := q.1.2.2
    omega⟩), by
    simp only [Fin.le_def]
    have hlt : q.1.1.1 < q.1.2.1 := q.2
    omega⟩
  left_inv p := by
    ext <;> simp
  right_inv q := by
    ext
    · simp
    · simp only [Fin.val_succ]
      have hlt : q.1.1.1 < q.1.2.1 := q.2
      omega

@[simp]
theorem repDim_suSymRep (N : ℕ) : repDim (suSymRep N) = (N + 1).choose 2 := by
  rw [repDim_eq, Fintype.card_congr (symIdxEquivAntisymIdx N), ← repDim_eq (suAntisymRep (N + 1)),
    repDim_suAntisymRep (N + 1)]

/-- Normalized Dynkin index of `Sym²(N)` is `N + 2` (`5` for `SU(3)` and `7` for `SU(5)`). -/
theorem hasDynkinIndex_suSymRep (N : ℕ) :
    HasDynkinIndex (suSymRep N) (suFundTraceForm N) ((N : ℤ) + 2) := by
  rw [hasDynkinIndex_iff]
  intro X Y
  rw [quadTrace_apply, suFundTraceForm_apply]
  set A : Matrix (Fin N) (Fin N) ℂ := X.1
  set B : Matrix (Fin N) (Fin N) ℂ := Y.1
  have htrA : Matrix.trace A = 0 := (mem_su.mp X.2).2
  have htrB : Matrix.trace B = 0 := (mem_su.mp Y.2).2
  have htr_eq : Matrix.trace ((suSymRep N X : Matrix (SymIdx N) (SymIdx N) ℂ) *
      (suSymRep N Y : Matrix (SymIdx N) (SymIdx N) ℂ)) =
      ((N : ℂ) + 2) * Matrix.trace (A * B) := by
    let k : Fin N → Fin N → ℂ := fun i₁ i₂ ↦
      ((A * B) i₂ i₂ + (A * B) i₁ i₁) +
        (A i₁ i₁ * B i₂ i₂ + A i₂ i₂ * B i₁ i₁ + A i₁ i₂ * B i₂ i₁ + A i₂ i₁ * B i₁ i₂)
    have hk_sym : ∀ i₁ i₂, k i₂ i₁ = k i₁ i₂ := fun i₁ i₂ ↦ by simp only [k]; ring
    have hasym_diag : ∀ a : SymIdx N,
        ((suSymRep N X : Matrix (SymIdx N) (SymIdx N) ℂ) *
          (suSymRep N Y : Matrix (SymIdx N) (SymIdx N) ℂ)) a a =
        (if a.1.1 = a.1.2 then (1 / 2 : ℂ) * k a.1.1 a.1.2 else k a.1.1 a.1.2) +
          (if a.1.1 = a.1.2 then (A * B) a.1.1 a.1.1 else 0) := by
      intro a
      rcases a with ⟨⟨i₁, i₂⟩, hi⟩
      change (symMatrix A * symMatrix B) ⟨(i₁, i₂), hi⟩ ⟨(i₁, i₂), hi⟩ =
        (if i₁ = i₂ then (1 / 2 : ℂ) * k i₁ i₂ else k i₁ i₂) +
          (if i₁ = i₂ then (A * B) i₁ i₁ else 0)
      rw [symMatrix_mul A B ⟨(i₁, i₂), hi⟩ ⟨(i₁, i₂), hi⟩]
      have hw : symWeight ⟨(i₁, i₂), hi⟩ * symWeight ⟨(i₁, i₂), hi⟩ =
          if i₁ = i₂ then (1 / 2 : ℂ) else 1 := by
        simp only [symWeight]
        split_ifs
        · rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          push_cast; norm_num
        · ring
      rw [hw]
      by_cases h : i₁ = i₂
      · subst h
        simp only [↓reduceIte, k]
        ring
      · have hne' : i₂ ≠ i₁ := Ne.symm h
        simp only [h, hne', ↓reduceIte, k]
        ring
    have htr_sum : Matrix.trace ((suSymRep N X : Matrix (SymIdx N) (SymIdx N) ℂ) *
        (suSymRep N Y : Matrix (SymIdx N) (SymIdx N) ℂ)) =
        (∑ a : SymIdx N, if a.1.1 = a.1.2 then (1 / 2 : ℂ) * k a.1.1 a.1.2 else k a.1.1 a.1.2) +
          (∑ a : SymIdx N, if a.1.1 = a.1.2 then (A * B) a.1.1 a.1.1 else 0) := by
      rw [Matrix.trace, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ hasym_diag a
    have hdiag_extra : (∑ a : SymIdx N, if a.1.1 = a.1.2 then (A * B) a.1.1 a.1.1 else 0) =
        Matrix.trace (A * B) := by
      rw [Matrix.trace, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun a ↦ a.1.1) (fun i ↦ ⟨(i, i), le_rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun a ha ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp ha).2))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hdouble2 : 2 * (∑ a : SymIdx N,
        if a.1.1 = a.1.2 then (1 / 2 : ℂ) * k a.1.1 a.1.2 else k a.1.1 a.1.2) =
        ∑ i₁ : Fin N, ∑ i₂ : Fin N, k i₁ i₂ := by
      have h1 : (∑ a : SymIdx N,
          if a.1.1 = a.1.2 then (1 / 2 : ℂ) * k a.1.1 a.1.2 else k a.1.1 a.1.2) =
          ∑ i₁ : Fin N, ∑ i₂ : Fin N, if i₁ ≤ i₂ then
            (if i₁ = i₂ then (1 / 2 : ℂ) * k i₁ i₂ else k i₁ i₂) else 0 := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun c ↦ c.1)
          (fun p ↦ if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(p.1, p.1), le_rfl⟩)
          (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun c _ ↦ by simp [c.2])
          (fun p hp ↦ by have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2; simp [hle])
          (fun _ _ ↦ rfl)
      have h2 : (∑ a : SymIdx N,
          if a.1.1 = a.1.2 then (1 / 2 : ℂ) * k a.1.1 a.1.2 else k a.1.1 a.1.2) =
          ∑ i₁ : Fin N, ∑ i₂ : Fin N, if i₂ ≤ i₁ then
            (if i₁ = i₂ then (1 / 2 : ℂ) * k i₁ i₂ else k i₁ i₂) else 0 := by
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · simp [not_le.mpr hlt]
        · rfl
        · simp [hgt.le, hgt.ne, hgt.ne', hk_sym]
      rw [two_mul]
      conv_lhs =>
        arg 1
        rw [h1]
      conv_lhs =>
        arg 2
        rw [h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hne : i₁ ≠ i₂ := hlt.ne
        have hnle : ¬(i₂ ≤ i₁) := not_le.mpr hlt
        simp [hlt.le, hne, hnle]
      · simp; ring
      · have hne : i₁ ≠ i₂ := hgt.ne'
        have hnle : ¬(i₁ ≤ i₂) := not_le.mpr hgt
        simp [hgt.le, hne, hnle]
    have hfull_k : (∑ i₁ : Fin N, ∑ i₂ : Fin N, k i₁ i₂) =
        2 * (((N : ℂ) + 1) * Matrix.trace (A * B)) := by
      dsimp only [k]
      simp_rw [Finset.sum_add_distrib]
      have htr1 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, (A * B) i₂ i₂) =
          (N : ℂ) * Matrix.trace (A * B) := by
        simp [Matrix.trace]
      have htr2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, (A * B) i₁ i₁) =
          (N : ℂ) * Matrix.trace (A * B) := by
        rw [Finset.sum_comm]
        simp [Matrix.trace]
      have hprod1 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₁ i₁ * B i₂ i₂) =
          Matrix.trace A * Matrix.trace B := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace]; rfl
      have hprod2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₂ i₂ * B i₁ i₁) =
          Matrix.trace B * Matrix.trace A := by
        rw [Finset.sum_comm, hprod1, mul_comm]
      have htr3 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₁ i₂ * B i₂ i₁) = Matrix.trace (A * B) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have htr4 : (∑ i₁ : Fin N, ∑ i₂ : Fin N, A i₂ i₁ * B i₁ i₂) = Matrix.trace (A * B) := by
        rw [Finset.sum_comm]
        exact htr3
      rw [htr1, htr2, hprod1, hprod2, htr3, htr4, htrA, htrB]
      ring
    rw [htr_sum, mul_left_cancel₀ two_ne_zero (hdouble2.trans hfull_k), hdiag_extra]
    ring
  rw [htr_eq]
  have hre : (((N : ℂ) + 2) * Matrix.trace (A * B)).re =
      ((N : ℝ) + 2) * (Matrix.trace (A * B)).re := by
    have hcast : ((N : ℂ) + 2) = (((N : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre]
  push_cast
  ring

end Papers.arxiv_2205_03428
