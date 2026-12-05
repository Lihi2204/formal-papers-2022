module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
O. G. Styrt, "Orthogonality graphs of matrices over commutative rings", arXiv:2208.03039
(2022-08-05), https://arxiv.org/abs/2208.03039. Original paper copyright (c) 2022 O. G. Styrt,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2208_03039.MatrixIdealOrthogonal

/-!
# Connectedness, Distance Bounds, and Diameter Criterion for Matrix Orthogonality Graphs

This module formalizes Section 3 (`Statement \ref{bas}`, `Lemma \ref{fam}`, `Corollary \ref{di24}`,
`Lemma \ref{di3}`, `Lemma \ref{ieq}`, `Theorem \ref{dia4}`, and `Theorem \ref{dia3}`) of
`main.tex` inside `Papers.arxiv_2208_03039`.

## Main declarations

- `Papers.arxiv_2208_03039.exists_mem_nonZeroTwoSidedZeroDivisors`,
  `Papers.arxiv_2208_03039.twoSidedZeroDivisors_inter_ne_singleton_zero`: every nonzero ideal
  meets `Z_R` nontrivially when `Z_R^* ≠ ∅`.
- `Papers.arxiv_2208_03039.exists_scalar_orthogonal_family`: simultaneous scalar-matrix
  orthogonalization of a family `D ⊆ S` whose determinant annihilators have nonzero intersection.
- `Papers.arxiv_2208_03039.orthogonalityGraph_edist_scalar_le_two`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_four_of_detAnnihilator_inf_ne_bot`:
  distance `≤ 2` from any vertex to `O(R)` and distance `≤ 4` when `I_{A₁} ∩ I_{A₂} ≠ 0`.
- `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_three_of_detAnnihilator_mul_eq_zero`:
  distance `≤ 3` when `I_{A₁}^* * I_{A₂}^*` contains `0`.
- `Papers.arxiv_2208_03039.detAnnihilator_eq_and_hasNoZeroDivisors_of_three_lt_edist`: if
  `d(A₁, A₂) > 3`, then `I_{A₁} = I_{A₂}` is an ideal without zero-divisors.
- `Papers.arxiv_2208_03039.orthogonalityGraph_connected`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_le_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_le_four`: `O(M_n(R))` is connected with
  diameter at most `4`.
- `Papers.arxiv_2208_03039.permSingleUpdate`, `Papers.arxiv_2208_03039.jordanZero`: generalized
  permutation-single matrix `∑_{i ≠ k} E_{i, σ(i)} + a E_{k, σ(k)}` and its Jordan-shift
  specialization `J_n + a E_{n1}`, with exact orthogonality neighborhood characterizations.
- `Papers.arxiv_2208_03039.three_le_orthogonalityGraph_ediam`,
  `Papers.arxiv_2208_03039.three_le_orthogonalityGraph_diam`,
  `Papers.arxiv_2208_03039.three_lt_orthogonalityGraph_ediam_iff`,
  `Papers.arxiv_2208_03039.three_lt_orthogonalityGraph_diam_iff`: `diam O(M_n(R)) ≥ 3`, with
  strict inequality iff some `Ann(a)` (`a ∈ Z_R`) has no zero-divisors.

## Source correspondence

- `Statement \ref{bas}` (`main.tex`, lines 794–799):
  `Papers.arxiv_2208_03039.exists_mem_nonZeroTwoSidedZeroDivisors`,
  `Papers.arxiv_2208_03039.twoSidedZeroDivisors_inter_ne_singleton_zero`.
- `Lemma \ref{fam}` (`main.tex`, lines 801–808):
  `Papers.arxiv_2208_03039.exists_scalar_orthogonal_family`.
- `Corollary \ref{di24}` (`main.tex`, lines 810–818):
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_scalar_le_two`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_four_of_detAnnihilator_inf_ne_bot`.
- `Lemma \ref{di3}` (`main.tex`, lines 820–825):
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_three_of_detAnnihilator_mul_eq_zero`.
- `Lemma \ref{ieq}` (`main.tex`, lines 831–839):
  `Papers.arxiv_2208_03039.detAnnihilator_eq_and_hasNoZeroDivisors_of_three_lt_edist`.
- `Theorem \ref{dia4}` (`main.tex`, lines 841–846):
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_connected`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_le_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_le_four`.
- `Theorem \ref{dia3}` (`main.tex`, lines 848–862):
  `Papers.arxiv_2208_03039.three_le_orthogonalityGraph_ediam`,
  `Papers.arxiv_2208_03039.three_le_orthogonalityGraph_diam`,
  `Papers.arxiv_2208_03039.three_lt_orthogonalityGraph_ediam_iff`,
  `Papers.arxiv_2208_03039.three_lt_orthogonalityGraph_diam_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03039

open scoped Matrix

section Bas

variable {R : Type*} [CommRing R]

/-- Assuming `Z_R^* ≠ ∅`, every nonzero ideal `I` of `R` contains an element of `Z_R^*`. -/
theorem exists_mem_nonZeroTwoSidedZeroDivisors
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ∈ nonZeroTwoSidedZeroDivisors R := by
  obtain ⟨c, hc⟩ := hZR
  rw [mem_nonZeroTwoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff] at hc
  obtain ⟨hc0, d, hd0, hcd⟩ := hc
  rw [Submodule.ne_bot_iff] at hI
  obtain ⟨b, hbI, hb0⟩ := hI
  by_cases hbc : b * c = 0
  · refine ⟨b, hbI, mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨hb0, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor.mpr (isLeftZeroDivisor_iff.mpr
        ⟨c, hc0, hbc⟩)⟩⟩
  · refine ⟨b * c, I.mul_mem_right c hbI, mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨hbc, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor.mpr (isLeftZeroDivisor_iff.mpr
        ⟨d, hd0, by rw [mul_assoc, hcd, mul_zero]⟩)⟩⟩

/-- Assuming `Z_R^* ≠ ∅`, for any nonzero ideal `I` of `R`, `Z_R ∩ I ≠ {0}`. -/
theorem twoSidedZeroDivisors_inter_ne_singleton_zero
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {I : Ideal R} (hI : I ≠ ⊥) :
    (twoSidedZeroDivisors R ∩ (I : Set R)) ≠ {0} := by
  obtain ⟨x, hxI, hx⟩ := exists_mem_nonZeroTwoSidedZeroDivisors hZR hI
  intro heq
  have hx' : x ∈ ({0} : Set R) :=
    heq ▸ ⟨mem_twoSidedZeroDivisors_iff.mpr (mem_nonZeroTwoSidedZeroDivisors_iff.mp hx).2, hxI⟩
  exact (mem_nonZeroTwoSidedZeroDivisors_iff.mp hx).1 (Set.mem_singleton_iff.mp hx')

end Bas

section DiameterUpper

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Suppose `Z_R^* ≠ ∅` and `[Nonempty ι]`. If `D ⊆ M_n(R)` is a family such that
`⋂_{A ∈ D} I_A ≠ 0`, then there exist `b ∈ Z_R^*` and `C_A ∈ S^*` (`A ∈ D`) with `bE ⊥ C_A ⊥ A`
for every `A ∈ D`. -/
theorem exists_scalar_orthogonal_family [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    (D : Set (Matrix ι ι R)) (hI : (⨅ A ∈ D, detAnnihilator A) ≠ ⊥) :
    ∃ b : nonZeroTwoSidedZeroDivisors R,
      ∃ C : D → nonZeroTwoSidedZeroDivisors (Matrix ι ι R),
        ∀ A : D,
          IsOrthogonal (Matrix.scalar ι b.1) (C A).1 ∧
            IsOrthogonal (C A).1 A.1 := by
  obtain ⟨c, hcI, hc_mem⟩ := exists_mem_nonZeroTwoSidedZeroDivisors hZR hI
  obtain ⟨hc0, hc_zd⟩ := mem_nonZeroTwoSidedZeroDivisors_iff.mp hc_mem
  obtain ⟨b, hb0, hcb⟩ :=
    isLeftZeroDivisor_iff.mp (isTwoSidedZeroDivisor_iff_isLeftZeroDivisor.mp hc_zd)
  have hb_mem : b ∈ nonZeroTwoSidedZeroDivisors R :=
    mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨hb0, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor.mpr (isLeftZeroDivisor_iff.mpr
        ⟨c, hc0, mul_comm b c ▸ hcb⟩)⟩
  let vb : nonZeroTwoSidedZeroDivisors R := ⟨b, hb_mem⟩
  have hstep : ∀ A : D, ∃ C_A : nonZeroTwoSidedZeroDivisors (Matrix ι ι R),
      IsOrthogonal (Matrix.scalar ι b) C_A.1 ∧ IsOrthogonal C_A.1 A.1 := by
    intro A
    have hcA : c ∈ detAnnihilator A.1 := by
      have hc_inf := (Submodule.mem_iInf _).mp hcI A.1
      exact (Submodule.mem_iInf _).mp hc_inf A.2
    obtain ⟨CA, ⟨M, rfl⟩, hCA0, hACA⟩ :=
      exists_orthogonal_in_smul_of_mem_detAnnihilator hc0 hcA
    have hb_scalar0 : Matrix.scalar ι b ≠ 0 := by
      have h0 := (mem_nonZeroTwoSidedZeroDivisors_iff.mp (scalarVertex (R := R) (ι := ι) vb).2).1
      rwa [coe_scalarVertex] at h0
    have horth_b : IsOrthogonal (Matrix.scalar ι b) (c • M) := by
      rw [isOrthogonal_iff]
      have hbc_eq : b * c = 0 := mul_comm b c ▸ hcb
      refine ⟨?_, ?_⟩
      · rw [Matrix.scalar_apply]
        ext i j
        rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hbc_eq, zero_mul,
          Matrix.zero_apply]
      · rw [Matrix.scalar_apply]
        ext i j
        rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_right_comm, hcb, zero_mul,
          Matrix.zero_apply]
    have hCA_mem : c • M ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) :=
      mem_nonZeroTwoSidedZeroDivisors_iff.mpr
        ⟨hCA0, isTwoSidedZeroDivisor_of_isOrthogonal hb_scalar0 horth_b.symm⟩
    exact ⟨⟨c • M, hCA_mem⟩, horth_b, hACA.symm⟩
  choose C hC using hstep
  exact ⟨vb, C, hC⟩

/-- For every `A ∈ Z_S^*`, there exists a scalar matrix `bE` (`b ∈ Z_R^*`) at distance at most
`2` from `A` in `O(S)`. -/
theorem orthogonalityGraph_edist_scalar_le_two [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    (A : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)) :
    ∃ b : nonZeroTwoSidedZeroDivisors R,
      (orthogonalityGraph (Matrix ι ι R)).edist A (scalarVertex b) ≤ 2 := by
  have hIA : detAnnihilator A.1 ≠ ⊥ :=
    (mem_nonZeroTwoSidedZeroDivisors_iff_detAnnihilator_ne_bot.mp A.2).2
  have hinf : (⨅ X ∈ ({A.1} : Set (Matrix ι ι R)), detAnnihilator X) ≠ ⊥ := by
    simpa using hIA
  obtain ⟨b, C, hC⟩ := exists_scalar_orthogonal_family hZR {A.1} hinf
  have hCA := hC ⟨A.1, Set.mem_singleton A.1⟩
  refine ⟨b, ?_⟩
  have hcb : IsOrthogonal (C ⟨A.1, Set.mem_singleton A.1⟩).1
      ((scalarVertex (R := R) (ι := ι) b : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)) :
        Matrix ι ι R) := by
    rw [coe_scalarVertex]
    exact hCA.1.symm
  exact orthogonalityGraph_edist_le_two_of_isOrthogonal hCA.2.symm hcb

/-- If `A₁, A₂ ∈ Z_S^*` and `I_{A₁} ∩ I_{A₂} ≠ 0`, then `d(A₁, A₂) ≤ 4` in `O(S)`. -/
theorem orthogonalityGraph_edist_le_four_of_detAnnihilator_inf_ne_bot [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {A₁ A₂ : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)}
    (hinf : detAnnihilator A₁.1 ⊓ detAnnihilator A₂.1 ≠ ⊥) :
    (orthogonalityGraph (Matrix ι ι R)).edist A₁ A₂ ≤ 4 := by
  let D : Set (Matrix ι ι R) := {A₁.1, A₂.1}
  have hD : (⨅ X ∈ D, detAnnihilator X) ≠ ⊥ := by
    have heq : (⨅ X ∈ D, detAnnihilator X) = detAnnihilator A₁.1 ⊓ detAnnihilator A₂.1 := by
      ext x
      simp [D]
    rwa [heq]
  obtain ⟨b, C, hC⟩ := exists_scalar_orthogonal_family hZR D hD
  have h1 := hC ⟨A₁.1, Set.mem_insert A₁.1 _⟩
  have h2 := hC ⟨A₂.1, Set.mem_insert_of_mem A₁.1 (Set.mem_singleton A₂.1)⟩
  have hcb1 : IsOrthogonal (C ⟨A₁.1, Set.mem_insert A₁.1 _⟩).1
      ((scalarVertex (R := R) (ι := ι) b : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)) :
        Matrix ι ι R) := by
    rw [coe_scalarVertex]
    exact h1.1.symm
  have hbc2 : IsOrthogonal
      ((scalarVertex (R := R) (ι := ι) b : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)) :
        Matrix ι ι R)
      (C ⟨A₂.1, Set.mem_insert_of_mem A₁.1 (Set.mem_singleton A₂.1)⟩).1 := by
    rw [coe_scalarVertex]
    exact h2.1
  exact orthogonalityGraph_edist_le_four_of_isOrthogonal
    (y := C ⟨A₁.1, Set.mem_insert A₁.1 _⟩) (z := scalarVertex b)
    (w := C ⟨A₂.1, Set.mem_insert_of_mem A₁.1 (Set.mem_singleton A₂.1)⟩)
    h1.2.symm hcb1 hbc2 h2.2

/-- If `A₁, A₂ ∈ Z_S^*`, `c₁ ∈ I_{A₁}^*`, `c₂ ∈ I_{A₂}^*`, and `c₁ * c₂ = 0`, then
`d(A₁, A₂) ≤ 3` in `O(S)`. -/
theorem orthogonalityGraph_edist_le_three_of_detAnnihilator_mul_eq_zero
    {A₁ A₂ : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)} {c₁ c₂ : R}
    (hc₁_0 : c₁ ≠ 0) (hc₁ : c₁ ∈ detAnnihilator A₁.1)
    (hc₂_0 : c₂ ≠ 0) (hc₂ : c₂ ∈ detAnnihilator A₂.1) (hmul : c₁ * c₂ = 0) :
    (orthogonalityGraph (Matrix ι ι R)).edist A₁ A₂ ≤ 3 := by
  obtain ⟨C₁, ⟨M₁, rfl⟩, hC₁_0, hAC₁⟩ :=
    exists_orthogonal_in_smul_of_mem_detAnnihilator hc₁_0 hc₁
  obtain ⟨C₂, ⟨M₂, rfl⟩, hC₂_0, hAC₂⟩ :=
    exists_orthogonal_in_smul_of_mem_detAnnihilator hc₂_0 hc₂
  have hC₁_mem : c₁ • M₁ ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) :=
    mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨hC₁_0, isTwoSidedZeroDivisor_of_isOrthogonal
        (mem_nonZeroTwoSidedZeroDivisors_iff.mp A₁.2).1 hAC₁.symm⟩
  have hC₂_mem : c₂ • M₂ ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) :=
    mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨hC₂_0, isTwoSidedZeroDivisor_of_isOrthogonal
        (mem_nonZeroTwoSidedZeroDivisors_iff.mp A₂.2).1 hAC₂.symm⟩
  have hC₁₂ : IsOrthogonal (c₁ • M₁) (c₂ • M₂) := by
    rw [isOrthogonal_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, zero_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c₂ c₁, hmul, zero_smul]
  exact orthogonalityGraph_edist_le_three_of_isOrthogonal
    (y := ⟨c₁ • M₁, hC₁_mem⟩) (z := ⟨c₂ • M₂, hC₂_mem⟩) hAC₁ hC₁₂ hAC₂.symm

/-- If `A₁, A₂ ∈ Z_S^*` satisfy `3 < d(A₁, A₂)`, then `I_{A₁} = I_{A₂}` and this ideal does not
have zero-divisors. -/
theorem detAnnihilator_eq_and_hasNoZeroDivisors_of_three_lt_edist
    {A₁ A₂ : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)}
    (hdist : 3 < (orthogonalityGraph (Matrix ι ι R)).edist A₁ A₂) :
    detAnnihilator A₁.1 = detAnnihilator A₂.1 ∧
      IdealHasNoZeroDivisors (detAnnihilator A₁.1) := by
  have hno_pair : ∀ X₁ X₂ : nonZeroTwoSidedZeroDivisors (Matrix ι ι R),
      3 < (orthogonalityGraph (Matrix ι ι R)).edist X₁ X₂ →
      ∀ c₁ ∈ detAnnihilator X₁.1, ∀ c₂ ∈ detAnnihilator X₂.1,
        c₁ ≠ 0 → c₂ ≠ 0 → c₁ * c₂ ≠ 0 := by
    intro X₁ X₂ hgt c₁ hc₁ c₂ hc₂ hc₁0 hc₂0 hmul
    exact (not_le_of_gt hgt)
      (orthogonalityGraph_edist_le_three_of_detAnnihilator_mul_eq_zero hc₁0 hc₁ hc₂0 hc₂ hmul)
  have hle : ∀ X₁ X₂ : nonZeroTwoSidedZeroDivisors (Matrix ι ι R),
      3 < (orthogonalityGraph (Matrix ι ι R)).edist X₁ X₂ →
      detAnnihilator X₁.1 ≤ detAnnihilator X₂.1 := by
    intro X₁ X₂ hgt c hc
    by_contra hnot
    let b := c * X₂.1.det
    have hb0 : b ≠ 0 := fun h0 ↦ hnot ((mem_detAnnihilator_iff).mpr (mul_comm c _ ▸ h0))
    have hb₁ : b ∈ detAnnihilator X₁.1 := (detAnnihilator X₁.1).mul_mem_right X₂.1.det hc
    have hIX₂ : detAnnihilator X₂.1 ≠ ⊥ :=
      (mem_nonZeroTwoSidedZeroDivisors_iff_detAnnihilator_ne_bot.mp X₂.2).2
    rw [Submodule.ne_bot_iff] at hIX₂
    obtain ⟨d, hd, hd0⟩ := hIX₂
    have hbd : b * d = 0 := by
      dsimp only [b]
      rw [mul_assoc, (mem_detAnnihilator_iff).mp hd, mul_zero]
    exact hno_pair X₁ X₂ hgt b hb₁ d hd hb0 hd0 hbd
  have heq : detAnnihilator A₁.1 = detAnnihilator A₂.1 := by
    refine le_antisymm (hle A₁ A₂ hdist) (hle A₂ A₁ ?_)
    rwa [SimpleGraph.edist_comm]
  refine ⟨heq, idealHasNoZeroDivisors_iff.mpr fun a ha b hb ha0 hb0 ↦ ?_⟩
  exact hno_pair A₁ A₂ hdist a ha b (heq ▸ hb) ha0 hb0

/-- Under `Z_R^* ≠ ∅` and `[Nonempty ι]`, any two vertices of `O(M_n(R))` have extended distance
at most `4`. -/
theorem orthogonalityGraph_edist_le_four [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    (A₁ A₂ : nonZeroTwoSidedZeroDivisors (Matrix ι ι R)) :
    (orthogonalityGraph (Matrix ι ι R)).edist A₁ A₂ ≤ 4 := by
  by_contra hnot
  have hgt4 : 4 < (orthogonalityGraph (Matrix ι ι R)).edist A₁ A₂ := lt_of_not_ge hnot
  have hgt3 : 3 < (orthogonalityGraph (Matrix ι ι R)).edist A₁ A₂ :=
    lt_of_le_of_lt (by norm_num) hgt4
  have heq := (detAnnihilator_eq_and_hasNoZeroDivisors_of_three_lt_edist hgt3).1
  have hIA₁ : detAnnihilator A₁.1 ≠ ⊥ :=
    (mem_nonZeroTwoSidedZeroDivisors_iff_detAnnihilator_ne_bot.mp A₁.2).2
  have hinf : detAnnihilator A₁.1 ⊓ detAnnihilator A₂.1 ≠ ⊥ := by
    simpa [heq] using hIA₁
  exact hnot (orthogonalityGraph_edist_le_four_of_detAnnihilator_inf_ne_bot hZR hinf)

/-- Under `Z_R^* ≠ ∅` and `[Nonempty ι]`, the orthogonality graph `O(M_n(R))` is connected. -/
theorem orthogonalityGraph_connected [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty) :
    (orthogonalityGraph (Matrix ι ι R)).Connected := by
  obtain ⟨b, hb⟩ := id hZR
  let _ : Nonempty (nonZeroTwoSidedZeroDivisors (Matrix ι ι R)) :=
    ⟨scalarVertex ⟨b, hb⟩⟩
  refine SimpleGraph.connected_of_ediam_ne_top ?_
  refine ne_top_of_le_ne_top (by simp : (4 : ℕ∞) ≠ ⊤) ?_
  exact SimpleGraph.ediam_le_of_edist_le (orthogonalityGraph_edist_le_four hZR)

/-- Under `Z_R^* ≠ ∅` and `[Nonempty ι]`, `ediam O(M_n(R)) ≤ 4`. -/
theorem orthogonalityGraph_ediam_le_four [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty) :
    (orthogonalityGraph (Matrix ι ι R)).ediam ≤ 4 :=
  SimpleGraph.ediam_le_of_edist_le (orthogonalityGraph_edist_le_four hZR)

/-- Under `Z_R^* ≠ ∅` and `[Nonempty ι]`, `diam O(M_n(R)) ≤ 4`. -/
theorem orthogonalityGraph_diam_le_four [Nonempty ι]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty) :
    (orthogonalityGraph (Matrix ι ι R)).diam ≤ 4 :=
  ENat.toNat_le_of_le_natCast (orthogonalityGraph_ediam_le_four hZR)

end DiameterUpper

section PermSingleUpdate

variable {R ι : Type*}

/-- The matrix `∑_{i ≠ k} E_{i, σ(i)} + a E_{k, σ(k)}` realized as a column-permuted diagonal
matrix. Used for both the Jordan-shift lower bound and the radius-two witness. -/
def permSingleUpdate [CommRing R] [DecidableEq ι] (σ : Equiv.Perm ι) (k : ι) (a : R) :
    Matrix ι ι R :=
  (Matrix.diagonal (Function.update (fun _ ↦ (1 : R)) k a)).submatrix id σ.symm

/-- Definitional unfolding of `permSingleUpdate`. -/
theorem permSingleUpdate_def [CommRing R] [DecidableEq ι] (σ : Equiv.Perm ι) (k : ι) (a : R) :
    permSingleUpdate σ k a =
      (Matrix.diagonal (Function.update (fun _ ↦ (1 : R)) k a)).submatrix id σ.symm := by
  rw [permSingleUpdate]

/-- Entrywise formula for `permSingleUpdate`. -/
@[simp, grind =]
theorem permSingleUpdate_apply [CommRing R] [DecidableEq ι]
    (σ : Equiv.Perm ι) (k : ι) (a : R) (i j : ι) :
    permSingleUpdate σ k a i j = if σ i = j then if i = k then a else 1 else 0 := by
  simp only [permSingleUpdate_def, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply,
    Function.update_apply, Equiv.eq_symm_apply]

/-- Determinant formula for `permSingleUpdate`: `det = sign(σ.symm) * a`. -/
theorem det_permSingleUpdate [CommRing R] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (k : ι) (a : R) :
    (permSingleUpdate σ k a).det = Equiv.Perm.sign σ.symm * a := by
  rw [permSingleUpdate_def, Matrix.det_permute', Matrix.det_diagonal]
  congr 1
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · intro hk
    exact (hk (Finset.mem_univ _)).elim

/-- Over a nontrivial ring, `permSingleUpdate σ k a ≠ 0` whenever `ι` is nontrivial. -/
theorem permSingleUpdate_ne_zero [CommRing R] [Nontrivial R] [DecidableEq ι] [Nontrivial ι]
    (σ : Equiv.Perm ι) (k : ι) (a : R) :
    permSingleUpdate σ k a ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_ne k
  intro h0
  have h := congrFun (congrFun h0 i) (σ i)
  simp [hi] at h

/-- When `a ∈ Z_R`, `permSingleUpdate σ k a` lies in `Z_S^*` (for `Nontrivial ι` and
`Nontrivial R`). -/
theorem permSingleUpdate_mem_nonZeroTwoSidedZeroDivisors [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (σ : Equiv.Perm ι) (k : ι) {a : R} (ha : a ∈ twoSidedZeroDivisors R) :
    permSingleUpdate σ k a ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff_det_mem]
  refine ⟨permSingleUpdate_ne_zero σ k a, ?_⟩
  rw [det_permSingleUpdate, mem_twoSidedZeroDivisors_iff,
    isTwoSidedZeroDivisor_iff_isLeftZeroDivisor, isLeftZeroDivisor_iff]
  obtain ⟨b, hb0, hab⟩ :=
    isLeftZeroDivisor_iff.mp
      (isTwoSidedZeroDivisor_iff_isLeftZeroDivisor.mp (mem_twoSidedZeroDivisors_iff.mp ha))
  exact ⟨b, hb0, by rw [mul_assoc, hab, mul_zero]⟩

/-- Exact orthogonality characterization for `permSingleUpdate`: a matrix `X` is orthogonal to
`permSingleUpdate σ k a` iff `X = b E_{σ(k), k}` for some `b ∈ Ann(a)`. -/
theorem isOrthogonal_permSingleUpdate_iff [CommRing R] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (k : ι) (a : R) (X : Matrix ι ι R) :
    IsOrthogonal (permSingleUpdate σ k a) X ↔
      ∃ b ∈ annihilatorIdeal a, X = Matrix.single (σ k) k b := by
  rw [isOrthogonal_iff]
  constructor
  · rintro ⟨hAX, hXA⟩
    have hrow : ∀ r j : ι, r ≠ σ k → X r j = 0 := by
      intro r j hr
      have h0 := congrFun (congrFun hAX (σ.symm r)) j
      rw [Matrix.mul_apply, Matrix.zero_apply] at h0
      have hne : σ.symm r ≠ k := fun heq ↦ hr (by rw [← heq, σ.apply_symm_apply])
      have hsum : ∑ t : ι, permSingleUpdate σ k a (σ.symm r) t * X t j = X r j := by
        rw [Finset.sum_eq_single r]
        · simp [hne]
        · intro t _ ht
          simp [ht.symm]
        · intro hr_univ
          exact (hr_univ (Finset.mem_univ _)).elim
      rwa [hsum] at h0
    have hcol : ∀ i s : ι, s ≠ k → X i s = 0 := by
      intro i s hs
      have h0 := congrFun (congrFun hXA i) (σ s)
      rw [Matrix.mul_apply, Matrix.zero_apply] at h0
      have hsum : ∑ t : ι, X i t * permSingleUpdate σ k a t (σ s) = X i s := by
        rw [Finset.sum_eq_single s]
        · simp [hs]
        · intro t _ ht
          have hst : σ t ≠ σ s := fun h ↦ ht (σ.injective h)
          simp [hst]
        · intro hs_univ
          exact (hs_univ (Finset.mem_univ _)).elim
      rwa [hsum] at h0
    have hann : X (σ k) k ∈ annihilatorIdeal a := by
      rw [mem_annihilatorIdeal_iff]
      have h0 := congrFun (congrFun hAX k) k
      rw [Matrix.mul_apply, Matrix.zero_apply] at h0
      have hsum : ∑ t : ι, permSingleUpdate σ k a k t * X t k = a * X (σ k) k := by
        rw [Finset.sum_eq_single (σ k)]
        · simp
        · intro t _ ht
          simp [ht.symm]
        · intro hk_univ
          exact (hk_univ (Finset.mem_univ _)).elim
      rwa [hsum] at h0
    refine ⟨X (σ k) k, hann, ?_⟩
    ext i j
    by_cases hi : i = σ k <;> by_cases hj : j = k
    · subst hi hj
      simp
    · rw [hcol i j hj]
      simp [Ne.symm hj]
    · rw [hrow i j hi]
      simp [Ne.symm hi]
    · rw [hrow i j hi]
      simp [Ne.symm hi]
  · rintro ⟨b, hb, rfl⟩
    rw [mem_annihilatorIdeal_iff] at hb
    refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (σ k)]
      · by_cases hik : i = k <;> by_cases hjk : j = k
        · subst hik hjk; simp [hb]
        · simp [Ne.symm hjk]
        · simp [σ.injective.ne hik]
        · simp [Ne.symm hjk]
      · intro t _ ht
        simp [ht.symm]
      · intro hk_univ
        exact (hk_univ (Finset.mem_univ _)).elim
    · ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single k]
      · by_cases hik : i = σ k <;> by_cases hjk : j = σ k
        · subst hik hjk; simp [mul_comm b a, hb]
        · simp [Ne.symm hjk]
        · simp [Ne.symm hik]
        · simp [Ne.symm hik]
      · intro t _ ht
        simp [ht.symm]
      · intro hk_univ
        exact (hk_univ (Finset.mem_univ _)).elim

/-- Exact orthogonality characterization for `(permSingleUpdate σ k a)ᵀ`. -/
theorem isOrthogonal_permSingleUpdate_transpose_iff [CommRing R] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (k : ι) (a : R) (X : Matrix ι ι R) :
    IsOrthogonal (permSingleUpdate σ k a)ᵀ X ↔
      ∃ b ∈ annihilatorIdeal a, X = Matrix.single k (σ k) b := by
  have hiff : IsOrthogonal (permSingleUpdate σ k a)ᵀ X ↔
      IsOrthogonal (permSingleUpdate σ k a) Xᵀ := by
    simp only [isOrthogonal_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · exact Matrix.transpose_injective (by simpa [Matrix.transpose_mul] using h2)
      · exact Matrix.transpose_injective (by simpa [Matrix.transpose_mul] using h1)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · exact Matrix.transpose_injective (by simpa [Matrix.transpose_mul] using h2)
      · exact Matrix.transpose_injective (by simpa [Matrix.transpose_mul] using h1)
  rw [hiff, isOrthogonal_permSingleUpdate_iff]
  refine ⟨fun ⟨b, hb, hXT⟩ ↦ ⟨b, hb, ?_⟩, fun ⟨b, hb, hX⟩ ↦ ⟨b, hb, by rw [hX]; simp⟩⟩
  calc
    X = (Xᵀ)ᵀ := (Matrix.transpose_transpose X).symm
    _ = (Matrix.single (σ k) k b)ᵀ := by rw [hXT]
    _ = Matrix.single k (σ k) b := Matrix.transpose_single _ _ _

end PermSingleUpdate

section TheoremDia3

variable {R : Type*} [CommRing R]

/-- The Jordan-shift perturbation matrix `J_n + a E_{n1}` on `Fin n` (`n > 1`), defined as
`permSingleUpdate (Equiv.addRight 1) (-1) a`. -/
def jordanZero (n : ℕ) [NeZero n] (a : R) : Matrix (Fin n) (Fin n) R :=
  permSingleUpdate (Equiv.addRight (1 : Fin n)) (-1) a

/-- Definitional unfolding of `jordanZero`. -/
theorem jordanZero_def (n : ℕ) [NeZero n] (a : R) :
    jordanZero n a = permSingleUpdate (Equiv.addRight (1 : Fin n)) (-1) a := by
  rw [jordanZero]

/-- Entrywise formula for `jordanZero`. -/
@[simp, grind =]
theorem jordanZero_apply (n : ℕ) [NeZero n] (a : R) (i j : Fin n) :
    jordanZero n a i j = if i + 1 = j then if i = -1 then a else 1 else 0 := by
  rw [jordanZero_def, permSingleUpdate_apply, Equiv.coe_addRight]

/-- For `1 < n` and `a ∈ Z_R`, `jordanZero n a ∈ Z_S^*`. -/
theorem jordanZero_mem_nonZeroTwoSidedZeroDivisors [Nontrivial R] {n : ℕ} [NeZero n] (hn : 1 < n)
    {a : R} (ha : a ∈ twoSidedZeroDivisors R) :
    jordanZero n a ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [jordanZero_def]
  exact permSingleUpdate_mem_nonZeroTwoSidedZeroDivisors _ _ ha

/-- For `1 < n` and `a ∈ Z_R`, `(jordanZero n a)ᵀ ∈ Z_S^*`. -/
theorem jordanZero_transpose_mem_nonZeroTwoSidedZeroDivisors [Nontrivial R] {n : ℕ} [NeZero n]
    (hn : 1 < n) {a : R} (ha : a ∈ twoSidedZeroDivisors R) :
    (jordanZero n a)ᵀ ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) := by
  have hmem := jordanZero_mem_nonZeroTwoSidedZeroDivisors hn ha
  rw [mem_nonZeroTwoSidedZeroDivisors_iff_det_mem] at hmem ⊢
  rw [Matrix.det_transpose]
  exact ⟨fun h0 ↦ hmem.1 (Matrix.transpose_injective (by simpa using h0)), hmem.2⟩

private lemma jordanZero_edist_ge_three [Nontrivial R] {n : ℕ} [NeZero n] (hn : 1 < n)
    {a : R} (ha : a ∈ twoSidedZeroDivisors R) :
    let vA : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
      ⟨jordanZero n a, jordanZero_mem_nonZeroTwoSidedZeroDivisors hn ha⟩
    let vAT : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
      ⟨(jordanZero n a)ᵀ, jordanZero_transpose_mem_nonZeroTwoSidedZeroDivisors hn ha⟩
    3 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist vA vAT := by
  let vA : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
    ⟨jordanZero n a, jordanZero_mem_nonZeroTwoSidedZeroDivisors hn ha⟩
  let vAT : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
    ⟨(jordanZero n a)ᵀ, jordanZero_transpose_mem_nonZeroTwoSidedZeroDivisors hn ha⟩
  have h0neg : (0 : Fin n) ≠ (-1 : Fin n) := by
    intro h
    have h' : (-1 : Fin n) + 1 = 0 + 1 := congrArg (· + 1) h.symm
    rw [neg_add_cancel, zero_add] at h'
    have hn1 : n = 1 := (Fin.one_eq_zero_iff).mp h'.symm
    omega
  have ha_ne_one : a ≠ 1 := by
    intro h1
    subst h1
    exact not_isZeroDivisor_one (mem_twoSidedZeroDivisors_iff.mp ha).isZeroDivisor
  have hne : vA ≠ vAT := by
    intro heq
    have h01 := congrFun (congrFun (congrArg Subtype.val heq) 0) 1
    change jordanZero n a 0 1 = jordanZero n a 1 0 at h01
    rw [jordanZero_def, permSingleUpdate_apply, permSingleUpdate_apply] at h01
    have hrot0 : Equiv.addRight (1 : Fin n) 0 = 1 := by simp
    have hrot1 : Equiv.addRight (1 : Fin n) 1 = 1 + 1 := by simp
    rw [hrot0, hrot1] at h01
    simp only [h0neg, ↓reduceIte] at h01
    split_ifs at h01 with h11 h1neg
    · exact ha_ne_one h01.symm
    · exact h1neg (eq_neg_of_add_eq_zero_left h11)
    · exact one_ne_zero h01
  have hnadj : ¬ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).Adj vA vAT := by
    intro hadj
    rw [orthogonalityGraph_adj, isOrthogonal_iff] at hadj
    have h00 := congrFun (congrFun hadj.2.1 0) 0
    rw [Matrix.mul_apply, Matrix.zero_apply] at h00
    have hsum : ∑ t : Fin n, jordanZero n a 0 t * (jordanZero n a)ᵀ t 0 = 1 := by
      rw [Finset.sum_eq_single (1 : Fin n)]
      · simp [jordanZero_def, h0neg]
      · intro t _ ht
        simp [jordanZero_def, ht.symm]
      · intro h1_univ
        exact (h1_univ (Finset.mem_univ _)).elim
    rw [hsum] at h00
    exact one_ne_zero h00
  have hno_common :
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).commonNeighbors vA vAT = ∅ := by
    ext B
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hAB, hBA⟩
    rw [orthogonalityGraph_adj] at hAB hBA
    have hAB' := (isOrthogonal_permSingleUpdate_iff _ _ _ _).mp hAB.2
    have hBA' := (isOrthogonal_permSingleUpdate_transpose_iff _ _ _ _).mp hBA.2
    obtain ⟨b₁, -, hb₁⟩ := hAB'
    obtain ⟨b₂, -, hb₂⟩ := hBA'
    have hrot_neg : Equiv.addRight (1 : Fin n) (-1) = 0 := by simp
    rw [hrot_neg] at hb₁ hb₂
    have h0_ent := congrFun (congrFun (hb₁.symm.trans hb₂) 0) (-1)
    rw [Matrix.single_apply_same, Matrix.single_apply] at h0_ent
    simp only [h0neg, and_false, ↓reduceIte] at h0_ent
    apply (mem_nonZeroTwoSidedZeroDivisors_iff.mp B.2).1
    rw [hb₁, h0_ent, Matrix.single_zero]
  have hgt2 : 2 < (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist vA vAT :=
    SimpleGraph.two_lt_edist_iff.mpr ⟨hne, hnadj, hno_common⟩
  have h2_le : (2 : ℕ∞) + 1 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist vA vAT :=
    Order.add_one_le_of_lt hgt2
  have h3_eq : (2 : ℕ∞) + 1 = 3 := by norm_num
  rwa [h3_eq] at h2_le

/-- For `n > 1` and a commutative ring `R` with `Z_R^* ≠ ∅`, `3 ≤ ediam O(M_n(R))`. -/
theorem three_le_orthogonalityGraph_ediam
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {n : ℕ} (hn : 1 < n) :
    3 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := id hZR
  let _ : Nontrivial R := ⟨⟨a, 0, (mem_nonZeroTwoSidedZeroDivisors_iff.mp ha).1⟩⟩
  have haZ : a ∈ twoSidedZeroDivisors R :=
    mem_twoSidedZeroDivisors_iff.mpr (mem_nonZeroTwoSidedZeroDivisors_iff.mp ha).2
  let vA : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
    ⟨jordanZero n a, jordanZero_mem_nonZeroTwoSidedZeroDivisors hn haZ⟩
  let vAT : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
    ⟨(jordanZero n a)ᵀ, jordanZero_transpose_mem_nonZeroTwoSidedZeroDivisors hn haZ⟩
  exact (jordanZero_edist_ge_three hn haZ).trans SimpleGraph.edist_le_ediam

/-- For `n > 1` and a commutative ring `R` with `Z_R^* ≠ ∅`, `3 ≤ diam O(M_n(R))`. -/
theorem three_le_orthogonalityGraph_diam
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {n : ℕ} (hn : 1 < n) :
    3 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).diam := by
  let _ : NeZero n := ⟨by omega⟩
  have hle4 := orthogonalityGraph_ediam_le_four (R := R) (ι := Fin n) hZR
  have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hle4
  rw [← ENat.natCast_le_natCast, Nat.cast_ofNat, SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top]
  exact three_le_orthogonalityGraph_ediam hZR hn

/-- For `n > 1` and `Z_R^* ≠ ∅`, `3 < ediam O(M_n(R))` iff there exists `a ∈ Z_R` such that
`Ann(a)` has no zero-divisors. -/
theorem three_lt_orthogonalityGraph_ediam_iff
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {n : ℕ} (hn : 1 < n) :
    3 < (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam ↔
      ∃ a ∈ twoSidedZeroDivisors R, IdealHasNoZeroDivisors (annihilatorIdeal a) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨a₀, ha₀⟩ := id hZR
  let _ : Nontrivial R := ⟨⟨a₀, 0, (mem_nonZeroTwoSidedZeroDivisors_iff.mp ha₀).1⟩⟩
  let _ : Nonempty (nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R)) :=
    ⟨scalarVertex ⟨a₀, ha₀⟩⟩
  constructor
  · intro hgt
    rw [SimpleGraph.ediam_def] at hgt
    have hle4 := orthogonalityGraph_ediam_le_four (R := R) (ι := Fin n) hZR
    have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hle4
    obtain ⟨A₁, A₂, hdist⟩ := SimpleGraph.exists_edist_eq_ediam_of_ne_top hne_top
    have h3 : 3 < (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist A₁ A₂ := by
      rw [hdist, SimpleGraph.ediam_def]
      exact hgt
    have hno := (detAnnihilator_eq_and_hasNoZeroDivisors_of_three_lt_edist h3).2
    rw [detAnnihilator_def] at hno
    have hdet : A₁.1.det ∈ twoSidedZeroDivisors R :=
      (mem_nonZeroTwoSidedZeroDivisors_iff_det_mem.mp A₁.2).2
    exact ⟨A₁.1.det, hdet, hno⟩
  · rintro ⟨a, ha, hno⟩
    let vA : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
      ⟨jordanZero n a, jordanZero_mem_nonZeroTwoSidedZeroDivisors hn ha⟩
    let vAT : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
      ⟨(jordanZero n a)ᵀ, jordanZero_transpose_mem_nonZeroTwoSidedZeroDivisors hn ha⟩
    have hge3 : 3 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist vA vAT :=
      jordanZero_edist_ge_three hn ha
    have hne3 : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist vA vAT ≠ 3 := by
      intro heq3
      obtain ⟨B, C, hAB, hBC, hCA⟩ :=
        exists_isOrthogonal_of_orthogonalityGraph_edist_eq_three heq3
      obtain ⟨b₁, hb₁_ann, hb₁⟩ := (isOrthogonal_permSingleUpdate_iff _ _ _ _).mp hAB
      obtain ⟨b₂, hb₂_ann, hb₂⟩ :=
        (isOrthogonal_permSingleUpdate_transpose_iff _ _ _ _).mp hCA.symm
      have hb₁_ne : b₁ ≠ 0 := fun h0 ↦
        (mem_nonZeroTwoSidedZeroDivisors_iff.mp B.2).1 (by rw [hb₁, h0, Matrix.single_zero])
      have hb₂_ne : b₂ ≠ 0 := fun h0 ↦
        (mem_nonZeroTwoSidedZeroDivisors_iff.mp C.2).1 (by rw [hb₂, h0, Matrix.single_zero])
      have hmul0 : b₁ * b₂ = 0 := by
        have hBC_mul : B.1 * C.1 = 0 := (isOrthogonal_iff.mp hBC).1
        rw [hb₁, hb₂, Matrix.single_mul_single_same] at hBC_mul
        have hrot_neg : Equiv.addRight (1 : Fin n) (-1) = 0 := by simp
        rw [hrot_neg] at hBC_mul
        have h0 := congrFun (congrFun hBC_mul 0) 0
        simpa using h0
      exact idealHasNoZeroDivisors_iff.mp hno b₁ hb₁_ann b₂ hb₂_ann hb₁_ne hb₂_ne hmul0
    have hgt3 : 3 < (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist vA vAT :=
      lt_of_le_of_ne hge3 hne3.symm
    exact lt_of_lt_of_le hgt3 SimpleGraph.edist_le_ediam

/-- For `n > 1` and `Z_R^* ≠ ∅`, `3 < diam O(M_n(R))` iff there exists `a ∈ Z_R` such that
`Ann(a)` has no zero-divisors. -/
theorem three_lt_orthogonalityGraph_diam_iff
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    {n : ℕ} (hn : 1 < n) :
    3 < (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).diam ↔
      ∃ a ∈ twoSidedZeroDivisors R, IdealHasNoZeroDivisors (annihilatorIdeal a) := by
  let _ : NeZero n := ⟨by omega⟩
  have hle4 := orthogonalityGraph_ediam_le_four (R := R) (ι := Fin n) hZR
  have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hle4
  rw [← ENat.natCast_lt_natCast, Nat.cast_ofNat, SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top]
  exact three_lt_orthogonalityGraph_ediam_iff hZR hn

end TheoremDia3

end Papers.arxiv_2208_03039
