module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v1),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.HatanoNelsonNormalizations
public import Papers.arxiv_2212_06004.BiorthogonalAmbiguity
public import Papers.arxiv_2212_06004.MetricObservables
public import Papers.arxiv_2212_06004.StateTransferAndPosition

/-!
# Concrete `N = 3` Hatano–Nelson Separation and Joint Non-Vacuity Witness (`arXiv:2212.06004v1`)

Concrete `N = 3`, `γ = ±3 / 5` Hatano–Nelson witnesses on `EuclideanSpace ℂ (Fin 3)` for
*Biorthogonal Renormalization* (`arXiv:2212.06004v1`):

* `hatanoNelson_finThree_biorthogonalExpectation_separation`: reproduces Figure 2 (`main-IOP.tex`,
  lines 231–238) and Figure 3 (`lines 354–361`) at `γ = 3 / 5`, `α = e₀ + e₁`, `t = ![1/4, 1, 1]`,
  showing Option 1 and `basisIndepMetric` give `160 / 259`, Option 2 gives `1088 / 1655`, and
  Option 3 gives `(800 + 540√2) / (1193 + 300√2)` (pairwise distinct).
* `joint_nonvacuity_witness`: simultaneously inhabits the hypotheses of Sections 2.1–2.3,
  3.1–3.4, and 4 on the isospectral non-Hermitian pair `hatanoNelsonOp 3 (3 / 5)` and
  `hatanoNelsonOp 3 (-3 / 5)`, establishing metric self-adjointness, eigenstate and superposition
  expectations, state/observable/Hamiltonian transfer via `transferEquiv`/`transferConj`,
  `G₁ ≠ G₂`, and the Section 3.4 position-overlap impossibility against `G₁`.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v1`):
* `\label{sec:compham}` (L231–238, Fig. 2):
  `hatanoNelson_finThree_biorthogonalExpectation_separation`.
* `\label{sec:indepIP}`, `\label{sec:physstates}`
  (L281–489, Fig. 3): `joint_nonvacuity_witness`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

/-! ### Section 4: Concrete `N = 3, γ = 3 / 5` Separation Witness (Fig. 2, L231–238) -/

section ConcreteFinThreeWitness

private lemma hn_biorthogonalExpectation_eq_of_left_rescale {N : ℕ} {γ : ℝ} (hγ : |γ| < 1)
    {L' : Fin N → EuclideanSpace ℂ (Fin N)} {d : Fin N → ℂ}
    (hL' : ∀ m, L' m = d m • hnLeftVec N γ m) (α : EuclideanSpace ℂ (Fin N)) :
    biorthogonalExpectation L' α (hatanoNelsonOp N (γ : ℂ)) =
      (∑ m, hnEigenvalue N γ m * (Complex.normSq ⟪L' m, α⟫_ℂ : ℂ)) /
        (∑ m, (Complex.normSq ⟪L' m, α⟫_ℂ : ℂ)) := by
  have heig : ∀ m, (hatanoNelsonOp N (γ : ℂ)).adjoint (L' m) =
      star (hnEigenvalue N γ m) • L' m := fun m ↦ by
    rw [hL' m, map_smul, hatanoNelsonOp_adjoint_hnLeftVec hγ m, smul_comm]
  have hnum : biorthogonalInner L' α (hatanoNelsonOp N (γ : ℂ) α) =
      ∑ m, hnEigenvalue N γ m * (Complex.normSq ⟪L' m, α⟫_ℂ : ℂ) := by
    rw [biorthogonalInner_def, associatedVector_def, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left, heig m, inner_smul_left,
      show (starRingEnd ℂ) (star (hnEigenvalue N γ m)) = hnEigenvalue N γ m by simp,
      ← mul_assoc, mul_comm ((starRingEnd ℂ) ⟪L' m, α⟫_ℂ), mul_assoc,
      ← Complex.normSq_eq_conj_mul_self]
  have hden : biorthogonalInner L' α α = ∑ m, (Complex.normSq ⟪L' m, α⟫_ℂ : ℂ) := by
    rw [biorthogonalInner_def, associatedVector_def, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self]
  rw [biorthogonalExpectation_def, hnum, hden]

private lemma hnRatio_three_fifths : hnRatio (3 / 5) = 1 / 2 := by
  rw [hnRatio_def]
  exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

private lemma sqrt_one_sub_sq_three_fifths : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

private lemma hnAngle_three_zero : hnAngle 3 0 = Real.pi / 4 := by
  rw [hnAngle_def]; norm_num

private lemma hnAngle_three_one : hnAngle 3 1 = Real.pi / 2 := by
  rw [hnAngle_def]; norm_num; ring

private lemma hnAngle_three_two : hnAngle 3 2 = 3 * Real.pi / 4 := by
  rw [hnAngle_def]; norm_num

private lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma sin_nine_pi_div_four : Real.sin (9 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_four]

private lemma hnRightVec_three_entries (j : Fin 3) :
    (hnRightVec 3 (3 / 5) 0 j = ((![Real.sqrt 2 / 2, 1 / 2, Real.sqrt 2 / 8] j : ℝ) : ℂ)) ∧
      (hnRightVec 3 (3 / 5) 1 j = ((![1, 0, -(1 / 4)] j : ℝ) : ℂ)) ∧
      (hnRightVec 3 (3 / 5) 2 j =
        ((![Real.sqrt 2 / 2, -(1 / 2), Real.sqrt 2 / 8] j : ℝ) : ℂ)) := by
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hnRightVec_apply] <;> congr 1
    · rw [hnAngle_three_zero]; simp [Real.sin_pi_div_four]
    · rw [hnAngle_three_one]; simp [Real.sin_pi_div_two]
    · rw [hnAngle_three_two]; simp [sin_three_pi_div_four]
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hnRightVec_apply] <;> congr 1
    · rw [hnRatio_three_fifths, hnAngle_three_zero,
        show ((↑(⟨1, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 4) = Real.pi / 2 by norm_num; ring,
        Real.sin_pi_div_two]
      simp
    · rw [hnRatio_three_fifths, hnAngle_three_one,
        show ((↑(⟨1, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 2) = Real.pi by norm_num; ring,
        Real.sin_pi]
      simp
    · rw [hnRatio_three_fifths, hnAngle_three_two,
        show ((↑(⟨1, hk⟩ : Fin 3) : ℝ) + 1) * (3 * Real.pi / 4) = 3 * Real.pi / 2 by
          norm_num; ring, sin_three_pi_div_two]
      simp
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hnRightVec_apply] <;> congr 1
    · rw [hnRatio_three_fifths, hnAngle_three_zero,
        show ((↑(⟨2, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 4) = 3 * Real.pi / 4 by norm_num; ring,
        sin_three_pi_div_four]
      simp; ring
    · rw [hnRatio_three_fifths, hnAngle_three_one,
        show ((↑(⟨2, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 2) = 3 * Real.pi / 2 by norm_num; ring,
        sin_three_pi_div_two]
      simp; norm_num
    · rw [hnRatio_three_fifths, hnAngle_three_two,
        show ((↑(⟨2, hk⟩ : Fin 3) : ℝ) + 1) * (3 * Real.pi / 4) = 9 * Real.pi / 4 by
          norm_num; ring, sin_nine_pi_div_four]
      simp; ring
  · omega

private lemma hnLeftVec_three_entries (j : Fin 3) :
    (hnLeftVec 3 (3 / 5) 0 j = ((![Real.sqrt 2 / 2, 2, 2 * Real.sqrt 2] j : ℝ) : ℂ)) ∧
      (hnLeftVec 3 (3 / 5) 1 j = ((![1, 0, -4] j : ℝ) : ℂ)) ∧
      (hnLeftVec 3 (3 / 5) 2 j = ((![Real.sqrt 2 / 2, -2, 2 * Real.sqrt 2] j : ℝ) : ℂ)) := by
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hnLeftVec_apply] <;> congr 1
    · rw [hnAngle_three_zero]; simp [Real.sin_pi_div_four]
    · rw [hnAngle_three_one]; simp [Real.sin_pi_div_two]
    · rw [hnAngle_three_two]; simp [sin_three_pi_div_four]
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hnLeftVec_apply] <;> congr 1
    · rw [hnRatio_three_fifths, hnAngle_three_zero,
        show ((↑(⟨1, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 4) = Real.pi / 2 by norm_num; ring,
        Real.sin_pi_div_two]
      simp
    · rw [hnRatio_three_fifths, hnAngle_three_one,
        show ((↑(⟨1, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 2) = Real.pi by norm_num; ring,
        Real.sin_pi]
      simp
    · rw [hnRatio_three_fifths, hnAngle_three_two,
        show ((↑(⟨1, hk⟩ : Fin 3) : ℝ) + 1) * (3 * Real.pi / 4) = 3 * Real.pi / 2 by
          norm_num; ring, sin_three_pi_div_two]
      simp
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hnLeftVec_apply] <;> congr 1
    · rw [hnRatio_three_fifths, hnAngle_three_zero,
        show ((↑(⟨2, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 4) = 3 * Real.pi / 4 by norm_num; ring,
        sin_three_pi_div_four]
      simp; ring
    · rw [hnRatio_three_fifths, hnAngle_three_one,
        show ((↑(⟨2, hk⟩ : Fin 3) : ℝ) + 1) * (Real.pi / 2) = 3 * Real.pi / 2 by norm_num; ring,
        sin_three_pi_div_two]
      simp; norm_num
    · rw [hnRatio_three_fifths, hnAngle_three_two,
        show ((↑(⟨2, hk⟩ : Fin 3) : ℝ) + 1) * (3 * Real.pi / 4) = 9 * Real.pi / 4 by
          norm_num; ring, sin_nine_pi_div_four]
      simp; ring
  · omega

private lemma hn_finThree_right_sq_norm :
    ‖hnRightVec 3 (3 / 5) 0‖ ^ 2 = 25 / 32 ∧
      ‖hnRightVec 3 (3 / 5) 1‖ ^ 2 = 17 / 16 ∧
      ‖hnRightVec 3 (3 / 5) 2‖ ^ 2 = 25 / 32 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_sum : ∀ v : EuclideanSpace ℂ (Fin 3),
      ‖v‖ ^ 2 = ∑ j : Fin 3, Complex.normSq (v j) := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ (Complex.normSq_eq_norm_sq _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hnorm_sum, Fin.sum_univ_three, (hnRightVec_three_entries 0).1,
      (hnRightVec_three_entries 1).1, (hnRightVec_three_entries 2).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq_ofReal]
    norm_num; linear_combination (17 / 64) * hs2
  · rw [hnorm_sum, Fin.sum_univ_three, (hnRightVec_three_entries 0).2.1,
      (hnRightVec_three_entries 1).2.1, (hnRightVec_three_entries 2).2.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq_ofReal]
    norm_num
  · rw [hnorm_sum, Fin.sum_univ_three, (hnRightVec_three_entries 0).2.2,
      (hnRightVec_three_entries 1).2.2, (hnRightVec_three_entries 2).2.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq_ofReal]
    norm_num; linear_combination (17 / 64) * hs2

private lemma hn_finThree_left_right_inner :
    ⟪hnLeftVec 3 (3 / 5) 0, hnRightVec 3 (3 / 5) 0⟫_ℂ = 2 ∧
      ⟪hnLeftVec 3 (3 / 5) 1, hnRightVec 3 (3 / 5) 1⟫_ℂ = 2 ∧
      ⟪hnLeftVec 3 (3 / 5) 2, hnRightVec 3 (3 / 5) 2⟫_ℂ = 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).1, (hnLeftVec_three_entries 1).1, (hnLeftVec_three_entries 2).1,
      (hnRightVec_three_entries 0).1, (hnRightVec_three_entries 1).1,
      (hnRightVec_three_entries 2).1]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_cast; norm_num; linear_combination (1 / 2) * hs2
  · rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).2.1, (hnLeftVec_three_entries 1).2.1,
      (hnLeftVec_three_entries 2).2.1, (hnRightVec_three_entries 0).2.1,
      (hnRightVec_three_entries 1).2.1, (hnRightVec_three_entries 2).2.1]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_num
  · rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).2.2, (hnLeftVec_three_entries 1).2.2,
      (hnLeftVec_three_entries 2).2.2, (hnRightVec_three_entries 0).2.2,
      (hnRightVec_three_entries 1).2.2, (hnRightVec_three_entries 2).2.2]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_cast; norm_num; linear_combination (1 / 2) * hs2

private lemma hn_finThree_left_G_overlap_ne_zero :
    ⟪hnLeftVec 3 (3 / 5) 0,
      basisIndepMetric (hnRightVec 3 (3 / 5)) (hnLeftVec 3 (3 / 5))
        (hnLeftVec 3 (3 / 5) 1)⟫_ℂ ≠ 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs2
  have ⟨hR0_sq, hR1_sq, hR2_sq⟩ := hn_finThree_right_sq_norm
  have ⟨hLR0, hLR1, hLR2⟩ := hn_finThree_left_right_inner
  have h00 : ⟪hnLeftVec 3 (3 / 5) 0, hnLeftVec 3 (3 / 5) 0⟫_ℂ = (25 / 2 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).1, (hnLeftVec_three_entries 1).1, (hnLeftVec_three_entries 2).1]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_num; linear_combination (17 / 4 : ℂ) * hs2c
  have h01 : ⟪hnLeftVec 3 (3 / 5) 0, hnLeftVec 3 (3 / 5) 1⟫_ℂ =
      ((-15 * Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).1, (hnLeftVec_three_entries 1).1, (hnLeftVec_three_entries 2).1,
      (hnLeftVec_three_entries 0).2.1, (hnLeftVec_three_entries 1).2.1,
      (hnLeftVec_three_entries 2).2.1]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_num; ring
  have h02 : ⟪hnLeftVec 3 (3 / 5) 0, hnLeftVec 3 (3 / 5) 2⟫_ℂ = (9 / 2 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).1, (hnLeftVec_three_entries 1).1, (hnLeftVec_three_entries 2).1,
      (hnLeftVec_three_entries 0).2.2, (hnLeftVec_three_entries 1).2.2,
      (hnLeftVec_three_entries 2).2.2]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_num; linear_combination (17 / 4 : ℂ) * hs2c
  have h11 : ⟪hnLeftVec 3 (3 / 5) 1, hnLeftVec 3 (3 / 5) 1⟫_ℂ = (17 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).2.1, (hnLeftVec_three_entries 1).2.1,
      (hnLeftVec_three_entries 2).2.1]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_num
  have h21 : ⟪hnLeftVec 3 (3 / 5) 2, hnLeftVec 3 (3 / 5) 1⟫_ℂ =
      ((-15 * Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three,
      (hnLeftVec_three_entries 0).2.2, (hnLeftVec_three_entries 1).2.2,
      (hnLeftVec_three_entries 2).2.2, (hnLeftVec_three_entries 0).2.1,
      (hnLeftVec_three_entries 1).2.1, (hnLeftVec_three_entries 2).2.1]
    simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.conj_ofReal]
    norm_num; ring
  have hval : ⟪hnLeftVec 3 (3 / 5) 0,
      basisIndepMetric (hnRightVec 3 (3 / 5)) (hnLeftVec 3 (3 / 5))
        (hnLeftVec 3 (3 / 5) 1)⟫_ℂ = ((-15045 * Real.sqrt 2 / 256 : ℝ) : ℂ) := by
    rw [basisIndepMetric_apply, inner_sum, Fin.sum_univ_three]
    simp only [inner_smul_right]
    rw [hR0_sq, hR1_sq, hR2_sq, hLR0, hLR1, hLR2, h00, h01, h02, h11, h21]
    simp only [Complex.normSq_ofNat]
    push_cast; ring
  rw [hval, Complex.ofReal_ne_zero]
  exact div_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)))
    (by norm_num)

/-- Fig. 2 concrete `N = 3`, `γ = 3 / 5` separation witness (`main-IOP.tex`, lines 231–238 and
354–361): for `α = e₀ + e₁` and `t = ![1 / 4, 1, 1]`:
* `hatanoNelsonOp 3 (3 / 5)` is non-Hermitian, `basisIndepMetric` is strictly positive, and
  `hatanoNelsonOp 3 (3 / 5)` is `G`-self-adjoint;
* Option 1 (`‖R¹_m‖ = 1`) and `basisIndepMetric` (across all three choices) give `160 / 259`;
* Option 2 (`‖L²_m‖ = 1`) gives `1088 / 1655`;
* Option 3 (`‖R³_m‖² = t_m`) gives `(800 + 540√2) / (1193 + 300√2)`;
* All three biorthogonal expectation values are pairwise distinct. -/
theorem hatanoNelson_finThree_biorthogonalExpectation_separation :
    let γ : ℝ := 3 / 5
    let H_op := hatanoNelsonOp 3 (γ : ℂ)
    let α : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let t : Fin 3 → ℝ := ![1 / 4, 1, 1]
    |γ| < 1 ∧ (∀ m, 0 < t m ∧ t m ≤ 1) ∧ α ≠ 0 ∧
      ¬ IsSelfAdjoint H_op ∧
      IsStrictlyPositive (basisIndepMetric (hnRightVec 3 γ) (hnLeftVec 3 γ)) ∧
      IsMetricSelfAdjoint (basisIndepMetric (hnRightVec 3 γ) (hnLeftVec 3 γ)) H_op ∧
      biorthogonalExpectation (hnRightUnitL 3 γ) α H_op = (160 / 259 : ℂ) ∧
      metricExpectation (basisIndepMetric (hnRightVec 3 γ) (hnLeftVec 3 γ)) α H_op =
        (160 / 259 : ℂ) ∧
      metricExpectation (basisIndepMetric (hnLeftUnitR 3 γ) (hnLeftUnitL 3 γ)) α H_op =
        (160 / 259 : ℂ) ∧
      metricExpectation (basisIndepMetric (hnRandR 3 γ t) (hnRandL 3 γ t)) α H_op =
        (160 / 259 : ℂ) ∧
      biorthogonalExpectation (hnLeftUnitL 3 γ) α H_op = (1088 / 1655 : ℂ) ∧
      biorthogonalExpectation (hnRandL 3 γ t) α H_op =
        (((800 + 540 * Real.sqrt 2) / (1193 + 300 * Real.sqrt 2) : ℝ) : ℂ) ∧
      biorthogonalExpectation (hnRightUnitL 3 γ) α H_op ≠
        biorthogonalExpectation (hnLeftUnitL 3 γ) α H_op ∧
      biorthogonalExpectation (hnRightUnitL 3 γ) α H_op ≠
        biorthogonalExpectation (hnRandL 3 γ t) α H_op ∧
      biorthogonalExpectation (hnLeftUnitL 3 γ) α H_op ≠
        biorthogonalExpectation (hnRandL 3 γ t) α H_op := by
  intro γ H_op α t
  have hγ : |γ| < 1 := by norm_num [γ]
  have ht : ∀ m : Fin 3, 0 < t m ∧ t m ≤ 1 := fun m ↦ by fin_cases m <;> norm_num [t]
  have ht_pos : ∀ m : Fin 3, 0 < t m := fun m ↦ (ht m).1
  have hα_ne : α ≠ 0 := by
    intro h0; have hpt := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) h0
    simp [α] at hpt
  have hnot_sa : ¬ IsSelfAdjoint H_op := by
    rw [show H_op = hatanoNelsonOp 3 (γ : ℂ) from rfl,
      isSelfAdjoint_hatanoNelsonOp_iff (by norm_num : 2 ≤ 3) γ]
    norm_num [γ]
  have hsp := isStrictlyPositive_basisIndepMetric_hn (N := 3) hγ
  have hmsa := isMetricSelfAdjoint_hatanoNelsonOp (N := 3) hγ
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE0 : hnEigenvalue 3 γ 0 = ((4 * Real.sqrt 2 / 5 : ℝ) : ℂ) := by
    rw [hnEigenvalue_def, show γ = 3 / 5 from rfl, sqrt_one_sub_sq_three_fifths,
      hnAngle_three_zero, Real.cos_pi_div_four]; congr 1; ring
  have hE1 : hnEigenvalue 3 γ 1 = 0 := by
    rw [hnEigenvalue_def, show γ = 3 / 5 from rfl, sqrt_one_sub_sq_three_fifths,
      hnAngle_three_one, Real.cos_pi_div_two]; simp
  have hE2 : hnEigenvalue 3 γ 2 = ((-(4 * Real.sqrt 2 / 5) : ℝ) : ℂ) := by
    rw [hnEigenvalue_def, show γ = 3 / 5 from rfl, sqrt_one_sub_sq_three_fifths,
      hnAngle_three_two, cos_three_pi_div_four]; congr 1; ring
  have hnorm_sum : ∀ v : EuclideanSpace ℂ (Fin 3),
      ‖v‖ ^ 2 = ∑ j : Fin 3, Complex.normSq (v j) := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ (Complex.normSq_eq_norm_sq _).symm
  have ⟨hR0_sq, hR1_sq, hR2_sq⟩ := hn_finThree_right_sq_norm
  have hL0_sq : ‖hnLeftVec 3 γ 0‖ ^ 2 = 25 / 2 := by
    rw [hnorm_sum, Fin.sum_univ_three, (hnLeftVec_three_entries 0).1,
      (hnLeftVec_three_entries 1).1, (hnLeftVec_three_entries 2).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq_ofReal]
    norm_num; linear_combination (17 / 4) * hs2
  have hL1_sq : ‖hnLeftVec 3 γ 1‖ ^ 2 = 17 := by
    rw [hnorm_sum, Fin.sum_univ_three, (hnLeftVec_three_entries 0).2.1,
      (hnLeftVec_three_entries 1).2.1, (hnLeftVec_three_entries 2).2.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq_ofReal]
    norm_num
  have hL2_sq : ‖hnLeftVec 3 γ 2‖ ^ 2 = 25 / 2 := by
    rw [hnorm_sum, Fin.sum_univ_three, (hnLeftVec_three_entries 0).2.2,
      (hnLeftVec_three_entries 1).2.2, (hnLeftVec_three_entries 2).2.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq_ofReal]
    norm_num; linear_combination (17 / 4) * hs2
  have ⟨hLR0, hLR1, hLR2⟩ := hn_finThree_left_right_inner
  have hLα0 : Complex.normSq ⟪hnLeftVec 3 γ 0, α⟫_ℂ = 9 / 2 + 2 * Real.sqrt 2 := by
    have h0 : ⟪hnLeftVec 3 γ 0, α⟫_ℂ = ((Real.sqrt 2 / 2 + 2 : ℝ) : ℂ) := by
      rw [show α = EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 from rfl,
        inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        one_mul, one_mul, (hnLeftVec_three_entries 0).1, (hnLeftVec_three_entries 1).1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]
      norm_cast
    rw [h0, Complex.normSq_ofReal]; ring_nf; rw [hs2]; ring
  have hLα1 : Complex.normSq ⟪hnLeftVec 3 γ 1, α⟫_ℂ = 1 := by
    have h1 : ⟪hnLeftVec 3 γ 1, α⟫_ℂ = 1 := by
      rw [show α = EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 from rfl,
        inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        one_mul, one_mul, (hnLeftVec_three_entries 0).2.1, (hnLeftVec_three_entries 1).2.1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]
      norm_num
    rw [h1, Complex.normSq_one]
  have hLα2 : Complex.normSq ⟪hnLeftVec 3 γ 2, α⟫_ℂ = 9 / 2 - 2 * Real.sqrt 2 := by
    have h2 : ⟪hnLeftVec 3 γ 2, α⟫_ℂ = ((Real.sqrt 2 / 2 - 2 : ℝ) : ℂ) := by
      rw [show α = EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 from rfl,
        inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        one_mul, one_mul, (hnLeftVec_three_entries 0).2.2, (hnLeftVec_three_entries 1).2.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]
      push_cast; ring
    rw [h2, Complex.normSq_ofReal]; ring_nf; rw [hs2]; ring
  have hL_scaled_sq : ∀ (R' : Fin 3 → EuclideanSpace ℂ (Fin 3)) (m : Fin 3),
      Complex.normSq ⟪IsBiorthogonalPair.normalizeLeft R' (hnLeftVec 3 γ) m, α⟫_ℂ =
        Complex.normSq ⟪hnLeftVec 3 γ m, α⟫_ℂ / Complex.normSq ⟪R' m, hnLeftVec 3 γ m⟫_ℂ := by
    intro R' m
    rw [IsBiorthogonalPair.normalizeLeft_apply, inner_smul_left, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_inv, inv_mul_eq_div]
  have hOpt1 : biorthogonalExpectation (hnRightUnitL 3 γ) α H_op = (160 / 259 : ℂ) := by
    have heq := hn_biorthogonalExpectation_eq_of_left_rescale hγ (hnRightUnitL_apply 3 γ) α
    have hw : ∀ m : Fin 3, Complex.normSq ⟪hnRightUnitL 3 γ m, α⟫_ℂ =
        ‖hnRightVec 3 γ m‖ ^ 2 / Complex.normSq ⟪hnLeftVec 3 γ m, hnRightVec 3 γ m⟫_ℂ *
          Complex.normSq ⟪hnLeftVec 3 γ m, α⟫_ℂ := fun m ↦ by
      rw [hnRightUnitL_def]; dsimp only
      have hconj : Complex.normSq ⟪hnRightVec 3 γ m, hnLeftVec 3 γ m⟫_ℂ =
          Complex.normSq ⟪hnLeftVec 3 γ m, hnRightVec 3 γ m⟫_ℂ := by
        rw [← inner_conj_symm, Complex.normSq_conj]
      rw [← IsBiorthogonalPair.normalizeLeft_apply, hL_scaled_sq, hnRightUnitR_apply,
        inner_smul_left, Complex.conj_ofReal, Complex.normSq_mul, Complex.normSq_ofReal, hconj]
      have hnorm_ne : ‖hnRightVec 3 γ m‖ ≠ 0 := norm_ne_zero_iff.mpr (hnRightVec_ne_zero 3 γ m)
      have hlr_ne : Complex.normSq ⟪hnLeftVec 3 γ m, hnRightVec 3 γ m⟫_ℂ ≠ 0 :=
        (Complex.normSq_pos.mpr ((isBiorthogonalPair_hn hγ).inner_self_ne_zero m)).ne'
      field_simp [hnorm_ne, hlr_ne]
    rw [heq, Fin.sum_univ_three, Fin.sum_univ_three, hw 0, hw 1, hw 2, hE0, hE1, hE2, hR0_sq,
      hR1_sq, hR2_sq, hLR0, hLR1, hLR2, hLα0, hLα1, hLα2]
    simp only [Complex.normSq_ofNat, zero_mul, add_zero, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_div]
    rw [show (160 / 259 : ℂ) = ((160 / 259 : ℝ) : ℂ) by norm_num]; congr 1
    ring_nf; rw [hs2]; norm_num
  have hinv := hatanoNelson_basisIndepMetric_invariant hγ ht_pos α
  have hG : metricExpectation (basisIndepMetric (hnRightVec 3 γ) (hnLeftVec 3 γ)) α H_op =
      (160 / 259 : ℂ) := hinv.2.2.2.2.2.2.symm.trans hOpt1
  have hOpt2 : biorthogonalExpectation (hnLeftUnitL 3 γ) α H_op = (1088 / 1655 : ℂ) := by
    have heq := hn_biorthogonalExpectation_eq_of_left_rescale hγ (hnLeftUnitL_apply 3 γ) α
    have hw : ∀ m : Fin 3, Complex.normSq ⟪hnLeftUnitL 3 γ m, α⟫_ℂ =
        Complex.normSq ⟪hnLeftVec 3 γ m, α⟫_ℂ / ‖hnLeftVec 3 γ m‖ ^ 2 := fun m ↦ by
      rw [hnLeftUnitL_apply, inner_smul_left, Complex.conj_ofReal, Complex.normSq_mul,
        Complex.normSq_ofReal]
      have hnorm_ne : ‖hnLeftVec 3 γ m‖ ≠ 0 := norm_ne_zero_iff.mpr (hnLeftVec_ne_zero 3 γ m)
      field_simp [hnorm_ne]
    rw [heq, Fin.sum_univ_three, Fin.sum_univ_three, hw 0, hw 1, hw 2, hE0, hE1, hE2, hL0_sq,
      hL1_sq, hL2_sq, hLα0, hLα1, hLα2]
    simp only [zero_mul, add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_div]
    rw [show (1088 / 1655 : ℂ) = ((1088 / 1655 : ℝ) : ℂ) by norm_num]; congr 1
    ring_nf; rw [hs2]; norm_num
  have hOpt3 : biorthogonalExpectation (hnRandL 3 γ t) α H_op =
      (((800 + 540 * Real.sqrt 2) / (1193 + 300 * Real.sqrt 2) : ℝ) : ℂ) := by
    have heq := hn_biorthogonalExpectation_eq_of_left_rescale hγ (hnRandL_apply 3 γ t) α
    have hw : ∀ m : Fin 3, Complex.normSq ⟪hnRandL 3 γ t m, α⟫_ℂ =
        ‖hnRightVec 3 γ m‖ ^ 2 /
          (t m * Complex.normSq ⟪hnLeftVec 3 γ m, hnRightVec 3 γ m⟫_ℂ) *
          Complex.normSq ⟪hnLeftVec 3 γ m, α⟫_ℂ := fun m ↦ by
      rw [hnRandL_def]; dsimp only
      have hconj : Complex.normSq ⟪hnRightVec 3 γ m, hnLeftVec 3 γ m⟫_ℂ =
          Complex.normSq ⟪hnLeftVec 3 γ m, hnRightVec 3 γ m⟫_ℂ := by
        rw [← inner_conj_symm, Complex.normSq_conj]
      rw [← IsBiorthogonalPair.normalizeLeft_apply, hL_scaled_sq, hnRandR_apply, inner_smul_left,
        Complex.conj_ofReal, Complex.normSq_mul, Complex.normSq_ofReal, div_mul_div_comm,
        Real.mul_self_sqrt (ht_pos m).le, hconj]
      have ht_ne : t m ≠ 0 := (ht_pos m).ne'
      have hnorm_ne : ‖hnRightVec 3 γ m‖ ≠ 0 := norm_ne_zero_iff.mpr (hnRightVec_ne_zero 3 γ m)
      have hlr_ne : Complex.normSq ⟪hnLeftVec 3 γ m, hnRightVec 3 γ m⟫_ℂ ≠ 0 :=
        (Complex.normSq_pos.mpr ((isBiorthogonalPair_hn hγ).inner_self_ne_zero m)).ne'
      field_simp [ht_ne, hnorm_ne, hlr_ne]
    rw [heq, Fin.sum_univ_three, Fin.sum_univ_three, hw 0, hw 1, hw 2, hE0, hE1, hE2, hR0_sq,
      hR1_sq, hR2_sq, hLR0, hLR1, hLR2, hLα0, hLα1, hLα2, show t 0 = 1 / 4 from rfl,
      show t 1 = 1 from rfl, show t 2 = 1 from rfl]
    simp only [Complex.normSq_ofNat, zero_mul, add_zero, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_div]
    congr 1
    have hnum_id :
        (4 * Real.sqrt 2 / 5) * ((25 / 32) / ((1 / 4) * (2 * 2)) * (9 / 2 + 2 * Real.sqrt 2)) +
          (-(4 * Real.sqrt 2 / 5)) * ((25 / 32) / (1 * (2 * 2)) * (9 / 2 - 2 * Real.sqrt 2)) =
          (800 + 540 * Real.sqrt 2) / 256 := by
      ring_nf; rw [hs2]; ring
    have hden_id : (25 / 32) / ((1 / 4) * (2 * 2)) * (9 / 2 + 2 * Real.sqrt 2) +
        (17 / 16) / (1 * (2 * 2)) * 1 + (25 / 32) / (1 * (2 * 2)) * (9 / 2 - 2 * Real.sqrt 2) =
        (1193 + 300 * Real.sqrt 2) / 256 := by
      ring
    have hden0 : 1193 + 300 * Real.sqrt 2 ≠ 0 := by positivity
    rw [hnum_id, hden_id]
    field_simp [hden0]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h12 : (160 / 259 : ℂ) ≠ (1088 / 1655 : ℂ) := by norm_num
  have h13 : (160 / 259 : ℂ) ≠
      (((800 + 540 * Real.sqrt 2) / (1193 + 300 * Real.sqrt 2) : ℝ) : ℂ) := by
    intro heq
    rw [show (160 / 259 : ℂ) = ((160 / 259 : ℝ) : ℂ) by norm_num] at heq
    have hr := Complex.ofReal_inj.mp heq
    have hden : 0 < 1193 + 300 * Real.sqrt 2 := by positivity
    rw [eq_div_iff hden.ne'] at hr; linarith
  have h23 : (1088 / 1655 : ℂ) ≠
      (((800 + 540 * Real.sqrt 2) / (1193 + 300 * Real.sqrt 2) : ℝ) : ℂ) := by
    intro heq
    rw [show (1088 / 1655 : ℂ) = ((1088 / 1655 : ℝ) : ℂ) by norm_num] at heq
    have hr := Complex.ofReal_inj.mp heq
    have hden : 0 < 1193 + 300 * Real.sqrt 2 := by positivity
    rw [eq_div_iff hden.ne'] at hr; linarith
  refine ⟨hγ, ht, hα_ne, hnot_sa, hsp, hmsa, hOpt1, hG, hinv.2.2.2.2.1.trans hG,
    hinv.2.2.2.2.2.1.trans hG, hOpt2, hOpt3, ?_, ?_, ?_⟩
  · rw [hOpt1, hOpt2]; exact h12
  · rw [hOpt1, hOpt3]; exact h13
  · rw [hOpt2, hOpt3]; exact h23

/-- Joint non-vacuity witness demonstrating that the hypotheses of Sections 2.1–2.3, 3.1–3.4, and
4 are simultaneously inhabited on the isospectral non-Hermitian Hatano–Nelson pair `γ₁ = 3 / 5`
and `γ₂ = -3 / 5` on `EuclideanSpace ℂ (Fin 3)`, together with state/observable/Hamiltonian
transfer and the Section 3.4 position-overlap obstruction. -/
theorem joint_nonvacuity_witness :
    let γ₁ : ℝ := 3 / 5
    let γ₂ : ℝ := -(3 / 5)
    let H₁ := hatanoNelsonOp 3 (γ₁ : ℂ)
    let H₂ := hatanoNelsonOp 3 (γ₂ : ℂ)
    let R₁ := hnRightUnitR 3 γ₁
    let L₁ := hnRightUnitL 3 γ₁
    let R₂ := hnRightUnitR 3 γ₂
    let L₂ := hnRightUnitL 3 γ₂
    let G₁ := basisIndepMetric R₁ L₁
    let G₂ := basisIndepMetric R₂ L₂
    let E := hnEigenvalue 3 γ₁
    let α : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    ¬ IsSelfAdjoint H₁ ∧ ¬ IsSelfAdjoint H₂ ∧ H₁ ≠ H₂ ∧
      IsBiorthogonal ℂ L₁ R₁ ∧ IsBiorthogonalPair R₁ L₁ ∧
      IsBiorthogonal ℂ L₂ R₂ ∧ IsBiorthogonalPair R₂ L₂ ∧
      Function.Injective E ∧ (∀ m, (E m).im = 0) ∧
      (∀ m, H₁ (R₁ m) = E m • R₁ m) ∧ (∀ m, H₂ (R₂ m) = E m • R₂ m) ∧
      IsStrictlyPositive G₁ ∧ IsStrictlyPositive G₂ ∧
      IsMetricSelfAdjoint G₁ H₁ ∧ IsMetricSelfAdjoint G₂ H₂ ∧ G₁ ≠ G₂ ∧
      metricExpectation G₁ α H₁ = (160 / 259 : ℂ) ∧
      (metricExpectation G₁ α H₁).im = 0 ∧
      metricExpectation G₁ (R₁ 0) H₁ = E 0 ∧
      biorthogonalExpectation L₁ (R₁ 0) H₁ = E 0 ∧
      (∀ (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂),
        let T := transferEquiv h₁ h₂
        G₁ = InnerProductSpace.pullbackMetric T G₂ ∧
        transferConj h₁ h₂ H₁ = H₂ ∧
        IsMetricSelfAdjoint G₂ (transferConj h₁ h₂ H₁) ∧
        metricExpectation G₂ (T α) H₂ = metricExpectation G₁ α H₁) ∧
      ¬ ∃ g : Fin 3 → ℂ, ∀ k l : Fin 3,
        ⟪EuclideanSpace.single k 1,
            weightedGramOperator L₂ g (EuclideanSpace.single l 1)⟫_ℂ =
          ⟪EuclideanSpace.single k 1, G₁ (EuclideanSpace.single l 1)⟫_ℂ := by
  intro γ₁ γ₂ H₁ H₂ R₁ L₁ R₂ L₂ G₁ G₂ E α
  have hγ₁ : |γ₁| < 1 := by norm_num [γ₁]
  have hγ₂ : |γ₂| < 1 := by norm_num [γ₂]
  have hnsa₁ : ¬ IsSelfAdjoint H₁ := by
    rw [show H₁ = hatanoNelsonOp 3 (γ₁ : ℂ) from rfl,
      isSelfAdjoint_hatanoNelsonOp_iff (by norm_num : 2 ≤ 3) γ₁]
    norm_num [γ₁]
  have hnsa₂ : ¬ IsSelfAdjoint H₂ := by
    rw [show H₂ = hatanoNelsonOp 3 (γ₂ : ℂ) from rfl,
      isSelfAdjoint_hatanoNelsonOp_iff (by norm_num : 2 ≤ 3) γ₂]
    norm_num [γ₂]
  have hH_ne : H₁ ≠ H₂ := fun heq ↦ by
    have hpt := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      T (EuclideanSpace.single 1 1) 0) heq
    simp only [H₁, H₂, hatanoNelsonOp_component] at hpt
    norm_num [γ₁, γ₂] at hpt
  have hbio₁ : IsBiorthogonal ℂ L₁ R₁ := isBiorthogonal_hnRightUnit hγ₁
  have hpair₁ : IsBiorthogonalPair R₁ L₁ := isBiorthogonalPair_hnRightUnit hγ₁
  have hbio₂ : IsBiorthogonal ℂ L₂ R₂ := isBiorthogonal_hnRightUnit hγ₂
  have hpair₂ : IsBiorthogonalPair R₂ L₂ := isBiorthogonalPair_hnRightUnit hγ₂
  have hE_inj : Function.Injective E := hnEigenvalue_injective hγ₁
  have hE_im : ∀ m, (E m).im = 0 := hnEigenvalue_im 3 γ₁
  have hH₁_eig : ∀ m, H₁ (R₁ m) = E m • R₁ m := fun m ↦ by
    rw [show R₁ m = ((‖hnRightVec 3 γ₁ m‖⁻¹ : ℝ) : ℂ) • hnRightVec 3 γ₁ m from
      hnRightUnitR_apply 3 γ₁ m, map_smul, hatanoNelsonOp_hnRightVec hγ₁ m, smul_comm]
  have hH₂_eig : ∀ m, H₂ (R₂ m) = E m • R₂ m := fun m ↦ by
    rw [show R₂ m = ((‖hnRightVec 3 γ₂ m‖⁻¹ : ℝ) : ℂ) • hnRightVec 3 γ₂ m from
      hnRightUnitR_apply 3 γ₂ m, map_smul, hatanoNelsonOp_hnRightVec hγ₂ m,
      show hnEigenvalue 3 γ₂ m = E m from hnEigenvalue_neg 3 γ₁ m, smul_comm]
  have hsp₁ : IsStrictlyPositive G₁ := isStrictlyPositive_basisIndepMetric hpair₁
  have hsp₂ : IsStrictlyPositive G₂ := isStrictlyPositive_basisIndepMetric hpair₂
  have hmsa₁ : IsMetricSelfAdjoint G₁ H₁ :=
    isMetricSelfAdjoint_basisIndepMetric_of_real_eigenvalues hpair₁ H₁ hE_im hH₁_eig
  have hmsa₂ : IsMetricSelfAdjoint G₂ H₂ :=
    isMetricSelfAdjoint_basisIndepMetric_of_real_eigenvalues hpair₂ H₂ hE_im hH₂_eig
  have ht_pos : ∀ m : Fin 3, (0 : ℝ) < ![1, 1, 1] m := fun m ↦ by fin_cases m <;> norm_num
  have hinv₁ := hatanoNelson_basisIndepMetric_invariant hγ₁ ht_pos α
  have hG₁_eq : G₁ = basisIndepMetric (hnRightVec 3 γ₁) (hnLeftVec 3 γ₁) := hinv₁.1
  have hsep := hatanoNelson_finThree_biorthogonalExpectation_separation
  have hmet₁ : metricExpectation G₁ α H₁ = (160 / 259 : ℂ) := by
    rw [hG₁_eq]; exact hsep.2.2.2.2.2.2.2.1
  have hmet₁_im : (metricExpectation G₁ α H₁).im = 0 := by rw [hmet₁]; norm_num
  have heig_exps := metricExpectation_basisIndepMetric_eigenvector hpair₁ H₁ one_ne_zero 0
  have hmet_e0 : metricExpectation G₁ (R₁ 0) H₁ = E 0 := by
    have h1 := heig_exps.1
    rw [one_smul, hH₁_eig 0, inner_smul_right, hbio₁.inner_self 0, mul_one, div_one] at h1
    exact h1
  have hbo_e0 : biorthogonalExpectation L₁ (R₁ 0) H₁ = E 0 := by
    have h2 := heig_exps.2
    rw [one_smul] at h2
    exact h2.symm.trans hmet_e0
  have htrans : ∀ (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂),
      let T := transferEquiv h₁ h₂
      G₁ = InnerProductSpace.pullbackMetric T G₂ ∧
      transferConj h₁ h₂ H₁ = H₂ ∧
      IsMetricSelfAdjoint G₂ (transferConj h₁ h₂ H₁) ∧
      metricExpectation G₂ (T α) H₂ = metricExpectation G₁ α H₁ := by
    intro h₁ h₂ T
    have hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖ := fun n ↦
      (norm_hnRightUnitR 3 γ₁ n).trans (norm_hnRightUnitR 3 γ₂ n).symm
    have hpb : G₁ = InnerProductSpace.pullbackMetric T G₂ :=
      basisIndepMetric_eq_pullbackMetric_of_norm_one h₁ h₂ (norm_hnRightUnitR 3 γ₁)
        (norm_hnRightUnitR 3 γ₂)
    have hconj : transferConj h₁ h₂ H₁ = H₂ :=
      transferConj_hamiltonian h₁ h₂ H₁ H₂ hH₁_eig hH₂_eig
    have hmsa_tr : IsMetricSelfAdjoint G₂ (transferConj h₁ h₂ H₁) := by
      rw [hconj]; exact hmsa₂
    have hmet_tr : metricExpectation G₂ (T α) H₂ = metricExpectation G₁ α H₁ := by
      rw [← hconj]; exact metricExpectation_transferConj h₁ h₂ hnorm α H₁
    exact ⟨hpb, hconj, hmsa_tr, hmet_tr⟩
  have hno_gram : ¬ ∃ g : Fin 3 → ℂ, ∀ k l : Fin 3,
      ⟪EuclideanSpace.single k 1, weightedGramOperator L₂ g (EuclideanSpace.single l 1)⟫_ℂ =
        ⟪EuclideanSpace.single k 1, G₁ (EuclideanSpace.single l 1)⟫_ℂ := by
    refine no_weightedGram_preserving_all_inner_of_not_orthogonal hpair₂ G₁ ⟨0, 1, by decide, ?_⟩
    have hc0 : ((‖hnLeftVec 3 γ₁ 0‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (norm_ne_zero_iff.mpr (hnLeftVec_ne_zero 3 γ₁ 0)))
    have hc1 : ((‖hnLeftVec 3 γ₁ 1‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (norm_ne_zero_iff.mpr (hnLeftVec_ne_zero 3 γ₁ 1)))
    have hR₂0 : R₂ 0 = ((‖hnLeftVec 3 γ₁ 0‖⁻¹ : ℝ) : ℂ) • hnLeftVec 3 γ₁ 0 := by
      rw [show R₂ 0 = ((‖hnRightVec 3 γ₂ 0‖⁻¹ : ℝ) : ℂ) • hnRightVec 3 γ₂ 0 from
        hnRightUnitR_apply 3 γ₂ 0, show γ₂ = -γ₁ from rfl, ← hnLeftVec_eq_hnRightVec_neg]
    have hR₂1 : R₂ 1 = ((‖hnLeftVec 3 γ₁ 1‖⁻¹ : ℝ) : ℂ) • hnLeftVec 3 γ₁ 1 := by
      rw [show R₂ 1 = ((‖hnRightVec 3 γ₂ 1‖⁻¹ : ℝ) : ℂ) • hnRightVec 3 γ₂ 1 from
        hnRightUnitR_apply 3 γ₂ 1, show γ₂ = -γ₁ from rfl, ← hnLeftVec_eq_hnRightVec_neg]
    rw [hR₂0, hR₂1, hG₁_eq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact mul_ne_zero hc0 (mul_ne_zero hc1 hn_finThree_left_G_overlap_ne_zero)
  have hG_ne : G₁ ≠ G₂ := fun heq ↦ hno_gram
    ⟨fun m ↦ ((‖R₂ m‖ ^ 2 / Complex.normSq ⟪L₂ m, R₂ m⟫_ℂ : ℝ) : ℂ), fun k l ↦ by
      rw [← basisIndepMetric_def R₂ L₂]
      exact congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
        ⟪EuclideanSpace.single k 1, M (EuclideanSpace.single l 1)⟫_ℂ) heq.symm⟩
  exact ⟨hnsa₁, hnsa₂, hH_ne, hbio₁, hpair₁, hbio₂, hpair₂, hE_inj, hE_im, hH₁_eig, hH₂_eig,
    hsp₁, hsp₂, hmsa₁, hmsa₂, hG_ne, hmet₁, hmet₁_im, hmet_e0, hbo_e0, htrans, hno_gram⟩

end ConcreteFinThreeWitness

end Papers.arxiv_2212_06004

end
