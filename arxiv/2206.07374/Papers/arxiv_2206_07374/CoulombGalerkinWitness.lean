module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.CentrifugalDefs
public import Papers.arxiv_2206_07374.CoulombChargeDefs
public import Papers.arxiv_2206_07374.MatrixCalculus

import Papers.arxiv_2206_07374.CoulombMatrix
import Papers.arxiv_2206_07374.ShortRangeProjection
import Papers.arxiv_2206_07374.ThreeBodyWitness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Three-Body Coulomb $S^5$-Galerkin Non-Vacuity Witness

Formalization under standard Lean axioms of the unconditional non-vacuity witness for the
$S^5$-Galerkin three-body Coulomb Schrödinger projection
`threeBodyCoulomb_eq_coulombMatrixResidual` on the non-commuting two-channel system
(`c = ![1, 0, 0]`, degrees `0` and `2`), from Section 3 of S. L. Yakovlev, *Wave function
asymptotics for scattering of three particles with Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `exists_nonzero_threeBodyCoulomb_galerkin_solution`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 231–277, 369–376):
  - Non-vacuity witness for `Eq. CCE-Matr` (`threeBodyCoulomb_eq_coulombMatrixResidual`) on the
    non-commuting two-channel three-body Coulomb system:
    `exists_nonzero_threeBodyCoulomb_galerkin_solution`.
-/

public section

noncomputable section

open Filter MeasureTheory

namespace Papers.arxiv_2206_07374

/-- Unconditional non-vacuity witness for the $S^5$-Galerkin three-body Coulomb matrix reduction
`threeBodyCoulomb_eq_coulombMatrixResidual`: on the non-commuting two-channel three-body Coulomb
system (`c = ![1, 0, 0]`, degrees `0` and `2`), for every `P > 0` and `R > 0`, there exists a
smooth matrix function `F : ℝ → Matrix (Fin 2) (Fin 2) ℂ` with `F R = 1 ≠ 0` satisfying every
$S^5$-Galerkin orthogonality hypothesis of `threeBodyCoulomb_eq_coulombMatrixResidual` and hence
`coulombMatrixResidual C L P F R = 0`. -/
theorem exists_nonzero_threeBodyCoulomb_galerkin_solution {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    ∃ (modes : Fin 2 → ℕ) (deg : Fin 2 → ℕ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      Function.Injective modes ∧
      (∀ i : Fin 2, completeHypersphericalHarmonics.deg (modes i) = deg i) ∧
      coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
          (![(1 : ℝ), 0, 0]) modes * centrifugalMatrix deg ≠
        centrifugalMatrix deg *
          coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
            (![(1 : ℝ), 0, 0]) modes ∧
      F R = 1 ∧ (∀ i j : Fin 2, ContDiffAt ℝ 2 (fun r ↦ F r i j) R) ∧
      (∀ i j : Fin 2, ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y (modes i) u) *
        (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential (![(1 : ℝ), 0, 0]))
            (hypersphericalWave completeHypersphericalHarmonics (Finset.image modes Finset.univ)
              (fun K r ↦ if h : ∃ l : Fin 2, modes l = K then F r h.choose j else 0) P)
            (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 *
            hypersphericalWave completeHypersphericalHarmonics (Finset.image modes Finset.univ)
              (fun K r ↦ if h : ∃ l : Fin 2, modes l = K then F r h.choose j else 0) P
              (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0) ∧
      coulombMatrixResidual
        (coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
          (![(1 : ℝ), 0, 0]) modes)
        (centrifugalMatrix deg) P F R = 0 := by
  obtain ⟨K₀, K₁, _, _, hK_ne, hrest⟩ :=
    exists_noncommuting_threeBody_coulomb_twoChannel
  dsimp only at hrest
  rcases hrest with ⟨_, hcomm, _⟩
  let modes : Fin 2 → ℕ := ![K₀, K₁]
  have hmodes : Function.Injective modes := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa [modes] using hij) hK_ne
    · exact absurd (by simpa [modes] using hij.symm) hK_ne
    · rfl
  let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
  let c : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
  let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics c modes
  let L := centrifugalMatrix deg
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    -(P : ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (R : ℂ)⁻¹ • C + ((R : ℂ) ^ 2)⁻¹ • L
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun r ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (((r - R) ^ 2 / 2 : ℝ) : ℂ) • M
  have hFR : F R = 1 := by simp [F]
  have hdeg_eq : ∀ i : Fin 2, completeHypersphericalHarmonics.deg (modes i) = deg i := fun _ ↦ rfl
  have hcomm' : C * L ≠ L * C := by simpa [C, c, L, deg, modes] using hcomm
  have hF_cd : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun r ↦ F r i j) R := fun i j ↦ by
    have hq : ContDiff ℝ 2 (fun r : ℝ ↦
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) +
          ((((r - R) ^ 2 / 2 : ℝ) : ℂ) * M i j)) :=
      contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp
          (((contDiff_id.sub contDiff_const).pow 2).div_const 2)).mul contDiff_const)
    exact (hq.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      simp [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul])
  have hF_deriv2 : ∀ i j : Fin 2, deriv (deriv (fun r ↦ F r i j)) R = M i j := fun i j ↦ by
    have hd1 : deriv (fun r ↦ F r i j) = fun r : ℝ ↦ ((r - R : ℝ) : ℂ) * M i j := by
      ext r
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - R) ^ 2 / 2) (r - R) r := by
        have hsub : HasDerivAt (fun t : ℝ ↦ t - R) 1 r := (hasDerivAt_id r).sub_const R
        simpa [mul_comm, mul_div_cancel_left₀] using (hsub.pow 2).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) +
          (((t - R) ^ 2 / 2 : ℝ) : ℂ) * M i j) (((r - R : ℝ) : ℂ) * M i j) r := by
        simpa using (h1.ofReal_comp.mul_const (M i j)).const_add
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul])).deriv
    rw [hd1]
    have h3 : HasDerivAt (fun t : ℝ ↦ ((t - R : ℝ) : ℂ) * M i j) (M i j) R := by
      simpa using (((hasDerivAt_id R).sub_const R).ofReal_comp).mul_const (M i j)
    exact h3.deriv
  have hGal : ∀ i j : Fin 2, ∫ u : HyperSphere,
      star (completeHypersphericalHarmonics.Y (modes i) u) *
      (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential c)
          (hypersphericalWave completeHypersphericalHarmonics (Finset.image modes Finset.univ)
            (fun K r ↦ if h : ∃ l : Fin 2, modes l = K then F r h.choose j else 0) P)
          (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 *
          hypersphericalWave completeHypersphericalHarmonics (Finset.image modes Finset.univ)
            (fun K r ↦ if h : ∃ l : Fin 2, modes l = K then F r h.choose j else 0) P
            (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0 := fun i j ↦ by
    let S : Finset ℕ := Finset.image modes Finset.univ
    let ψ : ℕ → ℝ → ℂ := fun K r ↦ if h : ∃ l : Fin 2, modes l = K then F r h.choose j else 0
    have hψ_eq : ∀ l : Fin 2, ψ (modes l) = fun r ↦ F r l j := fun l ↦ by
      ext r; dsimp [ψ]; split_ifs with h
      · exact congrArg (fun l' ↦ F r l' j) (hmodes h.choose_spec)
      · exact (h ⟨l, rfl⟩).elim
    have hψ_cd : ∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R := fun K' hK' ↦ by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hK'; rw [hψ_eq l]; exact hF_cd l j
    have hV : Integrable (fun u : HyperSphere ↦
        threeBodyPotential canonicalJacobiFrame (coulombPairPotential c) (R • (u : ConfigSpace)))
        hyperSphereMeasure := by
      have hpot_eq : (fun u : HyperSphere ↦
          threeBodyPotential canonicalJacobiFrame (coulombPairPotential c)
            (R • (u : ConfigSpace))) =
          fun u : HyperSphere ↦ threeBodyCoulombPotential canonicalJacobiFrame c
            (R • (u : ConfigSpace)) :=
        funext fun u ↦ (threeBodyCoulombPotential_def canonicalJacobiFrame c _).symm
      rw [hpot_eq]
      exact integrable_threeBodyCoulombPotential_on_sphere canonicalJacobiFrame c hR
    have hcongr : (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y (modes i) u) *
          (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential c)
              (hypersphericalWave completeHypersphericalHarmonics S ψ P) (R • (u : ConfigSpace)) -
            (P : ℂ) ^ 2 *
              hypersphericalWave completeHypersphericalHarmonics S ψ P (R • (u : ConfigSpace)))
          ∂hyperSphereMeasure) =
        ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y (modes i) u) *
          (-Laplacian.laplacian (hypersphericalWave completeHypersphericalHarmonics S ψ P)
              (R • (u : ConfigSpace)) +
            (threeBodyPotential canonicalJacobiFrame (coulombPairPotential c)
                (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
              hypersphericalWave completeHypersphericalHarmonics S ψ P (R • (u : ConfigSpace)))
          ∂hyperSphereMeasure :=
      integral_congr_ae (Eventually.of_forall fun u ↦ by
        dsimp only; rw [threeBodyHamiltonian_def]; ring)
    rw [hcongr, integral_star_Y_mul_schrodinger_eq completeHypersphericalHarmonics S ψ
        (threeBodyPotential canonicalJacobiFrame (coulombPairPotential c)) hP hR hψ_cd hV
        (Finset.mem_image_of_mem modes (Finset.mem_univ i)), hψ_eq i, hF_deriv2 i j]
    have hsum : ∑ K' ∈ S, channelPotential completeHypersphericalHarmonics
          (threeBodyPotential canonicalJacobiFrame (coulombPairPotential c)) (modes i) K' R *
          ψ K' R = (R : ℂ)⁻¹ * C i j := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hmodes hab)]
      have hterm : ∀ l : Fin 2, channelPotential completeHypersphericalHarmonics
            (threeBodyPotential canonicalJacobiFrame (coulombPairPotential c))
            (modes i) (modes l) R * ψ (modes l) R =
          (R : ℂ)⁻¹ * C i l * (1 : Matrix (Fin 2) (Fin 2) ℂ) l j := fun l ↦ by
        rw [hψ_eq l]; dsimp only
        have hpot_eq : threeBodyPotential canonicalJacobiFrame (coulombPairPotential c) =
            threeBodyCoulombPotential canonicalJacobiFrame c :=
          funext fun X ↦ (threeBodyCoulombPotential_def canonicalJacobiFrame c X).symm
        rw [hpot_eq, channelPotential_threeBodyCoulombPotential _ _ _ _ _ hR]
        simp only [hFR, C, coulombChargeMatrix_apply]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
      have h1 : ∑ l : Fin 2, (R : ℂ)⁻¹ * C i l * (1 : Matrix (Fin 2) (Fin 2) ℂ) l j =
          ((R : ℂ)⁻¹ • C * (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
        simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h1, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [hsum]; dsimp only; rw [hFR]
    have hMij : M i j = -(P : ℂ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (R : ℂ)⁻¹ * C i j + ((R : ℂ) ^ 2)⁻¹ * L i j := by
      simp [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hLij : L i j = (((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
      by_cases hij : i = j
      · subst hij; simp [L]
      · simp [L, centrifugalMatrix_apply_ne deg hij, Matrix.one_apply_ne hij]
    rw [hMij, hLij, hdeg_eq i, div_eq_mul_inv]
    ring
  have hGal' : ∀ i j : Fin 2, ∫ u : HyperSphere,
      star (completeHypersphericalHarmonics.Y (modes i) u) *
      (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential c)
          (hypersphericalWave completeHypersphericalHarmonics (Finset.image modes Finset.univ)
            (fun K r ↦ @dite ℂ (∃ l : Fin 2, modes l = K) Fintype.decidableExistsFintype
              (fun h ↦ F r h.choose j) (fun _ ↦ 0)) P)
          (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 *
          hypersphericalWave completeHypersphericalHarmonics (Finset.image modes Finset.univ)
            (fun K r ↦ @dite ℂ (∃ l : Fin 2, modes l = K) Fintype.decidableExistsFintype
              (fun h ↦ F r h.choose j) (fun _ ↦ 0)) P
            (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0 := fun i j ↦ by
    have heq :
        (fun K r ↦ @dite ℂ (∃ l : Fin 2, modes l = K) Fintype.decidableExistsFintype
          (fun h ↦ F r h.choose j) (fun _ ↦ 0)) =
        (fun K r ↦ if h : ∃ l : Fin 2, modes l = K then F r h.choose j else 0) := by
      ext K r
      by_cases h : ∃ l : Fin 2, modes l = K <;> simp [h]
    rw [heq]
    exact hGal i j
  have hres := threeBodyCoulomb_eq_coulombMatrixResidual canonicalJacobiFrame
    completeHypersphericalHarmonics c modes hmodes deg hdeg_eq F hP hR hF_cd hGal'
  exact ⟨modes, deg, F, hmodes, hdeg_eq, hcomm', hFR, hF_cd, hGal, hres⟩

end Papers.arxiv_2206_07374
