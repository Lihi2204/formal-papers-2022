module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Di Scala, Martin Sombra, "A note
   on the determinant 308 in Proskuryakov's linear algebra book", arXiv:2201.13225 (v1),
   https://arxiv.org/abs/2201.13225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.KahlerRicci.Einstein
public import PaperLib.Geometry.Complex.ProjectiveSpace
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2201_13225.FubiniStudyRicci

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords
import Mathlib.Tactic.NormNum
import Papers.arxiv_2201_13225.ProskuryakovDeterminant

/-!
# Source Discrepancy Witnesses for `arXiv:2201.13225v1`

Formal counterexamples on genuine carriers for the three typographical/notation discrepancies in
`Proskuryakov308-2022-01-18.tex` (`arXiv:2201.13225v1`):

1. Line 171: overall denominator `(1 + ‖z‖²)` instead of `(1 + ‖z‖²)²` in the displayed matrix `H`.
2. Lines 185–187: including `(1 + ‖z‖²)⁻²` in both `a_i` and `b_i` instead of only `a_i`.
3. Lines 192 & 194: writing Einstein constant `r + 1` instead of `n + 1` on `ℙ^n`.
-/

public section

open scoped ComplexConjugate LinearAlgebra.Projectivization Manifold Matrix

namespace Papers.arxiv_2201_13225

noncomputable section

section PreprintDiscrepancies

/-- The matrix expression displayed at line 171 of `arXiv:2201.13225v1` with overall factor
`(1 + ‖z‖²)⁻¹` instead of `((1 + ‖z‖²) ^ 2)⁻¹`. -/
def preprintDisplayedHermitianMatrix (n : ℕ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ((if i = j then (TauCeti.fsR2 z : ℂ) else 0) - star (z i) * z j) /
      (TauCeti.fsR2 z : ℂ)

/-- Definitional unfolding of `preprintDisplayedHermitianMatrix`. -/
theorem preprintDisplayedHermitianMatrix_def (n : ℕ) (z : Fin n → ℂ) :
    preprintDisplayedHermitianMatrix n z =
      Matrix.of fun i j ↦
        ((if i = j then (TauCeti.fsR2 z : ℂ) else 0) - star (z i) * z j) /
          (TauCeti.fsR2 z : ℂ) := by
  rw [preprintDisplayedHermitianMatrix]

/-- Counterexample showing that at `n = 1` and `z = fun _ ↦ 1`, the displayed matrix at line 171
of `arXiv:2201.13225v1` differs from the actual Wirtinger Hessian
`∂_0 ∂_{0̄} log(1 + ‖z‖²) = 1 / 4` (giving `1 / 2` instead). -/
theorem preprintDisplayedHermitianMatrix_ne_hessian :
    let z : Fin 1 → ℂ := fun _ ↦ 1
    preprintDisplayedHermitianMatrix 1 z 0 0 ≠
      TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin 1)) 0
        (TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin 1)) 0
          (fun w ↦ (fubiniStudyPotential 1 w : ℂ))) z := by
  intro z
  rw [wirtingerDel_wirtingerDelBar_fubiniStudyPotential, preprintDisplayedHermitianMatrix_def,
    fubiniStudyHermitianMatrix_apply, Matrix.of_apply]
  have hr2 : (TauCeti.fsR2 z : ℂ) = 2 := by
    simp [TauCeti.fsR2_def, z]
    norm_num
  rw [hr2]
  simp [z]
  norm_num

/-- Counterexample showing that the specialization `b_i = z_i / (1 + ‖z‖²)²` printed at lines
185–187 of `arXiv:2201.13225v1` does not match `fubiniStudyHermitianMatrix` and yields a different
determinant at `n = 2`, `z = ![1, 1]` (`323/6561` vs the actual `1/27 = (1 + ‖z‖²)⁻³`). -/
theorem preprintSpecialization_ne_fubiniStudyHermitianMatrix :
    let z : Fin 2 → ℂ := ![1, 1]
    let x : Fin 2 → ℂ := fun i ↦
      ((TauCeti.fsR2 z : ℂ) - star (z i) * z i) / (TauCeti.fsR2 z : ℂ) ^ 2
    let a : Fin 2 → ℂ := fun i ↦ -star (z i) / (TauCeti.fsR2 z : ℂ) ^ 2
    let bPreprint : Fin 2 → ℂ := fun i ↦ z i / (TauCeti.fsR2 z : ℂ) ^ 2
    (proskuryakovMatrix x a bPreprint).det ≠ (fubiniStudyHermitianMatrix 2 z).det := by
  intro z x a bPreprint
  have hr2 : (TauCeti.fsR2 z : ℂ) = 3 := by
    simp [TauCeti.fsR2_def, Fin.sum_univ_two, z]
    norm_num
  have hdet_pre : (proskuryakovMatrix x a bPreprint).det = (323 / 6561 : ℂ) := by
    rw [det_proskuryakovMatrix]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [Fin.prod_univ_two, Fin.isValue, Fin.sum_univ_two, h0, h1,
      Finset.prod_singleton]
    simp only [x, a, bPreprint, hr2, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdet_fs : (fubiniStudyHermitianMatrix 2 z).det = (1 / 27 : ℂ) := by
    rw [det_fubiniStudyHermitianMatrix, hr2]
    norm_num
  rw [hdet_pre, hdet_fs]
  norm_num

/-- Sharpness witness for the typo `r + 1` instead of `n + 1` at lines 192 & 194 of
`arXiv:2201.13225v1`: on `ℙ^n` (`n ≥ 1`), `TauCeti.fubiniStudyKahlerForm n` is Kähler–Einstein
only for constant `n + 1`, so any `r ≠ n` fails `(r + 1)`-Einsteinness. -/
theorem not_isKahlerEinstein_of_ne_nat_add_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ≠ (n : ℝ)) :
    ¬ PaperLib.Geometry.Complex.IsKahlerEinstein
        (TauCeti.isKahler_fubiniStudyKahlerForm n) (r + 1) := by
  intro hKE
  have hKE_n := isKahlerEinstein_fubiniStudyKahlerForm n
  rw [PaperLib.Geometry.Complex.isKahlerEinstein_iff] at hKE hKE_n
  let p := TauCeti.fubiniStudyBasepoint n
  let v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p :=
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (Projectivization.affineChart (K := ℂ) 0).symm 0
      ((NormedSpace.fromTangentSpace (0 : Fin n → ℂ)).symm (Pi.single ⟨0, hn⟩ (1 : ℂ)))
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
    (ℙ ℂ (Fin (n + 1) → ℂ))
  have hdiff : ((r + 1) • TauCeti.fubiniStudyKahlerForm n).eval₂ p v (J p v) =
      (((n : ℝ) + 1) • TauCeti.fubiniStudyKahlerForm n).eval₂ p v (J p v) := by
    rw [← hKE, hKE_n]
  have hv_ne : v ≠ 0 := by
    have hloc := (TauCeti.isLocalDiffeomorph_affineChart_symm (d := n) 0).restrictScalars ℝ 0
    have hinj := (hloc.isInvertible_mfderiv (by simp)).injective
    intro hv0
    have h0 := (injective_iff_map_eq_zero _).mp hinj _ hv0
    have h1 := congrArg (fun x ↦
      NormedSpace.fromTangentSpace (0 : Fin n → ℂ) x ⟨0, hn⟩) h0
    simp at h1
  have hpos : 0 < (TauCeti.fubiniStudyKahlerForm n).eval₂ p v (J p v) :=
    TauCeti.SmoothTwoForm.tames_iff.mp (TauCeti.isKahler_fubiniStudyKahlerForm n).tames p v hv_ne
  rw [TauCeti.SmoothForm.eval₂_smul, TauCeti.SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul]
    at hdiff
  have hcoeff : r + 1 = (n : ℝ) + 1 := mul_right_cancel₀ hpos.ne' hdiff
  exact hr (add_right_cancel hcoeff)

end PreprintDiscrepancies

end

end Papers.arxiv_2201_13225
