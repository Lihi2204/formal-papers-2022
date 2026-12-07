module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v3), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.Defs
public import Papers.arxiv_2212_07529.SymmetryReduction
public import Papers.arxiv_2212_07529.AntiunitaryTheory
public import Papers.arxiv_2212_07529.HomotopyReduction
public import Papers.arxiv_2212_07529.HomotopySimple
public import Papers.arxiv_2212_07529.HomotopyWinding
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unit-Cell Gauge Permutations and Altland–Zirnbauer Pfaffian Comparison

This module formalizes Section 5 (`main.tex:828–840`) and Appendix B (`\label{app:Zirnbauer}`,
`main.tex:1066–1105`) of Avron and Turner's *Homotopy of periodic two by two matrices*
(`arXiv:2212.07529v3`):

- **Section 5 (Unit-cell gauge transformations)**:
  The `k`-dependent gauge transformation `gaugeConjLoop ℓ H` (`H(k) ↦ G_k^ℓ H(k) G_k^{-ℓ}`)
  matches real-space unit-cell shift `gaugeShiftLattice ℓ`, preserves gappedness as well as
  `.bondRefl`, `.chiral`, `.cPlus`, and `.cPlusAndThetaPlus`, fixes `σ_z`, sends `σ_x ↦ R_ℓ` and
  `R_n ↦ R_{n+ℓ}`, and induces the bijection `gaugePermuteBondRefl ℓ` acting on `(s₀, s_π)` by
  `(s₀, (-1)^ℓ * s_π)`, exchanging `[±σ_x] ↔ [±R_1]` when `Odd ℓ` and fixing all four classes
  when `Even ℓ`.
- **Appendix B (Pfaffian index & 10-class Altland–Zirnbauer comparison)**:
  General `2m × 2m` Pfaffian theorem for Hermitian particle-hole symmetric matrices
  `H = -H^*` (`C_+ = 1 ∘ *`): `M := (-i) • H` is real and alternating (`Matrix.IsAlternating`),
  `Pf(M)^2 = (-1)^m det H`, `Pf(M) ≠ 0` when `IsUnit H.det`, and `sgn Pf(M) ∈ ℤˣ` is invariant
  along continuous invertible Hermitian `C_+`-symmetric paths. In `2 × 2`, unitary conjugation by
  `phBasisChange := !![1, 0; 0, -I]` transforms `C_+ = σ_z ∘ *` to `C_+ = 1 ∘ *` and identifies
  `Pf((-i) W H W†)` with `blochVec H 0`, explaining the weak `ℤ₂` factor in `D*` and `BDI*`.
  Finally, all ten `AZClass`es are classified, including `Θ_-` emptiness for `DIII†`, `AII†`, `CII†`
  (even for general antisymmetric unitaries) and the Table 2 Case-1 correction for `CI`.

## Formalization Notes

In Table 2 (`\label{app:Zirnbauer}`, `main.tex:1100`) as in Table 1, class `CI` (`C_- ∧ Θ_+`)
lists `{σ_y}`, which fails `Θ_+`. `table2_CI_sigmaY_erratum_and_repaired_sigmaZ` records
the disproof and repaired single class `{σ_z}`.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex

/-! ### Section 5: Unit-cell gauge transformation `G_k^ℓ` and class permutations -/

/-- Unit-cell gauge transformation `H(z) ↦ G(z)^ℓ H(z) G(z)^{-ℓ}` on continuous Bloch loops. -/
noncomputable def gaugeConjLoop (ℓ : ℤ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    C(Circle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun z := gaugeMatrix z ^ ℓ * H z * star (gaugeMatrix z ^ ℓ)
  continuous_toFun := by
    simp_rw [gaugeMatrix_zpow, star_gaugeMatrix]
    exact ((continuous_gaugeMatrix.comp (continuous_zpow ℓ)).mul H.continuous).mul
      (continuous_gaugeMatrix.comp (continuous_zpow ℓ).inv)

@[simp]
theorem gaugeConjLoop_apply (ℓ : ℤ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) (z : Circle) :
    gaugeConjLoop ℓ H z = gaugeMatrix z ^ ℓ * H z * star (gaugeMatrix z ^ ℓ) := by
  unfold gaugeConjLoop; rfl

/-- Shifting the real-space unit cell by `ℓ` induces `gaugeConjLoop ℓ` on `blochMatrix`. -/
theorem gaugeConjLoop_blochMatrix (ℓ : ℤ) (H : LatticeHamiltonian) :
    blochMatrix (gaugeShiftLattice ℓ H) = gaugeConjLoop ℓ (blochMatrix H) :=
  ContinuousMap.ext fun z ↦ blochMatrix_gaugeShiftLattice ℓ H z

@[simp]
theorem gaugeConjLoop_zero (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    gaugeConjLoop 0 H = H := by
  ext z; simp

theorem gaugeConjLoop_add (ℓ₁ ℓ₂ : ℤ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    gaugeConjLoop (ℓ₁ + ℓ₂) H = gaugeConjLoop ℓ₁ (gaugeConjLoop ℓ₂ H) := by
  ext z
  simp only [gaugeConjLoop_apply, gaugeMatrix_zpow, _root_.zpow_add, gaugeMatrix_mul,
    star_mul, Matrix.mul_assoc]

@[simp]
theorem gaugeConjLoop_neg (ℓ : ℤ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    gaugeConjLoop ℓ (-H) = -gaugeConjLoop ℓ H := by
  ext z; simp

@[simp]
theorem gaugeConjLoop_smul (ℓ : ℤ) (c : ℂ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    gaugeConjLoop ℓ (c • H) = c • gaugeConjLoop ℓ H := by
  ext z; simp

/-- Gauge conjugation preserves Hermiticity pointwise. -/
theorem isHermitian_gaugeConjLoop_iff (ℓ : ℤ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (z : Circle) : (gaugeConjLoop ℓ H z).IsHermitian ↔ (H z).IsHermitian := by
  rw [gaugeConjLoop_apply, gaugeMatrix_zpow]
  exact isHermitian_conj_unitary_iff (gaugeMatrix_mem_unitaryGroup (z ^ ℓ))

/-- Gauge conjugation preserves the gapped Bloch loop condition. -/
theorem isGappedBlochLoop_gaugeConjLoop_iff (ℓ : ℤ) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    IsGappedBlochLoop (gaugeConjLoop ℓ H) ↔ IsGappedBlochLoop H := by
  simp only [isGappedBlochLoop_def]
  refine forall_congr' fun z ↦ ?_
  rw [gaugeConjLoop_apply, gaugeMatrix_zpow]
  exact isGappedHermitian_unitary_conj_iff (gaugeMatrix_mem_unitaryGroup (z ^ ℓ))

@[simp]
theorem gaugeConjLoop_const_sigmaZ (ℓ : ℤ) :
    gaugeConjLoop ℓ (constBlochLoop sigmaZ) = constBlochLoop sigmaZ := by
  ext z i j
  rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix]
  simp only [constBlochLoop_apply, Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply,
    sigmaZ_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · suffices ((z : ℂ) ^ ℓ) * ((z : ℂ) ^ ℓ)⁻¹ = 1 by simpa using this
    exact mul_inv_cancel₀ (zpow_ne_zero ℓ (Circle.coe_ne_zero z))

@[simp]
theorem gaugeConjLoop_const_sigmaX (ℓ : ℤ) :
    gaugeConjLoop ℓ (constBlochLoop sigmaX) = windingMatrix ℓ := by
  ext z i j
  rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix]
  simp only [constBlochLoop_apply, windingMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
    gaugeMatrix_apply, sigmaX_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem gaugeConjLoop_windingMatrix (ℓ n : ℤ) :
    gaugeConjLoop ℓ (windingMatrix n) = windingMatrix (n + ℓ) := by
  ext z i j
  rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix]
  simp only [windingMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · simp
  · suffices ((z : ℂ) ^ n)⁻¹ * ((z : ℂ) ^ ℓ)⁻¹ = (z : ℂ) ^ (-ℓ + -n) by simpa using this
    rw [← _root_.zpow_neg (z : ℂ) n, ← _root_.zpow_neg (z : ℂ) ℓ,
      ← _root_.zpow_add₀ (Circle.coe_ne_zero z), add_comm]
  · suffices (z : ℂ) ^ ℓ * (z : ℂ) ^ n = (z : ℂ) ^ (n + ℓ) by simpa using this
    rw [mul_comm, ← _root_.zpow_add₀ (Circle.coe_ne_zero z)]
  · simp

theorem gaugeConjLoop_smul_windingMatrix (ℓ : ℤ) (s : ℤˣ) (n : ℤ) :
    gaugeConjLoop ℓ ((s : ℂ) • windingMatrix n) = (s : ℂ) • windingMatrix (n + ℓ) := by
  rw [gaugeConjLoop_smul, gaugeConjLoop_windingMatrix]

private lemma unitary_conj_eq_iff {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    U * A * star U = U * B * star U ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    A = (star U * U) * A * (star U * U) := by rw [hL, one_mul, mul_one]
    _ = star U * (U * A * star U) * U := by simp only [Matrix.mul_assoc]
    _ = star U * (U * B * star U) * U := by rw [h]
    _ = (star U * U) * B * (star U * U) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hL, one_mul, mul_one]

private lemma sigmaX_conj_gaugeMatrix (w : Circle) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaX * (gaugeMatrix w⁻¹ * A * gaugeMatrix w) * sigmaX =
      gaugeMatrix w * (sigmaX * A * sigmaX) * star (gaugeMatrix w) := by
  rw [star_gaugeMatrix]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, sigmaX_apply, gaugeMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [Circle.coe_ne_zero w]

private lemma sigmaZ_mul_gaugeMatrix (w : Circle) :
    sigmaZ * gaugeMatrix w = gaugeMatrix w * sigmaZ := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, sigmaZ_apply, gaugeMatrix_apply,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma map_star_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma map_star_gaugeMatrix_inv (w : Circle) :
    (gaugeMatrix w⁻¹).map star = gaugeMatrix w := by
  ext i j
  simp only [Matrix.map_apply, gaugeMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [(Circle.coe_inv_eq_conj w).symm]

private lemma map_star_gaugeMatrix (w : Circle) :
    (gaugeMatrix w).map star = gaugeMatrix w⁻¹ := by
  simpa using map_star_gaugeMatrix_inv w⁻¹

/-- Bond-reflection symmetry `B` is preserved under unit-cell gauge conjugation `G_k^ℓ`. -/
theorem satisfiesSymmetry_bondRefl_gaugeConjLoop_iff (ℓ : ℤ)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .bondRefl (gaugeConjLoop ℓ H) ↔ SatisfiesSymmetry .bondRefl H := by
  rw [satisfiesSymmetry_bondRefl, satisfiesSymmetry_bondRefl]
  refine forall_congr' fun z ↦ ?_
  have hRHS : sigmaX * gaugeConjLoop ℓ H z⁻¹ * sigmaX =
      gaugeMatrix (z ^ ℓ) * (sigmaX * H z⁻¹ * sigmaX) * star (gaugeMatrix (z ^ ℓ)) := by
    rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix, _root_.inv_zpow, inv_inv]
    exact sigmaX_conj_gaugeMatrix (z ^ ℓ) (H z⁻¹)
  rw [hRHS, gaugeConjLoop_apply, gaugeMatrix_zpow]
  exact unitary_conj_eq_iff (gaugeMatrix_mem_unitaryGroup (z ^ ℓ)) _ _

/-- Chiral symmetry `C_+ ∘ Θ_+` is preserved under unit-cell gauge conjugation `G_k^ℓ`. -/
theorem satisfiesSymmetry_chiral_gaugeConjLoop_iff (ℓ : ℤ)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .chiral (gaugeConjLoop ℓ H) ↔ SatisfiesSymmetry .chiral H := by
  rw [satisfiesSymmetry_chiral, satisfiesSymmetry_chiral]
  refine forall_congr' fun z ↦ ?_
  have hRHS : -(sigmaZ * gaugeConjLoop ℓ H z * sigmaZ) =
      gaugeMatrix (z ^ ℓ) * (-(sigmaZ * H z * sigmaZ)) * star (gaugeMatrix (z ^ ℓ)) := by
    rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix]
    calc
      -(sigmaZ * (gaugeMatrix (z ^ ℓ) * H z * gaugeMatrix (z ^ ℓ)⁻¹) * sigmaZ)
        = -((sigmaZ * gaugeMatrix (z ^ ℓ)) * H z * (gaugeMatrix (z ^ ℓ)⁻¹ * sigmaZ)) := by
          simp only [Matrix.mul_assoc]
      _ = -((gaugeMatrix (z ^ ℓ) * sigmaZ) * H z * (sigmaZ * gaugeMatrix (z ^ ℓ)⁻¹)) := by
          rw [sigmaZ_mul_gaugeMatrix, sigmaZ_mul_gaugeMatrix]
      _ = gaugeMatrix (z ^ ℓ) * (-(sigmaZ * H z * sigmaZ)) * gaugeMatrix (z ^ ℓ)⁻¹ := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [hRHS, gaugeConjLoop_apply, gaugeMatrix_zpow]
  exact unitary_conj_eq_iff (gaugeMatrix_mem_unitaryGroup (z ^ ℓ)) _ _

/-- Time-reversal symmetry `Θ_+` is preserved under unit-cell gauge conjugation `G_k^ℓ`. -/
theorem satisfiesSymmetry_thetaPlus_gaugeConjLoop_iff (ℓ : ℤ)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .thetaPlus (gaugeConjLoop ℓ H) ↔ SatisfiesSymmetry .thetaPlus H := by
  rw [satisfiesSymmetry_thetaPlus, satisfiesSymmetry_thetaPlus]
  refine forall_congr' fun z ↦ ?_
  have hRHS : (gaugeConjLoop ℓ H z⁻¹).map star =
      gaugeMatrix (z ^ ℓ) * (H z⁻¹).map star * star (gaugeMatrix (z ^ ℓ)) := by
    rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix, _root_.inv_zpow, inv_inv]
    simp only [map_star_mul, map_star_gaugeMatrix, inv_inv, star_gaugeMatrix]
  rw [hRHS, gaugeConjLoop_apply, gaugeMatrix_zpow]
  exact unitary_conj_eq_iff (gaugeMatrix_mem_unitaryGroup (z ^ ℓ)) _ _

/-- Particle-hole symmetry `C_+` is preserved under unit-cell gauge conjugation `G_k^ℓ`. -/
theorem satisfiesSymmetry_cPlus_gaugeConjLoop_iff (ℓ : ℤ)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .cPlus (gaugeConjLoop ℓ H) ↔ SatisfiesSymmetry .cPlus H := by
  rw [satisfiesSymmetry_cPlus, satisfiesSymmetry_cPlus]
  refine forall_congr' fun z ↦ ?_
  have hRHS : -(sigmaZ * (gaugeConjLoop ℓ H z⁻¹).map star * sigmaZ) =
      gaugeMatrix (z ^ ℓ) * (-(sigmaZ * (H z⁻¹).map star * sigmaZ)) *
        star (gaugeMatrix (z ^ ℓ)) := by
    rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix, _root_.inv_zpow, inv_inv]
    simp only [map_star_mul, map_star_gaugeMatrix, inv_inv]
    calc
      -(sigmaZ * (gaugeMatrix (z ^ ℓ) * (H z⁻¹).map star * gaugeMatrix (z ^ ℓ)⁻¹) * sigmaZ)
        = -((sigmaZ * gaugeMatrix (z ^ ℓ)) * (H z⁻¹).map star *
            (gaugeMatrix (z ^ ℓ)⁻¹ * sigmaZ)) := by simp only [Matrix.mul_assoc]
      _ = -((gaugeMatrix (z ^ ℓ) * sigmaZ) * (H z⁻¹).map star *
            (sigmaZ * gaugeMatrix (z ^ ℓ)⁻¹)) := by
          rw [sigmaZ_mul_gaugeMatrix, sigmaZ_mul_gaugeMatrix]
      _ = gaugeMatrix (z ^ ℓ) * (-(sigmaZ * (H z⁻¹).map star * sigmaZ)) *
            star (gaugeMatrix (z ^ ℓ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, star_gaugeMatrix]
  rw [hRHS, gaugeConjLoop_apply, gaugeMatrix_zpow]
  exact unitary_conj_eq_iff (gaugeMatrix_mem_unitaryGroup (z ^ ℓ)) _ _

/-- Composite symmetry `C_+ ∧ Θ_+` is preserved under unit-cell gauge conjugation `G_k^ℓ`. -/
theorem satisfiesSymmetry_cPlusAndThetaPlus_gaugeConjLoop_iff (ℓ : ℤ)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .cPlusAndThetaPlus (gaugeConjLoop ℓ H) ↔
      SatisfiesSymmetry .cPlusAndThetaPlus H := by
  rw [satisfiesSymmetry_cPlusAndThetaPlus, satisfiesSymmetry_cPlusAndThetaPlus,
    satisfiesSymmetry_cPlus_gaugeConjLoop_iff, satisfiesSymmetry_thetaPlus_gaugeConjLoop_iff]

private lemma gappedSymmHomotopic_gaugeConjLoop {S : SymmetryClass} (ℓ : ℤ)
    (hPres : ∀ H, SatisfiesSymmetry S (gaugeConjLoop ℓ H) ↔ SatisfiesSymmetry S H)
    {H₀ H₁ : GappedSymmLoop S} (h : GappedSymmHomotopic S H₀ H₁)
    (G₀ G₁ : GappedSymmLoop S) (hG₀ : G₀.toContinuousMap = gaugeConjLoop ℓ H₀.toContinuousMap)
    (hG₁ : G₁.toContinuousMap = gaugeConjLoop ℓ H₁.toContinuousMap) :
    GappedSymmHomotopic S G₀ G₁ := by
  obtain ⟨F⟩ := (gappedSymmHomotopic_iff H₀ H₁).mp h
  rw [gappedSymmHomotopic_iff]
  refine ⟨{
    toFun := fun p ↦ gaugeConjLoop ℓ (F.curry p.1) p.2
    continuous_toFun := by
      simp_rw [gaugeConjLoop_apply, gaugeMatrix_zpow, star_gaugeMatrix]
      have hGz : Continuous fun p : unitInterval × Circle ↦ gaugeMatrix (p.2 ^ ℓ) :=
        continuous_gaugeMatrix.comp ((continuous_zpow ℓ).comp continuous_snd)
      have hGzi : Continuous fun p : unitInterval × Circle ↦ gaugeMatrix (p.2 ^ ℓ)⁻¹ :=
        continuous_gaugeMatrix.comp ((continuous_zpow ℓ).inv.comp continuous_snd)
      exact (hGz.mul F.continuous).mul hGzi
    map_zero_left := fun z ↦ by
      rw [hG₀, gaugeConjLoop_apply, gaugeConjLoop_apply]; dsimp [ContinuousMap.curry]
      rw [F.apply_zero z]
    map_one_left := fun z ↦ by
      rw [hG₁, gaugeConjLoop_apply, gaugeConjLoop_apply]; dsimp [ContinuousMap.curry]
      rw [F.apply_one z]
    prop' := fun s ↦ by
      change IsGappedBlochLoop (gaugeConjLoop ℓ (F.curry s)) ∧
        SatisfiesSymmetry S (gaugeConjLoop ℓ (F.curry s))
      rw [isGappedBlochLoop_gaugeConjLoop_iff, hPres]
      exact F.prop' s }⟩

private noncomputable def gaugePermuteAux {S : SymmetryClass}
    (act : ℤ → GappedSymmLoop S → GappedSymmLoop S)
    (h_hom : ∀ ℓ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → GappedSymmHomotopic S (act ℓ H₀) (act ℓ H₁))
    (h_zero : ∀ H, (act 0 H).toContinuousMap = H.toContinuousMap)
    (h_add : ∀ ℓ₁ ℓ₂ H, (act (ℓ₁ + ℓ₂) H).toContinuousMap = (act ℓ₁ (act ℓ₂ H)).toContinuousMap)
    (ℓ : ℤ) : HomotopyPhaseClass S ≃ HomotopyPhaseClass S where
  toFun := HomotopyPhaseClass.lift (fun H ↦ HomotopyPhaseClass.mk (act ℓ H))
    fun _ _ h ↦ HomotopyPhaseClass.mk_eq_mk_iff.mpr (h_hom ℓ _ _ h)
  invFun := HomotopyPhaseClass.lift (fun H ↦ HomotopyPhaseClass.mk (act (-ℓ) H))
    fun _ _ h ↦ HomotopyPhaseClass.mk_eq_mk_iff.mpr (h_hom (-ℓ) _ _ h)
  left_inv q := by
    induction q using HomotopyPhaseClass.ind with | h H =>
    rw [HomotopyPhaseClass.lift_mk, HomotopyPhaseClass.lift_mk, HomotopyPhaseClass.mk_eq_mk_iff,
      gappedSymmHomotopic_iff]
    have heq : (act (-ℓ) (act ℓ H)).toContinuousMap = H.toContinuousMap := by
      rw [← h_add, neg_add_cancel, h_zero]
    rw [heq]; exact ContinuousMap.HomotopicWith.refl _ ⟨H.isGapped, H.satisfies⟩
  right_inv q := by
    induction q using HomotopyPhaseClass.ind with | h H =>
    rw [HomotopyPhaseClass.lift_mk, HomotopyPhaseClass.lift_mk, HomotopyPhaseClass.mk_eq_mk_iff,
      gappedSymmHomotopic_iff]
    have heq : (act ℓ (act (-ℓ) H)).toContinuousMap = H.toContinuousMap := by
      rw [← h_add, add_neg_cancel, h_zero]
    rw [heq]; exact ContinuousMap.HomotopicWith.refl _ ⟨H.isGapped, H.satisfies⟩

/-- Action of unit-cell gauge conjugation `G_k^ℓ` on `GappedSymmLoop .bondRefl`. -/
noncomputable def gaugeConjBondReflLoop (ℓ : ℤ) (H : GappedSymmLoop .bondRefl) :
    GappedSymmLoop .bondRefl where
  toContinuousMap := gaugeConjLoop ℓ H.toContinuousMap
  isGapped := (isGappedBlochLoop_gaugeConjLoop_iff ℓ _).mpr H.isGapped
  satisfies := (satisfiesSymmetry_bondRefl_gaugeConjLoop_iff ℓ _).mpr H.satisfies

@[simp]
theorem gaugeConjBondReflLoop_toContinuousMap (ℓ : ℤ) (H : GappedSymmLoop .bondRefl) :
    (gaugeConjBondReflLoop ℓ H).toContinuousMap = gaugeConjLoop ℓ H.toContinuousMap := by
  unfold gaugeConjBondReflLoop; rfl

/-- Unit-cell gauge conjugation preserves `.bondRefl` homotopies. -/
theorem gappedSymmHomotopic_gaugeConjBondReflLoop (ℓ : ℤ) {H₀ H₁ : GappedSymmLoop .bondRefl}
    (h : GappedSymmHomotopic .bondRefl H₀ H₁) :
    GappedSymmHomotopic .bondRefl (gaugeConjBondReflLoop ℓ H₀) (gaugeConjBondReflLoop ℓ H₁) :=
  gappedSymmHomotopic_gaugeConjLoop ℓ (satisfiesSymmetry_bondRefl_gaugeConjLoop_iff ℓ) h _ _ rfl rfl

/-- Unit-cell gauge permutation `HomotopyPhaseClass .bondRefl ≃ HomotopyPhaseClass .bondRefl`. -/
noncomputable def gaugePermuteBondRefl (ℓ : ℤ) :
    HomotopyPhaseClass .bondRefl ≃ HomotopyPhaseClass .bondRefl :=
  gaugePermuteAux gaugeConjBondReflLoop (fun ℓ _ _ ↦ gappedSymmHomotopic_gaugeConjBondReflLoop ℓ)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [gaugeConjLoop_add]) ℓ

@[simp]
theorem gaugePermuteBondRefl_mk (ℓ : ℤ) (H : GappedSymmLoop .bondRefl) :
    gaugePermuteBondRefl ℓ (HomotopyPhaseClass.mk H) =
      HomotopyPhaseClass.mk (gaugeConjBondReflLoop ℓ H) := by
  simp only [gaugePermuteBondRefl, gaugePermuteAux, Equiv.coe_fn_mk]
  exact HomotopyPhaseClass.lift_mk _ _ H

private lemma neg_one_zpow_circle (ℓ : ℤ) :
    ((-1 : Circle) ^ ℓ) = if Even ℓ then (1 : Circle) else -1 := by
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.mp h).neg_one_zpow

private lemma neg_one_zpow_units (ℓ : ℤ) : ((-1 : ℤˣ) ^ ℓ) = if Even ℓ then (1 : ℤˣ) else -1 := by
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.mp h).neg_one_zpow

private lemma anchor_sign_gaugeConjLoop (ℓ : ℤ) {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hm1Herm : (H (-1)).IsHermitian) (hne_m1 : blochVec (H (-1)) 0 ≠ 0) :
    realSignUnit (blochVec (gaugeConjLoop ℓ H 1) 0) = realSignUnit (blochVec (H 1) 0) ∧
    realSignUnit (blochVec (gaugeConjLoop ℓ H (-1)) 0) =
      (-1 : ℤˣ) ^ ℓ * realSignUnit (blochVec (H (-1)) 0) := by
  refine ⟨?_, ?_⟩
  · simp [gaugeConjLoop_apply]
  · rw [gaugeConjLoop_apply, gaugeMatrix_zpow, neg_one_zpow_circle, neg_one_zpow_units]
    split_ifs with hev
    · simp
    · rw [gaugeMatrix_neg_one, star_sigmaZ, blochVec_sigmaZ_conj hm1Herm]
      simp [realSignUnit_neg_of_ne_zero hne_m1]

/-- Gauge shift `G_k^ℓ` maps `(s₀, s_π) ↦ (s₀, (-1)^ℓ * s_π)` on `.bondRefl` invariants. -/
theorem bondReflAnchorSign_gaugeConjBondReflLoop (ℓ : ℤ) (H : GappedSymmLoop .bondRefl) :
    bondReflAnchorSign (gaugeConjBondReflLoop ℓ H) =
      ((bondReflAnchorSign H).1, (-1 : ℤˣ) ^ ℓ * (bondReflAnchorSign H).2) := by
  have hm1_herm : (H.toContinuousMap (-1)).IsHermitian := (H.gapped (-1)).isHermitian
  have hyz := (satisfiesSymmetry_bondRefl_iff fun z ↦ (H.gapped z).isHermitian).mp
    H.satisfies (-1)
  rw [inv_neg, inv_one] at hyz
  have hy0 : blochVec (H.toContinuousMap (-1)) 1 = 0 := by linarith [hyz.2.1]
  have hz0 : blochVec (H.toContinuousMap (-1)) 2 = 0 := by linarith [hyz.2.2.1]
  have hxne : blochVec (H.toContinuousMap (-1)) 0 ≠ 0 := fun h0 ↦
    (H.gapped (-1)).blochVec_ne_zero (by ext i; fin_cases i <;> [exact h0; exact hy0; exact hz0])
  have ha := anchor_sign_gaugeConjLoop ℓ hm1_herm hxne
  rw [bondReflAnchorSign_def, bondReflAnchorSign_def]
  exact Prod.ext ha.1 ha.2

/-- When `Odd ℓ`, `gaugePermuteBondRefl ℓ` exchanges `[σ_x] ↔ [R_1]` and `[-σ_x] ↔ [-R_1]`
(`main.tex:839`). -/
theorem gaugePermuteBondRefl_odd_swap {ℓ : ℤ} (hodd : Odd ℓ) :
    gaugePermuteBondRefl ℓ
        (HomotopyPhaseClass.mk (sigmaXGappedLoop .bondRefl satisfiesSymmetry_sigmaX_bondRefl)) =
      HomotopyPhaseClass.mk
        (windingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_windingMatrix_bondRefl 1)) ∧
    gaugePermuteBondRefl ℓ
        (HomotopyPhaseClass.mk
          (windingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_windingMatrix_bondRefl 1))) =
      HomotopyPhaseClass.mk (sigmaXGappedLoop .bondRefl satisfiesSymmetry_sigmaX_bondRefl) ∧
    gaugePermuteBondRefl ℓ
        (HomotopyPhaseClass.mk
          (negSigmaXGappedLoop .bondRefl satisfiesSymmetry_negSigmaX_bondRefl)) =
      HomotopyPhaseClass.mk
        (negWindingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_negWindingMatrix_bondRefl 1)) ∧
    gaugePermuteBondRefl ℓ
        (HomotopyPhaseClass.mk
          (negWindingMatrixGappedLoop .bondRefl 1
            (satisfiesSymmetry_negWindingMatrix_bondRefl 1))) =
      HomotopyPhaseClass.mk
        (negSigmaXGappedLoop .bondRefl satisfiesSymmetry_negSigmaX_bondRefl) := by
  have heq_of_sign {H₀ H₁ : GappedSymmLoop .bondRefl}
      (hs : bondReflAnchorSign H₀ = bondReflAnchorSign H₁) :
      HomotopyPhaseClass.mk H₀ = HomotopyPhaseClass.mk H₁ := by
    apply equiv_homotopyPhaseClass_bondRefl.injective
    rwa [equiv_homotopyPhaseClass_bondRefl_apply, equiv_homotopyPhaseClass_bondRefl_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [gaugePermuteBondRefl_mk]
      refine heq_of_sign ?_
      rw [bondReflAnchorSign_gaugeConjBondReflLoop, hodd.neg_one_zpow]
      simp [Units.ext_iff, bondReflAnchorSign_def, realSignUnit_def, sigmaX_def, neg_pauli]

/-- When `Even ℓ`, `gaugePermuteBondRefl ℓ` fixes all four `.bondRefl` homotopy classes. -/
theorem gaugePermuteBondRefl_even_fix {ℓ : ℤ} (heven : Even ℓ)
    (q : HomotopyPhaseClass .bondRefl) : gaugePermuteBondRefl ℓ q = q := by
  induction q using HomotopyPhaseClass.ind with | h H =>
  apply equiv_homotopyPhaseClass_bondRefl.injective
  rw [gaugePermuteBondRefl_mk, equiv_homotopyPhaseClass_bondRefl_apply,
    equiv_homotopyPhaseClass_bondRefl_apply, bondReflAnchorSign_gaugeConjBondReflLoop,
    heven.neg_one_zpow, one_mul]

/-- Action of `G_k^ℓ` on chiral gapped loops `.chiral`. -/
noncomputable def gaugeConjChiralLoop (ℓ : ℤ) (H : GappedSymmLoop .chiral) :
    GappedSymmLoop .chiral where
  toContinuousMap := gaugeConjLoop ℓ H.toContinuousMap
  isGapped := (isGappedBlochLoop_gaugeConjLoop_iff ℓ _).mpr H.isGapped
  satisfies := (satisfiesSymmetry_chiral_gaugeConjLoop_iff ℓ _).mpr H.satisfies

@[simp]
theorem gaugeConjChiralLoop_toContinuousMap (ℓ : ℤ) (H : GappedSymmLoop .chiral) :
    (gaugeConjChiralLoop ℓ H).toContinuousMap = gaugeConjLoop ℓ H.toContinuousMap := by
  unfold gaugeConjChiralLoop; rfl

@[simp]
theorem chiralWinding_gaugeConjChiralLoop (ℓ : ℤ) (H : GappedSymmLoop .chiral) :
    chiralWinding (gaugeConjChiralLoop ℓ H) = chiralWinding H + ℓ := by
  have hhom : GappedSymmHomotopic .chiral (gaugeConjChiralLoop ℓ H)
      (windingGappedLoopChiral (chiralWinding H + ℓ)) := by
    refine gappedSymmHomotopic_gaugeConjLoop ℓ (satisfiesSymmetry_chiral_gaugeConjLoop_iff ℓ)
      (gappedSymmHomotopic_chiral_windingMatrix H) _ _ rfl ?_
    simp [windingGappedLoopChiral_def]
  rw [chiralWinding_eq_of_gappedSymmHomotopic hhom, chiralWinding_windingGappedLoopChiral]

/-- Gauge permutation on `.chiral` homotopy classes shifts winding by `ℓ`: `[R_n] ↦ [R_{n+ℓ}]`. -/
noncomputable def gaugePermuteChiral (ℓ : ℤ) :
    HomotopyPhaseClass .chiral ≃ HomotopyPhaseClass .chiral :=
  gaugePermuteAux gaugeConjChiralLoop (fun ℓ _ _ h ↦ gappedSymmHomotopic_gaugeConjLoop ℓ
    (satisfiesSymmetry_chiral_gaugeConjLoop_iff ℓ) h _ _ rfl rfl)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [gaugeConjLoop_add]) ℓ

@[simp]
theorem gaugePermuteChiral_mk (ℓ : ℤ) (H : GappedSymmLoop .chiral) :
    gaugePermuteChiral ℓ (HomotopyPhaseClass.mk H) =
      HomotopyPhaseClass.mk (gaugeConjChiralLoop ℓ H) := by
  simp only [gaugePermuteChiral, gaugePermuteAux, Equiv.coe_fn_mk]
  exact HomotopyPhaseClass.lift_mk _ _ H

theorem gaugePermuteChiral_winding (ℓ n : ℤ) :
    gaugePermuteChiral ℓ (HomotopyPhaseClass.mk (windingGappedLoopChiral n)) =
      HomotopyPhaseClass.mk (windingGappedLoopChiral (n + ℓ)) := by
  apply equiv_homotopyPhaseClass_chiral.injective
  rw [gaugePermuteChiral_mk, equiv_homotopyPhaseClass_chiral_apply,
    equiv_homotopyPhaseClass_chiral_apply, chiralWinding_gaugeConjChiralLoop]
  simp only [chiralWinding_windingGappedLoopChiral]

/-- Action of `G_k^ℓ` on `.cPlus` gapped loops. -/
noncomputable def gaugeConjCPlusLoop (ℓ : ℤ) (H : GappedSymmLoop .cPlus) :
    GappedSymmLoop .cPlus where
  toContinuousMap := gaugeConjLoop ℓ H.toContinuousMap
  isGapped := (isGappedBlochLoop_gaugeConjLoop_iff ℓ _).mpr H.isGapped
  satisfies := (satisfiesSymmetry_cPlus_gaugeConjLoop_iff ℓ _).mpr H.satisfies

/-- Gauge shift `G_k^ℓ` maps `(s₀, s_π) ↦ (s₀, (-1)^ℓ * s_π)` on `.cPlus` invariants. -/
theorem cPlusAnchorSign_gaugeConjCPlusLoop (ℓ : ℤ) (H : GappedSymmLoop .cPlus) :
    cPlusAnchorSign (gaugeConjCPlusLoop ℓ H) =
      ((cPlusAnchorSign H).1, (-1 : ℤˣ) ^ ℓ * (cPlusAnchorSign H).2) := by
  have hm1_herm : (H.toContinuousMap (-1)).IsHermitian := (H.gapped (-1)).isHermitian
  have hyz := (satisfiesSymmetry_cPlus_iff fun z ↦ (H.gapped z).isHermitian).mp H.satisfies (-1)
  rw [inv_neg, inv_one] at hyz
  have hy0 : blochVec (H.toContinuousMap (-1)) 1 = 0 := by linarith [hyz.2.1]
  have hz0 : blochVec (H.toContinuousMap (-1)) 2 = 0 := by linarith [hyz.2.2.1]
  have hxne : blochVec (H.toContinuousMap (-1)) 0 ≠ 0 := fun h0 ↦
    (H.gapped (-1)).blochVec_ne_zero (by ext i; fin_cases i <;> [exact h0; exact hy0; exact hz0])
  have ha := anchor_sign_gaugeConjLoop ℓ hm1_herm hxne
  rw [cPlusAnchorSign_def, cPlusAnchorSign_def]
  exact Prod.ext ha.1 ha.2

/-- Action of `G_k^ℓ` on `.cPlusAndThetaPlus` gapped loops, mapping `[±R_n] ↦ [±R_{n+ℓ}]`. -/
noncomputable def gaugeConjCPlusAndThetaPlusLoop (ℓ : ℤ) (H : GappedSymmLoop .cPlusAndThetaPlus) :
    GappedSymmLoop .cPlusAndThetaPlus where
  toContinuousMap := gaugeConjLoop ℓ H.toContinuousMap
  isGapped := (isGappedBlochLoop_gaugeConjLoop_iff ℓ _).mpr H.isGapped
  satisfies := (satisfiesSymmetry_cPlusAndThetaPlus_gaugeConjLoop_iff ℓ _).mpr H.satisfies

/-- On `.cPlusAndThetaPlus`, `G_k^ℓ` preserves the anchoring sign and shifts winding by `ℓ`. -/
theorem cPlusAndThetaPlus_gaugeConjLoop_eq (ℓ : ℤ) (H : GappedSymmLoop .cPlusAndThetaPlus) :
    cPlusAndThetaPlusSign (gaugeConjCPlusAndThetaPlusLoop ℓ H) = cPlusAndThetaPlusSign H ∧
      cPlusAndThetaPlusWinding (gaugeConjCPlusAndThetaPlusLoop ℓ H) =
        cPlusAndThetaPlusWinding H + ℓ := by
  have hhom : GappedSymmHomotopic .cPlusAndThetaPlus (gaugeConjCPlusAndThetaPlusLoop ℓ H)
      (signedWindingGappedLoop (cPlusAndThetaPlusSign H) (cPlusAndThetaPlusWinding H + ℓ)) := by
    refine gappedSymmHomotopic_gaugeConjLoop ℓ
      (satisfiesSymmetry_cPlusAndThetaPlus_gaugeConjLoop_iff ℓ)
      (gappedSymmHomotopic_cPlusAndThetaPlus_signedWinding H) _ _ rfl ?_
    simp [signedWindingGappedLoop_def]
  exact ⟨(cPlusAndThetaPlusSign_eq_of_gappedSymmHomotopic hhom).trans
      (cPlusAndThetaPlusSign_signedWindingGappedLoop _ _),
    (cPlusAndThetaPlusWinding_eq_of_gappedSymmHomotopic hhom).trans
      (cPlusAndThetaPlusWinding_signedWindingGappedLoop _ _)⟩

/-! ### Appendix B: General `2m × 2m` Pfaffian index and `2 × 2` basis change -/

/-- The real matrix obtained from `(-i) • H` by taking real parts; when `H` is Hermitian and
satisfies `H = -H^*`, this matrix is alternating and `(-i) • H` is its complexification. -/
noncomputable def phSkewRealMat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  ((-I : ℂ) • H).map Complex.re

/-- For any `n × n` matrix satisfying `H = -H^*`, `(-i) • H` has vanishing imaginary parts and
equals `(phSkewRealMat H).map Complex.ofRealHom`. -/
theorem phSkewRealMat_map_ofReal {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hPH : H = -(H.map star)) :
    (phSkewRealMat H).map Complex.ofRealHom = (-I : ℂ) • H := by
  ext i j
  have hre0 : (H i j).re = 0 := by
    have hij := congrArg Complex.re (congrFun₂ hPH i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, star_def, Complex.neg_re,
      Complex.conj_re] at hij
    linarith
  apply Complex.ext
  · simp [phSkewRealMat]
  · simp [phSkewRealMat, hre0]

/-- When `H` is Hermitian and `H = -H^*`, `phSkewRealMat H` is alternating (`Mᵀ = -M`,
`M i i = 0`). -/
theorem phSkewRealMat_isAlternating {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : H.IsHermitian) (hPH : H = -(H.map star)) :
    (phSkewRealMat H).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    have hij : H j i = star (H i j) := by
      simpa [conjTranspose_apply] using (congrFun₂ hHerm j i).symm
    have hph : H i j = -star (H i j) := by
      simpa using congrFun₂ hPH i j
    have hre : ((-I : ℂ) * H j i).re = -((-I : ℂ) * H i j).re := by
      rw [hij, ← neg_neg (star (H i j)), ← hph]; simp
    simpa [phSkewRealMat] using hre
  · have hii : H i i = 0 := by
      have hh : star (H i i) = H i i := by
        simpa [conjTranspose_apply] using congrFun₂ hHerm i i
      have hp : H i i = -star (H i i) := by
        simpa using congrFun₂ hPH i i
      rw [hh] at hp
      have him : (H i i).im = 0 := by
        have := congrArg Complex.im hp; simp at this; linarith
      have hre : (H i i).re = 0 := by
        have := congrArg Complex.re hp; simp at this; linarith
      exact Complex.ext hre him
    simp [phSkewRealMat, hii]

/-- Complex version: `(-i) • H` is alternating whenever `H` is Hermitian and `H = -H^*`. -/
theorem phSkewComplex_isAlternating {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : H.IsHermitian) (hPH : H = -(H.map star)) :
    ((-I : ℂ) • H).IsAlternating := by
  rw [← phSkewRealMat_map_ofReal hPH]
  exact (phSkewRealMat_isAlternating hHerm hPH).map Complex.ofRealHom

/-- Cayley identity for a `2m × 2m` Hermitian `C_+`-symmetric matrix (`H = -H^*`):
`Pf(-i H)^2 = det(-i H) = (-1)^m det H`. -/
theorem phSkewRealMat_pfaffian_sq {m : ℕ} {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hHerm : H.IsHermitian) (hPH : H = -(H.map star)) :
    let hM := phSkewRealMat_isAlternating hHerm hPH
    hM.pfaffian ^ 2 = (phSkewRealMat H).det ∧
      ((hM.pfaffian : ℂ) ^ 2) = (-1 : ℂ) ^ m * H.det := by
  intro hM
  refine ⟨hM.pfaffian_sq_eq_det, ?_⟩
  have hdet : ((phSkewRealMat H).det : ℂ) = (-1 : ℂ) ^ m * H.det := by
    have hmap : ((phSkewRealMat H).det : ℂ) = ((-I : ℂ) • H).det := by
      rw [show ((phSkewRealMat H).det : ℂ) = Complex.ofRealHom (phSkewRealMat H).det from rfl,
        Complex.ofRealHom.map_det, RingHom.mapMatrix_apply, phSkewRealMat_map_ofReal hPH]
    rw [hmap, Matrix.det_smul, Fintype.card_fin, pow_mul]
    have hI2 : (-I : ℂ) ^ 2 = -1 := by ring_nf; exact Complex.I_sq
    rw [hI2]
  rw [← hdet]
  exact_mod_cast hM.pfaffian_sq_eq_det

/-- Invertible Hermitian `C_+`-symmetric `2m × 2m` matrices have nonzero Pfaffian `Pf(-i H) ≠ 0`. -/
theorem phSkewRealMat_pfaffian_ne_zero {m : ℕ} {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hHerm : H.IsHermitian) (hPH : H = -(H.map star)) (hdet : IsUnit H.det) :
    (phSkewRealMat_isAlternating hHerm hPH).pfaffian ≠ 0 := by
  intro h0
  have hsq := (phSkewRealMat_pfaffian_sq hHerm hPH).2
  rw [h0, Complex.ofReal_zero, zero_pow two_ne_zero] at hsq
  have hpow : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  exact hdet.ne_zero ((mul_eq_zero.mp hsq.symm).resolve_left hpow)

private lemma continuous_finset_sum' {X ι α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset ι)
    (f : ι → X → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_pfaffian {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} (M : X → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
      (hM : ∀ x, (M x).IsAlternating), Continuous M →
      Continuous fun x ↦ (hM x).pfaffian
  | 0, M, hM, _ => by
    simp only [Matrix.IsAlternating.pfaffian_zero]
    exact continuous_const
  | m + 1, M, hM, hMc => by
    have hexp : (fun x ↦ (hM x).pfaffian) = fun x ↦
        ∑ k : Fin (2 * m + 1), (-1 : ℝ) ^ (k : ℕ) * M x 0 (Fin.cast (by omega) k.succ) *
          ((hM x).submatrix (fun j : Fin (2 * m) ↦
            Fin.cast (by omega) (k.succAbove j).succ)).pfaffian := by
      ext x; exact (hM x).pfaffian_succ
    rw [hexp]
    refine continuous_finset_sum' Finset.univ _ fun k _ ↦ ?_
    have h0k : Continuous fun x ↦ M x 0 (Fin.cast (by omega) k.succ) :=
      (continuous_apply (Fin.cast (by omega) k.succ)).comp ((continuous_apply 0).comp hMc)
    let f : Fin (2 * m) → Fin (2 * (m + 1)) := fun j ↦ Fin.cast (by omega) (k.succAbove j).succ
    have hsub_c : Continuous fun x ↦ (M x).submatrix f f := by
      refine continuous_matrix fun i j ↦ ?_
      exact (continuous_apply (f j)).comp ((continuous_apply (f i)).comp hMc)
    have ih := continuous_pfaffian (m := m) (fun x ↦ (M x).submatrix f f)
      (fun x ↦ (hM x).submatrix f) hsub_c
    exact (continuous_const.mul h0k).mul ih

/-- Along any continuous path of invertible Hermitian matrices satisfying `H = -H^*`, the sign
`sgn Pf(-i H) ∈ ℤˣ` is constant (`main.tex:1077`). -/
theorem phSkewRealMat_pfaffian_sign_invariant {m : ℕ}
    (H : unitInterval → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hHc : Continuous H)
    (hHerm : ∀ s, (H s).IsHermitian) (hPH : ∀ s, H s = -((H s).map star))
    (hdet : ∀ s, IsUnit (H s).det) :
    (if 0 ≤ (phSkewRealMat_isAlternating (hHerm 0) (hPH 0)).pfaffian then (1 : ℤˣ) else -1) =
      (if 0 ≤ (phSkewRealMat_isAlternating (hHerm 1) (hPH 1)).pfaffian then 1 else -1) := by
  let M : unitInterval → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun s ↦ phSkewRealMat (H s)
  have hMc : Continuous M := by
    refine continuous_matrix fun i j ↦ Complex.continuous_re.comp ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp (hHc.const_smul (-I)))
  have hpf_c := continuous_pfaffian M (fun s ↦ phSkewRealMat_isAlternating (hHerm s) (hPH s)) hMc
  have hpf_ne (s : unitInterval) :
      (phSkewRealMat_isAlternating (hHerm s) (hPH s)).pfaffian ≠ 0 :=
    phSkewRealMat_pfaffian_ne_zero (hHerm s) (hPH s) (hdet s)
  let g : ℝ → ℝ := fun t ↦
    (phSkewRealMat_isAlternating (hHerm (Set.projIcc 0 1 zero_le_one t))
      (hPH (Set.projIcc 0 1 zero_le_one t))).pfaffian
  have hgc : ContinuousOn g (Set.Icc 0 1) := (hpf_c.comp continuous_projIcc).continuousOn
  have hg0 : g 0 = (phSkewRealMat_isAlternating (hHerm 0) (hPH 0)).pfaffian := by
    simp [g, Set.projIcc_left]
  have hg1 : g 1 = (phSkewRealMat_isAlternating (hHerm 1) (hPH 1)).pfaffian := by
    simp [g, Set.projIcc_right]
  rcases lt_or_gt_of_ne (hpf_ne 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hpf_ne 1) with h1 | h1
  · simp [h0.not_ge, h1.not_ge]
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hgc ⟨hg0.symm ▸ h0.le, hg1.symm ▸ h1.le⟩
    exact absurd ht (hpf_ne _)
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hgc
      ⟨hg1.symm ▸ h1.le, hg0.symm ▸ h0.le⟩
    exact absurd ht (hpf_ne _)
  · simp [h0.le, h1.le]

/-- Unitary `2 × 2` basis change `W = diag(1, -i)` transforming `C_+ = σ_z ∘ *` to `1 ∘ *`. -/
def phBasisChange : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then -I else 0

/-- `phBasisChange` is unitary (`W ∈ U(2)`). -/
theorem phBasisChange_mem_unitaryGroup : phBasisChange ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, phBasisChange, Matrix.star_apply,
    Matrix.of_apply, star_def, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Congruence identity `W σ_z Wᵀ = 1`. -/
theorem phBasisChange_mul_sigmaZ_mul_transpose :
    phBasisChange * sigmaZ * phBasisChangeᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, phBasisChange, sigmaZ_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Basis-change conjugation `A ↦ W A W†` sending `C_+ = σ_z ∘ *` to `C_+ = 1 ∘ *`. -/
def phConjugate (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phBasisChange * A * star phBasisChange

/-- `phConjugate` preserves Hermiticity. -/
theorem isHermitian_phConjugate_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phConjugate A).IsHermitian ↔ A.IsHermitian :=
  isHermitian_conj_unitary_iff phBasisChange_mem_unitaryGroup

/-- Basis change `phConjugate` converts `σ_z ∘ *` particle-hole symmetry into `1 ∘ *`. -/
theorem phConjugate_cPlus_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A = -(sigmaZ * A.map star * sigmaZ) ↔ phConjugate A = -((phConjugate A).map star) := by
  have hrhs : -((phConjugate A).map star) =
      phBasisChange * (-(sigmaZ * A.map star * sigmaZ)) * star phBasisChange := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phConjugate, phBasisChange, sigmaZ_apply, Matrix.mul_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]
  rw [hrhs, phConjugate]
  exact (unitary_conj_eq_iff phBasisChange_mem_unitaryGroup A
    (-(sigmaZ * A.map star * sigmaZ))).symm

/-- For `A` Hermitian with `A = -(σ_z A^* σ_z)`, `Pf((-i) • phConjugate A) = blochVec A 0`. -/
theorem phSkewRealMat_phConjugate_pfaffian {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : A.IsHermitian) (hc : A = -(sigmaZ * A.map star * sigmaZ)) :
    (phSkewRealMat_isAlternating ((isHermitian_phConjugate_iff A).mpr hHerm)
      (phConjugate_cPlus_iff.mp hc)).pfaffian (m := 1) = blochVec A 0 := by
  rw [Matrix.IsAlternating.pfaffian_one (M := phSkewRealMat (phConjugate A))]
  have h01_herm : A 0 1 = star (A 1 0) := by
    simpa [conjTranspose_apply] using (congrFun₂ hHerm 0 1).symm
  have hre : (A 0 1).re = blochVec A 0 := by
    rw [h01_herm, blochVec_apply]; simp
  have hentry : ((-I : ℂ) • phConjugate A) 0 1 = A 0 1 := by
    simp only [phConjugate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      phBasisChange, Matrix.star_apply, Matrix.of_apply, star_def]
    simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [phSkewRealMat, Matrix.map_apply, hentry, hre]

/-- At `z = ±1`, every `C_+` gapped Bloch loop has invertible matrix `IsUnit (H z).det`. -/
theorem cPlus_isUnit_det_at_inv_eq_self (H : GappedSymmLoop .cPlus) {z : Circle} (hz : z⁻¹ = z) :
    IsUnit (H.toContinuousMap z).det := by
  have hc := (satisfiesSymmetry_cPlus_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z
  rw [hz] at hc
  have htr : traceHalf (H.toContinuousMap z) = 0 := by linarith [hc.2.2.2]
  have htl : tracelessPart (H.toContinuousMap z) = H.toContinuousMap z := by
    rw [tracelessPart_def, htr, Complex.ofReal_zero, zero_smul, sub_zero]
  have hdet_ne := (isGappedHermitian_iff_traceless_det_ne_zero.mp (H.gapped z)).2
  rw [htl] at hdet_ne
  exact Ne.isUnit hdet_ne

/-- At `z = 1` and `z = -1`, the signs of `Pf(-i W H(z) W†)` equal `cPlusAnchorSign H` (`D*`). -/
theorem cPlusAnchorSign_eq_pfaffian_signs (H : GappedSymmLoop .cPlus) :
    let h1 := phSkewRealMat_isAlternating
      ((isHermitian_phConjugate_iff _).mpr (H.gapped 1).isHermitian)
      (phConjugate_cPlus_iff.mp (by
        have h := (satisfiesSymmetry_cPlus _).mp H.satisfies 1
        rwa [inv_one] at h))
    let hm1 := phSkewRealMat_isAlternating
      ((isHermitian_phConjugate_iff _).mpr (H.gapped (-1)).isHermitian)
      (phConjugate_cPlus_iff.mp (by
        have h := (satisfiesSymmetry_cPlus _).mp H.satisfies (-1)
        rwa [inv_neg, inv_one] at h))
    h1.pfaffian (m := 1) = blochVec (H.toContinuousMap 1) 0 ∧
    hm1.pfaffian (m := 1) = blochVec (H.toContinuousMap (-1)) 0 ∧
    h1.pfaffian (m := 1) ≠ 0 ∧ hm1.pfaffian (m := 1) ≠ 0 ∧
    ((if 0 ≤ h1.pfaffian (m := 1) then (1 : ℤˣ) else -1),
      if 0 ≤ hm1.pfaffian (m := 1) then (1 : ℤˣ) else -1) = cPlusAnchorSign H := by
  intro h1 hm1
  have h1c : H.toContinuousMap 1 = -(sigmaZ * (H.toContinuousMap 1).map star * sigmaZ) := by
    have h := (satisfiesSymmetry_cPlus _).mp H.satisfies 1
    rwa [inv_one] at h
  have hm1c : H.toContinuousMap (-1) =
      -(sigmaZ * (H.toContinuousMap (-1)).map star * sigmaZ) := by
    have h := (satisfiesSymmetry_cPlus _).mp H.satisfies (-1)
    rwa [inv_neg, inv_one] at h
  have hp1 : h1.pfaffian (m := 1) = blochVec (H.toContinuousMap 1) 0 :=
    phSkewRealMat_phConjugate_pfaffian (H.gapped 1).isHermitian h1c
  have hpm1 : hm1.pfaffian (m := 1) = blochVec (H.toContinuousMap (-1)) 0 :=
    phSkewRealMat_phConjugate_pfaffian (H.gapped (-1)).isHermitian hm1c
  have hW : IsUnit phBasisChange.det := by
    rw [Matrix.det_fin_two]; simp [phBasisChange, Complex.I_ne_zero]
  have hsW : IsUnit (star phBasisChange).det := by
    rw [Matrix.det_fin_two]; simp [phBasisChange, Complex.I_ne_zero]
  have h1ne : h1.pfaffian (m := 1) ≠ 0 := by
    refine phSkewRealMat_pfaffian_ne_zero (m := 1)
      ((isHermitian_phConjugate_iff _).mpr (H.gapped 1).isHermitian)
      (phConjugate_cPlus_iff.mp h1c) ?_
    rw [phConjugate, Matrix.det_mul, Matrix.det_mul]
    exact (hW.mul (cPlus_isUnit_det_at_inv_eq_self H inv_one)).mul hsW
  have hm1ne : hm1.pfaffian (m := 1) ≠ 0 := by
    refine phSkewRealMat_pfaffian_ne_zero (m := 1)
      ((isHermitian_phConjugate_iff _).mpr (H.gapped (-1)).isHermitian)
      (phConjugate_cPlus_iff.mp hm1c) ?_
    rw [phConjugate, Matrix.det_mul, Matrix.det_mul]
    exact (hW.mul (cPlus_isUnit_det_at_inv_eq_self H (by rw [inv_neg, inv_one]))).mul hsW
  refine ⟨hp1, hpm1, h1ne, hm1ne, ?_⟩
  rw [hp1, hpm1, cPlusAnchorSign_def, realSignUnit_def, realSignUnit_def]

/-- The strong 1D `ℤ₂` Pfaffian product `sgn Pf(-i W H(0) W†) * sgn Pf(-i W H(π) W†)` for `D*`,
whose value is `1` on `[±σ_x]` and `-1` on `[±R_1]`. -/
noncomputable def cPlusStrongParity (H : GappedSymmLoop .cPlus) : ℤˣ :=
  (cPlusAnchorSign H).1 * (cPlusAnchorSign H).2

/-- Homotopy invariance of `cPlusStrongParity`. -/
theorem cPlusStrongParity_invariant {H₀ H₁ : GappedSymmLoop .cPlus}
    (h : GappedSymmHomotopic .cPlus H₀ H₁) : cPlusStrongParity H₀ = cPlusStrongParity H₁ := by
  simp [cPlusStrongParity, cPlusAnchorSign_invariant h]

/-- `cPlusStrongParity` equals `1` on `±σ_x` and `-1` on `±R_1`. -/
theorem cPlusStrongParity_reps :
    cPlusStrongParity (sigmaXGappedLoop .cPlus satisfiesSymmetry_sigmaX_cPlus) = 1 ∧
    cPlusStrongParity (negSigmaXGappedLoop .cPlus satisfiesSymmetry_negSigmaX_cPlus) = 1 ∧
    cPlusStrongParity
      (windingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_windingMatrix_cPlus 1)) = -1 ∧
    cPlusStrongParity
      (negWindingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_negWindingMatrix_cPlus 1)) = -1 := by
  simp [cPlusStrongParity, cPlusAnchorSign_def, realSignUnit_def, sigmaX_def, neg_pauli]
  norm_num

/-! ### 10-Class Altland–Zirnbauer Classification and Table 2 Comparison -/

/-- The ten Altland–Zirnbauer symmetry classes of Table 2. -/
inductive AZClass : Type
  | A
  | AIII
  | AI
  | BDI
  | D
  | DIII
  | AII
  | CII
  | C
  | CI
  deriving DecidableEq, Repr

/-- Underlying single/joint `SymmetryClass` index attached to each `AZClass`. -/
def AZClass.toSymmetryClass : AZClass → SymmetryClass
  | .A => .none
  | .AIII => .chiral
  | .AI => .thetaPlus
  | .BDI => .cPlusAndThetaPlus
  | .D => .cPlus
  | .DIII => .thetaMinus
  | .AII => .thetaMinus
  | .CII => .thetaMinus
  | .C => .cMinus
  | .CI => .cMinusAndThetaPlus

/-- Momentum-space constraint for each `AZClass` in Table 2 (with joint `Θ_- ∧ C_±` for `DIII`,
`CII`). -/
def AZSatisfies (cls : AZClass) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  match cls with
  | .A => SatisfiesSymmetry .none H
  | .AIII => SatisfiesSymmetry .chiral H
  | .AI => SatisfiesSymmetry .thetaPlus H
  | .BDI => SatisfiesSymmetry .cPlusAndThetaPlus H
  | .D => SatisfiesSymmetry .cPlus H
  | .DIII => SatisfiesSymmetry .thetaMinus H ∧ SatisfiesSymmetry .cPlus H
  | .AII => SatisfiesSymmetry .thetaMinus H
  | .CII => SatisfiesSymmetry .thetaMinus H ∧ SatisfiesSymmetry .cMinus H
  | .C => SatisfiesSymmetry .cMinus H
  | .CI => SatisfiesSymmetry .cMinusAndThetaPlus H

/-- Gapped `2 × 2` Bloch Hamiltonians in Altland–Zirnbauer class `cls`. -/
@[ext]
structure AZGappedLoop (cls : AZClass) : Type where
  /-- Underlying continuous Bloch Hamiltonian loop. -/
  toContinuousMap : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)
  /-- Gapped Hermitian hypothesis along the Brillouin zone. -/
  isGapped : IsGappedBlochLoop toContinuousMap
  /-- Symmetry constraint for `cls`. -/
  satisfies : AZSatisfies cls toContinuousMap

/-- Homotopy of `AZGappedLoop cls` respecting gappedness and `AZSatisfies cls`. -/
def AZHomotopic (cls : AZClass) (H₀ H₁ : AZGappedLoop cls) : Prop :=
  ContinuousMap.HomotopicWith H₀.toContinuousMap H₁.toContinuousMap
    (fun H ↦ IsGappedBlochLoop H ∧ AZSatisfies cls H)

/-- Homotopy equivalence setoid on `AZGappedLoop cls`. -/
@[instance_reducible]
def azSetoid (cls : AZClass) : Setoid (AZGappedLoop cls) where
  r := AZHomotopic cls
  iseqv :=
    ⟨fun H ↦ ContinuousMap.HomotopicWith.refl _ ⟨H.isGapped, H.satisfies⟩,
     fun h ↦ h.symm, fun h₀ h₁ ↦ h₀.trans h₁⟩

/-- Homotopy equivalence classes of gapped `2 × 2` Bloch Hamiltonians in class `cls`. -/
def AZHomotopyPhaseClass (cls : AZClass) : Type :=
  Quotient (azSetoid cls)

/-- Quotient projection mapping a gapped `AZClass` loop to its homotopy phase class. -/
def AZHomotopyPhaseClass.mk {cls : AZClass} (H : AZGappedLoop cls) : AZHomotopyPhaseClass cls :=
  Quotient.mk (azSetoid cls) H

/-- Emptiness of all three fermionic time-reversal classes (`DIII†`, `AII†`, `CII†`), both for
the canonical `Table 2` choice (`σ_y ∘ *`) and for arbitrary antisymmetric unitaries `U_tᵀ = -U_t`
and arbitrary particle-hole matrices `U_c`. -/
theorem az_thetaMinus_classes_empty :
    IsEmpty (AZGappedLoop .DIII) ∧ IsEmpty (AZGappedLoop .AII) ∧ IsEmpty (AZGappedLoop .CII) ∧
    IsEmpty (AZHomotopyPhaseClass .DIII) ∧ IsEmpty (AZHomotopyPhaseClass .AII) ∧
    IsEmpty (AZHomotopyPhaseClass .CII) ∧
    ∀ {U_t U_c : Matrix (Fin 2) (Fin 2) ℂ} (s : ℝ),
      U_t ∈ Matrix.unitaryGroup (Fin 2) ℂ → U_tᵀ = -U_t →
      ∀ H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ),
        (∀ z, H z = antiunitaryConj U_t (H z⁻¹)) →
        (∀ z, H z = s • antiunitaryConj U_c (H z⁻¹)) → ¬ IsGappedBlochLoop H := by
  have hDIII : IsEmpty (AZGappedLoop .DIII) := ⟨fun H ↦
    isEmpty_gappedSymmLoop_thetaMinus.false ⟨H.toContinuousMap, H.isGapped, H.satisfies.1⟩⟩
  have hAII : IsEmpty (AZGappedLoop .AII) := ⟨fun H ↦
    isEmpty_gappedSymmLoop_thetaMinus.false ⟨H.toContinuousMap, H.isGapped, H.satisfies⟩⟩
  have hCII : IsEmpty (AZGappedLoop .CII) := ⟨fun H ↦
    isEmpty_gappedSymmLoop_thetaMinus.false ⟨H.toContinuousMap, H.isGapped, H.satisfies.1⟩⟩
  refine ⟨hDIII, hAII, hCII, ⟨Quotient.ind fun H ↦ hDIII.false H⟩,
    ⟨Quotient.ind fun H ↦ hAII.false H⟩, ⟨Quotient.ind fun H ↦ hCII.false H⟩,
    fun s hUt hTt H h1 _ ↦ general_thetaMinus_not_gapped hUt hTt H h1⟩

private lemma azToSymm_hom {cls : AZClass}
    (hmatch : ∀ H, AZSatisfies cls H ↔ SatisfiesSymmetry cls.toSymmetryClass H)
    {H₀ H₁ : AZGappedLoop cls} (h : (azSetoid cls).r H₀ H₁) :
    HomotopyPhaseClass.mk ⟨H₀.toContinuousMap, H₀.isGapped, (hmatch _).mp H₀.satisfies⟩ =
      HomotopyPhaseClass.mk ⟨H₁.toContinuousMap, H₁.isGapped, (hmatch _).mp H₁.satisfies⟩ := by
  refine HomotopyPhaseClass.mk_eq_mk_iff.mpr ((gappedSymmHomotopic_iff _ _).mpr ?_)
  obtain ⟨F⟩ := h
  exact ⟨⟨F.toHomotopy, fun s ↦ ⟨(F.prop s).1, (hmatch _).mp (F.prop s).2⟩⟩⟩

private lemma symmToAZ_hom {cls : AZClass}
    (hmatch : ∀ H, AZSatisfies cls H ↔ SatisfiesSymmetry cls.toSymmetryClass H)
    {H₀ H₁ : GappedSymmLoop cls.toSymmetryClass}
    (h : GappedSymmHomotopic cls.toSymmetryClass H₀ H₁) :
    AZHomotopyPhaseClass.mk ⟨H₀.toContinuousMap, H₀.isGapped, (hmatch _).mpr H₀.satisfies⟩ =
      AZHomotopyPhaseClass.mk
        ⟨H₁.toContinuousMap, H₁.isGapped, (hmatch _).mpr H₁.satisfies⟩ := by
  refine Quotient.sound ?_
  obtain ⟨F⟩ := (gappedSymmHomotopic_iff _ _).mp h
  exact ⟨⟨F.toHomotopy, fun s ↦ ⟨(F.prop s).1, (hmatch _).mpr (F.prop s).2⟩⟩⟩

private noncomputable def azPhaseEquivOfMatch {cls : AZClass}
    (hmatch : ∀ H, AZSatisfies cls H ↔ SatisfiesSymmetry cls.toSymmetryClass H) :
    AZHomotopyPhaseClass cls ≃ HomotopyPhaseClass cls.toSymmetryClass where
  toFun := Quotient.lift (fun H ↦ HomotopyPhaseClass.mk
      ⟨H.toContinuousMap, H.isGapped, (hmatch _).mp H.satisfies⟩)
    (fun _ _ h ↦ azToSymm_hom hmatch h)
  invFun := HomotopyPhaseClass.lift (fun H ↦ AZHomotopyPhaseClass.mk
      ⟨H.toContinuousMap, H.isGapped, (hmatch _).mpr H.satisfies⟩)
    (fun _ _ h ↦ symmToAZ_hom hmatch h)
  left_inv := by
    intro (q : Quotient (azSetoid cls))
    induction q using Quotient.ind with | _ H =>
    rw [Quotient.lift_mk, HomotopyPhaseClass.lift_mk]
    unfold AZHomotopyPhaseClass.mk
    exact Quotient.sound (ContinuousMap.HomotopicWith.refl _ ⟨H.isGapped, H.satisfies⟩)
  right_inv := by
    intro q
    induction q using HomotopyPhaseClass.ind with | h H =>
    rw [HomotopyPhaseClass.lift_mk]
    unfold AZHomotopyPhaseClass.mk
    rw [Quotient.lift_mk]

/-- Classification `AZHomotopyPhaseClass .A ≃ Unit` (Table 2 row `A`). -/
noncomputable def equiv_azHomotopyPhaseClass_A : AZHomotopyPhaseClass .A ≃ Unit :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_none
/-- Classification `AZHomotopyPhaseClass .AIII ≃ ℤ` (Table 2 row `AIII`). -/
noncomputable def equiv_azHomotopyPhaseClass_AIII : AZHomotopyPhaseClass .AIII ≃ ℤ :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_chiral
/-- Classification `AZHomotopyPhaseClass .AI ≃ Unit` (Table 2 row `AI`). -/
noncomputable def equiv_azHomotopyPhaseClass_AI : AZHomotopyPhaseClass .AI ≃ Unit :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_thetaPlus
/-- Classification `AZHomotopyPhaseClass .BDI ≃ ℤˣ × ℤ` (Table 2 row `BDI*`). -/
noncomputable def equiv_azHomotopyPhaseClass_BDI : AZHomotopyPhaseClass .BDI ≃ ℤˣ × ℤ :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_cPlusAndThetaPlus
/-- Classification `AZHomotopyPhaseClass .D ≃ ℤˣ × ℤˣ` (Table 2 row `D*`). -/
noncomputable def equiv_azHomotopyPhaseClass_D : AZHomotopyPhaseClass .D ≃ ℤˣ × ℤˣ :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_cPlus
/-- Classification `AZHomotopyPhaseClass .C ≃ Unit` (Table 2 row `C`). -/
noncomputable def equiv_azHomotopyPhaseClass_C : AZHomotopyPhaseClass .C ≃ Unit :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_cMinus
/-- Classification `AZHomotopyPhaseClass .CI ≃ Unit` (repaired Table 2 row `CI`). -/
noncomputable def equiv_azHomotopyPhaseClass_CI : AZHomotopyPhaseClass .CI ≃ Unit :=
  (azPhaseEquivOfMatch fun _ ↦ Iff.rfl).trans equiv_homotopyPhaseClass_cMinusAndThetaPlus

/-- `AZSatisfies .CI` coincides with `SatisfiesSymmetry .cMinusAndThetaPlus`. -/
theorem azSatisfies_CI_iff (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    AZSatisfies .CI H ↔ SatisfiesSymmetry .cMinusAndThetaPlus H := by
  unfold AZSatisfies; rfl

/-- Table 2 Case-1 erratum (`main.tex:1100`): the listed `CI` representative `σ_y` does not
satisfy `AZSatisfies .CI`, whereas `{σ_z}` is a valid representative of the unique `CI` phase. -/
theorem table2_CI_sigmaY_erratum_and_repaired_sigmaZ :
    ¬ AZSatisfies .CI (constBlochLoop sigmaY) ∧
    AZSatisfies .CI (constBlochLoop sigmaZ) ∧
    ∀ q : AZHomotopyPhaseClass .CI, q = AZHomotopyPhaseClass.mk
      (⟨constBlochLoop sigmaZ, isGappedBlochLoop_constBlochLoop.mpr isGappedHermitian_sigmaZ,
        (azSatisfies_CI_iff _).mpr cMinusAndThetaPlus_sigmaZ_satisfies⟩ : AZGappedLoop .CI) := by
  refine ⟨(azSatisfies_CI_iff _).not.mpr table1_cMinusAndThetaPlus_sigmaY_erratum.2,
    (azSatisfies_CI_iff _).mpr cMinusAndThetaPlus_sigmaZ_satisfies,
    fun q ↦ equiv_azHomotopyPhaseClass_CI.injective (Subsingleton.elim _ _)⟩

/-- Summary equivalence/emptiness for all ten Altland–Zirnbauer classes. -/
theorem azClass_tenfold_summary :
    Nonempty (AZHomotopyPhaseClass .A ≃ Unit) ∧
    Nonempty (AZHomotopyPhaseClass .AIII ≃ ℤ) ∧
    Nonempty (AZHomotopyPhaseClass .AI ≃ Unit) ∧
    Nonempty (AZHomotopyPhaseClass .BDI ≃ ℤˣ × ℤ) ∧
    Nonempty (AZHomotopyPhaseClass .D ≃ ℤˣ × ℤˣ) ∧
    IsEmpty (AZHomotopyPhaseClass .DIII) ∧
    IsEmpty (AZHomotopyPhaseClass .AII) ∧
    IsEmpty (AZHomotopyPhaseClass .CII) ∧
    Nonempty (AZHomotopyPhaseClass .C ≃ Unit) ∧
    Nonempty (AZHomotopyPhaseClass .CI ≃ Unit) :=
  ⟨⟨equiv_azHomotopyPhaseClass_A⟩, ⟨equiv_azHomotopyPhaseClass_AIII⟩,
   ⟨equiv_azHomotopyPhaseClass_AI⟩, ⟨equiv_azHomotopyPhaseClass_BDI⟩,
   ⟨equiv_azHomotopyPhaseClass_D⟩, az_thetaMinus_classes_empty.2.2.2.1,
   az_thetaMinus_classes_empty.2.2.2.2.1, az_thetaMinus_classes_empty.2.2.2.2.2.1,
   ⟨equiv_azHomotopyPhaseClass_C⟩, ⟨equiv_azHomotopyPhaseClass_CI⟩⟩

end Papers.arxiv_2212_07529
