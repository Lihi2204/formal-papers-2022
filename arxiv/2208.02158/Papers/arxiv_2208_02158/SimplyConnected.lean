module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Boumuki, "An example of a domain
   in a complex flag manifold", arXiv:2208.02158 (v1), https://arxiv.org/abs/2208.02158. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.RealForm

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Simple Connectivity of Sp(2, ℂ) and Path-Connectedness of Sp(1, 1)

This module proves under standard Lean axioms that the complex symplectic group
$G_\mathbb{C} = Sp(2, \mathbb{C})$ (`Matrix.symplecticGroup (Fin 2) ℂ`) is simply connected and
that the indefinite real symplectic form $G = Sp(1, 1)$ is path-connected and connected, as used
in Nobutaka Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`).

## Proof architecture

1. **Polar deformation retraction**: For $g \in Sp(2, \mathbb{C})$, the Hermitian matrix
   $P(g) = g^* g$ is positive definite. Setting $H(g) = \tfrac{1}{2} \log(g^* g)$ via the
   continuous functional calculus (`cfc Real.log`), uniqueness of the Hermitian matrix logarithm
   shows $H(g) \in \mathfrak{sp}(2, \mathbb{C})$ and, whenever $g \in G = Sp(1, 1)$,
   $K_{1,1} H(g) K_{1,1} = -H(g)$. The homotopy $r_t(g) = g \exp(-t H(g))$ gives strong
   deformation retractions $Sp(2, \mathbb{C}) \simeq_h Sp(2)$ and $G \simeq_h K$. Since
   $K \cong SU(2) \times SU(2)$ is simply connected, $G = Sp(1, 1)$ is simply connected and
   path-connected.
2. **Quaternionic unitary identification and Van Kampen**: Using `Quaternion.toComplexMatrix`,
   we construct the topological group isomorphism
   $Sp(2) \simeq_{\mathrm{top}} U(2, \mathbb{H})$. Covering $U(2, \mathbb{H})$ by the two open
   Cayley charts $U_+ = \{M \mid M_{0,0} \ne -1\}$ and $U_- = \{M \mid M_{0,0} \ne 1\}$, explicit
   quaternionic Cayley inversion and right fiber multiplication by $\mathrm{diag}(1, q)$
   ($q \in Sp(1)$) yield homeomorphisms
   $U_\pm \cong (\mathbb{R}^3 \times \mathbb{R}^4) \times Sp(1)$ and
   $U_+ \cap U_- \cong ((\mathbb{R}^3 \times \mathbb{R}^4) \setminus \{0\}) \times Sp(1)$.
   Two-open-set Seifert--Van Kampen (`TauCeti.simplyConnectedSpace_of_interior_union`) then
   establishes `SimplyConnectedSpace ↥Sp2` and hence `SimplyConnectedSpace Sp2C`.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix
open scoped ContinuousMap Quaternion

/-! ### Characterization `K = G ⊓ Sp2` from public subgroup predicates -/

private lemma coe_inv_mul_sp (g : Sp2C) : ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) = 1 := by
  rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl

private lemma coe_mul_inv_sp (g : Sp2C) : (g : Mat4) * ((g⁻¹ : Sp2C) : Mat4) = 1 := by
  rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl

private lemma K11_mul_apply_eq (M : Mat4) (i j : Fin 2 ⊕ Fin 2) :
    (K11 * M) i j = K11 i i * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki; rw [K11_apply_ne hki.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma mul_K11_apply_eq (M : Mat4) (i j : Fin 2 ⊕ Fin 2) :
    (M * K11) i j = M i j * K11 j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hkj; rw [K11_apply_ne hkj, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Membership in `K` holds if and only if an element belongs to both `G` and `Sp2`. -/
theorem mem_K_iff_mem_G_and_mem_Sp2 {g : Sp2C} :
    g ∈ K ↔ g ∈ G ∧ g ∈ Sp2 := by
  constructor
  · exact fun hg ↦ ⟨K_le_G hg, K_le_Sp2 hg⟩
  · rintro ⟨hgG, hgSp2⟩
    have hg1 : (g : Mat4)ᴴ * K11 * (g : Mat4) = K11 := mem_G_iff.mp hgG
    have hg2 : (g : Mat4)ᴴ * (g : Mat4) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (mem_Sp2_iff.mp hgSp2)
    have hinv : (g : Mat4) * (g : Mat4)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (mem_Sp2_iff.mp hgSp2)
    have hcomm : K11 * (g : Mat4) = (g : Mat4) * K11 := by
      calc K11 * (g : Mat4)
          = ((g : Mat4) * (g : Mat4)ᴴ) * K11 * (g : Mat4) := by rw [hinv, one_mul]
        _ = (g : Mat4) * ((g : Mat4)ᴴ * K11 * (g : Mat4)) := by simp only [Matrix.mul_assoc]
        _ = (g : Mat4) * K11 := by rw [hg1]
    have hzero : ∀ i j : Fin 2 ⊕ Fin 2, K11 i i ≠ K11 j j → (g : Mat4) i j = 0 := by
      intro i j hij
      have h := congrFun (congrFun hcomm i) j
      rw [K11_mul_apply_eq, mul_K11_apply_eq] at h
      by_contra hnz
      exact hij (mul_right_cancel₀ hnz (h.trans (mul_comm _ _)))
    have h01 := hzero (.inl 0) (.inl 1) (by rw [K11_apply_zero_zero, K11_apply_one_one]; norm_num)
    have h03 := hzero (.inl 0) (.inr 1)
      (by rw [K11_apply_zero_zero, K11_apply_three_three]; norm_num)
    have h10 := hzero (.inl 1) (.inl 0) (by rw [K11_apply_one_one, K11_apply_zero_zero]; norm_num)
    have h12 := hzero (.inl 1) (.inr 0) (by rw [K11_apply_one_one, K11_apply_two_two]; norm_num)
    have h21 := hzero (.inr 0) (.inl 1) (by rw [K11_apply_two_two, K11_apply_one_one]; norm_num)
    have h23 := hzero (.inr 0) (.inr 1)
      (by rw [K11_apply_two_two, K11_apply_three_three]; norm_num)
    have h30 := hzero (.inr 1) (.inl 0)
      (by rw [K11_apply_three_three, K11_apply_zero_zero]; norm_num)
    have h32 := hzero (.inr 1) (.inr 0)
      (by rw [K11_apply_three_three, K11_apply_two_two]; norm_num)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (g : Mat4) (.inl 0) (.inl 0)
        | 0, 1 => (g : Mat4) (.inl 0) (.inr 0)
        | 1, 0 => (g : Mat4) (.inr 0) (.inl 0)
        | 1, 1 => (g : Mat4) (.inr 0) (.inr 0)
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (g : Mat4) (.inl 1) (.inl 1)
        | 0, 1 => (g : Mat4) (.inl 1) (.inr 1)
        | 1, 0 => (g : Mat4) (.inr 1) (.inl 1)
        | 1, 1 => (g : Mat4) (.inr 1) (.inr 1)
    have hEq : (g : Mat4) = blockDiagSymp A B := by
      ext i j
      rw [blockDiagSymp_apply]
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        first | rfl | exact h01 | exact h03 | exact h10 | exact h12 |
          exact h21 | exact h23 | exact h30 | exact h32
    have hdet : A.det = 1 ∧ B.det = 1 :=
      blockDiagSymp_mem_symplecticGroup_iff.mp (hEq ▸ g.2)
    have hunit : A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [hEq, blockDiagSymp_conjTranspose, blockDiagSymp_mul] at hg2
      have hAB := blockDiagSymp_injective (hg2.trans blockDiagSymp_one.symm)
      exact ⟨Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hAB.1),
        Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hAB.2)⟩
    exact mem_K_iff_blocks.mpr
      ⟨⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit.1, hdet.1⟩⟩,
        ⟨B, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit.2, hdet.2⟩⟩, hEq⟩

/-- The maximal compact subgroup `K` equals the intersection `G ⊓ Sp2`. -/
theorem K_eq_G_inf_Sp2 : K = G ⊓ Sp2 := by
  ext g
  exact mem_K_iff_mem_G_and_mem_Sp2

/-! ### Part 1: Polar deformation retraction `Sp(2, ℂ) ≃ₕ Sp(2)` and `G ≃ₕ K` -/

section Polar

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private lemma transpose_conjTranspose_mat4 (M : Mat4) : Mᵀᴴ = Mᴴᵀ := by
  ext i j; rfl

private lemma continuous_conjTranspose_mat4 {α : Type*} [TopologicalSpace α]
    {f : α → Mat4} (hf : Continuous f) : Continuous (fun x ↦ (f x)ᴴ) :=
  continuous_matrix fun i j ↦
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))

private lemma polarGram_posDef (g : Sp2C) : ((g : Mat4)ᴴ * (g : Mat4)).PosDef := by
  have hpsd : ((g : Mat4)ᴴ * (g : Mat4)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (g : Mat4)
  refine hpsd.posDef_iff_isUnit.mpr ?_
  let invP : Mat4 := ((g⁻¹ : Sp2C) : Mat4) * ((g⁻¹ : Sp2C) : Mat4)ᴴ
  refine ⟨⟨(g : Mat4)ᴴ * (g : Mat4), invP, ?_, ?_⟩, rfl⟩
  · calc (g : Mat4)ᴴ * (g : Mat4) * (((g⁻¹ : Sp2C) : Mat4) * ((g⁻¹ : Sp2C) : Mat4)ᴴ)
        = (g : Mat4)ᴴ * ((g : Mat4) * ((g⁻¹ : Sp2C) : Mat4)) * ((g⁻¹ : Sp2C) : Mat4)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (g : Mat4)ᴴ * ((g⁻¹ : Sp2C) : Mat4)ᴴ := by rw [coe_mul_inv_sp, mul_one]
      _ = (((g⁻¹ : Sp2C) : Mat4) * (g : Mat4))ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = 1 := by rw [coe_inv_mul_sp, Matrix.conjTranspose_one]
  · calc ((g⁻¹ : Sp2C) : Mat4) * ((g⁻¹ : Sp2C) : Mat4)ᴴ * ((g : Mat4)ᴴ * (g : Mat4))
        = ((g⁻¹ : Sp2C) : Mat4) * ((g : Mat4) * ((g⁻¹ : Sp2C) : Mat4))ᴴ * (g : Mat4) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) := by
          rw [coe_mul_inv_sp, Matrix.conjTranspose_one, mul_one]
      _ = 1 := coe_inv_mul_sp g

/-- Half the Hermitian matrix logarithm `(1 / 2) • log(gᴴ * g)` for `g ∈ Sp(2, ℂ)`. -/
noncomputable def polarLog (g : Sp2C) : Mat4 :=
  (1 / 2 : ℝ) • cfc Real.log ((g : Mat4)ᴴ * (g : Mat4))

private lemma polarLog_apply (g : Sp2C) :
    polarLog g = (1 / 2 : ℝ) • cfc Real.log ((g : Mat4)ᴴ * (g : Mat4)) :=
  rfl

/-- `polarLog` is continuous on `Sp(2, ℂ)`. -/
theorem continuous_polarLog : Continuous polarLog := by
  have hP : Continuous (fun g : Sp2C ↦ (g : Mat4)ᴴ * (g : Mat4)) :=
    (continuous_conjTranspose_mat4 continuous_subtype_val).mul continuous_subtype_val
  have hlog : ContinuousOn (cfc Real.log : Mat4 → Mat4) {P : Mat4 | P.PosDef} :=
    (Matrix.contDiffOn_cfc_log (n := Fin 2 ⊕ Fin 2) (𝕜 := ℂ) (k := 0)).continuousOn
  have hcomp : Continuous (fun g : Sp2C ↦ cfc Real.log ((g : Mat4)ᴴ * (g : Mat4))) :=
    hlog.comp_continuous hP polarGram_posDef
  exact (continuous_const (y := (1 / 2 : ℝ))).smul hcomp

private lemma isHermitian_cfc_log_polar (g : Sp2C) :
    (cfc Real.log ((g : Mat4)ᴴ * (g : Mat4))).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

private lemma isHermitian_polarLog (g : Sp2C) : (polarLog g).IsHermitian := by
  rw [polarLog_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    (isHermitian_cfc_log_polar g).eq]

/-- `polarLog g` is Hermitian for every `g ∈ Sp(2, ℂ)`. -/
@[simp]
theorem polarLog_conjTranspose (g : Sp2C) : (polarLog g)ᴴ = polarLog g :=
  (isHermitian_polarLog g).eq

private lemma eq_of_isHermitian_of_exp_eq {X Y : Mat4} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hexp : NormedSpace.exp X = NormedSpace.exp Y) : X = Y := by
  calc X = cfc Real.log (NormedSpace.exp X) := hX.cfc_log_exp.symm
    _ = cfc Real.log (NormedSpace.exp Y) := by rw [hexp]
    _ = Y := hY.cfc_log_exp

private lemma exp_neg_mul_exp (X : Mat4) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left rfl), neg_add_cancel,
    NormedSpace.exp_zero]

private lemma exp_mul_exp_neg (X : Mat4) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

private lemma J_conjTranspose_eq : (J (Fin 2) ℂ)ᴴ = -J (Fin 2) ℂ := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.J]

private def unitJ : Mat4ˣ where
  val := J (Fin 2) ℂ
  inv := -J (Fin 2) ℂ
  val_inv := by rw [Matrix.mul_neg, J_squared, neg_neg]
  inv_val := by rw [Matrix.neg_mul, J_squared, neg_neg]

private def unitK11 : Mat4ˣ where
  val := K11
  inv := K11
  val_inv := K11_mul_K11
  inv_val := K11_mul_K11

private lemma mul_J_mul_transpose_of_mem_Sp2C (g : Sp2C) :
    (g : Mat4) * J (Fin 2) ℂ * (g : Mat4)ᵀ = J (Fin 2) ℂ := by
  have hinv : (g : Mat4) * (-J (Fin 2) ℂ * (g : Mat4)ᵀ * J (Fin 2) ℂ) = 1 := by
    rw [← SymplecticGroup.coe_inv g]; exact coe_mul_inv_sp g
  calc (g : Mat4) * J (Fin 2) ℂ * (g : Mat4)ᵀ
      = (g : Mat4) * (-J (Fin 2) ℂ * (g : Mat4)ᵀ * J (Fin 2) ℂ) * J (Fin 2) ℂ := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, J_squared, mul_one, neg_neg]
    _ = J (Fin 2) ℂ := by rw [hinv, one_mul]

/-- `polarLog g` belongs to the complex symplectic Lie algebra `sp(2, ℂ)`. -/
theorem polarLog_mem_sp (g : Sp2C) : polarLog g ∈ sp2C := by
  set P : Mat4 := (g : Mat4)ᴴ * (g : Mat4)
  set L : Mat4 := cfc Real.log P
  have hL_herm : L.IsHermitian := isHermitian_cfc_log_polar g
  have hexpL : NormedSpace.exp L = P := (polarGram_posDef g).exp_cfc_log
  set Y : Mat4 := J (Fin 2) ℂ * Lᵀ * J (Fin 2) ℂ
  have hY_herm : Y.IsHermitian := by
    change (J (Fin 2) ℂ * Lᵀ * J (Fin 2) ℂ)ᴴ = J (Fin 2) ℂ * Lᵀ * J (Fin 2) ℂ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, J_conjTranspose_eq,
      transpose_conjTranspose_mat4, hL_herm.eq]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hY_conj : Y = (↑(unitJ⁻¹) : Mat4) * (-L)ᵀ * (unitJ : Mat4) := by
    change J (Fin 2) ℂ * Lᵀ * J (Fin 2) ℂ = (-J (Fin 2) ℂ) * (-L)ᵀ * J (Fin 2) ℂ
    rw [Matrix.transpose_neg]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hexpY : NormedSpace.exp Y = (-J (Fin 2) ℂ) * (NormedSpace.exp (-L))ᵀ * J (Fin 2) ℂ := by
    rw [hY_conj, Matrix.exp_units_conj' unitJ ((-L)ᵀ), Matrix.exp_transpose]; rfl
  have hexp_inv_T : (NormedSpace.exp (-L))ᵀ * Pᵀ = 1 := by
    calc (NormedSpace.exp (-L))ᵀ * Pᵀ
        = (P * NormedSpace.exp (-L))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (NormedSpace.exp L * NormedSpace.exp (-L))ᵀ := by rw [hexpL]
      _ = 1 := by rw [exp_mul_exp_neg, Matrix.transpose_one]
  have hgJT : (g : Mat4)ᴴᵀ * J (Fin 2) ℂ * (g : Mat4)ᴴ = J (Fin 2) ℂ := by
    have h := congrArg Matrix.conjTranspose (mul_J_mul_transpose_of_mem_Sp2C g)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, transpose_conjTranspose_mat4,
      J_conjTranspose_eq] at h
    calc (g : Mat4)ᴴᵀ * J (Fin 2) ℂ * (g : Mat4)ᴴ
        = -((g : Mat4)ᴴᵀ * (-J (Fin 2) ℂ) * (g : Mat4)ᴴ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(-J (Fin 2) ℂ) := by rw [Matrix.mul_assoc, h]
      _ = J (Fin 2) ℂ := neg_neg _
  have hQP : ((-J (Fin 2) ℂ) * Pᵀ * J (Fin 2) ℂ) * P = 1 := by
    rw [show Pᵀ = (g : Mat4)ᵀ * (g : Mat4)ᴴᵀ from Matrix.transpose_mul _ _]
    calc (-J (Fin 2) ℂ) * ((g : Mat4)ᵀ * (g : Mat4)ᴴᵀ) * J (Fin 2) ℂ * ((g : Mat4)ᴴ * (g : Mat4))
        = (-J (Fin 2) ℂ) * (g : Mat4)ᵀ * ((g : Mat4)ᴴᵀ * J (Fin 2) ℂ * (g : Mat4)ᴴ) *
            (g : Mat4) := by simp only [Matrix.mul_assoc]
      _ = (-J (Fin 2) ℂ) * ((g : Mat4)ᵀ * J (Fin 2) ℂ * (g : Mat4)) := by
          rw [hgJT]; simp only [Matrix.mul_assoc]
      _ = (-J (Fin 2) ℂ) * J (Fin 2) ℂ := by rw [SymplecticGroup.mem_iff'.mp g.2]
      _ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  have hYQ : NormedSpace.exp Y * ((-J (Fin 2) ℂ) * Pᵀ * J (Fin 2) ℂ) = 1 := by
    rw [hexpY]
    calc (-J (Fin 2) ℂ) * (NormedSpace.exp (-L))ᵀ * J (Fin 2) ℂ *
            ((-J (Fin 2) ℂ) * Pᵀ * J (Fin 2) ℂ)
        = (-J (Fin 2) ℂ) * (NormedSpace.exp (-L))ᵀ * (J (Fin 2) ℂ * (-J (Fin 2) ℂ)) * Pᵀ *
            J (Fin 2) ℂ := by simp only [Matrix.mul_assoc]
      _ = (-J (Fin 2) ℂ) * ((NormedSpace.exp (-L))ᵀ * Pᵀ) * J (Fin 2) ℂ := by
          rw [Matrix.mul_neg, J_squared, neg_neg, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hexp_inv_T, mul_one, Matrix.neg_mul, J_squared, neg_neg]
  have hexp_eq : NormedSpace.exp Y = NormedSpace.exp L := by
    calc NormedSpace.exp Y
        = NormedSpace.exp Y * (((-J (Fin 2) ℂ) * Pᵀ * J (Fin 2) ℂ) * P) := by rw [hQP, mul_one]
      _ = (NormedSpace.exp Y * ((-J (Fin 2) ℂ) * Pᵀ * J (Fin 2) ℂ)) * P := by
          simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp L := by rw [hYQ, one_mul, hexpL]
  have hYL : J (Fin 2) ℂ * Lᵀ * J (Fin 2) ℂ = L :=
    eq_of_isHermitian_of_exp_eq hY_herm hL_herm hexp_eq
  rw [LieAlgebra.Symplectic.mem_sp_iff_J_mul_transpose_mul_J_eq, polarLog_apply,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, hYL]

/-- For `g ∈ G = Sp(1, 1)`, `K11` anticommutes with `polarLog g`. -/
theorem K11_mul_polarLog_mul_K11 {g : Sp2C} (hg : g ∈ G) :
    K11 * polarLog g * K11 = -polarLog g := by
  set P : Mat4 := (g : Mat4)ᴴ * (g : Mat4)
  set L : Mat4 := cfc Real.log P
  have hL_herm : L.IsHermitian := isHermitian_cfc_log_polar g
  have hexpL : NormedSpace.exp L = P := (polarGram_posDef g).exp_cfc_log
  set Z : Mat4 := K11 * (-L) * K11
  have hZ_herm : Z.IsHermitian := by
    change (K11 * (-L) * K11)ᴴ = K11 * (-L) * K11
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, K11_conjTranspose,
      Matrix.conjTranspose_neg, hL_herm.eq, Matrix.mul_assoc]
  have hexpZ : NormedSpace.exp Z = K11 * NormedSpace.exp (-L) * K11 :=
    Matrix.exp_units_conj unitK11 (-L)
  have hKP : (K11 * P * K11) * P = 1 := by
    calc (K11 * ((g : Mat4)ᴴ * (g : Mat4)) * K11) * ((g : Mat4)ᴴ * (g : Mat4))
        = K11 * (g : Mat4)ᴴ * ((g : Mat4) * K11 * (g : Mat4)ᴴ) * (g : Mat4) := by
          simp only [Matrix.mul_assoc]
      _ = K11 * ((g : Mat4)ᴴ * K11 * (g : Mat4)) := by
          rw [mul_K11_conjTranspose_of_mem_G hg]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mem_G_iff.mp hg, K11_mul_K11]
  have hZK : NormedSpace.exp Z * (K11 * P * K11) = 1 := by
    rw [hexpZ, ← hexpL]
    calc K11 * NormedSpace.exp (-L) * K11 * (K11 * NormedSpace.exp L * K11)
        = K11 * NormedSpace.exp (-L) * (K11 * K11) * NormedSpace.exp L * K11 := by
          simp only [Matrix.mul_assoc]
      _ = K11 * (NormedSpace.exp (-L) * NormedSpace.exp L) * K11 := by
          rw [K11_mul_K11, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [exp_neg_mul_exp, mul_one, K11_mul_K11]
  have hexp_eq : NormedSpace.exp Z = NormedSpace.exp L := by
    calc NormedSpace.exp Z
        = NormedSpace.exp Z * ((K11 * P * K11) * P) := by rw [hKP, mul_one]
      _ = (NormedSpace.exp Z * (K11 * P * K11)) * P := by simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp L := by rw [hZK, one_mul, hexpL]
  have hZL : K11 * (-L) * K11 = L :=
    eq_of_isHermitian_of_exp_eq hZ_herm hL_herm hexp_eq
  have hKL : K11 * L * K11 = -L := by
    calc K11 * L * K11
        = -(K11 * (-L) * K11) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      _ = -L := by rw [hZL]
  rw [polarLog_apply, Matrix.mul_smul, Matrix.smul_mul, hKL, smul_neg]

/-- `polarLog u = 0` whenever `u ∈ Sp(2)`. -/
theorem polarLog_eq_zero_of_mem_Sp2 {u : Sp2C} (hu : u ∈ Sp2) : polarLog u = 0 := by
  have hunit : (u : Mat4)ᴴ * (u : Mat4) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (mem_Sp2_iff.mp hu)
  have hc0 : cfc Real.log (1 : Mat4) = 0 := by
    rw [← NormedSpace.exp_zero (𝔸 := Mat4), Matrix.isHermitian_zero.cfc_log_exp]
  rw [polarLog_apply, hunit, hc0, smul_zero]

private lemma exp_mem_Sp2C_of_mem_sp {X : Mat4} (hX : X ∈ sp2C) :
    NormedSpace.exp X ∈ Sp2C := by
  have hJ : J (Fin 2) ℂ * Xᵀ * J (Fin 2) ℂ = X :=
    (LieAlgebra.Symplectic.mem_sp_iff_J_mul_transpose_mul_J_eq X).mp hX
  have hXT : Xᵀ = (↑(unitJ⁻¹) : Mat4) * (-X) * (unitJ : Mat4) := by
    change Xᵀ = (-J (Fin 2) ℂ) * (-X) * J (Fin 2) ℂ
    calc Xᵀ = (-1 : Mat4) * Xᵀ * (-1 : Mat4) := by simp
      _ = (J (Fin 2) ℂ * J (Fin 2) ℂ) * Xᵀ * (J (Fin 2) ℂ * J (Fin 2) ℂ) := by rw [J_squared]
      _ = J (Fin 2) ℂ * (J (Fin 2) ℂ * Xᵀ * J (Fin 2) ℂ) * J (Fin 2) ℂ := by
          simp only [Matrix.mul_assoc]
      _ = (-J (Fin 2) ℂ) * (-X) * J (Fin 2) ℂ := by
          rw [hJ]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hexpT : (NormedSpace.exp X)ᵀ = (-J (Fin 2) ℂ) * NormedSpace.exp (-X) * J (Fin 2) ℂ := by
    rw [← Matrix.exp_transpose, hXT, Matrix.exp_units_conj' unitJ (-X)]; rfl
  rw [SymplecticGroup.mem_iff', hexpT]
  calc (-J (Fin 2) ℂ) * NormedSpace.exp (-X) * J (Fin 2) ℂ * J (Fin 2) ℂ * NormedSpace.exp X
      = (-J (Fin 2) ℂ) * NormedSpace.exp (-X) * (J (Fin 2) ℂ * J (Fin 2) ℂ) *
          NormedSpace.exp X := by simp only [Matrix.mul_assoc]
    _ = J (Fin 2) ℂ * (NormedSpace.exp (-X) * NormedSpace.exp X) := by
        rw [J_squared]; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_one, neg_neg,
          Matrix.mul_assoc]
    _ = J (Fin 2) ℂ := by rw [exp_neg_mul_exp, mul_one]

/-- The polar deformation retraction `(t, g) ↦ g * exp(-t • polarLog g)` on `Sp(2, ℂ)`. -/
noncomputable def polarRetract (t : unitInterval) (g : Sp2C) : Sp2C :=
  g * ⟨NormedSpace.exp (-(t : ℝ) • polarLog g), by
    apply exp_mem_Sp2C_of_mem_sp
    have hsp := (LieAlgebra.Symplectic.mem_sp_iff_J_mul_transpose_mul_J_eq (polarLog g)).mp
      (polarLog_mem_sp g)
    rw [LieAlgebra.Symplectic.mem_sp_iff_J_mul_transpose_mul_J_eq, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, hsp]⟩

private lemma coe_polarRetract (t : unitInterval) (g : Sp2C) :
    (polarRetract t g : Mat4) = (g : Mat4) * NormedSpace.exp (-(t : ℝ) • polarLog g) :=
  rfl

/-- `polarRetract` is jointly continuous on `I × Sp(2, ℂ)`. -/
theorem continuous_polarRetract :
    Continuous (fun p : unitInterval × Sp2C ↦ polarRetract p.1 p.2) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun p : unitInterval × Sp2C ↦ (polarRetract p.1 p.2 : Mat4))
  simp_rw [coe_polarRetract]
  have h1 : Continuous (fun p : unitInterval × Sp2C ↦ (p.2 : Mat4)) :=
    continuous_subtype_val.comp continuous_snd
  have h2 : Continuous (fun p : unitInterval × Sp2C ↦ -(p.1 : ℝ) • polarLog p.2) :=
    ((continuous_subtype_val.comp continuous_fst).neg).smul
      (continuous_polarLog.comp continuous_snd)
  have hexp : Continuous (NormedSpace.exp : Mat4 → Mat4) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous
  exact h1.mul (hexp.comp h2)

/-- At `t = 0`, `polarRetract 0` is the identity on `Sp(2, ℂ)`. -/
@[simp]
theorem polarRetract_zero (g : Sp2C) : polarRetract 0 g = g := by
  ext1
  rw [coe_polarRetract, Set.Icc.coe_zero, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one]

/-- At `t = 1`, `polarRetract 1 g` lies in the maximal compact subgroup `Sp(2)`. -/
theorem polarRetract_one_mem_Sp2 (g : Sp2C) : polarRetract 1 g ∈ Sp2 := by
  rw [mem_Sp2_iff, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, coe_polarRetract,
    Set.Icc.coe_one, neg_one_smul]
  set H : Mat4 := polarLog g
  set L : Mat4 := cfc Real.log ((g : Mat4)ᴴ * (g : Mat4))
  have hHH : H + H = L := by
    change (1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L = L
    rw [← add_smul]; norm_num
  have hexpL : (g : Mat4)ᴴ * (g : Mat4) = NormedSpace.exp H * NormedSpace.exp H := by
    calc (g : Mat4)ᴴ * (g : Mat4)
        = NormedSpace.exp L := (polarGram_posDef g).exp_cfc_log.symm
      _ = NormedSpace.exp (H + H) := by rw [← hHH]
      _ = NormedSpace.exp H * NormedSpace.exp H := Matrix.exp_add_of_commute H H rfl
  have hEH : (NormedSpace.exp (-H))ᴴ = NormedSpace.exp (-H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_neg, polarLog_conjTranspose]
  calc ((g : Mat4) * NormedSpace.exp (-H))ᴴ * ((g : Mat4) * NormedSpace.exp (-H))
      = (NormedSpace.exp (-H))ᴴ * ((g : Mat4)ᴴ * (g : Mat4)) * NormedSpace.exp (-H) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp (-H) * NormedSpace.exp H) *
          (NormedSpace.exp H * NormedSpace.exp (-H)) := by
        rw [hEH, hexpL]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [exp_neg_mul_exp, exp_mul_exp_neg, mul_one]

/-- `polarRetract t` fixes every element `u ∈ Sp(2)` pointwise. -/
theorem polarRetract_eq_self_of_mem_Sp2 (t : unitInterval) {u : Sp2C} (hu : u ∈ Sp2) :
    polarRetract t u = u := by
  ext1
  rw [coe_polarRetract, polarLog_eq_zero_of_mem_Sp2 hu, smul_zero, NormedSpace.exp_zero, mul_one]

/-- `polarRetract t` preserves the indefinite real form `G = Sp(1, 1)`. -/
theorem polarRetract_mem_G (t : unitInterval) {g : Sp2C} (hg : g ∈ G) :
    polarRetract t g ∈ G := by
  rw [mem_G_iff, coe_polarRetract]
  set X : Mat4 := -(t : ℝ) • polarLog g
  have hXH : Xᴴ = X := by
    change (-(t : ℝ) • polarLog g)ᴴ = -(t : ℝ) • polarLog g
    rw [Matrix.conjTranspose_smul, star_trivial, polarLog_conjTranspose]
  have hexpH : (NormedSpace.exp X)ᴴ = NormedSpace.exp X := by
    rw [← Matrix.exp_conjTranspose, hXH]
  have hKX : K11 * X * K11 = -X := by
    change K11 * (-(t : ℝ) • polarLog g) * K11 = -(-(t : ℝ) • polarLog g)
    rw [Matrix.mul_smul, Matrix.smul_mul, K11_mul_polarLog_mul_K11 hg, smul_neg]
  have hKexp : K11 * NormedSpace.exp X * K11 = NormedSpace.exp (-X) := by
    rw [← hKX]
    exact (Matrix.exp_units_conj unitK11 X).symm
  calc ((g : Mat4) * NormedSpace.exp X)ᴴ * K11 * ((g : Mat4) * NormedSpace.exp X)
      = (NormedSpace.exp X)ᴴ * ((g : Mat4)ᴴ * K11 * (g : Mat4)) * NormedSpace.exp X := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp X * K11 * NormedSpace.exp X * (K11 * K11) := by
        rw [hexpH, mem_G_iff.mp hg, K11_mul_K11, mul_one]
    _ = NormedSpace.exp X * (K11 * NormedSpace.exp X * K11) * K11 := by
        simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp X * NormedSpace.exp (-X)) * K11 := by
        rw [hKexp, Matrix.mul_assoc]
    _ = K11 := by rw [exp_mul_exp_neg, one_mul]

/-- At `t = 1`, `polarRetract 1` maps `G = Sp(1, 1)` into `K = G ∩ Sp(2)`. -/
theorem polarRetract_one_mem_K {g : Sp2C} (hg : g ∈ G) : polarRetract 1 g ∈ K :=
  mem_K_iff_mem_G_and_mem_Sp2.mpr ⟨polarRetract_mem_G 1 hg, polarRetract_one_mem_Sp2 g⟩

end Polar

/-- Strong polar homotopy equivalence `Sp(2, ℂ) ≃ₕ Sp(2)`. -/
noncomputable def sp2CHomotopyEquivSp2 : Sp2C ≃ₕ ↥Sp2 where
  toFun :=
    { toFun := fun g ↦ ⟨polarRetract 1 g, polarRetract_one_mem_Sp2 g⟩
      continuous_toFun := continuous_induced_rng.mpr
        (continuous_polarRetract.comp (continuous_const.prodMk continuous_id)) }
  invFun :=
    { toFun := Subtype.val
      continuous_toFun := continuous_subtype_val }
  left_inv :=
    ContinuousMap.Homotopic.symm
      ⟨{ toFun := fun p ↦ polarRetract p.1 p.2
         continuous_toFun := continuous_polarRetract
         map_zero_left := polarRetract_zero
         map_one_left := fun _ ↦ rfl }⟩
  right_inv := by
    have heq :
        ({ toFun := fun g ↦ ⟨polarRetract 1 g, polarRetract_one_mem_Sp2 g⟩
           continuous_toFun := continuous_induced_rng.mpr
             (continuous_polarRetract.comp (continuous_const.prodMk continuous_id)) } :
             C(Sp2C, ↥Sp2)).comp ⟨Subtype.val, continuous_subtype_val⟩ =
          ContinuousMap.id ↥Sp2 := by
      ext1 u
      exact Subtype.ext (polarRetract_eq_self_of_mem_Sp2 1 u.2)
    rw [heq]

/-- Strong polar homotopy equivalence `G ≃ₕ K` between `G = Sp(1, 1)` and `K ≅ SU(2) × SU(2)`. -/
noncomputable def gHomotopyEquivK : ↥G ≃ₕ ↥K where
  toFun :=
    { toFun := fun g ↦ ⟨polarRetract 1 g.1, polarRetract_one_mem_K g.2⟩
      continuous_toFun := continuous_induced_rng.mpr
        (continuous_polarRetract.comp (continuous_const.prodMk continuous_subtype_val)) }
  invFun :=
    { toFun := fun k ↦ ⟨k.1, K_le_G k.2⟩
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val }
  left_inv :=
    ContinuousMap.Homotopic.symm
      ⟨{ toFun := fun p ↦ ⟨polarRetract p.1 p.2.1, polarRetract_mem_G p.1 p.2.2⟩
         continuous_toFun := continuous_induced_rng.mpr
           (continuous_polarRetract.comp
             (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
         map_zero_left := fun g ↦ Subtype.ext (polarRetract_zero g.1)
         map_one_left := fun _ ↦ rfl }⟩
  right_inv := by
    have heq :
        ({ toFun := fun g : ↥G ↦ ⟨polarRetract 1 g.1, polarRetract_one_mem_K g.2⟩
           continuous_toFun := continuous_induced_rng.mpr
             (continuous_polarRetract.comp (continuous_const.prodMk continuous_subtype_val)) } :
             C(↥G, ↥K)).comp
          ⟨fun k : ↥K ↦ ⟨k.1, K_le_G k.2⟩,
            continuous_induced_rng.mpr continuous_subtype_val⟩ =
          ContinuousMap.id ↥K := by
      ext1 k
      exact Subtype.ext (polarRetract_eq_self_of_mem_Sp2 1 (K_le_Sp2 k.2))
    rw [heq]

/-- `G = Sp(1, 1)` is simply connected via its polar homotopy equivalence with `K`. -/
scoped instance simplyConnectedSpace_G : SimplyConnectedSpace ↥G :=
  gHomotopyEquivK.simplyConnectedSpace

/-- `G = Sp(1, 1)` is path-connected. -/
scoped instance pathConnectedSpace_G : PathConnectedSpace ↥G :=
  inferInstance

/-- `G = Sp(1, 1)` is connected. -/
scoped instance connectedSpace_G : ConnectedSpace ↥G :=
  inferInstance

/-- The subgroup `G = Sp(1, 1)` is path-connected as a subset of `Sp(2, ℂ)`. -/
theorem isPathConnected_G : IsPathConnected (G : Set Sp2C) :=
  @isPathConnected_iff_pathConnectedSpace _ _ (G : Set Sp2C) |>.mpr pathConnectedSpace_G

/-- The subgroup `G = Sp(1, 1)` is connected as a subset of `Sp(2, ℂ)`. -/
theorem isConnected_G : IsConnected (G : Set Sp2C) :=
  isPathConnected_G.isConnected

/-! ### Part 2: Topological group isomorphism `Sp(2) ≃ₜ* U(2, ℍ)` -/

private def idxSplit (u : Fin 2 ⊕ Fin 2) : Fin 2 × Fin 2 :=
  match u with
  | .inl i => (i, 0)
  | .inr i => (i, 1)

private noncomputable def quatMatrixToMat4 :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] →⋆ₐ[ℝ] Mat4 where
  toFun Q := Matrix.of fun u v ↦
    Quaternion.toComplexMatrix (Q (idxSplit u).1 (idxSplit v).1) (idxSplit u).2 (idxSplit v).2
  map_one' := by
    ext u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [idxSplit, Matrix.one_apply]
  map_mul' P Q := by
    ext u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [idxSplit, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      ring
  map_zero' := by ext u v; simp
  map_add' P Q := by ext u v; simp [map_add]
  commutes' r := by
    ext u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [idxSplit, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  map_star' Q := by
    ext u v
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, map_star]

private def mat4ToQuatMatrix : Mat4 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] where
  toFun M := Matrix.of fun i j ↦
    ⟨(M (.inl i) (.inl j)).re, (M (.inl i) (.inl j)).im,
      (M (.inl i) (.inr j)).re, (M (.inl i) (.inr j)).im⟩
  map_add' M N := by ext i j <;> simp
  map_smul' r M := by ext i j <;> simp [Complex.real_smul]

private lemma mat4ToQuatMatrix_quatMatrixToMat4 (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    mat4ToQuatMatrix (quatMatrixToMat4 Q) = Q := by
  ext i j <;>
    simp [mat4ToQuatMatrix, quatMatrixToMat4, idxSplit, Quaternion.toComplexMatrix_apply]

private lemma quatMatrixToMat4_injective : Function.Injective quatMatrixToMat4 :=
  Function.LeftInverse.injective mat4ToQuatMatrix_quatMatrixToMat4

private lemma transpose_mul_J_quatMatrixToMat4 (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (quatMatrixToMat4 Q)ᵀ * J (Fin 2) ℂ = J (Fin 2) ℂ * (quatMatrixToMat4 Q)ᴴ := by
  ext u v
  rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [quatMatrixToMat4, idxSplit, Quaternion.toComplexMatrix_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Complex.ext_iff, Function.swap]

private lemma quatMatrixToMat4_mem_Sp2C {Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :
    quatMatrixToMat4 Q ∈ Sp2C := by
  have hU : quatMatrixToMat4 Q ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
    Unitary.map_mem quatMatrixToMat4 hQ
  have hHM : (quatMatrixToMat4 Q)ᴴ * quatMatrixToMat4 Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [SymplecticGroup.mem_iff', transpose_mul_J_quatMatrixToMat4, Matrix.mul_assoc, hHM, mul_one]

private lemma quatMatrixToMat4_mat4ToQuatMatrix_of_mem_Sp2 {g : Sp2C} (hg : g ∈ Sp2) :
    quatMatrixToMat4 (mat4ToQuatMatrix (g : Mat4)) = (g : Mat4) := by
  set M : Mat4 := (g : Mat4)
  have hsymp : Mᵀ * J (Fin 2) ℂ * M = J (Fin 2) ℂ := SymplecticGroup.mem_iff'.mp g.2
  have hunit : M * Mᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (mem_Sp2_iff.mp hg)
  have hrel : Mᵀ * J (Fin 2) ℂ = J (Fin 2) ℂ * Mᴴ := by
    calc Mᵀ * J (Fin 2) ℂ
        = Mᵀ * J (Fin 2) ℂ * (M * Mᴴ) := by rw [hunit, mul_one]
      _ = (Mᵀ * J (Fin 2) ℂ * M) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = J (Fin 2) ℂ * Mᴴ := by rw [hsymp]
  have hdiag : ∀ i j : Fin 2, M (.inr i) (.inr j) = star (M (.inl i) (.inl j)) := by
    intro i j
    have h := congrFun (congrFun hrel (.inl j)) (.inr i)
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J] using
        (congrArg star h).symm
  have hoff : ∀ i j : Fin 2, M (.inr i) (.inl j) = -star (M (.inl i) (.inr j)) := by
    intro i j
    have h := congrFun (congrFun hrel (.inl j)) (.inl i)
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, neg_zero, mul_zero, mul_one, zero_mul, neg_one_mul,
        add_zero, zero_add] at h
      exact h
  ext u v
  rcases u with i | i <;> rcases v with j | j
  · simp [quatMatrixToMat4, mat4ToQuatMatrix, idxSplit, Quaternion.toComplexMatrix_apply]
  · simp [quatMatrixToMat4, mat4ToQuatMatrix, idxSplit, Quaternion.toComplexMatrix_apply]
  · rw [hoff i j]
    simp [quatMatrixToMat4, mat4ToQuatMatrix, idxSplit, Quaternion.toComplexMatrix_apply,
      Complex.ext_iff]
  · rw [hdiag i j]
    simp [quatMatrixToMat4, mat4ToQuatMatrix, idxSplit, Quaternion.toComplexMatrix_apply,
      Complex.ext_iff]

private lemma mat4ToQuatMatrix_mem_unitary {g : Sp2C} (hg : g ∈ Sp2) :
    mat4ToQuatMatrix (g : Mat4) ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  set Q := mat4ToQuatMatrix (g : Mat4)
  have hQM : quatMatrixToMat4 Q = (g : Mat4) := quatMatrixToMat4_mat4ToQuatMatrix_of_mem_Sp2 hg
  have hU : quatMatrixToMat4 Q ∈ unitary Mat4 := hQM ▸ mem_Sp2_iff.mp hg
  rw [Unitary.mem_iff]
  exact ⟨quatMatrixToMat4_injective (by rw [map_mul, map_star, map_one, (Unitary.mem_iff.mp hU).1]),
    quatMatrixToMat4_injective (by rw [map_mul, map_star, map_one, (Unitary.mem_iff.mp hU).2])⟩

/-- Topological group isomorphism `Sp(2) ≃ₜ* U(2, ℍ)` identifying the compact symplectic group
with `2 × 2` quaternionic unitary matrices. -/
noncomputable def sp2ContinuousMulEquivQuat :
    ↥Sp2 ≃ₜ* unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) where
  toFun g := ⟨mat4ToQuatMatrix (g.1 : Mat4), mat4ToQuatMatrix_mem_unitary g.2⟩
  invFun Q := ⟨⟨quatMatrixToMat4 Q.1, quatMatrixToMat4_mem_Sp2C Q.2⟩,
    mem_Sp2_iff.mpr (Unitary.map_mem quatMatrixToMat4 Q.2)⟩
  left_inv g := Subtype.ext (Subtype.ext (quatMatrixToMat4_mat4ToQuatMatrix_of_mem_Sp2 g.2))
  right_inv Q := Subtype.ext (mat4ToQuatMatrix_quatMatrixToMat4 Q.1)
  map_mul' g₁ g₂ := Subtype.ext <| quatMatrixToMat4_injective <| by
    change quatMatrixToMat4 (mat4ToQuatMatrix ((g₁.1 * g₂.1 : Sp2C) : Mat4)) =
      quatMatrixToMat4 (mat4ToQuatMatrix (g₁.1 : Mat4) * mat4ToQuatMatrix (g₂.1 : Mat4))
    rw [quatMatrixToMat4_mat4ToQuatMatrix_of_mem_Sp2 (Sp2.mul_mem g₁.2 g₂.2), map_mul,
      quatMatrixToMat4_mat4ToQuatMatrix_of_mem_Sp2 g₁.2,
      quatMatrixToMat4_mat4ToQuatMatrix_of_mem_Sp2 g₂.2]
    rfl
  continuous_toFun :=
    continuous_induced_rng.mpr
      (mat4ToQuatMatrix.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun :=
    continuous_induced_rng.mpr
      (continuous_induced_rng.mpr
        (quatMatrixToMat4.toAlgHom.toLinearMap.continuous_of_finiteDimensional.comp
          continuous_subtype_val))

/-! ### Quaternionic Cayley charts on `U(2, ℍ)` and Van Kampen simple connectivity -/

/-- Purely imaginary (skew-conjugate) Hamilton quaternions `{x : ℍ[ℝ] // x + star x = 0}`. -/
abbrev SkewQuat := { x : ℍ[ℝ] // x + star x = 0 }

private lemma two_quat_ne_zero : (2 : ℍ[ℝ]) ≠ 0 := fun h ↦ by
  have hre := congrArg (fun q : ℍ[ℝ] ↦ q.re) h
  rw [← one_add_one_eq_two, Quaternion.re_add, Quaternion.re_one, Quaternion.re_zero] at hre
  norm_num at hre

private lemma commute_two_inv_quat (q : ℍ[ℝ]) : Commute ((2 : ℍ[ℝ])⁻¹) q := by
  have h2 : ((2 : ℝ) : ℍ[ℝ]) = 2 := by
    rw [← one_add_one_eq_two, Quaternion.coe_add, Quaternion.coe_one, one_add_one_eq_two]
  have hr : (2 : ℍ[ℝ])⁻¹ = algebraMap ℝ ℍ[ℝ] (2 : ℝ)⁻¹ := by
    rw [Quaternion.algebraMap_def, Quaternion.coe_inv, h2]
  rw [hr]
  exact Algebra.commute_algebraMap_left (2 : ℝ)⁻¹ q

private lemma skewQuat_star (x : SkewQuat) : star x.1 = -x.1 :=
  eq_neg_of_add_eq_zero_right x.2

private lemma skewQuat_re (x : SkewQuat) : x.1.re = 0 := by
  have h := congrArg (fun q : ℍ[ℝ] ↦ q.re) x.2
  simp only [Quaternion.self_add_star', Quaternion.re_coe, Quaternion.re_zero] at h
  linarith

private noncomputable def cayleyDenom (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) : ℍ[ℝ] :=
  ((1 + Quaternion.normSq x₁ : ℝ) : ℍ[ℝ]) - x₀.1

private lemma cayleyDenom_re_pos (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    0 < (cayleyDenom x₀ x₁).re := by
  simp only [cayleyDenom, Quaternion.re_sub, Quaternion.re_coe, skewQuat_re, sub_zero]
  linarith [Quaternion.normSq_nonneg (a := x₁)]

private lemma cayleyDenom_ne_zero (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    cayleyDenom x₀ x₁ ≠ 0 := by
  intro hz
  have h := cayleyDenom_re_pos x₀ x₁
  rw [hz, Quaternion.re_zero] at h
  exact lt_irrefl 0 h

private def skewQuatMat (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  !![x₀.1, -star x₁; x₁, 0]

private lemma skewQuatMat_conjTranspose (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    (skewQuatMat x₀ x₁)ᴴ = -skewQuatMat x₀ x₁ := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [skewQuatMat, skewQuat_star]

private noncomputable def cayleyRightInv (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  let d := cayleyDenom x₀ x₁
  !![d⁻¹, -d⁻¹ * star x₁; x₁ * d⁻¹, 1 - x₁ * d⁻¹ * star x₁]

private lemma one_sub_skewQuatMat_mul_inv (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    (1 - skewQuatMat x₀ x₁) * cayleyRightInv x₀ x₁ = 1 := by
  set d := cayleyDenom x₀ x₁
  have hd : d ≠ 0 := cayleyDenom_ne_zero x₀ x₁
  have hd_eq : 1 - x₀.1 + star x₁ * x₁ = d := by
    rw [Quaternion.star_mul_self]
    simp only [d, cayleyDenom, Quaternion.coe_add, Quaternion.coe_one]
    abel
  refine Matrix.ext fun i j ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp only [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      zero_ne_one, zero_sub, neg_neg]
    rw [← mul_assoc (star x₁) x₁ d⁻¹, ← add_mul, hd_eq, mul_inv_cancel₀ hd]
  · simp only [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      zero_ne_one, zero_sub, neg_neg]
    calc (1 - x₀.1) * (-d⁻¹ * star x₁) + star x₁ * (1 - x₁ * d⁻¹ * star x₁)
        = -((1 - x₀.1 + star x₁ * x₁) * d⁻¹) * star x₁ + star x₁ := by
          simp only [mul_sub, mul_one, mul_neg, neg_mul, add_mul, mul_assoc]
          abel
      _ = -(d * d⁻¹) * star x₁ + star x₁ := by rw [hd_eq]
      _ = 0 := by rw [mul_inv_cancel₀ hd, neg_one_mul, neg_add_cancel]
  · simp [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  · simp [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

private lemma inv_mul_one_sub_skewQuatMat (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    cayleyRightInv x₀ x₁ * (1 - skewQuatMat x₀ x₁) = 1 := by
  set d := cayleyDenom x₀ x₁
  have hd : d ≠ 0 := cayleyDenom_ne_zero x₀ x₁
  have hd_eq : 1 - x₀.1 + star x₁ * x₁ = d := by
    rw [Quaternion.star_mul_self]
    simp only [d, cayleyDenom, Quaternion.coe_add, Quaternion.coe_one]
    abel
  refine Matrix.ext fun i j ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp only [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      one_ne_zero, zero_sub]
    calc d⁻¹ * (1 - x₀.1) + (-d⁻¹ * star x₁) * -x₁
        = d⁻¹ * (1 - x₀.1 + star x₁ * x₁) := by
          simp only [neg_mul, mul_neg, neg_neg, mul_add, mul_assoc]
      _ = d⁻¹ * d := by rw [hd_eq]
      _ = 1 := inv_mul_cancel₀ hd
  · simp [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      one_ne_zero, zero_sub]
    calc x₁ * d⁻¹ * (1 - x₀.1) + (1 - x₁ * d⁻¹ * star x₁) * -x₁
        = x₁ * (d⁻¹ * (1 - x₀.1 + star x₁ * x₁)) - x₁ := by
          simp only [sub_mul, one_mul, mul_neg, mul_add, mul_assoc]
          abel
      _ = x₁ * (d⁻¹ * d) - x₁ := by rw [hd_eq]
      _ = 0 := by rw [inv_mul_cancel₀ hd, mul_one, sub_self]
  · simp [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

/-- The quaternionic Cayley map `(1 + X) * (1 - X)⁻¹` sending `(x₀, x₁) ∈ SkewQuat × ℍ[ℝ]` into
`unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])`. -/
noncomputable def cayleyQuat (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
  ⟨(1 + skewQuatMat x₀ x₁) * cayleyRightInv x₀ x₁, by
    set X := skewQuatMat x₀ x₁
    set R := cayleyRightInv x₀ x₁
    have h1R : (1 - X) * R = 1 := one_sub_skewQuatMat_mul_inv x₀ x₁
    have hR1 : R * (1 - X) = 1 := inv_mul_one_sub_skewQuatMat x₀ x₁
    have h1XH : (1 - X)ᴴ = 1 + X := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, skewQuatMat_conjTranspose,
        sub_neg_eq_add]
    have h1X_posH : (1 + X)ᴴ = 1 - X := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, skewQuatMat_conjTranspose,
        ← sub_eq_add_neg]
    have hRH1 : Rᴴ * (1 + X) = 1 := by
      simpa [Matrix.conjTranspose_mul, h1XH] using congrArg Matrix.conjTranspose h1R
    have h1RH : (1 + X) * Rᴴ = 1 := by
      simpa [Matrix.conjTranspose_mul, h1XH] using congrArg Matrix.conjTranspose hR1
    have hcommX : (1 - X) * (1 + X) = (1 + X) * (1 - X) := by
      simp only [mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul]; abel
    have hcommR : (1 + X) * R = R * (1 + X) := by
      calc (1 + X) * R
          = (R * (1 - X)) * (1 + X) * R := by rw [hR1, one_mul]
        _ = R * ((1 - X) * (1 + X)) * R := by simp only [Matrix.mul_assoc]
        _ = R * (1 + X) * ((1 - X) * R) := by rw [hcommX]; simp only [Matrix.mul_assoc]
        _ = R * (1 + X) := by rw [h1R, mul_one]
    rw [Unitary.mem_iff]
    simp only [Matrix.star_eq_conjTranspose]
    constructor
    · calc ((1 + X) * R)ᴴ * ((1 + X) * R)
          = Rᴴ * ((1 - X) * (1 + X)) * R := by
            rw [Matrix.conjTranspose_mul, h1X_posH]; simp only [Matrix.mul_assoc]
        _ = (Rᴴ * (1 + X)) * ((1 - X) * R) := by rw [hcommX]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRH1, h1R, mul_one]
    · calc ((1 + X) * R) * ((1 + X) * R)ᴴ
          = (R * (1 + X)) * ((R * (1 + X))ᴴ) := by rw [hcommR]
        _ = R * ((1 + X) * (1 - X)) * Rᴴ := by
            rw [Matrix.conjTranspose_mul, h1X_posH]; simp only [Matrix.mul_assoc]
        _ = (R * (1 - X)) * ((1 + X) * Rᴴ) := by rw [← hcommX]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR1, h1RH, mul_one]⟩

private lemma cayleyQuat_apply_zero_zero (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    (cayleyQuat x₀ x₁).1 0 0 = (2 : ℍ[ℝ]) * (cayleyDenom x₀ x₁)⁻¹ - 1 := by
  set d := cayleyDenom x₀ x₁
  have hd : d ≠ 0 := cayleyDenom_ne_zero x₀ x₁
  have hnum : (1 + x₀.1) - star x₁ * x₁ = (2 : ℍ[ℝ]) - d := by
    rw [Quaternion.star_mul_self]
    simp only [d, cayleyDenom, Quaternion.coe_add, Quaternion.coe_one]
    rw [show (2 : ℍ[ℝ]) = 1 + 1 from one_add_one_eq_two.symm]
    abel
  change ((1 + skewQuatMat x₀ x₁) * cayleyRightInv x₀ x₁) 0 0 = (2 : ℍ[ℝ]) * d⁻¹ - 1
  simp only [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    zero_ne_one, zero_add]
  calc (1 + x₀.1) * d⁻¹ + -star x₁ * (x₁ * d⁻¹)
      = ((1 + x₀.1) - star x₁ * x₁) * d⁻¹ := by rw [sub_mul, neg_mul, mul_assoc]; rfl
    _ = ((2 : ℍ[ℝ]) - d) * d⁻¹ := by rw [hnum]
    _ = (2 : ℍ[ℝ]) * d⁻¹ - 1 := by rw [sub_mul, mul_inv_cancel₀ hd]

private lemma cayleyQuat_apply_one_zero (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    (cayleyQuat x₀ x₁).1 1 0 = x₁ * ((2 : ℍ[ℝ]) * (cayleyDenom x₀ x₁)⁻¹) := by
  change ((1 + skewQuatMat x₀ x₁) * cayleyRightInv x₀ x₁) 1 0 =
    x₁ * ((2 : ℍ[ℝ]) * (cayleyDenom x₀ x₁)⁻¹)
  simp only [skewQuatMat, cayleyRightInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    one_ne_zero, zero_add, add_zero, one_mul]
  rw [← mul_add, two_mul]

/-- Every Cayley matrix `cayleyQuat x₀ x₁` has `(0, 0)` entry different from `-1`. -/
theorem cayleyQuat_apply_zero_zero_ne_neg_one (x₀ : SkewQuat) (x₁ : ℍ[ℝ]) :
    (cayleyQuat x₀ x₁).1 0 0 ≠ -1 := by
  intro h
  have h1 : (1 : ℍ[ℝ]) + (cayleyQuat x₀ x₁).1 0 0 = 0 := by rw [h, add_neg_cancel]
  rw [cayleyQuat_apply_zero_zero, add_sub_cancel] at h1
  rcases mul_eq_zero.mp h1 with h2 | hd
  · exact two_quat_ne_zero h2
  · exact inv_ne_zero (cayleyDenom_ne_zero x₀ x₁) hd

private lemma continuous_normSq_quat : Continuous (Quaternion.normSq : ℍ[ℝ] → ℝ) := by
  have heq : (Quaternion.normSq : ℍ[ℝ] → ℝ) = fun q : ℍ[ℝ] ↦ ‖q‖ * ‖q‖ :=
    funext fun q ↦ Quaternion.normSq_eq_norm_mul_self (a := q)
  rw [heq]
  exact continuous_norm.mul continuous_norm

private lemma continuous_cayleyQuat :
    Continuous (fun p : SkewQuat × ℍ[ℝ] ↦ cayleyQuat p.1 p.2) := by
  refine continuous_induced_rng.mpr ?_
  have hcoe : Continuous (algebraMap ℝ ℍ[ℝ]) :=
    (Algebra.linearMap ℝ ℍ[ℝ]).continuous_of_finiteDimensional
  have hd_inv : Continuous (fun p : SkewQuat × ℍ[ℝ] ↦ (cayleyDenom p.1 p.2)⁻¹) :=
    ((hcoe.comp (continuous_const.add (continuous_normSq_quat.comp continuous_snd))).sub
      (continuous_subtype_val.comp continuous_fst)).inv₀
      (fun p ↦ cayleyDenom_ne_zero p.1 p.2)
  have hX : Continuous (fun p : SkewQuat × ℍ[ℝ] ↦ 1 + skewQuatMat p.1 p.2) := by
    refine continuous_const.add (continuous_matrix fun i j ↦ ?_)
    fin_cases i <;> fin_cases j
    · exact continuous_subtype_val.comp continuous_fst
    · exact (continuous_star.comp continuous_snd).neg
    · exact continuous_snd
    · exact continuous_const
  have hR : Continuous (fun p : SkewQuat × ℍ[ℝ] ↦ cayleyRightInv p.1 p.2) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hd_inv
    · exact hd_inv.neg.mul (continuous_star.comp continuous_snd)
    · exact continuous_snd.mul hd_inv
    · exact continuous_const.sub
        ((continuous_snd.mul hd_inv).mul (continuous_star.comp continuous_snd))
  exact hX.mul hR

/-- Open chart `U₊ = {M ∈ U(2, ℍ) | M 0 0 ≠ -1}` in `U(2, ℍ)`. -/
def uPlusQuat : Set (unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :=
  {M | M.1 0 0 ≠ -1}

/-- Membership in `uPlusQuat` holds iff the `(0, 0)` entry differs from `-1`. -/
@[simp]
theorem mem_uPlusQuat_iff {M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])} :
    M ∈ uPlusQuat ↔ M.1 0 0 ≠ -1 :=
  Iff.rfl

/-- Open chart `U₋ = {M ∈ U(2, ℍ) | M 0 0 ≠ 1}` in `U(2, ℍ)`. -/
def uMinusQuat : Set (unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :=
  {M | M.1 0 0 ≠ 1}

/-- Membership in `uMinusQuat` holds iff the `(0, 0)` entry differs from `1`. -/
@[simp]
theorem mem_uMinusQuat_iff {M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])} :
    M ∈ uMinusQuat ↔ M.1 0 0 ≠ 1 :=
  Iff.rfl

private lemma continuous_u2h_entry (i j : Fin 2) :
    Continuous (fun M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦ M.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val :
      Continuous (Subtype.val : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) →
        Matrix (Fin 2) (Fin 2) ℍ[ℝ])))

/-- `uPlusQuat` is open in `U(2, ℍ)`. -/
theorem isOpen_uPlusQuat : IsOpen uPlusQuat :=
  isOpen_compl_singleton.preimage (continuous_u2h_entry 0 0)

/-- `uMinusQuat` is open in `U(2, ℍ)`. -/
theorem isOpen_uMinusQuat : IsOpen uMinusQuat :=
  isOpen_compl_singleton.preimage (continuous_u2h_entry 0 0)

/-- The open sets `uPlusQuat` and `uMinusQuat` cover `U(2, ℍ)`. -/
theorem interior_uPlusQuat_union_interior_uMinusQuat :
    interior uPlusQuat ∪ interior uMinusQuat = Set.univ := by
  rw [isOpen_uPlusQuat.interior_eq, isOpen_uMinusQuat.interior_eq]
  ext M
  simp only [Set.mem_union, mem_uPlusQuat_iff, mem_uMinusQuat_iff, Set.mem_univ, iff_true]
  by_cases h : M.1 0 0 = -1
  · right
    rw [h]
    intro h1
    have hre := congrArg (fun q : ℍ[ℝ] ↦ q.re) h1
    norm_num at hre
  · exact Or.inl h

private def quatFiberEmbed (q : unitary ℍ[ℝ]) :
    unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
  ⟨!![1, 0; 0, q.1], by
    rw [Unitary.mem_iff]
    obtain ⟨hq1, hq2⟩ := Unitary.mem_iff.mp q.2
    constructor <;>
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, hq1, hq2]⟩

private lemma continuous_quatFiberEmbed : Continuous quatFiberEmbed := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_subtype_val

private lemma normSq_col_zero_of_mem_unitary (M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :
    Quaternion.normSq (M.1 0 0) + Quaternion.normSq (M.1 1 0) = 1 := by
  have h := congrFun (congrFun (Unitary.mem_iff.mp M.2).1 0) 0
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Quaternion.star_mul_self, Matrix.one_apply, ↓reduceIte] at h
  have hre := congrArg (fun q : ℍ[ℝ] ↦ q.re) h
  simpa using hre

private lemma one_add_ne_zero_of_mem_uPlusQuat (M : ↥uPlusQuat) :
    (1 : ℍ[ℝ]) + M.1.1 0 0 ≠ 0 := by
  intro hz
  apply M.2
  calc M.1.1 0 0 = (1 + M.1.1 0 0) - 1 := (add_sub_cancel_left _ _).symm
    _ = -1 := by rw [hz, zero_sub]

private noncomputable def uPlusToX1 (M : ↥uPlusQuat) : ℍ[ℝ] :=
  M.1.1 1 0 * ((1 : ℍ[ℝ]) + M.1.1 0 0)⁻¹

private noncomputable def uPlusToX0 (M : ↥uPlusQuat) : SkewQuat :=
  ⟨((1 + Quaternion.normSq (uPlusToX1 M) : ℝ) : ℍ[ℝ]) -
      (2 : ℍ[ℝ]) * ((1 : ℍ[ℝ]) + M.1.1 0 0)⁻¹,
    by
      set a : ℍ[ℝ] := M.1.1 0 0
      set b : ℍ[ℝ] := M.1.1 1 0
      have ha1 : (1 : ℍ[ℝ]) + a ≠ 0 := one_add_ne_zero_of_mem_uPlusQuat M
      have hns1 : Quaternion.normSq (1 + a) ≠ 0 := Quaternion.normSq_ne_zero.mpr ha1
      have hab : Quaternion.normSq a + Quaternion.normSq b = 1 :=
        normSq_col_zero_of_mem_unitary M.1
      have hx1_ns : Quaternion.normSq (uPlusToX1 M) =
          (1 - Quaternion.normSq a) * (Quaternion.normSq (1 + a))⁻¹ := by
        change Quaternion.normSq (b * (1 + a)⁻¹) = _
        rw [map_mul, Quaternion.normSq_inv]
        congr 1; linarith
      have hns_add : Quaternion.normSq (1 + a) = 1 + Quaternion.normSq a + 2 * a.re := by
        rw [Quaternion.normSq_add, map_one, one_mul, Quaternion.re_star]
      have hinv_re : (((1 : ℍ[ℝ]) + a)⁻¹).re =
          (Quaternion.normSq (1 + a))⁻¹ * (1 + a.re) := by
        rw [Quaternion.inv_def, Quaternion.re_smul, star_add, star_one, Quaternion.re_add,
          Quaternion.re_one, Quaternion.re_star, smul_eq_mul]
      have h2re : ((2 : ℍ[ℝ]) * (1 + a)⁻¹).re = 2 * ((1 + a)⁻¹).re := by
        rw [two_mul, Quaternion.re_add, two_mul]
      have hre0 : (((1 + Quaternion.normSq (uPlusToX1 M) : ℝ) : ℍ[ℝ]) -
          (2 : ℍ[ℝ]) * (1 + a)⁻¹).re = 0 := by
        simp only [Quaternion.re_sub, Quaternion.re_coe, h2re, hinv_re, hx1_ns]
        field_simp [hns1]
        linarith [hns_add]
      rw [Quaternion.self_add_star', hre0, mul_zero, Quaternion.coe_zero]⟩

private lemma cayleyQuat_uPlus_col_zero (M : ↥uPlusQuat) :
    (cayleyQuat (uPlusToX0 M) (uPlusToX1 M)).1 0 0 = M.1.1 0 0 ∧
    (cayleyQuat (uPlusToX0 M) (uPlusToX1 M)).1 1 0 = M.1.1 1 0 := by
  set a : ℍ[ℝ] := M.1.1 0 0
  set b : ℍ[ℝ] := M.1.1 1 0
  have ha1 : (1 : ℍ[ℝ]) + a ≠ 0 := one_add_ne_zero_of_mem_uPlusQuat M
  have h2 : (2 : ℍ[ℝ]) ≠ 0 := two_quat_ne_zero
  have hd : cayleyDenom (uPlusToX0 M) (uPlusToX1 M) = (2 : ℍ[ℝ]) * (1 + a)⁻¹ := by
    change ((1 + Quaternion.normSq (uPlusToX1 M) : ℝ) : ℍ[ℝ]) -
      (((1 + Quaternion.normSq (uPlusToX1 M) : ℝ) : ℍ[ℝ]) - (2 : ℍ[ℝ]) * (1 + a)⁻¹) = _
    abel
  have h2d_inv : (2 : ℍ[ℝ]) * (cayleyDenom (uPlusToX0 M) (uPlusToX1 M))⁻¹ = 1 + a := by
    rw [hd]
    have hc : Commute ((2 : ℍ[ℝ])⁻¹) ((1 + a)⁻¹) := commute_two_inv_quat (1 + a)⁻¹
    have hmul : ((2 : ℍ[ℝ]) * (1 + a)⁻¹) * ((2 : ℍ[ℝ])⁻¹ * (1 + a)) = 1 := by
      calc (2 : ℍ[ℝ]) * (1 + a)⁻¹ * ((2 : ℍ[ℝ])⁻¹ * (1 + a))
          = (2 : ℍ[ℝ]) * ((2 : ℍ[ℝ])⁻¹ * ((1 + a)⁻¹ * (1 + a))) := by
            simp only [mul_assoc]
            rw [← mul_assoc (1 + a)⁻¹ (2 : ℍ[ℝ])⁻¹, hc.symm.eq, mul_assoc]
        _ = 1 := by rw [inv_mul_cancel₀ ha1, mul_one, mul_inv_cancel₀ h2]
    rw [inv_eq_of_mul_eq_one_right hmul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  refine ⟨?_, ?_⟩
  · rw [cayleyQuat_apply_zero_zero, h2d_inv, add_sub_cancel_left]
  · rw [cayleyQuat_apply_one_zero, h2d_inv]
    change (b * (1 + a)⁻¹) * (1 + a) = b
    rw [mul_assoc, inv_mul_cancel₀ ha1, mul_one]

private lemma uPlus_star_cayley_mul_entries (M : ↥uPlusQuat) :
    let W : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
      star (cayleyQuat (uPlusToX0 M) (uPlusToX1 M)) * M.1
    W.1 0 0 = 1 ∧ W.1 1 0 = 0 ∧ W.1 0 1 = 0 := by
  set C := cayleyQuat (uPlusToX0 M) (uPlusToX1 M)
  set W : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := star C * M.1
  obtain ⟨h00, h10⟩ := cayleyQuat_uPlus_col_zero M
  have hW00 : W.1 0 0 = 1 := by
    have hCC := congrFun (congrFun (Unitary.mem_iff.mp C.2).1 0) 0
    simp only [W, Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at hCC ⊢
    rwa [← h00, ← h10]
  have hW10 : W.1 1 0 = 0 := by
    have hns := normSq_col_zero_of_mem_unitary W
    rw [hW00, map_one] at hns
    exact Quaternion.normSq_eq_zero.mp (by linarith)
  have hW01 : W.1 0 1 = 0 := by
    have hWW := congrFun (congrFun (Unitary.mem_iff.mp W.2).2 0) 0
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, hW00, Quaternion.self_mul_star, map_one,
      Matrix.one_apply, ↓reduceIte] at hWW
    have hre := congrArg (fun q : ℍ[ℝ] ↦ q.re) hWW
    simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_one] at hre
    exact Quaternion.normSq_eq_zero.mp (by linarith)
  exact ⟨hW00, hW10, hW01⟩

private noncomputable def uPlusToQuatFiber (M : ↥uPlusQuat) : unitary ℍ[ℝ] :=
  let W : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
    star (cayleyQuat (uPlusToX0 M) (uPlusToX1 M)) * M.1
  ⟨W.1 1 1, by
    obtain ⟨_, hW10, hW01⟩ := uPlus_star_cayley_mul_entries M
    rw [Unitary.mem_iff]
    have h1 := congrFun (congrFun (Unitary.mem_iff.mp W.2).1 1) 1
    have h2 := congrFun (congrFun (Unitary.mem_iff.mp W.2).2 1) 1
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1 h2
    rw [hW01, star_zero, zero_mul, zero_add] at h1
    rw [hW10, star_zero, mul_zero, zero_add] at h2
    exact ⟨h1, h2⟩⟩

private lemma cayleyQuat_mul_quatFiberEmbed_uPlus (M : ↥uPlusQuat) :
    cayleyQuat (uPlusToX0 M) (uPlusToX1 M) * quatFiberEmbed (uPlusToQuatFiber M) = M.1 := by
  set C := cayleyQuat (uPlusToX0 M) (uPlusToX1 M)
  set W : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := star C * M.1
  obtain ⟨hW00, hW10, hW01⟩ := uPlus_star_cayley_mul_entries M
  have hWeq : quatFiberEmbed (uPlusToQuatFiber M) = W := by
    apply Subtype.ext
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hW00.symm
    · exact hW01.symm
    · exact hW10.symm
    · rfl
  rw [hWeq]
  apply Subtype.ext
  calc C.1 * (star C * M.1).1
      = (C.1 * star C.1) * M.1.1 := by
        rw [Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
    _ = M.1.1 := by rw [(Unitary.mem_iff.mp C.2).2, one_mul]

private lemma cayleyQuat_mul_quatFiberEmbed_mem_uPlus
    (p : (SkewQuat × ℍ[ℝ]) × unitary ℍ[ℝ]) :
    cayleyQuat p.1.1 p.1.2 * quatFiberEmbed p.2 ∈ uPlusQuat := by
  rw [mem_uPlusQuat_iff]
  change ((cayleyQuat p.1.1 p.1.2).1 * (quatFiberEmbed p.2).1) 0 0 ≠ -1
  simp only [quatFiberEmbed, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  exact cayleyQuat_apply_zero_zero_ne_neg_one p.1.1 p.1.2

private noncomputable def uPlusSkewInvFun (p : (SkewQuat × ℍ[ℝ]) × unitary ℍ[ℝ]) : ↥uPlusQuat :=
  ⟨cayleyQuat p.1.1 p.1.2 * quatFiberEmbed p.2, cayleyQuat_mul_quatFiberEmbed_mem_uPlus p⟩

private lemma uPlusSkew_right_inv (p : (SkewQuat × ℍ[ℝ]) × unitary ℍ[ℝ]) :
    ((uPlusToX0 (uPlusSkewInvFun p), uPlusToX1 (uPlusSkewInvFun p)),
      uPlusToQuatFiber (uPlusSkewInvFun p)) = p := by
  rcases p with ⟨⟨x₀, x₁⟩, q⟩
  set M₀ := uPlusSkewInvFun ((x₀, x₁), q)
  have hM0_val : M₀.1 = cayleyQuat x₀ x₁ * quatFiberEmbed q := rfl
  have hM00 : M₀.1.1 0 0 = (cayleyQuat x₀ x₁).1 0 0 := by
    change ((cayleyQuat x₀ x₁).1 * (quatFiberEmbed q).1) 0 0 = _
    simp [quatFiberEmbed, Matrix.mul_apply, Fin.sum_univ_two]
  have hM10 : M₀.1.1 1 0 = (cayleyQuat x₀ x₁).1 1 0 := by
    change ((cayleyQuat x₀ x₁).1 * (quatFiberEmbed q).1) 1 0 = _
    simp [quatFiberEmbed, Matrix.mul_apply, Fin.sum_univ_two]
  have h1a : (1 : ℍ[ℝ]) + M₀.1.1 0 0 = (2 : ℍ[ℝ]) * (cayleyDenom x₀ x₁)⁻¹ := by
    rw [hM00, cayleyQuat_apply_zero_zero, add_sub_cancel]
  have hd_ne : cayleyDenom x₀ x₁ ≠ 0 := cayleyDenom_ne_zero x₀ x₁
  have h2_ne : (2 : ℍ[ℝ]) ≠ 0 := two_quat_ne_zero
  have h1a_inv : ((1 : ℍ[ℝ]) + M₀.1.1 0 0)⁻¹ = cayleyDenom x₀ x₁ * (2 : ℍ[ℝ])⁻¹ := by
    rw [h1a]
    apply inv_eq_of_mul_eq_one_right
    rw [mul_assoc, ← mul_assoc (cayleyDenom x₀ x₁)⁻¹, inv_mul_cancel₀ hd_ne, one_mul,
      mul_inv_cancel₀ h2_ne]
  have hx1 : uPlusToX1 M₀ = x₁ := by
    change M₀.1.1 1 0 * ((1 : ℍ[ℝ]) + M₀.1.1 0 0)⁻¹ = x₁
    rw [hM10, cayleyQuat_apply_one_zero, h1a_inv, mul_assoc]
    have hmid : (2 : ℍ[ℝ]) * (cayleyDenom x₀ x₁)⁻¹ * (cayleyDenom x₀ x₁ * (2 : ℍ[ℝ])⁻¹) = 1 := by
      rw [mul_assoc, ← mul_assoc (cayleyDenom x₀ x₁)⁻¹, inv_mul_cancel₀ hd_ne, one_mul,
        mul_inv_cancel₀ h2_ne]
    rw [hmid, mul_one]
  have hx0 : uPlusToX0 M₀ = x₀ := by
    apply Subtype.ext
    change ((1 + Quaternion.normSq (uPlusToX1 M₀) : ℝ) : ℍ[ℝ]) -
      (2 : ℍ[ℝ]) * ((1 : ℍ[ℝ]) + M₀.1.1 0 0)⁻¹ = x₀.1
    rw [hx1, h1a_inv, (commute_two_inv_quat (cayleyDenom x₀ x₁)).symm.eq, ← mul_assoc,
      mul_inv_cancel₀ h2_ne, one_mul, cayleyDenom, sub_sub_cancel]
  have hq : uPlusToQuatFiber M₀ = q := by
    apply Subtype.ext
    have hcancel : star (cayleyQuat x₀ x₁) * M₀.1 = quatFiberEmbed q := by
      rw [hM0_val]
      apply Subtype.ext
      calc (star (cayleyQuat x₀ x₁)).1 * ((cayleyQuat x₀ x₁).1 * (quatFiberEmbed q).1)
          = (star (cayleyQuat x₀ x₁).1 * (cayleyQuat x₀ x₁).1) * (quatFiberEmbed q).1 := by
            rw [Unitary.coe_star, Matrix.mul_assoc]
        _ = (quatFiberEmbed q).1 := by rw [(Unitary.mem_iff.mp (cayleyQuat x₀ x₁).2).1, one_mul]
    change (star (cayleyQuat (uPlusToX0 M₀) (uPlusToX1 M₀)) * M₀.1).1 1 1 = q.1
    rw [hx0, hx1, hcancel]
    rfl
  exact Prod.ext (Prod.ext hx0 hx1) hq

private lemma continuous_star_mul_entry_11 :
    Continuous (fun P : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ×
        unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦ (star P.1 * P.2).1 1 1) := by
  have hcongr : (fun P : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ×
      unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦ (star P.1 * P.2).1 1 1) =
      fun P ↦ star (P.1.1 0 1) * P.2.1 0 1 + star (P.1.1 1 1) * P.2.1 1 1 := by
    funext P
    simp [Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Fin.sum_univ_two]
  rw [hcongr]
  exact ((continuous_star.comp ((continuous_u2h_entry 0 1).comp continuous_fst)).mul
    ((continuous_u2h_entry 0 1).comp continuous_snd)).add
    ((continuous_star.comp ((continuous_u2h_entry 1 1).comp continuous_fst)).mul
      ((continuous_u2h_entry 1 1).comp continuous_snd))

private lemma continuous_uPlusSkewToFun :
    Continuous (fun M : ↥uPlusQuat ↦ ((uPlusToX0 M, uPlusToX1 M), uPlusToQuatFiber M)) := by
  have hM00 : Continuous (fun M : ↥uPlusQuat ↦ M.1.1 0 0) :=
    (continuous_u2h_entry 0 0).comp continuous_subtype_val
  have hM10 : Continuous (fun M : ↥uPlusQuat ↦ M.1.1 1 0) :=
    (continuous_u2h_entry 1 0).comp continuous_subtype_val
  have h1a_inv : Continuous (fun M : ↥uPlusQuat ↦ ((1 : ℍ[ℝ]) + M.1.1 0 0)⁻¹) :=
    (continuous_const.add hM00).inv₀ one_add_ne_zero_of_mem_uPlusQuat
  have hx1 : Continuous uPlusToX1 := hM10.mul h1a_inv
  have hcoe : Continuous (algebraMap ℝ ℍ[ℝ]) :=
    (Algebra.linearMap ℝ ℍ[ℝ]).continuous_of_finiteDimensional
  have hx0 : Continuous uPlusToX0 :=
    Continuous.subtype_mk
      ((hcoe.comp (continuous_const.add (continuous_normSq_quat.comp hx1))).sub
        (continuous_const.mul h1a_inv)) _
  have hq : Continuous uPlusToQuatFiber := by
    have hC := continuous_cayleyQuat.comp (hx0.prodMk hx1)
    have hpair := hC.prodMk (continuous_subtype_val (p := (· ∈ uPlusQuat)))
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    refine (continuous_star_mul_entry_11.comp hpair).congr fun M ↦ ?_
    dsimp only [Function.comp_apply, uPlusToQuatFiber]
  exact (hx0.prodMk hx1).prodMk hq

private noncomputable def uPlusSkewHomeomorph :
    ↥uPlusQuat ≃ₜ (SkewQuat × ℍ[ℝ]) × unitary ℍ[ℝ] where
  toFun M := ((uPlusToX0 M, uPlusToX1 M), uPlusToQuatFiber M)
  invFun := uPlusSkewInvFun
  left_inv M := Subtype.ext (cayleyQuat_mul_quatFiberEmbed_uPlus M)
  right_inv := uPlusSkew_right_inv
  continuous_toFun := continuous_uPlusSkewToFun
  continuous_invFun :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      (continuous_cayleyQuat.comp continuous_fst).mul
        (continuous_quatFiberEmbed.comp continuous_snd)

private def quatToFin4Linear : ℍ[ℝ] →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  map_add' q₁ q₂ := by ext i; fin_cases i <;> rfl
  map_smul' r q := by ext i; fin_cases i <;> rfl

private def fin4ToQuatLinear : (Fin 4 → ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun w := ⟨w 0, w 1, w 2, w 3⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def fin3ToQuatLinear : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun u := ⟨0, u 0, u 1, u 2⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma fin3ToQuatLinear_mem_skewQuat (u : Fin 3 → ℝ) :
    fin3ToQuatLinear u + star (fin3ToQuatLinear u) = 0 := by
  simp only [fin3ToQuatLinear]; ext <;> simp

private def skewQuatCoordHomeomorph :
    SkewQuat × ℍ[ℝ] ≃ₜ (Fin 3 → ℝ) × (Fin 4 → ℝ) where
  toFun p :=
    (fun i : Fin 3 ↦ quatToFin4Linear p.1.1 i.succ, quatToFin4Linear p.2)
  invFun v :=
    (⟨fin3ToQuatLinear v.1, fin3ToQuatLinear_mem_skewQuat v.1⟩, fin4ToQuatLinear v.2)
  left_inv := fun ⟨⟨x, hx⟩, y⟩ ↦ by
    have hx0 : x.re = 0 := skewQuat_re ⟨x, hx⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext <;> simp [fin3ToQuatLinear, quatToFin4Linear, hx0]
    · ext <;> simp [fin4ToQuatLinear, quatToFin4Linear]
  right_inv := fun ⟨u, w⟩ ↦ by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)
  continuous_toFun := by
    have hq4 := quatToFin4Linear.continuous_of_finiteDimensional
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (hq4.comp continuous_snd)
    exact (continuous_apply i.succ).comp (hq4.comp (continuous_subtype_val.comp continuous_fst))
  continuous_invFun :=
    (Continuous.subtype_mk
      (fin3ToQuatLinear.continuous_of_finiteDimensional.comp continuous_fst)
      (fun v ↦ fin3ToQuatLinear_mem_skewQuat v.1)).prodMk
      (fin4ToQuatLinear.continuous_of_finiteDimensional.comp continuous_snd)

/-- Homeomorphism `uPlusQuat ≃ₜ ((Fin 3 → ℝ) × (Fin 4 → ℝ)) × unitary ℍ[ℝ]`. -/
noncomputable def uPlusQuatHomeomorph :
    ↥uPlusQuat ≃ₜ ((Fin 3 → ℝ) × (Fin 4 → ℝ)) × unitary ℍ[ℝ] :=
  uPlusSkewHomeomorph.trans (skewQuatCoordHomeomorph.prodCongr (Homeomorph.refl _))

private def signFlipQuat : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
  ⟨!![-1, 0; 0, 1], by
    rw [Unitary.mem_iff]
    constructor <;>
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma signFlipQuat_mul_self : signFlipQuat * signFlipQuat = 1 := by
  apply Subtype.ext
  change signFlipQuat.1 * signFlipQuat.1 = 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [signFlipQuat, Matrix.mul_apply, Fin.sum_univ_two]

private def uMinusEquivUPlus : ↥uMinusQuat ≃ₜ ↥uPlusQuat where
  toFun M := ⟨signFlipQuat * M.1, by
    rw [mem_uPlusQuat_iff]
    change (signFlipQuat.1 * M.1.1) 0 0 ≠ -1
    simp only [signFlipQuat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_mul, zero_mul, add_zero]
    exact fun h ↦ M.2 (neg_inj.mp h)⟩
  invFun M := ⟨signFlipQuat * M.1, by
    rw [mem_uMinusQuat_iff]
    change (signFlipQuat.1 * M.1.1) 0 0 ≠ 1
    simp only [signFlipQuat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_mul, zero_mul, add_zero]
    exact fun h ↦ M.2 (neg_eq_iff_eq_neg.mp h)⟩
  left_inv M := Subtype.ext (by
    change signFlipQuat * (signFlipQuat * M.1) = M.1
    rw [← mul_assoc, signFlipQuat_mul_self, one_mul])
  right_inv M := Subtype.ext (by
    change signFlipQuat * (signFlipQuat * M.1) = M.1
    rw [← mul_assoc, signFlipQuat_mul_self, one_mul])
  continuous_toFun :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_const.mul continuous_subtype_val)
  continuous_invFun :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_const.mul continuous_subtype_val)

/-- Homeomorphism `uMinusQuat ≃ₜ ((Fin 3 → ℝ) × (Fin 4 → ℝ)) × unitary ℍ[ℝ]`. -/
noncomputable def uMinusQuatHomeomorph :
    ↥uMinusQuat ≃ₜ ((Fin 3 → ℝ) × (Fin 4 → ℝ)) × unitary ℍ[ℝ] :=
  uMinusEquivUPlus.trans uPlusQuatHomeomorph

private lemma uPlusQuatHomeomorph_fst_eq_zero_iff (M : ↥uPlusQuat) :
    (uPlusQuatHomeomorph M).1 = 0 ↔ M.1.1 0 0 = 1 := by
  have h0 : skewQuatCoordHomeomorph (⟨0, by simp⟩, 0) = 0 := by
    refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [skewQuatCoordHomeomorph]
  have hzero_iff : (skewQuatCoordHomeomorph (uPlusToX0 M, uPlusToX1 M) = 0) ↔
      (uPlusToX0 M, uPlusToX1 M) = (⟨0, by simp⟩, 0) := by
    rw [← h0, skewQuatCoordHomeomorph.injective.eq_iff]
  change skewQuatCoordHomeomorph (uPlusToX0 M, uPlusToX1 M) = 0 ↔ _
  rw [hzero_iff]
  constructor
  · intro h
    have hx0 : uPlusToX0 M = ⟨0, by simp⟩ := congrArg Prod.fst h
    have hx1 : uPlusToX1 M = 0 := congrArg Prod.snd h
    have hcol := (cayleyQuat_uPlus_col_zero M).1
    rw [hx0, hx1, cayleyQuat_apply_zero_zero] at hcol
    have hd0 : cayleyDenom ⟨0, by simp⟩ 0 = 1 := by simp [cayleyDenom]
    rw [hd0, inv_one, mul_one] at hcol
    rw [← hcol]
    norm_num
  · intro h1
    have hb0 : M.1.1 1 0 = 0 := by
      have hns := normSq_col_zero_of_mem_unitary M.1
      rw [h1, map_one] at hns
      exact Quaternion.normSq_eq_zero.mp (by linarith)
    have hx1 : uPlusToX1 M = 0 := by
      change M.1.1 1 0 * _ = 0
      rw [hb0, zero_mul]
    have hx0 : uPlusToX0 M = ⟨0, by simp⟩ := by
      apply Subtype.ext
      change ((1 + Quaternion.normSq (uPlusToX1 M) : ℝ) : ℍ[ℝ]) -
        (2 : ℍ[ℝ]) * ((1 : ℍ[ℝ]) + M.1.1 0 0)⁻¹ = 0
      rw [hx1, h1, map_zero, add_zero, Quaternion.coe_one, one_add_one_eq_two,
        mul_inv_cancel₀ two_quat_ne_zero, sub_self]
    exact Prod.ext hx0 hx1

private lemma uInter_toFun_ne_zero (M : ↥(uPlusQuat ∩ uMinusQuat)) :
    (uPlusQuatHomeomorph ⟨M.1, M.2.1⟩).1 ≠ 0 :=
  fun hz ↦ M.2.2 ((uPlusQuatHomeomorph_fst_eq_zero_iff ⟨M.1, M.2.1⟩).mp hz)

private lemma uInter_invFun_mem
    (q : {v : (Fin 3 → ℝ) × (Fin 4 → ℝ) // v ≠ 0} × unitary ℍ[ℝ]) :
    (uPlusQuatHomeomorph.symm (q.1.1, q.2)).1 ∈ uPlusQuat ∩ uMinusQuat :=
  ⟨(uPlusQuatHomeomorph.symm (q.1.1, q.2)).2, fun h1 ↦ q.1.2 <| by
    have hp : (uPlusQuatHomeomorph (uPlusQuatHomeomorph.symm (q.1.1, q.2))).1 = q.1.1 := by
      rw [uPlusQuatHomeomorph.apply_symm_apply]
    rw [← hp]
    exact (uPlusQuatHomeomorph_fst_eq_zero_iff _).mpr h1⟩

/-- Homeomorphism `uPlusQuat ∩ uMinusQuat ≃ₜ (((Fin 3 → ℝ) × (Fin 4 → ℝ)) \ {0}) × unitary ℍ[ℝ]`. -/
noncomputable def uInterQuatHomeomorph :
    ↥(uPlusQuat ∩ uMinusQuat) ≃ₜ
      {v : (Fin 3 → ℝ) × (Fin 4 → ℝ) // v ≠ 0} × unitary ℍ[ℝ] where
  toFun M :=
    (⟨(uPlusQuatHomeomorph ⟨M.1, M.2.1⟩).1, uInter_toFun_ne_zero M⟩,
      (uPlusQuatHomeomorph ⟨M.1, M.2.1⟩).2)
  invFun q :=
    ⟨(uPlusQuatHomeomorph.symm (q.1.1, q.2)).1, uInter_invFun_mem q⟩
  left_inv M := by
    apply Subtype.ext
    change (uPlusQuatHomeomorph.symm (uPlusQuatHomeomorph ⟨M.1, M.2.1⟩)).1 = M.1
    rw [uPlusQuatHomeomorph.symm_apply_apply]
  right_inv := fun ⟨⟨v, _⟩, q⟩ ↦ by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (uPlusQuatHomeomorph (uPlusQuatHomeomorph.symm (v, q))).1 = v
      rw [uPlusQuatHomeomorph.apply_symm_apply]
    · change (uPlusQuatHomeomorph (uPlusQuatHomeomorph.symm (v, q))).2 = q
      rw [uPlusQuatHomeomorph.apply_symm_apply]
  continuous_toFun := by
    have hinc : Continuous (fun M : ↥(uPlusQuat ∩ uMinusQuat) ↦ (⟨M.1, M.2.1⟩ : ↥uPlusQuat)) :=
      Continuous.subtype_mk continuous_subtype_val (fun M ↦ M.2.1)
    have hp := uPlusQuatHomeomorph.continuous.comp hinc
    exact (Continuous.subtype_mk (continuous_fst.comp hp) uInter_toFun_ne_zero).prodMk
      (continuous_snd.comp hp)
  continuous_invFun := by
    have harg : Continuous (fun q :
        {v : (Fin 3 → ℝ) × (Fin 4 → ℝ) // v ≠ 0} × unitary ℍ[ℝ] ↦ (q.1.1, q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp (uPlusQuatHomeomorph.symm.continuous.comp harg))
      uInter_invFun_mem

private noncomputable def vecProdHomotopyEquiv :
    (((Fin 3 → ℝ) × (Fin 4 → ℝ)) × unitary ℍ[ℝ]) ≃ₕ unitary ℍ[ℝ] where
  toFun := ⟨Prod.snd, continuous_snd⟩
  invFun := ⟨fun q ↦ (0, q), continuous_const.prodMk continuous_id⟩
  left_inv :=
    ⟨{ toFun := fun p ↦ ((p.1 : ℝ) • p.2.1, p.2.2)
       continuous_toFun :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
       map_zero_left := fun ⟨_, _⟩ ↦ by simp
       map_one_left := fun ⟨_, _⟩ ↦ by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

private lemma simplyConnectedSpace_uPlusQuat : SimplyConnectedSpace ↥uPlusQuat :=
  (uPlusQuatHomeomorph.toHomotopyEquiv.trans vecProdHomotopyEquiv).simplyConnectedSpace

private lemma simplyConnectedSpace_uMinusQuat : SimplyConnectedSpace ↥uMinusQuat :=
  (uMinusQuatHomeomorph.toHomotopyEquiv.trans vecProdHomotopyEquiv).simplyConnectedSpace

private lemma isPathConnected_uInterQuat : IsPathConnected (uPlusQuat ∩ uMinusQuat) := by
  have hrank : 1 < Module.rank ℝ ((Fin 3 → ℝ) × (Fin 4 → ℝ)) := by
    rw [← Module.finrank_eq_rank]
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    norm_num
  have hpc_compl :
      IsPathConnected ({(0 : (Fin 3 → ℝ) × (Fin 4 → ℝ))}ᶜ : Set ((Fin 3 → ℝ) × (Fin 4 → ℝ))) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have : PathConnectedSpace {v : (Fin 3 → ℝ) × (Fin 4 → ℝ) // v ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp hpc_compl
  have : PathConnectedSpace ↥(uPlusQuat ∩ uMinusQuat) :=
    uInterQuatHomeomorph.symm.pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- `U(2, ℍ)` is simply connected by Seifert--Van Kampen on `uPlusQuat` and `uMinusQuat`. -/
theorem simplyConnectedSpace_unitary_matrix_fin_two_quat :
    SimplyConnectedSpace (unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) := by
  have := simplyConnectedSpace_uPlusQuat
  have := simplyConnectedSpace_uMinusQuat
  exact TauCeti.simplyConnectedSpace_of_interior_union
    interior_uPlusQuat_union_interior_uMinusQuat isPathConnected_uInterQuat

/-- The compact symplectic group `Sp(2)` is simply connected. -/
scoped instance simplyConnectedSpace_Sp2 : SimplyConnectedSpace ↥Sp2 := by
  have := simplyConnectedSpace_unitary_matrix_fin_two_quat
  exact sp2ContinuousMulEquivQuat.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The compact symplectic group `Sp(2)` is path-connected. -/
scoped instance pathConnectedSpace_Sp2 : PathConnectedSpace ↥Sp2 :=
  inferInstance

/-- The compact symplectic group `Sp(2)` is connected. -/
scoped instance connectedSpace_Sp2 : ConnectedSpace ↥Sp2 :=
  inferInstance

/-- The complex symplectic group `Sp(2, ℂ)` is simply connected. -/
scoped instance simplyConnectedSpace_Sp2C : SimplyConnectedSpace Sp2C :=
  sp2CHomotopyEquivSp2.simplyConnectedSpace

/-- The complex symplectic group `Sp(2, ℂ)` is path-connected. -/
scoped instance pathConnectedSpace_Sp2C : PathConnectedSpace Sp2C :=
  inferInstance

/-- The complex symplectic group `Sp(2, ℂ)` is connected. -/
scoped instance connectedSpace_Sp2C : ConnectedSpace Sp2C :=
  inferInstance

end Papers.arxiv_2208_02158
