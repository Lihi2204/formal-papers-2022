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

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.Decomposition
public import Papers.arxiv_2208_02158.FlagManifolds
public import Papers.arxiv_2208_02158.HolomorphicRigidity
public import Papers.arxiv_2208_02158.LieGroups
public import Papers.arxiv_2208_02158.RealForm
public import Papers.arxiv_2208_02158.SimplyConnected
public import Papers.arxiv_2208_02158.SubmanifoldsAndOrbits
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Normalizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Main Theorems for Boumuki's Counterexample (`arXiv:2208.02158v1`)

This module assembles the complete mathematical content of Nobutaka Boumuki, *An example of a
domain in a complex flag manifold* (`arXiv:2208.02158v1`, Section 1 and Example 1), proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02158».isLieAbelian_cartanH`,
  `Papers.«arxiv-2208.02158».isCartanSubalgebra_cartanH`,
  `Papers.«arxiv-2208.02158».isSolvable_bAlg`, `Papers.«arxiv-2208.02158».B_lt_top`: Cartan and
  solvability verification for `bAlg = cartanH ⊔ negRootSubalgebra` and properness of `B`.
- `Papers.«arxiv-2208.02158».Z_eq_SB_quotient`, `Papers.«arxiv-2208.02158».D_eq_GB_quotient`,
  `Papers.«arxiv-2208.02158».SB_subset_Q`: explicit `SB / B` and `GB / B` quotient
  identifications and `(iv)` `SB ⊆ Q`.
- `Papers.«arxiv-2208.02158».circleProdCircleToSU2Hom`,
  `Papers.«arxiv-2208.02158».circleProdCircleToQuatHom`,
  `Papers.«arxiv-2208.02158».zHomeomorphCircleProdQuatQuotient`,
  `Papers.«arxiv-2208.02158».torusToGHom`, `Papers.«arxiv-2208.02158».dHomeomorphGQuotientTorus`:
  explicit `U(1) × U(1)` denominator identifications for `(ii)` and `(iii)`.
- `Papers.«arxiv-2208.02158».dOpens`, `Papers.«arxiv-2208.02158».holomorphicDAlgEquiv`,
  `Papers.«arxiv-2208.02158».structureSheafDAlgEquiv`: holomorphic rigidity `(c4)` on `D`.
- `Papers.«arxiv-2208.02158».section_one_counterexample`,
  `Papers.«arxiv-2208.02158».example_one_results`: bundled main results of Section 1 and Example 1.

## Source correspondence

- `main.tex`, Section 1, claims `(c1)`–`(c4)`: `section_one_counterexample`.
- `main.tex`, Example 1, claims `(i)`–`(v)` and `(c1)`–`(c4)`:
  `example_one_results`.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix Set Function
open scoped ContDiff Manifold Quaternion

/-! ### 1. Cartan subalgebra, solvability of `bAlg`, and properness of `B` -/

/-- The diagonal subalgebra `cartanH ⊂ sp(2, ℂ)` is abelian. -/
theorem isLieAbelian_cartanH : IsLieAbelian cartanH := by
  refine ⟨fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ Subtype.ext <| Subtype.ext ?_⟩
  obtain ⟨z₁, z₂, hXeq⟩ := mem_cartanH_iff_diag.mp hX
  obtain ⟨w₁, w₂, hYeq⟩ := mem_cartanH_iff_diag.mp hY
  change X.1 * Y.1 - Y.1 * X.1 = 0
  rw [hXeq, hYeq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
  congr 1; ext i; simp [mul_comm]

/-- `cartanH` is a Cartan subalgebra of `sp(2, ℂ)`: nilpotent and self-normalizing. -/
theorem isCartanSubalgebra_cartanH : cartanH.IsCartanSubalgebra :=
  { nilpotent := by
      have : IsLieAbelian cartanH := isLieAbelian_cartanH
      infer_instance
    self_normalizing := by
      apply le_antisymm
      · intro X hX
        rw [LieSubalgebra.mem_normalizer_iff] at hX
        let d : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![(1 : ℂ), 2] ![(-1 : ℂ), -2]
        let H₀ : sp2C :=
          ⟨Matrix.diagonal d, by
            rw [Matrix.mem_symplecticLieAlgebra_iff]
            refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
              fin_cases i <;> fin_cases j <;> simp [d]⟩
        have hH₀ : H₀ ∈ cartanH := mem_cartanH_iff_diag.mpr ⟨1, 2, rfl⟩
        have hbr := hX H₀ hH₀
        rw [mem_cartanH_iff] at hbr ⊢
        intro i j hij
        have h0 := hbr i j hij
        change (X.1 * H₀.1 - H₀.1 * X.1) i j = 0 at h0
        have hmul : (X.1 * H₀.1 - H₀.1 * X.1) i j = X.1 i j * (d j - d i) := by
          simp [H₀, Matrix.mul_apply, Matrix.diagonal_apply]; ring
        rw [hmul, mul_eq_zero] at h0
        refine h0.resolve_right fun hdiff ↦ ?_
        rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [d] at hij hdiff <;> norm_num at hdiff
      · exact LieSubalgebra.le_normalizer cartanH }

private lemma bAlg_bracket_zeros (X Y : bAlg) :
    ((⁅X, Y⁆ : bAlg).1 : Mat4) (.inl 0) (.inl 0) = 0 ∧
      ((⁅X, Y⁆ : bAlg).1 : Mat4) (.inl 1) (.inl 1) = 0 := by
  obtain ⟨hX12_sym, _, _⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1.1).mp X.1.2
  obtain ⟨hY12_sym, _, _⟩ := (Matrix.mem_symplecticLieAlgebra_iff Y.1.1).mp Y.1.2
  have hX := mem_bAlg_iff.mp X.2
  have hY := mem_bAlg_iff.mp Y.2
  have hX12 : X.1.1 (.inl 1) (.inr 0) = 0 := (hX12_sym 0 1).symm.trans hX.2.1
  have hY12 : Y.1.1 (.inl 1) (.inr 0) = 0 := (hY12_sym 0 1).symm.trans hY.2.1
  refine ⟨?_, ?_⟩ <;>
  · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) _ _ = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hX12, hY12, zero_mul, mul_zero, add_zero, zero_add]
    ring

private def bDerived1 : LieIdeal ℂ bAlg where
  carrier := {X | (X.1 : Mat4) (.inl 0) (.inl 0) = 0 ∧ (X.1 : Mat4) (.inl 1) (.inl 1) = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem {X Y} _ := bAlg_bracket_zeros X Y

private lemma bDerived1_bracket_zeros {X Y : bAlg} (hX : X ∈ bDerived1) (hY : Y ∈ bDerived1) :
    (⁅X, Y⁆ : bAlg) ∈ {Z : bAlg | (Z.1 : Mat4) (.inl 0) (.inl 0) = 0 ∧
      (Z.1 : Mat4) (.inl 1) (.inl 1) = 0 ∧
      (Z.1 : Mat4) (.inl 1) (.inl 0) = 0 ∧
      (Z.1 : Mat4) (.inr 1) (.inl 1) = 0} := by
  have hb := bAlg_bracket_zeros X Y
  obtain ⟨hX12_sym, _, hXd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1.1).mp X.1.2
  obtain ⟨hY12_sym, _, hYd⟩ := (Matrix.mem_symplecticLieAlgebra_iff Y.1.1).mp Y.1.2
  have hX0 := mem_bAlg_iff.mp X.2
  have hY0 := mem_bAlg_iff.mp Y.2
  have hX12 : X.1.1 (.inl 1) (.inr 0) = 0 := (hX12_sym 0 1).symm.trans hX0.2.1
  have hY12 : Y.1.1 (.inl 1) (.inr 0) = 0 := (hY12_sym 0 1).symm.trans hY0.2.1
  have hX32 : X.1.1 (.inr 1) (.inr 0) = 0 := by rw [hXd 1 0, hX0.2.2.2, neg_zero]
  have hY32 : Y.1.1 (.inr 1) (.inr 0) = 0 := by rw [hYd 1 0, hY0.2.2.2, neg_zero]
  have hX33 : X.1.1 (.inr 1) (.inr 1) = 0 := by rw [hXd 1 1, hX.2, neg_zero]
  have hY33 : Y.1.1 (.inr 1) (.inr 1) = 0 := by rw [hYd 1 1, hY.2, neg_zero]
  refine ⟨hb.1, hb.2, ?_, ?_⟩ <;>
  · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) _ _ = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      hX0.2.2.1, hX0.2.2.2, hY0.2.2.1, hY0.2.2.2,
      hX.1, hX.2, hY.1, hY.2, hX12, hY12, hX32, hY32, hX33, hY33,
      zero_mul, mul_zero, add_zero, sub_self]

private def bDerived2 : LieIdeal ℂ bAlg where
  carrier := {X | (X.1 : Mat4) (.inl 0) (.inl 0) = 0 ∧ (X.1 : Mat4) (.inl 1) (.inl 1) = 0 ∧
    (X.1 : Mat4) (.inl 1) (.inl 0) = 0 ∧ (X.1 : Mat4) (.inr 1) (.inl 1) = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2, hy.2.2.2]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2]⟩
  lie_mem {X Y} hY := by
    have hb := bAlg_bracket_zeros X Y
    obtain ⟨hX12_sym, _, hXd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1.1).mp X.1.2
    obtain ⟨hY12_sym, _, hYd⟩ := (Matrix.mem_symplecticLieAlgebra_iff Y.1.1).mp Y.1.2
    have hX0 := mem_bAlg_iff.mp X.2
    have hY0 := mem_bAlg_iff.mp Y.2
    have hX12 : X.1.1 (.inl 1) (.inr 0) = 0 := (hX12_sym 0 1).symm.trans hX0.2.1
    have hY12 : Y.1.1 (.inl 1) (.inr 0) = 0 := (hY12_sym 0 1).symm.trans hY0.2.1
    have hX32 : X.1.1 (.inr 1) (.inr 0) = 0 := by rw [hXd 1 0, hX0.2.2.2, neg_zero]
    have hY32 : Y.1.1 (.inr 1) (.inr 0) = 0 := by rw [hYd 1 0, hY0.2.2.2, neg_zero]
    have hY33 : Y.1.1 (.inr 1) (.inr 1) = 0 := by rw [hYd 1 1, hY.2.1, neg_zero]
    have hXd1 : X.1.1 (.inr 1) (.inr 1) = -X.1.1 (.inl 1) (.inl 1) := hXd 1 1
    refine ⟨hb.1, hb.2, ?_, ?_⟩ <;>
    · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) _ _ = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        hX0.2.2.1, hX0.2.2.2, hY0.2.2.1, hY0.2.2.2,
        hY.1, hY.2.1, hY.2.2.1, hY.2.2.2, hX12, hY12, hX32, hY32, hY33, hXd1,
        zero_mul, mul_zero, add_zero]
      ring

/-- The Borel Lie subalgebra `bAlg` is solvable (its 3rd derived ideal vanishes). -/
theorem isSolvable_bAlg : LieAlgebra.IsSolvable bAlg := by
  have h1 : LieAlgebra.derivedSeries ℂ bAlg 1 ≤ bDerived1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro X _ Y _
    exact bAlg_bracket_zeros X Y
  have h2 : LieAlgebra.derivedSeries ℂ bAlg 2 ≤ bDerived2 := by
    have hs : LieAlgebra.derivedSeries ℂ bAlg 2 =
        ⁅LieAlgebra.derivedSeries ℂ bAlg 1, LieAlgebra.derivedSeries ℂ bAlg 1⁆ := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    rw [hs]
    refine (LieSubmodule.mono_lie h1 h1).trans ?_
    rw [LieSubmodule.lie_le_iff]
    exact fun X hX Y hY ↦ bDerived1_bracket_zeros hX hY
  have h3 : LieAlgebra.derivedSeries ℂ bAlg 3 = ⊥ := by
    rw [← le_bot_iff]
    have hs : LieAlgebra.derivedSeries ℂ bAlg 3 =
        ⁅LieAlgebra.derivedSeries ℂ bAlg 2, LieAlgebra.derivedSeries ℂ bAlg 2⁆ := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    rw [hs]
    refine (LieSubmodule.mono_lie h2 h2).trans ?_
    rw [le_bot_iff, LieSubmodule.lie_eq_bot_iff]
    intro X hX Y hY
    have param_bDerived2 (Z : bAlg) (hZ : Z ∈ bDerived2) : ∃ w₂ w₃ : ℂ,
        (Z.1 : Mat4) = Matrix.of fun i j ↦ match i, j with
          | .inr 0, .inl 0 => w₂
          | .inr 0, .inl 1 => w₃
          | .inr 1, .inl 0 => w₃
          | _, _ => 0 := by
      obtain ⟨z₁, z₂, w₁, w₂, w₃, w₄, hZeq⟩ := mem_bAlg_iff_params.mp Z.2
      have hz₁ : z₁ = 0 := by simpa [hZeq] using hZ.1
      have hz₂ : z₂ = 0 := by simpa [hZeq] using hZ.2.1
      have hw₁ : w₁ = 0 := by simpa [hZeq] using hZ.2.2.1
      have hw₄ : w₄ = 0 := by simpa [hZeq] using hZ.2.2.2
      refine ⟨w₂, w₃, ?_⟩
      ext i j
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [hZeq, hz₁, hz₂, hw₁, hw₄]
    obtain ⟨w₂, w₃, hXeq⟩ := param_bDerived2 X hX
    obtain ⟨v₂, v₃, hYeq⟩ := param_bDerived2 Y hY
    ext i j
    change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) i j = 0
    rw [hXeq, hYeq]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  exact LieAlgebra.IsSolvable.mk h3

/-- `B` is a proper closed subgroup of `Sp(2, ℂ)`. -/
theorem B_lt_top : B < ⊤ :=
  B_le_Q.trans_lt Q_lt_top

/-- `Z` is nonempty (contains `originX`). -/
theorem Z_nonempty : Z.Nonempty :=
  ⟨originX, originX_mem_Z⟩

/-- `D` is nonempty (contains `originX`). -/
theorem D_nonempty : D.Nonempty :=
  ⟨originX, originX_mem_D⟩

/-! ### 2. Explicit `SB / B` and `GB / B` quotients and `U(1) × U(1)` denominators -/

/-- Explicit coset-product form `Z = SB / B` of Example 1 `(ii)` and `(v)`. -/
theorem Z_eq_SB_quotient :
    Z = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' {g : Sp2C | ∃ s ∈ S, ∃ b ∈ B, g = s * b} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, rfl⟩ := mem_Z_iff.mp hx
    exact ⟨s, ⟨s, hs, 1, B.one_mem, (mul_one s).symm⟩, rfl⟩
  · rintro ⟨g, ⟨s, hs, b, hb, rfl⟩, rfl⟩
    refine mem_Z_iff.mpr ⟨s, hs, QuotientGroup.eq.mpr ?_⟩
    simpa [inv_mul_cancel_left] using hb

/-- Explicit coset-product form `D = GB / B` of Example 1 `(iii)`. -/
theorem D_eq_GB_quotient :
    D = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' {g : Sp2C | ∃ h ∈ G, ∃ b ∈ B, g = h * b} := by
  ext x
  constructor
  · intro hx
    obtain ⟨h, hh, rfl⟩ := mem_D_iff.mp hx
    exact ⟨h, ⟨h, hh, 1, B.one_mem, (mul_one h).symm⟩, rfl⟩
  · rintro ⟨g, ⟨h, hh, b, hb, rfl⟩, rfl⟩
    refine mem_D_iff.mpr ⟨h, hh, QuotientGroup.eq.mpr ?_⟩
    simpa [inv_mul_cancel_left] using hb

/-- Set-level inclusion `(iv)`: `SB ⊆ Q`. -/
theorem SB_subset_Q :
    {g : Sp2C | ∃ s ∈ S, ∃ b ∈ B, g = s * b} ⊆ (Q : Set Sp2C) := by
  rintro g ⟨s, hs, b, hb, rfl⟩
  exact S_mul_B_subset_Q s hs b hb

private lemma diagCircle_mem_su2 (y : Circle) :
    Matrix.diagonal ![(y : ℂ), (y : ℂ)⁻¹] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  · simp

/-- Canonical embedding of `U(1) × U(1)` into `U(1) × SU(2)`. -/
noncomputable def circleProdCircleToSU2Hom :
    Circle × Circle →* Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun p := (p.1, ⟨Matrix.diagonal ![(p.2 : ℂ), (p.2 : ℂ)⁻¹], diagCircle_mem_su2 p.2⟩)
  map_one' := by
    ext1
    · rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    ext1
    · rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul_diagonal, mul_comm]

@[simp]
theorem coe_circleProdCircleToSU2Hom (p : Circle × Circle) :
    (circleProdCircleToSU2Hom p).1 = p.1 ∧
      ((circleProdCircleToSU2Hom p).2 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![(p.2 : ℂ), (p.2 : ℂ)⁻¹] :=
  ⟨rfl, rfl⟩

theorem circleProdCircleToSU2Hom_injective : Function.Injective circleProdCircleToSU2Hom := by
  intro p q h
  have h1 : p.1 = q.1 := congrArg (fun z : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦ z.1) h
  have h2mat := congrArg (fun z : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
    (z.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  have h2 : p.2 = q.2 := Subtype.ext (by simpa using h2mat)
  exact Prod.ext h1 h2

theorem continuous_circleProdCircleToSU2Hom : Continuous circleProdCircleToSU2Hom := by
  refine continuous_fst.prodMk (continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_))
  have hc : Continuous (fun p : Circle × Circle ↦ (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hci : Continuous (fun p : Circle × Circle ↦ (p.2 : ℂ)⁻¹) :=
    hc.inv₀ fun p ↦ Circle.coe_ne_zero p.2
  fin_cases i <;> fin_cases j
  · simpa using hc
  · simpa using continuous_const
  · simpa using continuous_const
  · simpa using hci

private lemma circleToQuat_mem_unitary (y : Circle) :
    (⟨(y : ℂ).re, (y : ℂ).im, 0, 0⟩ : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
  have hnorm : (y : ℂ).re ^ 2 + (y : ℂ).im ^ 2 = 1 := by
    have hns : Complex.normSq (y : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  rw [Unitary.mem_iff]
  constructor <;> ext <;>
    simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, mul_neg, neg_mul,
      zero_mul, mul_zero, sub_zero, add_zero, neg_zero, neg_neg, sub_self,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
      QuaternionAlgebra.imK_one] <;>
    first | linear_combination hnorm | ring

/-- Canonical embedding of `U(1) × U(1)` into `U(1) × Sp(1)` using `unitary ℍ[ℝ]`. -/
noncomputable def circleProdCircleToQuatHom :
    Circle × Circle →* Circle × unitary ℍ[ℝ] where
  toFun p := (p.1, ⟨⟨(p.2 : ℂ).re, (p.2 : ℂ).im, 0, 0⟩, circleToQuat_mem_unitary p.2⟩)
  map_one' := by
    ext1
    · rfl
    · ext <;> simp
  map_mul' p q := by
    ext1
    · rfl
    · ext
      · simp [Complex.mul_re]; ring
      · simp [Complex.mul_im]
      · simp
      · simp

@[simp]
theorem coe_circleProdCircleToQuatHom (p : Circle × Circle) :
    (circleProdCircleToQuatHom p).1 = p.1 ∧
      ((circleProdCircleToQuatHom p).2 : ℍ[ℝ]) = ⟨(p.2 : ℂ).re, (p.2 : ℂ).im, 0, 0⟩ :=
  ⟨rfl, rfl⟩

theorem circleProdCircleToQuatHom_injective : Function.Injective circleProdCircleToQuatHom := by
  intro p q h
  have h1 : p.1 = q.1 := congrArg (fun z : Circle × unitary ℍ[ℝ] ↦ z.1) h
  have h2re := congrArg (fun z : Circle × unitary ℍ[ℝ] ↦ (z.2 : ℍ[ℝ]).re) h
  have h2im := congrArg (fun z : Circle × unitary ℍ[ℝ] ↦ (z.2 : ℍ[ℝ]).imI) h
  have h2 : p.2 = q.2 := Subtype.ext (Complex.ext h2re h2im)
  exact Prod.ext h1 h2

theorem continuous_circleProdCircleToQuatHom : Continuous circleProdCircleToQuatHom := by
  refine continuous_fst.prodMk (continuous_induced_rng.mpr ?_)
  have hc : Continuous (fun p : Circle × Circle ↦ (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (fun p : Circle × Circle ↦
    ((⟨(p.2 : ℂ).re, (p.2 : ℂ).im, 0, 0⟩ : ℍ[ℝ])))
  rw [continuous_iff_continuousAt]
  intro p
  have heq : (fun q : Circle × Circle ↦ (⟨(q.2 : ℂ).re, (q.2 : ℂ).im, 0, 0⟩ : ℍ[ℝ])) =
      fun q ↦ (Complex.reCLM (q.2 : ℂ)) • (1 : ℍ[ℝ]) +
        (Complex.imCLM (q.2 : ℂ)) • (QuaternionAlgebra.mk 0 1 0 0 : ℍ[ℝ]) := by
    ext q <;> simp
  rw [heq]
  exact (((Complex.reCLM.continuous.comp hc).smul continuous_const).add
    ((Complex.imCLM.continuous.comp hc).smul continuous_const)).continuousAt

private lemma t2Space_quotient_of_closed {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {H : Subgroup Γ} (hH : IsClosed (H : Set Γ)) :
    T2Space (Γ ⧸ H) := by
  rw [t2_iff_isClosed_diagonal]
  let π : Γ → Γ ⧸ H := QuotientGroup.mk
  have hπ : IsOpenQuotientMap (Prod.map π π) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [← hπ.isQuotientMap.isCoinducing.isClosed_preimage]
  have hpre : Prod.map π π ⁻¹' diagonal (Γ ⧸ H) = {p : Γ × Γ | p.1⁻¹ * p.2 ∈ H} := by
    ext ⟨g₁, g₂⟩; simp [π, mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]
  exact hH.preimage ((continuous_fst.inv).mul continuous_snd)

private lemma exists_sHom_of_mem_S {g : Sp2C} (hg : g ∈ S) :
    ∃ p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ, sHom p = g := by
  rw [S_eq_sHom_range] at hg
  exact hg

private lemma sHom_mem_S (p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) : sHom p ∈ S := by
  rw [S_eq_sHom_range]
  exact ⟨p, rfl⟩

private noncomputable def sProdEquiv :
    ↥S ≃ₜ* Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  let e : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ≃* ↥S :=
    { toFun := fun p ↦ ⟨sHom p, sHom_mem_S p⟩
      invFun := fun s ↦ (exists_sHom_of_mem_S s.2).choose
      left_inv := fun p ↦ sHom_injective (exists_sHom_of_mem_S (sHom_mem_S p)).choose_spec
      right_inv := fun s ↦ Subtype.ext (exists_sHom_of_mem_S s.2).choose_spec
      map_mul' := fun p q ↦ Subtype.ext (sHom.map_mul p q) }
  let h : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ ↥S :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_sHom)
  { toEquiv := h.symm.toEquiv
    map_mul' := e.symm.map_mul'
    continuous_toFun := h.symm.continuous
    continuous_invFun := h.continuous }

private lemma sProdEquiv_symm_val (p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ((sProdEquiv.symm p : ↥S) : Sp2C) = sHom p := by
  rw [sProdEquiv]
  rfl

private noncomputable def sQuatEquiv :
    ↥S ≃ₜ* Circle × unitary ℍ[ℝ] :=
  let e := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
  sProdEquiv.trans
    { toFun := fun p ↦ (p.1, e p.2)
      invFun := fun p ↦ (p.1, e.symm p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }

private lemma sQuatEquiv_symm_val (p : Circle × unitary ℍ[ℝ]) :
    ((sQuatEquiv.symm p : ↥S) : Sp2C) =
      sHom (p.1, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup p.2) := by
  rw [sQuatEquiv]
  exact sProdEquiv_symm_val _

private lemma bSubgroupOfS_map_sProdEquiv :
    (B.subgroupOf S).map sProdEquiv.toMonoidHom = circleProdCircleToSU2Hom.range := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsB : (s : Sp2C) ∈ G ⊓ B := by
      rw [← S_inf_B_eq_G_inf_B]; exact ⟨s.2, hs⟩
    obtain ⟨x, y, hdiag⟩ := mem_G_inf_B_iff.mp hsB
    have hEq : s = sProdEquiv.symm (circleProdCircleToSU2Hom (x, y)) := by
      apply Subtype.ext
      rw [sProdEquiv_symm_val]
      ext1
      rw [coe_sHom_apply, hdiag]
      ext i j
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [blockDiagSymp_apply]
    rw [hEq]
    change sProdEquiv (sProdEquiv.symm (circleProdCircleToSU2Hom (x, y))) ∈ _
    rw [sProdEquiv.apply_symm_apply]
    exact ⟨(x, y), rfl⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨sProdEquiv.symm (circleProdCircleToSU2Hom (x, y)), ?_, ?_⟩
    · change ((sProdEquiv.symm (circleProdCircleToSU2Hom (x, y)) : ↥S) : Sp2C) ∈ B
      rw [sProdEquiv_symm_val]
      have hGinfB : sHom (circleProdCircleToSU2Hom (x, y)) ∈ G ⊓ B := by
        rw [mem_G_inf_B_iff]
        refine ⟨x, y, ?_⟩
        rw [coe_sHom_apply]
        ext i j
        rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [blockDiagSymp_apply]
      exact hGinfB.2
    · exact sProdEquiv.apply_symm_apply _

private lemma circle_toComplexMatrix_diag (b : Circle) :
    Quaternion.toComplexMatrix (⟨(b : ℂ).re, (b : ℂ).im, 0, 0⟩ : ℍ[ℝ]) =
      Matrix.diagonal ![(b : ℂ), (b : ℂ)⁻¹] := by
  ext i j
  have hconj : ((b : ℂ).re : ℂ) - ((b : ℂ).im : ℂ) * Complex.I = (b : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp
  fin_cases i <;> fin_cases j <;>
    simp [Quaternion.toComplexMatrix_apply, Complex.re_add_im, hconj]

private lemma bSubgroupOfS_map_sQuatEquiv :
    (B.subgroupOf S).map sQuatEquiv.toMonoidHom = circleProdCircleToQuatHom.range := by
  ext ⟨x, q⟩
  constructor
  · rintro ⟨s, hs, hEq⟩
    have hs_eq : s = sQuatEquiv.symm (x, q) :=
      (sQuatEquiv.symm_apply_eq.mpr hEq.symm).symm
    have hs_val : (s : Sp2C) =
        sHom (x, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q) := by
      rw [hs_eq, sQuatEquiv_symm_val]
    have hsB : (s : Sp2C) ∈ G ⊓ B := by
      rw [← S_inf_B_eq_G_inf_B]; exact ⟨s.2, hs⟩
    obtain ⟨a, b, hdiag⟩ := mem_G_inf_B_iff.mp hsB
    have hs_mat : (sHom (x, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q) : Mat4) =
        Matrix.diagonal (Sum.elim ![(a : ℂ), (b : ℂ)] ![(a : ℂ)⁻¹, (b : ℂ)⁻¹]) := by
      rw [← hs_val, hdiag]
    rw [coe_sHom_apply] at hs_mat
    have hdiag_blocks :
        Matrix.diagonal (Sum.elim ![(a : ℂ), (b : ℂ)] ![(a : ℂ)⁻¹, (b : ℂ)⁻¹]) =
          blockDiagSymp (Matrix.diagonal ![(a : ℂ), (a : ℂ)⁻¹])
            (Matrix.diagonal ![(b : ℂ), (b : ℂ)⁻¹]) := by
      ext i j
      rcases i with c | c <;> rcases j with d | d <;> fin_cases c <;> fin_cases d <;>
        simp [blockDiagSymp_apply]
    rw [hdiag_blocks] at hs_mat
    obtain ⟨hA, hB⟩ := blockDiagSymp_injective hs_mat
    have hx : x = a := by
      apply Subtype.ext
      simpa using congrFun (congrFun hA 0) 0
    have hq : q = (circleProdCircleToQuatHom (a, b)).2 := by
      apply Subtype.ext
      apply Quaternion.toComplexMatrix_injective
      rw [← Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
        ← Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply, hB]
      exact (circle_toComplexMatrix_diag b).symm
    refine ⟨(a, b), Prod.ext hx.symm hq.symm⟩
  · rintro ⟨⟨a, b⟩, hEq⟩
    refine ⟨sQuatEquiv.symm (x, q), ?_, ?_⟩
    · change ((sQuatEquiv.symm (x, q) : ↥S) : Sp2C) ∈ B
      rw [sQuatEquiv_symm_val]
      have hq : (q : ℍ[ℝ]) = ⟨(b : ℂ).re, (b : ℂ).im, 0, 0⟩ :=
        congrArg (fun z : Circle × unitary ℍ[ℝ] ↦ (z.2 : ℍ[ℝ])) hEq.symm
      have hmat_q : (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q :
          Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(b : ℂ), (b : ℂ)⁻¹] := by
        rw [Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply,
          Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, hq, circle_toComplexMatrix_diag]
      have hGinfB :
          sHom (x, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q) ∈ G ⊓ B := by
        rw [mem_G_inf_B_iff]
        refine ⟨x, b, ?_⟩
        rw [coe_sHom_apply, hmat_q]
        ext i j
        rcases i with c | c <;> rcases j with d | d <;> fin_cases c <;> fin_cases d <;>
          simp [blockDiagSymp_apply]
      exact hGinfB.2
    · exact sQuatEquiv.apply_symm_apply _

/-- Topological group isomorphism identifying the stabilizer image in `U(1) × SU(2)`
with `U(1) × U(1)`. -/
noncomputable def circleProdCircleToSU2RangeEquiv :
    ↥circleProdCircleToSU2Hom.range ≃ₜ* Circle × Circle :=
  let e : Circle × Circle ≃* ↥circleProdCircleToSU2Hom.range :=
    MulEquiv.ofBijective circleProdCircleToSU2Hom.rangeRestrict
      ⟨fun _ _ h ↦ circleProdCircleToSU2Hom_injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let h : Circle × Circle ≃ₜ ↥circleProdCircleToSU2Hom.range :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_circleProdCircleToSU2Hom)
  { toEquiv := h.symm.toEquiv
    map_mul' := e.symm.map_mul'
    continuous_toFun := h.symm.continuous
    continuous_invFun := h.continuous }

/-- Topological group isomorphism identifying the stabilizer image in `U(1) × Sp(1)`
with `U(1) × U(1)`. -/
noncomputable def circleProdCircleToQuatRangeEquiv :
    ↥circleProdCircleToQuatHom.range ≃ₜ* Circle × Circle :=
  let e : Circle × Circle ≃* ↥circleProdCircleToQuatHom.range :=
    MulEquiv.ofBijective circleProdCircleToQuatHom.rangeRestrict
      ⟨fun _ _ h ↦ circleProdCircleToQuatHom_injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let h : Circle × Circle ≃ₜ ↥circleProdCircleToQuatHom.range :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_circleProdCircleToQuatHom)
  { toEquiv := h.symm.toEquiv
    map_mul' := e.symm.map_mul'
    continuous_toFun := h.symm.continuous
    continuous_invFun := h.continuous }

/-- Explicit homogeneous homeomorphism `(ii)`:
$Z \cong (U(1) \times SU(2)) / (U(1) \times U(1))$. -/
noncomputable def zHomeomorphCircleProdSU2QuotientRange :
    ↥Z ≃ₜ ((Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) ⧸
      circleProdCircleToSU2Hom.range) := by
  let K := B.subgroupOf S
  let K' := circleProdCircleToSU2Hom.range
  let e : ↥S ⧸ K ≃ (Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) ⧸ K' :=
    Quotient.congr sProdEquiv.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply]
      change a⁻¹ * b ∈ K ↔ (sProdEquiv a)⁻¹ * sProdEquiv b ∈ K'
      dsimp only [K, K']
      rw [← bSubgroupOfS_map_sProdEquiv, ← map_inv, ← map_mul]
      exact ⟨fun h ↦ ⟨a⁻¹ * b, h, rfl⟩,
        fun ⟨x, hx, hEq⟩ ↦ sProdEquiv.injective hEq ▸ hx⟩
  have he_cont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
    exact QuotientGroup.continuous_mk.comp sProdEquiv.continuous
  have : CompactSpace (↥S ⧸ K) :=
    QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk
  have hK' : IsClosed (K' : Set (Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
    change IsClosed (Set.range circleProdCircleToSU2Hom)
    rw [← Set.image_univ]
    exact (isCompact_univ.image continuous_circleProdCircleToSU2Hom).isClosed
  have : T2Space ((Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) ⧸ K') :=
    t2Space_quotient_of_closed hK'
  exact zHomeomorphQuotientS.trans he_cont.homeoOfEquivCompactToT2

/-- Explicit homogeneous homeomorphism `(ii)`:
$Z \cong (U(1) \times Sp(1)) / (U(1) \times U(1))$ with `Sp(1) = unitary ℍ[ℝ]`. -/
noncomputable def zHomeomorphCircleProdQuatQuotient :
    ↥Z ≃ₜ ((Circle × unitary ℍ[ℝ]) ⧸ circleProdCircleToQuatHom.range) := by
  let K := B.subgroupOf S
  let K' := circleProdCircleToQuatHom.range
  let e : ↥S ⧸ K ≃ (Circle × unitary ℍ[ℝ]) ⧸ K' :=
    Quotient.congr sQuatEquiv.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply]
      change a⁻¹ * b ∈ K ↔ (sQuatEquiv a)⁻¹ * sQuatEquiv b ∈ K'
      dsimp only [K, K']
      rw [← bSubgroupOfS_map_sQuatEquiv, ← map_inv, ← map_mul]
      exact ⟨fun h ↦ ⟨a⁻¹ * b, h, rfl⟩,
        fun ⟨x, hx, hEq⟩ ↦ sQuatEquiv.injective hEq ▸ hx⟩
  have he_cont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
    exact QuotientGroup.continuous_mk.comp sQuatEquiv.continuous
  have : CompactSpace (↥S ⧸ K) :=
    QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk
  have hK' : IsClosed (K' : Set (Circle × unitary ℍ[ℝ])) := by
    change IsClosed (Set.range circleProdCircleToQuatHom)
    rw [← Set.image_univ]
    exact (isCompact_univ.image continuous_circleProdCircleToQuatHom).isClosed
  have : T2Space ((Circle × unitary ℍ[ℝ]) ⧸ K') :=
    t2Space_quotient_of_closed hK'
  exact zHomeomorphQuotientS.trans he_cont.homeoOfEquivCompactToT2

/-- Canonical embedding of the maximal compact torus `U(1) × U(1)` into `G = Sp(1, 1)`. -/
noncomputable def torusToGHom : Circle × Circle →* ↥G :=
  torusHom.codRestrict G fun p ↦ (mem_G_inf_B_iff.mpr ⟨p.1, p.2, coe_torusHom_apply p⟩).1

@[simp]
theorem coe_torusToGHom_apply (p : Circle × Circle) :
    (torusToGHom p : Sp2C) = torusHom p := by
  rw [torusToGHom]; rfl

theorem torusToGHom_injective : Function.Injective torusToGHom :=
  fun _ _ h ↦ torusHom_injective (congrArg Subtype.val h)

theorem continuous_torusToGHom : Continuous torusToGHom :=
  continuous_induced_rng.mpr continuous_torusHom

theorem bSubgroupOfG_eq_torusToGHom_range :
    B.subgroupOf G = torusToGHom.range := by
  ext ⟨g, hgG⟩
  change g ∈ B ↔ ∃ p : Circle × Circle, torusToGHom p = ⟨g, hgG⟩
  constructor
  · intro hgB
    obtain ⟨x, y, hdiag⟩ := mem_G_inf_B_iff.mp ⟨hgG, hgB⟩
    refine ⟨(x, y), Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_torusToGHom_apply, coe_torusHom_apply, hdiag]
  · rintro ⟨⟨x, y⟩, hEq⟩
    have hg : g = torusHom (x, y) := (congrArg Subtype.val hEq).symm
    rw [hg]
    exact (mem_G_inf_B_iff.mpr ⟨x, y, coe_torusHom_apply (x, y)⟩).2

/-- Topological group isomorphism `torusToGHom.range ≃ₜ* U(1) × U(1)`. -/
noncomputable def torusToGHomRangeEquiv :
    ↥torusToGHom.range ≃ₜ* Circle × Circle :=
  let e : Circle × Circle ≃* ↥torusToGHom.range :=
    MulEquiv.ofBijective torusToGHom.rangeRestrict
      ⟨fun _ _ h ↦ torusToGHom_injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let h : Circle × Circle ≃ₜ ↥torusToGHom.range :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_torusToGHom)
  { toEquiv := h.symm.toEquiv
    map_mul' := e.symm.map_mul'
    continuous_toFun := h.symm.continuous
    continuous_invFun := h.continuous }

/-- Explicit homogeneous homeomorphism `(iii)`:
$D \cong Sp(1, 1) / (U(1) \times U(1))$. -/
noncomputable def dHomeomorphGQuotientTorus :
    ↥D ≃ₜ (↥G ⧸ torusToGHom.range) :=
  let e : ↥G ⧸ B.subgroupOf G ≃ₜ ↥G ⧸ torusToGHom.range :=
    { toEquiv := Quotient.congrRight fun a b ↦ by
        simp only [QuotientGroup.leftRel_apply, bSubgroupOfG_eq_torusToGHom_range]
      continuous_toFun := by
        rw [(QuotientGroup.isQuotientMap_mk (B.subgroupOf G)).continuous_iff]
        exact QuotientGroup.continuous_mk
      continuous_invFun := by
        rw [(QuotientGroup.isQuotientMap_mk torusToGHom.range).continuous_iff]
        exact QuotientGroup.continuous_mk }
  dHomeomorphQuotientG.trans e

/-! ### 3. Holomorphic rigidity `(c4)` on `D` -/

/-- `D` equals the `G`-orbit `MulAction.orbit G originX`. -/
theorem D_eq_orbitG : D = MulAction.orbit G originX := by
  ext x
  rw [mem_D_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, smul_originX g⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, hg, (smul_originX g).symm⟩

/-- The open subset `D ⊂ Sp2C ⧸ B` bundled as `TopologicalSpace.Opens`. -/
def dOpens : TopologicalSpace.Opens (Sp2C ⧸ B) :=
  ⟨D, isOpen_D⟩

theorem dOpens_eq_domainOpens : dOpens = domainOpens := by
  ext x
  change x ∈ D ↔ x ∈ (domainOpens : Set (Sp2C ⧸ B))
  rw [coe_domainOpens, D_eq_orbitG]

private lemma mdifferentiable_opens_eq_const_aux
    {U V : TopologicalSpace.Opens (Sp2C ⧸ B)} (hUV : U = V)
    (hV : ∀ {g : V → ℂ}, MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) g → ∀ a b : V, g a = g b)
    {f : U → ℂ} (hf : MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f) (x y : U) :
    f x = f y := by
  subst hUV; exact hV hf x y

private noncomputable def transportHolomorphicAlgEquiv
    {U V : TopologicalSpace.Opens (Sp2C ⧸ B)} (hUV : U = V)
    (e : C^ω⟮𝓘(ℂ, Fin 4 → ℂ), V; 𝓘(ℂ, ℂ), ℂ⟯ ≃ₐ[ℂ] ℂ) :
    C^ω⟮𝓘(ℂ, Fin 4 → ℂ), U; 𝓘(ℂ, ℂ), ℂ⟯ ≃ₐ[ℂ] ℂ := by
  subst hUV; exact e

private noncomputable def transportStructureSheafAlgEquiv
    {U V : TopologicalSpace.Opens (Sp2C ⧸ B)} (hUV : U = V)
    (e : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (Sp2C ⧸ B)).obj.obj
      (Opposite.op V)) ≃ₐ[ℂ] ℂ) :
    ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (Sp2C ⧸ B)).obj.obj
      (Opposite.op U)) ≃ₐ[ℂ] ℂ := by
  subst hUV; exact e

/-- Every holomorphic function on `D` is constant (`arXiv:2208.02158v1`, Section 1 `(c4)`). -/
theorem exists_const_of_mdifferentiableOn_D {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f D) :
    ∃ c : ℂ, ∀ x ∈ D, f x = c := by
  rw [D_eq_orbitG] at hf ⊢
  exact exists_const_of_mdifferentiableOn_orbitG hf

/-- Any holomorphic function `dOpens → ℂ` is constant. -/
theorem mdifferentiable_dOpens_eq_const {f : dOpens → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f) (x y : dOpens) :
    f x = f y :=
  mdifferentiable_opens_eq_const_aux dOpens_eq_domainOpens mdifferentiable_domainOpens_eq_const
    hf x y

/-- Canonical `ℂ`-algebra isomorphism $\mathcal{O}(D) \simeq_{\mathbb{C}} \mathbb{C}$ for
complex-analytic functions on `dOpens`. -/
noncomputable def holomorphicDAlgEquiv :
    C^ω⟮𝓘(ℂ, Fin 4 → ℂ), dOpens; 𝓘(ℂ, ℂ), ℂ⟯ ≃ₐ[ℂ] ℂ :=
  transportHolomorphicAlgEquiv dOpens_eq_domainOpens holomorphicDomainAlgEquiv

/-- Canonical `ℂ`-algebra isomorphism identifying sections of `TauCeti.holomorphicStructureSheaf`
over `dOpens` with `ℂ`. -/
noncomputable def structureSheafDAlgEquiv :
    ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (Sp2C ⧸ B)).obj.obj
      (Opposite.op dOpens)) ≃ₐ[ℂ] ℂ :=
  transportStructureSheafAlgEquiv dOpens_eq_domainOpens structureSheafDomainAlgEquiv

/-! ### 4. Bundled main theorems for Section 1 and Example 1 -/

/-- Main theorem of Section 1 (`main.tex`): `Sp2C` is a simply connected
complex semisimple Lie group, `X = Sp2C ⧸ B` is a compact connected complex flag manifold,
`Q < ⊤` is a closed connected complex Lie subgroup, `Z` is a compact connected complex
submanifold of `X`, `D` is a domain in `X`, `Pr` is a `Sp2C`-equivariant holomorphic
submersion, and conditions `(c1)`–`(c4)` all hold. -/
theorem section_one_counterexample :
    SimplyConnectedSpace Sp2C ∧
    LieAlgebra.IsSemisimple ℂ sp2C ∧
    IsClosed (B : Set Sp2C) ∧
    ConnectedSpace ↥B ∧
    LieAlgebra.IsSolvable bAlg ∧
    CompactSpace (Sp2C ⧸ B) ∧
    ConnectedSpace (Sp2C ⧸ B) ∧
    Q < ⊤ ∧
    IsClosed (Q : Set Sp2C) ∧
    ConnectedSpace ↥Q ∧
    IsCompact Z ∧
    IsConnected Z ∧
    TauCeti.IsMAnalyticSubmanifold 𝓘(ℂ, Fin 4 → ℂ)
      (ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ)) 1 Z ∧
    IsOpen D ∧
    IsConnected D ∧
    MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) Pr ∧
    Manifold.IsSubmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω Pr ∧
    B ≤ Q ∧
    (∃ y : Sp2C ⧸ Q, Z ⊆ Pr ⁻¹' {y}) ∧
    Z ⊆ D ∧
    Nonempty (C^ω⟮𝓘(ℂ, Fin 4 → ℂ), dOpens; 𝓘(ℂ, ℂ), ℂ⟯ ≃ₐ[ℂ] ℂ) ∧
    (∀ f : Sp2C ⧸ B → ℂ, MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f D →
      ∃ c : ℂ, ∀ x ∈ D, f x = c) :=
  ⟨simplyConnectedSpace_Sp2C, isSemisimple_sp2, isClosed_B, connectedSpace_B, isSolvable_bAlg,
    compactSpace_quotientB, connectedSpace_quotientB, Q_lt_top, isClosed_Q, connectedSpace_Q,
    isCompact_Z, isConnected_Z, isMAnalyticSubmanifold_complex_Z, isOpen_D, isConnected_D,
    mdifferentiable_Pr, isSubmersion_Pr, B_le_Q, Z_contained_in_fiber_Pr, Z_subset_D,
    ⟨holomorphicDAlgEquiv⟩, fun _ hf ↦ exists_const_of_mdifferentiableOn_D hf⟩

/-- Main theorem of Example 1 (`main.tex`): Borel root-space decomposition,
compact connected `S ≤ G` with `S ≃ₜ* U(1) × Sp(1)`, claims `(i)`–`(v)` including explicit
real dimensions `dim_ℝ Z = 2` and `dim_ℝ D = 8 = dim_ℝ (G_ℂ / B)`, and `(c1)`–`(c4)`. -/
theorem example_one_results :
    (bAlg = cartanH ⊔ negRootSubalgebra ∧
      Disjoint (cartanH : Submodule ℂ sp2C) (negRootSubalgebra : Submodule ℂ sp2C) ∧
      cartanH.IsCartanSubalgebra ∧ LieAlgebra.IsSolvable bAlg ∧ B ≤ Q) ∧
    (S ≤ G ∧ IsCompact (S : Set Sp2C) ∧ ConnectedSpace ↥S ∧
      Nonempty (↥S ≃ₜ* Circle × unitary ℍ[ℝ])) ∧
    (S ⊓ B = G ⊓ B ∧
      Nonempty (↥(G ⊓ B) ≃ₜ* Circle × Circle)) ∧
    (Z = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' {g : Sp2C | ∃ s ∈ S, ∃ b ∈ B, g = s * b} ∧
      Nonempty (↥Z ≃ₜ (↥S ⧸ B.subgroupOf S)) ∧
      Nonempty (↥Z ≃ₜ ((Circle × unitary ℍ[ℝ]) ⧸ circleProdCircleToQuatHom.range)) ∧
      TauCeti.IsMAnalyticSubmanifold 𝓘(ℝ, Fin 4 → ℂ) (TauCeti.complexPiEquivRealPi 4) 2 Z) ∧
    (D = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' {g : Sp2C | ∃ h ∈ G, ∃ b ∈ B, g = h * b} ∧
      Nonempty (↥D ≃ₜ (↥G ⧸ B.subgroupOf G)) ∧
      Nonempty (↥D ≃ₜ (↥G ⧸ torusToGHom.range)) ∧
      TauCeti.IsMAnalyticSubmanifold 𝓘(ℝ, Fin 4 → ℂ) (TauCeti.complexPiEquivRealPi 4) 8 D ∧
      TauCeti.IsMAnalyticSubmanifold 𝓘(ℝ, Fin 4 → ℂ) (TauCeti.complexPiEquivRealPi 4) 8
        (Set.univ : Set (Sp2C ⧸ B)) ∧
      Module.finrank ℝ (Fin 4 → ℂ) = 8) ∧
    (∀ s ∈ S, ∀ b ∈ B, s * b ∈ Q) ∧
    (Z ⊆ (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (Q : Set Sp2C) ∧
      (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (Q : Set Sp2C) = Pr ⁻¹' {Pr originX}) ∧
    (Z ⊆ D ∧
      (∃ y : Sp2C ⧸ Q, Z ⊆ Pr ⁻¹' {y}) ∧
      Nonempty (((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (Sp2C ⧸ B)).obj.obj
        (Opposite.op dOpens)) ≃ₐ[ℂ] ℂ)) :=
  ⟨⟨bAlg_eq_cartanH_sup_negRoots, disjoint_cartanH_negRootSubalgebra,
      isCartanSubalgebra_cartanH, isSolvable_bAlg, B_le_Q⟩,
    ⟨S_le_G, isCompact_S, connectedSpace_S, ⟨sContinuousMulEquivQuat⟩⟩,
    ⟨S_inf_B_eq_G_inf_B, ⟨gInfBContinuousMulEquiv⟩⟩,
    ⟨Z_eq_SB_quotient, ⟨zHomeomorphQuotientS⟩, ⟨zHomeomorphCircleProdQuatQuotient⟩,
      isMAnalyticSubmanifold_real_Z⟩,
    ⟨D_eq_GB_quotient, ⟨dHomeomorphQuotientG⟩, ⟨dHomeomorphGQuotientTorus⟩,
      isMAnalyticSubmanifold_real_D, isMAnalyticSubmanifold_real_quotientB,
      finrank_real_model_quotientB⟩,
    S_mul_B_subset_Q, Z_subset_Q_quotient_eq_preimage_Pr,
    ⟨Z_subset_D, Z_contained_in_fiber_Pr, ⟨structureSheafDAlgEquiv⟩⟩⟩

end Papers.arxiv_2208_02158
