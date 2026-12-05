module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Halil Gümüş, Hamid Reza Moradi, and
   Mohammad Sababheh, "Operator inequalities via accretive transforms", arXiv:2204.07618 (v1),
   https://arxiv.org/abs/2204.07618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Papers.arxiv_2204_07618.OperatorInequalities

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Operator Inequalities via Accretive Transforms (Part 2)

This module formalizes the second half of Section 2 of Gümüş, Moradi, and Sababheh,
*Operator inequalities via accretive transforms* (`arXiv:2204.07618v1`):
Lemma 2.1, Corollary 2.2(i)–(ii), Bhatia–Kittaneh's inequality (1.9) and the valid portions of
the ensuing Remark, Lemma 2.2, Theorem 2.5(i)–(iii), and the repaired
Corollary 2.3(i)–(ii).

## Main declarations

- `Papers.arxiv_2204_07618.le_smul_iff_norm_sqrt_comp_inv_sqrt_le`: Lemma 2.1.
- `Papers.arxiv_2204_07618.modulus_anticommutator_realPart_inv_le`,
  `Papers.arxiv_2204_07618.selfAdjoint_anticommutator_realPart_inv_le`,
  `Papers.arxiv_2204_07618.modulus_anticommutator_imaginaryPart_inv_le`,
  `Papers.arxiv_2204_07618.selfAdjoint_anticommutator_imaginaryPart_inv_le`:
  Corollary 2.2(i)–(ii).
- `Papers.arxiv_2204_07618.bhatia_kittaneh_opNorm_comp_le`: Bhatia–Kittaneh inequality
  `‖A ∘L B‖ ≤ (1 / 4) * ‖A + B‖ ^ 2` for `0 ≤ A, B` (`\cite[(1.9)]{9}`).
- `Papers.arxiv_2204_07618.remark_ned_bhakit_chain_one`,
  `Papers.arxiv_2204_07618.remark_ned_bhakit_chain_two`,
  `Papers.arxiv_2204_07618.remark_ned_bhakit_chain_three`: valid inequalities of the Remark
  following Corollary 2.2.
- `Papers.arxiv_2204_07618.sqrt_unitalPositiveMap_modulus_sq_le`: Lemma 2.2.
- `Papers.arxiv_2204_07618.realPart_le_kantorovich_modulus`,
  `Papers.arxiv_2204_07618.imaginaryPart_le_kantorovich_adjoint_modulus`,
  `Papers.arxiv_2204_07618.realPart_inv_le_kantorovich_modulus_inv`: Theorem 2.5(i)–(iii).
- `Papers.arxiv_2204_07618.realPart_sub_modulus_le`,
  `Papers.arxiv_2204_07618.imaginaryPart_sub_adjoint_modulus_le`: repaired Corollary 2.3(i)–(ii).

## Source correspondence

- `main.tex` (Section 2, lines 278–395):
  -  (Lemma 2.1): `le_smul_iff_norm_sqrt_comp_inv_sqrt_le`.
  -  (Corollary 2.2): `modulus_anticommutator_realPart_inv_le`,
    `selfAdjoint_anticommutator_realPart_inv_le`,
    `modulus_anticommutator_imaginaryPart_inv_le`,
    `selfAdjoint_anticommutator_imaginaryPart_inv_le`.
  -  (Remark): `bhatia_kittaneh_opNorm_comp_le`,
    `remark_ned_bhakit_chain_one`, `remark_ned_bhakit_chain_two`,
    `remark_ned_bhakit_chain_three`.
  -  (Lemma 2.2): `sqrt_unitalPositiveMap_modulus_sq_le`.
  -  (Theorem 2.5): `realPart_le_kantorovich_modulus`,
    `imaginaryPart_le_kantorovich_adjoint_modulus`, `realPart_inv_le_kantorovich_modulus_inv`.
  - Corollary 2.3: `realPart_sub_modulus_le`, `imaginaryPart_sub_adjoint_modulus_le`.

## Formalization Notes

- In the Remark, the middle inequalities comparing
  `4 * ‖|A| ∘L (ℜ A)⁻² ∘L |A|‖` with `‖|A| ∘L (ℜ A)⁻¹ + (ℜ A)⁻¹ ∘L |A|‖ ^ 2` (and their
  consequences in the `(ℜ A)⁻²` and `(ℜ A)^2` chains) do not hold in general because
  `|A| ∘L (ℜ A)⁻¹` need not be positive; the remaining inequalities hold and are formalized here,
  with counterexamples in `Papers/arxiv_2204_07618/Counterexamples.lean`.
- Corollary 2.3 prints `(M - m)^2` in the numerator instead of `(√M - √m)^2`, which fails when
  `√M + √m < 1`; the sharp inequality with `(√M - √m)^2` is formalized here (see
  `## Formalization Notes` in `Papers/arxiv_2204_07618/README.md`).
-/

public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2204_07618

open ContinuousLinearMap

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_real_smul_one' (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

private lemma smul_sub_smul_one_le_kantorovich_sq' {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    ((M + m : ℝ) : ℂ) • S - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • S ^ 2 := by
  set α : ℝ := (M + m) / (2 * √(M * m))
  set β : ℝ := √(M * m)
  set T : H →L[ℂ] H := (α : ℂ) • S - (β : ℂ) • (1 : H →L[ℂ] H)
  have hTsa : IsSelfAdjoint T := by
    refine IsSelfAdjoint.sub ?_ (isSelfAdjoint_real_smul_one' β)
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hS.star_eq]
  have hTsq : 0 ≤ T ^ 2 := isSelfAdjoint_sq_nonneg hTsa
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hM hm)
  have hcoeff1 : (2 : ℂ) * ((α : ℂ) * (β : ℂ)) = ((M + m : ℝ) : ℂ) := by
    dsimp only [α, β]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    have hne : √(M * m) ≠ 0 := hβ_pos.ne'
    field_simp
  have hcoeff2 : (β : ℂ) * (β : ℂ) = ((M * m : ℝ) : ℂ) := by
    dsimp only [β]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hM hm).le]
  have hexp : T ^ 2 = (((α ^ 2 : ℝ) : ℂ) • S ^ 2) -
      (((M + m : ℝ) : ℂ) • S - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    ext x
    simp only [T, sq, mul_def, comp_apply, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul, smul_sub, smul_smul, ← hcoeff1, ← hcoeff2]
    rw [← Complex.ofReal_mul, mul_comm (β : ℂ) (α : ℂ), ← one_add_one_eq_two, add_mul, one_mul,
      add_smul]
    abel
  rw [hexp] at hTsq
  exact sub_nonneg.mp hTsq

private lemma selfAdjoint_le_modulus {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    S ≤ S.modulus := by
  refine sub_nonneg.mp ?_
  rw [S.modulus_eq_abs, CFC.abs_sub_self S hS]
  exact nsmul_nonneg (CFC.negPart_nonneg S) 2

private lemma isUnit_adjoint_of_isUnit {A : H →L[ℂ] H} (hu : IsUnit A) : IsUnit (A†) := by
  have h1 : (↑hu.unit⁻¹ : H →L[ℂ] H) * A = 1 := by simp
  have h2 : A * (↑hu.unit⁻¹ : H →L[ℂ] H) = 1 := by simp
  exact ⟨⟨A†, (↑hu.unit⁻¹)†,
    by rw [mul_def, ← adjoint_comp, ← mul_def, h1, adjoint_one],
    by rw [mul_def, ← adjoint_comp, ← mul_def, h2, adjoint_one]⟩, rfl⟩

private lemma isUnit_modulus_of_isUnit {A : H →L[ℂ] H} (hu : IsUnit A) :
    IsUnit A.modulus := by
  have hadj := isUnit_adjoint_of_isUnit hu
  have hsq : IsUnit (A.modulus ^ 2) := by
    rw [sq, mul_def, modulus_comp_modulus, ← mul_def]
    exact hadj.mul hu
  rw [← CFC.sqrt_sq A.modulus A.modulus_nonneg]
  exact (CFC.isUnit_sqrt_iff _ (isSelfAdjoint_sq_nonneg A.isSelfAdjoint_modulus)).mpr hsq

private lemma anticommutator_ne_zero_of_nonneg_of_isUnit [Nontrivial H] {S T : H →L[ℂ] H}
    (hS : 0 ≤ S) (huS : IsUnit S) (huT : IsUnit T) : S ∘L T + T ∘L S ≠ 0 := by
  intro h0
  have hST : S * T = -(T * S) := by
    rw [mul_def, mul_def]
    exact eq_neg_of_add_eq_zero_left h0
  have hS2T : Commute (S * S) T := by
    calc (S * S) * T = S * (S * T) := mul_assoc S S T
      _ = S * (-(T * S)) := by rw [hST]
      _ = -((S * T) * S) := by rw [mul_neg, ← mul_assoc]
      _ = -((-(T * S)) * S) := by rw [hST]
      _ = T * (S * S) := by rw [neg_mul, neg_neg, mul_assoc]
  have hS_cfc : S = cfc Real.sqrt (S * S) := by
    have hS2_nn : 0 ≤ S * S := by
      rw [← sq]
      exact isSelfAdjoint_sq_nonneg (nonneg_iff_isPositive.mp hS).isSelfAdjoint
    conv_lhs => rw [← CFC.sqrt_sq S hS]
    rw [sq, CFC.sqrt_eq_real_sqrt (S * S) hS2_nn, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  have hcomm : Commute S T := by
    rw [hS_cfc]
    exact hS2T.cfc_real Real.sqrt
  have h2ST : (2 : ℂ) • (S * T) = 0 := by
    calc (2 : ℂ) • (S * T) = S * T + S * T := two_smul ℂ (S * T)
      _ = S * T + T * S := by rw [hcomm.eq]
      _ = S ∘L T + T ∘L S := by rw [mul_def, mul_def]
      _ = 0 := h0
  have hmul0 : S * T = 0 := (smul_eq_zero.mp h2ST).resolve_left (by norm_num)
  have huST : IsUnit (S * T) := huS.mul huT
  rw [hmul0] at huST
  obtain ⟨u, hu⟩ := huST
  have h10 : (1 : H →L[ℂ] H) = 0 := by
    calc (1 : H →L[ℂ] H) = (u : H →L[ℂ] H) * ↑u⁻¹ := u.mul_inv.symm
      _ = 0 * ↑u⁻¹ := by rw [hu]
      _ = 0 := zero_mul _
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact hx (by simpa using DFunLike.congr_fun h10 x)

private lemma smul_inv_le_of_le_smul {c : ℝ} (hc : 0 < c) {X Y : H →L[ℂ] H}
    (hX0 : 0 ≤ X) (huX : IsUnit X) (huY : IsUnit Y) (hle : X ≤ (c : ℂ) • Y) :
    (c⁻¹ : ℂ) • Ring.inverse Y ≤ Ring.inverse X := by
  set uX := huX.unit
  set uY := huY.unit
  let uB : (H →L[ℂ] H)ˣ :=
    ⟨(c : ℂ) • (uY : H →L[ℂ] H), (c⁻¹ : ℂ) • (↑uY⁻¹ : H →L[ℂ] H),
      by rw [smul_mul_smul_comm, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
           mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul, uY.mul_inv],
      by rw [smul_mul_smul_comm, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
           inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul, uY.inv_mul]⟩
  have hX_eq : (uX : H →L[ℂ] H) = X := huX.unit_spec
  have hY_eq : (uY : H →L[ℂ] H) = Y := huY.unit_spec
  have hinv := CStarAlgebra.inv_le_inv (a := uX) (b := uB)
    (by rwa [hX_eq])
    (by
      dsimp only [uB]
      rwa [hX_eq, hY_eq])
  rw [← hY_eq, ← hX_eq, Ring.inverse_unit, Ring.inverse_unit]
  exact hinv

end Helpers

section Lemma2_1_And_Cor2_2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.1**: for positive operators `A, B ≥ 0` with `B` invertible (`IsUnit B`)
and `α > 0`, `A ≤ α • B` if and only if `‖CFC.sqrt A ∘L (CFC.sqrt B)⁻¹‖ ≤ √α`. -/
theorem le_smul_iff_norm_sqrt_comp_inv_sqrt_le {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : IsUnit B) {α : ℝ} (hα : 0 < α) :
    A ≤ (α : ℂ) • B ↔
      ‖CFC.sqrt A ∘L (↑((CFC.isUnit_sqrt_iff B hB).mpr hu).unit⁻¹ : H →L[ℂ] H)‖ ≤ √α := by
  set S : H →L[ℂ] H := CFC.sqrt A
  set T : H →L[ℂ] H := CFC.sqrt B
  have huT : IsUnit T := (CFC.isUnit_sqrt_iff B hB).mpr hu
  set Tinv : H →L[ℂ] H := ↑huT.unit⁻¹
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hTsa : IsSelfAdjoint T := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hTinv_sa : IsSelfAdjoint Tinv := by
    have hTunit : star huT.unit = huT.unit := Units.ext hTsa.star_eq
    rw [IsSelfAdjoint, show Tinv = ↑(huT.unit⁻¹) from rfl, ← Units.coe_star, star_inv, hTunit]
  have hSS : S ∘L S = A := CFC.sqrt_mul_sqrt_self A hA
  have hTT : T ∘L T = B := CFC.sqrt_mul_sqrt_self B hB
  have hTTinv : T ∘L Tinv = 1 := huT.unit.mul_inv
  have hTinvT : Tinv ∘L T = 1 := huT.unit.inv_mul
  set X : H →L[ℂ] H := S ∘L Tinv
  have hXX : X† ∘L X = Tinv ∘L A ∘L Tinv := by
    dsimp only [X]
    rw [adjoint_comp, hSsa.adjoint_eq, hTinv_sa.adjoint_eq, comp_assoc, ← comp_assoc S S, hSS]
  have hXX_nn : 0 ≤ X† ∘L X := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hnorm_iff : ‖X‖ ≤ √α ↔ X† ∘L X ≤ α • (1 : H →L[ℂ] H) := by
    rw [← sq_le_sq₀ (norm_nonneg X) (Real.sqrt_nonneg α), Real.sq_sqrt hα.le,
      sq, ← CStarRing.norm_star_mul_self, star_eq_adjoint, mul_def]
    refine ⟨fun h ↦ (le_opNorm_smul_one_of_nonneg hXX_nn).trans ?_, fun h ↦ ?_⟩
    · rw [← Complex.coe_smul]
      exact smul_le_smul_of_nonneg_right (α := ℝ) (β := H →L[ℂ] H) h
        (zero_le_one : (0 : H →L[ℂ] H) ≤ 1)
    · have hn := norm_le_norm_of_nonneg_le hXX_nn h
      rw [norm_smul, Real.norm_of_nonneg hα.le] at hn
      have h1_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
        opNorm_le_bound _ zero_le_one fun x ↦ by simp
      exact hn.trans (mul_le_of_le_one_right hα.le h1_le)
  rw [hnorm_iff, hXX]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := conj_le_conj_of_le h Tinv
    rw [hTinv_sa.adjoint_eq, ← comp_assoc] at hc
    have hrhs : Tinv ∘L ((α : ℂ) • B) ∘L Tinv = α • (1 : H →L[ℂ] H) := by
      ext x
      rw [comp_apply, comp_apply, smul_apply, Tinv.map_smul, ← hTT, comp_apply T T (Tinv x),
        ← comp_apply T Tinv x, hTTinv, one_apply_eq_self, ← comp_apply Tinv T x, hTinvT,
        one_apply_eq_self, smul_apply, one_apply_eq_self, Complex.coe_smul]
    rwa [hrhs] at hc
  · have hc := conj_le_conj_of_le h T
    rw [hTsa.adjoint_eq, ← comp_assoc] at hc
    have hlhs : T ∘L (Tinv ∘L A ∘L Tinv) ∘L T = A := by
      ext x
      rw [comp_apply, comp_apply, comp_apply, comp_apply, ← comp_apply Tinv T x, hTinvT,
        one_apply_eq_self, ← comp_apply T Tinv (A x), hTTinv, one_apply_eq_self]
    have hrhs : T ∘L (α • (1 : H →L[ℂ] H)) ∘L T = (α : ℂ) • B := by
      ext x
      rw [comp_apply, comp_apply, smul_apply, one_apply_eq_self, ← Complex.coe_smul α (T x),
        T.map_smul, ← comp_apply T T x, hTT, smul_apply]
    rw [comp_assoc, hlhs, hrhs] at hc
    exact hc

/-- **Corollary 2.2(i), part 1**: for `0 < m < M`, if `ℜ A` is invertible and
`C_{M,m}(A)` is accretive, then
`| |A| (ℜ A)⁻¹ + (ℜ A)⁻¹ |A| | ≤ ((M + m) / √(M * m)) • 1`. -/
theorem modulus_anticommutator_realPart_inv_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huR : IsUnit (ℜ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m A)) :
    (A.modulus ∘L (↑huR.unit⁻¹ : H →L[ℂ] H) +
        (↑huR.unit⁻¹ : H →L[ℂ] H) ∘L A.modulus).modulus ≤
      (((M + m) / √(M * m) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hM : 0 < M := hm.trans hmM
  have hR_nn : 0 ≤ (ℜ A : H →L[ℂ] H) :=
    (isAccretive_iff_realPart_nonneg _).mp
      (isAccretive_of_isAccretive_accretiveTransform hm.le hmM hC)
  have hsq_le := modulus_sq_le_kantorovich_realPart_sq hm hM hC
  have hα_pos : 0 < ((M + m) / (2 * √(M * m))) ^ 2 := by positivity
  have huR2 : IsUnit ((ℜ A : H →L[ℂ] H) ^ 2) := huR.pow 2
  have hlem := (le_smul_iff_norm_sqrt_comp_inv_sqrt_le
    (isSelfAdjoint_sq_nonneg A.isSelfAdjoint_modulus)
    (isSelfAdjoint_sq_nonneg (ℜ A).2) huR2 hα_pos).mp hsq_le
  have hs1 : CFC.sqrt (A.modulus ^ 2) = A.modulus := CFC.sqrt_sq A.modulus A.modulus_nonneg
  have hs2 : CFC.sqrt ((ℜ A : H →L[ℂ] H) ^ 2) = (ℜ A : H →L[ℂ] H) := CFC.sqrt_sq _ hR_nn
  have hinv_eq : (↑((CFC.isUnit_sqrt_iff _ (isSelfAdjoint_sq_nonneg (ℜ A).2)).mpr huR2).unit⁻¹ :
      H →L[ℂ] H) = (↑huR.unit⁻¹ : H →L[ℂ] H) := by
    have hu_eq : ((CFC.isUnit_sqrt_iff _ (isSelfAdjoint_sq_nonneg (ℜ A).2)).mpr huR2).unit =
        huR.unit := Units.ext hs2
    rw [hu_eq]
  rw [hs1, hinv_eq, Real.sqrt_sq (by positivity)] at hlem
  set Rinv : H →L[ℂ] H := (↑huR.unit⁻¹ : H →L[ℂ] H)
  have hRinv_sa : IsSelfAdjoint Rinv := by
    have hRunit : star huR.unit = huR.unit := Units.ext (ℜ A).2.star_eq
    rw [IsSelfAdjoint, show Rinv = ↑(huR.unit⁻¹) from rfl, ← Units.coe_star, star_inv, hRunit]
  set S : H →L[ℂ] H := A.modulus ∘L Rinv + Rinv ∘L A.modulus
  have hadj : (A.modulus ∘L Rinv)† = Rinv ∘L A.modulus := by
    rw [adjoint_comp, A.adjoint_modulus, hRinv_sa.adjoint_eq]
  have hS_norm : ‖S‖ ≤ (M + m) / √(M * m) := by
    calc ‖S‖ ≤ ‖A.modulus ∘L Rinv‖ + ‖Rinv ∘L A.modulus‖ := norm_add_le _ _
      _ = 2 * ‖A.modulus ∘L Rinv‖ := by
            rw [← hadj, adjoint.norm_map]
            ring
      _ ≤ 2 * ((M + m) / (2 * √(M * m))) := by linarith
      _ = (M + m) / √(M * m) := by ring
  have hmod_le := le_opNorm_smul_one_of_nonneg S.modulus_nonneg
  rw [S.norm_modulus, Complex.coe_smul] at hmod_le
  rw [Complex.coe_smul]
  exact hmod_le.trans (smul_le_smul_of_nonneg_right hS_norm (zero_le_one : (0 : H →L[ℂ] H) ≤ 1))

/-- **Corollary 2.2(i), part 2**: for `0 < m < M`, if `ℜ A` is invertible and
`C_{M,m}(A)` is accretive, then
`|A| (ℜ A)⁻¹ + (ℜ A)⁻¹ |A| ≤ ((M + m) / √(M * m)) • 1`. -/
theorem selfAdjoint_anticommutator_realPart_inv_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huR : IsUnit (ℜ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m A)) :
    A.modulus ∘L (↑huR.unit⁻¹ : H →L[ℂ] H) +
        (↑huR.unit⁻¹ : H →L[ℂ] H) ∘L A.modulus ≤
      (((M + m) / √(M * m) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  set Rinv : H →L[ℂ] H := (↑huR.unit⁻¹ : H →L[ℂ] H)
  have hRinv_sa : IsSelfAdjoint Rinv := by
    have hRunit : star huR.unit = huR.unit := Units.ext (ℜ A).2.star_eq
    rw [IsSelfAdjoint, show Rinv = ↑(huR.unit⁻¹) from rfl, ← Units.coe_star, star_inv, hRunit]
  set S : H →L[ℂ] H := A.modulus ∘L Rinv + Rinv ∘L A.modulus
  have hS_sa : IsSelfAdjoint S := by
    dsimp only [S]
    rw [IsSelfAdjoint, star_eq_adjoint, map_add, adjoint_comp, adjoint_comp,
      A.adjoint_modulus, hRinv_sa.adjoint_eq, add_comm]
  exact (selfAdjoint_le_modulus hS_sa).trans
    (modulus_anticommutator_realPart_inv_le hm hmM huR hC)

/-- **Corollary 2.2(ii), part 1**: for `0 < m < M`, if `ℑ A` is invertible and
`C_{M,m}(Complex.I • A†)` is accretive, then
`| |A†| (ℑ A)⁻¹ + (ℑ A)⁻¹ |A†| | ≤ ((M + m) / √(M * m)) • 1`. -/
theorem modulus_anticommutator_imaginaryPart_inv_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huI : IsUnit (ℑ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    ((A†).modulus ∘L (↑huI.unit⁻¹ : H →L[ℂ] H) +
        (↑huI.unit⁻¹ : H →L[ℂ] H) ∘L (A†).modulus).modulus ≤
      (((M + m) / √(M * m) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have huR : IsUnit (ℜ (Complex.I • A†) : H →L[ℂ] H) := by
    simpa only [realPart_I_smul_adjoint] using huI
  have h := modulus_anticommutator_realPart_inv_le hm hmM huR hC
  have hunit : (↑huR.unit⁻¹ : H →L[ℂ] H) = (↑huI.unit⁻¹ : H →L[ℂ] H) := by
    have hu_eq : huR.unit = huI.unit :=
      Units.ext (huR.unit_spec.trans
        ((congrArg Subtype.val (realPart_I_smul_adjoint A)).trans huI.unit_spec.symm))
    rw [hu_eq]
  simpa only [modulus_I_smul_adjoint, hunit] using h

/-- **Corollary 2.2(ii), part 2**: for `0 < m < M`, if `ℑ A` is invertible and
`C_{M,m}(Complex.I • A†)` is accretive, then
`|A†| (ℑ A)⁻¹ + (ℑ A)⁻¹ |A†| ≤ ((M + m) / √(M * m)) • 1`. -/
theorem selfAdjoint_anticommutator_imaginaryPart_inv_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huI : IsUnit (ℑ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    (A†).modulus ∘L (↑huI.unit⁻¹ : H →L[ℂ] H) +
        (↑huI.unit⁻¹ : H →L[ℂ] H) ∘L (A†).modulus ≤
      (((M + m) / √(M * m) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have huR : IsUnit (ℜ (Complex.I • A†) : H →L[ℂ] H) := by
    simpa only [realPart_I_smul_adjoint] using huI
  have h := selfAdjoint_anticommutator_realPart_inv_le hm hmM huR hC
  have hunit : (↑huR.unit⁻¹ : H →L[ℂ] H) = (↑huI.unit⁻¹ : H →L[ℂ] H) := by
    have hu_eq : huR.unit = huI.unit :=
      Units.ext (huR.unit_spec.trans
        ((congrArg Subtype.val (realPart_I_smul_adjoint A)).trans huI.unit_spec.symm))
    rw [hu_eq]
  simpa only [modulus_I_smul_adjoint, hunit] using h

end Lemma2_1_And_Cor2_2

section BhatiaKittanehAndRemark

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma bhatia_kittaneh_of_add_le_one {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B ≤ 1) : ‖A ∘L B‖ ≤ (1 / 4 : ℝ) := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hBsa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hnorm_sym : ‖A ∘L B‖ = ‖B ∘L A‖ := by
    rw [← adjoint.norm_map (A ∘L B), adjoint_comp, hAsa.adjoint_eq, hBsa.adjoint_eq]
  rw [hnorm_sym]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min 1 (δ / 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos hδ)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_half : ε ≤ δ / 2 := min_le_right _ _
  set r : ℝ := 1 + ε
  have hr_pos : 0 < r := by positivity
  set R : H →L[ℂ] H := r • (1 : H →L[ℂ] H) - A
  have hR_sa : IsSelfAdjoint R := by
    dsimp only [R]
    rw [← Complex.coe_smul]
    exact (isSelfAdjoint_real_smul_one' r).sub hAsa
  have hε_le_R : ε • (1 : H →L[ℂ] H) ≤ R := by
    refine sub_nonneg.mp ?_
    have hA1 : A ≤ 1 := (le_add_of_nonneg_right hB).trans hAB
    have hsub : R - ε • (1 : H →L[ℂ] H) = 1 - A := by
      dsimp only [R, r]
      rw [add_smul, one_smul]
      abel
    rw [hsub]
    exact sub_nonneg.mpr hA1
  have hBR : B ≤ R := by
    refine sub_nonneg.mp ?_
    have hdiff : R - B = (1 - (A + B)) + ε • (1 : H →L[ℂ] H) := by
      dsimp only [R, r]
      rw [add_smul, one_smul]
      abel
    rw [hdiff]
    exact add_nonneg (sub_nonneg.mpr hAB) (smul_nonneg hε_pos.le zero_le_one)
  have hR_sp : IsStrictlyPositive R := isStrictlyPositive_of_smul_one_le hR_sa hε_pos hε_le_R
  set S : H →L[ℂ] H := CFC.sqrt R
  set Sinv : H →L[ℂ] H := invSqrt R
  set K : H →L[ℂ] H := Sinv ∘L B ∘L Sinv
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg R).isSelfAdjoint
  have hK_nn : 0 ≤ K := by
    have hk := conj_le_conj_of_le hB Sinv
    rwa [adjoint_invSqrt, zero_comp, comp_zero] at hk
  have hK_le : K ≤ 1 := by
    have hk := conj_le_conj_of_le hBR Sinv
    rwa [adjoint_invSqrt, ← comp_assoc, invSqrt_comp_self_comp_invSqrt hR_sp] at hk
  have hsqrtK_norm : ‖CFC.sqrt K‖ ≤ 1 := by
    simpa using opNorm_cfcSqrt_le (S := K) (b := 1) (by simpa only [one_smul] using hK_le)
  have hB_eq : B = S ∘L K ∘L S := by
    dsimp only [K]
    calc B = 1 ∘L B ∘L 1 := by simp only [one_def, id_comp, comp_id]
      _ = (S ∘L Sinv) ∘L B ∘L (Sinv ∘L S) := by
            rw [cfcSqrt_comp_invSqrt hR_sp, invSqrt_comp_cfcSqrt hR_sp]
      _ = S ∘L (Sinv ∘L B ∘L Sinv) ∘L S := by simp only [comp_assoc]
  have hRA : Commute R A := by
    rw [Commute, SemiconjBy]
    ext x
    simp [R]
  have hSA_comm : Commute S A := by
    have hS_cfc : S = cfc Real.sqrt R := by
      rw [show S = CFC.sqrt R from rfl, CFC.sqrt_eq_real_sqrt R hR_sp.nonneg,
        cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    rw [hS_cfc]
    exact hRA.cfc_real Real.sqrt
  have hSA : S ∘L A = A ∘L S := by simpa only [mul_def] using hSA_comm.eq
  have hSAS : S ∘L A ∘L S = A ∘L R := by
    calc S ∘L A ∘L S = (S ∘L A) ∘L S := by rw [comp_assoc]
      _ = (A ∘L S) ∘L S := by rw [hSA]
      _ = A ∘L (S ∘L S) := by rw [comp_assoc]
      _ = A ∘L R := by rw [cfcSqrt_comp_cfcSqrt hR_sp.nonneg]
  have hAR_le : A ∘L R ≤ (((r ^ 2 / 4 : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
    have hdiff : (((r ^ 2 / 4 : ℝ) : ℂ)) • (1 : H →L[ℂ] H) - A ∘L R =
        (A - (((r / 2 : ℝ) : ℂ)) • (1 : H →L[ℂ] H)) ^ 2 := by
      ext x
      simp only [R, Complex.coe_smul, sq, mul_def, comp_apply, sub_apply, smul_apply,
        one_apply_eq_self, map_sub, map_smul_of_tower, smul_smul]
      have hnum : r * r / 4 = r / 2 * (r / 2) := by ring
      have hlin : r • A x = (r / 2) • A x + (r / 2) • A x := by
        rw [← add_smul]
        ring_nf
      rw [hnum, hlin]
      abel
    exact sub_nonneg.mp (by
      rw [hdiff]
      exact isSelfAdjoint_sq_nonneg (hAsa.sub (isSelfAdjoint_real_smul_one' (r / 2))))
  have hBA_le : ‖B ∘L A‖ ≤ r ^ 2 / 4 := by
    refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
    set u : H := S (A y)
    set w : H := K u
    have hBAy : (B ∘L A) y = S w := by
      dsimp only [w, u]
      rw [hB_eq]
      simp only [comp_apply]
    have hSw : ‖(B ∘L A) y‖ ^ 2 = RCLike.re ⟪w, R w⟫_ℂ := by
      rw [hBAy, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h1 : ⟪S w, S w⟫_ℂ = ⟪w, R w⟫_ℂ := by
        calc ⟪S w, S w⟫_ℂ
            = ⟪w, (S†) (S w)⟫_ℂ := (adjoint_inner_right S w (S w)).symm
          _ = ⟪w, (S ∘L S) w⟫_ℂ := by rw [hSsa.adjoint_eq, comp_apply]
          _ = ⟪w, R w⟫_ℂ := by rw [cfcSqrt_comp_cfcSqrt hR_sp.nonneg]
      rw [h1]
    have hRw : RCLike.re ⟪w, R w⟫_ℂ = r * ‖w‖ ^ 2 - RCLike.re ⟪w, A w⟫_ℂ := by
      dsimp only [R]
      rw [sub_apply, inner_sub_right, smul_apply, one_apply_eq_self,
        RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, map_sub,
        RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hw_le : ‖w‖ ≤ ‖CFC.sqrt K u‖ := by
      calc ‖w‖ = ‖CFC.sqrt K (CFC.sqrt K u)‖ := by
            rw [← comp_apply, cfcSqrt_comp_cfcSqrt hK_nn]
        _ ≤ ‖CFC.sqrt K‖ * ‖CFC.sqrt K u‖ := (CFC.sqrt K).le_opNorm _
        _ ≤ 1 * ‖CFC.sqrt K u‖ := mul_le_mul_of_nonneg_right hsqrtK_norm (norm_nonneg _)
        _ = ‖CFC.sqrt K u‖ := one_mul _
    have hw_sq_le : ‖w‖ ^ 2 ≤ RCLike.re ⟪u, w⟫_ℂ := by
      calc ‖w‖ ^ 2 ≤ ‖CFC.sqrt K u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
        _ = RCLike.re ⟪CFC.sqrt K u, CFC.sqrt K u⟫_ℂ :=
            InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = RCLike.re ⟪u, K u⟫_ℂ := by rw [← inner_apply_eq_inner_cfcSqrt hK_nn]
        _ = RCLike.re ⟪u, w⟫_ℂ := rfl
    set t : ℝ := RCLike.re ⟪u, w⟫_ℂ
    set a : ℝ := RCLike.re ⟪w, A w⟫_ℂ
    set c : ℝ := RCLike.re ⟪y, (A ∘L R) y⟫_ℂ
    have ha_nn : 0 ≤ a := (nonneg_iff_isPositive.mp hA).re_inner_nonneg_right w
    have ht_eq : t = RCLike.re ⟪CFC.sqrt A (S y), CFC.sqrt A w⟫_ℂ := by
      dsimp only [t, u]
      conv_lhs => rw [← comp_apply S A y, hSA, comp_apply A S y, ← cfcSqrt_comp_cfcSqrt hA]
      rw [comp_apply, ← (CFC.sqrt_nonneg A).isSelfAdjoint.adjoint_eq, adjoint_inner_left,
        (CFC.sqrt_nonneg A).isSelfAdjoint.adjoint_eq]
    have hc_eq : ‖CFC.sqrt A (S y)‖ ^ 2 = c := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← inner_apply_eq_inner_cfcSqrt hA,
        ← comp_apply A S y, ← hSsa.adjoint_eq, adjoint_inner_left, hSsa.adjoint_eq,
        ← comp_apply S (A ∘L S) y, hSAS]
    have ha_eq : ‖CFC.sqrt A w‖ ^ 2 = a := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← inner_apply_eq_inner_cfcSqrt hA]
    have ht_sq_le : t ^ 2 ≤ c * a := by
      have hcs : |t| ≤ ‖CFC.sqrt A (S y)‖ * ‖CFC.sqrt A w‖ := by
        rw [ht_eq]
        exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hcs2 := pow_le_pow_left₀ (abs_nonneg t) hcs 2
      rwa [sq_abs, mul_pow, hc_eq, ha_eq] at hcs2
    have hc_nn : 0 ≤ c := by
      rw [← hc_eq]
      exact sq_nonneg _
    have hc_le : c ≤ (r ^ 2 / 4) * ‖y‖ ^ 2 := by
      have hcy := re_inner_right_le_of_le hAR_le y
      rw [smul_apply, one_apply_eq_self, inner_smul_right] at hcy
      have hrhs : RCLike.re ((((r ^ 2 / 4 : ℝ) : ℂ)) * ⟪y, y⟫_ℂ) = (r ^ 2 / 4) * ‖y‖ ^ 2 := by
        rw [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          ← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
        ring
      exact hcy.trans_eq hrhs
    have hsq_bound : ‖(B ∘L A) y‖ ^ 2 ≤ (r ^ 2 / 4 * ‖y‖) ^ 2 := by
      rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
      · have ht_sq0 : t ^ 2 ≤ 0 := by
          calc t ^ 2 ≤ c * a := ht_sq_le
            _ = 0 := by rw [← hc0, zero_mul]
        have ht0 : t = 0 := sq_eq_zero_iff.mp (le_antisymm ht_sq0 (sq_nonneg t))
        have hw_sq0 : ‖w‖ ^ 2 ≤ 0 := by
          calc ‖w‖ ^ 2 ≤ t := hw_sq_le
            _ = 0 := ht0
        have hw0 : ‖w‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hw_sq0 (sq_nonneg ‖w‖))
        have hzero : ‖(B ∘L A) y‖ ^ 2 ≤ 0 := by
          rw [hSw, hRw, hw0]
          linarith [ha_nn]
        exact hzero.trans (sq_nonneg _)
      · have h4c : 4 * c * (r * t - a) ≤ r ^ 2 * c ^ 2 := by
          have hsq_rc : 0 ≤ (r * c - 2 * t) ^ 2 := sq_nonneg _
          have hmul4 : 4 * (c * a) ≥ 4 * t ^ 2 := mul_le_mul_of_nonneg_left ht_sq_le zero_le_four
          linarith [show (r * c - 2 * t) ^ 2 = r ^ 2 * c ^ 2 - 4 * r * c * t + 4 * t ^ 2 by ring,
            show 4 * c * (r * t - a) = 4 * r * c * t - 4 * (c * a) by ring]
        have hrt_le : r * t - a ≤ (r ^ 2 / 4) * c := by
          have h1 : (4 * c) * (r * t - a) ≤ (4 * c) * ((r ^ 2 / 4) * c) := by
            calc (4 * c) * (r * t - a) ≤ r ^ 2 * c ^ 2 := h4c
              _ = (4 * c) * ((r ^ 2 / 4) * c) := by ring
          exact le_of_mul_le_mul_left h1 (by positivity)
        have hnorm_le_rt : ‖(B ∘L A) y‖ ^ 2 ≤ r * t - a := by
          rw [hSw, hRw]
          exact sub_le_sub_right (mul_le_mul_of_nonneg_left hw_sq_le hr_pos.le) a
        calc ‖(B ∘L A) y‖ ^ 2 ≤ r * t - a := hnorm_le_rt
          _ ≤ (r ^ 2 / 4) * c := hrt_le
          _ ≤ (r ^ 2 / 4) * ((r ^ 2 / 4) * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hc_le (by positivity)
          _ = (r ^ 2 / 4 * ‖y‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound
  have hr2 : r ^ 2 / 4 ≤ 1 / 4 + δ := by
    have hr_eq : r ^ 2 / 4 = 1 / 4 + (2 * ε + ε ^ 2) / 4 := by
      dsimp only [r]
      ring
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    linarith
  exact hBA_le.trans hr2

/-- **Bhatia–Kittaneh inequality** (`\cite[(1.9)]{9}`): for positive bounded operators
`A, B : H →L[ℂ] H` (`0 ≤ A` and `0 ≤ B`), `‖A ∘L B‖ ≤ (1 / 4) * ‖A + B‖ ^ 2`. -/
theorem bhatia_kittaneh_opNorm_comp_le {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖A ∘L B‖ ≤ (1 / 4 : ℝ) * ‖A + B‖ ^ 2 := by
  rcases eq_or_lt_of_le (norm_nonneg (A + B)) with h0 | hpos
  · have hAB0 : A + B = 0 := norm_eq_zero.mp h0.symm
    have hA0 : A = 0 := le_antisymm (hAB0 ▸ le_add_of_nonneg_right hB) hA
    rw [hA0]
    simp
  · set M : ℝ := ‖A + B‖
    set A₀ : H →L[ℂ] H := M⁻¹ • A
    set B₀ : H →L[ℂ] H := M⁻¹ • B
    have hA₀ : 0 ≤ A₀ := smul_nonneg (inv_nonneg.mpr hpos.le) hA
    have hB₀ : 0 ≤ B₀ := smul_nonneg (inv_nonneg.mpr hpos.le) hB
    have hAB₀ : A₀ + B₀ ≤ 1 := by
      have hsum : A₀ + B₀ = M⁻¹ • (A + B) := by simp [A₀, B₀, smul_add]
      have hnorm1 : ‖A₀ + B₀‖ ≤ 1 := by
        rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      simpa only [one_smul] using
        (opNorm_le_iff_le_smul_one_of_nonneg (add_nonneg hA₀ hB₀) zero_le_one).mp hnorm1
    have hcomp := bhatia_kittaneh_of_add_le_one hA₀ hB₀ hAB₀
    have hcomp_eq : A₀ ∘L B₀ = (M⁻¹ ^ 2) • (A ∘L B) := by
      ext x
      simp [A₀, B₀, comp_apply, smul_smul, sq]
    rw [hcomp_eq, norm_smul, Real.norm_of_nonneg (sq_nonneg M⁻¹)] at hcomp
    have hmul := mul_le_mul_of_nonneg_left hcomp (sq_nonneg M)
    have hM2 : M ^ 2 * M⁻¹ ^ 2 = 1 := by field_simp
    nlinarith [hM2]

/-- **Remark , first chain (valid inequalities)**:
for `0 < m < M` with `ℜ A` invertible and `C_{M,m}(A)` accretive,
`4 • (|A| (ℜ A)⁻² |A|) ≤ 4 * ‖|A| (ℜ A)⁻² |A|‖ • 1 ≤ ((M + m) / √(M * m)) ^ 2 • 1`
and `‖|A| (ℜ A)⁻¹ + (ℜ A)⁻¹ |A|‖ ^ 2 ≤ ((M + m) / √(M * m)) ^ 2`. -/
theorem remark_ned_bhakit_chain_one {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huR : IsUnit (ℜ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m A)) :
    (4 : ℝ) • (A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus) ≤
        ((4 * ‖A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus‖ :
          ℝ) : ℂ) • (1 : H →L[ℂ] H) ∧
      4 * ‖A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus‖ ≤
        ((M + m) / √(M * m)) ^ 2 ∧
      ‖A.modulus ∘L Ring.inverse (ℜ A : H →L[ℂ] H) +
          Ring.inverse (ℜ A : H →L[ℂ] H) ∘L A.modulus‖ ^ 2 ≤
        ((M + m) / √(M * m)) ^ 2 := by
  have hM : 0 < M := hm.trans hmM
  set Rinv : H →L[ℂ] H := Ring.inverse (ℜ A : H →L[ℂ] H)
  have hRinv_eq : Rinv = ↑huR.unit⁻¹ := Ring.inverse_unit huR.unit
  have hRinv_sa : IsSelfAdjoint Rinv := (ℜ A).2.ringInverse
  set X : H →L[ℂ] H := A.modulus ∘L Rinv
  set P : H →L[ℂ] H := A.modulus ∘L (Rinv ^ 2 : H →L[ℂ] H) ∘L A.modulus
  have hP_eq : P = X ∘L X† := by
    dsimp only [P, X]
    rw [adjoint_comp, A.adjoint_modulus, hRinv_sa.adjoint_eq, sq, mul_def, comp_assoc, comp_assoc]
  have hP_nn : 0 ≤ P := by
    rw [hP_eq]
    exact nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint X)
  have h1 : (4 : ℝ) • P ≤ ((4 * ‖P‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Complex.coe_smul, ← smul_smul]
    refine smul_le_smul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Complex.coe_smul]
    exact le_opNorm_smul_one_of_nonneg hP_nn
  have hR_nn : 0 ≤ (ℜ A : H →L[ℂ] H) :=
    (isAccretive_iff_realPart_nonneg _).mp
      (isAccretive_of_isAccretive_accretiveTransform hm.le hmM hC)
  have hsq_le := modulus_sq_le_kantorovich_realPart_sq hm hM hC
  have hα_pos : 0 < ((M + m) / (2 * √(M * m))) ^ 2 := by positivity
  have huR2 : IsUnit ((ℜ A : H →L[ℂ] H) ^ 2) := huR.pow 2
  have hlem := (le_smul_iff_norm_sqrt_comp_inv_sqrt_le
    (isSelfAdjoint_sq_nonneg A.isSelfAdjoint_modulus)
    (isSelfAdjoint_sq_nonneg (ℜ A).2) huR2 hα_pos).mp hsq_le
  have hs1 : CFC.sqrt (A.modulus ^ 2) = A.modulus := CFC.sqrt_sq A.modulus A.modulus_nonneg
  have hs2 : CFC.sqrt ((ℜ A : H →L[ℂ] H) ^ 2) = (ℜ A : H →L[ℂ] H) := CFC.sqrt_sq _ hR_nn
  have hinv_eq : (↑((CFC.isUnit_sqrt_iff _ (isSelfAdjoint_sq_nonneg (ℜ A).2)).mpr huR2).unit⁻¹ :
      H →L[ℂ] H) = Rinv := by
    have hu_eq : ((CFC.isUnit_sqrt_iff _ (isSelfAdjoint_sq_nonneg (ℜ A).2)).mpr huR2).unit =
        huR.unit := Units.ext hs2
    rw [hu_eq, hRinv_eq]
  rw [hs1, hinv_eq, Real.sqrt_sq (by positivity)] at hlem
  have hP_norm : ‖P‖ = ‖X‖ ^ 2 := by
    rw [hP_eq, ← mul_def, ← star_eq_adjoint, CStarRing.norm_self_mul_star, sq]
  have h2 : 4 * ‖P‖ ≤ ((M + m) / √(M * m)) ^ 2 := by
    rw [hP_norm]
    have hX_sq : ‖X‖ ^ 2 ≤ ((M + m) / (2 * √(M * m))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlem 2
    nlinarith [show 4 * ((M + m) / (2 * √(M * m))) ^ 2 = ((M + m) / √(M * m)) ^ 2 by ring]
  set S : H →L[ℂ] H := A.modulus ∘L Rinv + Rinv ∘L A.modulus
  have hadj : (A.modulus ∘L Rinv)† = Rinv ∘L A.modulus := by
    rw [adjoint_comp, A.adjoint_modulus, hRinv_sa.adjoint_eq]
  have hS_norm : ‖S‖ ≤ (M + m) / √(M * m) := by
    calc ‖S‖ ≤ ‖A.modulus ∘L Rinv‖ + ‖Rinv ∘L A.modulus‖ := norm_add_le _ _
      _ = 2 * ‖X‖ := by
            rw [← hadj, adjoint.norm_map]
            ring
      _ ≤ 2 * ((M + m) / (2 * √(M * m))) := by linarith
      _ = (M + m) / √(M * m) := by ring
  exact ⟨h1, h2, pow_le_pow_left₀ (norm_nonneg S) hS_norm 2⟩

/-- **Remark , second chain (valid inequalities)**:
for `0 < m < M` with `A` and `ℜ A` invertible and `C_{M,m}(A)` accretive,
`(ℜ A)⁻² ≤ ‖|A| (ℜ A)⁻² |A|‖ • |A|⁻² ≤ ((M + m) / (2 * √(M * m))) ^ 2 • |A|⁻²` and
`‖(|A| (ℜ A)⁻¹ + (ℜ A)⁻¹ |A|) / 2‖ ^ 2 • |A|⁻² ≤ ((M + m) / (2 * √(M * m))) ^ 2 • |A|⁻²`. -/
theorem remark_ned_bhakit_chain_two {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huA : IsUnit A) (huR : IsUnit (ℜ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m A)) :
    (Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 ≤
        (‖A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus‖ : ℂ) •
          (Ring.inverse A.modulus) ^ 2 ∧
      (‖A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus‖ : ℂ) •
          (Ring.inverse A.modulus) ^ 2 ≤
        ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • (Ring.inverse A.modulus) ^ 2 ∧
      (((‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) •
          (A.modulus ∘L Ring.inverse (ℜ A : H →L[ℂ] H) +
            Ring.inverse (ℜ A : H →L[ℂ] H) ∘L A.modulus)‖ ^ 2 : ℝ)) : ℂ) •
          (Ring.inverse A.modulus) ^ 2 ≤
        ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • (Ring.inverse A.modulus) ^ 2 := by
  obtain ⟨h4P, hP_le, hS_le⟩ := remark_ned_bhakit_chain_one hm hmM huR hC
  set Rinv : H →L[ℂ] H := Ring.inverse (ℜ A : H →L[ℂ] H)
  set P : H →L[ℂ] H := A.modulus ∘L (Rinv ^ 2 : H →L[ℂ] H) ∘L A.modulus
  have hP_le1 : P ≤ (‖P‖ : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Complex.coe_smul] at h4P ⊢
    have hsmul := smul_le_smul_of_nonneg_left h4P (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_smul,
      smul_smul, inv_mul_cancel_left₀ (by norm_num : (4 : ℝ) ≠ 0)] at hsmul
  have huM : IsUnit A.modulus := isUnit_modulus_of_isUnit huA
  set Minv : H →L[ℂ] H := Ring.inverse A.modulus
  have hMinv_sa : IsSelfAdjoint Minv := A.isSelfAdjoint_modulus.ringInverse
  have hMinv_sq_nn : 0 ≤ Minv ^ 2 := isSelfAdjoint_sq_nonneg hMinv_sa
  have h1 : Rinv ^ 2 ≤ (‖P‖ : ℂ) • Minv ^ 2 := by
    have hc := conj_le_conj_of_le hP_le1 Minv
    rw [hMinv_sa.adjoint_eq] at hc
    have hlhs : Minv ∘L P ∘L Minv = Rinv ^ 2 := by
      have hL : Minv ∘L A.modulus = 1 := Ring.inverse_mul_cancel A.modulus huM
      have hR : A.modulus ∘L Minv = 1 := Ring.mul_inverse_cancel A.modulus huM
      dsimp only [P]
      calc Minv ∘L (A.modulus ∘L (Rinv ^ 2 : H →L[ℂ] H) ∘L A.modulus) ∘L Minv
          = (Minv ∘L A.modulus) ∘L (Rinv ^ 2 : H →L[ℂ] H) ∘L (A.modulus ∘L Minv) := by
              simp only [comp_assoc]
        _ = Rinv ^ 2 := by
              rw [hL, hR]
              simp only [one_def, id_comp, comp_id]
    have hrhs : Minv ∘L ((‖P‖ : ℂ) • (1 : H →L[ℂ] H)) ∘L Minv = (‖P‖ : ℂ) • Minv ^ 2 := by
      ext x
      simp only [comp_apply, smul_apply, one_apply_eq_self, map_smul, sq, mul_def]
    rwa [hlhs, hrhs] at hc
  have hP_coeff : ‖P‖ ≤ ((M + m) / (2 * √(M * m))) ^ 2 := by
    have heq : ((M + m) / √(M * m)) ^ 2 = 4 * ((M + m) / (2 * √(M * m))) ^ 2 := by ring
    linarith
  have h2 : (‖P‖ : ℂ) • Minv ^ 2 ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • Minv ^ 2 := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact smul_le_smul_of_nonneg_right hP_coeff hMinv_sq_nn
  have hS_coeff : ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) •
      (A.modulus ∘L Rinv + Rinv ∘L A.modulus)‖ ^ 2 ≤ ((M + m) / (2 * √(M * m))) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow]
    have heq : ((M + m) / √(M * m)) ^ 2 = 4 * ((M + m) / (2 * √(M * m))) ^ 2 := by ring
    nlinarith
  have h3 : (((‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (A.modulus ∘L Rinv + Rinv ∘L A.modulus)‖ ^ 2 : ℝ)) : ℂ) • Minv ^ 2 ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • Minv ^ 2 := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact smul_le_smul_of_nonneg_right hS_coeff hMinv_sq_nn
  exact ⟨h1, h2, h3⟩

/-- **Remark , third chain (valid inequalities)**:
for `0 < m < M` with `A` and `ℜ A` invertible and `C_{M,m}(A)` accretive,
`‖|A| (ℜ A)⁻² |A|‖⁻¹ • |A| ^ 2 ≤ (ℜ A) ^ 2` and both
`(2 * √(M * m) / (M + m)) ^ 2 • |A| ^ 2 ≤ ‖|A| (ℜ A)⁻² |A|‖⁻¹ • |A| ^ 2` and
`(2 * √(M * m) / (M + m)) ^ 2 • |A| ^ 2 ≤ ‖(|A| (ℜ A)⁻¹ + (ℜ A)⁻¹ |A|) / 2‖⁻² • |A| ^ 2`. -/
theorem remark_ned_bhakit_chain_three {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (huA : IsUnit A) (huR : IsUnit (ℜ A : H →L[ℂ] H))
    (hC : IsAccretive (accretiveTransform M m A)) :
    (‖A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus‖⁻¹ : ℂ) •
        A.modulus ^ 2 ≤ (ℜ A : H →L[ℂ] H) ^ 2 ∧
      ((((2 * √(M * m) / (M + m)) ^ 2 : ℝ) : ℂ)) • A.modulus ^ 2 ≤
        (‖A.modulus ∘L ((Ring.inverse (ℜ A : H →L[ℂ] H)) ^ 2 : H →L[ℂ] H) ∘L A.modulus‖⁻¹ : ℂ) •
          A.modulus ^ 2 ∧
      ((((2 * √(M * m) / (M + m)) ^ 2 : ℝ) : ℂ)) • A.modulus ^ 2 ≤
        ((‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) •
            (A.modulus ∘L Ring.inverse (ℜ A : H →L[ℂ] H) +
              Ring.inverse (ℜ A : H →L[ℂ] H) ∘L A.modulus)‖ ^ 2)⁻¹ : ℂ) • A.modulus ^ 2 := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hchain1, hP_4le, _⟩ := remark_ned_bhakit_chain_one hm hmM huR hC
    obtain ⟨hRinv_le, _, _⟩ := remark_ned_bhakit_chain_two hm hmM huA huR hC
    set R : H →L[ℂ] H := (ℜ A : H →L[ℂ] H)
    set Rinv : H →L[ℂ] H := Ring.inverse (ℜ A : H →L[ℂ] H)
    set P : H →L[ℂ] H := A.modulus ∘L (Rinv ^ 2 : H →L[ℂ] H) ∘L A.modulus
    have hRinv_sa : IsSelfAdjoint Rinv := (ℜ A).2.ringInverse
    have huM : IsUnit A.modulus := isUnit_modulus_of_isUnit huA
    have huRinv : IsUnit Rinv := huR.ringInverse
    have hP_unit : IsUnit P := huM.mul ((huRinv.pow 2).mul huM)
    have hP_pos : 0 < ‖P‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      rw [h0] at hP_unit
      obtain ⟨u, hu⟩ := hP_unit
      have h10 : (1 : H →L[ℂ] H) = 0 := by
        calc (1 : H →L[ℂ] H) = (u : H →L[ℂ] H) * ↑u⁻¹ := u.mul_inv.symm
          _ = 0 * ↑u⁻¹ := by rw [hu]
          _ = 0 := zero_mul _
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact hx (by simpa using DFunLike.congr_fun h10 x)
    have hinv1 := smul_inv_le_of_le_smul hP_pos
      (isSelfAdjoint_sq_nonneg hRinv_sa) (huRinv.pow 2)
      (huM.ringInverse.pow 2) hRinv_le
    have hinv_Rinv2 : Ring.inverse (Rinv ^ 2) = R ^ 2 := by
      have hsq : Ring.inverse R ^ 2 = Ring.inverse (R ^ 2) := by
        rw [← huR.unit_spec, ← Units.val_pow_eq_pow_val, Ring.inverse_unit, Ring.inverse_unit,
          ← inv_pow, Units.val_pow_eq_pow_val]
      rw [show Rinv ^ 2 = Ring.inverse R ^ 2 from rfl, hsq, Ring.inverse_inverse (huR.pow 2)]
    have hinv_Minv2 : Ring.inverse ((Ring.inverse A.modulus) ^ 2) = A.modulus ^ 2 := by
      have hsq : Ring.inverse A.modulus ^ 2 = Ring.inverse (A.modulus ^ 2) := by
        rw [← huM.unit_spec, ← Units.val_pow_eq_pow_val, Ring.inverse_unit, Ring.inverse_unit,
          ← inv_pow, Units.val_pow_eq_pow_val]
      rw [hsq, Ring.inverse_inverse (huM.pow 2)]
    rw [hinv_Rinv2, hinv_Minv2] at hinv1
    have hM : 0 < M := hm.trans hmM
    have hP_le : ‖P‖ ≤ ((M + m) / (2 * √(M * m))) ^ 2 := by
      have heq : ((M + m) / √(M * m)) ^ 2 = 4 * ((M + m) / (2 * √(M * m))) ^ 2 := by ring
      linarith
    have hcoeff1 : (2 * √(M * m) / (M + m)) ^ 2 ≤ ‖P‖⁻¹ := by
      have hinv := inv_anti₀ hP_pos hP_le
      rwa [← inv_pow, inv_div] at hinv
    set S : H →L[ℂ] H := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (A.modulus ∘L Rinv + Rinv ∘L A.modulus)
    have hS_ne : S ≠ 0 := by
      have hne := anticommutator_ne_zero_of_nonneg_of_isUnit A.modulus_nonneg huM huRinv
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) hne
    have hS_pos : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS_ne)
    have hS_le : ‖S‖ ^ 2 ≤ ((M + m) / (2 * √(M * m))) ^ 2 := by
      have hS_norm : ‖A.modulus ∘L Rinv + Rinv ∘L A.modulus‖ ^ 2 ≤ ((M + m) / √(M * m)) ^ 2 :=
        (remark_ned_bhakit_chain_one hm hmM huR hC).2.2
      dsimp only [S]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow]
      have heq : ((M + m) / √(M * m)) ^ 2 = 4 * ((M + m) / (2 * √(M * m))) ^ 2 := by ring
      nlinarith
    have hcoeff2 : (2 * √(M * m) / (M + m)) ^ 2 ≤ (‖S‖ ^ 2)⁻¹ := by
      have hinv := inv_anti₀ hS_pos hS_le
      rwa [← inv_pow, inv_div] at hinv
    have hM2_nn : 0 ≤ A.modulus ^ 2 := isSelfAdjoint_sq_nonneg A.isSelfAdjoint_modulus
    refine ⟨hinv1, ?_, ?_⟩
    · rw [← Complex.ofReal_inv, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_right hcoeff1 hM2_nn
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_right hcoeff2 hM2_nn
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hsub : ∀ X Y : H →L[ℂ] H, X ≤ Y := fun X Y ↦ by
      rw [show X = Y from ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _]
    exact ⟨hsub _ _, hsub _ _, hsub _ _⟩

end BhatiaKittanehAndRemark

section Lemma2_2_Theorem2_5_And_Cor2_3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.2**: for `0 < m < M` and a unital positive linear map
`Φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)`, if `C_{M,m}(|A|)` is accretive, then
`CFC.sqrt (Φ (|A|^2)) ≤ ((M + m) / (2 * √(M * m))) • Φ |A|`. -/
theorem sqrt_unitalPositiveMap_modulus_sq_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {Φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)}
    (hΦ_pos : ∀ X : H →L[ℂ] H, 0 ≤ X → 0 ≤ Φ X)
    (hΦ_one : Φ 1 = 1)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A.modulus)) :
    CFC.sqrt (Φ (A.modulus ^ 2)) ≤
      (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • Φ A.modulus := by
  have hM : 0 < M := hm.trans hmM
  have hsa : IsSelfAdjoint (accretiveTransform M m A.modulus) :=
    ((accretiveTransform_eq_adjoint_iff hmM A.modulus).mpr A.isSelfAdjoint_modulus).symm
  have hacc : 0 ≤ accretiveTransform M m A.modulus := by
    have h := (isAccretive_iff_realPart_nonneg _).mp hC
    rwa [hsa.coe_realPart] at h
  have hquad : A.modulus ^ 2 + ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((M + m : ℝ) : ℂ) • A.modulus := by
    have hexp : accretiveTransform M m A.modulus =
        ((M + m : ℝ) : ℂ) • A.modulus -
          (A.modulus ^ 2 + ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
      rw [accretiveTransform_eq_sub_add, A.adjoint_modulus, sq, mul_def, A.modulus_comp_modulus,
        Complex.ofReal_add, add_smul]
      abel
    rw [hexp] at hacc
    exact sub_nonneg.mp hacc
  have hΦ_mono : Φ (A.modulus ^ 2) + ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((M + m : ℝ) : ℂ) • Φ A.modulus := by
    have h1 := hΦ_pos _ (sub_nonneg.mpr hquad)
    rw [map_sub, map_add, map_smul, map_smul, hΦ_one, sub_nonneg] at h1
    exact h1
  have hΦA_nn : 0 ≤ Φ A.modulus := hΦ_pos A.modulus A.modulus_nonneg
  have hΦA_sa : IsSelfAdjoint (Φ A.modulus) := (nonneg_iff_isPositive.mp hΦA_nn).isSelfAdjoint
  have hsq_bound : Φ (A.modulus ^ 2) ≤
      ((((M + m) / (2 * √(M * m))) : ℝ) • Φ A.modulus) ^ 2 := by
    have hcomp := smul_sub_smul_one_le_kantorovich_sq' hm hM hΦA_sa
    have hsub : Φ (A.modulus ^ 2) ≤
        ((M + m : ℝ) : ℂ) • Φ A.modulus - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
      le_sub_iff_add_le.mpr hΦ_mono
    have hrhs : ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • (Φ A.modulus) ^ 2 =
        ((((M + m) / (2 * √(M * m))) : ℝ) • Φ A.modulus) ^ 2 := by
      ext x
      simp only [sq, mul_def, comp_apply, smul_apply]
      rw [← Complex.coe_smul ((M + m) / (2 * √(M * m))) (Φ A.modulus x),
        (Φ A.modulus).map_smul,
        ← Complex.coe_smul ((M + m) / (2 * √(M * m)))
          ((((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • (Φ A.modulus) ((Φ A.modulus) x)),
        smul_smul, Complex.ofReal_mul]
    exact hsub.trans (hrhs ▸ hcomp)
  have hsqrt := CFC.sqrt_le_sqrt _ _ hsq_bound
  have hα_nn : 0 ≤ (M + m) / (2 * √(M * m)) := by positivity
  rw [CFC.sqrt_sq _ (smul_nonneg hα_nn hΦA_nn), ← Complex.coe_smul] at hsqrt
  exact hsqrt

/-- **Theorem 2.5(i)**: for `0 < m < M`, if `C_{M,m}(|A|)` is accretive, then
`ℜ A ≤ ((M + m) / (2 * √(M * m))) • |A|`. -/
theorem realPart_le_kantorovich_modulus {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A.modulus)) :
    (ℜ A : H →L[ℂ] H) ≤ (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • A.modulus := by
  have hM : 0 < M := hm.trans hmM
  have hsaC : IsSelfAdjoint (accretiveTransform M m A.modulus) :=
    ((accretiveTransform_eq_adjoint_iff hmM A.modulus).mpr A.isSelfAdjoint_modulus).symm
  have hacc : 0 ≤ accretiveTransform M m A.modulus := by
    have h := (isAccretive_iff_realPart_nonneg _).mp hC
    rwa [hsaC.coe_realPart] at h
  have hquad : A.modulus ^ 2 + ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((M + m : ℝ) : ℂ) • A.modulus := by
    have hexp : accretiveTransform M m A.modulus =
        ((M + m : ℝ) : ℂ) • A.modulus -
          (A.modulus ^ 2 + ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
      rw [accretiveTransform_eq_sub_add, A.adjoint_modulus, sq, mul_def, A.modulus_comp_modulus,
        Complex.ofReal_add, add_smul]
      abel
    rw [hexp] at hacc
    exact sub_nonneg.mp hacc
  set α : ℝ := (M + m) / (2 * √(M * m))
  have hsa : IsSelfAdjoint ((α : ℂ) • A.modulus - (ℜ A : H →L[ℂ] H)) := by
    refine IsSelfAdjoint.sub ?_ (ℜ A).2
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      A.isSelfAdjoint_modulus.star_eq]
  refine sub_nonneg.mp (nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩))
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg,
    smul_apply, inner_smul_left, Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change RCLike.re ⟪(ℜ A : H →L[ℂ] H) x, x⟫_ℂ ≤ α * RCLike.re ⟪A.modulus x, x⟫_ℂ
  have hre_inner : RCLike.re ⟪(ℜ A : H →L[ℂ] H) x, x⟫_ℂ = RCLike.re ⟪A x, x⟫_ℂ := by
    rw [realPart_apply_coe, smul_apply, add_apply, ← Complex.coe_smul (2 : ℝ)⁻¹,
      inner_smul_left, inner_add_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, zero_mul, sub_zero]
    change (2 : ℝ)⁻¹ * (RCLike.re ⟪A x, x⟫_ℂ + RCLike.re ⟪(star A) x, x⟫_ℂ) = RCLike.re ⟪A x, x⟫_ℂ
    rw [star_eq_adjoint, adjoint_inner_left, inner_re_symm (x := x) (y := A x)]
    ring
  rw [hre_inner]
  have hinner_quad := re_inner_right_le_of_le hquad x
  rw [add_apply, inner_add_right, map_add, smul_apply, one_apply_eq_self, inner_smul_right,
    smul_apply, inner_smul_right] at hinner_quad
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hinner_quad
  change RCLike.re ⟪x, (A.modulus ^ 2) x⟫_ℂ + M * m * RCLike.re ⟪x, x⟫_ℂ ≤
    (M + m) * RCLike.re ⟪x, A.modulus x⟫_ℂ at hinner_quad
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hinner_quad
  have hmod_sq : RCLike.re ⟪x, (A.modulus ^ 2) x⟫_ℂ = ‖A x‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]
  rw [hmod_sq] at hinner_quad
  have hmod_symm : RCLike.re ⟪A.modulus x, x⟫_ℂ = RCLike.re ⟪x, A.modulus x⟫_ℂ :=
    inner_re_symm (x := A.modulus x) (y := x)
  rw [hmod_symm]
  have hamgm_scalar : 2 * √(M * m) * (‖A x‖ * ‖x‖) ≤ ‖A x‖ ^ 2 + M * m * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A x‖ - √(M * m) * ‖x‖), Real.sq_sqrt (mul_pos hM hm).le]
  have hcs : RCLike.re ⟪A x, x⟫_ℂ ≤ ‖A x‖ * ‖x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hden_pos : 0 < 2 * √(M * m) := by positivity
  have hmul : 2 * √(M * m) * RCLike.re ⟪A x, x⟫_ℂ ≤
      (M + m) * RCLike.re ⟪x, A.modulus x⟫_ℂ := by
    nlinarith
  dsimp only [α]
  rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
  exact hmul

/-- **Theorem 2.5(ii)**: for `0 < m < M`, if `C_{M,m}(|Complex.I • A†|)` is
accretive, then `ℑ A ≤ ((M + m) / (2 * √(M * m))) • |A†|`. -/
theorem imaginaryPart_le_kantorovich_adjoint_modulus {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m (Complex.I • A†).modulus)) :
    (ℑ A : H →L[ℂ] H) ≤ (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • (A†).modulus := by
  have h := realPart_le_kantorovich_modulus hm hmM hC
  simpa only [modulus_I_smul_adjoint, realPart_I_smul_adjoint] using h

/-- **Theorem 2.5(iii)**: for `0 < m < M`, if `A` is invertible and
`C_{M,m}(|A⁻¹|)` is accretive, then `ℜ(A⁻¹) ≤ ((M + m) / (2 * √(M * m))) • |A⁻¹|`. -/
theorem realPart_inv_le_kantorovich_modulus_inv {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (hu : IsUnit A)
    (hC : IsAccretive (accretiveTransform M m (↑hu.unit⁻¹ : H →L[ℂ] H).modulus)) :
    (ℜ (↑hu.unit⁻¹ : H →L[ℂ] H) : H →L[ℂ] H) ≤
      (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • (↑hu.unit⁻¹ : H →L[ℂ] H).modulus :=
  realPart_le_kantorovich_modulus hm hmM hC

/-- **Corollary 2.3(i)** (repaired): for `0 < m < M`, if `C_{M,m}(|A|)` is accretive, then
`ℜ A - |A| ≤ ((√M - √m)^2 / (2 * √(M * m)) * ‖A‖) • 1`. -/
theorem realPart_sub_modulus_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A.modulus)) :
    (ℜ A : H →L[ℂ] H) - A.modulus ≤
      ((((√M - √m) ^ 2 / (2 * √(M * m)) * ‖A‖ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
  have hM : 0 < M := hm.trans hmM
  have h1 : (ℜ A : H →L[ℂ] H) ≤ ((M + m) / (2 * √(M * m))) • A.modulus :=
    realPart_le_kantorovich_modulus hm hmM hC
  have hcoeff_eq : (M + m) / (2 * √(M * m)) - 1 = (√M - √m) ^ 2 / (2 * √(M * m)) := by
    have hne : 2 * √(M * m) ≠ 0 := by positivity
    field_simp
    rw [Real.sqrt_mul hM.le]
    nlinarith [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
  have hcoeff_nn : 0 ≤ (√M - √m) ^ 2 / (2 * √(M * m)) := by positivity
  have hmod_le : A.modulus ≤ ‖A‖ • (1 : H →L[ℂ] H) := by
    rw [← Complex.coe_smul]
    simpa only [norm_modulus] using le_opNorm_smul_one_of_nonneg A.modulus_nonneg
  calc (ℜ A : H →L[ℂ] H) - A.modulus
      ≤ (((M + m) / (2 * √(M * m)) : ℝ)) • A.modulus - A.modulus := sub_le_sub_right h1 _
    _ = (((M + m) / (2 * √(M * m)) - 1 : ℝ)) • A.modulus := by rw [sub_smul, one_smul]
    _ = (((√M - √m) ^ 2 / (2 * √(M * m)) : ℝ)) • A.modulus := by rw [hcoeff_eq]
    _ ≤ (((√M - √m) ^ 2 / (2 * √(M * m)) : ℝ)) • (‖A‖ • (1 : H →L[ℂ] H)) :=
        smul_le_smul_of_nonneg_left hmod_le hcoeff_nn
    _ = ((((√M - √m) ^ 2 / (2 * √(M * m)) * ‖A‖ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
        rw [smul_smul, Complex.coe_smul]

/-- **Corollary 2.3(ii)** (repaired): for `0 < m < M`, if `C_{M,m}(|Complex.I • A†|)` is
accretive, then `ℑ A - |A†| ≤ ((√M - √m)^2 / (2 * √(M * m)) * ‖A‖) • 1`. -/
theorem imaginaryPart_sub_adjoint_modulus_le {M m : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m (Complex.I • A†).modulus)) :
    (ℑ A : H →L[ℂ] H) - (A†).modulus ≤
      ((((√M - √m) ^ 2 / (2 * √(M * m)) * ‖A‖ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
  have h := realPart_sub_modulus_le hm hmM hC
  have hnorm : ‖Complex.I • A†‖ = ‖A‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, adjoint.norm_map]
  simpa only [modulus_I_smul_adjoint, realPart_I_smul_adjoint, hnorm] using h

end Lemma2_2_Theorem2_5_And_Cor2_3

end Papers.arxiv_2204_07618
