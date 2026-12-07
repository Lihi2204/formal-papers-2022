module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Papers.arxiv_2209_04172.Defs
public import Papers.arxiv_2209_04172.ThetaMatrix

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Jacobian Determinant and Change of Variables for $\Theta$

This module formalizes Section 3.4 (Lemma 3 `lem:otrojacobian` and Proposition 1 `prop:balltoG`),
Appendix B, and the Section 3.4 statement discrepancy of Cuevas, Álvarez-Vizoso, Beltrán,
Santamaría, Tuček, and Peters, *"Constellations on the Sphere with Efficient Encoding-Decoding
for Noncoherent Communications"* (`arXiv:2209.04172v1`), under standard Lean axioms:

1. **Exact Jacobian determinant**: singular-value and block-diagonal derivative calculation yielding
   $|\det D\Theta(\mathbf{A})| = \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-(q+M)}$
   in general, $|\det D\Theta(\mathbf{A})| = \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}
   \mathbf{A})^{-T}$ for $q = T - M$, and
   $|\det D\Theta^{-1}(\mathbf{W})| = \det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}
   \mathbf{W})^{-T}$.
2. **Measure transport and Section 3.4 discrepancy**: additive Haar property of
   `matrixLebesgueMeasure`, Bochner and Lebesgue integral change-of-variables formulas between
   $\mathbb{C}^{(T-M) \times M}$ and $\mathbb{B}_{\mathrm{op}}$ (Proposition 1), and an explicit
   counterexample at $T = 2, M = 1, \mathbf{A} = \mathbf{I}_1$ to the statement of Lemma 3
   writing $\det(\mathbf{I}_M + \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-T}$ instead of
   $\det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T}$.

## Main declarations

* `absDet_fderiv_thetaMatrix_general`, `absDet_fderiv_thetaMatrix`,
  `absDet_fderiv_thetaMatrix_eq_one_sub`, `absDet_fderiv_thetaMatrixInv`.
* `isAddHaarMeasure_matrixLebesgueMeasure`, `integral_thetaMatrix_eq`,
  `integral_thetaMatrix_complex_eq`, `lintegral_thetaMatrix_eq`,
  `erratum_lem_otrojacobian_counterexample`.

## Source correspondence

* Section 3.4:
  `absDet_fderiv_thetaMatrix`, `integral_thetaMatrix_eq`, `integral_thetaMatrix_complex_eq`,
  `lintegral_thetaMatrix_eq`.
* Appendix B: `absDet_fderiv_thetaMatrix_general`,
  `absDet_fderiv_thetaMatrix`.

## Formalization Notes

* Section 3.4, Lemma 3: states the Jacobian of $\Theta$ at
  $\mathbf{A}$ as $\det(\mathbf{I}_M + \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-T}$ with
  $\mathbf{W} = \Theta(\mathbf{A})$, whereas the true Jacobian (proved in Appendix B) is
  $\det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T} =
  \det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{T}$. Formalized in
  `erratum_lem_otrojacobian_counterexample`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Module Filter
open scoped Topology ENNReal NNReal ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_04172

private abbrev BlockIdx (q M : ℕ) : Type :=
  Fin (min q M) ⊕
  {p : Fin (min q M) × Fin (min q M) // p.1 < p.2} ⊕
  {p : Fin (min q M) × Fin (min q M) // p.1 < p.2} ⊕
  ({i : Fin q // min q M ≤ i.1} × Fin (min q M)) ⊕
  (Fin (min q M) × {j : Fin M // min q M ≤ j.1})

private def toBlocks {q M : ℕ} (H : Matrix (Fin q) (Fin M) ℂ) : BlockIdx q M → ℝ × ℝ
  | Sum.inl k =>
      let ik : Fin q := ⟨k.1, lt_of_lt_of_le k.2 (min_le_left q M)⟩
      let jk : Fin M := ⟨k.1, lt_of_lt_of_le k.2 (min_le_right q M)⟩
      ((H ik jk).re, (H ik jk).im)
  | Sum.inr (Sum.inl ⟨(k, l), _⟩) =>
      let ik : Fin q := ⟨k.1, lt_of_lt_of_le k.2 (min_le_left q M)⟩
      let jl : Fin M := ⟨l.1, lt_of_lt_of_le l.2 (min_le_right q M)⟩
      let il : Fin q := ⟨l.1, lt_of_lt_of_le l.2 (min_le_left q M)⟩
      let jk : Fin M := ⟨k.1, lt_of_lt_of_le k.2 (min_le_right q M)⟩
      ((H ik jl).re, (H il jk).re)
  | Sum.inr (Sum.inr (Sum.inl ⟨(k, l), _⟩)) =>
      let ik : Fin q := ⟨k.1, lt_of_lt_of_le k.2 (min_le_left q M)⟩
      let jl : Fin M := ⟨l.1, lt_of_lt_of_le l.2 (min_le_right q M)⟩
      let il : Fin q := ⟨l.1, lt_of_lt_of_le l.2 (min_le_left q M)⟩
      let jk : Fin M := ⟨k.1, lt_of_lt_of_le k.2 (min_le_right q M)⟩
      ((H ik jl).im, (H il jk).im)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) =>
      let jk : Fin M := ⟨k.1, lt_of_lt_of_le k.2 (min_le_right q M)⟩
      ((H i.1 jk).re, (H i.1 jk).im)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j)))) =>
      let ik : Fin q := ⟨k.1, lt_of_lt_of_le k.2 (min_le_left q M)⟩
      ((H ik j.1).re, (H ik j.1).im)

private def ofBlocks {q M : ℕ} (f : BlockIdx q M → ℝ × ℝ) : Matrix (Fin q) (Fin M) ℂ :=
  Matrix.of fun i j =>
    if hi : i.1 < min q M then
      if hj : j.1 < min q M then
        let ki : Fin (min q M) := ⟨i.1, hi⟩
        let lj : Fin (min q M) := ⟨j.1, hj⟩
        if hlt : ki < lj then
          ⟨(f (Sum.inr (Sum.inl ⟨(ki, lj), hlt⟩))).1,
           (f (Sum.inr (Sum.inr (Sum.inl ⟨(ki, lj), hlt⟩)))).1⟩
        else if hgt : lj < ki then
          ⟨(f (Sum.inr (Sum.inl ⟨(lj, ki), hgt⟩))).2,
           (f (Sum.inr (Sum.inr (Sum.inl ⟨(lj, ki), hgt⟩)))).2⟩
        else
          ⟨(f (Sum.inl ki)).1, (f (Sum.inl ki)).2⟩
      else
        let ki : Fin (min q M) := ⟨i.1, hi⟩
        let j' : {j : Fin M // min q M ≤ j.1} := ⟨j, not_lt.1 hj⟩
        ⟨(f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ki, j')))))).1,
         (f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ki, j')))))).2⟩
    else
      if hj : j.1 < min q M then
        let i' : {i : Fin q // min q M ≤ i.1} := ⟨i, not_lt.1 hi⟩
        let lj : Fin (min q M) := ⟨j.1, hj⟩
        ⟨(f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', lj)))))).1,
         (f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', lj)))))).2⟩
      else
        0

private def blockEquiv (q M : ℕ) :
    Matrix (Fin q) (Fin M) ℂ ≃ₗ[ℝ] (BlockIdx q M → ℝ × ℝ) where
  toFun := toBlocks
  invFun := ofBlocks
  left_inv H := by
    ext i j
    simp only [ofBlocks, Matrix.of_apply]
    split_ifs with hi hj hlt hgt
    · simp [toBlocks]
    · simp [toBlocks]
    · have hki : (⟨i.1, hi⟩ : Fin (min q M)) = ⟨j.1, hj⟩ :=
        le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      have hij_nat : i.1 = j.1 := Fin.ext_iff.1 hki
      have hij : (⟨i.1, lt_of_lt_of_le hi (min_le_left q M)⟩ : Fin q) = i := Fin.ext rfl
      have hji : (⟨i.1, lt_of_lt_of_le hi (min_le_right q M)⟩ : Fin M) = j :=
        Fin.ext hij_nat
      simp [toBlocks, hij, hji]
    · simp [toBlocks]
    · simp [toBlocks]
    · exfalso
      omega
  right_inv f := by
    ext β
    · rcases β with k | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨i, hi⟩, k⟩ | ⟨k, ⟨j, hj⟩⟩
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, ↓reduceDIte]
        split_ifs <;> first | rfl | exact absurd ‹_› (lt_irrefl _)
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, l.2, hkl, ↓reduceDIte]
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, l.2, hkl, ↓reduceDIte]
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    · rcases β with k | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨i, hi⟩, k⟩ | ⟨k, ⟨j, hj⟩⟩
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, ↓reduceDIte]
        split_ifs <;> first | rfl | exact absurd ‹_› (lt_irrefl _)
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, l.2, k.2, hkl, ↓reduceDIte]
        split_ifs with h1
        · exact absurd (hkl.trans h1) (lt_irrefl _)
        · rfl
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, l.2, k.2, hkl, ↓reduceDIte]
        split_ifs with h1
        · exact absurd (hkl.trans h1) (lt_irrefl _)
        · rfl
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
      · simp only [toBlocks, ofBlocks, Matrix.of_apply, k.2, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
  map_add' H₁ H₂ := by
    refine funext fun β => ?_
    rcases β with k | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨i, hi⟩, k⟩ | ⟨k, ⟨j, hj⟩⟩ <;>
      exact Prod.ext (by simp [toBlocks]) (by simp [toBlocks])
  map_smul' r H := by
    refine funext fun β => ?_
    rcases β with k | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨i, hi⟩, k⟩ | ⟨k, ⟨j, hj⟩⟩ <;>
      exact Prod.ext (by simp [toBlocks, Complex.real_smul])
        (by simp [toBlocks, Complex.real_smul])

private def blockMap {q M : ℕ} (d : ℕ → ℝ) : BlockIdx q M → (ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  | Sum.inl k =>
      let rk := Real.sqrt (1 + d k ^ 2)
      { toFun := fun p => (p.1 / rk ^ 3, p.2 / rk)
        map_add' := fun p₁ p₂ => by ext <;> simp <;> ring
        map_smul' := fun r p => by ext <;> simp <;> ring }
  | Sum.inr (Sum.inl ⟨(k, l), _⟩) =>
      let rk := Real.sqrt (1 + d k ^ 2)
      let rl := Real.sqrt (1 + d l ^ 2)
      let a := (1 + rk * rl) / (rk * rl * (rk + rl))
      let b := (d k * d l) / (rk * rl * (rk + rl))
      { toFun := fun p => (a * p.1 - b * p.2, -b * p.1 + a * p.2)
        map_add' := fun p₁ p₂ => by ext <;> simp <;> ring
        map_smul' := fun r p => by ext <;> simp <;> ring }
  | Sum.inr (Sum.inr (Sum.inl ⟨(k, l), _⟩)) =>
      let rk := Real.sqrt (1 + d k ^ 2)
      let rl := Real.sqrt (1 + d l ^ 2)
      let a := (1 + rk * rl) / (rk * rl * (rk + rl))
      let b := (d k * d l) / (rk * rl * (rk + rl))
      { toFun := fun p => (a * p.1 + b * p.2, b * p.1 + a * p.2)
        map_add' := fun p₁ p₂ => by ext <;> simp <;> ring
        map_smul' := fun r p => by ext <;> simp <;> ring }
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, k)))) =>
      let rk := Real.sqrt (1 + d k ^ 2)
      { toFun := fun p => (p.1 / rk, p.2 / rk)
        map_add' := fun p₁ p₂ => by ext <;> simp <;> ring
        map_smul' := fun r p => by ext <;> simp <;> ring }
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, _)))) =>
      let rk := Real.sqrt (1 + d k ^ 2)
      { toFun := fun p => (p.1 / rk, p.2 / rk)
        map_add' := fun p₁ p₂ => by ext <;> simp <;> ring
        map_smul' := fun r p => by ext <;> simp <;> ring }

private theorem block2x2_det_identity (x y : ℝ) :
    let rx := Real.sqrt (1 + x ^ 2)
    let ry := Real.sqrt (1 + y ^ 2)
    let a := (1 + rx * ry) / (rx * ry * (rx + ry))
    let b := (x * y) / (rx * ry * (rx + ry))
    a * a - b * b = (1 + x ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ := by
  intro rx ry a b
  have hrx_pos : 0 < rx := Real.sqrt_pos.2 (by positivity)
  have hry_pos : 0 < ry := Real.sqrt_pos.2 (by positivity)
  have hrx_sq : rx ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hry_sq : ry ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hx : x ^ 2 = rx ^ 2 - 1 := by linarith
  have hy : y ^ 2 = ry ^ 2 - 1 := by linarith
  have hden : rx * ry * (rx + ry) ≠ 0 := by positivity
  dsimp [a, b]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_iff (mul_ne_zero hden hden)]
  calc (1 + rx * ry) * (1 + rx * ry) - x * y * (x * y)
      = (1 + rx * ry) ^ 2 - x ^ 2 * y ^ 2 := by ring
    _ = (1 + rx * ry) ^ 2 - (rx ^ 2 - 1) * (ry ^ 2 - 1) := by rw [hx, hy]
    _ = (rx + ry) ^ 2 := by ring
    _ = (1 + x ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ * (rx * ry * (rx + ry) * (rx * ry * (rx + ry))) := by
      rw [← hrx_sq, ← hry_sq]
      field_simp

private theorem det_blockMap {q M : ℕ} (d : ℕ → ℝ) (β : BlockIdx q M) :
    (blockMap d β).det =
      match β with
      | Sum.inl k => (1 + d k ^ 2)⁻¹ ^ 2
      | Sum.inr (Sum.inl ⟨(k, l), _⟩) => (1 + d k ^ 2)⁻¹ * (1 + d l ^ 2)⁻¹
      | Sum.inr (Sum.inr (Sum.inl ⟨(k, l), _⟩)) => (1 + d k ^ 2)⁻¹ * (1 + d l ^ 2)⁻¹
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, k)))) => (1 + d k ^ 2)⁻¹
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, _)))) => (1 + d k ^ 2)⁻¹ := by
  let b := Basis.finTwoProd ℝ
  have hdet2 : ∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ,
      L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
    intro L
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
    simp [b, LinearMap.toMatrix_apply]
  rw [hdet2]
  rcases β with k | ⟨⟨k, l⟩, _⟩ | ⟨⟨k, l⟩, _⟩ | ⟨⟨_, _⟩, k⟩ | ⟨k, ⟨_, _⟩⟩
  · simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, zero_div, mul_zero, sub_zero]
    have h1 : (1 / Real.sqrt (1 + d k ^ 2) ^ 3) * (1 / Real.sqrt (1 + d k ^ 2)) =
        (Real.sqrt (1 + d k ^ 2) ^ 2)⁻¹ ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by positivity)]
  · simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, mul_one, mul_zero, add_zero, zero_add]
    have h1 := block2x2_det_identity (d k) (d l)
    convert h1 using 1
    ring
  · simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, mul_one, mul_zero, add_zero, zero_add]
    exact block2x2_det_identity (d k) (d l)
  · simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, zero_div, mul_zero, sub_zero]
    have h1 : (1 / Real.sqrt (1 + d k ^ 2)) * (1 / Real.sqrt (1 + d k ^ 2)) =
        (Real.sqrt (1 + d k ^ 2) ^ 2)⁻¹ := by ring
    rw [h1, Real.sq_sqrt (by positivity)]
  · simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, zero_div, mul_zero, sub_zero]
    have h1 : (1 / Real.sqrt (1 + d k ^ 2)) * (1 / Real.sqrt (1 + d k ^ 2)) =
        (Real.sqrt (1 + d k ^ 2) ^ 2)⁻¹ := by ring
    rw [h1, Real.sq_sqrt (by positivity)]

private theorem sum_fin_basis_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) (u : ι → ℝ × ℝ) (i : ι) :
    (∑ n : Fin (Fintype.card ι),
      (if i = e.symm n then u (e.symm n) else 0)) = u i := by
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro n _ hn
    have hine : i ≠ e.symm n := fun h => hn (by simp [h])
    simp [hine]
  · simp

private theorem det_pi_blockMap {ι : Type*} [Fintype ι]
    (F : ι → (ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) :
    (LinearMap.pi (fun i => (F i).comp (LinearMap.proj i))).det = ∏ i, (F i).det := by
  classical
  let e := Fintype.equivFin ι
  let N := Fintype.card ι
  let b2 := Basis.finTwoProd ℝ
  let B : Basis (Fin N × Fin 2) ℝ (ι → ℝ × ℝ) :=
    Basis.mk
      (v := fun p i => if i = e.symm p.1 then b2 p.2 else 0)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc p
        have h1 := congr_fun hc (e.symm p.1)
        simp only [Finset.sum_apply, Pi.smul_apply] at h1
        have hsum : (∑ x : Fin N × Fin 2,
            c x • (if e.symm p.1 = e.symm x.1 then b2 x.2 else 0)) =
            c (p.1, 0) • b2 0 + c (p.1, 1) • b2 1 := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
          · simp [Fin.sum_univ_two]
          · intro n _ hn
            simp [e.symm.injective.ne hn.symm]
          · simp
        rw [hsum] at h1
        have hli := Fintype.linearIndependent_iff.1 b2.linearIndependent
          (fun j => c (p.1, j)) (by simpa [Fin.sum_univ_two] using h1) p.2
        rcases p with ⟨n, j⟩
        fin_cases j <;> exact hli)
      (by
        intro v _
        have hv : v = ∑ n : Fin N,
            ((v (e.symm n)).1 • (fun i => if i = e.symm n then b2 0 else 0) +
             (v (e.symm n)).2 • (fun i => if i = e.symm n then b2 1 else 0)) := by
          funext i
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
          have hterm : ∀ n : Fin N,
              (v (e.symm n)).1 • (if i = e.symm n then b2 0 else 0) +
                (v (e.symm n)).2 • (if i = e.symm n then b2 1 else 0) =
              if i = e.symm n then v (e.symm n) else 0 := fun n => by
            split_ifs
            · ext <;> simp [b2]
            · simp
          simp_rw [hterm]
          exact (sum_fin_basis_prod e v i).symm
        rw [hv]
        refine Submodule.sum_mem _ fun n _ => Submodule.add_mem _ ?_ ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n, 0), rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n, 1), rfl⟩))
  have hB_apply : ∀ (n : Fin N) (j : Fin 2) (i : ι),
      B (n, j) i = if i = e.symm n then b2 j else 0 := fun n j i => by
    simp [B]
  have hB_repr : ∀ (v : ι → ℝ × ℝ) (n : Fin N) (j : Fin 2),
      B.repr v (n, j) = b2.repr (v (e.symm n)) j := by
    intro v n j
    have hsum : v = ∑ p : Fin N × Fin 2, b2.repr (v (e.symm p.1)) p.2 • B p := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, hB_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      have hterm : ∀ m : Fin N,
          b2.repr (v (e.symm m)) 0 • (if i = e.symm m then b2 0 else 0) +
            b2.repr (v (e.symm m)) 1 • (if i = e.symm m then b2 1 else 0) =
          if i = e.symm m then v (e.symm m) else 0 := fun m => by
        split_ifs
        · ext <;> simp [b2]
        · simp
      simp_rw [hterm]
      exact (sum_fin_basis_prod e v i).symm
    conv_lhs => rw [hsum]
    simp [B.repr_self, Finsupp.single_apply]
  let T : (ι → ℝ × ℝ) →ₗ[ℝ] (ι → ℝ × ℝ) :=
    LinearMap.pi (fun i => (F i).comp (LinearMap.proj i))
  let M := LinearMap.toMatrix B B T
  have hBT : M.BlockTriangular Prod.fst := by
    rintro ⟨n', j'⟩ ⟨n, j⟩ hlt
    have hne : e.symm n' ≠ e.symm n := e.symm.injective.ne (ne_of_gt hlt)
    simp [M, LinearMap.toMatrix_apply, T, hB_repr, hB_apply, hne]
  rw [← LinearMap.det_toMatrix B T, hBT.det_fintype]
  refine Fintype.prod_equiv e.symm _ _ fun n => ?_
  let q : Fin 2 ≃ {p : Fin N × Fin 2 // p.1 = n} :=
    { toFun := fun j => ⟨(n, j), rfl⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, j⟩, rfl⟩ => rfl }
  rw [← Matrix.det_reindex_self q.symm (M.toSquareBlock Prod.fst n),
    ← LinearMap.det_toMatrix b2 (F (e.symm n))]
  congr 1
  ext j' j
  simp [M, Matrix.toSquareBlock_def, LinearMap.toMatrix_apply, T, hB_repr, hB_apply, q]

private theorem toBlocks_fderiv_thetaMatrix_rectDiag {q M : ℕ} (d : ℕ → ℝ)
    (H : Matrix (Fin q) (Fin M) ℂ) (β : BlockIdx q M) :
    toBlocks (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ)
      (rectDiag q M d) H) β = blockMap d β (toBlocks H β) := by
  have hentry := fderiv_thetaMatrix_rectDiag d H
  rcases β with k | ⟨⟨k, l⟩, _⟩ | ⟨⟨k, l⟩, _⟩ | ⟨⟨i, hi⟩, k⟩ | ⟨k, ⟨j, hj⟩⟩
  · have hkq : k.1 < q := lt_of_lt_of_le k.2 (min_le_left q M)
    have hkM : k.1 < M := lt_of_lt_of_le k.2 (min_le_right q M)
    let ik : Fin q := ⟨k.1, hkq⟩
    let jk : Fin M := ⟨k.1, hkM⟩
    simp only [toBlocks, blockMap, LinearMap.coe_mk, AddHom.coe_mk, hentry, hkq, hkM,
      ↓reduceDIte, ↓reduceIte, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      zero_mul, sub_zero, add_zero]
    set rk := Real.sqrt (1 + d k ^ 2)
    have hrk_sq : rk ^ 2 = 1 + d k ^ 2 := Real.sq_sqrt (by positivity)
    have hrk_ne : rk ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hrk2 : rk + rk ≠ 0 := by linarith [Real.sqrt_pos.2 (by positivity : 0 < 1 + d k ^ 2)]
    ext <;> dsimp only <;> field_simp <;> rw [hrk_sq] <;> ring
  · have hkq : k.1 < q := lt_of_lt_of_le k.2 (min_le_left q M)
    have hkM : k.1 < M := lt_of_lt_of_le k.2 (min_le_right q M)
    have hlq : l.1 < q := lt_of_lt_of_le l.2 (min_le_left q M)
    have hlM : l.1 < M := lt_of_lt_of_le l.2 (min_le_right q M)
    simp only [toBlocks, blockMap, LinearMap.coe_mk, AddHom.coe_mk, hentry, hkq, hkM, hlq, hlM,
      ↓reduceDIte, ↓reduceIte, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
    ext <;> dsimp only; ring
  · have hkq : k.1 < q := lt_of_lt_of_le k.2 (min_le_left q M)
    have hkM : k.1 < M := lt_of_lt_of_le k.2 (min_le_right q M)
    have hlq : l.1 < q := lt_of_lt_of_le l.2 (min_le_left q M)
    have hlM : l.1 < M := lt_of_lt_of_le l.2 (min_le_right q M)
    simp only [toBlocks, blockMap, LinearMap.coe_mk, AddHom.coe_mk, hentry, hkq, hkM, hlq, hlM,
      ↓reduceDIte, ↓reduceIte, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, add_zero]
    ext <;> (dsimp only; ring)
  · have hq_le : M ≤ i.1 := by omega
    have hnot : ¬ (i.1 < M) := not_lt.2 hq_le
    have hklt : k.1 < q := lt_of_lt_of_le k.2 (min_le_left q M)
    simp only [toBlocks, blockMap, LinearMap.coe_mk, AddHom.coe_mk, hentry, hnot, hklt,
      ↓reduceDIte, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ext <;> (dsimp only; ring)
  · have hkM : k.1 < M := lt_of_lt_of_le k.2 (min_le_right q M)
    have hklt : k.1 < q := lt_of_lt_of_le k.2 (min_le_left q M)
    have hq_le : q ≤ j.1 := by omega
    have hnot : ¬ (j.1 < q) := not_lt.2 hq_le
    simp only [toBlocks, blockMap, LinearMap.coe_mk, AddHom.coe_mk, hentry, hkM, hklt, hnot,
      ↓reduceDIte, ↓reduceIte, star_zero, mul_zero, sub_zero, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    set rk := Real.sqrt (1 + d k ^ 2)
    have hrk_pos : 0 < rk := Real.sqrt_pos.2 (by positivity)
    have hrj_pos : 0 < Real.sqrt (1 + (0 : ℝ) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsum_ne : rk + Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0 := by linarith
    have hrk_ne : rk ≠ 0 := hrk_pos.ne'
    ext <;> simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_one] <;> field_simp <;> ring

private theorem prod_fin_square_pair {r : ℕ} (g : Fin r → ℝ) :
    (∏ k : Fin r, g k) *
      (∏ p : {p : Fin r × Fin r // p.1 < p.2}, g p.1.1 * g p.1.2) =
      (∏ k : Fin r, g k) ^ r := by
  classical
  have h1 : (∏ k : Fin r, g k) ^ r = ∏ p : Fin r × Fin r, g p.1 := by
    rw [Fintype.prod_prod_type]
    simp [Finset.prod_const, Finset.card_univ, Finset.prod_pow]
  rw [h1]
  have hsplit1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin r × Fin r))
    (fun p => p.1 = p.2) (fun p => g p.1)).symm
  have hdiag : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2), g p.1) =
      ∏ k : Fin r, g k := by
    refine Finset.prod_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      ext <;> simp_all
    · intro k _
      exact ⟨(k, k), by simp, rfl⟩
    · intro _ _
      rfl
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1 = p.2))
    (fun p => p.1 < p.2) (fun p => g p.1)).symm
  have hs1 : (Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1 = p.2)).filter
      (fun p => p.1 < p.2) = Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  have hs2 : (Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1 = p.2)).filter
      (fun p => ¬ p.1 < p.2) = Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) (Ne.symm h.1),
      fun h => ⟨ne_of_gt h, not_lt.2 h.le⟩⟩
  have hlt : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), g p.1) =
      ∏ p : {p : Fin r × Fin r // p.1 < p.2}, g p.1.1 :=
    Finset.prod_subtype _ (fun _ => by simp) (fun p : Fin r × Fin r => g p.1)
  have hgt : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1), g p.1) =
      ∏ p : {p : Fin r × Fin r // p.1 < p.2}, g p.1.2 := by
    have hsub : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1), g p.1) =
        ∏ p : {p : Fin r × Fin r // p.2 < p.1}, g p.1.1 :=
      Finset.prod_subtype _ (fun _ => by simp) (fun p : Fin r × Fin r => g p.1)
    rw [hsub]
    refine Fintype.prod_equiv
      ({ toFun := fun ⟨(a, b), h⟩ => ⟨(b, a), h⟩
         invFun := fun ⟨(a, b), h⟩ => ⟨(b, a), h⟩
         left_inv := fun ⟨(_, _), _⟩ => rfl
         right_inv := fun ⟨(_, _), _⟩ => rfl } :
        {p : Fin r × Fin r // p.2 < p.1} ≃ {p : Fin r × Fin r // p.1 < p.2}) _ _
      fun ⟨(_, _), _⟩ => rfl
  rw [hsplit1, hdiag, hsplit2, hs1, hs2, hlt, hgt, Finset.prod_mul_distrib]

private theorem card_fin_ge (n r : ℕ) (hr : r ≤ n) :
    Fintype.card {i : Fin n // r ≤ i.1} = n - r := by
  rw [← Fintype.card_fin (n - r)]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨i, hi⟩ => ⟨i.1 - r, by omega⟩
      invFun := fun m => ⟨⟨r + m.1, by omega⟩, by simp⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun m => Fin.ext (by dsimp; omega) }

private theorem absDet_fderiv_thetaMatrix_rectDiag {q M : ℕ} (d : ℕ → ℝ) :
    |(fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ)
      (rectDiag q M d)).det| =
      ((1 + (rectDiag q M d)ᴴ * rectDiag q M d).det.re) ^ (-((q + M : ℕ) : ℝ)) := by
  set D := rectDiag q M d
  have hconj :
      ((blockEquiv q M : Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] (BlockIdx q M → ℝ × ℝ)) ∘ₗ
        (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) D :
          Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ) ∘ₗ
        ((blockEquiv q M).symm : (BlockIdx q M → ℝ × ℝ) →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ)) =
      LinearMap.pi (fun β => (blockMap d β).comp (LinearMap.proj β)) := by
    refine LinearMap.ext fun v => funext fun β => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe, LinearMap.pi_apply, LinearMap.proj_apply]
    change toBlocks (fderiv ℝ thetaMatrix D ((blockEquiv q M).symm v)) β = blockMap d β (v β)
    rw [toBlocks_fderiv_thetaMatrix_rectDiag d ((blockEquiv q M).symm v) β]
    congr 1
    exact congr_fun ((blockEquiv q M).apply_symm_apply v) β
  have hdet_eq :
      (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) D).det =
        ∏ β : BlockIdx q M, (blockMap d β).det := by
    change LinearMap.det (fderiv ℝ thetaMatrix D :
      Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ) = _
    rw [← LinearMap.det_conj _ (blockEquiv q M), hconj, det_pi_blockMap]
  let g : Fin (min q M) → ℝ := fun k => (1 + d k ^ 2)⁻¹
  have hg_pos : ∀ k, 0 < g k := fun k => inv_pos.2 (by positivity)
  have hprod_eq : (∏ β : BlockIdx q M, (blockMap d β).det) =
      (∏ k : Fin (min q M), g k) ^ (q + M) := by
    simp only [Fintype.prod_sum_type, det_blockMap]
    change (∏ k : Fin (min q M), g k ^ 2) *
        ((∏ p : {p : Fin (min q M) × Fin (min q M) // p.1 < p.2}, g p.1.1 * g p.1.2) *
          ((∏ p : {p : Fin (min q M) × Fin (min q M) // p.1 < p.2}, g p.1.1 * g p.1.2) *
            ((∏ x : {i : Fin q // min q M ≤ i.1} × Fin (min q M), g x.2) *
              (∏ x : Fin (min q M) × {j : Fin M // min q M ≤ j.1}, g x.1)))) =
      (∏ k : Fin (min q M), g k) ^ (q + M)
    have h1 : (∏ k : Fin (min q M), g k ^ 2) = (∏ k : Fin (min q M), g k) ^ 2 :=
      Finset.prod_pow Finset.univ 2 g
    have h2 := prod_fin_square_pair g
    have hrow : (∏ x : {i : Fin q // min q M ≤ i.1} × Fin (min q M), g x.2) =
        (∏ k : Fin (min q M), g k) ^ (q - min q M) := by
      rw [Fintype.prod_prod_type]
      dsimp only
      rw [Finset.prod_const, Finset.card_univ, card_fin_ge q (min q M) (min_le_left q M)]
    have hcol : (∏ x : Fin (min q M) × {j : Fin M // min q M ≤ j.1}, g x.1) =
        (∏ k : Fin (min q M), g k) ^ (M - min q M) := by
      rw [Fintype.prod_prod_type_right]
      dsimp only
      rw [Finset.prod_const, Finset.card_univ, card_fin_ge M (min q M) (min_le_right q M)]
    rw [h1, hrow, hcol]
    have hsq : ((∏ k : Fin (min q M), g k) *
        (∏ p : {p : Fin (min q M) × Fin (min q M) // p.1 < p.2}, g p.1.1 * g p.1.2)) ^ 2 =
        (∏ k : Fin (min q M), g k) ^ (2 * min q M) := by
      rw [h2, ← pow_mul, mul_comm]
    have hexp : 2 * min q M + (q - min q M) + (M - min q M) = q + M := by omega
    calc (∏ k : Fin (min q M), g k) ^ 2 *
          ((∏ p : {p : Fin (min q M) × Fin (min q M) // p.1 < p.2}, g p.1.1 * g p.1.2) *
            ((∏ p : {p : Fin (min q M) × Fin (min q M) // p.1 < p.2}, g p.1.1 * g p.1.2) *
              ((∏ k : Fin (min q M), g k) ^ (q - min q M) *
                (∏ k : Fin (min q M), g k) ^ (M - min q M))))
        = ((∏ k : Fin (min q M), g k) *
            (∏ p : {p : Fin (min q M) × Fin (min q M) // p.1 < p.2}, g p.1.1 * g p.1.2)) ^ 2 *
            (∏ k : Fin (min q M), g k) ^ (q - min q M) *
            (∏ k : Fin (min q M), g k) ^ (M - min q M) := by ring
      _ = (∏ k : Fin (min q M), g k) ^ (2 * min q M + (q - min q M) + (M - min q M)) := by
        rw [hsq, ← pow_add, ← pow_add]
      _ = (∏ k : Fin (min q M), g k) ^ (q + M) := by rw [hexp]
  have hgram_det : (1 + Dᴴ * D).det.re = ∏ k : Fin (min q M), (1 + d k ^ 2) := by
    rw [one_add_conjTranspose_rectDiag_mul_self, Matrix.det_diagonal, ← Complex.ofReal_prod,
      Complex.ofReal_re]
    rcases le_total M q with hMq | hqM
    · have hmin : min q M = M := min_eq_right hMq
      refine Fintype.prod_equiv (finCongr hmin.symm) _ _ fun j => ?_
      have hjq : (j : ℕ) < q := lt_of_lt_of_le j.2 hMq
      simp [hjq]
    · have hmin : min q M = q := min_eq_left hqM
      let e : Fin q ⊕ Fin (M - q) ≃ Fin M :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hqM))
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      have hleft : (∏ k : Fin q,
          (1 + (if (e (Sum.inl k) : ℕ) < q then d (e (Sum.inl k)) else 0) ^ 2)) =
          ∏ k : Fin (min q M), (1 + d k ^ 2) := by
        refine Fintype.prod_equiv (finCongr hmin.symm) _ _ fun k => ?_
        have hk : (e (Sum.inl k) : ℕ) = k.1 := rfl
        simp [hk, k.2]
      have hright : (∏ m : Fin (M - q),
          (1 + (if (e (Sum.inr m) : ℕ) < q then d (e (Sum.inr m)) else 0) ^ 2)) = 1 := by
        refine Finset.prod_eq_one fun m _ => ?_
        have hm : (e (Sum.inr m) : ℕ) = q + m.1 := rfl
        have hnot : ¬ (q + m.1 < q) := by omega
        simp [hm, hnot]
      rw [hleft, hright, mul_one]
  have hdet_pos : 0 < (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ →
      Matrix (Fin q) (Fin M) ℂ) D).det := by
    rw [hdet_eq, hprod_eq]
    exact pow_pos (Finset.prod_pos fun k _ => hg_pos k) _
  rw [abs_of_pos hdet_pos, hdet_eq, hprod_eq, hgram_det]
  have hprod_pos : 0 < ∏ k : Fin (min q M), (1 + d k ^ 2) :=
    Finset.prod_pos fun k _ => by positivity
  rw [Real.rpow_neg hprod_pos.le, Real.rpow_natCast]
  simp only [g, Finset.prod_inv_distrib, inv_pow]

/-- General real Jacobian determinant of $\Theta$ on $\mathbb{C}^{q \times M}$:
$|\det D\Theta(\mathbf{A})| = \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-(q+M)}$. -/
theorem absDet_fderiv_thetaMatrix_general {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    |(fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) A).det| =
      ((1 + Aᴴ * A).det.re) ^ (-((q + M : ℕ) : ℝ)) := by
  let T : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin q) := Matrix.toEuclideanLin A
  let e := EuclideanSpace.basisFun (Fin M) ℂ
  let f := EuclideanSpace.basisFun (Fin q) ℂ
  obtain ⟨Uiso, Viso, hSVD⟩ := LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp T e f
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective Uiso
  obtain ⟨V, hV⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective Viso
  let d : ℕ → ℝ := fun k => T.singularValues k
  let D : Matrix (Fin q) (Fin M) ℂ := rectDiag q M d
  have hD_eq : (Matrix.of fun (j : Fin q) (i : Fin M) =>
      if (j : ℕ) = i then (T.singularValues i : ℂ) else 0) = D := by
    ext j i
    simp only [D, rectDiag_apply, Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have hA_eq : A = U.1 * D * V.1 := by
    apply Matrix.toEuclideanLin.injective
    have h1 : Matrix.toEuclideanLin (U.1 * D * V.1) =
        (Matrix.toEuclideanLin U.1) ∘ₗ (Matrix.toEuclideanLin D) ∘ₗ
          (Matrix.toEuclideanLin V.1) := by
      ext x i
      simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]
    have hUlin : Matrix.toEuclideanLin U.1 =
        (Uiso : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin q)) := by
      ext x
      rw [← hU]
      simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    have hVlin : Matrix.toEuclideanLin V.1 =
        (Viso : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) := by
      ext x
      rw [← hV]
      simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    have hDlin : Matrix.toEuclideanLin D = Matrix.toLin e.toBasis f.toBasis D := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [h1, hUlin, hVlin, hDlin, ← hD_eq]
    exact hSVD
  let Φlin : Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ :=
    { toFun := fun X => U.1 * X * V.1
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  let Φinv : Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ :=
    { toFun := fun Y => U.1ᴴ * Y * V.1ᴴ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  let Φ : Matrix (Fin q) (Fin M) ℂ ≃L[ℝ] Matrix (Fin q) (Fin M) ℂ :=
    { toLinearMap := Φlin
      invFun := Φinv
      left_inv := fun X => by
        have hUU : U.1ᴴ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
        have hVV : V.1 * V.1ᴴ = 1 := Unitary.mul_star_self_of_mem V.2
        calc U.1ᴴ * (U.1 * X * V.1) * V.1ᴴ
            = (U.1ᴴ * U.1) * X * (V.1 * V.1ᴴ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y => by
        have hUU : U.1 * U.1ᴴ = 1 := Unitary.mul_star_self_of_mem U.2
        have hVV : V.1ᴴ * V.1 = 1 := Unitary.star_mul_self_of_mem V.2
        calc U.1 * (U.1ᴴ * Y * V.1ᴴ) * V.1
            = (U.1 * U.1ᴴ) * Y * (V.1ᴴ * V.1) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      continuous_toFun := LinearMap.continuous_of_finiteDimensional Φlin
      continuous_invFun := LinearMap.continuous_of_finiteDimensional Φinv }
  have hΦD : Φ D = A := hA_eq.symm
  have hequiv : (fun X : Matrix (Fin q) (Fin M) ℂ => thetaMatrix (Φ X)) =
      fun X => Φ (thetaMatrix X) := by
    ext X i j
    exact congr_fun (congr_fun (thetaMatrix_unitary_equivariant U V X) i) j
  have hΘ_A : HasFDerivAt (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ)
      (fderiv ℝ thetaMatrix (Φ D)) (Φ D) :=
    (contDiff_thetaMatrix.differentiable (by simp) (Φ D)).hasFDerivAt
  have hΘ_D : HasFDerivAt (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ)
      (fderiv ℝ thetaMatrix D) D :=
    (contDiff_thetaMatrix.differentiable (by simp) D).hasFDerivAt
  have hcomp1 : HasFDerivAt (fun X => thetaMatrix (Φ X))
      ((fderiv ℝ thetaMatrix (Φ D)).comp (Φ : _ →L[ℝ] _)) D :=
    hΘ_A.comp D Φ.toContinuousLinearMap.hasFDerivAt
  have hcomp2 : HasFDerivAt (fun X => Φ (thetaMatrix X))
      ((Φ : _ →L[ℝ] _).comp (fderiv ℝ thetaMatrix D)) D :=
    Φ.toContinuousLinearMap.hasFDerivAt.comp D hΘ_D
  rw [hequiv] at hcomp1
  have hfderiv_eq := hcomp1.unique hcomp2
  have hconj : (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) A :
      Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ) =
      ((Φ.toLinearEquiv : Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ) ∘ₗ
        (fderiv ℝ thetaMatrix D :
          Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ) ∘ₗ
        (Φ.toLinearEquiv.symm : Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ)) := by
    ext X i j
    have h1 := congrArg (fun L => L (Φ.symm X)) hfderiv_eq
    have h2 : Φ (Φ.symm X) = X := Φ.apply_symm_apply X
    simpa [hΦD, h2] using congr_fun (congr_fun h1 i) j
  have hdet_lhs :
      (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) A).det =
        (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) D).det := by
    change LinearMap.det (fderiv ℝ thetaMatrix A :
      Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ) =
      LinearMap.det (fderiv ℝ thetaMatrix D :
      Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ)
    rw [hconj, LinearMap.det_conj _ Φ.toLinearEquiv]
  have hdet_rhs : (1 + Aᴴ * A).det = (1 + Dᴴ * D).det := by
    have hUU : U.1ᴴ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
    have hVV : V.1ᴴ * V.1 = 1 := Unitary.star_mul_self_of_mem V.2
    have hgram : 1 + Aᴴ * A = V.1ᴴ * (1 + Dᴴ * D) * V.1 := by
      rw [hA_eq]
      calc 1 + (U.1 * D * V.1)ᴴ * (U.1 * D * V.1)
          = 1 + V.1ᴴ * Dᴴ * (U.1ᴴ * U.1) * D * V.1 := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = V.1ᴴ * V.1 + V.1ᴴ * (Dᴴ * D) * V.1 := by
            rw [hUU, Matrix.mul_one, hVV]
            simp only [Matrix.mul_assoc]
        _ = V.1ᴴ * (1 + Dᴴ * D) * V.1 := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    calc (1 + Aᴴ * A).det
        = (V.1ᴴ).det * (1 + Dᴴ * D).det * V.1.det := by
          rw [hgram, Matrix.det_mul, Matrix.det_mul]
      _ = (V.1ᴴ * V.1).det * (1 + Dᴴ * D).det := by
          rw [Matrix.det_mul]
          ring
      _ = (1 + Dᴴ * D).det := by
          rw [hVV, Matrix.det_one, one_mul]
  rw [hdet_lhs, hdet_rhs]
  exact absDet_fderiv_thetaMatrix_rectDiag d

/-- Real Jacobian determinant of $\Theta : \mathbb{C}^{(T-M) \times M} \to
\mathbb{C}^{(T-M) \times M}$ for $M \le T$:
$|\det D\Theta(\mathbf{A})| = \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T}$. -/
theorem absDet_fderiv_thetaMatrix {M T : ℕ} (hMT : M ≤ T)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) :
    |(fderiv ℝ (thetaMatrix : Matrix (Fin (T - M)) (Fin M) ℂ →
        Matrix (Fin (T - M)) (Fin M) ℂ) A).det| =
      ((1 + Aᴴ * A).det.re) ^ (-(T : ℝ)) := by
  rw [absDet_fderiv_thetaMatrix_general A, Nat.sub_add_cancel hMT]

/-- Real Jacobian determinant of $\Theta$ in terms of $\mathbf{W} = \Theta(\mathbf{A})$ for
$M \le T$:
$|\det D\Theta(\mathbf{A})| = \det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{T}$. -/
theorem absDet_fderiv_thetaMatrix_eq_one_sub {M T : ℕ} (hMT : M ≤ T)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) :
    |(fderiv ℝ (thetaMatrix : Matrix (Fin (T - M)) (Fin M) ℂ →
        Matrix (Fin (T - M)) (Fin M) ℂ) A).det| =
      ((1 - (thetaMatrix A)ᴴ * thetaMatrix A).det.re) ^ (T : ℝ) := by
  have hP : ((1 : Matrix (Fin M) (Fin M) ℂ) + Aᴴ * A).PosDef :=
    posDef_one_add_conjTranspose_mul_self A
  have hdet_pos : 0 < (1 + Aᴴ * A).det.re := (RCLike.pos_iff.1 hP.det_pos).1
  have hsub : (1 - (thetaMatrix A)ᴴ * thetaMatrix A).det.re = ((1 + Aᴴ * A).det.re)⁻¹ := by
    have hrpow : matRpow (1 + Aᴴ * A) (-1 : ℝ) = (1 + Aᴴ * A) ^ (-1 : ℝ) := rfl
    rw [one_sub_conjTranspose_thetaMatrix_mul_self A, hrpow, hP.posSemidef.det_rpow (-1 : ℝ)]
    simp [Real.rpow_neg_one]
  rw [absDet_fderiv_thetaMatrix hMT A, hsub, Real.inv_rpow hdet_pos.le, Real.rpow_neg hdet_pos.le]

/-- Real Jacobian determinant of $\Theta^{-1}$ on $\mathbb{B}_{\mathrm{op}} \subset
\mathbb{C}^{(T-M) \times M}$ for $M \le T$:
$|\det D\Theta^{-1}(\mathbf{W})| = \det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-T}$. -/
theorem absDet_fderiv_thetaMatrixInv {M T : ℕ} (hMT : M ≤ T)
    {W : Matrix (Fin (T - M)) (Fin M) ℂ} (hW : W ∈ opUnitBall (T - M) M) :
    |(fderiv ℝ (thetaMatrixInv : Matrix (Fin (T - M)) (Fin M) ℂ →
        Matrix (Fin (T - M)) (Fin M) ℂ) W).det| =
      ((1 - Wᴴ * W).det.re) ^ (-(T : ℝ)) := by
  set A := thetaMatrixInv W
  have hAW : thetaMatrix A = W := thetaMatrix_thetaMatrixInv hW
  have hnhds : opUnitBall (T - M) M ∈ 𝓝 W := (isOpen_opUnitBall (T - M) M).mem_nhds hW
  have hev : ∀ᶠ W' in 𝓝 W, (thetaMatrix ∘ thetaMatrixInv) W' = W' := by
    filter_upwards [hnhds] with W' hW'
    exact thetaMatrix_thetaMatrixInv hW'
  have hΘ_diff : HasFDerivAt
      (thetaMatrix : Matrix (Fin (T - M)) (Fin M) ℂ → Matrix (Fin (T - M)) (Fin M) ℂ)
      (fderiv ℝ thetaMatrix A) A :=
    (contDiff_thetaMatrix.differentiable (by simp) A).hasFDerivAt
  have hΘinv_diff : HasFDerivAt
      (thetaMatrixInv : Matrix (Fin (T - M)) (Fin M) ℂ → Matrix (Fin (T - M)) (Fin M) ℂ)
      (fderiv ℝ thetaMatrixInv W) W :=
    ((contDiffOn_thetaMatrixInv.differentiableOn (by simp) W hW).differentiableAt
      hnhds).hasFDerivAt
  have hcomp : HasFDerivAt (thetaMatrix ∘ thetaMatrixInv)
      ((fderiv ℝ thetaMatrix A).comp (fderiv ℝ thetaMatrixInv W)) W :=
    hΘ_diff.comp W hΘinv_diff
  have hid : HasFDerivAt (thetaMatrix ∘ thetaMatrixInv)
      (ContinuousLinearMap.id ℝ (Matrix (Fin (T - M)) (Fin M) ℂ)) W :=
    (hasFDerivAt_id W).congr_of_eventuallyEq hev
  have hcomp_eq := hcomp.unique hid
  have hdet_mul : |(fderiv ℝ thetaMatrix A).det| * |(fderiv ℝ thetaMatrixInv W).det| = 1 := by
    have h1 := congrArg (fun L : Matrix (Fin (T - M)) (Fin M) ℂ →L[ℝ]
        Matrix (Fin (T - M)) (Fin M) ℂ => LinearMap.det L.toLinearMap) hcomp_eq
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
    change LinearMap.det (fderiv ℝ thetaMatrix A).toLinearMap *
      LinearMap.det (fderiv ℝ thetaMatrixInv W).toLinearMap =
      LinearMap.det LinearMap.id at h1
    rw [LinearMap.det_id] at h1
    change |LinearMap.det (fderiv ℝ thetaMatrix A).toLinearMap| *
      |LinearMap.det (fderiv ℝ thetaMatrixInv W).toLinearMap| = 1
    rw [← abs_mul, h1, abs_one]
  set Q : Matrix (Fin M) (Fin M) ℂ := 1 - Wᴴ * W
  have hQ : Q.PosDef := posDef_one_sub_conjTranspose_mul_self hW
  have hQdet_pos : 0 < Q.det.re := (RCLike.pos_iff.1 hQ.det_pos).1
  have hgram : 1 + Aᴴ * A = matRpow Q (-1 : ℝ) := by
    have h1 := matRpow_one_sub_conjTranspose_thetaMatrix_mul_self A (-1 : ℝ)
    rw [hAW, neg_neg, matRpow_one (posDef_one_add_conjTranspose_mul_self A)] at h1
    exact h1.symm
  have hdet_gram : (1 + Aᴴ * A).det.re = (Q.det.re)⁻¹ := by
    have hrpow : matRpow Q (-1 : ℝ) = Q ^ (-1 : ℝ) := rfl
    rw [hgram, hrpow, hQ.posSemidef.det_rpow (-1 : ℝ)]
    simp [Real.rpow_neg_one]
  have hdetA : |(fderiv ℝ thetaMatrix A).det| = (Q.det.re) ^ (T : ℝ) := by
    rw [absDet_fderiv_thetaMatrix hMT A, hdet_gram, Real.inv_rpow hQdet_pos.le,
      Real.rpow_neg hQdet_pos.le, inv_inv]
  rw [hdetA] at hdet_mul
  rw [Real.rpow_neg hQdet_pos.le]
  exact eq_inv_of_mul_eq_one_right hdet_mul

/-! ### 4. Additive Haar Measure, Change of Variables & Lemma 3 Discrepancy -/

/-- The entrywise complex Lebesgue measure `matrixLebesgueMeasure q M` is an additive Haar measure
on $\mathbb{C}^{q \times M}$. -/
theorem isAddHaarMeasure_matrixLebesgueMeasure (q M : ℕ) :
    Measure.IsAddHaarMeasure (matrixLebesgueMeasure q M) := by
  have h2 : Measure.IsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) :=
    isAddHaarMeasure_volume_pi (Fin 2)
  have hM : Measure.IsAddHaarMeasure
      (Measure.pi fun _ : Fin M => (volume : Measure (Fin 2 → ℝ))) :=
    Measure.pi.isAddHaarMeasure _
  have hqM : Measure.IsAddHaarMeasure
      (Measure.pi fun _ : Fin q =>
        Measure.pi fun _ : Fin M => (volume : Measure (Fin 2 → ℝ))) :=
    Measure.pi.isAddHaarMeasure _
  have mp1 : MeasurePreserving
      (fun (f : Fin M → Fin 2 → ℝ) j => Complex.measurableEquivPi.symm (f j))
      (Measure.pi fun _ : Fin M => (volume : Measure (Fin 2 → ℝ)))
      (Measure.pi fun _ : Fin M => (volume : Measure ℂ)) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ => Complex.volume_preserving_equiv_pi.symm
  have mp2 : MeasurePreserving
      (fun (f : Fin q → Fin M → Fin 2 → ℝ) i j => Complex.measurableEquivPi.symm (f i j))
      (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin M => (volume : Measure (Fin 2 → ℝ)))
      (matrixLebesgueMeasure q M) := by
    rw [matrixLebesgueMeasure_def]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ => mp1
  let Φlin : (Fin q → Fin M → Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin q) (Fin M) ℂ :=
    { toFun := fun f => Matrix.of fun i j => Complex.measurableEquivPi.symm (f i j)
      map_add' := fun f g => by
        ext i j
        simp [Complex.measurableEquivPi_symm_apply]
        ring
      map_smul' := fun r f => by
        ext i j
        simp [Complex.measurableEquivPi_symm_apply, Complex.real_smul]
        ring }
  let Φinv : Matrix (Fin q) (Fin M) ℂ →ₗ[ℝ] (Fin q → Fin M → Fin 2 → ℝ) :=
    { toFun := fun A i j => Complex.measurableEquivPi (A i j)
      map_add' := fun A B => by
        ext i j c
        fin_cases c <;> simp [Complex.measurableEquivPi_apply]
      map_smul' := fun r A => by
        ext i j c
        fin_cases c <;> simp [Complex.measurableEquivPi_apply, Complex.real_smul] }
  let Φ : (Fin q → Fin M → Fin 2 → ℝ) ≃L[ℝ] Matrix (Fin q) (Fin M) ℂ :=
    { toLinearMap := Φlin
      invFun := Φinv
      left_inv := fun f => by
        ext i j c
        exact congr_fun (Complex.measurableEquivPi.right_inv (f i j)) c
      right_inv := fun A => by
        ext i j
        exact Complex.measurableEquivPi.left_inv (A i j)
      continuous_toFun := LinearMap.continuous_of_finiteDimensional Φlin
      continuous_invFun := LinearMap.continuous_of_finiteDimensional Φinv }
  have hmap : (Measure.pi fun _ : Fin q =>
      Measure.pi fun _ : Fin M => (volume : Measure (Fin 2 → ℝ))).map Φ =
      matrixLebesgueMeasure q M := mp2.map_eq
  rw [← hmap]
  exact Φ.isAddHaarMeasure_map _

private theorem image_thetaMatrix_univ (q M : ℕ) :
    (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) '' Set.univ =
      opUnitBall q M := by
  ext W
  simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ thetaMatrix_mem_opUnitBall A,
    fun hW => ⟨thetaMatrixInv W, thetaMatrix_thetaMatrixInv hW⟩⟩

/-- **Proposition 1 (`prop:balltoG`) — Bochner integral form**: for any $M \le T$ and any map
$f : \mathbb{C}^{(T-M) \times M} \to E$ into a real Banach space,
$$\int_{\mathbb{C}^{(T-M)\times M}} \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T}
f(\mathbf{A})\,d\mathbf{A} =
\int_{\|\mathbf{W}\|_{\mathrm{op}} < 1} f(\Theta^{-1}(\mathbf{W}))\,d\mathbf{W}.$$ -/
theorem integral_thetaMatrix_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M T : ℕ} (hMT : M ≤ T) (f : Matrix (Fin (T - M)) (Fin M) ℂ → E) :
    ∫ A, (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))) • f A ∂(matrixLebesgueMeasure (T - M) M) =
      ∫ W in opUnitBall (T - M) M, f (thetaMatrixInv W) ∂(matrixLebesgueMeasure (T - M) M) := by
  have : (matrixLebesgueMeasure (T - M) M).IsAddHaarMeasure :=
    isAddHaarMeasure_matrixLebesgueMeasure (T - M) M
  have hderiv : ∀ A ∈ (Set.univ : Set (Matrix (Fin (T - M)) (Fin M) ℂ)),
      HasFDerivWithinAt
        (thetaMatrix : Matrix (Fin (T - M)) (Fin M) ℂ → Matrix (Fin (T - M)) (Fin M) ℂ)
        (fderiv ℝ thetaMatrix A) Set.univ A :=
    fun A _ => (contDiff_thetaMatrix.differentiable (by simp) A).hasFDerivAt.hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (matrixLebesgueMeasure (T - M) M) MeasurableSet.univ hderiv
    thetaMatrix_injective.injOn (fun W => f (thetaMatrixInv W))
  rw [image_thetaMatrix_univ, Measure.restrict_univ] at hcov
  rw [hcov]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  rw [absDet_fderiv_thetaMatrix hMT A, thetaMatrixInv_thetaMatrix A]

/-- **Proposition 1 (`prop:balltoG`) — complex-valued division form**: for any $M \le T$ and any
$f : \mathbb{C}^{(T-M) \times M} \to \mathbb{C}$,
$$\int_{\mathbb{C}^{(T-M)\times M}} \frac{f(\mathbf{A})}{\det(\mathbf{I}_M +
\mathbf{A}^{\mathrm{H}}\mathbf{A})^T}\,d\mathbf{A} =
\int_{\|\mathbf{W}\|_{\mathrm{op}} < 1} f(\Theta^{-1}(\mathbf{W}))\,d\mathbf{W}.$$ -/
theorem integral_thetaMatrix_complex_eq {M T : ℕ} (hMT : M ≤ T)
    (f : Matrix (Fin (T - M)) (Fin M) ℂ → ℂ) :
    ∫ A, f A / ((1 + Aᴴ * A).det ^ T) ∂(matrixLebesgueMeasure (T - M) M) =
      ∫ W in opUnitBall (T - M) M, f (thetaMatrixInv W) ∂(matrixLebesgueMeasure (T - M) M) := by
  rw [← integral_thetaMatrix_eq hMT f]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  have hP : ((1 : Matrix (Fin M) (Fin M) ℂ) + Aᴴ * A).PosDef :=
    posDef_one_add_conjTranspose_mul_self A
  have hdet_pos : 0 < (1 + Aᴴ * A).det.re := (RCLike.pos_iff.1 hP.det_pos).1
  have hdet_im : (1 + Aᴴ * A).det.im = 0 := (RCLike.pos_iff.1 hP.det_pos).2
  have hdet_eq : (1 + Aᴴ * A).det = ((1 + Aᴴ * A).det.re : ℂ) :=
    Complex.ext rfl hdet_im
  conv_lhs => rw [hdet_eq, ← Complex.ofReal_pow]
  rw [Complex.real_smul, Real.rpow_neg hdet_pos.le, Real.rpow_natCast, Complex.ofReal_inv,
    div_eq_inv_mul]

/-- **Proposition 1 (`prop:balltoG`) — Lebesgue integral form**: for any $M \le T$ and any
$f : \mathbb{C}^{(T-M) \times M} \to [0, \infty]$,
$$\int_{\mathbb{C}^{(T-M)\times M}} \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T}
f(\mathbf{A})\,d\mathbf{A} =
\int_{\|\mathbf{W}\|_{\mathrm{op}} < 1} f(\Theta^{-1}(\mathbf{W}))\,d\mathbf{W}.$$ -/
theorem lintegral_thetaMatrix_eq {M T : ℕ} (hMT : M ≤ T)
    (f : Matrix (Fin (T - M)) (Fin M) ℂ → ℝ≥0∞) :
    ∫⁻ A, ENNReal.ofReal (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))) * f A
        ∂(matrixLebesgueMeasure (T - M) M) =
      ∫⁻ W in opUnitBall (T - M) M, f (thetaMatrixInv W) ∂(matrixLebesgueMeasure (T - M) M) := by
  have : (matrixLebesgueMeasure (T - M) M).IsAddHaarMeasure :=
    isAddHaarMeasure_matrixLebesgueMeasure (T - M) M
  have hderiv : ∀ A ∈ (Set.univ : Set (Matrix (Fin (T - M)) (Fin M) ℂ)),
      HasFDerivWithinAt
        (thetaMatrix : Matrix (Fin (T - M)) (Fin M) ℂ → Matrix (Fin (T - M)) (Fin M) ℂ)
        (fderiv ℝ thetaMatrix A) Set.univ A :=
    fun A _ => (contDiff_thetaMatrix.differentiable (by simp) A).hasFDerivAt.hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (matrixLebesgueMeasure (T - M) M) MeasurableSet.univ hderiv
    thetaMatrix_injective.injOn (fun W => f (thetaMatrixInv W))
  rw [image_thetaMatrix_univ, Measure.restrict_univ] at hcov
  rw [hcov]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  rw [absDet_fderiv_thetaMatrix hMT A, thetaMatrixInv_thetaMatrix A]

/-- **Section 3.4 Statement Discrepancy (`lem:otrojacobian`)**: for $T = 2$, $M = 1$, and
$\mathbf{A} = \mathbf{I}_1 \in \mathbb{C}^{1 \times 1}$ with $\mathbf{W} = \Theta(\mathbf{A})$,
$|\det D\Theta(\mathbf{A})| = 1/4 \neq 4/9 =
\det(\mathbf{I}_1 + \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-2}$. -/
theorem erratum_lem_otrojacobian_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let W := thetaMatrix A
    |(fderiv ℝ (thetaMatrix : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) A).det| ≠
      ((1 + Wᴴ * W).det.re) ^ (-(2 : ℝ)) := by
  intro A W
  have hMT : (1 : ℕ) ≤ 2 := by omega
  have hA1 : (1 + Aᴴ * A).det.re = 2 := by
    simp [A]
    norm_num
  have hlhs : |(fderiv ℝ (thetaMatrix : Matrix (Fin 1) (Fin 1) ℂ →
      Matrix (Fin 1) (Fin 1) ℂ) A).det| = (1 / 4 : ℝ) := by
    have h := absDet_fderiv_thetaMatrix hMT A
    change |(fderiv ℝ (thetaMatrix : Matrix (Fin 1) (Fin 1) ℂ →
      Matrix (Fin 1) (Fin 1) ℂ) A).det| = ((1 + Aᴴ * A).det.re) ^ (-(2 : ℝ)) at h
    rw [h, hA1]
    norm_num
  have hsub : (1 - Wᴴ * W).det.re = (1 / 2 : ℝ) := by
    have hP : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + Aᴴ * A).PosDef :=
      posDef_one_add_conjTranspose_mul_self A
    have hrpow : matRpow (1 + Aᴴ * A) (-1 : ℝ) = (1 + Aᴴ * A) ^ (-1 : ℝ) := rfl
    have hval : ((1 + Aᴴ * A).det.re) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by
      rw [hA1]
      norm_num
    rw [one_sub_conjTranspose_thetaMatrix_mul_self A, hrpow, hP.posSemidef.det_rpow (-1 : ℝ)]
    simpa using hval
  have hWW : (Wᴴ * W) 0 0 = (1 / 2 : ℂ) := by
    have hP : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + Aᴴ * A).PosDef :=
      posDef_one_add_conjTranspose_mul_self A
    have hpos_sub : ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W).PosDef := by
      rw [one_sub_conjTranspose_thetaMatrix_mul_self A]
      exact posDef_matRpow hP (-1 : ℝ)
    have him : (1 - Wᴴ * W).det.im = 0 := (RCLike.pos_iff.1 hpos_sub.det_pos).2
    have hdetC : (1 - Wᴴ * W).det = (1 / 2 : ℂ) := by
      apply Complex.ext
      · simpa using hsub
      · simpa using him
    have h1 : (1 - Wᴴ * W).det = 1 - (Wᴴ * W) 0 0 := by
      simp
    rw [h1] at hdetC
    linear_combination -hdetC
  have hrhs : ((1 + Wᴴ * W).det.re) ^ (-(2 : ℝ)) = (4 / 9 : ℝ) := by
    have hdet : (1 + Wᴴ * W).det = (3 / 2 : ℂ) := by
      rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, hWW]
      norm_num
    rw [hdet]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2209_04172
