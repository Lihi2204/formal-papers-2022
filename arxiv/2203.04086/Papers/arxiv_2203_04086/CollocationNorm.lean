module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayatri Čaklović,
   "The infinity norm bounds and characteristic polynomial for high order RK matrices",
   arXiv:2203.04086 (v1), https://arxiv.org/abs/2203.04086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Topology.Algebra.Polynomial

/-!
# Collocation Matrices, Radau Rules on `[0, 1]`, and Infinity-Norm Reformulation

This module formalizes the Section 1–2 preliminaries of Gayatri Čaklović,
*The infinity norm bounds and characteristic polynomial for high order RK matrices*
(`arXiv:2203.04086v1`, https://arxiv.org/abs/2203.04086): the `L²([0, 1])` inner product and
integral Cauchy–Schwarz inequalities, unit-interval Legendre–Gauss–Radau quadrature rules,
collocation Runge–Kutta matrices with the Lagrange interpolation linear equivalence between
`Fin m → ℝ` and `Polynomial.degreeLT ℝ m`, and the matrix infinity operator norm lower bound and
polynomial-norm reformulation.

## Main declarations

* Unit-interval inner product and Cauchy–Schwarz:
  `unitIntervalInner`, `unitIntervalInner_comm`,
  `unitIntervalInner_self_nonneg`, `sq_integral_mul_le_integral_sq_mul`,
  `sq_abs_integral_poly_le_mul_integral_sq`,
  `sq_abs_integral_poly_le_mul_unitIntervalInner`.
* Unit-interval Legendre–Gauss–Radau quadrature:
  `lgrUnitNodes`, `lgrUnitRule`, `flgrUnitNodes`,
  `flgrUnitRule`, monotonicity/injectivity/interval localization, positivity,
  degree-`2M` exactness (`isExactOfDegree_lgrUnitRule`,
  `isExactOfDegree_flgrUnitRule`), interpolatory weight identification, and explicit
  `2`-point left Gauss–Radau nodes and weights (`lgrUnitNodes_one`,
  `lgrUnitRule_one_weights`).
* Collocation matrix and nodal polynomial equivalence:
  `collocationMatrix`, `collocation_matrix_eq`,
  `nodalPolyEquiv`, `collocationMatrix_mulVec_apply`,
  `collocationMatrix_mulVec_nodalPolyEquiv_symm`,
  `collocationMatrix_mulVec_eval_poly`.
* Matrix `ℓ^∞` operator norm, lower bound, and polynomial reformulation:
  `rowSumNorm_eq_linfty_opNorm`,
  `exists_norm_eq_one_norm_mulVec_eq`,
  `linfty_opNorm_eq_sSup_sphere`,
  `linfty_opNorm_collocationMatrix_eq_sup`,
  `abs_node_le_row_sum_collocationMatrix`,
  `abs_node_le_linfty_opNorm_collocationMatrix`,
  `node_le_linfty_opNorm_collocationMatrix`,
  `sup'_nodes_le_linfty_opNorm_collocationMatrix`,
  `last_node_le_linfty_opNorm_collocationMatrix`,
  `linfty_opNorm_collocationMatrix_le_iff_degreeLT`,
  `linfty_opNorm_collocationMatrix_le_one_iff_sup'`.

## Source correspondence

All references are to `main.tex` (`arXiv:2203.04086v1`):

*  (lines 51–56): `unitIntervalInner`,
  `unitIntervalInner_comm`, `unitIntervalInner_self_nonneg`.
* Line 64 ( specialization to Radau): `lgrUnitNodes`,
  `lgrUnitRule`, `flgrUnitNodes`,
  `flgrUnitRule`, `isExactOfDegree_lgrUnitRule`,
  `isExactOfDegree_flgrUnitRule`.
*  and matrix-vector polynomial map (lines 68–96):
  `collocationMatrix`, `collocation_matrix_eq`,
  `nodalPolyEquiv`, `collocationMatrix_mulVec_apply`,
  `collocationMatrix_mulVec_nodalPolyEquiv_symm`,
  `collocationMatrix_mulVec_eval_poly`.
*  and row-sum lower bound (lines 98–113):
  `rowSumNorm_eq_linfty_opNorm`,
  `exists_norm_eq_one_norm_mulVec_eq`,
  `linfty_opNorm_eq_sSup_sphere`,
  `linfty_opNorm_collocationMatrix_eq_sup`,
  `abs_node_le_row_sum_collocationMatrix`,
  `abs_node_le_linfty_opNorm_collocationMatrix`,
  `node_le_linfty_opNorm_collocationMatrix`,
  `sup'_nodes_le_linfty_opNorm_collocationMatrix`,
  `last_node_le_linfty_opNorm_collocationMatrix`.
*  (lines 115–122):
  `linfty_opNorm_collocationMatrix_le_iff_degreeLT`,
  `linfty_opNorm_collocationMatrix_le_one_iff_sup'`.
*  (lines 125–131): `sq_integral_mul_le_integral_sq_mul`,
  `sq_abs_integral_poly_le_mul_integral_sq`,
  `sq_abs_integral_poly_le_mul_unitIntervalInner`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_04086

open scoped Polynomial
open Quadrature ButcherTableau

/-! ### Unit-Interval Inner Product and Integral Cauchy–Schwarz -/

section InnerProductAndCauchySchwarz

/-- The `L²([0, 1])` inner product `⟨f, g⟩ = ∫₀¹ f(s) g(s) ds`. -/
noncomputable def unitIntervalInner (f g : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, f s * g s

theorem unitIntervalInner_def :
    unitIntervalInner = fun f g ↦ ∫ s in (0 : ℝ)..1, f s * g s := by rfl

@[simp, grind =]
theorem unitIntervalInner_apply (f g : ℝ → ℝ) :
    unitIntervalInner f g = ∫ s in (0 : ℝ)..1, f s * g s := by rfl

/-- Symmetry of `unitIntervalInner`. -/
theorem unitIntervalInner_comm (f g : ℝ → ℝ) :
    unitIntervalInner f g = unitIntervalInner g f := by
  simp only [unitIntervalInner_apply, mul_comm]

/-- Nonnegativity of `unitIntervalInner f f` for functions continuous on `[0, 1]`. -/
theorem unitIntervalInner_self_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    0 ≤ unitIntervalInner f f := by
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume 0 1 :=
    continuousOn_const.intervalIntegrable_of_Icc zero_le_one
  rw [unitIntervalInner_apply]
  simpa using intervalIntegral.integral_mono_on zero_le_one hint0
    ((hf.mul hf).intervalIntegrable_of_Icc zero_le_one) fun s _ ↦ mul_self_nonneg (f s)

/-- Integral Cauchy–Schwarz inequality on `[0, c]` (`0 ≤ c`) for functions continuous on
`[0, c]`: `(∫₀ᶜ f g)² ≤ (∫₀ᶜ f²) (∫₀ᶜ g²)`. -/
theorem sq_integral_mul_le_integral_sq_mul {f g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) c)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) c)) :
    (∫ s in (0 : ℝ)..c, f s * g s) ^ 2 ≤
      (∫ s in (0 : ℝ)..c, f s ^ 2) * (∫ s in (0 : ℝ)..c, g s ^ 2) := by
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume 0 c :=
    continuousOn_const.intervalIntegrable_of_Icc hc
  have hint_ff : IntervalIntegrable (fun s ↦ f s ^ 2) MeasureTheory.volume 0 c :=
    (hf.pow 2).intervalIntegrable_of_Icc hc
  have hint_fg : IntervalIntegrable (fun s ↦ f s * g s) MeasureTheory.volume 0 c :=
    (hf.mul hg).intervalIntegrable_of_Icc hc
  have hint_gg : IntervalIntegrable (fun s ↦ g s ^ 2) MeasureTheory.volume 0 c :=
    (hg.pow 2).intervalIntegrable_of_Icc hc
  set Iff : ℝ := ∫ s in (0 : ℝ)..c, f s ^ 2
  set Ifg : ℝ := ∫ s in (0 : ℝ)..c, f s * g s
  set Igg : ℝ := ∫ s in (0 : ℝ)..c, g s ^ 2
  have hIgg_nonneg : 0 ≤ Igg := by
    simpa [Igg] using intervalIntegral.integral_mono_on hc hint0 hint_gg
      fun s _ ↦ sq_nonneg (g s)
  have hquad : ∀ α : ℝ, 0 ≤ Iff - 2 * α * Ifg + α ^ 2 * Igg := fun α ↦ by
    have hcont : ContinuousOn (fun s ↦ (f s - α * g s) ^ 2) (Set.Icc (0 : ℝ) c) :=
      (hf.sub (continuousOn_const.mul hg)).pow 2
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..c, (f s - α * g s) ^ 2 := by
      simpa using intervalIntegral.integral_mono_on hc hint0
        (hcont.intervalIntegrable_of_Icc hc) fun s _ ↦ sq_nonneg _
    have hexpand : (fun s ↦ (f s - α * g s) ^ 2) =
        fun s ↦ f s ^ 2 - (2 * α * (f s * g s)) + α ^ 2 * g s ^ 2 := by
      ext s; ring
    have hint_sub : IntervalIntegrable (fun s ↦ f s ^ 2 - 2 * α * (f s * g s))
        MeasureTheory.volume 0 c := hint_ff.sub (hint_fg.const_mul (2 * α))
    rw [hexpand, intervalIntegral.integral_add hint_sub (hint_gg.const_mul (α ^ 2)),
      intervalIntegral.integral_sub hint_ff (hint_fg.const_mul (2 * α)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases hIgg_nonneg.eq_or_lt with h0 | hpos
  · have hIfg_zero : Ifg = 0 := by
      by_contra hne
      have hbad := hquad ((Iff + 1) / (2 * Ifg))
      rw [← h0, mul_zero, add_zero] at hbad
      have hcancel : 2 * ((Iff + 1) / (2 * Ifg)) * Ifg = Iff + 1 := by
        field_simp [hne]
      linarith
    rw [hIfg_zero, ← h0]; norm_num
  · have hmin := hquad (Ifg / Igg)
    have hsimp : Iff - 2 * (Ifg / Igg) * Ifg + (Ifg / Igg) ^ 2 * Igg = Iff - Ifg ^ 2 / Igg := by
      field_simp [hpos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hpos] at hmin
    exact hmin

/-- Polynomial integral Cauchy–Schwarz estimate on `[0, c]` (`0 ≤ c`):
`|∫₀ᶜ p(s) ds|² ≤ c ∫₀ᶜ p(s)² ds`. -/
theorem sq_abs_integral_poly_le_mul_integral_sq (p : ℝ[X]) {c : ℝ} (hc : 0 ≤ c) :
    |∫ s in (0 : ℝ)..c, p.eval s| ^ 2 ≤ c * ∫ s in (0 : ℝ)..c, p.eval s ^ 2 := by
  have hcs := sq_integral_mul_le_integral_sq_mul hc p.continuous.continuousOn
    (continuousOn_const (c := (1 : ℝ)))
  have h1 : ∫ s in (0 : ℝ)..c, (1 : ℝ) ^ 2 = c := by simp
  simp only [mul_one, h1] at hcs
  rw [sq_abs, mul_comm c]
  exact hcs

/-- Polynomial integral Cauchy–Schwarz estimate bounded by the full unit-interval inner product
for `c ∈ [0, 1]`: `|∫₀ᶜ p(s) ds|² ≤ c * ⟨p, p⟩`. -/
theorem sq_abs_integral_poly_le_mul_unitIntervalInner (p : ℝ[X]) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |∫ s in (0 : ℝ)..c, p.eval s| ^ 2 ≤
      c * unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) := by
  refine (sq_abs_integral_poly_le_mul_integral_sq p hc.1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hc.1
  rw [unitIntervalInner_apply]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (f := fun s : ℝ ↦ p.eval s ^ 2) (a := (0 : ℝ)) (b := c) (c := 1)
    ((p.continuous.pow 2).intervalIntegrable 0 c)
    ((p.continuous.pow 2).intervalIntegrable c 1)
  have htail : 0 ≤ ∫ s in c..1, p.eval s ^ 2 := by
    have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume c 1 :=
      continuousOn_const.intervalIntegrable_of_Icc hc.2
    simpa using intervalIntegral.integral_mono_on hc.2 hint0
      ((p.continuous.pow 2).intervalIntegrable c 1) fun s _ ↦ sq_nonneg (p.eval s)
  have hsq : (fun s : ℝ ↦ p.eval s ^ 2) = fun s : ℝ ↦ p.eval s * p.eval s := by
    ext s; ring
  rw [← hsq, ← hsplit]
  linarith

end InnerProductAndCauchySchwarz

/-! ### Unit-Interval Legendre–Gauss–Radau Quadrature Rules -/

section UnitGaussRadau

private theorem isExactOfDegree_unit_of_symm {M d : ℕ} (Q : UnitRule (M + 1))
    {ξ w : Fin (M + 1) → ℝ}
    (hnodes : ∀ j : Fin (M + 1), Q.nodes j = (1 + ξ j) / 2)
    (hweights : ∀ j : Fin (M + 1), Q.weights j = w j / 2)
    (hexact : ∀ q : ℝ[X], q.natDegree ≤ d →
      ∫ x in (-1 : ℝ)..1, q.eval x = ∑ j : Fin (M + 1), w j * q.eval (ξ j)) :
    Q.IsExactOfDegree d := by
  intro p hp
  let aff : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  let q : ℝ[X] := p.comp aff
  have haff_deg : aff.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hq_deg : q.natDegree ≤ d :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans
      (by simpa using hp)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval ((1 + x) / 2) := fun x ↦ by
    simp only [q, aff, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    congr 1; ring
  have hcov := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ p.eval t) (1 / 2 : ℝ) (1 / 2 : ℝ)
  have h0 : (1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 0 := by norm_num
  have h1 : (1 / 2 : ℝ) * (1 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h0, h1, smul_eq_mul] at hcov
  have hsum : Q.eval (fun t ↦ p.eval t) =
      (1 / 2 : ℝ) * ∑ j : Fin (M + 1), w j * q.eval (ξ j) := by
    rw [UnitRule.eval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, hweights j, hnodes j, hq_eval]
    ring
  rw [hsum, ← hexact q hq_deg, ← hcov]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [hq_eval]
  congr 1
  ring

/-- The `(M + 1)` left Legendre–Gauss–Radau nodes shifted to `[0, 1)`. -/
noncomputable def lgrUnitNodes (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  (1 + lgrNode (M + 1) j) / 2

theorem lgrUnitNodes_def (M : ℕ) :
    lgrUnitNodes M = fun j ↦ (1 + lgrNode (M + 1) j) / 2 := by rfl

@[simp, grind =]
theorem lgrUnitNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    lgrUnitNodes M j = (1 + lgrNode (M + 1) j) / 2 := by rfl

/-- The `(M + 1)`-point left Legendre–Gauss–Radau unit quadrature rule on `[0, 1]`. -/
noncomputable def lgrUnitRule (M : ℕ) : UnitRule (M + 1) where
  nodes := lgrUnitNodes M
  weights j := lgrWeight (M + 1) j / 2

theorem lgrUnitRule_def (M : ℕ) :
    lgrUnitRule M = ⟨lgrUnitNodes M, fun j ↦ lgrWeight (M + 1) j / 2⟩ := by rfl

@[simp, grind =]
theorem lgrUnitRule_nodes (M : ℕ) : (lgrUnitRule M).nodes = lgrUnitNodes M := by rfl

@[simp, grind =]
theorem lgrUnitRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (lgrUnitRule M).weights j = lgrWeight (M + 1) j / 2 := by rfl

/-- The `(M + 1)` flipped Legendre–Gauss–Radau nodes shifted to `(0, 1]`. -/
noncomputable def flgrUnitNodes (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  (1 + flgrNode (M + 1) j) / 2

theorem flgrUnitNodes_def (M : ℕ) :
    flgrUnitNodes M = fun j ↦ (1 + flgrNode (M + 1) j) / 2 := by rfl

@[simp, grind =]
theorem flgrUnitNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    flgrUnitNodes M j = (1 + flgrNode (M + 1) j) / 2 := by rfl

/-- The `(M + 1)`-point flipped Legendre–Gauss–Radau unit quadrature rule on `[0, 1]`. -/
noncomputable def flgrUnitRule (M : ℕ) : UnitRule (M + 1) where
  nodes := flgrUnitNodes M
  weights j := flgrWeight (M + 1) j / 2

theorem flgrUnitRule_def (M : ℕ) :
    flgrUnitRule M = ⟨flgrUnitNodes M, fun j ↦ flgrWeight (M + 1) j / 2⟩ := by rfl

@[simp, grind =]
theorem flgrUnitRule_nodes (M : ℕ) : (flgrUnitRule M).nodes = flgrUnitNodes M := by rfl

@[simp, grind =]
theorem flgrUnitRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (flgrUnitRule M).weights j = flgrWeight (M + 1) j / 2 := by rfl

/-- The left Legendre–Gauss–Radau nodes on `[0, 1]` are strictly increasing. -/
theorem strictMono_lgrUnitNodes (M : ℕ) : StrictMono (lgrUnitNodes M) := fun i j hij ↦ by
  simp only [lgrUnitNodes_apply]
  linarith [strictMono_lgrNode (M + 1) hij]

/-- The left Legendre–Gauss–Radau nodes on `[0, 1]` are pairwise distinct. -/
theorem injective_lgrUnitNodes (M : ℕ) : Function.Injective (lgrUnitNodes M) :=
  (strictMono_lgrUnitNodes M).injective

/-- The initial left Legendre–Gauss–Radau node on `[0, 1]` is `0`. -/
theorem lgrUnitNodes_zero (M : ℕ) : lgrUnitNodes M 0 = 0 := by
  simp [lgrUnitNodes_apply]

/-- Every left Legendre–Gauss–Radau node on `[0, 1]` lies in `[0, 1)`. -/
theorem lgrUnitNodes_mem_Ico (M : ℕ) (j : Fin (M + 1)) :
    lgrUnitNodes M j ∈ Set.Ico (0 : ℝ) 1 := by
  have hmem := lgrNode_mem_Ico (M + 1) j
  rw [lgrUnitNodes_apply]
  refine ⟨?_, ?_⟩ <;> linarith [hmem.1, hmem.2]

/-- Every node of `lgrUnitRule M` lies in `[0, 1]`. -/
theorem isInUnitInterval_lgrUnitRule (M : ℕ) : (lgrUnitRule M).IsInUnitInterval :=
  fun j ↦ Set.Ico_subset_Icc_self (lgrUnitNodes_mem_Ico M j)

/-- Every quadrature weight of `lgrUnitRule M` is strictly positive. -/
theorem isPositive_lgrUnitRule (M : ℕ) : (lgrUnitRule M).IsPositive :=
  fun j ↦ half_pos (lgrWeight_pos (M + 1) j)

/-- The `(M + 1)`-point left Legendre–Gauss–Radau rule on `[0, 1]` is exact of degree `2 * M`. -/
theorem isExactOfDegree_lgrUnitRule (M : ℕ) : (lgrUnitRule M).IsExactOfDegree (2 * M) :=
  isExactOfDegree_unit_of_symm (lgrUnitRule M) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ hq ↦ integral_poly_eq_sum_lgrWeight M hq

/-- `lgrUnitRule M` agrees with the interpolatory unit quadrature rule on `lgrUnitNodes M`. -/
theorem lgrUnitRule_eq_interpolatoryUnitRule (M : ℕ) :
    lgrUnitRule M = interpolatoryUnitRule (lgrUnitNodes M) :=
  eq_interpolatoryUnitRule_of_isExactOfDegree (injective_lgrUnitNodes M)
    ((isExactOfDegree_lgrUnitRule M).mono (by omega))

/-- The flipped Legendre–Gauss–Radau nodes on `[0, 1]` are strictly increasing. -/
theorem strictMono_flgrUnitNodes (M : ℕ) : StrictMono (flgrUnitNodes M) := fun i j hij ↦ by
  simp only [flgrUnitNodes_apply]
  linarith [strictMono_flgrNode (M + 1) hij]

/-- The flipped Legendre–Gauss–Radau nodes on `[0, 1]` are pairwise distinct. -/
theorem injective_flgrUnitNodes (M : ℕ) : Function.Injective (flgrUnitNodes M) :=
  (strictMono_flgrUnitNodes M).injective

/-- The final flipped Legendre–Gauss–Radau node on `[0, 1]` is `1`. -/
theorem flgrUnitNodes_last (M : ℕ) : flgrUnitNodes M (Fin.last M) = 1 := by
  simp [flgrUnitNodes_apply]

/-- Every flipped Legendre–Gauss–Radau node on `[0, 1]` lies in `(0, 1]`. -/
theorem flgrUnitNodes_mem_Ioc (M : ℕ) (j : Fin (M + 1)) :
    flgrUnitNodes M j ∈ Set.Ioc (0 : ℝ) 1 := by
  have hmem := flgrNode_mem_Ioc (M + 1) j
  rw [flgrUnitNodes_apply]
  refine ⟨?_, ?_⟩ <;> linarith [hmem.1, hmem.2]

/-- Every node of `flgrUnitRule M` lies in `[0, 1]`. -/
theorem isInUnitInterval_flgrUnitRule (M : ℕ) : (flgrUnitRule M).IsInUnitInterval :=
  fun j ↦ Set.Ioc_subset_Icc_self (flgrUnitNodes_mem_Ioc M j)

/-- Every quadrature weight of `flgrUnitRule M` is strictly positive. -/
theorem isPositive_flgrUnitRule (M : ℕ) : (flgrUnitRule M).IsPositive :=
  fun j ↦ half_pos (flgrWeight_pos (M + 1) j)

/-- The `(M + 1)`-point flipped Legendre–Gauss–Radau rule on `[0, 1]` is exact of degree
`2 * M`. -/
theorem isExactOfDegree_flgrUnitRule (M : ℕ) : (flgrUnitRule M).IsExactOfDegree (2 * M) :=
  isExactOfDegree_unit_of_symm (flgrUnitRule M) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ hq ↦ integral_poly_eq_sum_flgrWeight M hq

/-- `flgrUnitRule M` agrees with the interpolatory unit quadrature rule on `flgrUnitNodes M`. -/
theorem flgrUnitRule_eq_interpolatoryUnitRule (M : ℕ) :
    flgrUnitRule M = interpolatoryUnitRule (flgrUnitNodes M) :=
  eq_interpolatoryUnitRule_of_isExactOfDegree (injective_flgrUnitNodes M)
    ((isExactOfDegree_flgrUnitRule M).mono (by omega))

/-- Explicit `2`-point (`M = 1`) left Legendre–Gauss–Radau nodes on `[0, 1]`: `![0, 2 / 3]`. -/
theorem lgrUnitNodes_one : lgrUnitNodes 1 = ![(0 : ℝ), 2 / 3] := by
  ext j
  fin_cases j
  · simp [lgrUnitNodes_apply]
  · simp [lgrUnitNodes_apply, lgrNode_two.2]; norm_num

/-- Explicit `2`-point (`M = 1`) left Legendre–Gauss–Radau weights on `[0, 1]`:
`![1 / 4, 3 / 4]`. -/
theorem lgrUnitRule_one_weights : (lgrUnitRule 1).weights = ![(1 / 4 : ℝ), 3 / 4] := by
  ext j
  fin_cases j
  · simp [lgrUnitRule_weights, lgrWeight_two.1]; norm_num
  · simp [lgrUnitRule_weights, lgrWeight_two.2]; norm_num

end UnitGaussRadau

/-! ### Collocation Matrix and Nodal Polynomial Equivalence -/

section CollocationMatrixAndEquiv

open scoped Matrix

/-- The `m × m` collocation Runge–Kutta matrix `A_{ij} = ∫₀^{t_i} ℓ_j(s) ds` associated with
nodes `t : Fin m → ℝ`. -/
noncomputable def collocationMatrix {m : ℕ} (t : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t i, (Lagrange.basis Finset.univ t j).eval s

theorem collocationMatrix_def {m : ℕ} (t : Fin m → ℝ) :
    collocationMatrix t =
      Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t i, (Lagrange.basis Finset.univ t j).eval s := by rfl

@[simp, grind =]
theorem collocationMatrix_apply {m : ℕ} (t : Fin m → ℝ) (i j : Fin m) :
    collocationMatrix t i j = ∫ s in (0 : ℝ)..t i, (Lagrange.basis Finset.univ t j).eval s := by rfl

/-- The matrix of `ButcherTableau.collocation t` coincides with `collocationMatrix t`. -/
@[simp, grind =]
theorem collocation_matrix_eq {M : ℕ} (t : Fin (M + 1) → ℝ) :
    (collocation t).matrix = collocationMatrix t := by rfl

/-- The Lagrange interpolation linear equivalence `(Fin m → ℝ) ≃ₗ[ℝ] Polynomial.degreeLT ℝ m`
mapping `x` to `Lagrange.interpolate Finset.univ t x` and `p` to `fun i ↦ p.eval (t i)` for
pairwise distinct nodes `t : Fin m → ℝ`. -/
noncomputable def nodalPolyEquiv {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t) :
    (Fin m → ℝ) ≃ₗ[ℝ] Polynomial.degreeLT ℝ m where
  toFun x := ⟨Lagrange.interpolate Finset.univ t x, by
    have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) x ht.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    exact Polynomial.mem_degreeLT.mpr hdeg⟩
  map_add' x y := Subtype.ext (map_add (Lagrange.interpolate Finset.univ t) x y)
  map_smul' c x := Subtype.ext (map_smul (Lagrange.interpolate Finset.univ t) c x)
  invFun p i := (p : ℝ[X]).eval (t i)
  left_inv x := by
    ext i
    exact Lagrange.eval_interpolate_at_node x ht.injOn (Finset.mem_univ i)
  right_inv p := by
    ext1
    have hdeg : (p : ℝ[X]).degree < ((Finset.univ : Finset (Fin m)).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.mem_degreeLT.mp p.2
    exact (Lagrange.eq_interpolate ht.injOn hdeg).symm

theorem nodalPolyEquiv_def {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t) (x : Fin m → ℝ) :
    nodalPolyEquiv ht x = ⟨Lagrange.interpolate Finset.univ t x, by
      have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) x ht.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hdeg
      exact Polynomial.mem_degreeLT.mpr hdeg⟩ := by rfl

@[simp]
theorem nodalPolyEquiv_apply_coe {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    (x : Fin m → ℝ) :
    (nodalPolyEquiv ht x : ℝ[X]) = Lagrange.interpolate Finset.univ t x := by rfl

@[simp]
theorem nodalPolyEquiv_symm_apply {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    (p : Polynomial.degreeLT ℝ m) (i : Fin m) :
    (nodalPolyEquiv ht).symm p i = (p : ℝ[X]).eval (t i) := by rfl

/-- Componentwise matrix-vector action of `collocationMatrix t`:
`(collocationMatrix t *ᵥ x) i = ∫₀^{t_i} (Lagrange.interpolate Finset.univ t x)(s) ds`. -/
theorem collocationMatrix_mulVec_apply {m : ℕ} (t : Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    (collocationMatrix t *ᵥ x) i =
      ∫ s in (0 : ℝ)..t i, (Lagrange.interpolate Finset.univ t x).eval s := by
  calc
    (collocationMatrix t *ᵥ x) i
        = ∑ j : Fin m,
            (∫ s in (0 : ℝ)..t i, (Lagrange.basis Finset.univ t j).eval s) * x j := rfl
    _ = ∑ j : Fin m,
          ∫ s in (0 : ℝ)..t i, (Lagrange.basis Finset.univ t j).eval s * x j :=
          Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_mul_const _ _).symm
    _ = ∫ s in (0 : ℝ)..t i,
          ∑ j : Fin m, (Lagrange.basis Finset.univ t j).eval s * x j := by
          refine (intervalIntegral.integral_finsetSum fun j _ ↦ ?_).symm
          exact ((Lagrange.basis Finset.univ t j).continuous.mul
            continuous_const).intervalIntegrable 0 (t i)
    _ = ∫ s in (0 : ℝ)..t i, (Lagrange.interpolate Finset.univ t x).eval s := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, mul_comm]

/-- Matrix-vector action of `collocationMatrix t` on the nodal evaluation of a polynomial
`p : Polynomial.degreeLT ℝ m`. -/
theorem collocationMatrix_mulVec_nodalPolyEquiv_symm {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (p : Polynomial.degreeLT ℝ m) (i : Fin m) :
    (collocationMatrix t *ᵥ (nodalPolyEquiv ht).symm p) i =
      ∫ s in (0 : ℝ)..t i, (p : ℝ[X]).eval s := by
  rw [collocationMatrix_mulVec_apply]
  have hp : Lagrange.interpolate Finset.univ t ((nodalPolyEquiv ht).symm p) = (p : ℝ[X]) := by
    rw [← nodalPolyEquiv_apply_coe ht ((nodalPolyEquiv ht).symm p),
      LinearEquiv.apply_symm_apply]
  rw [hp]

/-- Matrix-vector action of `collocationMatrix t` on the nodal evaluation `fun j ↦ p.eval (t j)`
for any `p ∈ Polynomial.degreeLT ℝ m`. -/
theorem collocationMatrix_mulVec_eval_poly {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ m) (i : Fin m) :
    (collocationMatrix t *ᵥ fun j ↦ p.eval (t j)) i = ∫ s in (0 : ℝ)..t i, p.eval s :=
  collocationMatrix_mulVec_nodalPolyEquiv_symm ht ⟨p, hp⟩ i

end CollocationMatrixAndEquiv

/-! ### Matrix Infinity Operator Norm, Lower Bound, and Polynomial Norm Reformulation -/

section MatrixInfNorm

open scoped Matrix Matrix.Norms.Operator

private lemma linfty_opNorm_eq_sup' {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ∑ j : Fin m, |A i j| := by
  rw [Matrix.linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcomp := Finset.apply_sup'_eq_sup'_comp (s := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty (f := fun i : Fin m ↦ ∑ j : Fin m, ‖A i j‖₊)
    NNReal.toReal (fun _ _ ↦ rfl)
  rw [hcomp]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  ext i
  simp [NNReal.coe_sum, Real.norm_eq_abs]

private lemma pi_norm_eq_sup' {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ |v i| := by
  rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcomp := Finset.apply_sup'_eq_sup'_comp (s := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty (f := fun i : Fin m ↦ ‖v i‖₊)
    NNReal.toReal (fun _ _ ↦ rfl)
  rw [hcomp]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  ext i
  simp [Real.norm_eq_abs]

/-- `T.rowSumNorm` coincides with the `L^∞` operator norm `‖T.matrix‖`. -/
@[simp, grind =]
theorem rowSumNorm_eq_linfty_opNorm {s : ℕ} (T : ButcherTableau s) : T.rowSumNorm = ‖T.matrix‖ := by
  rw [rowSumNorm_def, Matrix.linfty_opNorm_def]

/-- Attainment of the `L^∞` operator norm on the unit sphere `{x | ‖x‖ = 1}` for nonempty square
real matrices. -/
theorem exists_norm_eq_one_norm_mulVec_eq {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    ∃ x : Fin m → ℝ, ‖x‖ = 1 ∧ ‖A *ᵥ x‖ = ‖A‖ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i : Fin m ↦ ∑ j : Fin m, |A i j|
  rw [← linfty_opNorm_eq_sup' A] at hi₀
  let x : Fin m → ℝ := fun j ↦ if 0 ≤ A i₀ j then 1 else -1
  have hx_abs : ∀ j : Fin m, |x j| = 1 := fun j ↦ by
    dsimp only [x]; split_ifs <;> norm_num
  have hx_norm : ‖x‖ = 1 := by
    rw [pi_norm_eq_sup']
    simp_rw [hx_abs]
    exact Finset.sup'_const Finset.univ_nonempty 1
  have hmul : (A *ᵥ x) i₀ = ‖A‖ := by
    rw [hi₀]
    change ∑ j : Fin m, A i₀ j * x j = ∑ j : Fin m, |A i₀ j|
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [x]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h
      rw [mul_neg_one, abs_of_neg h]
  refine ⟨x, hx_norm, le_antisymm ?_ ?_⟩
  · simpa [hx_norm] using Matrix.linfty_opNorm_mulVec A x
  · calc
      ‖A‖ = ‖(A *ᵥ x) i₀‖ := by rw [hmul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg A)]
      _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm (A *ᵥ x) i₀

/-- Variational sphere characterization of the `L^∞` operator norm:
`‖A‖ = sSup ((fun x ↦ ‖A *ᵥ x‖) '' {x | ‖x‖ = 1})`. -/
theorem linfty_opNorm_eq_sSup_sphere {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ = sSup ((fun x : Fin m → ℝ ↦ ‖A *ᵥ x‖) '' {x | ‖x‖ = 1}) := by
  obtain ⟨x₀, hx₀_norm, hx₀_eq⟩ := exists_norm_eq_one_norm_mulVec_eq A
  have hbdd : BddAbove ((fun x : Fin m → ℝ ↦ ‖A *ᵥ x‖) '' {x | ‖x‖ = 1}) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa [Set.mem_ofPred_eq.mp hx] using Matrix.linfty_opNorm_mulVec A x
  refine le_antisymm ?_ ?_
  · rw [← hx₀_eq]
    exact le_csSup hbdd ⟨x₀, hx₀_norm, rfl⟩
  · refine csSup_le ⟨‖A *ᵥ x₀‖, x₀, hx₀_norm, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [Set.mem_ofPred_eq.mp hx] using Matrix.linfty_opNorm_mulVec A x

/-- Explicit maximum row-sum formula for `‖collocationMatrix t‖` on `Fin (M + 1)`. -/
theorem linfty_opNorm_collocationMatrix_eq_sup {M : ℕ} (t : Fin (M + 1) → ℝ) :
    ‖collocationMatrix t‖ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ∑ j : Fin (M + 1), |∫ s in (0 : ℝ)..t i, (Lagrange.basis Finset.univ t j).eval s| := by
  rw [linfty_opNorm_eq_sup']
  rfl

/-- Row-sum lower bound for `collocationMatrix t`: `|t i| ≤ ∑ j, |collocationMatrix t i j|`. -/
theorem abs_node_le_row_sum_collocationMatrix {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (i : Fin m) :
    |t i| ≤ ∑ j : Fin m, |collocationMatrix t i j| := by
  have hbasis : ∑ j : Fin m, Lagrange.basis Finset.univ t j = 1 :=
    Lagrange.sum_basis ht.injOn ⟨i, Finset.mem_univ i⟩
  have hrow : t i = ∑ j : Fin m, collocationMatrix t i j := by
    have hone : t i = ∫ _ in (0 : ℝ)..t i, (1 : ℝ) := by simp
    rw [hone]
    have hfun : (fun _ : ℝ ↦ (1 : ℝ)) =
        fun s : ℝ ↦ ∑ j : Fin m, (Lagrange.basis Finset.univ t j).eval s := by
      ext s
      rw [← Polynomial.eval_finsetSum, hbasis, Polynomial.eval_one]
    rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
      (Lagrange.basis Finset.univ t j).continuous.intervalIntegrable 0 (t i)]
    rfl
  rw [hrow]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Node-wise lower bound on the `L^∞` operator norm: `|t i| ≤ ‖collocationMatrix t‖`. -/
theorem abs_node_le_linfty_opNorm_collocationMatrix {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (i : Fin m) :
    |t i| ≤ ‖collocationMatrix t‖ := by
  refine (abs_node_le_row_sum_collocationMatrix ht i).trans ?_
  have hle : ((∑ j : Fin m, ‖collocationMatrix t i j‖₊ : NNReal) : ℝ) ≤
      ↑(Finset.univ.sup fun k : Fin m ↦ ∑ j : Fin m, ‖collocationMatrix t k j‖₊) :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin m ↦ ∑ j : Fin m, ‖collocationMatrix t k j‖₊)
        (Finset.mem_univ i))
  rw [Matrix.linfty_opNorm_def]
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using hle

/-- Signed node lower bound on the `L^∞` operator norm: `t i ≤ ‖collocationMatrix t‖`. -/
theorem node_le_linfty_opNorm_collocationMatrix {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (i : Fin m) :
    t i ≤ ‖collocationMatrix t‖ :=
  (le_abs_self (t i)).trans (abs_node_le_linfty_opNorm_collocationMatrix ht i)

/-- Maximum node lower bound on the `L^∞` operator norm for `M + 1` pairwise distinct nodes. -/
theorem sup'_nodes_le_linfty_opNorm_collocationMatrix {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : Function.Injective t) :
    Finset.univ.sup' Finset.univ_nonempty t ≤ ‖collocationMatrix t‖ :=
  Finset.sup'_le _ _ fun i _ ↦ node_le_linfty_opNorm_collocationMatrix ht i

/-- Final node lower bound: `t (Fin.last M) ≤ ‖collocationMatrix t‖`. -/
theorem last_node_le_linfty_opNorm_collocationMatrix {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : Function.Injective t) :
    t (Fin.last M) ≤ ‖collocationMatrix t‖ :=
  node_le_linfty_opNorm_collocationMatrix ht (Fin.last M)

/-- Polynomial-norm characterization of `‖collocationMatrix t‖ ≤ C` (`0 ≤ C`) over
`Polynomial.degreeLT ℝ m`. -/
theorem linfty_opNorm_collocationMatrix_le_iff_degreeLT {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : Function.Injective t) {C : ℝ} (hC : 0 ≤ C) :
    ‖collocationMatrix t‖ ≤ C ↔
      ∀ p ∈ Polynomial.degreeLT ℝ m,
        ‖fun i : Fin m ↦ p.eval (t i)‖ = 1 →
        ∀ i : Fin m, |∫ s in (0 : ℝ)..t i, p.eval s| ≤ C := by
  constructor
  · intro hnorm p hp hpx i
    let x : Fin m → ℝ := fun j ↦ p.eval (t j)
    rw [← collocationMatrix_mulVec_eval_poly ht hp i, ← Real.norm_eq_abs]
    calc
      ‖(collocationMatrix t *ᵥ x) i‖ ≤ ‖collocationMatrix t *ᵥ x‖ := norm_le_pi_norm _ i
      _ ≤ ‖collocationMatrix t‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec _ _
      _ = ‖collocationMatrix t‖ := by rw [hpx, mul_one]
      _ ≤ C := hnorm
  · intro hpoly
    obtain ⟨x, hx_norm, hx_eq⟩ := exists_norm_eq_one_norm_mulVec_eq (collocationMatrix t)
    let p : ℝ[X] := (nodalPolyEquiv ht x : ℝ[X])
    have hp : p ∈ Polynomial.degreeLT ℝ m := (nodalPolyEquiv ht x).2
    have hpx : (fun i : Fin m ↦ p.eval (t i)) = x := by
      ext i
      exact Lagrange.eval_interpolate_at_node x ht.injOn (Finset.mem_univ i)
    have hp_norm : ‖fun i : Fin m ↦ p.eval (t i)‖ = 1 := by rwa [hpx]
    rw [← hx_eq, pi_norm_le_iff_of_nonneg hC]
    intro i
    rw [Real.norm_eq_abs, collocationMatrix_mulVec_apply]
    exact hpoly p hp hp_norm i

/-- Polynomial supremum-norm reformulation of `‖collocationMatrix t‖ ≤ 1` for `M + 1` pairwise
distinct nodes. -/
theorem linfty_opNorm_collocationMatrix_le_one_iff_sup' {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : Function.Injective t) :
    ‖collocationMatrix t‖ ≤ 1 ↔
      ∀ p ∈ Polynomial.degreeLT ℝ (M + 1),
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.eval (t i)|) = 1 →
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |∫ s in (0 : ℝ)..t i, p.eval s|) ≤ 1 := by
  rw [linfty_opNorm_collocationMatrix_le_iff_degreeLT ht zero_le_one]
  refine forall₂_congr fun p _ ↦ ?_
  rw [pi_norm_eq_sup', Finset.sup'_le_iff]
  refine imp_congr_right fun _ ↦ ?_
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩

end MatrixInfNorm

end Papers.arxiv_2203_04086
