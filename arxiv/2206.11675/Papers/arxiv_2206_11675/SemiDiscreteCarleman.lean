module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Papers.arxiv_2206_11675.SemiDiscreteBoundary

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Discrete Sobolev Embedding and One-Dimensional Carleman Estimates

This module establishes the one-dimensional Sobolev embedding and Carleman lower-bound inequalities
on the semi-discrete spaces of `arXiv:2206.11675v1`:

* Continuous representatives `semiDiscreteRep` on `[-A, A]^n × [a, b]` (evaluated at spatial grid
  nodes) and the supremum-norm Sobolev embedding on interior grid lines (`C_N^h(\overline{Ω^h})`
  interior bound `(3.41)` / Remark 3.3), together with the global bound on `SemiDiscreteH10` and
  the `m = 2` counterexample showing why the full-grid `H_N^{1,h}` norm in `(3.41)` does not
  control boundary grid lines `j_i ∈ {0, m}` without boundary conditions.
* Carleman-weighted horizontal finite-difference bound `(5.100)`:
  `‖e^{λ y} ∂_{x_k}^h W^h‖² ≤ h⁻² e^{2 λ b} ‖W^h‖_{L²}²` for `W^h ∈ H_{N,0}^{1,h}`.
* Exact Carleman-weighted integration-by-parts identity `(5.4)` with weighted boundary terms
  `(V^h = W^h e^{λ y})`, and the resulting Carleman lower bounds `(5.5)` and `(5.50)`.

## Main declarations

* `semiDiscreteRep`, `norm_semiDiscreteRep_interior_le`,
  `norm_semiDiscreteRep_toH1_le`: continuous representatives and Sobolev embeddings.
* `exists_zero_semiDiscreteH1Norm_ne_zero_rep`: explicit `m = 2` counterexample to
  unconditional full-grid norm control in `(3.41)`.
* `norm_sq_carlemanWeightL2_diffX_le`: Carleman-weighted finite-difference bound
  `(5.100)`.
* `norm_sq_carlemanWeightL2_derivY_ge_boundary_add`,
  `norm_sq_carlemanWeightL2_derivY_ge`,
  `half_norm_sq_carlemanWeightL2_derivY_add_le`: Carleman lower bounds `(5.4)`–`(5.50)`
  with `λ ≥ 0`.

## Source correspondence

* Section 3.4, equation `(3.41)` and Remark 3.3: `semiDiscreteRep`,
  `norm_semiDiscreteRep_interior_le`, `norm_semiDiscreteRep_toH1_le`,
  `exists_zero_semiDiscreteH1Norm_ne_zero_rep`.
* Section 5.1, equations `(5.100)` and `(5.4)`–`(5.50)`:
  `norm_sq_carlemanWeightL2_diffX_le`, `norm_sq_carlemanWeightL2_derivY_ge_boundary_add`,
  `norm_sq_carlemanWeightL2_derivY_ge`, `half_norm_sq_carlemanWeightL2_derivY_add_le`.

## Formalization notes

* Statement discrepancy in `arXiv:2206.11675v1`, Section 3.4, equation `(3.29)` (`\label{3.41}`,
  `TRv4.tex:1074`):
  the semi-discrete `H_N^{1,h}(Ω^h)` norm integrates values and vertical derivatives only over
  interior grid lines `1 ≤ j_i ≤ m - 1` and accesses lateral boundary lines `j_i ∈ {0, m}` only
  through centered differences `(Q_{j+1} - Q_{j-1}) / (2h)`. When `m = 2`, a nonzero profile taking
  equal nonzero values at `j = 0` and `j = 2` and `0` at `j = 1` has `semiDiscreteH1Norm = 0` while
  having strictly positive supremum norm on the full grid
  (`exists_zero_semiDiscreteH1Norm_ne_zero_rep`). As noted in Remark 3.3 (`TRv4.tex:1084`),
  differential operators act on interior grid lines, where the embedding holds unconditionally
  (`norm_semiDiscreteRep_interior_le`); globally on the full grid, it holds on `H_{N,0}^{1,h}(Ω^h)`
  (`norm_semiDiscreteRep_toH1_le`).
* Formalization note on `arXiv:2206.11675v1`, Section 5.1, equation `(5.4)` (`TRv4.tex:1581-1595`):
  in the integration-by-parts display for `V^h = W^h e^{λ y}`, the printed boundary terms omit the
  exponential weights `e^{2λ b}` and `e^{2λ a}` (and misplace the square on `-λ V^h`). Since
  `W^h|_{y=b} = 0` and `λ e^{2λ a} (W^h|_{y=a})^2 ≥ 0` for `λ ≥ 0`, the subsequent inequalities
  `(5.5)` and `(5.50)` hold unchanged; `norm_sq_carlemanWeightL2_derivY_ge_boundary_add` records the
  exact weighted boundary terms.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2206_11675

open TauCeti

local instance instIsFiniteMeasureRteIntervalCarleman (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((rteIntervalOpen a b : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. Continuous Representatives and 1D Semi-Discrete Sobolev Embedding -/

/-- Continuous representative along each vertical grid line `(j, s) ↦ C([a, b], ℝ)` of an
element `Q : SemiDiscreteH1 N n m a b`. -/
def semiDiscreteRep {N n m : ℕ} {a b : ℝ} (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : FullGridIndex n m) (s : Fin N) : C(Icc a b, ℝ) :=
  W1p.intervalRepresentativeL hab (Q j s)

theorem semiDiscreteRep_def {N n m : ℕ} {a b : ℝ} (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : FullGridIndex n m) (s : Fin N) :
    semiDiscreteRep hab Q j s = W1p.intervalRepresentativeL hab (Q j s) := rfl

/-- Almost everywhere on `(a, b)`, `semiDiscreteRep hab Q j s` agrees with `W1p.value (Q j s)`. -/
theorem value_ae_eq_semiDiscreteRep {N n m : ℕ} {a b : ℝ} (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : FullGridIndex n m) (s : Fin N) :
    W1p.value (Q j s) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ semiDiscreteRep hab Q j s (projIcc a b hab.le t) :=
  W1p.value_ae_eq_intervalRepresentativeL hab (Q j s)

/-- Bottom endpoint evaluation of `semiDiscreteRep` matches `semiDiscreteTrace.bottom`. -/
@[simp, grind =]
theorem semiDiscreteRep_bottom_interior {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    semiDiscreteRep hab Q (interiorToFullGrid hm j) s ⟨a, left_mem_Icc.mpr hab.le⟩ =
      (semiDiscreteTrace hm hab Q).bottom j s := by
  rw [semiDiscreteRep_def, semiDiscreteTrace_bottom, W1p.intervalTraceL_apply]

/-- Top endpoint evaluation of `semiDiscreteRep` matches `semiDiscreteTrace.top`. -/
@[simp, grind =]
theorem semiDiscreteRep_top_interior {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    semiDiscreteRep hab Q (interiorToFullGrid hm j) s ⟨b, right_mem_Icc.mpr hab.le⟩ =
      (semiDiscreteTrace hm hab Q).top j s := by
  rw [semiDiscreteRep_def, semiDiscreteTrace_top, W1p.intervalTraceL_apply]

/-- **Interior supremum-norm Sobolev embedding** (`H_N^{1,h} ↪ C_N^h` on
interior grid lines): for every interior multi-index `j`, mode `s`, and `y ∈ [a, b]`,
`|semiDiscreteRep hab Q (interiorToFullGrid hm j) s y|` is at most
`sobolevIntervalConst (b - a) * semiDiscreteH1Norm hm h Q`. -/
theorem abs_semiDiscreteRep_interior_le {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (h : ℝ) (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N)
    (y : Icc a b) :
    |semiDiscreteRep hab Q (interiorToFullGrid hm j) s y| ≤
      TauCeti.sobolevIntervalConst (b - a) * semiDiscreteH1Norm hm h Q := by
  have h1 := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab
    (Q (interiorToFullGrid hm j) s) y
  have hnorm : ‖Q (interiorToFullGrid hm j) s‖ ≤ semiDiscreteH1Norm hm h Q := by
    refine le_of_sq_le_sq ?_ (semiDiscreteH1Norm_nonneg hm h Q)
    rw [semiDiscreteH1Norm_sq, semiDiscreteH1NormSq_def,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_sq_eq_sum, norm_sq_eq_sum]
    have hv : ‖W1p.value (Q (interiorToFullGrid hm j) s)‖ ^ 2 ≤
        ∑ j' : InteriorGridIndex n m, ∑ s' : Fin N,
          ‖W1p.value (Q (interiorToFullGrid hm j') s')‖ ^ 2 := by
      refine Finset.single_le_sum (f := fun j' ↦ ∑ s' : Fin N,
          ‖W1p.value (Q (interiorToFullGrid hm j') s')‖ ^ 2)
        (fun j' _ ↦ Finset.sum_nonneg fun s' _ ↦ sq_nonneg _) (Finset.mem_univ j) |>.trans' ?_
      exact Finset.single_le_sum (f := fun s' : Fin N ↦
          ‖W1p.value (Q (interiorToFullGrid hm j) s')‖ ^ 2)
        (fun s' _ ↦ sq_nonneg _) (Finset.mem_univ s)
    have hg : ‖W1p.gradient (Q (interiorToFullGrid hm j) s)‖ ^ 2 ≤
        ∑ j' : InteriorGridIndex n m, ∑ s' : Fin N,
          ‖W1p.gradient (Q (interiorToFullGrid hm j') s')‖ ^ 2 := by
      refine Finset.single_le_sum (f := fun j' ↦ ∑ s' : Fin N,
          ‖W1p.gradient (Q (interiorToFullGrid hm j') s')‖ ^ 2)
        (fun j' _ ↦ Finset.sum_nonneg fun s' _ ↦ sq_nonneg _) (Finset.mem_univ j) |>.trans' ?_
      exact Finset.single_le_sum (f := fun s' : Fin N ↦
          ‖W1p.gradient (Q (interiorToFullGrid hm j) s')‖ ^ 2)
        (fun s' _ ↦ sq_nonneg _) (Finset.mem_univ s)
    have hdx : 0 ≤ ∑ k : Fin n, ‖semiDiscreteDiffX hm h k Q‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hveq : ∑ j', ∑ s', ‖semiDiscreteValue hm Q j' s'‖ ^ 2 =
        ∑ j', ∑ s', ‖W1p.value (Q (interiorToFullGrid hm j') s')‖ ^ 2 := rfl
    have hgeq : ∑ j', ∑ s', ‖semiDiscreteDerivY hm Q j' s'‖ ^ 2 =
        ∑ j', ∑ s', ‖W1p.gradient (Q (interiorToFullGrid hm j') s')‖ ^ 2 := rfl
    rw [hveq, hgeq]
    linarith [hv, hg, hdx]
  exact h1.trans (mul_le_mul_of_nonneg_left hnorm (TauCeti.sobolevIntervalConst_nonneg _))

/-- Supremum-norm bound on interior grid lines:
`‖semiDiscreteRep hab Q (interiorToFullGrid hm j) s‖` is bounded above by
`sobolevIntervalConst (b - a) * semiDiscreteH1Norm hm h Q`. -/
theorem norm_semiDiscreteRep_interior_le {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (h : ℝ) (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    ‖semiDiscreteRep hab Q (interiorToFullGrid hm j) s‖ ≤
      TauCeti.sobolevIntervalConst (b - a) * semiDiscreteH1Norm hm h Q :=
  (ContinuousMap.norm_le _
    (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg _) (semiDiscreteH1Norm_nonneg hm h Q))).2
    fun y ↦ abs_semiDiscreteRep_interior_le hm hab h Q j s y

/-- Global full-grid Sobolev embedding on `SemiDiscreteH10`: since `u.toH1 hm` vanishes on all
lateral boundary grid lines, the `C_N^h(\overline{Ω^h})` supremum norm over the full grid is
bounded by `sobolevIntervalConst (b - a) * ‖u‖`. -/
theorem norm_semiDiscreteRep_toH1_le {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (u : SemiDiscreteH10 N n m a b h) (j : FullGridIndex n m) (s : Fin N) :
    ‖semiDiscreteRep hab (u.toH1 hm) j s‖ ≤
      TauCeti.sobolevIntervalConst (b - a) * ‖u‖ := by
  by_cases hj : IsBoundaryGridIndex j
  · have hzero : semiDiscreteRep hab (u.toH1 hm) j s = 0 := by
      rw [semiDiscreteRep_def, u.toH1_of_isBoundary hm hj s, map_zero]
    rw [hzero, norm_zero]
    exact mul_nonneg (TauCeti.sobolevIntervalConst_nonneg _) (norm_nonneg u)
  · obtain ⟨j₀, rfl⟩ := (not_isBoundaryGridIndex_iff hm j).mp hj
    simpa only [SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm u] using
      norm_semiDiscreteRep_interior_le hm hab h (u.toH1 hm) j₀ s

/-- **Counterexample to unconditional full-grid norm control when `m = 2`**:
when `n = 1`, `N = 1`, `m = 2`, there exists `Q : SemiDiscreteH1 1 1 2 a b` with
`semiDiscreteH1Norm (by norm_num) h Q = 0` whose representative on the lateral boundary `j = 0`
equals `1`. -/
theorem exists_zero_semiDiscreteH1Norm_ne_zero_rep {a b : ℝ} (hab : a < b) (h : ℝ) :
    ∃ Q : SemiDiscreteH1 1 1 2 a b,
      semiDiscreteH1Norm (by norm_num : 2 ≤ 2) h Q = 0 ∧
      semiDiscreteRep hab Q (fun _ ↦ 0) 0 ⟨a, left_mem_Icc.mpr hab.le⟩ = 1 := by
  let Q : SemiDiscreteH1 1 1 2 a b := fun j _ ↦
    if (j 0 : ℕ) = 1 then 0 else W1p.const 1
  refine ⟨Q, ?_, ?_⟩
  · have hval : semiDiscreteValue (by norm_num : 2 ≤ 2) Q = 0 := by
      apply PiLp.ext; intro j; apply PiLp.ext; intro s
      have hj1 : (interiorToFullGrid (by norm_num : 2 ≤ 2) j 0 : ℕ) = 1 := by
        have := (j 0).isLt
        simp only [interiorToFullGrid_apply]
        omega
      have hQ1 : Q (interiorToFullGrid (by norm_num : 2 ≤ 2) j) s = 0 := by
        dsimp only [Q]
        exact ite_eq_left hj1
      rw [semiDiscreteValue_apply, hQ1, ← W1p.valueL_apply, map_zero]
      rfl
    have hdy : semiDiscreteDerivY (by norm_num : 2 ≤ 2) Q = 0 := by
      apply PiLp.ext; intro j; apply PiLp.ext; intro s
      have hj1 : (interiorToFullGrid (by norm_num : 2 ≤ 2) j 0 : ℕ) = 1 := by
        have := (j 0).isLt
        simp only [interiorToFullGrid_apply]
        omega
      have hQ1 : Q (interiorToFullGrid (by norm_num : 2 ≤ 2) j) s = 0 := by
        dsimp only [Q]
        exact ite_eq_left hj1
      rw [semiDiscreteDerivY_apply, hQ1, ← W1p.gradientL_apply, map_zero]
      rfl
    have hdx : ∀ k : Fin 1, semiDiscreteDiffX (by norm_num : 2 ≤ 2) h k Q = 0 := by
      intro k
      fin_cases k
      apply PiLp.ext; intro j; apply PiLp.ext; intro s
      have hj0 : (j 0 : ℕ) = 0 := by have := (j 0).isLt; omega
      have hp : (shiftGridPlus (by norm_num : 2 ≤ 2) 0 j 0 : ℕ) = 2 := by
        simp [shiftGridPlus_apply_self]
      have hm0 : (shiftGridMinus (by norm_num : 2 ≤ 2) 0 j 0 : ℕ) = 0 := by
        simp [shiftGridMinus_apply_self]
      have hQp : Q (shiftGridPlus (by norm_num : 2 ≤ 2) 0 j) s = W1p.const 1 := by
        dsimp only [Q]
        exact ite_eq_right fun hc ↦ by omega
      have hQm : Q (shiftGridMinus (by norm_num : 2 ≤ 2) 0 j) s = W1p.const 1 := by
        dsimp only [Q]
        exact ite_eq_right fun hc ↦ by omega
      rw [semiDiscreteDiffX_apply]
      change (2 * h)⁻¹ • (W1p.value (Q (shiftGridPlus (by norm_num : 2 ≤ 2) 0 j) s) -
          W1p.value (Q (shiftGridMinus (by norm_num : 2 ≤ 2) 0 j) s)) = 0
      rw [hQp, hQm, sub_self, smul_zero]
    simp [semiDiscreteH1Norm_def, semiDiscreteH1NormSq_def, hval, hdy, hdx]
  · have hQ0 : Q (fun _ ↦ 0) 0 = W1p.const 1 := by
      dsimp only [Q]
      exact ite_eq_right (by norm_num)
    rw [semiDiscreteRep_def, hQ0, W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]

/-! ### 2. Carleman-Weighted Finite-Difference and Vertical-Derivative Estimates -/

/-- **Carleman-weighted finite-difference bound**: for `0 ≤ lam` and
`u : SemiDiscreteH10 N n m a b h`,
`‖carlemanWeightL2 a b lam (u.diffX k)‖ ^ 2 ≤ h⁻¹ ^ 2 * Real.exp (2 * lam * b) * ‖u.value‖ ^ 2`.
-/
theorem norm_sq_carlemanWeightL2_diffX_le {N n m : ℕ} {a b h lam : ℝ}
    (hlam : 0 ≤ lam) (u : SemiDiscreteH10 N n m a b h) (k : Fin n) :
    ‖carlemanWeightL2 a b lam (u.diffX k)‖ ^ 2 ≤
      h⁻¹ ^ 2 * Real.exp (2 * lam * b) * ‖u.value‖ ^ 2 := by
  have h1 := norm_sq_carlemanWeightL2_le_exp_mul hlam (u.diffX k)
  have h2 : ‖u.diffX k‖ ^ 2 ≤ h⁻¹ ^ 2 * ‖u.value‖ ^ 2 := by
    let valNorm : InteriorGridIndex n m → Fin N → ℝ := fun j s ↦
      ‖W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)‖
    have hdiff_le : ∀ j s,
        ‖u.diffX k j s‖ ^ 2 ≤ 2 * |((2 * h)⁻¹)| ^ 2 *
          ((if hj : (j k : ℕ) + 1 < m - 1 then
              valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
           (if hj : 0 < (j k : ℕ) then
              valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := by
      intro j s
      let A := if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0
      let B := if hj : 0 < (j k : ℕ) then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0
      have hterm : u.diffX k j s = (2 * h)⁻¹ • (A - B) := rfl
      rw [hterm, norm_smul, Real.norm_eq_abs, mul_pow]
      have htri : ‖A - B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2).trans
          (by nlinarith [sq_nonneg (‖A‖ - ‖B‖)])
      have hA : ‖A‖ ^ 2 = if hj : (j k : ℕ) + 1 < m - 1 then
          valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0 := by
        by_cases hj : (j k : ℕ) + 1 < m - 1
        · simp [A, valNorm, hj]
        · simp [A, hj]
      have hB : ‖B‖ ^ 2 = if hj : 0 < (j k : ℕ) then
          valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0 := by
        by_cases hj : 0 < (j k : ℕ)
        · simp [B, valNorm, hj]
        · simp [B, hj]
      rw [← hA, ← hB]
      calc |(2 * h)⁻¹| ^ 2 * ‖A - B‖ ^ 2
          ≤ |(2 * h)⁻¹| ^ 2 * (2 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg _)
        _ = 2 * |(2 * h)⁻¹| ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by ring
    have hplus : ∑ j : InteriorGridIndex n m, ∑ s : Fin N,
        (if hj : (j k : ℕ) + 1 < m - 1 then
          valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) ≤
        ∑ j : InteriorGridIndex n m, ∑ s : Fin N, valNorm j s ^ 2 := by
      classical
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j s ↦ valNorm j s ^ 2)]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      let S := Finset.univ.filter (fun j : InteriorGridIndex n m ↦ (j k : ℕ) + 1 < m - 1)
      let φ : InteriorGridIndex n m → InteriorGridIndex n m := fun j ↦
        if hj : (j k : ℕ) + 1 < m - 1 then Function.update j k ⟨(j k : ℕ) + 1, hj⟩ else j
      have hS : ∑ j : InteriorGridIndex n m,
          (if hj : (j k : ℕ) + 1 < m - 1 then
            valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) =
          ∑ j ∈ S, valNorm (φ j) s ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (j k : ℕ) + 1 < m - 1
        · simp only [hj, ↓reduceIte, φ, dite_eq_left]
        · simp only [dite_eq_right hj, ite_eq_right hj]
      have hinj : Set.InjOn φ (S : Set (InteriorGridIndex n m)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : (j₁ k : ℕ) + 1 < m - 1 := (Finset.mem_filter.mp hj₁).2
        have h2 : (j₂ k : ℕ) + 1 < m - 1 := (Finset.mem_filter.mp hj₂).2
        dsimp only [φ] at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        ext i
        by_cases hik : i = k
        · subst hik
          have hk := congrArg Fin.val (congrFun heq i)
          simp only [Function.update_self] at hk
          omega
        · have hi := congrFun heq i
          have hi' : Function.update j₁ k ⟨↑(j₁ k) + 1, h1⟩ i =
              Function.update j₂ k ⟨↑(j₂ k) + 1, h2⟩ i := hi
          simp only [Function.update_of_ne hik] at hi'
          exact congrArg Fin.val hi'
      have himg : ∑ j ∈ S, valNorm (φ j) s ^ 2 = ∑ x ∈ S.image φ, valNorm x s ^ 2 :=
        (Finset.sum_image (f := fun x ↦ valNorm x s ^ 2)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq)).symm
      rw [hS, himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hminus : ∑ j : InteriorGridIndex n m, ∑ s : Fin N,
        (if hj : 0 < (j k : ℕ) then
          valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0) ≤
        ∑ j : InteriorGridIndex n m, ∑ s : Fin N, valNorm j s ^ 2 := by
      classical
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j s ↦ valNorm j s ^ 2)]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      let S := Finset.univ.filter (fun j : InteriorGridIndex n m ↦ 0 < (j k : ℕ))
      let φ : InteriorGridIndex n m → InteriorGridIndex n m := fun j ↦
        if hj : 0 < (j k : ℕ) then Function.update j k ⟨(j k : ℕ) - 1, by omega⟩ else j
      have hS : ∑ j : InteriorGridIndex n m,
          (if hj : 0 < (j k : ℕ) then
            valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0) =
          ∑ j ∈ S, valNorm (φ j) s ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < (j k : ℕ)
        · simp only [hj, ↓reduceIte, φ, dite_eq_left]
        · simp only [dite_eq_right hj, ite_eq_right hj]
      have hinj : Set.InjOn φ (S : Set (InteriorGridIndex n m)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : 0 < (j₁ k : ℕ) := (Finset.mem_filter.mp hj₁).2
        have h2 : 0 < (j₂ k : ℕ) := (Finset.mem_filter.mp hj₂).2
        dsimp only [φ] at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        ext i
        by_cases hik : i = k
        · subst hik
          have hk := congrArg Fin.val (congrFun heq i)
          simp only [Function.update_self] at hk
          omega
        · have hi := congrFun heq i
          have hi' : Function.update j₁ k ⟨↑(j₁ k) - 1, by omega⟩ i =
              Function.update j₂ k ⟨↑(j₂ k) - 1, by omega⟩ i := hi
          simp only [Function.update_of_ne hik] at hi'
          exact congrArg Fin.val hi'
      have himg : ∑ j ∈ S, valNorm (φ j) s ^ 2 = ∑ x ∈ S.image φ, valNorm x s ^ 2 :=
        (Finset.sum_image (f := fun x ↦ valNorm x s ^ 2)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq)).symm
      rw [hS, himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have hsum_le : ∑ j : InteriorGridIndex n m, ∑ s : Fin N, ‖u.diffX k j s‖ ^ 2 ≤
        2 * |((2 * h)⁻¹)| ^ 2 *
          ((∑ j : InteriorGridIndex n m, ∑ s : Fin N,
              if hj : (j k : ℕ) + 1 < m - 1 then
                valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
           (∑ j : InteriorGridIndex n m, ∑ s : Fin N,
              if hj : 0 < (j k : ℕ) then
                valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hdiff_le j s
      refine hsum.trans_eq ?_
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    have hcoeff : 2 * |((2 * h)⁻¹)| ^ 2 * 2 = h⁻¹ ^ 2 := by
      rw [sq_abs, mul_inv, mul_pow, show (2⁻¹ : ℝ) ^ 2 = 1 / 4 by norm_num]
      ring
    have hval_eq : ∑ j : InteriorGridIndex n m, ∑ s : Fin N, valNorm j s ^ 2 =
        ∑ j : InteriorGridIndex n m, ∑ s : Fin N, ‖u.value j s‖ ^ 2 := rfl
    rw [← hval_eq]
    calc ∑ j, ∑ s, ‖u.diffX k j s‖ ^ 2
        ≤ 2 * |((2 * h)⁻¹)| ^ 2 *
            ((∑ j, ∑ s, if hj : (j k : ℕ) + 1 < m - 1 then
                valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
             (∑ j, ∑ s, if hj : 0 < (j k : ℕ) then
                valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := hsum_le
      _ ≤ 2 * |((2 * h)⁻¹)| ^ 2 *
            ((∑ j, ∑ s, valNorm j s ^ 2) + (∑ j, ∑ s, valNorm j s ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by positivity)
      _ = (2 * |((2 * h)⁻¹)| ^ 2 * 2) * ∑ j, ∑ s, valNorm j s ^ 2 := by ring
      _ = h⁻¹ ^ 2 * ∑ j, ∑ s, valNorm j s ^ 2 := by rw [hcoeff]
  calc ‖carlemanWeightL2 a b lam (u.diffX k)‖ ^ 2
      ≤ Real.exp (2 * lam * b) * ‖u.diffX k‖ ^ 2 := h1
    _ ≤ Real.exp (2 * lam * b) * (h⁻¹ ^ 2 * ‖u.value‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = h⁻¹ ^ 2 * Real.exp (2 * lam * b) * ‖u.value‖ ^ 2 := by ring

/-- Exact one-dimensional Carleman lower bound for any `Q : SemiDiscreteH1 N n m a b`:
```
∫ e^{2 λ y} |∂_y Q|² ≥ λ² ∫ e^{2 λ y} |Q|² + λ e^{2 λ a} ∑ |Q(a)|² - λ e^{2 λ b} ∑ |Q(b)|².
```
-/
theorem norm_sq_carlemanWeightL2_derivY_ge_boundary_add {N n m : ℕ} {a b : ℝ}
    (hm : 2 ≤ m) (hab : a < b) (lam : ℝ) (Q : SemiDiscreteH1 N n m a b) :
    lam ^ 2 * ‖carlemanWeightL2 a b lam (semiDiscreteValue hm Q)‖ ^ 2 +
        lam * Real.exp (2 * lam * a) *
          ∑ j : InteriorGridIndex n m, ∑ s : Fin N, (semiDiscreteTrace hm hab Q).bottom j s ^ 2 ≤
      ‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q)‖ ^ 2 +
        lam * Real.exp (2 * lam * b) *
          ∑ j : InteriorGridIndex n m, ∑ s : Fin N, (semiDiscreteTrace hm hab Q).top j s ^ 2 := by
  let ψ : ℝ → ℝ := fun y ↦ Real.exp (lam * y)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (((contDiff_const (c := lam)).mul contDiff_id).exp).of_le (by exact_mod_cast le_top)
  let M : ℝ := max (Real.exp (lam * a)) (Real.exp (lam * b)) +
    |lam| * max (Real.exp (lam * a)) (Real.exp (lam * b))
  have hM_nn : 0 ≤ M := by positivity
  have hψ_bd : ∀ y ∈ (rteIntervalOpen a b : Opens ℝ), |ψ y| ≤ M := by
    intro y hy
    have h1 : ψ y ≤ max (Real.exp (lam * a)) (Real.exp (lam * b)) := by
      rcases le_or_gt 0 lam with hlam | hlam
      · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le hlam))
      · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1.le hlam.le))
    rw [abs_of_pos (Real.exp_pos _)]
    have h2 : 0 ≤ |lam| * max (Real.exp (lam * a)) (Real.exp (lam * b)) := by positivity
    linarith
  have hgrad_bd : ∀ y ∈ (rteIntervalOpen a b : Opens ℝ), ‖∇ ψ y‖ ≤ M := by
    intro y hy
    have hder : HasDerivAt ψ (lam * ψ y) y := by
      have hid := ((hasDerivAt_id y).const_mul lam).exp
      simpa only [ψ, id_eq, mul_one, mul_comm (Real.exp (lam * y)) lam] using hid
    have hgr : ∇ ψ y = lam * ψ y := by
      rw [gradient_eq_deriv', hder.deriv]
    rw [hgr, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : ψ y ≤ max (Real.exp (lam * a)) (Real.exp (lam * b)) := by
      rcases le_or_gt 0 lam with hlam | hlam
      · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le hlam))
      · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1.le hlam.le))
    have h2 : |lam| * ψ y ≤ |lam| * max (Real.exp (lam * a)) (Real.exp (lam * b)) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : 0 ≤ max (Real.exp (lam * a)) (Real.exp (lam * b)) := by positivity
    linarith
  have hscalar : ∀ j : InteriorGridIndex n m, ∀ s : Fin N,
      lam ^ 2 * ‖carlemanWeightL2 a b lam (semiDiscreteValue hm Q) j s‖ ^ 2 +
        lam * Real.exp (2 * lam * a) * (semiDiscreteTrace hm hab Q).bottom j s ^ 2 ≤
      ‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q) j s‖ ^ 2 +
        lam * Real.exp (2 * lam * b) * (semiDiscreteTrace hm hab Q).top j s ^ 2 := by
    intro j s
    let q : W1p volume (rteIntervalOpen a b) 2 := Q (interiorToFullGrid hm j) s
    let v : W1p volume (rteIntervalOpen a b) 2 := W1p.contDiffSMul ψ hψ_cd hM_nn hψ_bd hgrad_bd q
    have hv_val : W1p.value v =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ ψ y * W1p.value q y := by
      filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hM_nn hψ_bd hgrad_bd q] with y hy
      simpa only [smul_eq_mul] using hy
    have hv_grad : W1p.gradient v =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ ψ y * W1p.gradient q y + lam * (ψ y * W1p.value q y) := by
      filter_upwards [W1p.gradient_contDiffSMul_ae hψ_cd hM_nn hψ_bd hgrad_bd q] with y hy
      have hder : HasDerivAt ψ (lam * ψ y) y := by
        have hid := ((hasDerivAt_id y).const_mul lam).exp
        simpa only [ψ, id_eq, mul_one, mul_comm (Real.exp (lam * y)) lam] using hid
      have hgr : ∇ ψ y = lam * ψ y := by
        rw [gradient_eq_deriv', hder.deriv]
      rw [hy, hgr, smul_eq_mul, smul_eq_mul]
      ring
    have hv_rep : W1p.intervalRepresentativeL hab v =
        ⟨fun t : Icc a b ↦ ψ t.1 * W1p.intervalRepresentativeL hab q t,
          (hψ_cd.continuous.comp continuous_subtype_val).mul
            (W1p.intervalRepresentativeL hab q).continuous⟩ := by
      apply (W1p.intervalRepresentativeL_eq_iff hab v _).2
      filter_upwards [hv_val, W1p.value_ae_eq_intervalRepresentativeL hab q,
        ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hyI
      rw [hy1, hy2, projIcc_of_mem hab.le (Ioo_subset_Icc_self hyI)]
      rfl
    have hva : (W1p.intervalTraceL hab v).1 =
        Real.exp (lam * a) * (semiDiscreteTrace hm hab Q).bottom j s := by
      rw [W1p.intervalTraceL_apply, hv_rep, semiDiscreteTrace_bottom, W1p.intervalTraceL_apply]
      rfl
    have hvb : (W1p.intervalTraceL hab v).2 =
        Real.exp (lam * b) * (semiDiscreteTrace hm hab Q).top j s := by
      rw [W1p.intervalTraceL_apply, hv_rep, semiDiscreteTrace_top, W1p.intervalTraceL_apply]
      rfl
    have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab v v
    have hvv_eq : ∫ y in a..b,
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le y) * W1p.gradient v y =
        (1 / 2 : ℝ) * ((W1p.intervalTraceL hab v).2 ^ 2 - (W1p.intervalTraceL hab v).1 ^ 2) := by
      have hcomm : ∫ y in a..b,
          W1p.gradient v y * W1p.intervalRepresentativeL hab v (projIcc a b hab.le y) =
          ∫ y in a..b,
            W1p.intervalRepresentativeL hab v (projIcc a b hab.le y) * W1p.gradient v y := by
        refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
      rw [hcomm] at hibp
      linarith [sq (W1p.intervalTraceL hab v).2, sq (W1p.intervalTraceL hab v).1]
    have hcross : ∫ y in Ioo a b, W1p.gradient v y * W1p.value v y =
        (1 / 2 : ℝ) * ((W1p.intervalTraceL hab v).2 ^ 2 - (W1p.intervalTraceL hab v).1 ^ 2) := by
      have hae : (fun y ↦ W1p.gradient v y * W1p.value v y) =ᵐ[volume.restrict (Ioo a b)]
          (fun y ↦ W1p.intervalRepresentativeL hab v (projIcc a b hab.le y) *
            W1p.gradient v y) := by
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab v] with y hy
        rw [hy, mul_comm]
      rw [← hvv_eq, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hae
    have hq_exp : ∀ (w : Lp ℝ 2 (volume.restrict (Ioo a b))),
        ‖(memLp_exp_mul a b lam w).toLp (fun y ↦ Real.exp (lam * y) * w y)‖ ^ 2 =
          ∫ y in Ioo a b, (ψ y * w y) ^ 2 := by
      intro w
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_exp_mul a b lam w).coeFn_toLp] with y hy
      rw [hy, Real.norm_eq_abs, sq_abs]
    have hval_sq : ‖carlemanWeightL2 a b lam (semiDiscreteValue hm Q) j s‖ ^ 2 =
        ∫ y in Ioo a b, (W1p.value v y) ^ 2 := by
      change ‖(memLp_exp_mul a b lam (W1p.value q)).toLp _‖ ^ 2 = _
      rw [hq_exp]
      refine integral_congr_ae ?_
      filter_upwards [hv_val] with y hy
      rw [hy]
    have hder_sq : ‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q) j s‖ ^ 2 =
        ∫ y in Ioo a b, (W1p.gradient v y - lam * W1p.value v y) ^ 2 := by
      change ‖(memLp_exp_mul a b lam (W1p.gradient q)).toLp _‖ ^ 2 = _
      rw [hq_exp]
      refine integral_congr_ae ?_
      filter_upwards [hv_val, hv_grad] with y hy1 hy2
      rw [hy2, hy1]
      ring_nf
    have hI1 : Integrable (fun y ↦ W1p.gradient v y ^ 2) (volume.restrict (Ioo a b)) := by
      have hi := (Lp.memLp (W1p.gradient v)).integrable_sq
      simpa only [coe_rteIntervalOpen, Real.norm_eq_abs, sq_abs] using hi
    have hI2 : Integrable (fun y ↦ 2 * lam * (W1p.gradient v y * W1p.value v y))
        (volume.restrict (Ioo a b)) :=
      ((Lp.memLp (W1p.gradient v)).integrable_mul (Lp.memLp (W1p.value v))).const_mul (2 * lam)
    have hI3 : Integrable (fun y ↦ lam ^ 2 * W1p.value v y ^ 2) (volume.restrict (Ioo a b)) := by
      have hsq : Integrable (fun y ↦ W1p.value v y ^ 2) (volume.restrict (Ioo a b)) := by
        have hvs := (Lp.memLp (W1p.value v)).integrable_sq
        simpa only [coe_rteIntervalOpen, Real.norm_eq_abs, sq_abs] using hvs
      exact hsq.const_mul (lam ^ 2)
    have hI1_nonneg : 0 ≤ ∫ y in Ioo a b, W1p.gradient v y ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∫ y in Ioo a b, (W1p.gradient v y - lam * W1p.value v y) ^ 2 =
        (∫ y in Ioo a b, W1p.gradient v y ^ 2) -
          2 * lam * (∫ y in Ioo a b, W1p.gradient v y * W1p.value v y) +
          lam ^ 2 * (∫ y in Ioo a b, W1p.value v y ^ 2) := by
      have hsub : Integrable (fun y ↦ W1p.gradient v y ^ 2 -
          2 * lam * (W1p.gradient v y * W1p.value v y)) (volume.restrict (Ioo a b)) :=
        hI1.sub hI2
      have heq_fun : (fun y ↦ (W1p.gradient v y - lam * W1p.value v y) ^ 2) =
          fun y ↦ W1p.gradient v y ^ 2 - 2 * lam * (W1p.gradient v y * W1p.value v y) +
            lam ^ 2 * W1p.value v y ^ 2 := by
        funext y; ring
      rw [heq_fun, integral_add hsub hI3, integral_sub hI1 hI2, integral_const_mul,
        integral_const_mul]
    rw [hder_sq, hval_sq, hexpand, hcross, hva, hvb]
    have hwa : (Real.exp (lam * a) * (semiDiscreteTrace hm hab Q).bottom j s) ^ 2 =
        Real.exp (2 * lam * a) * (semiDiscreteTrace hm hab Q).bottom j s ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
    have hwb : (Real.exp (lam * b) * (semiDiscreteTrace hm hab Q).top j s) ^ 2 =
        Real.exp (2 * lam * b) * (semiDiscreteTrace hm hab Q).top j s ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
    rw [hwa, hwb]
    linarith [hI1_nonneg]
  rw [norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hsum_rhs : (∑ j : InteriorGridIndex n m, ∑ s : Fin N,
        ‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q) j s‖ ^ 2) +
      lam * Real.exp (2 * lam * b) * ∑ j : InteriorGridIndex n m, ∑ s : Fin N,
        (semiDiscreteTrace hm hab Q).top j s ^ 2 =
      ∑ j : InteriorGridIndex n m, (∑ s : Fin N,
        ‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q) j s‖ ^ 2 +
        lam * Real.exp (2 * lam * b) * ∑ s : Fin N,
          (semiDiscreteTrace hm hab Q).top j s ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_rhs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum_rhs_j : (∑ s : Fin N,
        ‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q) j s‖ ^ 2) +
      lam * Real.exp (2 * lam * b) * ∑ s : Fin N, (semiDiscreteTrace hm hab Q).top j s ^ 2 =
      ∑ s : Fin N, (‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm Q) j s‖ ^ 2 +
        lam * Real.exp (2 * lam * b) * (semiDiscreteTrace hm hab Q).top j s ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_rhs_j]
  exact Finset.sum_le_sum fun s _ ↦ hscalar j s

/-- **One-dimensional Carleman lower bound on `SemiDiscreteH10`**:
since `u.toH1 hm` vanishes at `y = a` and `y = b`, both boundary terms vanish, yielding
`lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2 ≤ ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2`. -/
theorem norm_sq_carlemanWeightL2_derivY_ge {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (u : SemiDiscreteH10 N n m a b h) :
    lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2 ≤
      ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 := by
  have hbd := norm_sq_carlemanWeightL2_derivY_ge_boundary_add hm hab lam (u.toH1 hm)
  rw [u.semiDiscreteTrace_toH1 hm hab] at hbd
  simp only [SemiDiscreteBoundaryTrace.zero_bottom, SemiDiscreteBoundaryTrace.zero_top,
    Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    mul_zero, add_zero] at hbd
  simpa only [u.value_eq_semiDiscreteValue hm, u.derivY_eq_semiDiscreteDerivY hm] using hbd

/-- **Symmetric Carleman lower bound on `SemiDiscreteH10`**:
`(1 / 2) * ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 + (lam ^ 2 / 2) *`
`‖carlemanWeightL2 a b lam u.value‖ ^ 2` is bounded above by
`‖carlemanWeightL2 a b lam u.derivY‖ ^ 2`. -/
theorem half_norm_sq_carlemanWeightL2_derivY_add_le {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (u : SemiDiscreteH10 N n m a b h) :
    (1 / 2 : ℝ) * ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
        (lam ^ 2 / 2 : ℝ) * ‖carlemanWeightL2 a b lam u.value‖ ^ 2 ≤
      ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 := by
  linarith [norm_sq_carlemanWeightL2_derivY_ge hm hab lam u]

end Papers.arxiv_2206_11675
