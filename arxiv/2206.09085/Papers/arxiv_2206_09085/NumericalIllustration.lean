module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.LinearLyapunov

/-!
# Concrete 2D Numerical Illustration

This module formalizes the 2D nonlinear numerical illustration of ambiguity tube MPC:
1. System matrices `illusA`, `illusB`, ancillary feedback gain `illusK`, and closed-loop
   Schur-stable matrix `illusM = illusA + illusB * illusK` satisfying $M^2 = -\frac{1}{8} I$.
2. Disturbance sets `illusWc`, `illusWbar`, and `illusW = illusWc ⊕ illusWbar` together with
   exact minimal RPI evaluation `minimalRPI illusM illusW = [-8 / 7, 8 / 7] × [-16 / 7, 16 / 7]`.
3. Forward-invariant state region `illusX`, control constraint `illusU`, nonlinearity
   overestimation `illus_nonlinear_disturbance_mem_illusW`, stage objective `illusTheta τ`, and
   quadratic terminal Lyapunov function `illusPi τ` satisfying ancillary descent for all `τ > 0`.

## Main declarations

- `Papers.«arxiv-2206.09085».illusA`, `Papers.«arxiv-2206.09085».illusB`,
  `Papers.«arxiv-2206.09085».illusK`, `Papers.«arxiv-2206.09085».illusM`,
  `Papers.«arxiv-2206.09085».isSchurStable_illusM`.
- `Papers.«arxiv-2206.09085».illusWc`, `Papers.«arxiv-2206.09085».illusWbar`,
  `Papers.«arxiv-2206.09085».illusW`, `Papers.«arxiv-2206.09085».illusTarget`,
  `Papers.«arxiv-2206.09085».minimalRPI_illusM_illusW`.
- `Papers.«arxiv-2206.09085».illusX`, `Papers.«arxiv-2206.09085».illusU`,
  `Papers.«arxiv-2206.09085».illusConstraint`, `Papers.«arxiv-2206.09085».l1Dist`,
  `Papers.«arxiv-2206.09085».illusTheta`, `Papers.«arxiv-2206.09085».illusPi`,
  `Papers.«arxiv-2206.09085».illus_forward_invariant`,
  `Papers.«arxiv-2206.09085».illus_nonlinear_disturbance_mem_illusW`,
  `Papers.«arxiv-2206.09085».illusTheta_add_sSup_illusPi_le`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 4.4 (2D numerical
  illustration).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2206_09085

section NumericalIllustration

/-- Open-loop 2×2 state matrix $A$ for the 2D numerical illustration. -/
@[expose] def illusA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 / 8 | 0, 1 => 1 | 1, 0 => -1 / 2 | 1, 1 => 1 / 4

/-- Input matrix $B = I_2$ for the 2D numerical illustration. -/
@[expose] def illusB : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Pre-stabilizing feedback gain $K$ for the 2D numerical illustration. -/
@[expose] def illusK : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 8 | 0, 1 => -1 / 2 | 1, 0 => 1 / 4 | 1, 1 => -1 / 4

/-- Closed-loop ancillary matrix $M = A + B K$ for the 2D numerical illustration. -/
@[expose] def illusM : Matrix (Fin 2) (Fin 2) ℝ := illusA + illusB * illusK

/-- Explicit entrywise form of `illusM`. -/
theorem illusM_eq :
    illusM = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 / 2 | 1, 0 => -1 / 4 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [illusM, illusA, illusB, illusK] <;> norm_num

private theorem illusM_mulVec (v : Fin 2 → ℝ) : illusM *ᵥ v = ![v 1 / 2, -v 0 / 4] := by
  ext i; fin_cases i <;> simp [illusM_eq, Matrix.mulVec, dotProduct] <;> ring

/-- `illusM ^ 2 = (-1 / 8) • 1`. -/
theorem illusM_sq : illusM ^ 2 = (-1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, illusM_eq] <;> norm_num

/-- `illusM` is Schur stable. -/
theorem isSchurStable_illusM : IsSchurStable illusM :=
  isSchurStable_of_pow_eq_smul_one (k := 2) (c := -1 / 8) (by norm_num) illusM_sq

private theorem illusM_pow_even (m : ℕ) :
    illusM ^ (2 * m) = (-1 / 8 : ℝ) ^ m • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_mul, illusM_sq, smul_pow, one_pow]

private theorem illusM_pow_odd (m : ℕ) :
    illusM ^ (2 * m + 1) = (-1 / 8 : ℝ) ^ m • illusM := by
  rw [pow_succ, illusM_pow_even m, smul_mul_assoc, one_mul]

/-- Underlying set `{0} × [-1, 1]` for the nonlinearity-overestimation set `illusWc`. -/
@[expose] def illusWcSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 = 0 ∧ w 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Underlying set `{0} × [-1, 1]` for the stochastic noise support `illusWbar`. -/
@[expose] def illusWbarSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 = 0 ∧ w 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Underlying set `{0} × [-2, 2]` for the combined disturbance domain `illusW`. -/
@[expose] def illusWSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 = 0 ∧ w 1 ∈ Set.Icc (-2 : ℝ) 2}

/-- Compactness of a vertical segment `{0} × [a, b]` in `ℝ²`. -/
theorem isCompact_verticalInterval (a b : ℝ) :
    IsCompact {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0 ∧ w 1 ∈ Set.Icc a b} := by
  have heq : {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0 ∧ w 1 ∈ Set.Icc a b} =
      (fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) '' Set.Icc a b := by
    ext w; refine ⟨fun ⟨hw0, hw1⟩ ↦ ⟨w 1, hw1, by ext i; fin_cases i <;> simp [hw0]⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; simpa [Set.mem_Icc] using ht
  rw [heq]; exact isCompact_Icc.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))

/-- Central nonlinearity-overestimation disturbance domain $W_{\mathrm{c}} = \{0\} \times [-1, 1]$.
-/
@[expose] def illusWc : EuclideanDomain 2 where
  carrier := illusWcSet; isCompact' := isCompact_verticalInterval (-1) 1
  nonempty' := ⟨0, by simp [illusWcSet]⟩

/-- Stochastic disturbance support $\overline{W} = \{0\} \times [-1, 1]$. -/
@[expose] def illusWbar : EuclideanDomain 2 where
  carrier := illusWbarSet; isCompact' := isCompact_verticalInterval (-1) 1
  nonempty' := ⟨0, by simp [illusWbarSet]⟩

/-- Combined disturbance domain $W = \{0\} \times [-2, 2]$ for the 2D numerical illustration. -/
@[expose] def illusW : EuclideanDomain 2 where
  carrier := illusWSet; isCompact' := isCompact_verticalInterval (-2) 2
  nonempty' := ⟨0, by simp [illusWSet]⟩

@[simp] theorem coe_illusWc : (illusWc : Set (EuclideanSpace ℝ (Fin 2))) = illusWcSet := rfl
@[simp] theorem coe_illusWbar : (illusWbar : Set (EuclideanSpace ℝ (Fin 2))) = illusWbarSet := rfl
@[simp] theorem coe_illusW : (illusW : Set (EuclideanSpace ℝ (Fin 2))) = illusWSet := rfl

/-- Minkowski sum decomposition $W = W_{\mathrm{c}} \oplus \overline{W}$ for `illusW`. -/
theorem illusW_eq_add :
    (illusW : Set (EuclideanSpace ℝ (Fin 2))) =
      {w | ∃ wc ∈ (illusWc : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ wb ∈ (illusWbar : Set (EuclideanSpace ℝ (Fin 2))), w = wc + wb} := by
  ext w; change w 0 = 0 ∧ w 1 ∈ Set.Icc (-2 : ℝ) 2 ↔ _
  refine ⟨fun ⟨hw0, hw1, hw2⟩ ↦ ⟨(1 / 2 : ℝ) • w, ⟨by simp [hw0], ⟨by simp; linarith,
    by simp; linarith⟩⟩, (1 / 2 : ℝ) • w, ⟨by simp [hw0], ⟨by simp; linarith,
    by simp; linarith⟩⟩, by ext i; simp; ring⟩, ?_⟩
  rintro ⟨wc, ⟨hwc0, hwc1, hwc2⟩, wb, ⟨hwb0, hwb1, hwb2⟩, rfl⟩
  exact ⟨by simp [hwc0, hwb0], by simp; linarith, by simp; linarith⟩

/-- Target box `[-8 / 7, 8 / 7] × [-16 / 7, 16 / 7]` in `ℝ²`. -/
@[expose] def illusTargetSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-8 / 7 : ℝ) (8 / 7) ∧ x 1 ∈ Set.Icc (-16 / 7 : ℝ) (16 / 7)}

/-- Exact evaluation `minimalRPI illusM illusW = [-8 / 7, 8 / 7] × [-16 / 7, 16 / 7]`. -/
theorem minimalRPI_illusM_illusW : minimalRPI illusM illusW = illusTargetSet := by
  have hts8 : (∑' m : ℕ, (1 / 8 : ℝ) ^ m) = 8 / 7 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htend_even : ∀ (f : ℕ → EuclideanSpace ℝ (Fin 2)) (i : Fin 2), Summable f →
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (2 * N), f k) i) atTop (𝓝 ((∑' k, f k) i)) :=
    fun f i hs ↦ ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
      (hs.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
        (fun a b h ↦ Nat.mul_le_mul_left 2 h) fun b ↦ ⟨b, by omega⟩))
  ext y; refine ⟨fun hy ↦ ?_, fun ⟨hy0, hy1⟩ ↦ ?_⟩
  · rw [mem_minimalRPI_def] at hy; obtain ⟨w, rfl⟩ := hy
    have hs := summable_minimalRPI_series isSchurStable_illusM illusW w
    let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 (illusM ^ k *ᵥ (w k).1.ofLp)
    have hcoord0 : ∀ m : ℕ,
        (f (2 * m)) 0 = 0 ∧ (f (2 * m)) 1 = (-1 / 8 : ℝ) ^ m * (w (2 * m)).1 1 :=
      fun m ↦ by simp [f, illusM_pow_even m, Matrix.smul_mulVec, (w (2 * m)).2.1]
    have hcoord1 : ∀ m : ℕ, (f (2 * m + 1)) 0 = (-1 / 8 : ℝ) ^ m * ((w (2 * m + 1)).1 1 / 2) ∧
        (f (2 * m + 1)) 1 = 0 := fun m ↦ by
      simp [f, illusM_pow_odd m, Matrix.smul_mulVec, illusM_mulVec, (w (2 * m + 1)).2.1]
    have hsum_even : ∀ N : ℕ,
        (∑ k ∈ Finset.range (2 * N), f k) 0 =
          ∑ m ∈ Finset.range N, (-1 / 8 : ℝ) ^ m * ((w (2 * m + 1)).1 1 / 2) ∧
        (∑ k ∈ Finset.range (2 * N), f k) 1 =
          ∑ m ∈ Finset.range N, (-1 / 8 : ℝ) ^ m * (w (2 * m)).1 1 := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih =>
        simp only [Nat.mul_succ, Finset.sum_range_succ, WithLp.ofLp_add, Pi.add_apply,
          ih.1, ih.2, (hcoord0 k).1, (hcoord0 k).2, (hcoord1 k).1, (hcoord1 k).2]
        constructor <;> ring
    have hgeom_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / 8 : ℝ) ^ m ≤ 8 / 7 := fun N ↦
      hts8 ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
        (Finset.range N) (fun _ _ ↦ by positivity)
    have hbound : ∀ N : ℕ, |(∑ k ∈ Finset.range (2 * N), f k) 0| ≤ 8 / 7 ∧
        |(∑ k ∈ Finset.range (2 * N), f k) 1| ≤ 16 / 7 := fun N ↦ by
      rw [(hsum_even N).1, (hsum_even N).2]
      refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦ ?_).trans
          (hgeom_le N)), (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
      · have hw1 : |(w (2 * m + 1)).1 1| ≤ 2 :=
          abs_le.2 (by simpa [neg_div] using (w (2 * m + 1)).2.2)
        rw [abs_mul, abs_pow, show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num, abs_div,
          show |(2 : ℝ)| = 2 by norm_num]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num) m]
      · calc ∑ m ∈ Finset.range N, |(-1 / 8 : ℝ) ^ m * (w (2 * m)).1 1|
            ≤ ∑ m ∈ Finset.range N, 2 * (1 / 8 : ℝ) ^ m := Finset.sum_le_sum fun m _ ↦ by
              have hw1 : |(w (2 * m)).1 1| ≤ 2 :=
                abs_le.2 (by simpa [neg_div] using (w (2 * m)).2.2)
              rw [abs_mul, abs_pow, show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num]
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num) m]
          _ = 2 * ∑ m ∈ Finset.range N, (1 / 8 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * (8 / 7) := by linarith [hgeom_le N]
          _ = 16 / 7 := by norm_num
    exact ⟨by simpa [neg_div] using abs_le.1 (le_of_tendsto (htend_even f 0 hs).abs
        (Eventually.of_forall fun N ↦ (hbound N).1)),
      by simpa [neg_div] using abs_le.1 (le_of_tendsto (htend_even f 1 hs).abs
        (Eventually.of_forall fun N ↦ (hbound N).2))⟩
  · have hy0_abs : |y 0| ≤ 8 / 7 := abs_le.2 (by simpa [neg_div] using hy0)
    have hy1_abs : |y 1| ≤ 16 / 7 := abs_le.2 (by simpa [neg_div] using hy1)
    let w : ℕ → ↥(illusW : Set (EuclideanSpace ℝ (Fin 2))) := fun k ↦
      if Even k then ⟨WithLp.toLp 2 ![0, (-1 : ℝ) ^ (k / 2) * (7 / 8) * y 1], ⟨rfl, by
        simpa [neg_div] using abs_le.1 (by simp only [abs_mul, abs_pow,
          show |(-1 : ℝ)| = 1 by norm_num, one_pow, one_mul,
          show |(7 / 8 : ℝ)| = 7 / 8 by norm_num]; linarith)⟩⟩
      else ⟨WithLp.toLp 2 ![0, (-1 : ℝ) ^ (k / 2) * (7 / 4) * y 0], ⟨rfl, by
        simpa [neg_div] using abs_le.1 (by simp only [abs_mul, abs_pow,
          show |(-1 : ℝ)| = 1 by norm_num, one_pow, one_mul,
          show |(7 / 4 : ℝ)| = 7 / 4 by norm_num]; linarith)⟩⟩
    refine (mem_minimalRPI_def illusM illusW _).2 ⟨w, ?_⟩
    have hs := summable_minimalRPI_series isSchurStable_illusM illusW w
    let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 (illusM ^ k *ᵥ (w k).1.ofLp)
    have hc : ∀ m : ℕ, (-1 / 8 : ℝ) ^ m * (-1 : ℝ) ^ m = (1 / 8 : ℝ) ^ m := fun m ↦ by
      rw [← mul_pow]; norm_num
    have heven : ∀ m : ℕ,
        (f (2 * m)) 0 = 0 ∧ (f (2 * m)) 1 = (1 / 8 : ℝ) ^ m * (7 / 8) * y 1 := fun m ↦ by
      have hm : Even (2 * m) := ⟨m, by ring⟩
      have hw1 : (w (2 * m)).1 = WithLp.toLp 2 ![0, (-1 : ℝ) ^ m * (7 / 8) * y 1] := by
        simp [w, hm, Nat.mul_div_right m zero_lt_two]
      simp only [f, hw1, illusM_pow_even m, WithLp.ofLp_toLp, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, true_and]
      rw [← mul_assoc, ← mul_assoc, hc m]
    have hodd : ∀ m : ℕ,
        (f (2 * m + 1)) 0 = (1 / 8 : ℝ) ^ m * (7 / 8) * y 0 ∧ (f (2 * m + 1)) 1 = 0 := fun m ↦ by
      have hm : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hw1 : (w (2 * m + 1)).1 = WithLp.toLp 2 ![0, (-1 : ℝ) ^ m * (7 / 4) * y 0] := by
        simp [w, hm, hdiv]
      simp only [f, hw1, illusM_pow_odd m, WithLp.ofLp_toLp, Matrix.smul_mulVec, illusM_mulVec,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, neg_zero, zero_div,
        mul_zero, and_true]
      calc (-1 / 8 : ℝ) ^ m * ((-1 : ℝ) ^ m * (7 / 4) * y 0 / 2)
          = ((-1 / 8 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((7 / 4 : ℝ) / 2) * y 0 := by ring
        _ = (1 / 8 : ℝ) ^ m * (7 / 8) * y 0 := by rw [hc m]; norm_num
    have hpart : ∀ N : ℕ,
        (∑ k ∈ Finset.range (2 * N), f k) 0 =
          (∑ m ∈ Finset.range N, (1 / 8 : ℝ) ^ m) * (7 / 8) * y 0 ∧
        (∑ k ∈ Finset.range (2 * N), f k) 1 =
          (∑ m ∈ Finset.range N, (1 / 8 : ℝ) ^ m) * (7 / 8) * y 1 := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih =>
        simp only [Nat.mul_succ, Finset.sum_range_succ, WithLp.ofLp_add, Pi.add_apply,
          ih.1, ih.2, (heven k).1, (heven k).2, (hodd k).1, (hodd k).2]
        constructor <;> ring
    have hgeom : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (1 / 8 : ℝ) ^ m) atTop (𝓝 (8 / 7)) :=
      hts8 ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).hasSum.tendsto_sum_nat
    ext i; fin_cases i
    · have h0 := ((hgeom.mul_const (7 / 8 : ℝ)).mul_const (y 0)).congr fun N ↦ (hpart N).1.symm
      rw [show (8 / 7 : ℝ) * (7 / 8) * y 0 = y 0 by ring] at h0
      exact tendsto_nhds_unique h0 (htend_even f 0 hs)
    · have h1 := ((hgeom.mul_const (7 / 8 : ℝ)).mul_const (y 1)).congr fun N ↦ (hpart N).2.symm
      rw [show (8 / 7 : ℝ) * (7 / 8) * y 1 = y 1 by ring] at h1
      exact tendsto_nhds_unique h1 (htend_even f 1 hs)

/-- Minimal RPI target `EuclideanDomain 2` for `illusM` and `illusW`. -/
@[expose] def illusTarget : EuclideanDomain 2 := minimalRPIDomain isSchurStable_illusM illusW
@[simp] theorem coe_illusTarget : (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) = illusTargetSet :=
  minimalRPI_illusM_illusW

/-- Closed-ball invariant state domain `closedBall 0 100` for the 2D numerical illustration. -/
@[expose] def illusX : EuclideanDomain 2 where
  carrier := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 100
  isCompact' := isCompact_closedBall 0 100
  nonempty' := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

@[simp] theorem coe_illusX :
    (illusX : Set (EuclideanSpace ℝ (Fin 2))) = Metric.closedBall 0 100 := rfl

/-- Control offset domain $U_{\mathrm{c}} = [-10, 10]^2$ for the 2D numerical illustration. -/
@[expose] def illusU : EuclideanDomain 2 where
  carrier := {u | u 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ u 1 ∈ Set.Icc (-10 : ℝ) 10}
  isCompact' := by
    have heq : {u : EuclideanSpace ℝ (Fin 2) |
          u 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ u 1 ∈ Set.Icc (-10 : ℝ) 10} =
        (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) ''
          (Set.Icc (-10 : ℝ) 10 ×ˢ Set.Icc (-10 : ℝ) 10) := by
      ext u; refine ⟨fun ⟨h0, h1⟩ ↦ ⟨(u 0, u 1), ⟨h0, h1⟩, by ext i; fin_cases i <;> rfl⟩, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; simpa [Set.mem_Icc] using ⟨ha, hb⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
  nonempty' := ⟨0, by simp⟩

/-- The initial state $y_0 = (-60, 5)$ belongs to `illusX`. -/
theorem illus_y0_mem_illusX :
    (WithLp.toLp 2 ![-60, 5] : EuclideanSpace ℝ (Fin 2)) ∈
      (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  change dist (WithLp.toLp 2 ![-60, 5] : EuclideanSpace ℝ (Fin 2)) 0 ≤ 100
  rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_two]

/-- Forward invariance of `illusX` under `(illusA + illusB * illusK) x + illusB u + w`. -/
theorem illus_forward_invariant {x u w : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (illusX : Set (EuclideanSpace ℝ (Fin 2))))
    (hu : u ∈ (illusU : Set (EuclideanSpace ℝ (Fin 2))))
    (hw : w ∈ (illusW : Set (EuclideanSpace ℝ (Fin 2)))) :
    WithLp.toLp 2 (illusM *ᵥ x.ofLp + illusB *ᵥ u.ofLp) + w ∈
      (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  change (WithLp.toLp 2 (illusM *ᵥ x.ofLp + illusB *ᵥ u.ofLp) + w) ∈ Metric.closedBall 0 100
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_norm : ‖x‖ ≤ 100 := by
    change x ∈ Metric.closedBall 0 100 at hx; rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hMx : ‖WithLp.toLp 2 (illusM *ᵥ x.ofLp)‖ ≤ 50 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    have hsq_x : x 0 ^ 2 + x 1 ^ 2 ≤ 100 ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hx_norm
    simp only [Fin.sum_univ_two, illusM_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hBu : ‖WithLp.toLp 2 (illusB *ᵥ u.ofLp)‖ ≤ 15 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    have hu0 : u 0 ^ 2 ≤ 100 := by have := hu.1; nlinarith [this.1, this.2]
    have hu1 : u 1 ^ 2 ≤ 100 := by have := hu.2; nlinarith [this.1, this.2]
    simp only [Fin.sum_univ_two, illusB, Matrix.one_mulVec, Real.norm_eq_abs, sq_abs]; linarith
  have hw_norm : ‖w‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    have hw1 : w 1 ^ 2 ≤ 4 := by have := hw.2; nlinarith [this.1, this.2]
    simp only [Fin.sum_univ_two, hw.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, Real.norm_eq_abs, sq_abs]; linarith
  rw [show WithLp.toLp 2 (illusM *ᵥ x.ofLp + illusB *ᵥ u.ofLp) + w =
    WithLp.toLp 2 (illusM *ᵥ x.ofLp) + WithLp.toLp 2 (illusB *ᵥ u.ofLp) + w by ext i; simp]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- Nonlinear-term overestimation `(0, cos(x 0) * sin(5 * x 1)^3) + wbar ∈ illusW`. -/
theorem illus_nonlinear_disturbance_mem_illusW (x : EuclideanSpace ℝ (Fin 2))
    {wbar : EuclideanSpace ℝ (Fin 2)} (hw : wbar ∈ (illusWbar : Set (EuclideanSpace ℝ (Fin 2)))) :
    WithLp.toLp 2 ![0, Real.cos (x 0) * Real.sin (5 * x 1) ^ 3] + wbar ∈
      (illusW : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [illusW_eq_add]
  refine ⟨WithLp.toLp 2 ![0, Real.cos (x 0) * Real.sin (5 * x 1) ^ 3], ⟨rfl, abs_le.1 ?_⟩,
    wbar, hw, rfl⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_pow]
  have hcos := Real.abs_cos_le_one (x 0)
  have hsin3 : |Real.sin (5 * x 1)| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  nlinarith [abs_nonneg (Real.cos (x 0)), pow_nonneg (abs_nonneg (Real.sin (5 * x 1))) 3]

/-- State constraint half-space $\mathbb{X} = \{x \in \mathbb{R}^2 \mid x_1 \le 5\}$. -/
@[expose] def illusConstraint : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 5}

/-- Infimal $\ell_1$ distance from a point `x` to a subset `S` of `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def l1Dist {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 1 (x.ofLp - z.ofLp)‖) '' S)

/-- `l1Dist` agrees with `holderDist 1` on any `EuclideanDomain`. -/
theorem l1Dist_eq_holderDist {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (B : EuclideanDomain n) :
    l1Dist x (B : Set (EuclideanSpace ℝ (Fin n))) = holderDist 1 x.ofLp B := by
  rw [l1Dist, holderDist_eq_sInf]

/-- Closed-form distance `l1Dist x illusConstraint = max (x 0 - 5) 0`. -/
theorem l1Dist_illusConstraint (x : EuclideanSpace ℝ (Fin 2)) :
    l1Dist x illusConstraint = max (x 0 - 5) 0 := by
  have hnorm_ge : ∀ z : EuclideanSpace ℝ (Fin 2), |x 0 - z 0| ≤ ‖WithLp.toLp 1 (x.ofLp - z.ofLp)‖ :=
    fun z ↦ by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp only [Pi.sub_apply, Real.norm_eq_abs]
    linarith [abs_nonneg (x.ofLp 1 - z.ofLp 1)]
  rw [l1Dist]; by_cases hx : x 0 ≤ 5
  · rw [max_eq_right (sub_nonpos.2 hx)]
    exact le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩ ⟨x, hx, by simp⟩)
      (Real.sInf_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _)
  · have hx5 : 5 < x 0 := lt_of_not_ge hx; rw [max_eq_left (sub_pos.2 hx5).le]
    have hlb : x 0 - 5 ∈ lowerBounds ((fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖WithLp.toLp 1 (x.ofLp - z.ofLp)‖) '' illusConstraint) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ((show x 0 - 5 ≤ x 0 - z 0 by linarith [show z 0 ≤ 5 from hz]).trans
        (le_abs_self _)).trans (hnorm_ge z)
    refine le_antisymm (csInf_le ⟨x 0 - 5, hlb⟩
        ⟨WithLp.toLp 2 ![5, x 1], by simp [illusConstraint], ?_⟩)
      (le_csInf ⟨_, ⟨WithLp.toLp 2 ![5, x 1], by simp [illusConstraint], rfl⟩⟩ hlb)
    dsimp only; rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
      add_zero, Real.norm_eq_abs]; exact abs_of_pos (sub_pos.2 hx5)

/-- Stage cost function $\Theta_\tau(x, u) = \|u\|_2^2 + \mathrm{dist}_2(x, Y^\star)^2 +
\tau\,\mathrm{dist}_1(x, \mathbb{X})$. -/
@[expose] def illusTheta (τ : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖u‖ ^ 2 + holderDist 2 x.ofLp illusTarget ^ 2 + τ * l1Dist x illusConstraint

/-- Terminal cost function $\Pi_\tau(x) = (2 + \frac{7}{27}\tau)\,\mathrm{dist}_2(x, Y^\star)^2$. -/
@[expose] def illusPi (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 + (7 / 27 : ℝ) * τ) * holderDist 2 x.ofLp illusTarget ^ 2

/-- Nonnegativity of `illusTheta τ x u` for `τ ≥ 0`. -/
theorem illusTheta_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ illusTheta τ x u := by
  have h1 : 0 ≤ l1Dist x illusConstraint := by rw [l1Dist_illusConstraint]; exact le_max_right _ _
  have h2 : 0 ≤ holderDist 2 x.ofLp illusTarget ^ 2 := sq_nonneg _
  rw [illusTheta]; positivity

/-- `illusTheta τ y 0 = 0` for every $y \in Y^\star$. -/
theorem illusTheta_zero_eq_zero_of_mem (τ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ minimalRPI illusM illusW) : illusTheta τ y 0 = 0 := by
  have hyT : y ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_illusTarget, ← minimalRPI_illusM_illusW]; exact hy
  have hd2 := (holderDist_eq_zero_iff_mem (q := 2) (by norm_num) y illusTarget).2 hyT
  have hy0 : y 0 ≤ 5 := by rw [coe_illusTarget] at hyT; linarith [hyT.1.2]
  simp [illusTheta, hd2, l1Dist_illusConstraint, max_eq_right (sub_nonpos.2 hy0)]

/-- Nonnegativity of `illusPi τ x` for `τ ≥ 0`. -/
theorem illusPi_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ illusPi τ x := by rw [illusPi]; positivity

/-- `illusPi τ x = 0` iff $x \in Y^\star$ (for `τ ≥ 0`). -/
theorem illusPi_eq_zero_iff {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin 2)) :
    illusPi τ x = 0 ↔ x ∈ minimalRPI illusM illusW := by
  have hcoef : 0 < 2 + (7 / 27 : ℝ) * τ := by linarith
  rw [illusPi, mul_eq_zero, or_iff_right hcoef.ne', sq_eq_zero_iff,
    holderDist_eq_zero_iff_mem (by norm_num) x illusTarget, coe_illusTarget,
    ← minimalRPI_illusM_illusW]

/-- `illusPi τ` is Lipschitz continuous on the compact ball `illusX` for `τ ≥ 0`. -/
theorem lipschitzOnWith_illusPi {τ : ℝ} (hτ : 0 ≤ τ) :
    LipschitzOnWith ((2 + (7 / 27 : ℝ) * τ) * 200).toNNReal (illusPi τ)
      (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hc : 0 ≤ 2 + (7 / 27 : ℝ) * τ := by linarith
  rw [Real.coe_toNNReal _ (mul_nonneg hc (by norm_num)), Real.dist_eq]
  have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_illusTarget]; exact ⟨by norm_num, by norm_num⟩
  have hball : ∀ z ∈ (illusX : Set (EuclideanSpace ℝ (Fin 2))),
      holderDist 2 z.ofLp illusTarget ≤ 100 := fun z hz ↦ by
    change z ∈ Metric.closedBall 0 100 at hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (holderDist_le_norm_of_mem 2 z.ofLp h0T).trans
      ((show ‖WithLp.toLp 2 (z.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp)‖ = ‖z‖ by
        congr 1; ext i; simp) ▸ hz)
  have hlip1 := (lipschitzWith_one_holderDist_two illusTarget).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip1
  have hsum : |holderDist 2 x.ofLp illusTarget + holderDist 2 y.ofLp illusTarget| ≤ 200 := by
    rw [abs_of_nonneg (add_nonneg (holderDist_nonneg _ _ _) (holderDist_nonneg _ _ _))]
    linarith [hball x hx, hball y hy]
  rw [illusPi, illusPi, ← mul_sub, abs_mul, abs_of_nonneg hc,
    show holderDist 2 x.ofLp illusTarget ^ 2 - holderDist 2 y.ofLp illusTarget ^ 2 =
      (holderDist 2 x.ofLp illusTarget + holderDist 2 y.ofLp illusTarget) *
        (holderDist 2 x.ofLp illusTarget - holderDist 2 y.ofLp illusTarget) by ring,
    abs_mul]
  exact ((by gcongr : (2 + (7 / 27 : ℝ) * τ) *
      (|holderDist 2 x.ofLp illusTarget + holderDist 2 y.ofLp illusTarget| *
        |holderDist 2 x.ofLp illusTarget - holderDist 2 y.ofLp illusTarget|) ≤
      (2 + (7 / 27 : ℝ) * τ) * (200 * dist x y)).trans_eq (by ring))

private theorem abs_sub_clamp_eq (t r : ℝ) (hr : 0 ≤ r) :
    |t - max (-r) (min r t)| = max (|t| - r) 0 := by
  by_cases h1 : t ≤ -r
  · rw [max_eq_left (min_le_of_right_le h1), abs_of_nonpos (h1.trans (neg_nonpos.2 hr)),
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · push Not at h1; by_cases h2 : r ≤ t
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (hr.trans h2),
        abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    · push Not at h2; rw [min_eq_right h2.le, max_eq_right h1.le, sub_self, abs_zero,
        max_eq_right (by linarith [abs_le.2 ⟨h1.le, h2.le⟩])]

/-- Exact coordinate formula for squared Euclidean distance to `illusTarget`. -/
theorem holderDist_illusTarget_sq (x : EuclideanSpace ℝ (Fin 2)) :
    holderDist 2 x.ofLp illusTarget ^ 2 =
      max (|x 0| - 8 / 7) 0 ^ 2 + max (|x 1| - 16 / 7) 0 ^ 2 := by
  have h1 : max (|x 0| - 8 / 7) 0 ^ 2 + max (|x 1| - 16 / 7) 0 ^ 2 ≤
      holderDist 2 x.ofLp illusTarget ^ 2 := by
    obtain ⟨b, hb, hEq⟩ := exists_mem_holderDist_eq (q := 2) (by norm_num) x.ofLp illusTarget
    rw [coe_illusTarget] at hb; rw [hEq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hb0 : |b 0| ≤ 8 / 7 := abs_le.2 (by simpa [neg_div] using hb.1)
    have hb1 : |b 1| ≤ 16 / 7 := abs_le.2 (by simpa [neg_div] using hb.2)
    have hc0 : max (|x 0| - 8 / 7) 0 ≤ |x 0 - b 0| :=
      max_le (by linarith [abs_sub_abs_le_abs_sub (x 0) (b 0)]) (abs_nonneg _)
    have hc1 : max (|x 1| - 16 / 7) 0 ≤ |x 1 - b 1| :=
      max_le (by linarith [abs_sub_abs_le_abs_sub (x 1) (b 1)]) (abs_nonneg _)
    simp only [Pi.sub_apply, Real.norm_eq_abs]; gcongr
  have h2 : holderDist 2 x.ofLp illusTarget ^ 2 ≤
      max (|x 0| - 8 / 7) 0 ^ 2 + max (|x 1| - 16 / 7) 0 ^ 2 := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![max (-(8 / 7 : ℝ)) (min (8 / 7) (x 0)), max (-(16 / 7 : ℝ)) (min (16 / 7) (x 1))]
    have hp : p ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_illusTarget]
      exact ⟨⟨by simp [p, neg_div], max_le (by norm_num) (min_le_left _ _)⟩,
        ⟨by simp [p, neg_div], max_le (by norm_num) (min_le_left _ _)⟩⟩
    refine ((sq_le_sq₀ (holderDist_nonneg _ _ _) (norm_nonneg _)).2
      (holderDist_le_norm_of_mem 2 x.ofLp hp)).trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Pi.sub_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    rw [abs_sub_clamp_eq (x 0) (8 / 7) (by norm_num), abs_sub_clamp_eq (x 1) (16 / 7) (by norm_num)]
  exact le_antisymm h2 h1

/-- One-step squared Euclidean distance contraction for `illusM` and `illusW`. -/
theorem holderDist_illusTarget_step_sq_le (x : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (illusW : Set (EuclideanSpace ℝ (Fin 2)))) :
    holderDist 2 (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w).ofLp illusTarget ^ 2 ≤
      (1 / 4 : ℝ) * holderDist 2 x.ofLp illusTarget ^ 2 := by
  rw [holderDist_illusTarget_sq, holderDist_illusTarget_sq,
    show (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w) 0 = x 1 / 2 by simp [illusM_mulVec, hw.1],
    show (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w) 1 = -x 0 / 4 + w 1 by simp [illusM_mulVec]]
  have hw1 : |w 1| ≤ 2 := abs_le.2 (by simpa [neg_div] using hw.2)
  have hd0 : max (|x 1 / 2| - 8 / 7) 0 = (1 / 2 : ℝ) * max (|x 1| - 16 / 7) 0 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num,
      show |x 1| / 2 - 8 / 7 = (1 / 2 : ℝ) * (|x 1| - 16 / 7) by ring,
      mul_max_of_nonneg _ _ (by norm_num), mul_zero]
  have hd1 : max (|-x 0 / 4 + w 1| - 16 / 7) 0 ≤ (1 / 4 : ℝ) * max (|x 0| - 8 / 7) 0 := by
    refine max_le ?_ (mul_nonneg (by norm_num) (le_max_right _ _))
    have htri : |-x 0 / 4 + w 1| ≤ |x 0| / 4 + 2 := by
      calc |-x 0 / 4 + w 1| ≤ |-x 0 / 4| + |w 1| := abs_add_le _ _
        _ = |x 0| / 4 + |w 1| := by rw [neg_div, abs_neg, abs_div, show |(4 : ℝ)| = 4 by norm_num]
        _ ≤ |x 0| / 4 + 2 := by gcongr
    exact (sub_le_sub_right htri _).trans
      ((show |x 0| / 4 + 2 - 16 / 7 = (1 / 4 : ℝ) * (|x 0| - 8 / 7) by ring) ▸
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hd1_sq := (sq_le_sq₀ (le_max_right _ _) (mul_nonneg (by norm_num) (le_max_right _ _))).2 hd1
  rw [hd0]; nlinarith [sq_nonneg (max (|x 0| - 8 / 7) 0), sq_nonneg (max (|x 1| - 16 / 7) 0)]

/-- Pointwise ancillary Lyapunov descent inequality for the 2D numerical illustration. -/
theorem illusTheta_add_illusPi_le {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (illusW : Set (EuclideanSpace ℝ (Fin 2)))) :
    illusTheta τ x 0 + illusPi τ (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w) ≤ illusPi τ x := by
  have hcon : l1Dist x illusConstraint ≤ (7 / 108 : ℝ) * holderDist 2 x.ofLp illusTarget ^ 2 := by
    rw [l1Dist_illusConstraint, holderDist_illusTarget_sq]; by_cases hx : x 0 ≤ 5
    · rw [max_eq_right (sub_nonpos.2 hx)]; positivity
    · have hx5 : 5 < x 0 := lt_of_not_ge hx
      rw [max_eq_left (sub_pos.2 hx5).le, show max (|x 0| - 8 / 7) 0 = x 0 - 8 / 7 by
        rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]]
      nlinarith [sq_nonneg (x 0 - 62 / 7), sq_nonneg (max (|x 1| - 16 / 7) 0)]
  have hstep := holderDist_illusTarget_step_sq_le x hw
  have hcoef : 0 ≤ 2 + (7 / 27 : ℝ) * τ := by linarith
  have hD2 : 0 ≤ holderDist 2 x.ofLp illusTarget ^ 2 := sq_nonneg _
  rw [illusTheta, illusPi, illusPi]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  calc holderDist 2 x.ofLp illusTarget ^ 2 + τ * l1Dist x illusConstraint +
      (2 + (7 / 27 : ℝ) * τ) *
        holderDist 2 (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w).ofLp illusTarget ^ 2
      ≤ holderDist 2 x.ofLp illusTarget ^ 2 +
          τ * ((7 / 108 : ℝ) * holderDist 2 x.ofLp illusTarget ^ 2) +
          (2 + (7 / 27 : ℝ) * τ) * ((1 / 4 : ℝ) * holderDist 2 x.ofLp illusTarget ^ 2) := by gcongr
    _ = ((3 / 2 : ℝ) + (7 / 54 : ℝ) * τ) * holderDist 2 x.ofLp illusTarget ^ 2 := by ring
    _ ≤ (2 + (7 / 27 : ℝ) * τ) * holderDist 2 x.ofLp illusTarget ^ 2 := by nlinarith

/-- Worst-case ancillary Lyapunov descent inequality for the 2D numerical illustration. -/
theorem illusTheta_add_sSup_illusPi_le {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin 2)) :
    illusTheta τ x 0 + sSup ((fun w : EuclideanSpace ℝ (Fin 2) ↦
      illusPi τ (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w)) ''
        (illusW : Set (EuclideanSpace ℝ (Fin 2)))) ≤ illusPi τ x := by
  have hle : sSup ((fun w : EuclideanSpace ℝ (Fin 2) ↦
      illusPi τ (WithLp.toLp 2 (illusM *ᵥ x.ofLp) + w)) ''
        (illusW : Set (EuclideanSpace ℝ (Fin 2)))) ≤ illusPi τ x - illusTheta τ x 0 :=
    csSup_le (illusW.nonempty.image _) fun _ ⟨w, hw, hw_eq⟩ ↦
      hw_eq ▸ by linarith [illusTheta_add_illusPi_le hτ.le x hw]
  linarith

end NumericalIllustration

end Papers.arxiv_2206_09085

end
