module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Paweł Siedlecki, Mario Ullrich,
   and Henryk Woźniakowski, "Exponential tractability of L_2-approximation with function values",
   arXiv:2205.04141 (v2), https://arxiv.org/abs/2205.04141 (Adv. Comput. Math. 49, 18 (2023),
   DOI 10.1007/s10444-023-10021-7). Original paper copyright (c) 2022-2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Multivariate Analytic Trigonometric Function Spaces on the Unit Torus

This module constructs an infinite-dimensional family of weighted Hilbert spaces of multivariate
analytic trigonometric series on the $d$-dimensional unit torus
$\mathbb{T}^d = \mathrm{UnitAddTorus}\,(\mathrm{Fin}\,d)$ (`d ≥ 1`) under standard Lean axioms,
instantiates `MeasureTheory.FunctionSpaceL2` with respect to normalized Haar measure `volume`, and
computes its exact worst-case $L_2(\mathbb{T}^d)$ linear and Gelfand widths:

1. **Symmetric multi-coordinate frequency enumeration**
   (`Papers.arxiv_2205_04141.analyticTorusFreq`): injective enumeration `ℕ → (Fin d → ℤ)`
   cycling across all `d` coordinate axes with infinitely many active positive frequencies in
   every coordinate, yielding an orthonormal sequence of multivariate Fourier characters in
   $L_2(\mathbb{T}^d)$.
2. **Uniformly convergent analytic trigonometric embedding**
   (`Papers.arxiv_2205_04141.analyticTorusContinuousMapCLM`,
   `Papers.arxiv_2205_04141.instFunctionSpaceL2AnalyticTorus`): continuous injective linear
   embedding of $\ell_2(\mathbb{N}, \mathbb{C})$ into $C(\mathbb{T}^d, \mathbb{C})$ and
   $L_2(\mathbb{T}^d)$ with exponential Fourier decay $\exp(-(k / d + 1))$.
3. **Exact linear and Gelfand widths and exponential tractability witness**
   (`Papers.arxiv_2205_04141.linearWidth_analyticTorus`,
   `Papers.arxiv_2205_04141.gelfandWidth_analyticTorus`,
   `Papers.arxiv_2205_04141.exists_nat_gelfandWidth_analyticTorus_le`): for all $d \ge 1$ and
   $n \in \mathbb{N}$, $a_n = c_n = \exp(-(n / d + 1)) > 0$, realizing the poly-logarithmic Gelfand
   complexity bound $n \le d (1 + \ln \varepsilon^{-1})$ ($q = p = 1$).

## Main declarations

* `Papers.arxiv_2205_04141.instSeparableSpaceLpTwoNatComplex`,
  `Papers.arxiv_2205_04141.not_finiteDimensional_lpTwoNat_complex`: separability and
  infinite-dimensionality of the Hilbert sequence carrier `lp (fun _ : ℕ ↦ ℂ) 2`.
* `Papers.arxiv_2205_04141.analyticTorusFreq`,
  `Papers.arxiv_2205_04141.analyticTorusFreq_injective`,
  `Papers.arxiv_2205_04141.analyticTorusFreq_mul_add_val`,
  `Papers.arxiv_2205_04141.infinite_setOf_analyticTorusFreq_ne_zero`,
  `Papers.arxiv_2205_04141.orthonormal_mFourierLp_analyticTorusFreq`,
  `Papers.arxiv_2205_04141.orthonormal_toLp_mFourier_analyticTorusFreq`:
  symmetric multi-coordinate frequency enumeration and multivariate Fourier orthonormality on
  `UnitAddTorus (Fin d)`.
* `Papers.arxiv_2205_04141.analyticTorusDecay`,
  `Papers.arxiv_2205_04141.analyticTorusDecay_pos`,
  `Papers.arxiv_2205_04141.antitone_analyticTorusDecay`,
  `Papers.arxiv_2205_04141.summable_analyticTorusDecay`: positivity, antitonicity, and
  summability of the exponential decay weight `k ↦ exp (-(k / d + 1))`.
* `Papers.arxiv_2205_04141.summable_analyticTorusSeries`,
  `Papers.arxiv_2205_04141.analyticTorusContinuousMapCLM`,
  `Papers.arxiv_2205_04141.toLp_analyticTorusContinuousMapCLM_apply`,
  `Papers.arxiv_2205_04141.inner_toLp_mFourier_analyticTorusContinuousMapCLM`,
  `Papers.arxiv_2205_04141.injective_toLp_comp_analyticTorusContinuousMapCLM`,
  `Papers.arxiv_2205_04141.analyticTorusContinuousMapCLM_injective`,
  `Papers.arxiv_2205_04141.instFunctionSpaceL2AnalyticTorus`,
  `Papers.arxiv_2205_04141.injective_toLpCLM_analyticTorus`: uniform series convergence in
  `C(UnitAddTorus (Fin d), ℂ)`, Fourier coefficient recovery, injectivity into `Lp ℂ 2 volume`,
  and the `FunctionSpaceL2` instance.
* `Papers.arxiv_2205_04141.linearWidth_analyticTorus`,
  `Papers.arxiv_2205_04141.gelfandWidth_analyticTorus`,
  `Papers.arxiv_2205_04141.gelfandWidth_analyticTorus_pos`,
  `Papers.arxiv_2205_04141.exists_nat_gelfandWidth_analyticTorus_le_of_mem_Ioc`,
  `Papers.arxiv_2205_04141.exists_nat_gelfandWidth_analyticTorus_le`: exact linear and Gelfand
  widths `exp (-(n / d + 1))` and explicit complexity threshold `n ≤ d * (1 + log ε⁻¹)`.

## Source correspondence

* `20230202-std-exp-tract.tex`:
  - Section 1, class $\mathcal{A}$ of separable $L_2$-embedded Banach function spaces with
    continuous point evaluations and weighted Hilbert spaces of analytic functions on $\mathbb{T}^d$
    satisfying equation `(1)`:
    `Papers.arxiv_2205_04141.instSeparableSpaceLpTwoNatComplex`,
    `Papers.arxiv_2205_04141.instFunctionSpaceL2AnalyticTorus`,
    `Papers.arxiv_2205_04141.not_finiteDimensional_lpTwoNat_complex`,
    `Papers.arxiv_2205_04141.linearWidth_analyticTorus`,
    `Papers.arxiv_2205_04141.gelfandWidth_analyticTorus`,
    `Papers.arxiv_2205_04141.gelfandWidth_analyticTorus_pos`,
    `Papers.arxiv_2205_04141.exists_nat_gelfandWidth_analyticTorus_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04141

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### 1. Infinite-Dimensional Separable Carrier `lp (fun _ : ℕ ↦ ℂ) 2` -/

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ ℂ) 2` is separable. -/
scoped instance instSeparableSpaceLpTwoNatComplex :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
  lp.separableSpace (by simp)

/-- The sequence space `lp (fun _ : ℕ ↦ ℂ) 2` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lpTwoNat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  set m : ℕ := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  let e : Fin (m + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 i.1 (1 : ℂ)
  have hli : LinearIndependent ℂ e :=
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℂ) (p := 2)).comp _ Fin.val_injective
  have hle : m + 1 ≤ m := by
    simpa [m] using hli.fintype_card_le_finrank
  omega

/-! ### 2. Symmetric Multi-Coordinate Frequency Enumeration on `UnitAddTorus (Fin d)` -/

/-- Symmetric frequency enumeration `ℕ → (Fin d → ℤ)` on the `d`-dimensional torus cycling across
all `d` coordinate axes with positive integer frequencies `k / d + 1`. -/
def analyticTorusFreq (d : ℕ) (k : ℕ) (j : Fin d) : ℤ :=
  if j.1 = k % d then ((k / d + 1 : ℕ) : ℤ) else 0

theorem analyticTorusFreq_def (d k : ℕ) :
    analyticTorusFreq d k =
      fun j : Fin d ↦ if j.1 = k % d then ((k / d + 1 : ℕ) : ℤ) else 0 :=
  (rfl)

@[simp, grind =] theorem analyticTorusFreq_apply (d k : ℕ) (j : Fin d) :
    analyticTorusFreq d k j = if j.1 = k % d then ((k / d + 1 : ℕ) : ℤ) else 0 :=
  (rfl)

/-- For `d ≥ 1`, the frequency enumeration `analyticTorusFreq d : ℕ → (Fin d → ℤ)` is injective. -/
theorem analyticTorusFreq_injective {d : ℕ} [NeZero d] :
    Function.Injective (analyticTorusFreq d) := by
  intro k₁ k₂ h
  have hd : 0 < d := NeZero.pos d
  let j₁ : Fin d := ⟨k₁ % d, Nat.mod_lt k₁ hd⟩
  have hj := congr_fun h j₁
  simp only [analyticTorusFreq_apply, j₁, ↓reduceIte] at hj
  split_ifs at hj with hmod
  · have hdiv : k₁ / d = k₂ / d := Nat.succ.inj (Int.ofNat.inj hj)
    rw [← Nat.div_add_mod k₁ d, ← Nat.div_add_mod k₂ d, hdiv, hmod]
  · exact absurd (Int.ofNat.inj hj) (Nat.succ_ne_zero _)

/-- Along the arithmetic progression `m * d + j.1`, coordinate `j : Fin d` takes every positive
integer frequency `m + 1`. -/
theorem analyticTorusFreq_mul_add_val {d : ℕ} (m : ℕ) (j : Fin d) :
    analyticTorusFreq d (m * d + j.1) j = ((m + 1 : ℕ) : ℤ) := by
  have hd : 0 < d := (Nat.zero_le j.1).trans_lt j.2
  have hmod : (m * d + j.1) % d = j.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hdiv : (m * d + j.1) / d = m := by
    rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero]
  simp [analyticTorusFreq_apply, hmod, hdiv]

/-- Every coordinate `j : Fin d` has infinitely many active frequencies `k : ℕ` with
`analyticTorusFreq d k j ≠ 0`. -/
theorem infinite_setOf_analyticTorusFreq_ne_zero {d : ℕ} (j : Fin d) :
    Set.Infinite {k : ℕ | analyticTorusFreq d k j ≠ 0} := by
  have hd : 0 < d := (Nat.zero_le j.1).trans_lt j.2
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ m * d + j.1) ?_ fun m ↦ ?_
  · intro m₁ m₂ hm
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel hm)
  · rw [Set.mem_ofPred_eq, analyticTorusFreq_mul_add_val]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)

/-- The enumerated Fourier monomials `k ↦ UnitAddTorus.mFourierLp 2 (analyticTorusFreq d k)` form an
orthonormal sequence in `L_2` of the unit torus. -/
theorem orthonormal_mFourierLp_analyticTorusFreq {d : ℕ} [NeZero d] :
    Orthonormal ℂ (fun k : ℕ ↦ UnitAddTorus.mFourierLp 2 (analyticTorusFreq d k)) :=
  UnitAddTorus.orthonormal_mFourier.comp _ analyticTorusFreq_injective

private lemma orthonormal_toLp_mFourier_volume (d : ℕ) :
    Orthonormal ℂ (fun n : Fin d → ℤ ↦
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier n)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [ContinuousMap.inner_toLp]
  have hcongr : (fun x : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier n x * conj (UnitAddTorus.mFourier m x)) =
      fun x ↦ UnitAddTorus.mFourier (-m + n) x := by
    ext x
    rw [mul_comm, ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add]
  rw [hcongr, TauCeti.UnitAddTorus.integral_mFourier]
  have heq : (-m + n = 0) ↔ (m = n) := neg_add_eq_zero
  simp [heq]

/-- The enumerated Fourier monomials mapped into `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))`
via `ContinuousMap.toLp` form an orthonormal sequence. -/
theorem orthonormal_toLp_mFourier_analyticTorusFreq {d : ℕ} [NeZero d] :
    Orthonormal ℂ (fun k : ℕ ↦
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier (analyticTorusFreq d k))) :=
  (orthonormal_toLp_mFourier_volume d).comp _ analyticTorusFreq_injective

/-! ### 3. Exponential Decay Weights and Uniformly Convergent Analytic Torus Series -/

/-- Symmetric exponential Fourier decay weight `exp (-(k / d + 1))` at index `k`. -/
noncomputable def analyticTorusDecay (d : ℕ) (k : ℕ) : ℝ :=
  Real.exp (-((k / d + 1 : ℕ) : ℝ))

theorem analyticTorusDecay_def (d k : ℕ) :
    analyticTorusDecay d k = Real.exp (-((k / d + 1 : ℕ) : ℝ)) :=
  (rfl)

/-- Every exponential decay weight `analyticTorusDecay d k` is strictly positive. -/
theorem analyticTorusDecay_pos (d k : ℕ) : 0 < analyticTorusDecay d k :=
  Real.exp_pos _

/-- Every exponential decay weight `analyticTorusDecay d k` is nonnegative. -/
theorem analyticTorusDecay_nonneg (d k : ℕ) : 0 ≤ analyticTorusDecay d k :=
  (analyticTorusDecay_pos d k).le

/-- For every `d : ℕ`, the decay sequence `analyticTorusDecay d` is antitone. -/
theorem antitone_analyticTorusDecay (d : ℕ) : Antitone (analyticTorusDecay d) := by
  intro k₁ k₂ hk
  rw [analyticTorusDecay_def, analyticTorusDecay_def, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast Nat.succ_le_succ (Nat.div_le_div_right hk)

/-- For `d ≥ 1`, the exponential decay weight `analyticTorusDecay d` is summable over `ℕ`. -/
theorem summable_analyticTorusDecay (d : ℕ) [NeZero d] :
    Summable (analyticTorusDecay d) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let r : ℝ := Real.exp (-(1 / (d : ℝ)))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  refine (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (analyticTorusDecay_nonneg d)
    fun k ↦ ?_
  have hdiv_lt : k < d * (k / d + 1) := by
    have h1 := Nat.div_add_mod k d
    have h2 := Nat.mod_lt k hd
    nlinarith
  have hk_le : (k : ℝ) / (d : ℝ) ≤ ((k / d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀' hdR]
    exact_mod_cast hdiv_lt.le
  calc
    analyticTorusDecay d k = Real.exp (-((k / d + 1 : ℕ) : ℝ)) := rfl
    _ ≤ Real.exp (-((k : ℝ) / (d : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hk_le)
    _ = Real.exp ((k : ℝ) * (-(1 / (d : ℝ)))) := by ring_nf
    _ = r ^ k := Real.exp_nat_mul _ k

private lemma completeSpace_continuousMap_torus (d : ℕ) :
    CompleteSpace C(UnitAddTorus (Fin d), ℂ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (UnitAddTorus (Fin d)) ℂ).completeSpace

private lemma norm_analyticTorusTerm_le (d : ℕ) (c : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ‖((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)‖ ≤
      analyticTorusDecay d k * ‖c‖ := by
  rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (analyticTorusDecay_nonneg d k)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero c k)
    (analyticTorusDecay_nonneg d k)

private lemma summable_norm_analyticTorusSeries {d : ℕ} [NeZero d]
    (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun k : ℕ ↦
      ‖((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)‖) :=
  ((summable_analyticTorusDecay d).mul_right ‖c‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_analyticTorusTerm_le d c)

/-- For `d ≥ 1` and `c : lp (fun _ : ℕ ↦ ℂ) 2`, the weighted Fourier series
`k ↦ ((analyticTorusDecay d k : ℂ) * c k) • mFourier (analyticTorusFreq d k)` is summable in
`C(UnitAddTorus (Fin d), ℂ)`. -/
theorem summable_analyticTorusSeries {d : ℕ} [NeZero d] (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun k : ℕ ↦
      ((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)) := by
  have : CompleteSpace C(UnitAddTorus (Fin d), ℂ) := completeSpace_continuousMap_torus d
  exact Summable.of_norm (summable_norm_analyticTorusSeries c)

private lemma norm_tsum_analyticTorusSeries_le {d : ℕ} [NeZero d] (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖∑' k : ℕ,
      ((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)‖ ≤
      (∑' k : ℕ, analyticTorusDecay d k) * ‖c‖ := by
  refine (norm_tsum_le_tsum_norm (summable_norm_analyticTorusSeries c)).trans ?_
  calc
    (∑' k : ℕ,
        ‖((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)‖) ≤
      ∑' k : ℕ, analyticTorusDecay d k * ‖c‖ :=
        Summable.tsum_le_tsum (norm_analyticTorusTerm_le d c)
          (summable_norm_analyticTorusSeries c) ((summable_analyticTorusDecay d).mul_right ‖c‖)
    _ = (∑' k : ℕ, analyticTorusDecay d k) * ‖c‖ := tsum_mul_right

/-- Continuous `ℂ`-linear embedding sending `c : lp (fun _ : ℕ ↦ ℂ) 2` to the uniformly convergent
multivariate analytic trigonometric series
`∑' k : ℕ, ((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)` in
`C(UnitAddTorus (Fin d), ℂ)`. -/
noncomputable def analyticTorusContinuousMapCLM (d : ℕ) [NeZero d] :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' k : ℕ,
        ((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k)
      map_add' := fun c₁ c₂ ↦ by
        have hcongr : (fun k : ℕ ↦
            ((analyticTorusDecay d k : ℂ) * (c₁ + c₂) k) •
              UnitAddTorus.mFourier (analyticTorusFreq d k)) =
            fun k ↦
              ((analyticTorusDecay d k : ℂ) * c₁ k) •
                  UnitAddTorus.mFourier (analyticTorusFreq d k) +
                ((analyticTorusDecay d k : ℂ) * c₂ k) •
                  UnitAddTorus.mFourier (analyticTorusFreq d k) := by
          ext k x
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, lp.coeFn_add,
            Pi.add_apply, smul_eq_mul]
          ring
        rw [hcongr,
          (summable_analyticTorusSeries c₁).tsum_add (summable_analyticTorusSeries c₂)]
      map_smul' := fun a c ↦ by
        have hcongr : (fun k : ℕ ↦
            ((analyticTorusDecay d k : ℂ) * (a • c) k) •
              UnitAddTorus.mFourier (analyticTorusFreq d k)) =
            fun k ↦ a • (((analyticTorusDecay d k : ℂ) * c k) •
              UnitAddTorus.mFourier (analyticTorusFreq d k)) := by
          ext k x
          simp only [lp.coeFn_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
          ring
        simp only [RingHom.id_apply, hcongr, tsum_const_smul'' a] }
    (∑' k : ℕ, analyticTorusDecay d k)
    norm_tsum_analyticTorusSeries_le

theorem analyticTorusContinuousMapCLM_def (d : ℕ) [NeZero d]
    (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    analyticTorusContinuousMapCLM d c =
      ∑' k : ℕ,
        ((analyticTorusDecay d k : ℂ) * c k) • UnitAddTorus.mFourier (analyticTorusFreq d k) :=
  (rfl)

/-- Pointwise evaluation of `analyticTorusContinuousMapCLM d c` at `x : UnitAddTorus (Fin d)`. -/
theorem analyticTorusContinuousMapCLM_apply_apply {d : ℕ} [NeZero d]
    (c : lp (fun _ : ℕ ↦ ℂ) 2) (x : UnitAddTorus (Fin d)) :
    analyticTorusContinuousMapCLM d c x =
      ∑' k : ℕ,
        ((analyticTorusDecay d k : ℂ) * c k) * UnitAddTorus.mFourier (analyticTorusFreq d k) x := by
  rw [analyticTorusContinuousMapCLM_def]
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
    (ContinuousMap.evalCLM ℂ x).map_tsum (summable_analyticTorusSeries c)

@[simp, grind =] theorem analyticTorusContinuousMapCLM_single {d : ℕ} [NeZero d]
    (k : ℕ) (z : ℂ) :
    analyticTorusContinuousMapCLM d (lp.single 2 k z) =
      ((analyticTorusDecay d k : ℂ) * z) • UnitAddTorus.mFourier (analyticTorusFreq d k) := by
  rw [analyticTorusContinuousMapCLM_def, tsum_eq_single k]
  · simp
  · intro j hj
    ext x
    simp [lp.single_apply, Pi.single_eq_of_ne hj]

/-- Composing `analyticTorusContinuousMapCLM d` with `ContinuousMap.toLp 2 volume ℂ` expands as an
`L_2`-convergent orthogonal Fourier series. -/
theorem toLp_analyticTorusContinuousMapCLM_apply {d : ℕ} [NeZero d]
    (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (analyticTorusContinuousMapCLM d c) =
      ∑' k : ℕ, ((analyticTorusDecay d k : ℂ) * c k) •
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (UnitAddTorus.mFourier (analyticTorusFreq d k)) := by
  rw [analyticTorusContinuousMapCLM_def]
  simpa only [map_smul] using
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ).map_tsum
      (summable_analyticTorusSeries c)

/-- Taking the `L_2` inner product with the `j`-th enumerated Fourier mode recovers
`(analyticTorusDecay d j : ℂ) * c j`. -/
theorem inner_toLp_mFourier_analyticTorusContinuousMapCLM {d : ℕ} [NeZero d]
    (c : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    ⟪ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier (analyticTorusFreq d j)),
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (analyticTorusContinuousMapCLM d c)⟫_ℂ =
      (analyticTorusDecay d j : ℂ) * c j := by
  set φ : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := fun k ↦
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (UnitAddTorus.mFourier (analyticTorusFreq d k))
  have horth : Orthonormal ℂ φ := orthonormal_toLp_mFourier_analyticTorusFreq
  have hsum : Summable (fun k : ℕ ↦ ((analyticTorusDecay d k : ℂ) * c k) • φ k) := by
    simpa only [φ, map_smul] using
      (summable_analyticTorusSeries c).mapL
        (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ)
  rw [toLp_analyticTorusContinuousMapCLM_apply]
  change (innerSL ℂ (φ j)) (∑' k : ℕ, ((analyticTorusDecay d k : ℂ) * c k) • φ k) = _
  rw [(innerSL ℂ (φ j)).map_tsum hsum, tsum_eq_single j]
  · simp [innerSL_apply_apply, horth.1 j]
  · intro k hkj
    simp [innerSL_apply_apply, horth.inner_eq_zero hkj.symm]

/-- The canonical composition `ContinuousMap.toLp 2 volume ℂ ∘L analyticTorusContinuousMapCLM d`
into `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))` is injective. -/
theorem injective_toLp_comp_analyticTorusContinuousMapCLM (d : ℕ) [NeZero d] :
    Function.Injective
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ∘L
        analyticTorusContinuousMapCLM d) := by
  intro c₁ c₂ h
  ext j
  have hin :
      ⟪ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (UnitAddTorus.mFourier (analyticTorusFreq d j)),
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (analyticTorusContinuousMapCLM d c₁)⟫_ℂ =
      ⟪ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (UnitAddTorus.mFourier (analyticTorusFreq d j)),
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (analyticTorusContinuousMapCLM d c₂)⟫_ℂ := by
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply] using
      congr_arg (inner ℂ (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier (analyticTorusFreq d j)))) h
  rw [inner_toLp_mFourier_analyticTorusContinuousMapCLM,
    inner_toLp_mFourier_analyticTorusContinuousMapCLM] at hin
  have hw_ne : (analyticTorusDecay d j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (analyticTorusDecay_pos d j).ne'
  exact mul_left_cancel₀ hw_ne hin

/-- The continuous-function embedding `analyticTorusContinuousMapCLM d` is injective. -/
theorem analyticTorusContinuousMapCLM_injective (d : ℕ) [NeZero d] :
    Function.Injective (analyticTorusContinuousMapCLM d) := by
  intro c₁ c₂ h
  exact injective_toLp_comp_analyticTorusContinuousMapCLM d (by simp [h])

/-! ### 4. `FunctionSpaceL2` Instance on `(UnitAddTorus (Fin d), volume)` -/

/-- Weighted analytic trigonometric series space `lp (fun _ : ℕ ↦ ℂ) 2` embedded in
`L_2(UnitAddTorus (Fin d), volume)` with continuous point evaluations. -/
@[no_expose] noncomputable scoped instance instFunctionSpaceL2AnalyticTorus (d : ℕ) [NeZero d] :
    MeasureTheory.FunctionSpaceL2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d))
      MeasureTheory.volume :=
  let hmem : ∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
      MemLp (analyticTorusContinuousMapCLM d c : UnitAddTorus (Fin d) → ℂ) 2
        (volume : Measure (UnitAddTorus (Fin d))) := fun c ↦
    MemLp.of_bound (analyticTorusContinuousMapCLM d c).continuous.measurable.aestronglyMeasurable
      ‖analyticTorusContinuousMapCLM d c‖
      (Filter.Eventually.of_forall fun x ↦
        ContinuousMap.norm_coe_le_norm (analyticTorusContinuousMapCLM d c) x)
  { coeCLM := (ContinuousLinearMap.pi fun x : UnitAddTorus (Fin d) ↦
        ContinuousMap.evalCLM ℂ x) ∘L analyticTorusContinuousMapCLM d
    coeCLM_injective := DFunLike.coe_injective.comp (analyticTorusContinuousMapCLM_injective d)
    memLp := hmem
    toLpCLM := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ∘L
      analyticTorusContinuousMapCLM d
    toLpCLM_eq := fun c ↦ by
      rw [Lp.ext_iff]
      exact (ContinuousMap.coeFn_toLp volume (analyticTorusContinuousMapCLM d c)).trans
        (hmem c).coeFn_toLp.symm }

theorem coeCLM_analyticTorus_apply {d : ℕ} [NeZero d]
    (c : lp (fun _ : ℕ ↦ ℂ) 2) (x : UnitAddTorus (Fin d)) :
    FunctionSpaceL2.coeCLM (𝕜 := ℂ) (F := lp (fun _ : ℕ ↦ ℂ) 2) (D := UnitAddTorus (Fin d))
      (μ := volume) c x = analyticTorusContinuousMapCLM d c x :=
  (rfl)

/-- The canonical `L_2` map of `instFunctionSpaceL2AnalyticTorus d` equals
`ContinuousMap.toLp 2 volume ℂ ∘L analyticTorusContinuousMapCLM d`. -/
theorem toLpCLM_analyticTorus (d : ℕ) [NeZero d] :
    FunctionSpaceL2.toLpCLM (𝕜 := ℂ) (F := lp (fun _ : ℕ ↦ ℂ) 2) (D := UnitAddTorus (Fin d))
      (μ := volume) =
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ∘L
        analyticTorusContinuousMapCLM d :=
  (rfl)

/-- The canonical `L_2` embedding `FunctionSpaceL2.toLpCLM` on `instFunctionSpaceL2AnalyticTorus d`
is injective. -/
theorem injective_toLpCLM_analyticTorus (d : ℕ) [NeZero d] :
    Function.Injective
      (FunctionSpaceL2.toLpCLM (𝕜 := ℂ) (F := lp (fun _ : ℕ ↦ ℂ) 2) (D := UnitAddTorus (Fin d))
        (μ := volume)) :=
  injective_toLp_comp_analyticTorusContinuousMapCLM d

/-! ### 5. Exact Linear Widths, Exact Gelfand Widths, and Exponential Tractability Witness -/

/-- Exact $n$-th linear width of the weighted analytic trigonometric space on
`UnitAddTorus (Fin d)`: `linearWidth = exp (-(n / d + 1))`. -/
theorem linearWidth_analyticTorus (d : ℕ) [NeZero d] (n : ℕ) :
    MeasureTheory.linearWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d))
      MeasureTheory.volume n = Real.exp (-((n / d + 1 : ℕ) : ℝ)) := by
  set T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    FunctionSpaceL2.toLpCLM (𝕜 := ℂ) (F := lp (fun _ : ℕ ↦ ℂ) 2) (D := UnitAddTorus (Fin d))
      (μ := volume)
  rw [linearWidth_eq_singularValue, ← analyticTorusDecay_def d n]
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
  set φ : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := fun i ↦
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (UnitAddTorus.mFourier (analyticTorusFreq d i))
  have horth : Orthonormal ℂ φ := orthonormal_toLp_mFourier_analyticTorusFreq
  have hTb : ∀ i : ℕ, T (b i) = (analyticTorusDecay d i : ℂ) • φ i := fun i ↦ by
    have hbi : b i = lp.single 2 i (1 : ℂ) := (b.repr_symm_single i).symm
    have hT_eq : T = ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ∘L
        analyticTorusContinuousMapCLM d := toLpCLM_analyticTorus d
    rw [hbi, hT_eq, ContinuousLinearMap.comp_apply, analyticTorusContinuousMapCLM_single,
      mul_one, map_smul]
  have hpair : Pairwise fun i j : ℕ ↦ ⟪T (b i), T (b j)⟫_ℂ = 0 := by
    intro i j hij
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, horth.inner_eq_zero hij, mul_zero,
      mul_zero]
  have hnorm : ∀ i : ℕ, ‖T (b i)‖ = analyticTorusDecay d i := fun i ↦ by
    rw [hTb i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (analyticTorusDecay_nonneg d i),
      horth.1 i, mul_one]
  refine le_antisymm ?_ ?_
  · have hle := b.singularValue_le_of_pairwise_inner_eq_zero hpair
      (n := n) (s := Finset.range n) (by simp)
      (c := ⟨analyticTorusDecay d n, analyticTorusDecay_nonneg d n⟩)
      fun i hi ↦ by
        rw [hnorm i]
        exact antitone_analyticTorusDecay d (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    exact NNReal.coe_le_coe.mpr hle
  · exact b.le_singularValue_of_pairwise_inner_eq_zero hpair
      (n := n) (s := Finset.range (n + 1)) (by simp)
      (c := analyticTorusDecay d n) fun i hi ↦ by
        rw [hnorm i]
        exact antitone_analyticTorusDecay d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Exact $n$-th Gelfand width of the weighted analytic trigonometric space on
`UnitAddTorus (Fin d)`: `gelfandWidth = exp (-(n / d + 1))`. -/
theorem gelfandWidth_analyticTorus (d : ℕ) [NeZero d] (n : ℕ) :
    MeasureTheory.gelfandWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d))
      MeasureTheory.volume n = Real.exp (-((n / d + 1 : ℕ) : ℝ)) := by
  refine le_antisymm ?_ ?_
  · exact (gelfandWidth_le_linearWidth n).trans_eq (linearWidth_analyticTorus d n)
  · rw [← linearWidth_analyticTorus d n, linearWidth_eq_singularValue,
      ← ContinuousLinearMap.gelfandNumber_eq_singularValue]
    exact gelfandNumber_le_gelfandWidth n

/-- Every Gelfand width of the weighted analytic trigonometric space on `UnitAddTorus (Fin d)` is
strictly positive. -/
theorem gelfandWidth_analyticTorus_pos (d : ℕ) [NeZero d] (n : ℕ) :
    0 < MeasureTheory.gelfandWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d))
      MeasureTheory.volume n := by
  rw [gelfandWidth_analyticTorus]
  exact Real.exp_pos _

/-- For every `d ≥ 1` and `ε ∈ (0, 1]`, choosing `n = d * ⌊log ε⁻¹⌋₊` achieves
`n ≤ d * (1 + log ε⁻¹)` and `gelfandWidth ... n ≤ ε`. -/
theorem exists_nat_gelfandWidth_analyticTorus_le_of_mem_Ioc (d : ℕ) [NeZero d] {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ n : ℕ, (n : ℝ) ≤ (d : ℝ) * (1 + Real.log ε⁻¹) ∧
      MeasureTheory.gelfandWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d))
        MeasureTheory.volume n ≤ ε := by
  have hd : 0 < d := NeZero.pos d
  have hε_pos : 0 < ε := hε.1
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε.2
  have hlog_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hinv_ge
  let m : ℕ := ⌊Real.log ε⁻¹⌋₊
  refine ⟨d * m, ?_, ?_⟩
  · rw [Nat.cast_mul]
    have hm_le : (m : ℝ) ≤ 1 + Real.log ε⁻¹ := (Nat.floor_le hlog_nn).trans (by linarith)
    exact mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg d)
  · rw [gelfandWidth_analyticTorus, Nat.mul_div_right m hd]
    have hlt : Real.log ε⁻¹ < ((m + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.log ε⁻¹)
    calc
      Real.exp (-((m + 1 : ℕ) : ℝ)) ≤ Real.exp (-Real.log ε⁻¹) :=
        Real.exp_le_exp.mpr (neg_le_neg hlt.le)
      _ = Real.exp (Real.log ε) := by rw [Real.log_inv, neg_neg]
      _ = ε := Real.exp_log hε_pos

/-- For every `d ≥ 1` and `ε ∈ (0, 1)`, there exists `n : ℕ` with `(n : ℝ) ≤ d * (1 + log ε⁻¹)` and
`gelfandWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d)) volume n ≤ ε`. -/
theorem exists_nat_gelfandWidth_analyticTorus_le (d : ℕ) [NeZero d] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, (n : ℝ) ≤ (d : ℝ) * (1 + Real.log ε⁻¹) ∧
      MeasureTheory.gelfandWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin d))
        MeasureTheory.volume n ≤ ε :=
  exists_nat_gelfandWidth_analyticTorus_le_of_mem_Ioc d ⟨hε.1, hε.2.le⟩

end Papers.arxiv_2205_04141
