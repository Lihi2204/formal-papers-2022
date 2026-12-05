module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.OptimalControlAdjoint

import Papers.arxiv_2208_01980.OptimalControlExistence
import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pontryagin Optimal Control Characterization and Source Discrepancies (`Sec 7.3 & 7.5`)

Needle-variation Pontryagin Maximum Principle necessary conditions and source-discrepancy
counterexamples for Multi-Drug Therapy (MDT) and delayed MDT plus corticosteroid optimal control in
Nayak et al. (`arXiv:2208.01980v1`). Pointwise Hamiltonian minimization and backward adjoint ODE
well-posedness live in `Papers.arxiv_2208_01980.OptimalControlAdjoint`.

## Main declarations

- `Papers.arxiv_2208_01980.pontryagin_mdtOptimalControl`,
  `Papers.arxiv_2208_01980.pontryagin_mdtCubicOptimalControl`,
  `Papers.arxiv_2208_01980.pontryagin_steroidOptimalControl`: Pontryagin Maximum Principle
  necessary conditions linking optimal controls, backward adjoint trajectories, and feedback laws.
- `Papers.arxiv_2208_01980.printedControlD13_ne_mdtOptimalControlD1_two`,
  `Papers.arxiv_2208_01980.printedControlD23_ne_mdtCubicOptimalControlD2_two`,
  `Papers.arxiv_2208_01980.printedControlD33_ne_mdtOptimalControlD3_one`,
  `Papers.arxiv_2208_01980.printedSteroidControlC_ne_steroidOptimalControlC`,
  `Papers.arxiv_2208_01980.printedSteroidAdjoint0_ne_steroidAdjointField_zero`: concrete
  counterexamples witnessing typographical errors in `main.tex` L946–951 and L1177–1196.

## Source correspondence

- Section 7.3 (`main.tex` L913–951): `pontryagin_mdtOptimalControl`,
  `pontryagin_mdtCubicOptimalControl`.
- Section 7.5 (`main.tex` L1159–1196): `pontryagin_steroidOptimalControl`.

## Formalization notes

- `main.tex` L946 & L1190 print $I$ instead of $B$ in $D_{13}^*$; L949 & L1193 print $B$ instead of
  $I$ in $D_{23}^*$; L951 & L1195 print $\lambda_2$ instead of $\lambda_3$ in $D_{33}^*$; L1177
  prints $D_{31}(1-\tau)$ instead of $D_{31}(t-\tau)$; L1196 prints $+S\lambda_1/(2T)$ and
  $D_{33}\max$ instead of $-S\lambda_1/(2W_C)$ and $C\max$.
-/

public section

namespace Papers.arxiv_2208_01980

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3: Pontryagin Maximum Principle characterization -/

section PontryaginCharacterization

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]
private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add3_le a b c]
private lemma abs_sub3_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  linarith [abs_sub (a - b) c, abs_sub a b]

private noncomputable def matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i, ∑ j, A i j • (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))

private lemma matCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : matCLM A v i = ∑ j : Fin n, A i j * v j := by
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) (matCLM A v) = _
  simp only [matCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sum,
    map_smul, smul_eq_mul, EuclideanSpace.coe_proj]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single i (fun _ _ h ↦ by
    simp [Ne.symm h]) (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (by simp [mul_comm])

private lemma matCLM_adjoint_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (matCLM A).adjoint u i = ∑ j : Fin n, A j i * u j := by
  have hi : (matCLM A).adjoint u i =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((matCLM A).adjoint u) := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hi, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, matCLM_apply, mul_comm]; congr 1
  exact (Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (by simp)

private lemma norm_matCLM_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖matCLM A‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  have hp (j : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (PiLp.norm_apply_le v j).trans_eq (one_mul _).symm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
    PiLp.norm_single, norm_one, mul_one]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp j)

private lemma continuous_matCLM {α : Type*} [TopologicalSpace α] {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Continuous fun a ↦ M a i j) :
    Continuous fun a ↦ matCLM (M a) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ (hM i j).smul continuous_const

private lemma qmp_add_Icc {a b c d t₀ : ℝ}
    (hmap : MapsTo (fun s : ℝ ↦ s + t₀) (Icc a b) (Icc c d)) :
    QuasiMeasurePreserving (fun s ↦ s + t₀) (volume.restrict (Icc a b))
      (volume.restrict (Icc c d)) := by
  have hm : Measurable (fun s : ℝ ↦ s + t₀) := measurable_id.add_const t₀
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hz ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA] at *
  exact measure_mono_null (t := (fun s : ℝ ↦ s + t₀) ⁻¹' (A ∩ Icc c d))
    (fun s (hs : s ∈ (fun s ↦ s + t₀) ⁻¹' A ∩ Icc a b) ↦ ⟨hs.1, hmap hs.2⟩)
    (((measurePreserving_add_right (volume : Measure ℝ) t₀).measure_preimage
      (hA.inter measurableSet_Icc).nullMeasurableSet).trans hz)

private lemma mdtAdjointField_eq_steroid (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x lam =
      steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ 0 x lam := by ext i; fin_cases i <;> simp

private abbrev BoxCtrl9 (u_max : Fin 9 → ℝ) := {u : Fin 9 → ℝ // ∀ k, u k ∈ Icc 0 (u_max k)}
private noncomputable def bumpDeriv (R t : ℝ) : ℝ := max 0 (min 1 (R + 1 - |t|))
private noncomputable def c1Clamp (R s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, bumpDeriv R t

private lemma continuous_bumpDeriv (R : ℝ) : Continuous (bumpDeriv R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
private lemma bumpDeriv_nonneg (R t : ℝ) : 0 ≤ bumpDeriv R t := le_max_left _ _
private lemma bumpDeriv_le_one (R t : ℝ) : bumpDeriv R t ≤ 1 := max_le zero_le_one (min_le_left _ _)
private lemma bumpDeriv_eq_one {R t : ℝ} (ht : |t| ≤ R) : bumpDeriv R t = 1 := by
  dsimp only [bumpDeriv]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
private lemma bumpDeriv_eq_zero {R t : ℝ} (ht : R + 1 ≤ |t|) : bumpDeriv R t = 0 := by
  dsimp only [bumpDeriv]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma hasDerivAt_c1Clamp (R s : ℝ) : HasDerivAt (c1Clamp R) (bumpDeriv R s) s :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_bumpDeriv R).intervalIntegrable 0 s)
    (continuous_bumpDeriv R).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_bumpDeriv R).continuousAt
private lemma continuous_c1Clamp (R : ℝ) : Continuous (c1Clamp R) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_c1Clamp R s).continuousAt

private lemma c1Clamp_eq_self {R s : ℝ} (hs : |s| ≤ R) : c1Clamp R s = s := by
  have hcon : ∫ t in (0 : ℝ)..s, bumpDeriv R t = ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ bumpDeriv_eq_one <| by
      rcases le_total 0 s with hs0 | hs0
      · rw [uIcc_of_le hs0, abs_of_nonneg ht.1] at *; linarith [ht.2, le_abs_self s]
      · rw [uIcc_of_ge hs0] at ht; rw [abs_of_nonpos ht.2]; linarith [ht.1, abs_of_nonpos hs0]
  simp only [c1Clamp, hcon, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private lemma c1Clamp_neg (R s : ℝ) : c1Clamp R (-s) = -c1Clamp R s := by
  have hb : (fun t ↦ bumpDeriv R (-t)) = bumpDeriv R := funext fun t ↦ by simp [bumpDeriv]
  have h := intervalIntegral.integral_comp_neg (f := bumpDeriv R) (a := -s) (b := 0)
  rw [hb, neg_zero, neg_neg, intervalIntegral.integral_symm] at h
  change -c1Clamp R (-s) = c1Clamp R s at h; linarith

private lemma abs_c1Clamp_le {R s : ℝ} (hR : 0 ≤ R) : |c1Clamp R s| ≤ R + 1 := by
  have hpos {t : ℝ} (ht : 0 ≤ t) : |c1Clamp R t| ≤ R + 1 := by
    have hle {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ R + 1) : |c1Clamp R u| ≤ R + 1 := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
        (f := bumpDeriv R) (C := 1) fun r _ ↦
          (Real.norm_of_nonneg (bumpDeriv_nonneg R r)).symm ▸ bumpDeriv_le_one R r
      rw [sub_zero, one_mul, abs_of_nonneg hu0] at hn; exact hn.trans hu
    rcases le_total t (R + 1) with ht1 | ht1
    · exact hle ht ht1
    · have h0 : ∫ r in (R + 1)..t, bumpDeriv R r = 0 := by
        rw [show (0 : ℝ) = ∫ _ in (R + 1)..t, (0 : ℝ) by simp]
        refine intervalIntegral.integral_congr fun r hr ↦ bumpDeriv_eq_zero ?_
        rw [uIcc_of_le ht1] at hr; rw [abs_of_nonneg (by linarith [hr.1])]; exact hr.1
      rw [c1Clamp, ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_bumpDeriv R).intervalIntegrable 0 (R + 1))
        ((continuous_bumpDeriv R).intervalIntegrable (R + 1) t), h0, add_zero]
      exact hle (by linarith) le_rfl
  rcases le_total 0 s with hs | hs
  · exact hpos hs
  · rw [← neg_neg s, c1Clamp_neg, abs_neg]; exact hpos (neg_nonneg.mpr hs)

private lemma norm_le_sum_abs_fin4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3| :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hs (i : Fin 4) : (x i) ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
    rw [hs 0, hs 1, hs 2, hs 3]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]

private noncomputable def boxCtrlLag (isCubic : Bool) (P Q W_R W_C : ℝ) (u : Fin 9 → ℝ) : ℝ :=
  P * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 3) +
    Q * ((u 3) ^ 2 + (u 4) ^ 2 + (if isCubic then (u 5) ^ 3 else (u 5) ^ 2)) +
    W_R * ((u 6) ^ 2 + (u 7) ^ 2) + W_C * (u 8) ^ 2

private noncomputable def packCtrl (d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : Fin 9 → ℝ
  | 0 => d₁ 0 | 1 => d₁ 1 | 2 => d₁ 2 | 3 => d₂ 0 | 4 => d₂ 1
  | 5 => d₂ 2 | 6 => d₃ 0 | 7 => d₃ 1 | 8 => c
private noncomputable def unpackD1 (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 0, u 1, u 2]
private noncomputable def unpackD2 (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 3, u 4, u 5]
private noncomputable def unpackD3 (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 6, u 7]

private noncomputable def augField (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ)) :
    EuclideanSpace ℝ (Fin 4) :=
  let y := p.1; let u := p.2
  let x0 := c1Clamp R_tr (y 0); let x1 := c1Clamp R_tr (y 1); let x2 := c1Clamp R_tr (y 2)
  WithLp.toLp 2 ![ω - β * x0 * x2 - (γ + μ₁ + u 0 + u 3 - u 6 - u 8) * x0,
    β * x0 * x2 - (δ + μ₁ + u 1 + u 4) * x1,
    (α - (u 5) ^ 2 - u 7) * x1 - (cytokineRemovalSum d + μ₂ + (u 2) ^ 2) * x2,
    x1 + x2 + boxCtrlLag isCubic P Q W_R W_C u]

private lemma augField_apply_zero (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (u : Fin 9 → ℝ) :
    augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u) 0 =
      ω - β * c1Clamp R_tr (y 0) * c1Clamp R_tr (y 2) -
        (γ + μ₁ + u 0 + u 3 - u 6 - u 8) * c1Clamp R_tr (y 0) := rfl

private lemma augField_apply_one (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (u : Fin 9 → ℝ) :
    augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u) 1 =
      β * c1Clamp R_tr (y 0) * c1Clamp R_tr (y 2) -
        (δ + μ₁ + u 1 + u 4) * c1Clamp R_tr (y 1) := rfl

private lemma augField_apply_two (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (u : Fin 9 → ℝ) :
    augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u) 2 =
      (α - (u 5) ^ 2 - u 7) * c1Clamp R_tr (y 1) -
        (cytokineRemovalSum d + μ₂ + (u 2) ^ 2) * c1Clamp R_tr (y 2) := rfl

private lemma augField_apply_three (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (u : Fin 9 → ℝ) :
    augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u) 3 =
      c1Clamp R_tr (y 1) + c1Clamp R_tr (y 2) + boxCtrlLag isCubic P Q W_R W_C u := rfl

private noncomputable def augJacobian (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (R_tr : ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (u : Fin 9 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x0 := c1Clamp R_tr (y 0); let x2 := c1Clamp R_tr (y 2)
  let b0 := bumpDeriv R_tr (y 0); let b1 := bumpDeriv R_tr (y 1); let b2 := bumpDeriv R_tr (y 2)
  !![-(β * x2 + γ + μ₁ + u 0 + u 3 - u 6 - u 8) * b0, 0, -(β * x0) * b2, 0;
     (β * x2) * b0, -(δ + μ₁ + u 1 + u 4) * b1, (β * x0) * b2, 0;
     0, (α - (u 5) ^ 2 - u 7) * b1, -(cytokineRemovalSum d + μ₂ + (u 2) ^ 2) * b2, 0;
     0, b1, b2, 0]

private lemma continuous_augField (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) :
    Continuous (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr) := by
  have hc (j : Fin 4) : Continuous fun p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ) ↦
      c1Clamp R_tr (p.1 j) :=
    (continuous_c1Clamp R_tr).comp ((EuclideanSpace.proj j).continuous.comp continuous_fst)
  have hu (k : Fin 9) : Continuous fun p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ) ↦ p.2 k :=
    (continuous_apply k).comp continuous_snd
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;>
    dsimp [augField, boxCtrlLag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first | fun_prop | (cases isCubic <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop)

private lemma continuous_augJacobian (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (R_tr : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ) ↦
      matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr p.1 p.2) := by
  refine continuous_matCLM fun i j ↦ ?_
  have hc (k : Fin 4) : Continuous fun p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ) ↦
      c1Clamp R_tr (p.1 k) :=
    (continuous_c1Clamp R_tr).comp ((EuclideanSpace.proj k).continuous.comp continuous_fst)
  have hb (k : Fin 4) : Continuous fun p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ) ↦
      bumpDeriv R_tr (p.1 k) :=
    (continuous_bumpDeriv R_tr).comp ((EuclideanSpace.proj k).continuous.comp continuous_fst)
  have hu (k : Fin 9) : Continuous fun p : EuclideanSpace ℝ (Fin 4) × (Fin 9 → ℝ) ↦ p.2 k :=
    (continuous_apply k).comp continuous_snd
  fin_cases i <;> fin_cases j <;> dsimp [augJacobian] <;> fun_prop

private lemma hasFDerivAt_augField (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (u : Fin 9 → ℝ) :
    HasFDerivAt (fun z ↦ augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (z, u))
      (matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr y u)) y := by
  let e := EuclideanSpace.equiv (Fin 4) ℝ; let L := matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr y u)
  change HasFDerivAt (fun z ↦ e.symm fun i ↦
    augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (z, u) i)
    (e.symm.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp L)) y
  refine e.symm.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_pi'.mpr fun i ↦ ?_)
  have hpi (j : Fin 4) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j) y := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).hasFDerivAt
  have hc (j : Fin 4) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ c1Clamp R_tr (z j))
      (bumpDeriv R_tr (y j) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j) y := by
    simpa only [Function.comp_def] using
      (hasDerivAt_c1Clamp R_tr (y j)).comp_hasFDerivAt (h₂ := c1Clamp R_tr) y (hpi j)
  fin_cases i <;> dsimp [augField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · refine (((hasFDerivAt_const ω y).sub (((hc 0).const_mul β).mul (hc 2))).sub
      ((hc 0).const_mul (γ + μ₁ + u 0 + u 3 - u 6 - u 8))).congr_fderiv ?_
    ext v; dsimp [e, L]; simp [matCLM_apply, Fin.sum_univ_four, augJacobian]; ring
  · refine (((hc 0).const_mul β).mul (hc 2) |>.sub
      ((hc 1).const_mul (δ + μ₁ + u 1 + u 4))).congr_fderiv ?_
    ext v; dsimp [e, L]; simp [matCLM_apply, Fin.sum_univ_four, augJacobian]; ring
  · refine (((hc 1).const_mul (α - (u 5) ^ 2 - u 7)).sub
      ((hc 2).const_mul (cytokineRemovalSum d + μ₂ + (u 2) ^ 2))).congr_fderiv ?_
    ext v; dsimp [e, L]; simp [matCLM_apply, Fin.sum_univ_four, augJacobian]; ring
  · refine (((hc 1).add (hc 2)).add
      (hasFDerivAt_const (boxCtrlLag isCubic P Q W_R W_C u) y)).congr_fderiv ?_
    ext v; dsimp [e, L]; simp [matCLM_apply, Fin.sum_univ_four, augJacobian]

private noncomputable def augUbd (u_max : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 9, (u_max k + (u_max k) ^ 2 + (u_max k) ^ 3)

private lemma augUbd_nonneg {u_max : Fin 9 → ℝ} (hu : ∀ k, 0 ≤ u_max k) : 0 ≤ augUbd u_max :=
  Finset.sum_nonneg fun k _ ↦ by have := hu k; positivity

private lemma augUbd_bounds {u_max : Fin 9 → ℝ} (hu : ∀ k, 0 ≤ u_max k) (u : BoxCtrl9 u_max)
    (k : Fin 9) : |u.1 k| ≤ augUbd u_max ∧ (u.1 k) ^ 2 ≤ augUbd u_max ∧
      (u.1 k) ^ 3 ≤ augUbd u_max := by
  have hk := hu k
  have hsum : u_max k + (u_max k) ^ 2 + (u_max k) ^ 3 ≤ augUbd u_max :=
    Finset.single_le_sum (f := fun j ↦ u_max j + (u_max j) ^ 2 + (u_max j) ^ 3)
      (fun j _ ↦ by have := hu j; positivity) (Finset.mem_univ k)
  have h2 : (u.1 k) ^ 2 ≤ (u_max k) ^ 2 := by nlinarith [(u.2 k).1, (u.2 k).2]
  have h3 : (u.1 k) ^ 3 ≤ (u_max k) ^ 3 := pow_le_pow_left₀ (u.2 k).1 (u.2 k).2 3
  have h1 : |u.1 k| ≤ augUbd u_max := by
    rw [abs_of_nonneg (u.2 k).1]
    linarith [(u.2 k).2, sq_nonneg (u_max k), pow_nonneg hk 3]
  exact ⟨h1, by linarith [pow_nonneg hk 3], by linarith [sq_nonneg (u_max k)]⟩

private lemma aug_ctrl_coeff_bounds (γ μ₁ δ α : ℝ) (d : Fin 7 → ℝ) (μ₂ : ℝ)
    {u_max : Fin 9 → ℝ} (hu_max : ∀ k, 0 ≤ u_max k) (u : BoxCtrl9 u_max) :
    let B₀ := |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * augUbd u_max
    |γ + μ₁ + u.1 0 + u.1 3 - u.1 6 - u.1 8| ≤ B₀ ∧
      |δ + μ₁ + u.1 1 + u.1 4| ≤ B₀ ∧
      |α - (u.1 5) ^ 2 - u.1 7| ≤ B₀ ∧
      |cytokineRemovalSum d + μ₂ + (u.1 2) ^ 2| ≤ B₀ := by
  intro B₀
  have hU : 0 ≤ augUbd u_max := augUbd_nonneg hu_max
  have hb := augUbd_bounds hu_max u
  have hnn : 0 ≤ |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_sub3_le (γ + μ₁ + u.1 0 + u.1 3) (u.1 6) (u.1 8)
    have := abs_add4_le γ μ₁ (u.1 0) (u.1 3)
    dsimp only [B₀]; linarith [(hb 0).1, (hb 3).1, (hb 6).1, (hb 8).1,
      abs_nonneg δ, abs_nonneg α, abs_nonneg (cytokineRemovalSum d), abs_nonneg μ₂]
  · have := abs_add4_le δ μ₁ (u.1 1) (u.1 4)
    dsimp only [B₀]; linarith [(hb 1).1, (hb 4).1,
      abs_nonneg γ, abs_nonneg α, abs_nonneg (cytokineRemovalSum d), abs_nonneg μ₂]
  · have := abs_sub3_le α ((u.1 5) ^ 2) (u.1 7)
    dsimp only [B₀]; linarith [abs_of_nonneg (sq_nonneg (u.1 5)), (hb 5).2.1, (hb 7).1,
      abs_nonneg γ, abs_nonneg μ₁, abs_nonneg δ, abs_nonneg (cytokineRemovalSum d), abs_nonneg μ₂]
  · have := abs_add3_le (cytokineRemovalSum d) μ₂ ((u.1 2) ^ 2)
    dsimp only [B₀]; linarith [abs_of_nonneg (sq_nonneg (u.1 2)), (hb 2).2.1,
      abs_nonneg γ, abs_nonneg μ₁, abs_nonneg δ, abs_nonneg α]

private lemma norm_augField_le (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) {u_max : Fin 9 → ℝ} (hR : 0 ≤ R_tr) (hu_max : ∀ k, 0 ≤ u_max k)
    (y : EuclideanSpace ℝ (Fin 4)) (u : BoxCtrl9 u_max) :
    let R₁ := R_tr + 1
    let U := augUbd u_max
    let B := |β| * R₁ + (|γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U)
    ‖augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u.1)‖ ≤
      |ω| + 2 * (|β| * R₁ ^ 2) + 4 * (B * R₁) + 2 * R₁ +
        (|P| + |Q| + |W_R| + |W_C|) * (3 * U) := by
  intro R₁ U B
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; linarith
  have hU : 0 ≤ U := augUbd_nonneg hu_max
  have hB₀ : 0 ≤ |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U := by
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB₀B : |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U ≤ B :=
    le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hR₁)
  have hb := augUbd_bounds hu_max u
  obtain ⟨ha0, ha1, ha2, ha3⟩ := aug_ctrl_coeff_bounds γ μ₁ δ α d μ₂ hu_max u
  have hxc (i : Fin 4) : |c1Clamp R_tr (y i)| ≤ R₁ := abs_c1Clamp_le hR
  have hprod : |β * c1Clamp R_tr (y 0) * c1Clamp R_tr (y 2)| ≤ |β| * R₁ ^ 2 := by
    rw [abs_mul, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hxc 0) (hxc 2) (abs_nonneg _) hR₁).trans_eq (sq R₁).symm) (abs_nonneg _)
  have hmul {a b : ℝ} (ha : |a| ≤ B) (hb' : |b| ≤ R₁) : |a * b| ≤ B * R₁ :=
    (abs_mul _ _).trans_le (mul_le_mul ha hb' (abs_nonneg _) hB)
  have hc0 : |augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u.1) 0| ≤
      |ω| + |β| * R₁ ^ 2 + B * R₁ := by
    dsimp [augField]
    linarith [abs_sub (ω - β * c1Clamp R_tr (y 0) * c1Clamp R_tr (y 2))
      ((γ + μ₁ + u.1 0 + u.1 3 - u.1 6 - u.1 8) * c1Clamp R_tr (y 0)),
      abs_sub ω (β * c1Clamp R_tr (y 0) * c1Clamp R_tr (y 2)),
      hmul (ha0.trans hB₀B) (hxc 0)]
  have hc1 : |augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u.1) 1| ≤
      |β| * R₁ ^ 2 + B * R₁ := by
    dsimp [augField]
    linarith [abs_sub (β * c1Clamp R_tr (y 0) * c1Clamp R_tr (y 2))
      ((δ + μ₁ + u.1 1 + u.1 4) * c1Clamp R_tr (y 1)), hmul (ha1.trans hB₀B) (hxc 1)]
  have hc2 : |augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u.1) 2| ≤ 2 * (B * R₁) := by
    dsimp [augField]
    linarith [abs_sub ((α - (u.1 5) ^ 2 - u.1 7) * c1Clamp R_tr (y 1))
      ((cytokineRemovalSum d + μ₂ + (u.1 2) ^ 2) * c1Clamp R_tr (y 2)),
      hmul (ha2.trans hB₀B) (hxc 1), hmul (ha3.trans hB₀B) (hxc 2)]
  have hlag : |boxCtrlLag isCubic P Q W_R W_C u.1| ≤ (|P| + |Q| + |W_R| + |W_C|) * (3 * U) := by
    have hp : |(u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 3| ≤ 3 * U := by
      rw [abs_of_nonneg (add_nonneg (by positivity) (pow_nonneg (u.2 2).1 3))]
      dsimp only [U]; linarith [(hb 0).2.1, (hb 1).2.1, (hb 2).2.2]
    have hq : |(u.1 3) ^ 2 + (u.1 4) ^ 2 + (if isCubic then (u.1 5) ^ 3 else (u.1 5) ^ 2)| ≤
        3 * U := by
      have hqnn : 0 ≤ (u.1 3) ^ 2 + (u.1 4) ^ 2 +
          (if isCubic then (u.1 5) ^ 3 else (u.1 5) ^ 2) := by
        have := pow_nonneg (u.2 5).1 3
        cases isCubic <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
      rw [abs_of_nonneg hqnn]
      dsimp only [U]; cases isCubic <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        linarith [(hb 3).2.1, (hb 4).2.1, (hb 5).2.1, (hb 5).2.2]
    have hr : |(u.1 6) ^ 2 + (u.1 7) ^ 2| ≤ 3 * U := by
      rw [abs_of_nonneg (by positivity)]; dsimp only [U]; linarith [(hb 6).2.1, (hb 7).2.1]
    have hc : |(u.1 8) ^ 2| ≤ 3 * U := by
      rw [abs_of_nonneg (sq_nonneg _)]; dsimp only [U]; linarith [(hb 8).2.1]
    dsimp only [boxCtrlLag]; rw [add_mul, add_mul, add_mul]
    have := abs_add4_le (P * ((u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 3))
      (Q * ((u.1 3) ^ 2 + (u.1 4) ^ 2 + (if isCubic then (u.1 5) ^ 3 else (u.1 5) ^ 2)))
      (W_R * ((u.1 6) ^ 2 + (u.1 7) ^ 2)) (W_C * (u.1 8) ^ 2)
    rw [abs_mul, abs_mul, abs_mul, abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg P),
      mul_le_mul_of_nonneg_left hq (abs_nonneg Q), mul_le_mul_of_nonneg_left hr (abs_nonneg W_R),
      mul_le_mul_of_nonneg_left hc (abs_nonneg W_C)]
  have hc3 : |augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u.1) 3| ≤
      2 * R₁ + (|P| + |Q| + |W_R| + |W_C|) * (3 * U) := by
    dsimp [augField]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (by linarith [hxc 1, hxc 2])) hlag)
  exact (norm_le_sum_abs_fin4 _).trans (by linarith [hc0, hc1, hc2, hc3])

private lemma norm_augJacobian_le (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (R_tr : ℝ)
    {u_max : Fin 9 → ℝ} (hR : 0 ≤ R_tr) (hu_max : ∀ k, 0 ≤ u_max k)
    (y : EuclideanSpace ℝ (Fin 4)) (u : BoxCtrl9 u_max) :
    let R₁ := R_tr + 1
    let U := augUbd u_max
    let B := |β| * R₁ + (|γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U)
    ‖matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr y u.1)‖ ≤ 9 * B := by
  intro R₁ U B
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; linarith
  have hU : 0 ≤ U := augUbd_nonneg hu_max
  have hB₀ : 0 ≤ |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U := by
    positivity
  have hB₀B : |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U ≤ B :=
    le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hR₁)
  obtain ⟨ha0, ha1, ha2, ha3⟩ := aug_ctrl_coeff_bounds γ μ₁ δ α d μ₂ hu_max u
  have hbc (i : Fin 4) : |bumpDeriv R_tr (y i)| ≤ 1 := by
    rw [abs_of_nonneg (bumpDeriv_nonneg R_tr (y i))]; exact bumpDeriv_le_one R_tr (y i)
  have hmb (a : ℝ) (k : Fin 4) : |a * bumpDeriv R_tr (y k)| ≤ |a| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hbc k))
  have hbx (k : Fin 4) : |β * c1Clamp R_tr (y k)| ≤ |β| * R₁ :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (abs_c1Clamp_le hR) (abs_nonneg _))
  have e00 : |-(β * c1Clamp R_tr (y 2) + γ + μ₁ + u.1 0 + u.1 3 - u.1 6 - u.1 8) *
      bumpDeriv R_tr (y 0)| ≤ B := by
    refine (hmb _ 0).trans ?_; rw [abs_neg]
    have hadd : β * c1Clamp R_tr (y 2) + γ + μ₁ + u.1 0 + u.1 3 - u.1 6 - u.1 8 =
        β * c1Clamp R_tr (y 2) + (γ + μ₁ + u.1 0 + u.1 3 - u.1 6 - u.1 8) := by ring
    rw [hadd]
    have := abs_add_le (β * c1Clamp R_tr (y 2)) (γ + μ₁ + u.1 0 + u.1 3 - u.1 6 - u.1 8)
    dsimp only [B, U]; linarith [hbx 2, ha0]
  have hbb : |β| * R₁ ≤ B := by dsimp only [B]; linarith [hB₀]
  have hb1 : (1 : ℝ) ≤ B := by
    have h1 : 0 ≤ |β| * R₁ := by positivity
    have h2 : 0 ≤ |γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 4 * U := by positivity
    dsimp only [B]; linarith
  have e11 : |-(δ + μ₁ + u.1 1 + u.1 4) * bumpDeriv R_tr (y 1)| ≤ B :=
    (hmb _ 1).trans (by rw [abs_neg]; exact ha1.trans hB₀B)
  have e21 : |(α - (u.1 5) ^ 2 - u.1 7) * bumpDeriv R_tr (y 1)| ≤ B :=
    (hmb _ 1).trans (ha2.trans hB₀B)
  have e22 : |-(cytokineRemovalSum d + μ₂ + (u.1 2) ^ 2) * bumpDeriv R_tr (y 2)| ≤ B :=
    (hmb _ 2).trans (by rw [abs_neg]; exact ha3.trans hB₀B)
  have e02 : |-(β * c1Clamp R_tr (y 0)) * bumpDeriv R_tr (y 2)| ≤ B :=
    (hmb _ 2).trans (by rw [abs_neg]; exact (hbx 0).trans hbb)
  have e10 : |(β * c1Clamp R_tr (y 2)) * bumpDeriv R_tr (y 0)| ≤ B :=
    (hmb _ 0).trans ((hbx 2).trans hbb)
  have e12 : |(β * c1Clamp R_tr (y 0)) * bumpDeriv R_tr (y 2)| ≤ B :=
    (hmb _ 2).trans ((hbx 0).trans hbb)
  refine (norm_matCLM_le _).trans ?_
  rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_four]
  simp only [augJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, abs_zero, add_zero, zero_add]
  linarith [(hbc 1).trans hb1, (hbc 2).trans hb1]

private lemma contDiff_augField_box (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (u_max : Fin 9 → ℝ) (u : BoxCtrl9 u_max) :
    ContDiff ℝ 1 (fun x ↦ augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (x, u.1)) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun y ↦
    (hasFDerivAt_augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr y u.1).differentiableAt, ?_⟩
  exact ((continuous_augJacobian β γ μ₁ δ α μ₂ d R_tr).comp
    (continuous_id'.prodMk continuous_const)).congr fun y ↦
      (hasFDerivAt_augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr y u.1).fderiv.symm

private lemma continuous_fderiv_augField_box (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ)
    (d : Fin 7 → ℝ) (P Q W_R W_C R_tr : ℝ) (u_max : Fin 9 → ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 4) × BoxCtrl9 u_max ↦
      fderiv ℝ (fun x ↦ augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (x, p.2.1)) p.1 :=
  ((continuous_augJacobian β γ μ₁ δ α μ₂ d R_tr).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr fun p ↦
      (hasFDerivAt_augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr p.1 p.2.1).fderiv.symm

private lemma exists_isRegularControlField_augField (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ)
    (d : Fin 7 → ℝ) (P Q W_R W_C R_tr : ℝ) (u_max : Fin 9 → ℝ) (hR : 0 ≤ R_tr)
    (hu_max : ∀ k, 0 ≤ u_max k) :
    ∃ M_aug L_aug : ℝ, Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 4) × BoxCtrl9 u_max ↦
        augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (p.1, p.2.1)) M_aug L_aug := by
  let R₁ := R_tr + 1; let U := augUbd u_max
  let B := |β| * R₁ + (|γ| + |μ₁| + |δ| + |α| + |cytokineRemovalSum d| + |μ₂| + 1 + 4 * U)
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; linarith
  have hU : 0 ≤ U := augUbd_nonneg hu_max
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := |ω| + 2 * (|β| * R₁ ^ 2) + 4 * (B * R₁) + 2 * R₁ +
    (|P| + |Q| + |W_R| + |W_C|) * (3 * U)
  let L := 9 * B
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 4) × BoxCtrl9 u_max ↦
      augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (p.1, p.2.1) :=
    (continuous_augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hbd (y : EuclideanSpace ℝ (Fin 4)) (u : BoxCtrl9 u_max) :
      ‖augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (y, u.1)‖ ≤ M :=
    norm_augField_le isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr hR hu_max y u
  have hJbd (y : EuclideanSpace ℝ (Fin 4)) (u : BoxCtrl9 u_max) :
      ‖fderiv ℝ (fun z ↦ augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (z, u.1)) y‖ ≤ L := by
    rw [(hasFDerivAt_augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr y u.1).fderiv]
    exact norm_augJacobian_le β γ μ₁ δ α μ₂ d R_tr hR hu_max y u
  exact ⟨M, L, hM, hL, hcont,
    contDiff_augField_box isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr u_max,
    continuous_fderiv_augField_box isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr u_max,
    hbd, hJbd⟩

private lemma pack_unpack (u : Fin 9 → ℝ) :
    packCtrl (unpackD1 u) (unpackD2 u) (unpackD3 u) (u 8) = u :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma unpack_pack (d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    unpackD1 (packCtrl d₁ d₂ d₃ c) = d₁ ∧ unpackD2 (packCtrl d₁ d₂ d₃ c) = d₂ ∧
      unpackD3 (packCtrl d₁ d₂ d₃ c) = d₃ :=
  ⟨PiLp.ext fun i ↦ by fin_cases i <;> rfl, PiLp.ext fun i ↦ by fin_cases i <;> rfl,
   PiLp.ext fun j ↦ by fin_cases j <;> rfl⟩

private lemma fderiv_augField_box (isCubic : Bool) (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q W_R W_C R_tr : ℝ) (u_max : Fin 9 → ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (u : BoxCtrl9 u_max) :
    fderiv ℝ (fun z ↦ (fun p : EuclideanSpace ℝ (Fin 4) × BoxCtrl9 u_max ↦
      augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (p.1, p.2.1)) (z, u)) y =
      matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr y u.1) :=
  (hasFDerivAt_augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr y u.1).fderiv

private lemma aug_traj_rel {isCubic : Bool} {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {P Q W_R W_C R_box T M_aug L_aug : ℝ} {u_max : Fin 9 → ℝ}
    (hf_aug : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 4) × BoxCtrl9 u_max ↦
        augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C (R_box + 1) (p.1, p.2.1)) M_aug L_aug)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u : Dynamics.EkelandControl 0 T (BoxCtrl9 u_max)} {w : ℝ → BoxCtrl9 u_max}
    (hw : u.rep =ᵐ[volume.restrict (Icc 0 T)] w) (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, steroidControlledField ω β γ μ₁ δ α μ₂
      d (unpackD1 (w s).1) (unpackD2 (w s).1) (unpackD3 (w s).1) ((w s).1 8) (x s))
    (hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) 0 R_box) :
    IntegrableOn (fun s ↦ x s 1 + x s 2 + boxCtrlLag isCubic P Q W_R W_C (w s).1) (Icc 0 T) ∧
    EqOn (fun t ↦ WithLp.toLp 2 ![x t 0, x t 1, x t 2,
        ∫ s in (0 : ℝ)..t, (x s 1 + x s 2 + boxCtrlLag isCubic P Q W_R W_C (w s).1)])
      (Dynamics.controlTraj hf_aug hT (WithLp.toLp 2 ![x₀ 0, x₀ 1, x₀ 2, 0]) u) (Icc 0 T) := by
  let R_tr := R_box + 1; let y₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x₀ 0, x₀ 1, x₀ 2, 0]
  let f_aug : EuclideanSpace ℝ (Fin 4) × BoxCtrl9 u_max → EuclideanSpace ℝ (Fin 4) := fun p ↦
    augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr (p.1, p.2.1)
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := hx_ac.continuousOn; rwa [uIcc_of_le hT] at h
  have mk4 (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) :
      ContinuousOn (fun s ↦ WithLp.toLp 2 ![x s 0, x s 1, x s 2, g s]) (Icc 0 T) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn <| continuousOn_pi.mpr
      fun i ↦ by fin_cases i <;>
        first | exact (EuclideanSpace.proj _).continuous.comp_continuousOn hx_cont | exact hg
  have hu_car := hf_aug.isCaratheodoryLipschitzOn_control hT u.aestronglyMeasurable_rep
  have hclamp {s : ℝ} (hs : s ∈ Icc 0 T) (i : Fin 3) : c1Clamp R_tr (x s i) = x s i :=
    c1Clamp_eq_self <| by
      rw [abs_of_nonneg (hx_box s hs i).1]; exact (hx_box s hs i).2.trans (by linarith)
  have hlag_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3)
      (f_aug (WithLp.toLp 2 ![x s 0, x s 1, x s 2, 0], u.rep s)) =
      x s 1 + x s 2 + boxCtrlLag isCubic P Q W_R W_C (w s).1 := by
    filter_upwards [hw, ae_restrict_mem measurableSet_Icc] with s h1 h2
    change f_aug _ 3 = _; simp [f_aug, augField, h1, hclamp h2 1, hclamp h2 2]
  have hlag_int : IntegrableOn (fun s ↦ x s 1 + x s 2 +
      boxCtrlLag isCubic P Q W_R W_C (w s).1) (Icc 0 T) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).integrable_comp
      (hu_car.integrableOn_comp (mk4 _ continuousOn_const))).congr hlag_eq
  refine ⟨hlag_int, ?_⟩
  let J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
    (x s 1 + x s 2 + boxCtrlLag isCubic P Q W_R W_C (w s).1)
  let z : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ WithLp.toLp 2 ![x t 0, x t 1, x t 2, J t]
  have hz_cont : ContinuousOn z (Icc 0 T) := mk4 J <| by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
      (uIcc_of_le hT ▸ hlag_int); rwa [uIcc_of_le hT] at h
  have hz_int : IntegrableOn (fun s ↦ f_aug (z s, u.rep s)) (Icc 0 T) :=
    hu_car.integrableOn_comp hz_cont
  let proj3to4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ EuclideanSpace.proj (Fin.castSucc i))
  have hst_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), proj3to4 (f_aug (z s, u.rep s)) =
      steroidControlledField ω β γ μ₁ δ α μ₂ d
        (unpackD1 (w s).1) (unpackD2 (w s).1) (unpackD3 (w s).1) ((w s).1 8) (x s) := by
    filter_upwards [hw, ae_restrict_mem measurableSet_Icc] with s h1 h2
    refine PiLp.ext fun i ↦ ?_; change f_aug (z s, u.rep s) (Fin.castSucc i) = _; rw [h1]
    fin_cases i <;> simp [f_aug, augField, z, unpackD1, unpackD2, unpackD3,
      hclamp h2 0, hclamp h2 1, hclamp h2 2] <;> ring
  have hst_int : IntegrableOn (fun s ↦ steroidControlledField ω β γ μ₁ δ α μ₂ d
      (unpackD1 (w s).1) (unpackD2 (w s).1) (unpackD3 (w s).1) ((w s).1 8) (x s)) (Icc 0 T) :=
    (proj3to4.integrable_comp hz_int).congr hst_eq
  refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_aug hT hz_cont fun t ht ↦ ?_
  have hii_aug := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hz_int.mono_set (Icc_subset_Icc_right ht.2))
  have hii_st := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hst_int.mono_set (Icc_subset_Icc_right ht.2))
  have hae_t : ∀ᵐ s, s ∈ Ioc 0 t → u.rep s = w s ∧ s ∈ Icc 0 T :=
    (ae_restrict_iff' measurableSet_Ioc).mp <| by
      have hsub := Measure.restrict_mono ((Ioc_subset_Icc_self (a := (0 : ℝ)) (b := t)).trans
        (Icc_subset_Icc_right ht.2)) (le_rfl : volume ≤ volume)
      filter_upwards [hw.filter_mono (ae_mono hsub),
        ae_restrict_mem measurableSet_Ioc] with s h1 h2
      exact ⟨h1, Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self h2)⟩
  have hx_i (j : Fin 3) : x t j = x₀ j + ∫ s in (0 : ℝ)..t, steroidControlledField ω β γ μ₁ δ α
      μ₂ d (unpackD1 (w s).1) (unpackD2 (w s).1) (unpackD3 (w s).1) ((w s).1 8) (x s) j := by
    have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) v) (hx_eq t ht)
    rwa [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).intervalIntegral_comp_comm
      hii_st] at hj
  have hcon (j : Fin 4) {g : ℝ → ℝ} (hg : ∀ s ∈ Icc 0 T, f_aug (z s, w s) j = g s) :
      ∫ s in (0 : ℝ)..t, f_aug (z s, u.rep s) j = ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.integral_congr_ae <| uIoc_of_le ht.1 ▸ hae_t.mono fun s hs hm ↦ by
      rw [(hs hm).1, hg s (hs hm).2]
  refine PiLp.ext fun i ↦ ?_
  change (EuclideanSpace.proj i) (z t) = (EuclideanSpace.proj i) y₀ +
    (EuclideanSpace.proj i) (∫ s in (0 : ℝ)..t, f_aug (z s, u.rep s))
  rw [← (EuclideanSpace.proj i).intervalIntegral_comp_comm hii_aug]
  fin_cases i <;> dsimp only [EuclideanSpace.coe_proj, z, y₀]
  · change x t 0 = x₀ 0 + ∫ s in (0 : ℝ)..t, f_aug (z s, u.rep s) 0
    rw [hx_i 0]; congr 1
    exact (hcon 0 fun s hs ↦ by
      dsimp only [unpackD1, unpackD2, unpackD3]
      simp [f_aug, augField, z, hclamp hs 0, hclamp hs 2]; ring).symm
  · change x t 1 = x₀ 1 + ∫ s in (0 : ℝ)..t, f_aug (z s, u.rep s) 1
    rw [hx_i 1]; congr 1
    exact (hcon 1 fun s hs ↦ by
      dsimp only [unpackD1, unpackD2]
      simp [f_aug, augField, z, hclamp hs 0, hclamp hs 1, hclamp hs 2]; ring).symm
  · change x t 2 = x₀ 2 + ∫ s in (0 : ℝ)..t, f_aug (z s, u.rep s) 2
    rw [hx_i 2]; congr 1
    exact (hcon 2 fun s hs ↦ by
      dsimp only [unpackD1, unpackD2, unpackD3]
      simp [f_aug, augField, z, hclamp hs 1, hclamp hs 2]; ring).symm
  · change J t = 0 + ∫ s in (0 : ℝ)..t, f_aug (z s, u.rep s) 3
    rw [zero_add]
    exact (hcon 3 fun s hs ↦ by simp [f_aug, augField, z, hclamp hs 1, hclamp hs 2]).symm

private lemma pontryagin_boxOptimalControl (isCubic : Bool)
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} (P Q W_R W_C : ℝ)
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k)
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max T : ℝ} (hT : 0 < T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j) (hC : 0 ≤ C_max)
    {D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃Star : ℝ → EuclideanSpace ℝ (Fin 2)}
    {CStar : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hD₁m : AEStronglyMeasurable D₁Star (volume.restrict (Icc 0 T)))
    (hD₂m : AEStronglyMeasurable D₂Star (volume.restrict (Icc 0 T)))
    (hD₃m : AEStronglyMeasurable D₃Star (volume.restrict (Icc 0 T)))
    (hCm : AEStronglyMeasurable CStar (volume.restrict (Icc 0 T)))
    (hbdStar : ∀ t ∈ Icc 0 T, (∀ i, D₁Star t i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i, D₂Star t i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j, D₃Star t j ∈ Icc 0 (D₃_max j)) ∧ CStar t ∈ Icc 0 C_max)
    (hxStar_ac : AbsolutelyContinuousOnInterval xStar 0 T)
    (hxStar_eq : ∀ t ∈ Icc 0 T, xStar t = x₀ + ∫ s in (0 : ℝ)..t, steroidControlledField
      ω β γ μ₁ δ α μ₂ d (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s))
    (hxStar_box : ∀ t ∈ Icc 0 T,
      xStar t ∈ ODE.boxCube (Fin 3) 0 (mdtStateBoxBound ω α (D₃_max 0) C_max T x₀))
    (hopt : ∀ (d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (d₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (c : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      StronglyMeasurable d₁ → StronglyMeasurable d₂ → StronglyMeasurable d₃ →
      StronglyMeasurable c →
      (∀ t, (∀ i, d₁ t i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, d₂ t i ∈ Icc 0 (D₂_max i)) ∧
        (∀ j, d₃ t j ∈ Icc 0 (D₃_max j)) ∧ c t ∈ Icc 0 C_max) →
      AbsolutelyContinuousOnInterval x 0 T →
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
        steroidControlledField ω β γ μ₁ δ α μ₂ d (d₁ s) (d₂ s) (d₃ s) (c s) (x s)) →
      ∫ t in (0 : ℝ)..T, (xStar t 1 + xStar t 2 +
        boxCtrlLag isCubic P Q W_R W_C (packCtrl (D₁Star t) (D₂Star t) (D₃Star t) (CStar t))) ≤
      ∫ t in (0 : ℝ)..T, (x t 1 + x t 2 +
        boxCtrlLag isCubic P Q W_R W_C (packCtrl (d₁ t) (d₂ t) (d₃ t) (c t)))) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T, steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam (steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁Star t) (D₂Star t) (D₃Star t) (CStar t) (xStar t) (lam t)) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        ∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
          (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
          (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) → c ∈ Icc 0 C_max →
          xStar t 1 + xStar t 2 + boxCtrlLag isCubic P Q W_R W_C
              (packCtrl (D₁Star t) (D₂Star t) (D₃Star t) (CStar t)) +
            inner ℝ (lam t) (steroidControlledField ω β γ μ₁ δ α μ₂ d
              (D₁Star t) (D₂Star t) (D₃Star t) (CStar t) (xStar t)) ≤
          xStar t 1 + xStar t 2 + boxCtrlLag isCubic P Q W_R W_C (packCtrl d₁ d₂ d₃ c) +
            inner ℝ (lam t) (steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c (xStar t)) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let u_max : Fin 9 → ℝ := packCtrl D₁_max D₂_max D₃_max C_max
  have hu_max_nn (k : Fin 9) : 0 ≤ u_max k := by
    fin_cases k <;> simp [u_max, packCtrl, hD₁, hD₂, hD₃, hC]
  let U := BoxCtrl9 u_max; let R_box : ℝ := mdtStateBoxBound ω α (D₃_max 0) C_max T x₀
  have hR_box_nn : 0 ≤ R_box := by
    dsimp only [R_box]; rw [mdtStateBoxBound_def]
    exact le_max_of_le_left (mul_nonneg (add_nonneg (add_nonneg (hx₀ 0) (hx₀ 1))
      (mul_nonneg hω hT.le)) (Real.exp_nonneg _))
  let R_tr : ℝ := R_box + 1
  obtain ⟨M_aug, L_aug, hf_aug⟩ := exists_isRegularControlField_augField isCubic ω β γ μ₁ δ α μ₂ d
    P Q W_R W_C R_tr u_max (by linarith) hu_max_nn
  let clampU : (Fin 9 → ℝ) → U := fun u ↦ ⟨fun k ↦ min (max (u k) 0) (u_max k),
    fun k ↦ ⟨le_min (le_max_right _ _) (hu_max_nn k), min_le_right _ _⟩⟩
  have hclampU_cont : Continuous clampU := Continuous.subtype_mk (continuous_pi fun k : Fin 9 ↦
    ((continuous_apply (ι := Fin 9) (A := fun _ ↦ ℝ) k).max continuous_const).min
      continuous_const) _
  let rawStar : ℝ → Fin 9 → ℝ := fun t ↦ packCtrl (D₁Star t) (D₂Star t) (D₃Star t) (CStar t)
  have hrawStar_meas : AEStronglyMeasurable rawStar (volume.restrict (Icc 0 T)) := by
    have hk (k : Fin 9) : AEStronglyMeasurable (fun t ↦ rawStar t k)
        (volume.restrict (Icc 0 T)) := by
      fin_cases k <;> dsimp [rawStar, packCtrl] <;> first
        | exact (EuclideanSpace.proj _).continuous.comp_aestronglyMeasurable hD₁m
        | exact (EuclideanSpace.proj _).continuous.comp_aestronglyMeasurable hD₂m
        | exact (EuclideanSpace.proj _).continuous.comp_aestronglyMeasurable hD₃m
        | exact hCm
    rw [show rawStar = fun t ↦ ∑ k : Fin 9, (rawStar t k) • Pi.single k (1 : ℝ) by
      ext t k; simp [Finset.sum_apply, Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hk k).smul aestronglyMeasurable_const
  let v_bar : ℝ → U := fun t ↦ clampU (rawStar t)
  have hv_bar_meas : AEStronglyMeasurable v_bar (volume.restrict (Icc 0 T)) :=
    hclampU_cont.comp_aestronglyMeasurable hrawStar_meas
  have hv_bar_eq {t : ℝ} (ht : t ∈ Icc 0 T) : (v_bar t).1 = rawStar t := by
    ext k; have hc := hbdStar t ht
    have hmem : rawStar t k ∈ Icc 0 (u_max k) := by
      fin_cases k <;> simp [rawStar, u_max, packCtrl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    dsimp only [v_bar, clampU]; rw [max_eq_left hmem.1, min_eq_left hmem.2]
  let u_bar := Dynamics.EkelandControl.mk v_bar hv_bar_meas
  let y₀ : E := WithLp.toLp 2 ![x₀ 0, x₀ 1, x₀ 2, 0]; let φ : E → ℝ := fun y ↦ y 3
  have hφ : ContDiff ℝ 1 φ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff
  let C_end : Set (WithLp 2 (E × E)) := WithLp.ofLp ⁻¹' ({y₀} ×ˢ Set.univ)
  have hC_closed : IsClosed C_end := (isClosed_singleton.prod isClosed_univ).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous
  have hxStar_eq' : ∀ t ∈ Icc 0 T, xStar t = x₀ + ∫ s in (0 : ℝ)..t, steroidControlledField
      ω β γ μ₁ δ α μ₂ d (unpackD1 (v_bar s).1) (unpackD2 (v_bar s).1) (unpackD3 (v_bar s).1)
      ((v_bar s).1 8) (xStar s) := fun t ht ↦ by
    rw [hxStar_eq t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    obtain ⟨h1, h2, h3⟩ := unpack_pack (D₁Star s) (D₂Star s) (D₃Star s) (CStar s)
    rw [hv_bar_eq hsT, h1, h2, h3]; rfl
  have hstar_rel := aug_traj_rel hf_aug hT.le (Dynamics.EkelandControl.rep_mk_ae v_bar hv_bar_meas)
    hxStar_ac hxStar_eq' hxStar_box
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf_aug hT.le y₀ u_bar 0,
      Dynamics.controlTraj hf_aug hT.le y₀ u_bar T) ∈ C_end := by
    change (Dynamics.controlTraj hf_aug hT.le y₀ u_bar 0,
      Dynamics.controlTraj hf_aug hT.le y₀ u_bar T) ∈ {y₀} ×ˢ Set.univ
    rw [Dynamics.controlTraj_initial]; exact ⟨mem_singleton _, mem_univ _⟩
  have h_opt_aug : ∀ (z₀ : E) (u : Dynamics.EkelandControl 0 T U),
      WithLp.toLp 2 (z₀, Dynamics.controlTraj hf_aug hT.le z₀ u T) ∈ C_end →
      φ (Dynamics.controlTraj hf_aug hT.le y₀ u_bar T) ≤
        φ (Dynamics.controlTraj hf_aug hT.le z₀ u T) := by
    intro z₀ u hzC
    change (z₀, Dynamics.controlTraj hf_aug hT.le z₀ u T) ∈ {y₀} ×ˢ Set.univ at hzC
    obtain rfl : z₀ = y₀ := mem_singleton_iff.mp hzC.1
    let d₁ := fun t ↦ unpackD1 (u.rep t).1; let d₂ := fun t ↦ unpackD2 (u.rep t).1
    let d₃ := fun t ↦ unpackD3 (u.rep t).1; let c := fun t ↦ (u.rep t).1 8
    have huc (k : Fin 9) : StronglyMeasurable fun t ↦ (u.rep t).1 k :=
      (continuous_apply (ι := Fin 9) (A := fun _ ↦ ℝ) k).comp_stronglyMeasurable
        (continuous_subtype_val.comp_stronglyMeasurable u.stronglyMeasurable_rep)
    have sm3 {g₀ g₁ g₂ : ℝ → ℝ} (h₀ : StronglyMeasurable g₀) (h₁ : StronglyMeasurable g₁)
        (h₂ : StronglyMeasurable g₂) : StronglyMeasurable (fun t ↦ WithLp.toLp 2 ![g₀ t, g₁ t,
          g₂ t]) := by
      rw [show (fun t ↦ WithLp.toLp 2 ![g₀ t, g₁ t, g₂ t]) = fun t ↦ g₀ t •
          EuclideanSpace.single 0 (1 : ℝ) + g₁ t • EuclideanSpace.single 1 1 +
          g₂ t • EuclideanSpace.single 2 1 by ext t i; fin_cases i <;> simp]
      exact ((h₀.smul stronglyMeasurable_const).add
        (h₁.smul stronglyMeasurable_const)).add (h₂.smul stronglyMeasurable_const)
    have hd1_sm : StronglyMeasurable d₁ := sm3 (huc 0) (huc 1) (huc 2)
    have hd2_sm : StronglyMeasurable d₂ := sm3 (huc 3) (huc 4) (huc 5)
    have hd3_sm : StronglyMeasurable d₃ := by
      rw [show d₃ = fun t ↦ (u.rep t).1 6 • EuclideanSpace.single 0 (1 : ℝ) +
          (u.rep t).1 7 • EuclideanSpace.single 1 1 by
        ext t j; fin_cases j <;> simp [d₃, unpackD3]]
      exact ((huc 6).smul stronglyMeasurable_const).add ((huc 7).smul stronglyMeasurable_const)
    have hbd_u (t : ℝ) : (∀ i, d₁ t i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, d₂ t i ∈ Icc 0 (D₂_max i)) ∧
        (∀ j, d₃ t j ∈ Icc 0 (D₃_max j)) ∧ c t ∈ Icc 0 C_max := by
      have hm := (u.rep t).2
      exact ⟨fun i ↦ by fin_cases i <;> [exact hm 0; exact hm 1; exact hm 2],
        fun i ↦ by fin_cases i <;> [exact hm 3; exact hm 4; exact hm 5],
        fun j ↦ by fin_cases j <;> [exact hm 6; exact hm 7], hm 8⟩
    have hadm_u : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max 0 T d₁ d₂ d₃ c :=
      isAdmissibleSteroidMDTControl_iff.mpr ⟨hd1_sm.aestronglyMeasurable,
        hd2_sm.aestronglyMeasurable, hd3_sm.aestronglyMeasurable, (huc 8).aestronglyMeasurable,
        fun s _ ↦ ⟨(hbd_u s).1, (hbd_u s).2.1, (hbd_u s).2.2.1⟩, fun t _ ↦ (hbd_u t).2.2.2⟩
    obtain ⟨x, hx_sol, _⟩ := existsUnique_steroidStateSolution hω hβ hγ hμ₁ hδ hα hμ₂ hd
      le_rfl hT.le hx₀ hburst hadm_u
    have hx_box := steroidStateSolution_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd le_rfl hT.le
      hx₀ hburst hadm_u hx_sol
    obtain ⟨hx_ac, hx_eq⟩ := isSteroidStateSolution_iff.mp hx_sol; simp_rw [sub_zero] at hx_eq
    have hrel_u := aug_traj_rel hf_aug hT.le
      (EventuallyEq.rfl : u.rep =ᵐ[volume.restrict (Icc 0 T)] u.rep) hx_ac hx_eq hx_box
    rw [← hstar_rel.2 hT_mem, ← hrel_u.2 hT_mem]
    have h_lhs :
        (∫ s in (0 : ℝ)..T, xStar s 1 + xStar s 2 +
          boxCtrlLag isCubic P Q W_R W_C (v_bar s).1) =
        ∫ s in (0 : ℝ)..T, xStar s 1 + xStar s 2 +
          boxCtrlLag isCubic P Q W_R W_C (packCtrl (D₁Star s) (D₂Star s) (D₃Star s) (CStar s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs; rw [hv_bar_eq hs]
    have h_rhs :
        (∫ s in (0 : ℝ)..T, x s 1 + x s 2 + boxCtrlLag isCubic P Q W_R W_C (u.rep s).1) =
        ∫ s in (0 : ℝ)..T, x s 1 + x s 2 +
          boxCtrlLag isCubic P Q W_R W_C (packCtrl (d₁ s) (d₂ s) (d₃ s) (c s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [d₁, d₂, d₃, c]; rw [pack_unpack]
    change (∫ s in (0 : ℝ)..T, _) ≤ ∫ s in (0 : ℝ)..T, _
    rw [h_lhs, h_rhs]
    exact hopt d₁ d₂ d₃ c x hd1_sm hd2_sm hd3_sm (huc 8) hbd_u hx_ac hx_eq
  obtain ⟨lam₀, p, hlam₀_nn, hnontriv, hp_ac, hp_sol, htrans, hae_needle⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon hT hf_aug hφ hC_closed y₀ u_bar
      h_feas h_opt_aug
  have hgrad_e : ∀ z : E, gradient φ z = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := fun z ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have hdual : (InnerProductSpace.toDual ℝ E) (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3 := by
      ext w; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      simp; rfl
    rw [hdual]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).hasFDerivAt
  have hpT : p T = -(lam₀ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) := by
    have h2 := (VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.mp htrans).2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff, hgrad_e] at h2
    rw [← neg_neg (p T), sub_eq_zero.mp h2]
  have hlam₀_pos : 0 < lam₀ := lt_of_le_of_ne hlam₀_nn fun h0 ↦ by
    have hpT0 : p T = 0 := by rw [hpT, ← h0, zero_smul, neg_zero]
    rw [← h0, hpT0, norm_zero, add_zero] at hnontriv; exact hnontriv rfl
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    have h := hp_ac.continuousOn; rwa [uIcc_of_le hT.le] at h
  have hpJ_int : IntegrableOn
      (fun s ↦ (Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s).adjoint (p s)) (Icc 0 T) :=
    (ODE.isCaratheodoryLipschitzOn_neg_adjoint hT.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_aug hT.le y₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf_aug hT.le y₀ u_bar)
      (integrableOn_zero (μ := volume))).integrableOn_comp hp_cont |>.neg |>.congr_fun
      (fun _ _ ↦ by simp) measurableSet_Icc
  have hjac_eq (s : ℝ) : Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s =
      matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr
        (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s) (u_bar.rep s).1) := by
    rw [Dynamics.controlJacobian_def]
    exact fderiv_augField_box isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr u_max
      (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s) (u_bar.rep s)
  have hp3_eq : ∀ t ∈ Icc 0 T, p t 3 = -lam₀ := fun t ht ↦ by
    have hp_t := congr_arg (fun v : E ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3 v) (hp_sol t ht)
    have hii := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hpJ_int.mono_set (Icc_subset_Icc_left ht.1))
    rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).intervalIntegral_comp_comm hii]
      at hp_t
    have hzero (s : ℝ) : EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3
        ((Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s).adjoint (p s)) = 0 := by
      rw [hjac_eq s]
      change (matCLM (augJacobian β γ μ₁ δ α μ₂ d R_tr
        (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s) (u_bar.rep s).1)).adjoint (p s) 3 = 0
      rw [matCLM_adjoint_apply]
      simp [augJacobian, Fin.sum_univ_four]
    simp_rw [hzero, intervalIntegral.integral_zero, add_zero] at hp_t
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3) (p t) = -lam₀
    rw [hp_t, hpT]; simp
  let S_lin : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := (-(1 / lam₀)) •
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ EuclideanSpace.proj (Fin.castSucc i)))
  let lam : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ S_lin (p t)
  have hlam_T : lam T = 0 := PiLp.ext fun i ↦ by
    change -(1 / lam₀) * p T (Fin.castSucc i) = 0; rw [hpT]; fin_cases i <;> simp
  have hxb_eq' {s : ℝ} (hs : s ∈ Icc 0 T) (i : Fin 3) :
      Dynamics.controlTraj hf_aug hT.le y₀ u_bar s (Fin.castSucc i) = xStar s i := by
    rw [← hstar_rel.2 hs]; fin_cases i <;> rfl
  have hclamp_pt {s : ℝ} (hs : s ∈ Icc 0 T) (i : Fin 3) :
      c1Clamp R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s (Fin.castSucc i)) = xStar s i := by
    rw [hxb_eq' hs i]; refine c1Clamp_eq_self ?_
    have hb := hxStar_box s hs i; rw [abs_of_nonneg hb.1]; exact hb.2.trans (by linarith)
  have hbump_pt {s : ℝ} (hs : s ∈ Icc 0 T) (i : Fin 3) :
      bumpDeriv R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s (Fin.castSucc i)) = 1 := by
    rw [hxb_eq' hs i]; refine bumpDeriv_eq_one ?_
    have hb := hxStar_box s hs i; rw [abs_of_nonneg hb.1]; exact hb.2.trans (by linarith)
  have hpi (s : ℝ) (i : Fin 3) : p s (Fin.castSucc i) = -(lam₀ * lam s i) := by
    change p s (Fin.castSucc i) = -(lam₀ * (-(1 / lam₀) * p s (Fin.castSucc i)))
    field_simp [hlam₀_pos.ne']
  have hS_adj_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      S_lin ((Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s).adjoint (p s)) =
        -steroidAdjointField β γ μ₁ δ α μ₂ d
          (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s) := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae v_bar hv_bar_meas,
      ae_restrict_mem measurableSet_Icc] with s hrep hs
    have hrep_s : (u_bar.rep s).1 = packCtrl (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) := by
      rw [hrep, hv_bar_eq hs]
    have hcl0 : c1Clamp R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s 0) = xStar s 0 :=
      hclamp_pt hs 0
    have hcl2 : c1Clamp R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s 2) = xStar s 2 :=
      hclamp_pt hs 2
    have hb0 : bumpDeriv R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s 0) = 1 :=
      hbump_pt hs 0
    have hb1 : bumpDeriv R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s 1) = 1 :=
      hbump_pt hs 1
    have hb2 : bumpDeriv R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar s 2) = 1 :=
      hbump_pt hs 2
    have hpi0 : p s 0 = -(lam₀ * lam s 0) := hpi s 0
    have hpi1 : p s 1 = -(lam₀ * lam s 1) := hpi s 1
    have hpi2 : p s 2 = -(lam₀ * lam s 2) := hpi s 2
    have hp3s : p s 3 = -lam₀ := hp3_eq s hs
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change -(1 / lam₀) *
          ((Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s).adjoint (p s) 0) =
        -steroidAdjointField β γ μ₁ δ α μ₂ d
          (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s) 0
      rw [hjac_eq s, matCLM_adjoint_apply, Fin.sum_univ_four]
      simp only [augJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, hrep_s, hcl2, hb0, hpi0, hpi1, hp3s,
        steroidAdjointField_apply_zero, packCtrl]
      field_simp [hlam₀_pos.ne']; ring
    · change -(1 / lam₀) *
          ((Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s).adjoint (p s) 1) =
        -steroidAdjointField β γ μ₁ δ α μ₂ d
          (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s) 1
      rw [hjac_eq s, matCLM_adjoint_apply, Fin.sum_univ_four]
      simp only [augJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, hrep_s, hb1, hpi1, hpi2, hp3s,
        steroidAdjointField_apply_one, packCtrl]
      field_simp [hlam₀_pos.ne']; ring
    · change -(1 / lam₀) *
          ((Dynamics.controlJacobian hf_aug hT.le y₀ u_bar s).adjoint (p s) 2) =
        -steroidAdjointField β γ μ₁ δ α μ₂ d
          (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s) 2
      rw [hjac_eq s, matCLM_adjoint_apply, Fin.sum_univ_four]
      simp only [augJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, hrep_s, hcl0, hb2, hpi0, hpi1, hpi2, hp3s,
        steroidAdjointField_apply_two, packCtrl]
      field_simp [hlam₀_pos.ne']; ring
  have hlam_eq : ∀ t ∈ Icc 0 T, lam t = -∫ s in t..T, steroidAdjointField β γ μ₁ δ α μ₂ d
      (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s) := fun t ht ↦ by
    have hii := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hpJ_int.mono_set (Icc_subset_Icc_left ht.1))
    have hS := congr_arg S_lin (hp_sol t ht)
    change lam t = S_lin (p T + ∫ s in t..T, _) at hS
    rw [map_add, ← S_lin.intervalIntegral_comp_comm hii, show S_lin (p T) = lam T from rfl, hlam_T,
      zero_add] at hS
    rw [hS, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.2]
    have hsub := Measure.restrict_mono ((Ioc_subset_Icc_self (a := t) (b := T)).trans
      (Icc_subset_Icc_left ht.1)) (le_rfl : volume ≤ volume)
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (hS_adj_ae.filter_mono (ae_mono hsub))] with s hs hmem; rw [hs hmem]
  have hfield_int : IntegrableOn (fun s ↦ steroidAdjointField β γ μ₁ δ α μ₂ d
      (D₁Star s) (D₂Star s) (D₃Star s) (CStar s) (xStar s) (lam s)) (Icc 0 T) :=
    (S_lin.integrable_comp hpJ_int).neg.congr (hS_adj_ae.mono fun s hs ↦ by simp [hs])
  obtain ⟨hlam_ac, hlam_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := lam) hT.le hfield_int).mpr
      (fun t ht ↦ by rw [hlam_T, zero_sub]; exact hlam_eq t ht)
  refine ⟨lam, hlam_ac, hlam_T, hlam_eq, hlam_deriv, ?_⟩
  filter_upwards [hae_needle, Dynamics.EkelandControl.rep_mk_ae v_bar hv_bar_meas,
    ae_restrict_mem measurableSet_Icc] with t ht_ndl hrep ht d₁ d₂ d₃ c hd₁ hd₂ hd₃ hc
  have hineq := ht_ndl ⟨packCtrl d₁ d₂ d₃ c, fun k ↦ by
    fin_cases k <;> simp [u_max, packCtrl, hd₁, hd₂, hd₃, hc]⟩
  have hcl0 : c1Clamp R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar t 0) = xStar t 0 :=
    hclamp_pt ht 0
  have hcl1 : c1Clamp R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar t 1) = xStar t 1 :=
    hclamp_pt ht 1
  have hcl2 : c1Clamp R_tr (Dynamics.controlTraj hf_aug hT.le y₀ u_bar t 2) = xStar t 2 :=
    hclamp_pt ht 2
  have hpi0 : p t 0 = -(lam₀ * lam t 0) := hpi t 0
  have hpi1 : p t 1 = -(lam₀ * lam t 1) := hpi t 1
  have hpi2 : p t 2 = -(lam₀ * lam t 2) := hpi t 2
  have hexpand (d₁' d₂' : EuclideanSpace ℝ (Fin 3)) (d₃' : EuclideanSpace ℝ (Fin 2)) (c' : ℝ) :
      inner ℝ (p t) (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr
        (Dynamics.controlTraj hf_aug hT.le y₀ u_bar t, packCtrl d₁' d₂' d₃' c')) =
      -lam₀ * (xStar t 1 + xStar t 2 + boxCtrlLag isCubic P Q W_R W_C (packCtrl d₁' d₂' d₃' c') +
        inner ℝ (lam t) (steroidControlledField
          ω β γ μ₁ δ α μ₂ d d₁' d₂' d₃' c' (xStar t))) := by
    rw [PiLp.inner_apply, Fin.sum_univ_four, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hp3_eq t ht, hpi0, hpi1, hpi2]
    change (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr _ 0) * -(lam₀ * lam t 0) +
        (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr _ 1) * -(lam₀ * lam t 1) +
        (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr _ 2) * -(lam₀ * lam t 2) +
        (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr _ 3) * -lam₀ = _
    rw [augField_apply_zero, augField_apply_one, augField_apply_two, augField_apply_three]
    simp only [hcl0, hcl1, hcl2, packCtrl, steroidControlledField_apply_zero,
      steroidControlledField_apply_one, steroidControlledField_apply_two]
    ring
  have hr : (u_bar.rep t).1 = packCtrl (D₁Star t) (D₂Star t) (D₃Star t) (CStar t) := by
    rw [hrep, hv_bar_eq ht]
  change inner ℝ (p t) (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr
    (Dynamics.controlTraj hf_aug hT.le y₀ u_bar t, _)) ≤
    inner ℝ (p t) (augField isCubic ω β γ μ₁ δ α μ₂ d P Q W_R W_C R_tr
    (Dynamics.controlTraj hf_aug hT.le y₀ u_bar t, (u_bar.rep t).1)) at hineq
  rw [hr, hexpand d₁ d₂ d₃ c, hexpand (D₁Star t) (D₂Star t) (D₃Star t) (CStar t)] at hineq
  nlinarith

private lemma lag_eq_mdt (P Q R : ℝ) (x d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (d₃ : EuclideanSpace ℝ (Fin 2)) :
    x 1 + x 2 + boxCtrlLag false P Q R 0 (packCtrl d₁ d₂ d₃ 0) =
      mdtLagrangian P Q R x d₁ d₂ d₃ := by
  rw [mdtLagrangian_def, boxCtrlLag, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]; simp [packCtrl]; ring

private lemma lag_eq_mdtCubic (P Q R : ℝ) (x d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (d₃ : EuclideanSpace ℝ (Fin 2)) :
    x 1 + x 2 + boxCtrlLag true P Q R 0 (packCtrl d₁ d₂ d₃ 0) =
      mdtCubicLagrangian P Q R x d₁ d₂ d₃ := by
  rw [mdtCubicLagrangian_def, boxCtrlLag, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [packCtrl]; ring

private lemma lag_eq_steroid (P Q R W_C : ℝ) (x d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    x 1 + x 2 + boxCtrlLag true P Q R W_C (packCtrl d₁ d₂ d₃ c) =
      steroidLagrangian P Q R W_C x d₁ d₂ d₃ c := by
  rw [steroidLagrangian_def, mdtCubicLagrangian_def, boxCtrlLag, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]; simp [packCtrl]; ring

private lemma steroidControlledField_zero_c_eq (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ 0 x =
      mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x := by
  ext i; fin_cases i <;> simp

/-- **Pontryagin necessary conditions for the quadratic-$D_{23}$ MDT optimal control problem**
(`main.tex` Section 7.3, L921–951). -/
theorem pontryagin_mdtOptimalControl {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k)
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {T : ℝ} (hT : 0 < T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j)
    {D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃Star : ℝ → EuclideanSpace ℝ (Fin 2)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁Star D₂Star D₃Star)
    (hsol : IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁Star D₂Star D₃Star xStar)
    (hopt : ∀ (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ →
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x →
      mdtCost P Q R T xStar D₁Star D₂Star D₃Star ≤ mdtCost P Q R T x D₁ D₂ D₃) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
        mdtAdjointField β γ μ₁ δ α μ₂ d (D₁Star s) (D₂Star s) (D₃Star s) (xStar s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
        (mdtAdjointField β γ μ₁ δ α μ₂ d (D₁Star t) (D₂Star t) (D₃Star t) (xStar t) (lam t)) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)),
          (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
          (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) →
          mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t)
            (D₁Star t) (D₂Star t) (D₃Star t) ≤
            mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t) d₁ d₂ d₃) ∧
        D₁Star t = mdtOptimalControlD1 P D₁_max (xStar t) (lam t) ∧
        D₂Star t 0 = mdtQuadOptimalControlD2 Q D₂_max (xStar t) (lam t) 0 ∧
        D₂Star t 1 = mdtQuadOptimalControlD2 Q D₂_max (xStar t) (lam t) 1 ∧
        (xStar t 1 * lam t 2 ≠ Q →
          D₂Star t 2 = mdtQuadOptimalControlD2 Q D₂_max (xStar t) (lam t) 2) ∧
        D₃Star t = mdtOptimalControlD3 R D₃_max (xStar t) (lam t) := by
  rcases isAdmissibleMDTControl_iff.mp hctrl with ⟨h1, h2, h3, h4⟩
  obtain ⟨hx_ac, hx_eq⟩ := isMDTStateSolution_iff.mp hsol
  have hx_box := mdtStateSolution_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hT.le hx₀ hburst
    hctrl hsol
  obtain ⟨lam, hac, hterm, hint, hderiv, hae⟩ := pontryagin_boxOptimalControl false P Q R 0
    hω hβ hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hburst hD₁ hD₂ hD₃ le_rfl h1 h2 h3
    (CStar := fun _ ↦ 0) aestronglyMeasurable_const
    (fun t ht ↦ ⟨(h4 t ht).1, (h4 t ht).2.1, (h4 t ht).2.2, ⟨le_rfl, le_rfl⟩⟩) hx_ac
    (fun t ht ↦ by simpa only [steroidControlledField_zero_c_eq] using hx_eq t ht) hx_box
    (fun d₁ d₂ d₃ c x hd1 hd2 hd3 _ hbd hxac hxeq ↦ by
      have hc0 : ∀ s, c s = 0 := fun s ↦ le_antisymm (hbd s).2.2.2.2 (hbd s).2.2.2.1
      have h := hopt d₁ d₂ d₃ x
        (isAdmissibleMDTControl_iff.mpr ⟨hd1.aestronglyMeasurable, hd2.aestronglyMeasurable,
          hd3.aestronglyMeasurable, fun t _ ↦ ⟨(hbd t).1, (hbd t).2.1, (hbd t).2.2.1⟩⟩)
        (isMDTStateSolution_iff.mpr ⟨hxac, fun t ht ↦ by
          simpa only [hc0, steroidControlledField_zero_c_eq] using hxeq t ht⟩)
      rw [mdtCost_def, mdtCost_def] at h; simpa only [hc0, lag_eq_mdt] using h)
  simp_rw [← mdtAdjointField_eq_steroid] at hint hderiv
  refine ⟨lam, hac, hterm, hint, hderiv, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t hmin ht
  have hmin' : ∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)),
      (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
      (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) →
      mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t) (D₁Star t) (D₂Star t) (D₃Star t) ≤
        mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t) d₁ d₂ d₃ :=
    fun d₁ d₂ d₃ hd₁ hd₂ hd₃ ↦ by
      have hm := hmin d₁ d₂ d₃ 0 hd₁ hd₂ hd₃ ⟨le_rfl, le_rfl⟩
      rwa [lag_eq_mdt, lag_eq_mdt, steroidControlledField_zero_c_eq,
        steroidControlledField_zero_c_eq, ← mdtHamiltonian_def, ← mdtHamiltonian_def] at hm
  exact ⟨hmin', eq_mdtOptimalControl_of_isMinOn_mdtHamiltonian hP hQ hR hD₁ hD₂ hD₃
    (h4 t ht).1 (h4 t ht).2.1 (h4 t ht).2.2 hmin'⟩

/-- **Pontryagin necessary conditions for the cubic-$D_{23}^3$ MDT optimal control problem**
(`main.tex` L898–899, L935–951). -/
theorem pontryagin_mdtCubicOptimalControl {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k)
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {T : ℝ} (hT : 0 < T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j)
    {D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃Star : ℝ → EuclideanSpace ℝ (Fin 2)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁Star D₂Star D₃Star)
    (hsol : IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁Star D₂Star D₃Star xStar)
    (hopt : ∀ (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ →
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x →
      mdtCubicCost P Q R T xStar D₁Star D₂Star D₃Star ≤ mdtCubicCost P Q R T x D₁ D₂ D₃) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
        mdtAdjointField β γ μ₁ δ α μ₂ d (D₁Star s) (D₂Star s) (D₃Star s) (xStar s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
        (mdtAdjointField β γ μ₁ δ α μ₂ d (D₁Star t) (D₂Star t) (D₃Star t) (xStar t) (lam t)) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)),
          (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
          (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) →
          mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t)
            (D₁Star t) (D₂Star t) (D₃Star t) ≤
            mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t) d₁ d₂ d₃) ∧
        D₁Star t = mdtOptimalControlD1 P D₁_max (xStar t) (lam t) ∧
        D₂Star t = mdtCubicOptimalControlD2 Q D₂_max (xStar t) (lam t) ∧
        D₃Star t = mdtOptimalControlD3 R D₃_max (xStar t) (lam t) := by
  rcases isAdmissibleMDTControl_iff.mp hctrl with ⟨h1, h2, h3, h4⟩
  obtain ⟨hx_ac, hx_eq⟩ := isMDTStateSolution_iff.mp hsol
  have hx_box := mdtStateSolution_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hT.le hx₀ hburst
    hctrl hsol
  obtain ⟨lam, hac, hterm, hint, hderiv, hae⟩ := pontryagin_boxOptimalControl true P Q R 0
    hω hβ hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hburst hD₁ hD₂ hD₃ le_rfl h1 h2 h3
    (CStar := fun _ ↦ 0) aestronglyMeasurable_const
    (fun t ht ↦ ⟨(h4 t ht).1, (h4 t ht).2.1, (h4 t ht).2.2, ⟨le_rfl, le_rfl⟩⟩) hx_ac
    (fun t ht ↦ by simpa only [steroidControlledField_zero_c_eq] using hx_eq t ht) hx_box
    (fun d₁ d₂ d₃ c x hd1 hd2 hd3 _ hbd hxac hxeq ↦ by
      have hc0 : ∀ s, c s = 0 := fun s ↦ le_antisymm (hbd s).2.2.2.2 (hbd s).2.2.2.1
      have h := hopt d₁ d₂ d₃ x
        (isAdmissibleMDTControl_iff.mpr ⟨hd1.aestronglyMeasurable, hd2.aestronglyMeasurable,
          hd3.aestronglyMeasurable, fun t _ ↦ ⟨(hbd t).1, (hbd t).2.1, (hbd t).2.2.1⟩⟩)
        (isMDTStateSolution_iff.mpr ⟨hxac, fun t ht ↦ by
          simpa only [hc0, steroidControlledField_zero_c_eq] using hxeq t ht⟩)
      rw [mdtCubicCost_def, mdtCubicCost_def] at h; simpa only [hc0, lag_eq_mdtCubic] using h)
  simp_rw [← mdtAdjointField_eq_steroid] at hint hderiv
  refine ⟨lam, hac, hterm, hint, hderiv, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t hmin ht
  have hmin' : ∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)),
      (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
      (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) →
      mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t)
          (D₁Star t) (D₂Star t) (D₃Star t) ≤
        mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R (xStar t) (lam t) d₁ d₂ d₃ :=
    fun d₁ d₂ d₃ hd₁ hd₂ hd₃ ↦ by
      have hm := hmin d₁ d₂ d₃ 0 hd₁ hd₂ hd₃ ⟨le_rfl, le_rfl⟩
      rwa [lag_eq_mdtCubic, lag_eq_mdtCubic, steroidControlledField_zero_c_eq,
        steroidControlledField_zero_c_eq, ← mdtCubicHamiltonian_def,
        ← mdtCubicHamiltonian_def] at hm
  exact ⟨hmin', eq_mdtCubicOptimalControl_of_isMinOn hP hQ hR hD₁ hD₂ hD₃
    (h4 t ht).1 (h4 t ht).2.1 (h4 t ht).2.2 hmin'⟩

/-- **Pontryagin necessary conditions for the delayed MDT plus corticosteroid optimal control
problem** (`main.tex` Section 7.5, L1159–1196). -/
theorem pontryagin_steroidOptimalControl {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R W_C : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k)
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hWC : 0 < W_C)
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j) (hC : 0 ≤ C_max)
    {D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃Star : ℝ → EuclideanSpace ℝ (Fin 2)}
    {CStar : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsAdmissibleSteroidMDTControl
      D₁_max D₂_max D₃_max C_max τ T D₁Star D₂Star D₃Star CStar)
    (hsol : IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁Star D₂Star D₃Star CStar xStar)
    (hopt : ∀ (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (C : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C →
      IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x →
      steroidCost P Q R W_C τ T xStar D₁Star D₂Star D₃Star CStar ≤
        steroidCost P Q R W_C τ T x D₁ D₂ D₃ C) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T, steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁Star (s - τ)) (D₂Star (s - τ)) (D₃Star (s - τ)) (CStar s) (xStar s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam (steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁Star (t - τ)) (D₂Star (t - τ)) (D₃Star (t - τ)) (CStar t) (xStar t) (lam t)) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
          (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
          (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) → c ∈ Icc 0 C_max →
          steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C (xStar t) (lam t)
            (D₁Star (t - τ)) (D₂Star (t - τ)) (D₃Star (t - τ)) (CStar t) ≤
            steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C (xStar t) (lam t) d₁ d₂ d₃ c) ∧
        D₁Star (t - τ) = mdtOptimalControlD1 P D₁_max (xStar t) (lam t) ∧
        D₂Star (t - τ) = mdtCubicOptimalControlD2 Q D₂_max (xStar t) (lam t) ∧
        D₃Star (t - τ) = mdtOptimalControlD3 R D₃_max (xStar t) (lam t) ∧
        CStar t = steroidOptimalControlC W_C C_max (xStar t) (lam t) := by
  rcases isAdmissibleSteroidMDTControl_iff.mp hctrl with ⟨h1, h2, h3, h4, h5, h6⟩
  have hq : QuasiMeasurePreserving (fun t : ℝ ↦ t - τ)
      (volume.restrict (Icc 0 T)) (volume.restrict (Icc (-τ) T)) := by
    simpa only [sub_eq_add_neg] using
      qmp_add_Icc (t₀ := -τ) fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hx_ac, hx_eq⟩ := isSteroidStateSolution_iff.mp hsol
  have hx_box := steroidStateSolution_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hτ hT.le hx₀
    hburst hctrl hsol
  have hbd' (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ i, D₁Star (t - τ) i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, D₂Star (t - τ) i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j, D₃Star (t - τ) j ∈ Icc 0 (D₃_max j)) ∧ CStar t ∈ Icc 0 C_max :=
    let hm : t - τ ∈ Icc (-τ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨(h5 _ hm).1, (h5 _ hm).2.1, (h5 _ hm).2.2, h6 t ht⟩
  obtain ⟨lam, hac, hterm, hint, hderiv, hae⟩ := pontryagin_boxOptimalControl true P Q R W_C
    hω hβ hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hburst hD₁ hD₂ hD₃ hC
    (D₁Star := fun t ↦ D₁Star (t - τ)) (D₂Star := fun t ↦ D₂Star (t - τ))
    (D₃Star := fun t ↦ D₃Star (t - τ))
    (h1.comp_quasiMeasurePreserving hq) (h2.comp_quasiMeasurePreserving hq)
    (h3.comp_quasiMeasurePreserving hq) h4 hbd' hx_ac hx_eq hx_box
    (fun d₁ d₂ d₃ c x hd1 hd2 hd3 hc hbd hxac hxeq ↦ by
      let D₁d := fun s ↦ d₁ (s + τ); let D₂d := fun s ↦ d₂ (s + τ); let D₃d := fun s ↦ d₃ (s + τ)
      have hc_opt := hopt D₁d D₂d D₃d c x
        (isAdmissibleSteroidMDTControl_iff.mpr
          ⟨(hd1.comp_measurable (measurable_id.add_const τ)).aestronglyMeasurable,
           (hd2.comp_measurable (measurable_id.add_const τ)).aestronglyMeasurable,
           (hd3.comp_measurable (measurable_id.add_const τ)).aestronglyMeasurable,
           hc.aestronglyMeasurable,
           fun s _ ↦ ⟨(hbd (s + τ)).1, (hbd (s + τ)).2.1, (hbd (s + τ)).2.2.1⟩,
           fun t _ ↦ (hbd t).2.2.2⟩)
        (isSteroidStateSolution_iff.mpr ⟨hxac, fun t ht ↦ by
          simpa only [D₁d, D₂d, D₃d, sub_add_cancel] using hxeq t ht⟩)
      rw [steroidCost_def, steroidCost_def] at hc_opt
      simpa only [D₁d, D₂d, D₃d, sub_add_cancel, lag_eq_steroid] using hc_opt)
  refine ⟨lam, hac, hterm, hint, hderiv, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t hmin ht
  have hmin' : ∀ (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) → (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) →
      (∀ j, d₃ j ∈ Icc 0 (D₃_max j)) → c ∈ Icc 0 C_max →
      steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C (xStar t) (lam t)
          (D₁Star (t - τ)) (D₂Star (t - τ)) (D₃Star (t - τ)) (CStar t) ≤
        steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C (xStar t) (lam t) d₁ d₂ d₃ c :=
    fun d₁ d₂ d₃ c hd₁ hd₂ hd₃ hc ↦ by
      have hm := hmin d₁ d₂ d₃ c hd₁ hd₂ hd₃ hc
      rwa [lag_eq_steroid, lag_eq_steroid, ← steroidHamiltonian_def,
        ← steroidHamiltonian_def] at hm
  have hc := hbd' t ht
  exact ⟨hmin', eq_steroidOptimalControl_of_isMinOn hP hQ hR hWC hD₁ hD₂ hD₃ hC
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hmin'⟩

end PontryaginCharacterization

/-! ### Section 4: Source discrepancy counterexamples -/

section ErrataCounterexamples

/-- Counterexample showing that the literal printed expression `printedControlD13` ($I$ in place of
$B$, `main.tex` L946 & L1190) disagrees with `mdtOptimalControlD1 ... 2`. -/
theorem printedControlD13_ne_mdtOptimalControlD1_two :
    ∃ (P d₁₃_max : ℝ) (D₁_max x lam : EuclideanSpace ℝ (Fin 3)),
      0 < P ∧ 0 < d₁₃_max ∧ D₁_max 2 = d₁₃_max ∧ (∀ i, 0 < D₁_max i) ∧
      x ∈ positiveOrthant ∧
      printedControlD13 P d₁₃_max x lam ≠ mdtOptimalControlD1 P D₁_max x lam 2 :=
  ⟨1, 1, WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, 1 / 2], WithLp.toLp 2 ![1, 1, 1],
    by norm_num, by norm_num, rfl, fun i ↦ by fin_cases i <;> norm_num,
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    by rw [printedControlD13_def, mdtOptimalControlD1_apply_two]; norm_num⟩

/-- Counterexample showing that the literal printed expression `printedControlD23` ($B$ in place of
$I$, `main.tex` L949 & L1193) disagrees with `mdtCubicOptimalControlD2 ... 2`. -/
theorem printedControlD23_ne_mdtCubicOptimalControlD2_two :
    ∃ (Q d₂₃_max : ℝ) (D₂_max x lam : EuclideanSpace ℝ (Fin 3)),
      0 < Q ∧ 0 < d₂₃_max ∧ D₂_max 2 = d₂₃_max ∧ (∀ i, 0 < D₂_max i) ∧
      x ∈ positiveOrthant ∧
      printedControlD23 Q d₂₃_max x lam ≠ mdtCubicOptimalControlD2 Q D₂_max x lam 2 :=
  ⟨1, 1, WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, 1 / 2], WithLp.toLp 2 ![1, 1, 1],
    by norm_num, by norm_num, rfl, fun i ↦ by fin_cases i <;> norm_num,
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    by rw [printedControlD23_def, mdtCubicOptimalControlD2_apply_two]; norm_num⟩

/-- Counterexample showing that the literal printed expression `printedControlD33` ($\lambda_2$ in
place of $\lambda_3$, `main.tex` L951 & L1195) disagrees with `mdtOptimalControlD3 ... 1`. -/
theorem printedControlD33_ne_mdtOptimalControlD3_one :
    ∃ (R d₃₃_max : ℝ) (D₃_max : EuclideanSpace ℝ (Fin 2)) (x lam : EuclideanSpace ℝ (Fin 3)),
      0 < R ∧ 0 < d₃₃_max ∧ D₃_max 1 = d₃₃_max ∧ (∀ j, 0 < D₃_max j) ∧
      x ∈ positiveOrthant ∧
      printedControlD33 R d₃₃_max x lam ≠ mdtOptimalControlD3 R D₃_max x lam 1 :=
  ⟨1, 1, WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, 0],
    by norm_num, by norm_num, rfl, fun j ↦ by fin_cases j <;> norm_num,
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    by rw [printedControlD33_def, mdtOptimalControlD3_apply_one]; norm_num⟩

/-- Counterexample showing that the literal printed corticosteroid formula `printedSteroidControlC`
($+S\lambda_1/(2 W_C)$ capped at $D_{33,\max}$, `main.tex` L1196) disagrees with
`steroidOptimalControlC`. -/
theorem printedSteroidControlC_ne_steroidOptimalControlC :
    ∃ (W_C C_max d₃₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)),
      0 < W_C ∧ 0 < C_max ∧ 0 < d₃₃_max ∧ C_max = d₃₃_max ∧ x ∈ positiveOrthant ∧
      printedSteroidControlC W_C d₃₃_max x lam ≠ steroidOptimalControlC W_C C_max x lam :=
  ⟨1, 1, 1, WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, 1],
    by norm_num, by norm_num, by norm_num, rfl,
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    by rw [printedSteroidControlC_def, steroidOptimalControlC_def]; norm_num⟩

/-- Counterexample showing that the literal printed first adjoint equation in `(21)` (`main.tex`
L1177, evaluating `D₃₁(1 - τ)` instead of `D₃₁(t - τ)`) disagrees with `steroidAdjointField ... 0`
at `t = 2, τ = 0` for a nonconstant admissible clofazimine control `D₃`. -/
theorem printedSteroidAdjoint0_ne_steroidAdjointField_zero :
    ∃ (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
      (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
      (C_max τ T t : ℝ)
      (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ)
      (x lam : EuclideanSpace ℝ (Fin 3)),
      0 < β ∧ 0 < γ ∧ 0 < μ₁ ∧ 0 < δ ∧ 0 < α ∧ 0 < μ₂ ∧ (∀ k, 0 < d k) ∧
      (∀ i, 0 < D₁_max i) ∧ (∀ i, 0 < D₂_max i) ∧ (∀ j, 0 < D₃_max j) ∧
      0 < C_max ∧ 0 ≤ τ ∧ 0 < T ∧ t ∈ Icc 0 T ∧ x ∈ positiveOrthant ∧
      IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C ∧
      (β * x 2 + μ₁ + γ + D₁ (t - τ) 0 + D₂ (t - τ) 0 - D₃ (1 - τ) 0 - C t) * lam 0 -
        (β * x 2) * lam 1 ≠
      steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁ (t - τ)) (D₂ (t - τ)) (D₃ (t - τ)) (C t) x lam 0 := by
  let D₃ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ 1 then 0 else WithLp.toLp 2 ![1, 0]
  have hD3_meas : AEStronglyMeasurable D₃ (volume.restrict (Icc (-0 : ℝ) 2)) :=
    (stronglyMeasurable_const.ite measurableSet_Iic
      stronglyMeasurable_const).aestronglyMeasurable
  refine ⟨1, 1, 1, 1, 1, 1, (fun _ ↦ 1), WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, 1],
    WithLp.toLp 2 ![1, 1], 1, 0, 2, 2, (fun _ ↦ 0), (fun _ ↦ 0), D₃, (fun _ ↦ 0),
    WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, 1],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
    by norm_num, le_rfl, by norm_num, ⟨by norm_num, le_rfl⟩,
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · refine isAdmissibleSteroidMDTControl_iff.mpr ⟨aestronglyMeasurable_zero,
      aestronglyMeasurable_zero, hD3_meas, aestronglyMeasurable_zero, fun s _ ↦ ⟨fun i ↦ by
        fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by
        dsimp only [D₃]; split_ifs <;> fin_cases j <;> norm_num⟩, fun t _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  · simp [D₃, steroidAdjointField_apply_zero]

end ErrataCounterexamples

end Papers.arxiv_2208_01980
