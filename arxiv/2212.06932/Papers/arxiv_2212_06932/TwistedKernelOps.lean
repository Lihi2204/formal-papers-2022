module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TemperedFourier
public import Papers.arxiv_2212_06932.ParametricDiff
public import Papers.arxiv_2212_06932.OscillatoryGaussian
public import Papers.arxiv_2212_06932.RieszDistribution
public import Papers.arxiv_2212_06932.TwistedGaudin
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
public import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Twisted Kernel Differential Operators and Distributional Integration by Parts (Appendix B)

Formalizes Propositions B.9 (`prop:diffoponfourier`), Corollary B.10, and Proposition B.11
(`prop:integrationbyparts`) from Appendix B of Daniil Klyuev and Sanjay Raman,
*Multiplication Kernels for the Analytic Langlands Program in Genus Zero* (`arXiv:2212.06932`).
All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution Matrix
open Function (HasTemperateGrowth)
open TauCeti (wirtingerDeriv conjWirtingerDeriv iteratedFDerivAlong)
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff
  LineDeriv Matrix.Norms.Elementwise

private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev SSp (n : ℕ) := 𝓢(EuclideanSpace ℂ (Fin n), ℂ)
private abbrev TDist (n : ℕ) := 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)
private noncomputable abbrev mulS {n : ℕ} (P : Vec n → ℂ) := SchwartzMap.smulLeftCLM ℂ P
private noncomputable abbrev eVec {n : ℕ} (i : Fin n) (c : ℂ) : Vec n := EuclideanSpace.single i c
private lemma mulS_apply {n : ℕ} {P : Vec n → ℂ} (hP : P.HasTemperateGrowth) (f : SSp n)
    (x : Vec n) : mulS P f x = P x * f x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul]
private lemma htg_proj {n : ℕ} (i : Fin n) : (fun x : Vec n => x i).HasTemperateGrowth :=
  ((EuclideanSpace.proj i : Vec n →L[ℂ] ℂ).restrictScalars ℝ).hasTemperateGrowth
private lemma htg_c {n : ℕ} (c : ℂ) : (fun _ : Vec n => c).HasTemperateGrowth :=
  HasTemperateGrowth.const c
private lemma htg_conj {n : ℕ} {f : Vec n → ℂ} (hf : f.HasTemperateGrowth) :
    (fun x => starRingEnd ℂ (f x)).HasTemperateGrowth :=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp hf
private lemma htg_mul {n : ℕ} {f g : Vec n → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : (fun x => f x * g x).HasTemperateGrowth := hf.mul hg
private lemma htg_neg {n : ℕ} {f : Vec n → ℂ} (hf : f.HasTemperateGrowth) :
    (fun x => -f x).HasTemperateGrowth := hf.neg
private lemma mulS_comm {n : ℕ} {P Q : Vec n → ℂ} (hP : P.HasTemperateGrowth)
    (hQ : Q.HasTemperateGrowth) (f : SSp n) : mulS P (mulS Q f) = mulS Q (mulS P f) := by
  ext x; simp only [mulS_apply hP, mulS_apply hQ]; ring

/-! ### Part 1: General `n`-Dimensional Product Riesz & Twisted Quadratic Distributions -/
section ProductRiesz
/-- Coordinatewise planar Laplacian `Δ_i = ∂_{e_i}² + ∂_{I e_i}²`. -/
noncomputable def coordLaplacian {n : ℕ} (i : Fin n) :
    𝓢(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℂ (Fin n), ℂ) :=
  let d (c : ℂ) := LineDeriv.lineDerivOpCLM ℂ (SSp n) (eVec i c)
  (d 1).comp (d 1) + (d Complex.I).comp (d Complex.I)
@[simp] theorem coordLaplacian_apply {n : ℕ} (i : Fin n) (f : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    coordLaplacian i f =
      ∂_{EuclideanSpace.single i (1 : ℂ)} (∂_{EuclideanSpace.single i (1 : ℂ)} f) +
        ∂_{EuclideanSpace.single i Complex.I} (∂_{EuclideanSpace.single i Complex.I} f) := by rfl
/-- Coordinatewise planar Laplacians commute for all indices `i, j : Fin n`. -/
theorem coordLaplacian_comm {n : ℕ} (i j : Fin n) (f : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    coordLaplacian i (coordLaplacian j f) = coordLaplacian j (coordLaplacian i f) := by
  have hsq (v w : Vec n) (g : SSp n) : ∂_{v} (∂_{v} (∂_{w} (∂_{w} g))) =
      ∂_{w} (∂_{w} (∂_{v} (∂_{v} g))) := by
    rw [SchwartzMap.lineDerivOp_comm (∂_{w} g) v w, SchwartzMap.lineDerivOp_comm _ v w,
      SchwartzMap.lineDerivOp_comm g v w, SchwartzMap.lineDerivOp_comm (∂_{v} g) v w]
  have hadd (v : Vec n) (g₁ g₂ : SSp n) : ∂_{v} (g₁ + g₂) = ∂_{v} g₁ + ∂_{v} g₂ :=
    map_add (LineDeriv.lineDerivOpCLM ℂ (SSp n) v) g₁ g₂
  simp only [coordLaplacian_apply, hadd]
  rw [hsq _ (eVec j 1), hsq _ (eVec j Complex.I), hsq (eVec i Complex.I) (eVec j 1),
    hsq (eVec i Complex.I) (eVec j Complex.I)]; abel
private noncomputable def clmPow {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
    (L : E →L[ℂ] E) : ℕ → (E →L[ℂ] E)
  | 0 => ContinuousLinearMap.id ℂ E | m + 1 => L.comp (clmPow L m)
private lemma clmPow_add {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
    (L : E →L[ℂ] E) (m k : ℕ) (x : E) : clmPow L (m + k) x = clmPow L k (clmPow L m x) := by
  induction k with | zero => rfl | succ k ih => exact congrArg L ih
private noncomputable def listCoordLaplacian {n : ℕ} : List (Fin n) → (SSp n →L[ℂ] SSp n)
  | [] => ContinuousLinearMap.id ℂ _ | i :: is => (coordLaplacian i).comp (listCoordLaplacian is)
/-- Product of `m`-fold coordinatewise planar Laplacians `∏_{i=1}^n Δ_i^m`. -/
noncomputable def prodCoordLaplacian {n : ℕ} (m : ℕ) :
    𝓢(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℂ (Fin n), ℂ) :=
  clmPow (listCoordLaplacian (List.finRange n)) m
@[simp] theorem prodCoordLaplacian_zero {n : ℕ} (f : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    prodCoordLaplacian 0 f = f := by rfl
private lemma measurable_norm_cpow_local (s : ℂ) : Measurable (fun u : ℂ => (‖u‖ : ℂ) ^ s) := by
  have h : (fun r : ℝ => (r : ℂ) ^ s) = fun r : ℝ =>
      if r = 0 then (0 : ℂ) ^ s else Complex.exp (Complex.log r * s) := funext fun r => by
    split_ifs with hr <;> [simp [hr]; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hr) s]
  exact (h ▸ Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp
      Complex.continuous_ofReal.measurable).mul_const s))).comp continuous_norm.measurable
private lemma measurable_prod_norm_cpow {n : ℕ} (s : Fin n → ℂ) :
    Measurable (fun x : Vec n => ∏ i, (‖x i‖ : ℂ) ^ (s i)) :=
  Finset.measurable_prod Finset.univ fun i _ =>
    (measurable_norm_cpow_local (s i)).comp (EuclideanSpace.proj i).continuous.measurable
private noncomputable def polyWeight1D (k : ℕ) (u : ℂ) : ℂ := ((1 + ‖u‖ ^ 2 : ℝ) ^ k : ℂ)
private lemma polyWeight1D_hasTemperateGrowth (k : ℕ) : (polyWeight1D k).HasTemperateGrowth := by
  rw [show polyWeight1D k = fun u : ℂ => (1 + ((u.re : ℂ) ^ 2 + (u.im : ℂ) ^ 2)) ^ k by
    ext u; dsimp [polyWeight1D]; rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring]
  exact ((HasTemperateGrowth.const (1 : ℂ)).add
    (((Complex.ofRealCLM.comp Complex.reCLM).hasTemperateGrowth.pow 2).add
      ((Complex.ofRealCLM.comp Complex.imCLM).hasTemperateGrowth.pow 2))).pow k
private noncomputable def rieszPowWeight (s : ℂ) : ℕ := Nat.ceil (max 0 s.re) + 2
private lemma integrable_norm_cpow_div_polyWeight1D {s : ℂ} (hs : -2 < s.re) :
    Integrable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) / polyWeight1D (rieszPowWeight s) u) volume := by
  let k := rieszPowWeight s; let B : Set ℂ := Metric.ball 0 1
  have hBm : MeasurableSet B := measurableSet_ball
  have hnw (u : ℂ) : ‖polyWeight1D k u‖ = (1 + ‖u‖ ^ 2) ^ k := by
    dsimp [polyWeight1D]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hm : Measurable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) / polyWeight1D k u) :=
    (measurable_norm_cpow_local s).div (polyWeight1D_hasTemperateGrowth k).1.continuous.measurable
  have hdom : Integrable (fun u : ℂ => ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 : ℝ))) volume := by
    simpa [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num] using integrable_rpow_neg_one_add_norm_sq
      (E := ℂ) (r := 4) (by rw [Complex.finrank_real_complex]; norm_num)
  refine (((integrable_indicator_iff hBm).mpr
    ((((locallyIntegrable_norm_rpow hs).integrableOn_isCompact (isCompact_closedBall (0 : ℂ) 1)
      ).mono_set Metric.ball_subset_closedBall).norm.mono' hm.aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem hBm] with u _
      rw [norm_div, hnw]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ (by nlinarith [sq_nonneg ‖u‖])))).add
    ((integrable_indicator_iff hBm.compl).mpr
      (hdom.integrableOn.mono' hm.aestronglyMeasurable <| by
        filter_upwards [ae_restrict_mem hBm.compl] with u hu
        have hge : 1 ≤ ‖u‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hu
        have h1pos : 0 < 1 + ‖u‖ ^ 2 := by positivity
        rw [norm_div, hnw, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hge),
          div_le_iff₀ (pow_pos h1pos k), ← Real.rpow_natCast _ k, ← Real.rpow_add h1pos,
          show -(2 : ℝ) + (k : ℝ) = (Nat.ceil (max 0 s.re) : ℝ) by
            push_cast [k, rieszPowWeight]; ring]
        exact (Real.rpow_le_rpow_of_exponent_le hge ((le_max_right 0 s.re).trans (Nat.le_ceil _))
          ).trans (Real.rpow_le_rpow (zero_le_one.trans hge) (by nlinarith [sq_nonneg (‖u‖ - 1)])
            (Nat.cast_nonneg _))))).congr
    (Eventually.of_forall fun u => by by_cases hu : u ∈ B <;> simp [hu, k])
private noncomputable def polyWeightProd {n : ℕ} (k : Fin n → ℕ) (x : Vec n) : ℂ :=
  ∏ i, polyWeight1D (k i) (x i)
private lemma polyWeightProd_ne_zero {n : ℕ} (k : Fin n → ℕ) (x : Vec n) :
    polyWeightProd k x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by
  dsimp [polyWeight1D]; exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖x _‖ ^ 2) ^ _).ne'
private lemma polyWeightProd_hasTemperateGrowth {n : ℕ} (k : Fin n → ℕ) :
    (polyWeightProd k).HasTemperateGrowth := by
  classical
  suffices ∀ s : Finset (Fin n),
      (fun x : Vec n => ∏ i ∈ s, polyWeight1D (k i) (x i)).HasTemperateGrowth from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun x : Vec n => ∏ i ∈ insert a t, polyWeight1D (k i) (x i)) = fun x =>
        polyWeight1D (k a) (x a) * ∏ i ∈ t, polyWeight1D (k i) (x i) from
      funext fun x => Finset.prod_insert ha]
    exact ((polyWeight1D_hasTemperateGrowth (k a)).comp (htg_proj a)).mul ih
private noncomputable def finSuccSplitEquiv (n : ℕ) : WithLp 2 (ℂ × Vec n) ≃ₗᵢ[ℝ] Vec (n + 1) where
  toFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2))
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun j : Fin n => x j.succ))
  map_add' _ _ := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.cons]
  map_smul' _ _ := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.cons]
  left_inv _ := by apply WithLp.ofLp_injective 2; ext <;> simp [Fin.cons]
  right_inv _ := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.cons]
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_succ]; rfl
private lemma integrable_prod_factor {n : ℕ} (g : Fin n → ℂ → ℂ)
    (hg : ∀ i, Integrable (g i) volume) : Integrable (fun x : Vec n => ∏ i, g i (x i)) volume := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := (MeasurableEquiv.toLp 2 (ℂ × Vec n)).trans
      (finSuccSplitEquiv n).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := (finSuccSplitEquiv n).measurePreserving.comp
      (WithLp.volume_preserving_toLp (U := ℂ) (V := Vec n))
    rw [← hmp.integrable_comp_emb e.measurableEmbedding, Measure.volume_eq_prod]
    exact ((hg 0).mul_prod (ih (fun j => g j.succ) (fun j => hg j.succ))).congr
      (Eventually.of_forall fun p => by simp [e, finSuccSplitEquiv, Fin.prod_univ_succ])
private lemma integrable_prod_norm_cpow_div_poly {n : ℕ} {s : Fin n → ℂ} (hs : ∀ i, -2 < (s i).re) :
    Integrable (fun x : Vec n =>
      (∏ i, (‖x i‖ : ℂ) ^ (s i)) / polyWeightProd (fun i => rieszPowWeight (s i)) x) volume := by
  simpa only [polyWeightProd, Finset.prod_div_distrib] using
    integrable_prod_factor _ fun i => integrable_norm_cpow_div_polyWeight1D (hs i)
private lemma mul_polyWeight_cancel {n : ℕ} (k : Fin n → ℕ) (a : ℂ) (f : SSp n) (x : Vec n) :
    a / polyWeightProd k x * mulS (polyWeightProd k) f x = a * f x := by
  rw [mulS_apply (polyWeightProd_hasTemperateGrowth k), ← mul_assoc,
    div_mul_cancel₀ _ (polyWeightProd_ne_zero k x)]
private lemma integrable_prod_norm_cpow_mul_schwartz {n : ℕ} {s : Fin n → ℂ}
    (hs : ∀ i, -2 < (s i).re) (f : SSp n) :
    Integrable (fun x : Vec n => (∏ i, (‖x i‖ : ℂ) ^ (s i)) * f x) volume := by
  let k := fun i => rieszPowWeight (s i); let g := mulS (polyWeightProd k) f
  refine ((integrable_prod_norm_cpow_div_poly hs).norm.const_mul
      (SchwartzMap.seminorm ℂ 0 0 g)).mono'
    ((measurable_prod_norm_cpow s).mul f.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [← mul_polyWeight_cancel k _ f x, norm_mul, mul_comm (SchwartzMap.seminorm ℂ 0 0 g)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ g x) (norm_nonneg _))
private noncomputable def rieszRawProdDist {n : ℕ} (s : Fin n → ℂ) (hs : ∀ i, -2 < (s i).re) :
    TDist n :=
  let k := fun i => rieszPowWeight (s i)
  TemperedDistribution.smulLeftCLM ℂ (polyWeightProd k)
    (integrableToDist (fun x => (∏ i, (‖x i‖ : ℂ) ^ (s i)) / polyWeightProd k x)
      (integrable_prod_norm_cpow_div_poly hs))
private lemma rieszRawProdDist_apply {n : ℕ} {s : Fin n → ℂ} (hs : ∀ i, -2 < (s i).re)
    (f : SSp n) : rieszRawProdDist s hs f = ∫ x : Vec n, (∏ i, (‖x i‖ : ℂ) ^ (s i)) * f x := by
  simp only [rieszRawProdDist, TemperedDistribution.smulLeftCLM_apply_apply]
  rw [(isRepresentedBy_integrableToDist _ _).apply_eq _]; congr 1; ext x
  exact mul_polyWeight_cancel _ _ f x
private abbrev SubVec {n : ℕ} (i : Fin n) := EuclideanSpace ℂ {j : Fin n // j ≠ i}
private noncomputable def coordSplitEquiv {n : ℕ} (i : Fin n) :
    WithLp 2 (ℂ × SubVec i) ≃ₗᵢ[ℝ] Vec n where
  toFun p := WithLp.toLp 2 fun j =>
    if hj : j = i then (WithLp.ofLp p).1 else (WithLp.ofLp p).2 ⟨j, hj⟩
  invFun x := WithLp.toLp 2 (x i, WithLp.toLp 2 fun j : {j : Fin n // j ≠ i} => x j.1)
  map_add' _ _ := by ext j; by_cases hj : j = i <;> simp [hj]
  map_smul' _ _ := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv _ := by apply WithLp.ofLp_injective 2; ext <;> [simp; (rename_i j; simp [j.2])]
  right_inv _ := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; congr 1; · simp
    exact (Finset.sum_bij (fun (j : {j : Fin n // j ≠ i}) _ => j.1)
      (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by simp [j.2])).symm
private noncomputable def coordEmb {n : ℕ} (i : Fin n) : ℂ →ₗᵢ[ℝ] Vec n :=
  (coordSplitEquiv i).toLinearIsometry.comp
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (ℂ × SubVec i)).symm.toLinearMap.comp
        (LinearMap.inl ℝ ℂ _)
      norm_map' := fun u => by
        change ‖WithLp.toLp 2 (u, (0 : SubVec i))‖ = ‖u‖; rw [WithLp.prod_norm_eq_of_L2]; simp }
private noncomputable def coordSliceSchwartz {n : ℕ} (i : Fin n) (f : SSp n) (y : SubVec i) :
    𝓢(ℂ, ℂ) := by
  let y0 := coordSplitEquiv i (WithLp.toLp 2 (0, y))
  have hfun (u : ℂ) : coordSplitEquiv i (WithLp.toLp 2 (u, y)) = coordEmb i u + y0 := by
    ext j; by_cases hj : j = i <;> simp [coordEmb, y0, coordSplitEquiv, hj]
  refine ⟨fun u => f (coordEmb i u + y0),
    f.smooth'.comp ((coordEmb i).toContinuousLinearMap.contDiff.add contDiff_const), fun k m => ?_⟩
  obtain ⟨C, hC⟩ := f.decay' k m; refine ⟨C, fun u => (mul_le_mul (pow_le_pow_left₀ (norm_nonneg u)
    (by rw [← hfun u, (coordSplitEquiv i).norm_map, WithLp.prod_norm_eq_of_L2]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) k)
    (by rw [show (fun v : ℂ => f (coordEmb i v + y0)) = (fun z => f (z + y0)) ∘
            (coordEmb i).toContinuousLinearMap from rfl,
          (coordEmb i).toContinuousLinearMap.iteratedFDeriv_comp_right (f := fun z => f (z + y0))
            (f.smooth'.comp (contDiff_id.add contDiff_const)) u (i := m) (by simp),
          show (coordEmb i).toContinuousLinearMap u = coordEmb i u from rfl,
          iteratedFDeriv_comp_add_right]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (le_of_eq (by
            simp only [LinearIsometry.norm_toContinuousLinearMap, Finset.prod_const_one, mul_one]
            rfl)))
    (norm_nonneg _) (pow_nonneg (norm_nonneg _) k)).trans (hC (coordEmb i u + y0))⟩
private lemma coordSliceSchwartz_apply {n : ℕ} (i : Fin n) (f : SSp n) (y : SubVec i) (u : ℂ) :
    coordSliceSchwartz i f y u = f (coordSplitEquiv i (WithLp.toLp 2 (u, y))) := by
  change f (_ + _) = f _; congr 1; ext j
  by_cases hj : j = i <;> simp [coordEmb, coordSplitEquiv, hj]
private lemma lineDerivOp_coordSliceSchwartz {n : ℕ} (i : Fin n) (f : SSp n) (y : SubVec i)
    (c : ℂ) : ∂_{c} (coordSliceSchwartz i f y) = coordSliceSchwartz i (∂_{eVec i c} f) y := by
  ext u; rw [lineDerivOp_apply_eq_fderiv, coordSliceSchwartz_apply, lineDerivOp_apply_eq_fderiv]
  let φ : ℂ → Vec n := fun v => coordSplitEquiv i (WithLp.toLp 2 (v, y))
  have hφ : HasFDerivAt φ (coordEmb i).toContinuousLinearMap u :=
    (show φ = fun v => (coordEmb i).toContinuousLinearMap v +
        coordSplitEquiv i (WithLp.toLp 2 (0, y)) from funext fun v => by
      ext j; by_cases hj : j = i <;> simp [φ, coordEmb, coordSplitEquiv, hj]) ▸
      (coordEmb i).toContinuousLinearMap.hasFDerivAt.add_const _
  rw [show (coordSliceSchwartz i f y : ℂ → ℂ) = f ∘ φ from funext (coordSliceSchwartz_apply i f y),
    (f.differentiableAt.hasFDerivAt.comp u hφ).fderiv, ContinuousLinearMap.comp_apply,
    show (coordEmb i).toContinuousLinearMap c = eVec i c by
      ext j; by_cases hj : j = i <;> simp [coordEmb, coordSplitEquiv, eVec, EuclideanSpace.single,
        hj]]
private lemma integral_prod_norm_cpow_mul_coordLaplacian {n : ℕ} (i : Fin n)
    {s : Fin n → ℂ} (hsi : 0 < (s i).re) (hs : ∀ j, -2 < (s j).re) (f : SSp n) :
    ∫ x : Vec n, (∏ j, (‖x j‖ : ℂ) ^ (s j)) * (coordLaplacian i f) x =
      (s i) ^ 2 * ∫ x : Vec n, (∏ j, (‖x j‖ : ℂ) ^ (Function.update s i (s i - 2) j)) * f x := by
  let e := (MeasurableEquiv.toLp 2 (ℂ × SubVec i)).trans
    (coordSplitEquiv i).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := (coordSplitEquiv i).measurePreserving.comp
    (WithLp.volume_preserving_toLp (U := ℂ) (V := SubVec i))
  have hs' (j : Fin n) : -2 < (Function.update s i (s i - 2) j).re := by
    by_cases hj : j = i; · subst hj; simp; linarith
    rw [Function.update_of_ne hj]; exact hs j
  have hfac (t : Fin n → ℂ) (g : SSp n) (y : SubVec i) :
      (∫ u : ℂ, (∏ j, (‖e (u, y) j‖ : ℂ) ^ (t j)) * g (e (u, y))) =
        (∏ j : {j : Fin n // j ≠ i}, (‖y j‖ : ℂ) ^ (t j.1)) *
        ∫ u : ℂ, ((‖u‖ : ℂ) ^ (t i)) * g (e (u, y)) := by
    rw [← integral_const_mul]; congr 1; ext u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show (‖e (u, y) i‖ : ℂ) ^ (t i) = (‖u‖ : ℂ) ^ (t i) by simp [e, coordSplitEquiv],
      show ∏ j ∈ Finset.univ.erase i, (‖e (u, y) j‖ : ℂ) ^ (t j) =
        ∏ j : {j : Fin n // j ≠ i}, (‖y j‖ : ℂ) ^ (t j.1) from
      (Finset.prod_bij (fun (j : {j : Fin n // j ≠ i}) _ => j.1)
        (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩,
          Finset.mem_univ _, rfl⟩) (fun j _ => by simp [e, coordSplitEquiv, j.2])).symm]; ring
  rw [← hmp.integral_comp e.measurableEmbedding, ← hmp.integral_comp e.measurableEmbedding]
  change ∫ p, _ ∂volume = (s i) ^ 2 * ∫ p, _ ∂volume
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_prod_norm_cpow_mul_schwartz hs (coordLaplacian i f))),
    integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_prod_norm_cpow_mul_schwartz hs' f)), ← integral_const_mul]
  congr 1; ext y; rw [hfac s (coordLaplacian i f), hfac (Function.update s i (s i - 2)) f,
    Function.update_self, show (∏ j : {j : Fin n // j ≠ i}, (‖y j‖ : ℂ) ^
        (Function.update s i (s i - 2) j.1)) = ∏ j : {j : Fin n // j ≠ i}, (‖y j‖ : ℂ) ^ (s j.1)
      from Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2],
    integral_congr_ae (Eventually.of_forall fun u => by
      rw [show (coordLaplacian i f) (e (u, y)) = planarLaplacian (coordSliceSchwartz i f y) u by
        rw [planarLaplacian_def, coordLaplacian_apply, add_apply, add_apply,
          lineDerivOp_coordSliceSchwartz, lineDerivOp_coordSliceSchwartz,
          lineDerivOp_coordSliceSchwartz, lineDerivOp_coordSliceSchwartz,
          coordSliceSchwartz_apply, coordSliceSchwartz_apply]; rfl]),
    integral_congr_ae (Eventually.of_forall fun u => show ((‖u‖ : ℂ) ^ (s i - 2)) * f (e (u, y)) =
      ((‖u‖ : ℂ) ^ (s i - 2)) * (coordSliceSchwartz i f y) u by rw [coordSliceSchwartz_apply]; rfl),
    integral_norm_rpow_mul_planarLaplacian hsi (coordSliceSchwartz i f y)]; ring
private lemma integral_prod_norm_cpow_mul_listCoordLaplacian {n : ℕ} (l : List (Fin n))
    (hl : l.Nodup) {s : Fin n → ℂ} (hs : ∀ j, (j ∈ l → 0 < (s j).re) ∧ -2 < (s j).re)
    (f : SSp n) :
    ∫ x : Vec n, (∏ j, (‖x j‖ : ℂ) ^ (s j)) * (listCoordLaplacian l f) x =
      (∏ j ∈ l.toFinset, (s j) ^ 2) * ∫ x : Vec n,
        (∏ j, (‖x j‖ : ℂ) ^ (if j ∈ l then s j - 2 else s j)) * f x := by
  induction l generalizing s with
  | nil => simp [listCoordLaplacian]
  | cons i is ih =>
    rw [List.nodup_cons] at hl; simp only [listCoordLaplacian, ContinuousLinearMap.comp_apply]
    rw [integral_prod_norm_cpow_mul_coordLaplacian i (hs i |>.1 List.mem_cons_self)
      (fun j => (hs j).2), ih hl.2 (fun j => by
        by_cases hj : j = i
        · subst hj; exact ⟨fun h => (hl.1 h).elim, by simp; linarith [(hs j).1 List.mem_cons_self]⟩
        rw [Function.update_of_ne hj]
        exact ⟨fun h => (hs j).1 (List.mem_cons_of_mem i h), (hs j).2⟩),
      List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne fun (h : j = i) => hl.1 (h ▸ List.mem_toFinset.mp hj)]))
      (congrArg _ (funext fun x => congrArg (· * f x) (Finset.prod_congr rfl fun j _ => by
        by_cases hji : j = i <;> [(subst hji; simp [hl.1]); simp [hji]])))
private lemma integral_prod_norm_cpow_mul_prodCoordLaplacian {n : ℕ} {s : Fin n → ℂ}
    (hs : ∀ i, -2 < (s i).re) (k : ℕ) (f : SSp n) :
    ∫ x : Vec n, (∏ i, (‖x i‖ : ℂ) ^ (s i + 2 * (k : ℂ))) * (prodCoordLaplacian k f) x =
      (∏ i, ∏ j ∈ Finset.range k, (s i + 2 * ((j : ℂ) + 1)) ^ 2) *
        ∫ x : Vec n, (∏ i, (‖x i‖ : ℂ) ^ (s i)) * f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    change ∫ x, (∏ i, (‖x i‖ : ℂ) ^ (s i + 2 * ((k + 1 : ℕ) : ℂ))) *
      listCoordLaplacian (List.finRange n) (prodCoordLaplacian k f) x = _
    rw [integral_prod_norm_cpow_mul_listCoordLaplacian (List.finRange n) (List.nodup_finRange n)
      (fun j => ⟨fun _ => by simp; linarith [hs j, Nat.cast_nonneg (α := ℝ) k],
        by simp; linarith [hs j, Nat.cast_nonneg (α := ℝ) k]⟩),
      show (List.finRange n).toFinset = Finset.univ by ext; simp]
    simp_rw [show ∀ x : Vec n, (∏ j, (‖x j‖ : ℂ) ^ (if j ∈ List.finRange n then
        s j + 2 * ((k + 1 : ℕ) : ℂ) - 2 else s j + 2 * ((k + 1 : ℕ) : ℂ))) =
        ∏ j, (‖x j‖ : ℂ) ^ (s j + 2 * (k : ℂ)) from fun x =>
      Finset.prod_congr rfl fun j _ => by simp [List.mem_finRange]; ring_nf]
    rw [ih, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => by
      rw [Finset.prod_range_succ, mul_comm]; congr 1; push_cast; ring)
private noncomputable def rieszProdShiftCount {n : ℕ} (s : Fin n → ℂ) : ℕ :=
  Finset.univ.sup (fun i => Nat.floor (max 0 (-(s i).re / 2)) + 1)
private lemma rieszProdShiftCount_spec {n : ℕ} (s : Fin n → ℂ) (i : Fin n) :
    -2 < (s i + 2 * (rieszProdShiftCount s : ℂ)).re := by
  have hcast : (Nat.floor (max 0 (-(s i).re / 2)) + 1 : ℝ) ≤ (rieszProdShiftCount s : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun j => Nat.floor (max 0 (-(s j).re / 2)) + 1)
      (Finset.mem_univ i)
  have := Nat.lt_floor_add_one (max 0 (-(s i).re / 2)); simp
  linarith [le_max_right 0 (-(s i).re / 2)]
/-- General `n`-dimensional meromorphically continued product Riesz distribution. -/
noncomputable def rieszDistProd {n : ℕ} (s : Fin n → ℂ) : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  (∏ i : Fin n, rieszShiftCoeff (s i) (rieszProdShiftCount s)) •
    PointwiseConvergenceCLM.precomp ℂ (prodCoordLaplacian (rieszProdShiftCount s))
      (rieszRawProdDist (fun i => s i + 2 * (rieszProdShiftCount s : ℂ))
        (rieszProdShiftCount_spec s))
/-- Independence of the continuation order `m` for `rieszDistProd`. -/
theorem rieszDistProd_eq_shift_integral {n : ℕ} (s : Fin n → ℂ) {m : ℕ}
    (hm : ∀ i : Fin n, -2 < (s i).re + 2 * (m : ℝ)) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    rieszDistProd s h = (∏ i : Fin n, rieszShiftCoeff (s i) m) *
      ∫ x : EuclideanSpace ℂ (Fin n),
        (∏ i : Fin n, (‖x i‖ : ℂ) ^ (s i + 2 * (m : ℂ))) * (prodCoordLaplacian m h) x := by
  change (∏ i, rieszShiftCoeff (s i) (rieszProdShiftCount s)) *
    rieszRawProdDist _ (rieszProdShiftCount_spec s) (prodCoordLaplacian _ h) = _
  rw [rieszRawProdDist_apply]
  have hlift {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₁ : ∀ i, -2 < (s i).re + 2 * (m₁ : ℝ)) :
      (∏ i, rieszShiftCoeff (s i) m₁) * ∫ x : Vec n,
          (∏ i, (‖x i‖ : ℂ) ^ (s i + 2 * (m₁ : ℂ))) * (prodCoordLaplacian m₁ h) x =
      (∏ i, rieszShiftCoeff (s i) m₂) * ∫ x : Vec n,
          (∏ i, (‖x i‖ : ℂ) ^ (s i + 2 * (m₂ : ℂ))) * (prodCoordLaplacian m₂ h) x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp_rw [show ∀ x : Vec n, (∏ i, (‖x i‖ : ℂ) ^ (s i + 2 * ((m₁ + k : ℕ) : ℂ))) =
        ∏ i, (‖x i‖ : ℂ) ^ ((s i + 2 * (m₁ : ℂ)) + 2 * (k : ℂ)) from fun x =>
        Finset.prod_congr rfl fun i _ => by push_cast; congr 1; ring,
      show prodCoordLaplacian (m₁ + k) h = prodCoordLaplacian k (prodCoordLaplacian m₁ h) from
        clmPow_add _ m₁ k h]
    rw [integral_prod_norm_cpow_mul_prodCoordLaplacian (s := fun i => s i + 2 * (m₁ : ℂ))
      (fun i => by simpa using hm₁ i) k, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => by
      rw [rieszShiftCoeff_add, mul_assoc, rieszShiftCoeff_def,
        inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 2 fun hz => by
          have hre := congrArg Complex.re hz; simp at hre
          linarith [hm₁ i, Nat.cast_nonneg (α := ℝ) j]), mul_one])
  exact (hlift (le_max_left _ m) (fun i => by simpa using rieszProdShiftCount_spec s i)).trans
    (hlift (le_max_right _ m) hm).symm
/-- In the convergent region `∀ i, -2 < (s i).re`, `rieszDistProd s` is an integral. -/
theorem rieszDistProd_eq_integral {n : ℕ} {s : Fin n → ℂ} (hs : ∀ i : Fin n, -2 < (s i).re)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    rieszDistProd s h =
      ∫ x : EuclideanSpace ℂ (Fin n), (∏ i : Fin n, (‖x i‖ : ℂ) ^ (s i)) * h x := by
  simpa using rieszDistProd_eq_shift_integral s (m := 0) (fun i => by simpa using hs i) h
/-- Two Schwartz functions agreeing on `{x | ∀ i, x i ≠ 0}` have equal `rieszDistProd` values. -/
theorem rieszDistProd_apply_zero_of_eq_on_nonzero {n : ℕ} (s : Fin n → ℂ)
    {f g : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)}
    (hfg : ∀ x : EuclideanSpace ℂ (Fin n), (∀ i : Fin n, x i ≠ 0) → f x = g x) :
    rieszDistProd s f = rieszDistProd s g := by
  have hdense : Dense {z : Vec n | ∀ i, z i ≠ 0} := Metric.dense_iff.mpr fun z r hr => by
    let δ : ℝ := r / (2 * ((n : ℝ) + 1))
    let w : Vec n := WithLp.toLp 2 fun i => if z i = 0 then (δ : ℂ) else z i
    refine ⟨w, ?_, fun i => by
      dsimp [w]; split_ifs with hzi <;>
        [exact Complex.ofReal_ne_zero.mpr (div_pos hr (by positivity)).ne'; exact hzi]⟩
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hr]
    have hsum : ∑ i, ‖w i - z i‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => show ‖w i - z i‖ ^ 2 ≤ δ ^ 2 by
        dsimp [w]; split_ifs with hzi
        · rw [hzi, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos_den : (0 : ℝ) < (2 * ((n : ℝ) + 1)) ^ 2 := by positivity
    exact hsum.trans_lt (by
      rw [show δ = r / (2 * ((n : ℝ) + 1)) from rfl, div_pow, ← mul_div_assoc,
        div_lt_iff₀ hpos_den]
      nlinarith [sq_pos_of_pos hr, sq_nonneg (n : ℝ)])
  rw [show f = g from SchwartzMap.ext fun x =>
    congrFun (Continuous.ext_on hdense f.continuous g.continuous fun z hz => hfg z hz) x]
/-- Multiplication of a tempered distribution on `EuclideanSpace ℂ (Fin n)` by a function `P`. -/
noncomputable def polyMulDist {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ P T
@[simp] theorem polyMulDist_apply {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    polyMulDist P T h = T (SchwartzMap.smulLeftCLM ℂ P h) := by rfl
/-- The `n`-dimensional twisted quadratic tempered distribution `E(A, x) ∏ |x_i|^{s_i}`. -/
noncomputable def twistedQuadDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ) :
    𝓢'(EuclideanSpace ℂ (Fin n), ℂ) := polyMulDist (quadExpE A) (rieszDistProd s)
@[simp] theorem twistedQuadDist_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    twistedQuadDist A s h = rieszDistProd s (SchwartzMap.smulLeftCLM ℂ (quadExpE A) h) := by rfl
/-- In the convergent region `∀ i, -2 < (s i).re`, `twistedQuadDist A s` is an integral. -/
theorem twistedQuadDist_eq_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {s : Fin n → ℂ}
    (hs : ∀ i : Fin n, -2 < (s i).re) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    twistedQuadDist A s h =
      ∫ x : EuclideanSpace ℂ (Fin n),
        (∏ i : Fin n, (‖x i‖ : ℂ) ^ (s i)) * (quadExpE A x * h x) := by
  rw [twistedQuadDist_apply, rieszDistProd_eq_integral hs]; congr 1; ext x
  rw [mulS_apply (hasTemperateGrowth_quadExpE A)]
end ProductRiesz

/-! ### Part 2: Proposition B.9 (`prop:diffoponfourier`) -/
section PropDiffOpOnFourier
/-- Bilinear quadratic form `quadFormBilin B x = ∑ i, ∑ j, x i * B i j * x j`. -/
def quadFormBilin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j
theorem quadFormBilin_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    quadFormBilin B x = ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j := by rfl
theorem quadFormBilin_single {n : ℕ} (i j : Fin n) (c : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    quadFormBilin (Matrix.single i j c) x = c * (x i * x j) := by
  rw [quadFormBilin_apply, Finset.sum_eq_single i (fun _ _ h => Finset.sum_eq_zero fun _ _ =>
      by simp [h.symm]) (by simp), Finset.sum_eq_single j (fun _ _ h => by simp [h.symm]) (by simp)]
  simp only [Matrix.single_apply, and_self, ↓reduceIte]; ring
private lemma quadFormBilin_smul {n : ℕ} (c : ℂ) (B : Mat n) (x : Vec n) :
    quadFormBilin (c • B) x = c * quadFormBilin B x := by
  simp only [quadFormBilin_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma quadFormBilin_add {n : ℕ} (B₁ B₂ : Mat n) (x : Vec n) :
    quadFormBilin (B₁ + B₂) x = quadFormBilin B₁ x + quadFormBilin B₂ x := by
  simp only [quadFormBilin_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem hasTemperateGrowth_quadFormBilin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (quadFormBilin B).HasTemperateGrowth :=
  HasTemperateGrowth.sum fun i _ => HasTemperateGrowth.sum fun j _ =>
    ((htg_proj i).mul (htg_c (B i j))).mul (htg_proj j)
/-- Derivative factor `quadExpEDerivFactor B x = quadFormBilin B x - conj (quadFormBilin B x)`. -/
def quadExpEDerivFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : ℂ := quadFormBilin B x - starRingEnd ℂ (quadFormBilin B x)
theorem quadExpEDerivFactor_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    quadExpEDerivFactor B x = quadFormBilin B x - starRingEnd ℂ (quadFormBilin B x) := by rfl
theorem quadExpE_eq_exp_derivFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : quadExpE A x = Complex.exp (quadExpEDerivFactor A x) := by
  rw [quadExpE_apply, quadExpEDerivFactor_apply, quadFormBilin_apply]
theorem hasTemperateGrowth_quadExpEDerivFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (quadExpEDerivFactor B).HasTemperateGrowth :=
  (hasTemperateGrowth_quadFormBilin B).sub (htg_conj (hasTemperateGrowth_quadFormBilin B))
private lemma quadExpEDerivFactor_real_smul {n : ℕ} (r : ℝ) (B : Mat n) (x : Vec n) :
    quadExpEDerivFactor (r • B) x = (r : ℂ) * quadExpEDerivFactor B x := by
  rw [show r • B = (r : ℂ) • B by ext i j; simp [Complex.real_smul], quadExpEDerivFactor_apply,
    quadExpEDerivFactor_apply, quadFormBilin_smul, map_mul, Complex.conj_ofReal]; ring
private noncomputable def matEquiv (n : ℕ) : (Fin n → Fin n → ℂ) ≃ₗᵢ[ℝ] Mat n where
  toFun := Matrix.of; invFun := Matrix.of.symm
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' _ := rfl
private noncomputable def evPi {n : ℕ} (i j : Fin n) : (Fin n → Fin n → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℂ) i)
/-- Continuous `ℝ`-linear map `B ↦ quadExpEDerivFactor B x`. -/
noncomputable def quadExpEDerivFactorCLM {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun B => quadExpEDerivFactor B x
       map_add' := fun _ _ => by simp [quadExpEDerivFactor_apply, quadFormBilin_add]; ring
       map_smul' := fun _ _ => by simp [quadExpEDerivFactor_real_smul, Complex.real_smul] } :
      Mat n →ₗ[ℝ] ℂ)
@[simp] theorem quadExpEDerivFactorCLM_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℂ) : quadExpEDerivFactorCLM x B = quadExpEDerivFactor B x := by rfl
private lemma norm_quadExpEDerivFactor_le {n : ℕ} (B : Mat n) (x : Vec n) :
    ‖quadExpEDerivFactor B x‖ ≤ (2 * (n : ℝ) ^ 2) * ‖B‖ * ‖x‖ ^ 2 := by
  have hq : ‖quadFormBilin B x‖ ≤ (n : ℝ) ^ 2 * ‖B‖ * ‖x‖ ^ 2 :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans
      ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        show ‖x i * B i j * x j‖ ≤ ‖B‖ * ‖x‖ ^ 2 by
          rw [norm_mul, norm_mul, sq]
          have := PiLp.norm_apply_le x i; have := PiLp.norm_apply_le x j
          have := Matrix.norm_apply_le_norm B (i := i) (j := j)
          exact (by gcongr : ‖x i‖ * ‖B i j‖ * ‖x j‖ ≤ ‖x‖ * ‖B‖ * ‖x‖).trans_eq (by ring)
        ).trans_eq (by simp [nsmul_eq_mul]; ring))
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_conj]; linarith)
private lemma wirtinger_pair_mat_of_hasFDerivAt {n : ℕ} {f : Mat n → ℂ} {L : Mat n →L[ℝ] ℂ}
    {A : Mat n} (hf : HasFDerivAt f L A) (B : Mat n) :
    wirtingerDeriv f A B = (2 : ℂ)⁻¹ • (L B - Complex.I • L (Complex.I • B)) ∧
    conjWirtingerDeriv f A B = (2 : ℂ)⁻¹ • (L B + Complex.I • L (Complex.I • B)) := by
  have hB : (fderiv ℝ f A) B = L B :=
    (congrArg (fun M : Mat n →L[ℝ] ℂ => M B) hf.fderiv : _)
  have hIB : (fderiv ℝ f A) (Complex.I • B) = L (Complex.I • B) :=
    (congrArg (fun M : Mat n →L[ℝ] ℂ => M (Complex.I • B)) hf.fderiv : _)
  exact ⟨by rw [TauCeti.wirtingerDeriv_apply]; exact congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· -
    Complex.I • ·) hB hIB),
    by rw [TauCeti.conjWirtingerDeriv_apply]; exact congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· +
      Complex.I • ·) hB hIB)⟩
/-- Real Fréchet derivative of `A ↦ quadExpE A x` at `A`. -/
theorem hasFDerivAt_quadExpE_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun A' : Matrix (Fin n) (Fin n) ℂ => quadExpE A' x)
      ((quadExpE A x) • quadExpEDerivFactorCLM x) A := by
  refine ((((Complex.hasDerivAt_exp (quadExpEDerivFactor A x)).hasFDerivAt.restrictScalars ℝ).comp
    A (quadExpEDerivFactorCLM x).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun A' => quadExpE_eq_exp_derivFactor A' x)).congr_fderiv ?_
  ext B; change quadExpEDerivFactorCLM x B • Complex.exp (quadExpEDerivFactor A x) =
    quadExpE A x • quadExpEDerivFactorCLM x B
  rw [quadExpEDerivFactorCLM_apply, ← quadExpE_eq_exp_derivFactor, smul_eq_mul, smul_eq_mul]; ring
/-- Holomorphic Wirtinger derivative of `A ↦ quadExpE A x` in matrix direction `B`. -/
theorem wirtingerDeriv_quadExpE_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    wirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ => quadExpE A' x) A B =
      quadFormBilin B x * quadExpE A x := by
  rw [(wirtinger_pair_mat_of_hasFDerivAt (hasFDerivAt_quadExpE_matrix A x) B).1]
  simp only [smul_apply, quadExpEDerivFactorCLM_apply, smul_eq_mul, quadExpEDerivFactor_apply,
    quadFormBilin_smul, map_mul, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring
/-- Antiholomorphic Wirtinger derivative of `A ↦ quadExpE A x` in matrix direction `B`. -/
theorem conjWirtingerDeriv_quadExpE_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    conjWirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ => quadExpE A' x) A B =
      -(starRingEnd ℂ (quadFormBilin B x)) * quadExpE A x := by
  rw [(wirtinger_pair_mat_of_hasFDerivAt (hasFDerivAt_quadExpE_matrix A x) B).2]
  simp only [smul_apply, quadExpEDerivFactorCLM_apply, smul_eq_mul, quadExpEDerivFactor_apply,
    quadFormBilin_smul, map_mul, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring
/-- Holomorphic entrywise derivative `∂/∂A_{ij} (quadExpE A x) = (x_i x_j) quadExpE A x`. -/
theorem wirtingerDeriv_quadExpE_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) :
    wirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ => quadExpE A' x) A
        (Matrix.single i j (1 : ℂ)) = (x i * x j) * quadExpE A x := by
  rw [wirtingerDeriv_quadExpE_matrix, quadFormBilin_single, one_mul]
/-- Antiholomorphic entrywise derivative `∂/∂\bar{A}_{ij} (quadExpE A x)`. -/
theorem conjWirtingerDeriv_quadExpE_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) :
    conjWirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ => quadExpE A' x) A
        (Matrix.single i j (1 : ℂ)) = -(starRingEnd ℂ (x i * x j)) * quadExpE A x := by
  rw [conjWirtingerDeriv_quadExpE_matrix, quadFormBilin_single, one_mul]
private lemma fderiv_quadExpEDerivFactor_space_and_exp {n : ℕ} (A : Mat n) (x v : Vec n) :
    fderiv ℝ (quadExpEDerivFactor A) x v =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (v i * x j + x i * v j) -
        ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (A i j) * starRingEnd ℂ (v i * x j + x i * v j) ∧
    fderiv ℝ (quadExpE A) x v = fderiv ℝ (quadExpEDerivFactor A) x v * quadExpE A x := by
  have hq : HasFDerivAt (quadFormBilin A)
      (∑ i, ∑ j, ((A i j * x j) • ((EuclideanSpace.proj i).restrictScalars ℝ) +
        (A i j * x i) • ((EuclideanSpace.proj j).restrictScalars ℝ))) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => by
      have hp (k) :=
        ((EuclideanSpace.proj k : Vec n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt (x := x)
      refine (((hp i).mul_const (A i j)).mul (hp j)).congr_fderiv (by
        ext w; simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
          smul_eq_mul]
        change (x i * A i j) * w j + x j * (A i j * w i) = A i j * x j * w i + A i j * x i * w j
        ring)
  have hf : HasFDerivAt (quadExpEDerivFactor A) _ x :=
    (hq.sub (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hq)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hexp := (((Complex.hasDerivAt_exp (quadExpEDerivFactor A x)).hasFDerivAt.restrictScalars ℝ
    ).comp x hf).congr_of_eventuallyEq (Eventually.of_forall (quadExpE_eq_exp_derivFactor A))
  refine ⟨?_, by
    rw [hexp.fderiv, hf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← quadExpE_eq_exp_derivFactor]⟩
  rw [hf.fderiv]; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', sub_apply, sum_apply, add_apply, smul_apply,
    smul_eq_mul, map_sum, map_add]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    first | (change A i j * x j * v i + A i j * x i * v j = _; ring) |
      (change starRingEnd ℂ (A i j * x j * v i) + starRingEnd ℂ (A i j * x i * v j) = _
       simp only [map_mul]; ring)
private lemma hasTemperateGrowth_one_add_norm_sq {n : ℕ} :
    (fun x : Vec n => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  rw [show (fun x : Vec n => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)) =
      fun x => (1 : ℂ) + ∑ i : Fin n, (((x i).re : ℂ) ^ 2 + ((x i).im : ℂ) ^ 2) by
    ext x; rw [EuclideanSpace.norm_sq_eq]; push_cast; congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Complex.ofReal_pow ‖x i‖ 2, Complex.sq_norm, Complex.normSq_apply]; push_cast; ring]
  exact (htg_c 1).add (HasTemperateGrowth.sum fun i _ =>
    ((Complex.ofRealCLM.comp Complex.reCLM).hasTemperateGrowth.comp (htg_proj i) |>.pow 2).add
      ((Complex.ofRealCLM.comp Complex.imCLM).hasTemperateGrowth.comp (htg_proj i) |>.pow 2))
private lemma hasFDerivAt_integral_riesz_quadExpE_pi {n : ℕ} {s : Fin n → ℂ}
    (hs : ∀ i, -2 < (s i).re) (ψ : SSp n) (A₀ : Fin n → Fin n → ℂ) :
    ∃ D : (Fin n → Fin n → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun M => rieszRawProdDist s hs (mulS (quadExpE (matEquiv n M)) ψ)) D A₀ ∧
        ∀ B, D B = rieszRawProdDist s hs (mulS (quadExpE (matEquiv n A₀))
          (mulS (quadExpEDerivFactor (matEquiv n B)) ψ)) := by
  let fp (x : Vec n) : (Fin n → Fin n → ℂ) →L[ℝ] ℂ := (∑ i, ∑ j, (x i * x j) • evPi i j) -
    Complex.conjCLE.toContinuousLinearMap.comp (∑ i, ∑ j, (x i * x j) • evPi i j)
  have hfp (x : Vec n) (M : Fin n → Fin n → ℂ) : fp x M = quadExpEDerivFactor (matEquiv n M) x := by
    simp only [fp, evPi, quadExpEDerivFactor_apply, quadFormBilin_apply, sub_apply,
      ContinuousLinearMap.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [show (∑ i, ∑ j, x i * x j * M i j) = ∑ i, ∑ j, x i * matEquiv n M i j * x j from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change x i * x j * M i j = x i * M i j * x j; ring]; rfl
  let F (M : Fin n → Fin n → ℂ) (x : Vec n) :=
    (∏ i, (‖x i‖ : ℂ) ^ (s i)) * (quadExpE (matEquiv n M) x * ψ x)
  let F' (M : Fin n → Fin n → ℂ) (x : Vec n) := F M x • fp x
  let w2 : Vec n → ℂ := fun x => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)
  have hw2 : w2.HasTemperateGrowth := hasTemperateGrowth_one_add_norm_sq
  let bnd (x : Vec n) := (2 * (n : ℝ) ^ 2) * ‖(∏ i, (‖x i‖ : ℂ) ^ (s i)) * (mulS w2 ψ) x‖
  have hbnd_int : Integrable bnd volume :=
    (integrable_prod_norm_cpow_mul_schwartz hs (mulS w2 ψ)).norm.const_mul _
  have hF_int (M) : Integrable (F M) volume :=
    (integrable_prod_norm_cpow_mul_schwartz hs (mulS (quadExpE (matEquiv n M)) ψ)).congr
      (Eventually.of_forall fun x => by dsimp [F]; rw [mulS_apply (hasTemperateGrowth_quadExpE _)])
  have hF'_meas : AEStronglyMeasurable (F' A₀) volume :=
    ((measurable_prod_norm_cpow s).mul ((continuous_quadExpE (matEquiv n A₀)).measurable.mul
      ψ.continuous.measurable)).aestronglyMeasurable.smul
      ((by fun_prop : Continuous fun x : Vec n => ∑ i, ∑ j, (x i * x j) • evPi i j).sub
        ((ContinuousLinearMap.compL ℝ (Fin n → Fin n → ℂ) ℂ ℂ
          Complex.conjCLE.toContinuousLinearMap).continuous.comp (by fun_prop))
        ).aestronglyMeasurable
  have hbnd : ∀ᵐ x ∂volume, ∀ M ∈ Set.univ, ‖F' M x‖ ≤ bnd x :=
    Eventually.of_forall fun x M _ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B =>
      by
        simp only [F', F, bnd, smul_apply, hfp, smul_eq_mul, norm_mul, norm_quadExpE, one_mul,
          mulS_apply hw2, show ‖w2 x‖ = 1 + ‖x‖ ^ 2 by
            dsimp [w2]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
        have hf := norm_quadExpEDerivFactor_le (matEquiv n B) x; rw [(matEquiv n).norm_map] at hf
        have hle : 2 * (n : ℝ) ^ 2 * ‖B‖ * ‖x‖ ^ 2 ≤ 2 * (n : ℝ) ^ 2 * ‖B‖ * (1 + ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
        exact (mul_le_mul_of_nonneg_left (hf.trans hle) (by positivity)).trans_eq (by ring)
  have hhd := hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    (Eventually.of_forall fun M => (hF_int M).aestronglyMeasurable) (hF_int A₀) hF'_meas hbnd
    hbnd_int (Eventually.of_forall fun x M _ => ((((hasFDerivAt_quadExpE_matrix (matEquiv n M) x
      ).comp M (matEquiv n).toContinuousLinearEquiv.hasFDerivAt).mul_const (ψ x)).const_mul
        (∏ i, (‖x i‖ : ℂ) ^ (s i))).congr_fderiv (by
      ext B; change (∏ i, (‖x i‖ : ℂ) ^ (s i)) * (ψ x * (quadExpE (matEquiv n M) x *
        quadExpEDerivFactorCLM x (matEquiv n B))) = F M x * fp x B
      rw [quadExpEDerivFactorCLM_apply, hfp]; dsimp [F]; ring))
  refine ⟨∫ x, F' A₀ x, hhd.congr_of_eventuallyEq (Eventually.of_forall fun M => by
      dsimp only; rw [rieszRawProdDist_apply]; congr 1; ext x
      rw [mulS_apply (hasTemperateGrowth_quadExpE _)]), fun B => ?_⟩
  rw [ContinuousLinearMap.integral_apply
      (hbnd_int.mono' hF'_meas (hbnd.mono fun x hx => hx A₀ (Set.mem_univ A₀))),
    rieszRawProdDist_apply]; congr 1; ext x
  simp only [F', F, smul_apply, hfp, mulS_apply (hasTemperateGrowth_quadExpE _),
    mulS_apply (hasTemperateGrowth_quadExpEDerivFactor _), smul_eq_mul]; ring
private def HasRieszQuadFDeriv {n : ℕ} {s : Fin n → ℂ} (hs : ∀ i, -2 < (s i).re)
    (L : SSp n →L[ℂ] SSp n) : Prop :=
  ∀ (φ : SSp n) (A : Fin n → Fin n → ℂ), ∃ D : (Fin n → Fin n → ℂ) →L[ℝ] ℂ,
    HasFDerivAt (fun A' => rieszRawProdDist s hs (L (mulS (quadExpE (matEquiv n A')) φ))) D A ∧
    ∀ B, D B = rieszRawProdDist s hs (L (mulS (quadExpE (matEquiv n A))
      (mulS (quadExpEDerivFactor (matEquiv n B)) φ)))
private lemma hasRieszQuadFDeriv_add {n : ℕ} {s : Fin n → ℂ} {hs : ∀ i, -2 < (s i).re}
    {L₁ L₂ : SSp n →L[ℂ] SSp n} (h₁ : HasRieszQuadFDeriv hs L₁) (h₂ : HasRieszQuadFDeriv hs L₂) :
    HasRieszQuadFDeriv hs (L₁ + L₂) := fun φ A => by
  obtain ⟨D₁, hd₁, he₁⟩ := h₁ φ A; obtain ⟨D₂, hd₂, he₂⟩ := h₂ φ A
  exact ⟨D₁ + D₂, by simpa only [add_apply, map_add] using hd₁.fun_add hd₂,
    fun B => by rw [add_apply, he₁ B, he₂ B, ← map_add]; rfl⟩
private lemma hasRieszQuadFDeriv_comp_lineDeriv {n : ℕ} {s : Fin n → ℂ} {hs : ∀ i, -2 < (s i).re}
    {L : SSp n →L[ℂ] SSp n} (hL : HasRieszQuadFDeriv hs L) (v : Vec n) :
    HasRieszQuadFDeriv hs (L.comp (LineDeriv.lineDerivOpCLM ℂ (SSp n) v)) := by
  let lP (i j : Fin n) (x : Vec n) := v i * x j + x i * v j
  have hlP (i j) : (lP i j).HasTemperateGrowth :=
    ((htg_c (v i)).mul (htg_proj j)).add ((htg_proj i).mul (htg_c (v j)))
  let lN (i j : Fin n) (x : Vec n) := starRingEnd ℂ (v i * x j + x i * v j)
  have hlN (i j) : (lN i j).HasTemperateGrowth := htg_conj (hlP i j)
  have hld (M : Mat n) (P Q : Vec n → ℂ) (hP : P.HasTemperateGrowth) (hQ : Q.HasTemperateGrowth)
      (hP' : ∀ x, fderiv ℝ P x v = fderiv ℝ (quadExpEDerivFactor M) x v * Q x) (ψ : SSp n) :
      ∂_{v} (mulS P ψ) = mulS P (∂_{v} ψ) + ∑ i, ∑ j,
        (M i j • mulS Q (mulS (lP i j) ψ) - starRingEnd ℂ (M i j) • mulS Q (mulS (lN i j) ψ)) := by
    have htgF : (fun x => fderiv ℝ (quadExpEDerivFactor M) x v).HasTemperateGrowth := by
      simp_rw [fun x => (fderiv_quadExpEDerivFactor_space_and_exp M x v).1]
      exact (HasTemperateGrowth.sum fun i _ => HasTemperateGrowth.sum fun j _ =>
        (htg_c (M i j)).mul (hlP i j)).sub (HasTemperateGrowth.sum fun i _ =>
          HasTemperateGrowth.sum fun j _ => (htg_c _).mul (hlN i j))
    ext x; rw [lineDerivOp_smulLeftCLM hP ψ v, add_apply, add_apply, mulS_apply hP,
      mulS_apply ((show (fun x => fderiv ℝ P x v) = _ from funext hP') ▸ htgF.mul hQ), hP' x,
      (fderiv_quadExpEDerivFactor_space_and_exp M x v).1, sum_apply, add_comm]; congr 1
    simp only [sum_apply, sub_apply, smul_apply, mulS_apply hQ, mulS_apply (hlP _ _),
      mulS_apply (hlN _ _), smul_eq_mul, lP, lN, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let I (ψ : SSp n) (M : Fin n → Fin n → ℂ) :=
    rieszRawProdDist s hs (L (mulS (quadExpE (matEquiv n M)) ψ))
  have hIlin (M) (ψ : SSp n) : rieszRawProdDist s hs (L (∂_{v} (mulS (quadExpE (matEquiv n M)) ψ)))
      = I (∂_{v} ψ) M + ∑ i, ∑ j,
          (M i j * I (mulS (lP i j) ψ) M - starRingEnd ℂ (M i j) * I (mulS (lN i j) ψ) M) := by
    rw [hld (matEquiv n M) _ _ (hasTemperateGrowth_quadExpE _) (hasTemperateGrowth_quadExpE _)
      (fun x => (fderiv_quadExpEDerivFactor_space_and_exp _ x v).2) ψ]
    simp only [map_add, map_sum, map_sub, map_smul, smul_eq_mul]; rfl
  intro φ A; obtain ⟨D0, hd0, he0⟩ := hL (∂_{v} φ) A
  choose DP hdP heP using fun i j => hL (mulS (lP i j) φ) A
  choose DN hdN heN using fun i j => hL (mulS (lN i j) φ) A
  refine ⟨_, by
      rw [show (fun A' => rieszRawProdDist s hs ((L.comp (LineDeriv.lineDerivOpCLM ℂ (SSp n) v))
          (mulS (quadExpE (matEquiv n A')) φ))) = fun A' => I (∂_{v} φ) A' + ∑ i, ∑ j,
            (A' i j * I (mulS (lP i j) φ) A' - starRingEnd ℂ (A' i j) * I (mulS (lN i j) φ) A')
          from funext fun A' => hIlin A' φ]
      exact hd0.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((evPi i j).hasFDerivAt.fun_mul (hdP i j)).fun_sub
            ((Complex.conjCLE.toContinuousLinearMap.comp (evPi i j)).hasFDerivAt.fun_mul
              (hdN i j))), fun B => ?_⟩
  simp only [add_apply, sum_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, evPi, smul_eq_mul, he0 B, heP _ _ B, heN _ _ B]
  rw [LineDeriv.lineDerivOpCLM_apply, hIlin A _, show I (∂_{v} (mulS
      (quadExpEDerivFactor (matEquiv n B)) φ)) A = I (mulS (quadExpEDerivFactor (matEquiv n B))
      (∂_{v} φ)) A + ∑ i, ∑ j, (B i j * I (mulS (lP i j) φ) A -
      starRingEnd ℂ (B i j) * I (mulS (lN i j) φ) A) by
    have h2 := hld (matEquiv n B) _ (fun _ => 1) (hasTemperateGrowth_quadExpEDerivFactor _)
      (htg_c 1) (fun _ => (mul_one _).symm) φ
    simp only [SchwartzMap.smulLeftCLM_const, one_smul] at h2
    dsimp only [I]; rw [h2]; simp only [map_add, map_sum, map_sub, map_smul, smul_eq_mul]; rfl,
    add_assoc]; congr 1
  simp_rw [← Finset.sum_add_distrib,
    ← mulS_comm (hasTemperateGrowth_quadExpEDerivFactor _) (hlP _ _),
    ← mulS_comm (hasTemperateGrowth_quadExpEDerivFactor _) (hlN _ _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change A i j * I _ A + I _ A * B i j -
      (starRingEnd ℂ (A i j) * I _ A + I _ A * starRingEnd ℂ (B i j)) = _; ring
private lemma hasRieszQuadFDeriv_prodCoordLaplacian {n : ℕ} {s : Fin n → ℂ}
    (hs : ∀ i, -2 < (s i).re) (m : ℕ) : HasRieszQuadFDeriv hs (prodCoordLaplacian m) := by
  have hlist : ∀ l : List (Fin n), ∀ L, HasRieszQuadFDeriv hs L →
      HasRieszQuadFDeriv hs (L.comp (listCoordLaplacian l)) := fun l => by
    induction l with
    | nil => intro L hL; simpa [listCoordLaplacian] using hL
    | cons i is ih =>
      intro L hL; rw [listCoordLaplacian, ← ContinuousLinearMap.comp_assoc]; refine ih _ ?_
      dsimp only [coordLaplacian]
      rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc]
      exact hasRieszQuadFDeriv_add
        (hasRieszQuadFDeriv_comp_lineDeriv (hasRieszQuadFDeriv_comp_lineDeriv hL _) _)
        (hasRieszQuadFDeriv_comp_lineDeriv (hasRieszQuadFDeriv_comp_lineDeriv hL _) _)
  have hpow : ∀ k : ℕ, ∀ L, HasRieszQuadFDeriv hs L →
      HasRieszQuadFDeriv hs (L.comp (prodCoordLaplacian k)) := fun k => by
    induction k with
    | zero => intro L hL; simpa [prodCoordLaplacian, clmPow] using hL
    | succ k ih =>
      intro L hL; change HasRieszQuadFDeriv hs (L.comp ((listCoordLaplacian _).comp _))
      rw [← ContinuousLinearMap.comp_assoc]; exact ih _ (hlist (List.finRange n) L hL)
  simpa using hpow m (ContinuousLinearMap.id ℂ _) (hasFDerivAt_integral_riesz_quadExpE_pi hs)
/-- Continuous `ℝ`-linear map giving the Fréchet derivative of
`A' ↦ complexBilinFourierDist n (polyMulDist P (twistedQuadDist A' s)) h` at `A`. -/
noncomputable def diffOpFourierDerivCLM {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun B => complexBilinFourierDist n
        (polyMulDist (fun x => quadExpEDerivFactor B x * P x) (twistedQuadDist A s)) h
       map_add' := fun B₁ B₂ => by
        simp only [complexBilinFourierDist_apply, polyMulDist_apply,
          ← map_add (twistedQuadDist A s)]; congr 1; ext x
        rw [add_apply, mulS_apply (htg_mul (hasTemperateGrowth_quadExpEDerivFactor (B₁ + B₂)) hP),
          mulS_apply (htg_mul (hasTemperateGrowth_quadExpEDerivFactor B₁) hP),
          mulS_apply (htg_mul (hasTemperateGrowth_quadExpEDerivFactor B₂) hP),
          ← quadExpEDerivFactorCLM_apply, ← quadExpEDerivFactorCLM_apply,
          ← quadExpEDerivFactorCLM_apply, map_add]; ring
       map_smul' := fun r B => by
        simp only [RingHom.id_apply, complexBilinFourierDist_apply, polyMulDist_apply,
          Complex.real_smul, ← smul_eq_mul, ← map_smul (twistedQuadDist A s)]; congr 1; ext x
        have htg1 : (fun y : Vec n => quadExpEDerivFactor (r • B) y • P y).HasTemperateGrowth := by
          simpa only [smul_eq_mul] using
            htg_mul (hasTemperateGrowth_quadExpEDerivFactor (r • B)) hP
        have htg2 : (fun y : Vec n => quadExpEDerivFactor B y • P y).HasTemperateGrowth := by
          simpa only [smul_eq_mul] using
            htg_mul (hasTemperateGrowth_quadExpEDerivFactor B) hP
        rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg1,
          SchwartzMap.smulLeftCLM_apply_apply htg2,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, quadExpEDerivFactor_real_smul]; ring } :
          Mat n →ₗ[ℝ] ℂ)
@[simp] theorem diffOpFourierDerivCLM_apply {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) (A B : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    diffOpFourierDerivCLM P hP A s h B = complexBilinFourierDist n
      (polyMulDist (fun x => quadExpEDerivFactor B x * P x) (twistedQuadDist A s)) h := by rfl
/-- Unconditional distributional Proposition B.9 with an arbitrary temperate-growth prefactor. -/
theorem prop_diffOpOnFourier_poly_fderiv {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    HasFDerivAt (fun A' : Matrix (Fin n) (Fin n) ℂ =>
        complexBilinFourierDist n (polyMulDist P (twistedQuadDist A' s)) h)
      (diffOpFourierDerivCLM P hP A s h) A := by
  let φ := mulS P (complexBilinFourierSchwartz n h); let m := rieszProdShiftCount s
  obtain ⟨D, hd, he⟩ := hasRieszQuadFDeriv_prodCoordLaplacian (rieszProdShiftCount_spec s) m φ
    ((matEquiv n).symm A)
  refine (((hd.const_mul (∏ i, rieszShiftCoeff (s i) m)).comp A
    (matEquiv n).symm.toContinuousLinearEquiv.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun A' => by
        rw [complexBilinFourierDist_apply, polyMulDist_apply, twistedQuadDist_apply]; rfl)
    ).congr_fderiv ?_
  ext B; have hsm : mulS (quadExpE A) (mulS (quadExpEDerivFactor B) φ) = mulS (quadExpE A)
      (mulS (fun x => quadExpEDerivFactor B x * P x) (complexBilinFourierSchwartz n h)) := by
    ext y; dsimp only [φ]
    simp only [mulS_apply (hasTemperateGrowth_quadExpE A),
      mulS_apply (hasTemperateGrowth_quadExpEDerivFactor B), mulS_apply hP,
      mulS_apply (htg_mul (hasTemperateGrowth_quadExpEDerivFactor B) hP)]; ring
  change (∏ i, rieszShiftCoeff (s i) m) * D ((matEquiv n).symm B) =
    diffOpFourierDerivCLM P hP A s h B
  rw [he, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, hsm,
    diffOpFourierDerivCLM_apply, complexBilinFourierDist_apply, polyMulDist_apply,
    twistedQuadDist_apply]; rfl
private lemma polyMulDist_wirtinger_eq {n : ℕ} {P : Vec n → ℂ} (hP : P.HasTemperateGrowth)
    (B : Mat n) (T : TDist n) :
    (2 : ℂ)⁻¹ • complexBilinFourierDist n (polyMulDist (fun x => quadExpEDerivFactor B x * P x) T)
      + ((2 : ℂ)⁻¹ * -Complex.I) • complexBilinFourierDist n
        (polyMulDist (fun x => quadExpEDerivFactor (Complex.I • B) x * P x) T) =
      complexBilinFourierDist n (polyMulDist (fun x => quadFormBilin B x * P x) T) ∧
    (2 : ℂ)⁻¹ • complexBilinFourierDist n (polyMulDist (fun x => quadExpEDerivFactor B x * P x) T)
      + ((2 : ℂ)⁻¹ * Complex.I) • complexBilinFourierDist n
        (polyMulDist (fun x => quadExpEDerivFactor (Complex.I • B) x * P x) T) =
      complexBilinFourierDist n
        (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin B x) * P x) T) := by
  have haux (sg : ℂ) (Q : Vec n → ℂ) (hQ : Q.HasTemperateGrowth)
      (hEq : ∀ x, (2 : ℂ)⁻¹ * (quadExpEDerivFactor B x +
        sg * quadExpEDerivFactor (Complex.I • B) x) * P x = Q x) :
      (2 : ℂ)⁻¹ • complexBilinFourierDist n (polyMulDist (fun x => quadExpEDerivFactor B x * P x) T)
        + ((2 : ℂ)⁻¹ * sg) • complexBilinFourierDist n
          (polyMulDist (fun x => quadExpEDerivFactor (Complex.I • B) x * P x) T) =
        complexBilinFourierDist n (polyMulDist Q T) := by
    ext h; simp only [add_apply, smul_apply, complexBilinFourierDist_apply, polyMulDist_apply]
    rw [← map_smul T, ← map_smul T, ← map_add T]; congr 1; ext x
    simp only [add_apply, smul_apply,
      mulS_apply (htg_mul (hasTemperateGrowth_quadExpEDerivFactor _) hP), mulS_apply hQ,
      smul_eq_mul]
    linear_combination (complexBilinFourierSchwartz n h x) * hEq x
  refine ⟨haux (-Complex.I) _ (htg_mul (hasTemperateGrowth_quadFormBilin B) hP) fun x => ?_,
    haux Complex.I _ (htg_mul (htg_neg (htg_conj (hasTemperateGrowth_quadFormBilin B))) hP)
      fun x => ?_⟩ <;> (simp only [quadExpEDerivFactor_apply, quadFormBilin_smul, map_mul,
        Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring)
private lemma hasFDerivAt_twistedQuadDist_fourier {n : ℕ} (A : Mat n) (s : Fin n → ℂ) (h : SSp n) :
    HasFDerivAt (fun A' : Mat n => complexBilinFourierDist n (twistedQuadDist A' s) h)
      (diffOpFourierDerivCLM (fun _ => 1) (htg_c 1) A s h) A := by
  simpa [polyMulDist, TemperedDistribution.smulLeftCLM_const] using
    prop_diffOpOnFourier_poly_fderiv (fun _ : Vec n => (1 : ℂ)) (htg_c 1) A s h
/-- Unconditional distributional Proposition B.9 (`prop:diffoponfourier`): Fréchet derivative of
`A' ↦ (𝓕_c (twistedQuadDist A' s), h)` in direction `B`. -/
theorem prop_diffOpOnFourier_fderiv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    fderiv ℝ (fun A' : Matrix (Fin n) (Fin n) ℂ =>
        complexBilinFourierDist n (twistedQuadDist A' s) h) A B =
      complexBilinFourierDist n (polyMulDist (quadExpEDerivFactor B) (twistedQuadDist A s)) h := by
  rw [(hasFDerivAt_twistedQuadDist_fourier A s h).fderiv, diffOpFourierDerivCLM_apply]
  simp only [mul_one]
/-- Unconditional distributional Proposition B.9 for holomorphic Wirtinger derivatives with `P`. -/
theorem prop_diffOpOnFourier_poly_wirtinger {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) (A B : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    wirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ =>
        complexBilinFourierDist n (polyMulDist P (twistedQuadDist A' s)) h) A B =
      complexBilinFourierDist n
        (polyMulDist (fun x => quadFormBilin B x * P x) (twistedQuadDist A s)) h := by
  rw [(wirtinger_pair_mat_of_hasFDerivAt (prop_diffOpOnFourier_poly_fderiv P hP A s h) B).1]
  have hEq := congrArg (fun T : TDist n => T h)
    (polyMulDist_wirtinger_eq hP B (twistedQuadDist A s)).1
  simp only [add_apply, smul_apply, diffOpFourierDerivCLM_apply, smul_eq_mul] at hEq ⊢
  rw [← hEq]; ring
/-- Unconditional distributional Proposition B.9 for the holomorphic Wirtinger derivative. -/
theorem prop_diffOpOnFourier_wirtinger {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    wirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ =>
        complexBilinFourierDist n (twistedQuadDist A' s) h) A B =
      complexBilinFourierDist n (polyMulDist (quadFormBilin B) (twistedQuadDist A s)) h := by
  simpa [polyMulDist, TemperedDistribution.smulLeftCLM_const] using
    prop_diffOpOnFourier_poly_wirtinger (fun _ : Vec n => (1 : ℂ)) (htg_c 1) A B s h
/-- Unconditional distributional Proposition B.9 for the antiholomorphic Wirtinger derivative. -/
theorem prop_diffOpOnFourier_conjWirtinger {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (s : Fin n → ℂ) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    conjWirtingerDeriv (fun A' : Matrix (Fin n) (Fin n) ℂ =>
        complexBilinFourierDist n (twistedQuadDist A' s) h) A B =
      complexBilinFourierDist n
        (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin B x)) (twistedQuadDist A s)) h := by
  rw [(wirtinger_pair_mat_of_hasFDerivAt (hasFDerivAt_twistedQuadDist_fourier A s h) B).2]
  have hEq := congrArg (fun T : TDist n => T h)
    (polyMulDist_wirtinger_eq (htg_c 1) B (twistedQuadDist A s)).2
  simp only [add_apply, smul_apply, diffOpFourierDerivCLM_apply, smul_eq_mul, mul_one] at hEq ⊢
  rw [← hEq]; ring
/-- Product of directional derivative factors along a list of matrix directions `Bs`. -/
def quadExpEIterFactor {n : ℕ} :
    List (Matrix (Fin n) (Fin n) ℂ) → EuclideanSpace ℂ (Fin n) → ℂ
  | [] => fun _ => 1
  | B :: Bs => fun x => quadExpEDerivFactor B x * quadExpEIterFactor Bs x
@[simp] theorem quadExpEIterFactor_nil {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    quadExpEIterFactor ([] : List (Matrix (Fin n) (Fin n) ℂ)) x = 1 := by rfl
@[simp] theorem quadExpEIterFactor_cons {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (Bs : List (Matrix (Fin n) (Fin n) ℂ)) (x : EuclideanSpace ℂ (Fin n)) :
    quadExpEIterFactor (B :: Bs) x = quadExpEDerivFactor B x * quadExpEIterFactor Bs x := by rfl
theorem hasTemperateGrowth_quadExpEIterFactor {n : ℕ} (Bs : List (Matrix (Fin n) (Fin n) ℂ)) :
    (quadExpEIterFactor Bs).HasTemperateGrowth := by
  induction Bs with
  | nil => exact htg_c 1
  | cons B Bs ih => exact (hasTemperateGrowth_quadExpEDerivFactor B).mul ih
/-- Unconditional distributional Proposition B.9 for iterated directional derivatives along `Bs`. -/
theorem prop_diffOpOnFourier_iterated {n : ℕ} (Bs : List (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    iteratedFDerivAlong ℝ Bs (fun A' : Matrix (Fin n) (Fin n) ℂ =>
        complexBilinFourierDist n (twistedQuadDist A' s) h) A =
      complexBilinFourierDist n (polyMulDist (quadExpEIterFactor Bs) (twistedQuadDist A s)) h := by
  induction Bs generalizing A with
  | nil => simp [TauCeti.iteratedFDerivAlong_nil, quadExpEIterFactor, polyMulDist,
      TemperedDistribution.smulLeftCLM_const]
  | cons B Bs ih =>
    rw [TauCeti.iteratedFDerivAlong_cons_apply, show iteratedFDerivAlong ℝ Bs
        (fun A' => complexBilinFourierDist n (twistedQuadDist A' s) h) = fun A' =>
        complexBilinFourierDist n (polyMulDist (quadExpEIterFactor Bs) (twistedQuadDist A' s)) h
      from funext fun A' => ih A']
    exact congrArg (fun L : Mat n →L[ℝ] ℂ => L B) (prop_diffOpOnFourier_poly_fderiv
      (quadExpEIterFactor Bs) (hasTemperateGrowth_quadExpEIterFactor Bs) A s h).fderiv

private lemma hasDerivAt_line_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℂ} {L : V →L[ℝ] ℂ} {p v : V} (hf : HasFDerivAt f L p) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (L v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  simpa [Function.comp_def] using
    (show HasFDerivAt f L (p + (0 : ℝ) • v) by simpa using hf).comp_hasDerivAt 0 hl
private lemma isRepresentedBy_fderiv_of_polyBound {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : V → TDist n} {T' : TDist n} {g : V → Vec n → ℂ} {p v : V} {U : Set V}
    (hU : U ∈ 𝓝 p) (hrep : ∀ q ∈ U, IsRepresentedBy (F q) (g q))
    (hF : ∀ h : SSp n, HasDerivAt (fun t : ℝ => F (p + t • v) h) (T' h) 0)
    (hdiff : ∀ y, ∀ q ∈ U, DifferentiableAt ℝ (fun q' => g q' y) q)
    (hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (fun q' => g q' y) p v) volume)
    (hbound : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ q ∈ U,
      ‖fderiv ℝ (fun q' => g q' y) q v‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k) :
    IsRepresentedBy T' (fun y => fderiv ℝ (fun q' => g q' y) p v) := by
  obtain ⟨C, k, hCk⟩ := hbound
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp
    (((by fun_prop : Continuous fun t : ℝ => p + t • v).continuousAt (x := 0)).preimage_mem_nhds
      (by simpa using hU))
  let C' : ℝ := max 0 C; let w : Vec n → ℂ := fun y => ((1 + ‖y‖ ^ 2 : ℝ) : ℂ) ^ k
  have hw : w.HasTemperateGrowth := hasTemperateGrowth_one_add_norm_sq.pow k
  have hpU : p ∈ U := mem_of_mem_nhds hU; rw [isRepresentedBy_iff]; refine ⟨?_, fun h => ?_⟩
  · exact locallyIntegrable_iff.mpr fun K hK => ((by fun_prop : Continuous fun y : Vec n =>
        C' * (1 + ‖y‖ ^ 2) ^ k).locallyIntegrable.integrableOn_isCompact hK).mono' hmeas.restrict
        (Eventually.of_forall fun y => (hCk y p hpU).trans
          (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)))
  · have hbnd_int : Integrable (fun y => C' * ‖mulS w h y‖) volume :=
      ((mulS w h).integrable (μ := volume)).norm.const_mul C'
    have hbnd_le (y : Vec n) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) :
        ‖fderiv ℝ (fun q' => g q' y) (p + t • v) v * h y‖ ≤ C' * ‖mulS w h y‖ := by
      rw [norm_mul, mulS_apply hw, norm_mul, show ‖w y‖ = (1 + ‖y‖ ^ 2) ^ k by
          dsimp [w]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)],
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hCk y _ (hεU ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity))) (norm_nonneg _)
    have hm : AEStronglyMeasurable (fun y => fderiv ℝ (fun q' => g q' y) p v * h y) volume :=
      hmeas.mul h.continuous.aestronglyMeasurable
    have hl (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v t := by
      simpa using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const v)
    refine ⟨hbnd_int.mono' hm (Eventually.of_forall fun y => by
        simpa using hbnd_le y 0 (Metric.mem_ball_self hε)),
      (hF h).unique (by
        simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hε)
          (eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun t ht =>
            ((hrep _ (hεU ht)).integrable_mul h).aestronglyMeasurable)
          (by simpa using (hrep p hpU).integrable_mul h) (by simpa using hm)
          (Eventually.of_forall fun y t ht => hbnd_le y t ht) hbnd_int
          (Eventually.of_forall fun y t ht =>
            (show HasDerivAt (fun s : ℝ => g (p + s • v) y)
                (fderiv ℝ (fun q' => g q' y) (p + t • v) v) t by
              simpa [Function.comp_def] using
                (hdiff y _ (hεU ht)).hasFDerivAt.comp_hasDerivAt t (hl t)).mul_const (h y))
          ).2.congr_of_eventuallyEq
          (eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun t ht => (hrep _ (hεU ht)).apply_eq h))⟩
private lemma isRepresentedBy_linear_comb {n : ℕ} {T₁ T₂ : TDist n} {g₁ g₂ : Vec n → ℂ}
    (h₁ : IsRepresentedBy T₁ g₁) (h₂ : IsRepresentedBy T₂ g₂) (c₁ c₂ : ℂ) :
    IsRepresentedBy (c₁ • T₁ + c₂ • T₂) (fun y => c₁ * g₁ y + c₂ * g₂ y) := by
  rw [isRepresentedBy_iff]
  refine ⟨(h₁.locallyIntegrable.smul c₁).add (h₂.locallyIntegrable.smul c₂), fun h => ?_⟩
  have i1 := (h₁.integrable_mul h).const_mul c₁; have i2 := (h₂.integrable_mul h).const_mul c₂
  refine ⟨(i1.add i2).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring), ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, h₁.apply_eq h, h₂.apply_eq h, ← integral_const_mul,
    ← integral_add i1 i2]; congr 1; ext y; ring
private lemma hasDistIntegral_and_eq_of_rep {n : ℕ} {T : TDist n} {g : Vec n → ℂ}
    (hrep : IsRepresentedBy (complexBilinFourierDist n T) g) (hcont0 : ContinuousAt g 0) :
    HasDistIntegral T (g 0) ∧ distIntegral T = g 0 :=
  let hdi := (hasDistIntegral_iff_complexBilin T (g 0)).mpr ⟨g, hrep, hcont0, rfl⟩
  ⟨hdi, hdi.distIntegral_eq⟩
/-- Pointwise Proposition B.9 with prefactor `P`. -/
theorem prop_diffOpOnFourier_rep_poly_fderiv {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) (A B : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    {g : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n) → ℂ}
    {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : U ∈ 𝓝 A)
    (hrep : ∀ A' ∈ U, IsRepresentedBy
      (complexBilinFourierDist n (polyMulDist P (twistedQuadDist A' s))) (g A'))
    (hdiff : ∀ y, ∀ A' ∈ U, DifferentiableAt ℝ (fun M => g M y) A')
    (hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (fun M => g M y) A B) volume)
    (hbound : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ A' ∈ U,
      ‖fderiv ℝ (fun M => g M y) A' B‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k) :
    IsRepresentedBy (complexBilinFourierDist n
        (polyMulDist (fun x => quadExpEDerivFactor B x * P x) (twistedQuadDist A s)))
      (fun y => fderiv ℝ (fun M => g M y) A B) :=
  isRepresentedBy_fderiv_of_polyBound (V := Mat n) hU hrep (fun h =>
    hasDerivAt_line_of_hasFDerivAt (V := Mat n) (prop_diffOpOnFourier_poly_fderiv P hP A s h))
    hdiff hmeas hbound
section PointwiseAndCorB10
variable {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
  {g : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n) → ℂ}
  {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : U ∈ 𝓝 A)
  (hrep : ∀ A' ∈ U, IsRepresentedBy (complexBilinFourierDist n (twistedQuadDist A' s)) (g A'))
  (hdiff : ∀ y, ∀ A' ∈ U, DifferentiableAt ℝ (fun M => g M y) A')
include hU hrep hdiff
/-- Pointwise Proposition B.9 (`prop:diffoponfourier`) for real Fréchet derivatives. -/
theorem prop_diffOpOnFourier_rep_fderiv
    (hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (fun M => g M y) A B) volume)
    (hbound : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ A' ∈ U,
      ‖fderiv ℝ (fun M => g M y) A' B‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k) :
    IsRepresentedBy (complexBilinFourierDist n
        (polyMulDist (quadExpEDerivFactor B) (twistedQuadDist A s)))
      (fun y => fderiv ℝ (fun M => g M y) A B) := by
  simpa only [mul_one] using prop_diffOpOnFourier_rep_poly_fderiv (fun _ => 1) (htg_c 1) A B s hU
    (fun A' hA' => by simpa [polyMulDist, TemperedDistribution.smulLeftCLM_const] using hrep A' hA')
    hdiff hmeas hbound
/-- Corollary B.10 for real Fréchet derivatives. -/
theorem cor_diff_distIntegral_fderiv
    (hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (fun M => g M y) A B) volume)
    (hbound : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ A' ∈ U,
      ‖fderiv ℝ (fun M => g M y) A' B‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k)
    (hcont0 : ContinuousAt (fun y => fderiv ℝ (fun M => g M y) A B) 0) :
    HasDistIntegral (polyMulDist (quadExpEDerivFactor B) (twistedQuadDist A s))
        (fderiv ℝ (fun M => g M 0) A B) ∧
      distIntegral (polyMulDist (quadExpEDerivFactor B) (twistedQuadDist A s)) =
        fderiv ℝ (fun M => g M 0) A B :=
  hasDistIntegral_and_eq_of_rep
    (prop_diffOpOnFourier_rep_fderiv A B s hU hrep hdiff hmeas hbound) hcont0
section WirtingerRep
variable (hmeasB : AEStronglyMeasurable (fun y => fderiv ℝ (fun M => g M y) A B) volume)
  (hmeasIB : AEStronglyMeasurable (fun y => fderiv ℝ (fun M => g M y) A (Complex.I • B)) volume)
  (hboundB : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ A' ∈ U,
    ‖fderiv ℝ (fun M => g M y) A' B‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k)
  (hboundIB : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ A' ∈ U,
    ‖fderiv ℝ (fun M => g M y) A' (Complex.I • B)‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k)
include hmeasB hmeasIB hboundB hboundIB
private lemma rep_wirtinger_pair :
    IsRepresentedBy (complexBilinFourierDist n
        (polyMulDist (quadFormBilin B) (twistedQuadDist A s)))
        (fun y => wirtingerDeriv (fun M => g M y) A B) ∧
      IsRepresentedBy (complexBilinFourierDist n (polyMulDist (fun x =>
          -starRingEnd ℂ (quadFormBilin B x)) (twistedQuadDist A s)))
        (fun y => conjWirtingerDeriv (fun M => g M y) A B) := by
  have hB := prop_diffOpOnFourier_rep_fderiv A B s hU hrep hdiff hmeasB hboundB
  have hIB := prop_diffOpOnFourier_rep_fderiv A (Complex.I • B) s hU hrep hdiff hmeasIB hboundIB
  have hTeq := polyMulDist_wirtinger_eq (htg_c 1) B (twistedQuadDist A s)
  simp only [mul_one] at hTeq
  refine ⟨(hTeq.1 ▸ isRepresentedBy_linear_comb hB hIB (2 : ℂ)⁻¹ ((2 : ℂ)⁻¹ * -Complex.I)).congr_ae
      (Eventually.of_forall fun y => by
        dsimp only
        rw [(wirtinger_pair_mat_of_hasFDerivAt (hdiff y A (mem_of_mem_nhds hU)).hasFDerivAt B).1]
        simp only [smul_eq_mul]; ring),
    (hTeq.2 ▸ isRepresentedBy_linear_comb hB hIB (2 : ℂ)⁻¹ ((2 : ℂ)⁻¹ * Complex.I)).congr_ae
      (Eventually.of_forall fun y => by
        dsimp only
        rw [(wirtinger_pair_mat_of_hasFDerivAt (hdiff y A (mem_of_mem_nhds hU)).hasFDerivAt B).2]
        simp only [smul_eq_mul]; ring)⟩
/-- Pointwise Proposition B.9 for holomorphic Wirtinger derivatives `∂/∂A` in direction `B`. -/
theorem prop_diffOpOnFourier_rep_wirtinger :
    IsRepresentedBy (complexBilinFourierDist n
        (polyMulDist (quadFormBilin B) (twistedQuadDist A s)))
      (fun y => wirtingerDeriv (fun M => g M y) A B) :=
  (rep_wirtinger_pair A B s hU hrep hdiff hmeasB hmeasIB hboundB hboundIB).1
/-- Pointwise Proposition B.9 for antiholomorphic Wirtinger derivatives `∂/∂\bar{A}`. -/
theorem prop_diffOpOnFourier_rep_conjWirtinger :
    IsRepresentedBy (complexBilinFourierDist n
        (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin B x)) (twistedQuadDist A s)))
      (fun y => conjWirtingerDeriv (fun M => g M y) A B) :=
  (rep_wirtinger_pair A B s hU hrep hdiff hmeasB hmeasIB hboundB hboundIB).2
/-- Corollary B.10 for holomorphic Wirtinger derivatives `∂/∂A` in direction `B`. -/
theorem cor_diff_distIntegral_wirtinger
    (hcont0 : ContinuousAt (fun y => wirtingerDeriv (fun M => g M y) A B) 0) :
    HasDistIntegral (polyMulDist (quadFormBilin B) (twistedQuadDist A s))
        (wirtingerDeriv (fun M => g M 0) A B) ∧
      distIntegral (polyMulDist (quadFormBilin B) (twistedQuadDist A s)) =
        wirtingerDeriv (fun M => g M 0) A B :=
  hasDistIntegral_and_eq_of_rep
    (prop_diffOpOnFourier_rep_wirtinger A B s hU hrep hdiff hmeasB hmeasIB hboundB hboundIB) hcont0
/-- Corollary B.10 for antiholomorphic Wirtinger derivatives `∂/∂\bar{A}` in direction `B`. -/
theorem cor_diff_distIntegral_conjWirtinger
    (hcont0 : ContinuousAt (fun y => conjWirtingerDeriv (fun M => g M y) A B) 0) :
    HasDistIntegral (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin B x))
          (twistedQuadDist A s)) (conjWirtingerDeriv (fun M => g M 0) A B) ∧
      distIntegral (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin B x))
          (twistedQuadDist A s)) = conjWirtingerDeriv (fun M => g M 0) A B :=
  hasDistIntegral_and_eq_of_rep
    (prop_diffOpOnFourier_rep_conjWirtinger A B s hU hrep hdiff hmeasB hmeasIB hboundB hboundIB)
    hcont0
end WirtingerRep
end PointwiseAndCorB10
section IteratedRepAndCorB10
variable {n : ℕ} (Bs : List (Matrix (Fin n) (Fin n) ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
  (s : Fin n → ℂ) {g : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n) → ℂ}
  {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hUopen : IsOpen U) (hAU : A ∈ U)
  (hrep : ∀ A' ∈ U, IsRepresentedBy (complexBilinFourierDist n (twistedQuadDist A' s)) (g A'))
  (hdiff : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), l <:+ Bs → l ≠ [] → ∀ y, ∀ A' ∈ U,
    DifferentiableAt ℝ (fun M => iteratedFDerivAlong ℝ l.tail (fun N => g N y) M) A')
  (hmeas : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), l <:+ Bs → l ≠ [] → ∀ A' ∈ U,
    AEStronglyMeasurable (fun y => iteratedFDerivAlong ℝ l (fun N => g N y) A') volume)
  (hbound : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), l <:+ Bs → l ≠ [] →
    ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ A' ∈ U,
      ‖iteratedFDerivAlong ℝ l (fun N => g N y) A'‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k)
include hUopen hAU hrep hdiff hmeas hbound
/-- Pointwise Proposition B.9 for arbitrary iterated directional derivatives along `Bs`. -/
theorem prop_diffOpOnFourier_rep_iterated :
    IsRepresentedBy
      (complexBilinFourierDist n (polyMulDist (quadExpEIterFactor Bs) (twistedQuadDist A s)))
      (fun y => iteratedFDerivAlong ℝ Bs (fun M => g M y) A) := by
  induction Bs generalizing A with
  | nil => simpa [TauCeti.iteratedFDerivAlong_nil, quadExpEIterFactor, polyMulDist,
      TemperedDistribution.smulLeftCLM_const] using hrep A hAU
  | cons B Bs ih =>
    have hm := hmeas (B :: Bs) List.suffix_rfl (List.cons_ne_nil B Bs) A hAU
    have hb := hbound (B :: Bs) List.suffix_rfl (List.cons_ne_nil B Bs)
    simp_rw [TauCeti.iteratedFDerivAlong_cons_apply] at hm hb ⊢
    exact prop_diffOpOnFourier_rep_poly_fderiv (quadExpEIterFactor Bs)
      (hasTemperateGrowth_quadExpEIterFactor Bs) A B s (hUopen.mem_nhds hAU)
      (fun A' hA' => ih A' hA' (fun l hl => hdiff l (hl.trans (List.suffix_cons B Bs)))
        (fun l hl => hmeas l (hl.trans (List.suffix_cons B Bs)))
        (fun l hl => hbound l (hl.trans (List.suffix_cons B Bs))))
      (hdiff (B :: Bs) List.suffix_rfl (List.cons_ne_nil B Bs)) hm hb
/-- Corollary B.10 for arbitrary iterated directional derivatives along `Bs`. -/
theorem cor_diff_distIntegral_iterated
    (hcont0 : ContinuousAt (fun y => iteratedFDerivAlong ℝ Bs (fun M => g M y) A) 0) :
    HasDistIntegral (polyMulDist (quadExpEIterFactor Bs) (twistedQuadDist A s))
        (iteratedFDerivAlong ℝ Bs (fun M => g M 0) A) ∧
      distIntegral (polyMulDist (quadExpEIterFactor Bs) (twistedQuadDist A s)) =
        iteratedFDerivAlong ℝ Bs (fun M => g M 0) A :=
  hasDistIntegral_and_eq_of_rep
    (prop_diffOpOnFourier_rep_iterated Bs A s hUopen hAU hrep hdiff hmeas hbound) hcont0
end IteratedRepAndCorB10
section ParamPropB9AndCorB10
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V]
/-- Proposition B.9 along a differentiable parameter map `p ↦ A p` with prefactor `P`. -/
theorem prop_diffOpOnFourier_param_poly_fderiv [NormedSpace ℝ V] (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) {A : V → Matrix (Fin n) (Fin n) ℂ}
    {L : V →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {p : V} (hA : HasFDerivAt A L p)
    (s : Fin n → ℂ) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    HasFDerivAt (fun q : V => complexBilinFourierDist n (polyMulDist P (twistedQuadDist (A q) s)) h)
      ((diffOpFourierDerivCLM P hP (A p) s h).comp L) p :=
  (prop_diffOpOnFourier_poly_fderiv P hP (A p) s h).comp p hA
/-- Distributional Proposition B.9 along a differentiable parameter map `p ↦ A p`. -/
theorem prop_diffOpOnFourier_param_fderiv [NormedSpace ℝ V] {A : V → Matrix (Fin n) (Fin n) ℂ}
    {L : V →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {p : V} (hA : HasFDerivAt A L p) (v : V)
    (s : Fin n → ℂ) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    fderiv ℝ (fun q : V => complexBilinFourierDist n (twistedQuadDist (A q) s) h) p v =
      complexBilinFourierDist n
        (polyMulDist (quadExpEDerivFactor (L v)) (twistedQuadDist (A p) s)) h := by
  have hd : HasFDerivAt (fun q : V => complexBilinFourierDist n (twistedQuadDist (A q) s) h)
      ((diffOpFourierDerivCLM (fun _ => 1) (htg_c 1) (A p) s h).comp L) p := by
    simpa [polyMulDist, TemperedDistribution.smulLeftCLM_const] using
      prop_diffOpOnFourier_param_poly_fderiv (fun _ => 1) (htg_c 1) hA s h
  rw [hd.fderiv]; simp [diffOpFourierDerivCLM_apply]
section ParamHolo
variable [NormedSpace ℂ V] (P : EuclideanSpace ℂ (Fin n) → ℂ) (hP : P.HasTemperateGrowth)
  {A : V → Matrix (Fin n) (Fin n) ℂ} {L : V →L[ℂ] Matrix (Fin n) (Fin n) ℂ} {p : V}
  (hA : HasFDerivAt A L p) (v : V) (s : Fin n → ℂ) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ))
include hP hA
private lemma param_wirtinger_pair :
    wirtingerDeriv (fun q : V => complexBilinFourierDist n
        (polyMulDist P (twistedQuadDist (A q) s)) h) p v = complexBilinFourierDist n
        (polyMulDist (fun x => quadFormBilin (L v) x * P x) (twistedQuadDist (A p) s)) h ∧
    conjWirtingerDeriv (fun q : V => complexBilinFourierDist n
        (polyMulDist P (twistedQuadDist (A q) s)) h) p v = complexBilinFourierDist n
        (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin (L v) x) * P x)
          (twistedQuadDist (A p) s)) h := by
  have hfd := (prop_diffOpOnFourier_param_poly_fderiv P hP (hA.restrictScalars ℝ) s h).fderiv
  have hEq := polyMulDist_wirtinger_eq hP (L v) (twistedQuadDist (A p) s)
  have h1 := congrArg (fun T : TDist n => T h) hEq.1
  have h2 := congrArg (fun T : TDist n => T h) hEq.2
  simp only [add_apply, smul_apply, smul_eq_mul] at h1 h2
  refine ⟨by
      rw [TauCeti.wirtingerDeriv_apply, ← h1, hfd]
      change (2 : ℂ)⁻¹ • (diffOpFourierDerivCLM P hP (A p) s h (L v) -
        Complex.I • diffOpFourierDerivCLM P hP (A p) s h (L (Complex.I • v))) = _
      rw [L.map_smul, diffOpFourierDerivCLM_apply, diffOpFourierDerivCLM_apply]
      simp only [smul_eq_mul]; ring,
    by
      rw [TauCeti.conjWirtingerDeriv_apply, ← h2, hfd]
      change (2 : ℂ)⁻¹ • (diffOpFourierDerivCLM P hP (A p) s h (L v) +
        Complex.I • diffOpFourierDerivCLM P hP (A p) s h (L (Complex.I • v))) = _
      rw [L.map_smul, diffOpFourierDerivCLM_apply, diffOpFourierDerivCLM_apply]
      simp only [smul_eq_mul]; ring⟩
/-- Holomorphic Wirtinger Proposition B.9 along a holomorphic parameter map `A : V → Matrix`. -/
theorem prop_diffOpOnFourier_param_wirtinger :
    wirtingerDeriv (fun q : V => complexBilinFourierDist n
        (polyMulDist P (twistedQuadDist (A q) s)) h) p v = complexBilinFourierDist n
        (polyMulDist (fun x => quadFormBilin (L v) x * P x) (twistedQuadDist (A p) s)) h :=
  (param_wirtinger_pair P hP hA v s h).1
/-- Antiholomorphic Wirtinger Proposition B.9 along a holomorphic parameter map `A : V → Matrix`. -/
theorem prop_diffOpOnFourier_param_conjWirtinger :
    conjWirtingerDeriv (fun q : V => complexBilinFourierDist n
        (polyMulDist P (twistedQuadDist (A q) s)) h) p v = complexBilinFourierDist n
        (polyMulDist (fun x => -starRingEnd ℂ (quadFormBilin (L v) x) * P x)
          (twistedQuadDist (A p) s)) h :=
  (param_wirtinger_pair P hP hA v s h).2
end ParamHolo
section ParamRep
variable [NormedSpace ℝ V] {A : V → Matrix (Fin n) (Fin n) ℂ}
  {L : V →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {p : V} (hA : HasFDerivAt A L p) (v : V) (s : Fin n → ℂ)
  {g : V → EuclideanSpace ℂ (Fin n) → ℂ} {U : Set V} (hU : U ∈ 𝓝 p)
  (hrep : ∀ q ∈ U, IsRepresentedBy (complexBilinFourierDist n (twistedQuadDist (A q) s)) (g q))
  (hdiff : ∀ y, ∀ q ∈ U, DifferentiableAt ℝ (fun q' => g q' y) q)
  (hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (fun q' => g q' y) p v) volume)
  (hbound : ∃ C : ℝ, ∃ k : ℕ, ∀ y, ∀ q ∈ U,
    ‖fderiv ℝ (fun q' => g q' y) q v‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k)
include hA hU hrep hdiff hmeas hbound
/-- Pointwise Proposition B.9 along a differentiable parameter map `p ↦ A p`. -/
theorem prop_diffOpOnFourier_param_rep_fderiv :
    IsRepresentedBy (complexBilinFourierDist n
        (polyMulDist (quadExpEDerivFactor (L v)) (twistedQuadDist (A p) s)))
      (fun y => fderiv ℝ (fun q' => g q' y) p v) :=
  isRepresentedBy_fderiv_of_polyBound hU hrep (fun h => by
    simpa [polyMulDist, TemperedDistribution.smulLeftCLM_const, diffOpFourierDerivCLM_apply] using
      hasDerivAt_line_of_hasFDerivAt
        (prop_diffOpOnFourier_param_poly_fderiv (fun _ => 1) (htg_c 1) hA s h) (v := v))
    hdiff hmeas hbound
/-- Corollary B.10 along a differentiable parameter map `p ↦ A p`. -/
theorem cor_diff_distIntegral_param_fderiv
    (hcont0 : ContinuousAt (fun y => fderiv ℝ (fun q' => g q' y) p v) 0) :
    HasDistIntegral (polyMulDist (quadExpEDerivFactor (L v)) (twistedQuadDist (A p) s))
        (fderiv ℝ (fun q' => g q' 0) p v) ∧
      distIntegral (polyMulDist (quadExpEDerivFactor (L v)) (twistedQuadDist (A p) s)) =
        fderiv ℝ (fun q' => g q' 0) p v :=
  hasDistIntegral_and_eq_of_rep
    (prop_diffOpOnFourier_param_rep_fderiv hA v s hU hrep hdiff hmeas hbound) hcont0
end ParamRep
end ParamPropB9AndCorB10
/-- The Gaiotto matrix `y ↦ gaiottoMatrix x y z t` as a continuous `ℂ`-linear map. -/
noncomputable def gaiottoMatrixYCLM {n : ℕ} (x z t : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun y => gaiottoMatrix x y z t
       map_add' := fun _ _ => by
        simp_rw [gaiottoMatrix_eq_linear_in_y]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]
       map_smul' := fun _ _ => by
        simp_rw [gaiottoMatrix_eq_linear_in_y]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [smul_smul] } : (Fin n → ℂ) →ₗ[ℂ] Mat n)
/-- Holomorphic partial derivative `∂/∂y_r` of the Gaiotto twisted quadratic Fourier transform. -/
theorem prop_diffOpOnFourier_gaiotto_holoPartial {n : ℕ} (P : EuclideanSpace ℂ (Fin n) → ℂ)
    (hP : P.HasTemperateGrowth) (x y z t α : Fin n → ℂ) (r : Fin n)
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    holoPartial r (fun y' => complexBilinFourierDist n
        (polyMulDist P (twistedQuadDist (gaiottoMatrix x y' z t) α)) h) y =
      complexBilinFourierDist n
        (polyMulDist (fun u => quadFormBilin (gaiottoMatrixYCLM x z t (Pi.single r 1)) u * P u)
          (twistedQuadDist (gaiottoMatrix x y z t) α)) h := by
  rw [holoPartial_apply]
  exact prop_diffOpOnFourier_param_wirtinger P hP (gaiottoMatrixYCLM x z t).hasFDerivAt
    (Pi.single r 1) α h
/-- Action of `twistedGaudinOpNoConst t μ r` in `y` matches `twistedGaudinActionPoly`. -/
theorem prop_diffOpOnFourier_gaiotto_twistedGaudinOpNoConst {n : ℕ} (x y z t μ α : Fin n → ℂ)
    (r : Fin n) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    twistedGaudinOpNoConst t μ r (fun y' =>
        complexBilinFourierDist n (twistedQuadDist (gaiottoMatrix x y' z t) α) h) y =
      complexBilinFourierDist n
        (polyMulDist (fun u => twistedGaudinActionPoly x y z t μ r (WithLp.ofLp u))
          (twistedQuadDist (gaiottoMatrix x y z t) α)) h := by
  let T := twistedQuadDist (gaiottoMatrix x y z t) α
  let q (k : Fin n) := quadFormBilin (gaiottoMatrixYCLM x z t (Pi.single k 1))
  have hq (k : Fin n) : (q k).HasTemperateGrowth := hasTemperateGrowth_quadFormBilin _
  have h1 (k : Fin n) (w) : holoPartial k (fun y' => complexBilinFourierDist n
      (twistedQuadDist (gaiottoMatrix x y' z t) α) h) w =
      complexBilinFourierDist n
        (polyMulDist (q k) (twistedQuadDist (gaiottoMatrix x w z t) α)) h := by
    simpa [polyMulDist, TemperedDistribution.smulLeftCLM_const, mul_one] using
      prop_diffOpOnFourier_gaiotto_holoPartial (fun _ => 1) (htg_c 1) x w z t α k h
  have h2 (s : Fin n) : holoPartial r (holoPartial s (fun y' => complexBilinFourierDist n
      (twistedQuadDist (gaiottoMatrix x y' z t) α) h)) y =
      complexBilinFourierDist n (polyMulDist (fun u => q r u * q s u) T) h :=
    (show holoPartial s (fun y' => complexBilinFourierDist n
        (twistedQuadDist (gaiottoMatrix x y' z t) α) h) = _ from funext (h1 s)) ▸
      prop_diffOpOnFourier_gaiotto_holoPartial (q s) (hq s) x y z t α r h
  let Ppoly (u : Vec n) : ℂ := ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
    (-(y r - y s) ^ 2 * (q r u * q s u) + (y r - y s) * (μ s * q r u - μ r * q s u))
  have hPpoly_eq : Ppoly = fun u => twistedGaudinActionPoly x y z t μ r (WithLp.ofLp u) := by
    ext u
    have hp (k : Fin n) (c : ℂ) (w) :
        holoPartial k (fun y' => c * quadExpE (gaiottoMatrix x y' z t) u) w =
          c * q k u * quadExpE (gaiottoMatrix x w z t) u := by
      have hd := ((hasFDerivAt_quadExpE_matrix (gaiottoMatrix x w z t) u).comp w
        ((gaiottoMatrixYCLM x z t).hasFDerivAt.restrictScalars ℝ)).const_mul c
      change holoPartial k (fun y' => c * ((fun M => quadExpE M u) ∘
        gaiottoMatrixYCLM x z t) y') w = _
      rw [holoPartial_apply, TauCeti.wirtingerDeriv_apply, hd.fderiv]
      change (2 : ℂ)⁻¹ * (c * (quadExpE (gaiottoMatrix x w z t) u *
          quadExpEDerivFactor (gaiottoMatrixYCLM x z t (Pi.single k 1)) u) -
        Complex.I * (c * (quadExpE (gaiottoMatrix x w z t) u *
          quadExpEDerivFactor (gaiottoMatrixYCLM x z t (Complex.I • Pi.single k 1)) u))) = _
      simp only [ContinuousLinearMap.map_smul, quadExpEDerivFactor_apply, quadFormBilin_smul,
        map_mul, Complex.conj_I, q]; ring_nf; rw [Complex.I_sq]; ring
    have heval := twistedGaudinOpNoConst_quadExpE x y z t μ r (WithLp.ofLp u)
    rw [show WithLp.toLp 2 (WithLp.ofLp u) = u from rfl, twistedGaudinOpNoConst_apply] at heval
    have hp1 (k) : holoPartial k (fun y' => quadExpE (gaiottoMatrix x y' z t) u) = fun w =>
        q k u * quadExpE (gaiottoMatrix x w z t) u :=
      funext fun w => by simpa [one_mul] using hp k 1 w
    simp_rw [hp1, hp] at heval
    refine mul_right_cancel₀ (norm_pos_iff.mp (by rw [norm_quadExpE]; exact zero_lt_one))
      (Eq.trans ?_ heval)
    dsimp only [Ppoly]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
  have hPpoly_tg : Ppoly.HasTemperateGrowth :=
    HasTemperateGrowth.sum fun s _ => htg_mul (htg_c _)
      ((htg_mul (htg_c _) (htg_mul (hq r) (hq s))).add
        (htg_mul (htg_c _) ((htg_mul (htg_c _) (hq r)).sub (htg_mul (htg_c _) (hq s)))))
  rw [twistedGaudinOpNoConst_apply, ← hPpoly_eq]
  simp_rw [h2, h1, complexBilinFourierDist_apply, polyMulDist_apply]
  rw [show ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        (-(y r - y s) ^ 2 * T (mulS (fun u => q r u * q s u) (complexBilinFourierSchwartz n h)) +
          (y r - y s) * (μ s * T (mulS (q r) (complexBilinFourierSchwartz n h)) -
            μ r * T (mulS (q s) (complexBilinFourierSchwartz n h)))) =
      T (∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ •
        ((-(y r - y s) ^ 2) • mulS (fun u => q r u * q s u) (complexBilinFourierSchwartz n h) +
          (y r - y s) • (μ s • mulS (q r) (complexBilinFourierSchwartz n h) -
            μ r • mulS (q s) (complexBilinFourierSchwartz n h)))) by
    simp only [map_sum, map_smul, map_add, map_sub, smul_eq_mul]]
  congr 1; ext u; rw [sum_apply, mulS_apply hPpoly_tg]; dsimp only [Ppoly]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [smul_apply, add_apply, sub_apply, mulS_apply (htg_mul (hq r) (hq s)),
    mulS_apply (hq r), mulS_apply (hq s), smul_eq_mul]; ring
end PropDiffOpOnFourier

end Papers.arxiv_2212_06932
