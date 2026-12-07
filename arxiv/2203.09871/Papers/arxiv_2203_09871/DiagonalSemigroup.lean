module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.RegularSystem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Semigroups.ExponentialShift

/-!
# Diagonal Semigroups and Rank-One Similarity Conjugations on $\ell^2(\mathbb{N}; \mathbb{C})$

Operator-theoretic building blocks on $X = \ell^2(\mathbb{N}; \mathbb{C})$ used to construct the
1D Neumann heat semigroup, its self-adjoint Laplacian generator, and explicit rank-one stabilizing
feedback and output-injection semigroups in Section 5 of Paunonen and Humaloja (2022)
(`arXiv:2203.09871v2`):

- State space `HeatState1D = lp (fun _ : ℕ ↦ ℂ) 2`, orthonormal basis `heatBasis1D`, and bounded
  diagonal multiplication operators `lpRealWeightCLM`.
- Diagonal contraction $C_0$-semigroup `lpDiagSemigroup m` ($S(t) x_k = e^{-t m_k} x_k$), its
  complex generator `lpDiagGenerator m` ($A_{\mathrm{diag}} x_k = -m_k x_k$), self-adjointness,
  exponential growth bounds, and coordinate resolvent formula.
- Unipotent rank-one similarity isomorphisms `rankOnePerturbEquiv` and similarity-conjugated
  $C_0$-semigroups `conjSemigroup` preserving complex linearity, exponential stability, and
  explicit resolvent formulas.

## Main declarations

- `scalarOne`, `fin1CoordCLM`, `HeatState1D`, `heatBasis1D`, `heatCoordCLM`.
- `lpRealWeightCLM`, `lpDiagOperator`, `lpDiagSemigroup`, `lpDiagGenerator`.
- `lpDiagSemigroup_complexGenerator_eq`, `lpDiagGenerator_adjoint_eq`,
  `lpDiagGenerator_resolvent_apply`.
- `rankOnePerturbEquiv`, `conjSemigroup`, `conjSemigroup_isExponentiallyStable`,
  `conj_lpDiagSemigroup_resolvent_apply`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Section 5 (`lines 763–800`): spectral diagonal realization of the 1D Neumann heat equation
  and rank-one feedback/output-injection stabilization on $\ell^2(\mathbb{N}; \mathbb{C})$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-- Canonical unit scalar control/output vector $1 \in \mathbb{C}^1$. -/
def scalarOne : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))

@[simp] theorem scalarOne_apply : scalarOne 0 = 1 := by unfold scalarOne; rfl

/-- Spectral coordinate state space $X = \ell^2(\mathbb{N}; \mathbb{C})$, unitarily equivalent to
the physical Sobolev/Lebesgue state space `HeatL2Space1D a b = Lp ℂ 2 (volume.restrict (Ioo a b))`
via `heatSpectralEquiv1D` (`FourierCosine1D.lean`) using the orthonormal Neumann cosine eigenbasis
$\{\phi_k\}_{k \in \mathbb{N}}$. -/
abbrev HeatState1D := lp (fun _ : ℕ ↦ ℂ) 2

/-- Canonical orthonormal basis vector $e_k \in \ell^2(\mathbb{N}; \mathbb{C})$ corresponding to
$\phi_k$. -/
def heatBasis1D (k : ℕ) : HeatState1D := lp.single 2 k 1

@[simp] theorem heatBasis1D_apply (k j : ℕ) : heatBasis1D k j = if j = k then 1 else 0 := by
  simp [heatBasis1D, lp.single_apply, Pi.single_apply]

theorem heatBasis1D_ne_zero (k : ℕ) : heatBasis1D k ≠ 0 := by
  intro h; have hk := congrArg (fun x : HeatState1D ↦ x k) h; simp at hk

theorem inner_heatBasis1D_left (k : ℕ) (x : HeatState1D) : ⟪heatBasis1D k, x⟫_ℂ = x k := by
  simp [heatBasis1D, lp.inner_single_left]

theorem inner_heatBasis1D_right (k : ℕ) (x : HeatState1D) : ⟪x, heatBasis1D k⟫_ℂ = star (x k) := by
  simp [heatBasis1D, lp.inner_single_right]

/-- Coordinate projection $x \mapsto x_k = \langle e_k, x\rangle$ on
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
def heatCoordCLM (k : ℕ) : HeatState1D →L[ℂ] ℂ := innerSL ℂ (heatBasis1D k)

@[simp] theorem heatCoordCLM_apply (k : ℕ) (x : HeatState1D) : heatCoordCLM k x = x k := by
  simp [heatCoordCLM, inner_heatBasis1D_left]

/-- Scalar coordinate projection $y \mapsto y_0 = \langle 1, y\rangle$ on $\mathbb{C}^1$. -/
def fin1CoordCLM : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := innerSL ℂ scalarOne

@[simp] theorem fin1CoordCLM_apply (y : EuclideanSpace ℂ (Fin 1)) : fin1CoordCLM y = y 0 := by
  simp [fin1CoordCLM, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero]

theorem summable_single_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (v : α) :
    Summable fun k : ℕ ↦ if k = 0 then v else 0 :=
  summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk]

theorem mul_weight_memℓp {w : ℕ → ℝ} {W : ℝ} (hW : ∀ k : ℕ, |w k| ≤ W)
    {f : ℕ → ℂ} (hf : Memℓp f 2) : Memℓp (fun k : ℕ ↦ (w k : ℂ) * f k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hf ⊢
  have hW0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (hf.mul_left (W ^ (2 : ℕ)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hW k) 2) (sq_nonneg _)

theorem heatState1D_norm_sq_eq (z : HeatState1D) : ‖z‖ ^ 2 = ∑' k : ℕ, ‖z k‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) z, lp.inner_eq_tsum]
  change Complex.reCLM (∑' i : ℕ, ⟪z i, z i⟫_ℂ) = ∑' k : ℕ, ‖z k‖ ^ 2
  rw [Complex.reCLM.map_tsum (lp.summable_inner z z)]
  exact tsum_congr fun k ↦ by
    simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem heatState1D_summable_norm_sq (z : HeatState1D) : Summable fun k : ℕ ↦ ‖z k‖ ^ 2 := by
  simpa only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
    Complex.reCLM.summable (lp.summable_inner z z)

theorem norm_lp_real_weight_le {w : ℕ → ℝ} (hw : ∀ k : ℕ, |w k| ≤ 1)
    (x y : HeatState1D) (hy : ∀ k : ℕ, y k = (w k : ℂ) * x k) : ‖y‖ ≤ ‖x‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [heatState1D_norm_sq_eq, heatState1D_norm_sq_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (heatState1D_summable_norm_sq y)
      (heatState1D_summable_norm_sq x)
    rw [hy k, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hw2 : |w k| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w k), hw k]
    nlinarith [sq_nonneg ‖x k‖]
  nlinarith [norm_nonneg y, norm_nonneg x]

/-- Bounded diagonal multiplication operator $x_k \mapsto w_k x_k$ for $|w_k| \le 1$. -/
def lpRealWeightCLM (w : ℕ → ℝ) (hw : ∀ k : ℕ, |w k| ≤ 1) : HeatState1D →L[ℂ] HeatState1D :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ (w k : ℂ) * x k, mul_weight_memℓp hw x.2⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun k ↦ by
        change (w k : ℂ) * (x + y) k = (w k : ℂ) * x k + (w k : ℂ) * y k
        rw [lp.coeFn_add, Pi.add_apply, mul_add])
      map_smul' := fun c x ↦ Subtype.ext (funext fun k ↦ by
        change (w k : ℂ) * (c • x) k = (RingHom.id ℂ c) * ((w k : ℂ) * x k)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
    1 (fun x ↦ by rw [one_mul]; exact norm_lp_real_weight_le hw x _ (fun _ ↦ rfl))

@[simp] theorem lpRealWeightCLM_apply (w : ℕ → ℝ) (hw : ∀ k : ℕ, |w k| ≤ 1)
    (x : HeatState1D) (k : ℕ) : lpRealWeightCLM w hw x k = (w k : ℂ) * x k := by
  simp [lpRealWeightCLM]

theorem lpRealWeightCLM_norm_le (w : ℕ → ℝ) (hw : ∀ k : ℕ, |w k| ≤ 1) :
    ‖lpRealWeightCLM w hw‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun x ↦ by rw [one_mul]; exact norm_lp_real_weight_le hw x _ (fun _ ↦ rfl))

/-- Diagonal complex-linear contraction operator $x_k \mapsto e^{-t m_k} x_k$ on
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
def lpDiagOperator (m : ℕ → ℝ≥0) (t : ℝ≥0) : HeatState1D →L[ℂ] HeatState1D :=
  lpRealWeightCLM (fun k ↦ Real.exp (-((t : ℝ) * m k))) (fun k ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

@[simp] theorem lpDiagOperator_apply (m : ℕ → ℝ≥0) (t : ℝ≥0) (x : HeatState1D) (k : ℕ) :
    lpDiagOperator m t x k = (Real.exp (-((t : ℝ) * m k)) : ℂ) * x k :=
  lpRealWeightCLM_apply _ _ x k

theorem lpDiagOperator_norm_le (m : ℕ → ℝ≥0) (t : ℝ≥0) : ‖lpDiagOperator m t‖ ≤ 1 :=
  lpRealWeightCLM_norm_le _ _

theorem lpDiagOperator_continuousAt_zero (m : ℕ → ℝ≥0) (x : HeatState1D) :
    ContinuousAt (fun t : ℝ≥0 ↦ (lpDiagOperator m t).restrictScalars ℝ x) 0 := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hsum := heatState1D_summable_norm_sq x
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖x (k + N)‖ ^ 2) atTop (nhds 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, ‖x (k + N)‖ ^ 2) =
        fun N : ℕ ↦ (∑' k : ℕ, ‖x k‖ ^ 2) - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 := by
      ext N; linarith [hsum.sum_add_tsum_nat_add N]
    have hlim0 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖x k‖ ^ 2) - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2)
        atTop (nhds ((∑' k : ℕ, ‖x k‖ ^ 2) - ∑' k : ℕ, ‖x k‖ ^ 2)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim0; rwa [heq]
  obtain ⟨N, hN⟩ :=
    Eventually.exists (Metric.tendsto_nhds.mp htail_lim ((ε / 2) ^ 2) (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hN
  have hfin_cont : ContinuousAt (fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range N,
      ‖((Real.exp (-((t : ℝ) * (m k : ℝ))) : ℂ) - 1) * x k‖ ^ 2) 0 := by fun_prop
  filter_upwards [Metric.tendsto_nhds.mp hfin_cont ((ε / 2) ^ 2) (by positivity)] with t ht
  simp only [NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.dist_eq, sub_zero] at ht
  have ht' := (le_abs_self _).trans_lt ht
  have hzero : (lpDiagOperator m 0).restrictScalars ℝ x = x := by ext k; simp
  rw [dist_eq_norm, hzero]
  let d : HeatState1D := (lpDiagOperator m t).restrictScalars ℝ x - x
  have hsum_d := heatState1D_summable_norm_sq d
  have hd_coord (k : ℕ) :
      ‖d k‖ ^ 2 = ‖((Real.exp (-((t : ℝ) * (m k : ℝ))) : ℂ) - 1) * x k‖ ^ 2 := by
    simp only [d, lp.coeFn_sub, Pi.sub_apply, ContinuousLinearMap.coe_restrictScalars',
      lpDiagOperator_apply]; ring_nf
  have htail_d : (∑' k : ℕ, ‖d (k + N)‖ ^ 2) ≤ ∑' k : ℕ, ‖x (k + N)‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsum_d)
      ((summable_nat_add_iff N).mpr hsum)
    rw [hd_coord, norm_mul, mul_pow]
    have h1 : ‖(Real.exp (-((t : ℝ) * (m (k + N) : ℝ))) : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hexp_pos := Real.exp_pos (-((t : ℝ) * (m (k + N) : ℝ)))
      have hexp_le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
        0 ≤ (t : ℝ) * (m (k + N) : ℝ)))
      constructor <;> linarith
    have h1sq : ‖(Real.exp (-((t : ℝ) * (m (k + N) : ℝ))) : ℂ) - 1‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((Real.exp (-((t : ℝ) * (m (k + N) : ℝ))) : ℂ) - 1)]
    nlinarith [sq_nonneg ‖x (k + N)‖]
  have hquarter : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have hsq_lt : ‖d‖ ^ 2 < ε ^ 2 := by
    rw [heatState1D_norm_sq_eq, ← hsum_d.sum_add_tsum_nat_add N,
      Finset.sum_congr rfl fun k _ ↦ hd_coord k]; linarith
  nlinarith [norm_nonneg d]

/-- Strongly continuous diagonal multiplication semigroup $S(t) x_k = e^{-t m_k} x_k$ on
$\ell^2(\mathbb{N}; \mathbb{C})$ for any nonnegative sequence
$m : \mathbb{N} \to \mathbb{R}_{\ge 0}$. -/
@[expose] def lpDiagSemigroup (m : ℕ → ℝ≥0) :
    TauCeti.Semigroups.StronglyContinuousSemigroup HeatState1D where
  toFun t := (lpDiagOperator m t).restrictScalars ℝ
  map_zero' := by ext x k; simp
  map_add' s t := by
    ext x k
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      lpDiagOperator_apply, NNReal.coe_add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  continuousAt_zero' := lpDiagOperator_continuousAt_zero m

theorem lpDiagSemigroup_isComplexLinear (m : ℕ → ℝ≥0) : (lpDiagSemigroup m).IsComplexLinear :=
  (lpDiagSemigroup m).isComplexLinear_iff.mpr fun t z x ↦ (lpDiagOperator m t).map_smul z x

@[simp] theorem lpDiagSemigroup_apply (m : ℕ → ℝ≥0) (t : ℝ≥0) (x : HeatState1D) (k : ℕ) :
    lpDiagSemigroup m t x k = (Real.exp (-((t : ℝ) * m k)) : ℂ) * x k :=
  lpDiagOperator_apply m t x k

theorem lpDiagSemigroup_hasGrowthBound_zero (m : ℕ → ℝ≥0) :
    (lpDiagSemigroup m).HasGrowthBound 0 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, zero_mul, Real.exp_zero,
    mul_one]
  change ‖(lpDiagOperator m t.toNNReal).restrictScalars ℝ‖ ≤ 1
  rw [ContinuousLinearMap.norm_restrictScalars]; exact lpDiagOperator_norm_le m t.toNNReal

theorem lpDiagSemigroup_hasGrowthBound_of_le (m : ℕ → ℝ≥0) {c : ℝ} (hc : ∀ k, c ≤ (m k : ℝ)) :
    (lpDiagSemigroup m).HasGrowthBound (-c) 1 := by
  let m' : ℕ → ℝ≥0 := fun k ↦ ⟨(m k : ℝ) - c, sub_nonneg.mpr (hc k)⟩
  have heq : lpDiagSemigroup m = (lpDiagSemigroup m').expShift c := by
    ext t x k
    simp only [lpDiagSemigroup_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply_apply,
      lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, m']
    calc (Real.exp (-((t : ℝ) * (m k : ℝ))) : ℂ) * x k
        = (Real.exp (-(c * (t : ℝ))) * Real.exp (-((t : ℝ) * ((m k : ℝ) - c))) : ℂ) * x k := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
      _ = (Real.exp (-(c * (t : ℝ))) : ℂ) * (lpDiagSemigroup m' t x k) := mul_assoc _ _ _
  rw [heq]; simpa using (lpDiagSemigroup_hasGrowthBound_zero m').expShift (lambda := c)

/-- Diagonal generator $A_{\mathrm{diag}} x_k = -m_k x_k$ on domain
$D(A_{\mathrm{diag}}) = \{x \in \ell^2(\mathbb{N}; \mathbb{C}) \mid (m_k x_k) \in \ell^2\}$. -/
@[expose] def lpDiagGenerator (m : ℕ → ℝ≥0) : HeatState1D →ₗ.[ℂ] HeatState1D where
  domain :=
    { carrier := {x : HeatState1D | Memℓp (fun k ↦ -(m k : ℂ) * x k) 2}
      zero_mem' := by
        change Memℓp (fun k ↦ -(m k : ℂ) * (0 : HeatState1D) k) 2
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]; simp
      add_mem' := fun {x y} hx hy ↦ by
        change Memℓp (fun k ↦ -(m k : ℂ) * (x + y) k) 2
        have h : (fun k ↦ -(m k : ℂ) * (x + y) k) =
            (fun k ↦ -(m k : ℂ) * x k) + (fun k ↦ -(m k : ℂ) * y k) :=
          funext fun k ↦ by rw [lp.coeFn_add, Pi.add_apply]; simp [mul_add]
        exact h ▸ Memℓp.add hx hy
      smul_mem' := fun c {x} hx ↦ by
        change Memℓp (fun k ↦ -(m k : ℂ) * (c • x) k) 2
        have h : (fun k ↦ -(m k : ℂ) * (c • x) k) = c • (fun k ↦ -(m k : ℂ) * x k) :=
          funext fun k ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
        exact h ▸ Memℓp.const_smul hx c }
  toFun :=
    { toFun := fun x ↦ ⟨fun k ↦ -(m k : ℂ) * (x : HeatState1D) k, x.property⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun k ↦ by
        change -(m k : ℂ) * (x + y : HeatState1D) k =
          -(m k : ℂ) * (x : HeatState1D) k + -(m k : ℂ) * (y : HeatState1D) k
        rw [lp.coeFn_add, Pi.add_apply]; simp [mul_add])
      map_smul' := fun c x ↦ Subtype.ext (funext fun k ↦ by
        change -(m k : ℂ) * (c • (x : HeatState1D)) k =
          (RingHom.id ℂ c) * (-(m k : ℂ) * (x : HeatState1D) k)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }

@[simp] theorem mem_lpDiagGenerator_domain_iff (m : ℕ → ℝ≥0) (x : HeatState1D) :
    x ∈ (lpDiagGenerator m).domain ↔ Memℓp (fun k ↦ -(m k : ℂ) * x k) 2 := Iff.rfl

@[simp] theorem lpDiagGenerator_apply (m : ℕ → ℝ≥0) (x : (lpDiagGenerator m).domain) (k : ℕ) :
    lpDiagGenerator m x k = -(m k : ℂ) * (x : HeatState1D) k := by
  unfold lpDiagGenerator; rfl

theorem heatBasis1D_mem_lpDiagGenerator_domain (m : ℕ → ℝ≥0) (k : ℕ) :
    heatBasis1D k ∈ (lpDiagGenerator m).domain := by
  rw [mem_lpDiagGenerator_domain_iff]
  have h : (fun j ↦ -(m j : ℂ) * heatBasis1D k j) =
      ⇑(lp.single 2 k (-(m k : ℂ))) :=
    funext fun j ↦ by
      simp only [heatBasis1D_apply, lp.single_apply, Pi.single_apply]
      split_ifs with h <;> simp [h]
  exact h ▸ lp.memℓp _

@[simp] theorem lpDiagGenerator_apply_heatBasis1D (m : ℕ → ℝ≥0) (k : ℕ) :
    lpDiagGenerator m ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain m k⟩ =
      -(m k : ℂ) • heatBasis1D k := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change -(m j : ℂ) * heatBasis1D k j = (-(m k : ℂ) • heatBasis1D k) j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, heatBasis1D_apply]
  split_ifs with h <;> simp [h]

/-- $1 \in \rho(A_{\mathrm{diag}})$ with bounded diagonal resolvent
$x_k \mapsto (1 + m_k)^{-1} x_k$. -/
theorem one_mem_resolventSet_lpDiagGenerator (m : ℕ → ℝ≥0) :
    (1 : ℂ) ∈ LinearPMap.resolventSet (lpDiagGenerator m) := by
  let R1 := lpRealWeightCLM (fun k ↦ (1 + (m k : ℝ))⁻¹) (fun k ↦ by
    have hm : (0 : ℝ) ≤ m k := (m k).2
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith))
  have hne (k : ℕ) : (1 : ℂ) + m k ≠ 0 := by
    have hm : (0 : ℝ) ≤ m k := (m k).2
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hmem (x : HeatState1D) : R1 x ∈ (lpDiagGenerator m).domain := by
    rw [mem_lpDiagGenerator_domain_iff]
    have h : (fun k ↦ -(m k : ℂ) * R1 x k) = ⇑(-(x - R1 x)) := funext fun k ↦ by
      simp only [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_sub, Pi.sub_apply, R1,
        lpRealWeightCLM_apply, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
      field_simp [hne k]; ring
    exact h ▸ lp.memℓp _
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R1) ⟨hmem, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    (ext k; simp only [lp.coeFn_sub, Pi.sub_apply, one_smul, lpDiagGenerator_apply, R1,
      lpRealWeightCLM_apply, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one];
     field_simp [hne k]; ring)

/-- The complex generator of `lpDiagSemigroup m` equals `lpDiagGenerator m`. -/
theorem lpDiagSemigroup_complexGenerator_eq (m : ℕ → ℝ≥0) :
    (lpDiagSemigroup m).complexGenerator (lpDiagSemigroup_isComplexLinear m) =
      lpDiagGenerator m := by
  let S := lpDiagSemigroup m
  let hS := lpDiagSemigroup_isComplexLinear m
  let A := S.complexGenerator hS
  have hle : A ≤ lpDiagGenerator m := by
    have hcoord (x : A.domain) (k : ℕ) : A x k = -(m k : ℂ) * (x : HeatState1D) k := by
      have hxDom : (x : HeatState1D) ∈ S.complexDomain hS := by
        rw [← S.complexGenerator_domain hS]; exact x.property
      have hxS : (x : HeatState1D) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp hxDom
      have hxG : (x : HeatState1D) ∈ S.generator.domain := by
        rw [S.generator_domain]; exact hxS
      have heval := ((heatCoordCLM k).continuous.tendsto _).comp
        (S.generator_tendsto ⟨(x : HeatState1D), hxS⟩)
      have hslope : Tendsto (fun t : ℝ ↦ (1 / t) • ((heatCoordCLM k)
          (S.realOperator t (x : HeatState1D) - (x : HeatState1D))))
          (nhdsWithin 0 (Ioi 0)) (nhds (-(m k : ℂ) * (x : HeatState1D) k)) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(t * (m k : ℝ))) (-(m k : ℝ)) 0 := by
          simpa [Pi.neg_def] using ((hasDerivAt_id (0 : ℝ)).mul_const (m k : ℝ)).neg
        have h1_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * (m k : ℝ)))) (-(m k : ℝ)) 0 := by
          convert h1.exp using 1; simp
        have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
        have hslopeR : Tendsto (fun t : ℝ ↦ (1 / t) * (Real.exp (-(t * (m k : ℝ))) - 1))
            (nhdsWithin 0 (Ioi 0)) (nhds (-(m k : ℝ))) := by
          refine ((hasDerivAt_iff_tendsto_slope.mp h1_exp).mono_left
            (nhdsWithin_mono 0 hsub)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope_def_field]; ring
        have hlimC : Tendsto
            ((fun r : ℝ ↦ (r : ℂ)) ∘
              fun t : ℝ ↦ (1 / t) * (Real.exp (-(t * (m k : ℝ))) - 1))
            (nhdsWithin 0 (Ioi 0)) (nhds (-(m k : ℂ))) := by
          simpa [Complex.ofReal_neg] using
            (Complex.continuous_ofReal.tendsto (-(m k : ℝ))).comp hslopeR
        refine (hlimC.mul_const ((x : HeatState1D) k)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          real_smul, heatCoordCLM_apply, map_sub,
          TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, S,
          lpDiagSemigroup_apply, Real.coe_toNNReal t ht.le]
        ring
      have hAx : A x = S.generator ⟨(x : HeatState1D), hxG⟩ := S.complexGenerator_apply hS x
      have heval' : Tendsto (fun t : ℝ ↦ (1 / t) • ((heatCoordCLM k)
          (S.realOperator t (x : HeatState1D) - (x : HeatState1D))))
          (nhdsWithin 0 (Ioi 0)) (nhds (A x k)) := by
        rw [hAx]
        have hlim_eq : ((heatCoordCLM k)
            (S.generator ⟨(⟨(x : HeatState1D), hxS⟩ : S.domain),
              S.generator_domain.symm ▸ hxS⟩)) =
            (S.generator ⟨(x : HeatState1D), hxG⟩ : HeatState1D) k := by
          have hsub_eq : (⟨(⟨(x : HeatState1D), hxS⟩ : S.domain),
              S.generator_domain.symm ▸ hxS⟩ : S.generator.domain) =
              ⟨(x : HeatState1D), hxG⟩ := Subtype.ext rfl
          rw [heatCoordCLM_apply, hsub_eq]
        rw [← hlim_eq]
        refine Tendsto.congr
          (f₁ := (heatCoordCLM k) ∘
            fun t : ℝ ↦ (1 / t) • (S.realOperator t (x : HeatState1D) - (x : HeatState1D)))
          (fun t ↦ ?_) heval
        dsimp only [Function.comp_apply]
        exact ((heatCoordCLM k).restrictScalars ℝ).map_smul (1 / t) _
      exact tendsto_nhds_unique heval' hslope
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [mem_lpDiagGenerator_domain_iff]
      have heq : (fun k ↦ -(m k : ℂ) * x k) = ⇑(A ⟨x, hx⟩) :=
        funext fun k ↦ (hcoord ⟨x, hx⟩ k).symm
      exact heq ▸ lp.memℓp _
    · ext k; rw [hcoord x k, lpDiagGenerator_apply, hxy]
  exact LinearPMap.eq_of_le_of_mem_resolventSet hle
    (S.mem_resolventSet_complexGenerator hS (lpDiagSemigroup_hasGrowthBound_zero m) zero_lt_one)
    (one_mem_resolventSet_lpDiagGenerator m)

/-- `lpDiagGenerator m` is self-adjoint: `(lpDiagGenerator m)† = lpDiagGenerator m`. -/
theorem lpDiagGenerator_adjoint_eq (m : ℕ → ℝ≥0) :
    (lpDiagGenerator m).adjoint = lpDiagGenerator m := by
  have hdense : Dense ((lpDiagGenerator m).domain : Set HeatState1D) := by
    rw [← lpDiagSemigroup_complexGenerator_eq m,
      (lpDiagSemigroup m).complexGenerator_domain (lpDiagSemigroup_isComplexLinear m)]
    exact (lpDiagSemigroup m).dense_complexDomain (lpDiagSemigroup_isComplexLinear m)
  have hle : lpDiagGenerator m ≤ (lpDiagGenerator m).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hdense fun x y ↦ by
      simp only [lp.inner_eq_tsum, lpDiagGenerator_apply, RCLike.inner_apply, map_mul, map_neg,
        Complex.conj_ofReal]
      exact tsum_congr fun k ↦ by ring
  have hcoord (y : (lpDiagGenerator m).adjoint.domain) (k : ℕ) :
      (lpDiagGenerator m).adjoint y k = -(m k : ℂ) * (y : HeatState1D) k := by
    have h := LinearPMap.adjoint_isFormalAdjoint hdense y
      ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain m k⟩
    rw [inner_heatBasis1D_right, lpDiagGenerator_apply_heatBasis1D, inner_smul_right,
      inner_heatBasis1D_right] at h
    have hs := congrArg (starRingEnd ℂ) h
    simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj] at hs
    exact hs
  have hle' : (lpDiagGenerator m).adjoint ≤ lpDiagGenerator m := by
    refine ⟨fun y hy ↦ ?_, fun y z hyz ↦ ?_⟩
    · rw [mem_lpDiagGenerator_domain_iff]
      have heq : (fun k ↦ -(m k : ℂ) * y k) = ⇑((lpDiagGenerator m).adjoint ⟨y, hy⟩) :=
        funext fun k ↦ (hcoord ⟨y, hy⟩ k).symm
      exact heq ▸ lp.memℓp _
    · ext k; rw [hcoord y k, lpDiagGenerator_apply, hyz]
  exact le_antisymm hle' hle

/-- Coordinate formula for the resolvent of `lpDiagGenerator m` at any
`lambda ∈ ρ(lpDiagGenerator m)`. -/
theorem lpDiagGenerator_resolvent_apply (m : ℕ → ℝ≥0) {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet (lpDiagGenerator m))
    (x : HeatState1D) (k : ℕ) :
    LinearPMap.resolvent (lpDiagGenerator m) lambda x k = (lambda + (m k : ℂ))⁻¹ * x k := by
  have hne : lambda + (m k : ℂ) ≠ 0 := by
    intro h0
    have heig : lpDiagGenerator m ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain m k⟩ =
        lambda • heatBasis1D k := by
      rw [lpDiagGenerator_apply_heatBasis1D]; congr 1; linear_combination -h0
    exact heatBasis1D_ne_zero k (congrArg Subtype.val
      (LinearPMap.eq_zero_of_apply_eq_smul hlambda _ heig))
  have hsub := congrArg (fun z : HeatState1D ↦ z k)
    (LinearPMap.smul_sub_apply_resolvent hlambda x)
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpDiagGenerator_apply] at hsub
  have hmul : (lambda + (m k : ℂ)) * LinearPMap.resolvent (lpDiagGenerator m) lambda x k = x k := by
    linear_combination hsub
  rw [← hmul, inv_mul_cancel_left₀ hne]

theorem linearPMap_apply_eq {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {A B : X →ₗ.[ℂ] Y} (h : A = B) (x : A.domain) (y : B.domain)
    (hxy : (x : X) = (y : X)) : A x = B y := by
  subst h; congr 1; exact Subtype.ext hxy

/-- Rank-one unipotent similarity isomorphism $x \mapsto x + \langle u, x\rangle v$ on
$\ell^2(\mathbb{N}; \mathbb{C})$ whenever $\langle u, v\rangle = 0$. -/
def rankOnePerturbEquiv (u v : HeatState1D) (huv : ⟪u, v⟫_ℂ = 0) :
    HeatState1D ≃L[ℂ] HeatState1D where
  toLinearEquiv :=
    { toFun := fun x ↦ x + ⟪u, x⟫_ℂ • v
      invFun := fun y ↦ y - ⟪u, y⟫_ℂ • v
      left_inv := fun x ↦ by
        simp only [inner_add_right, inner_smul_right, huv, mul_zero, add_zero, add_sub_cancel_right]
      right_inv := fun y ↦ by
        simp only [inner_sub_right, inner_smul_right, huv, mul_zero, sub_zero, sub_add_cancel]
      map_add' := fun x y ↦ by rw [inner_add_right, add_smul]; abel
      map_smul' := fun c x ↦ by simp [inner_smul_right, smul_add, smul_smul] }
  continuous_toFun := continuous_id.add ((innerSL ℂ u).continuous.smul continuous_const)
  continuous_invFun := continuous_id.sub ((innerSL ℂ u).continuous.smul continuous_const)

@[simp] theorem rankOnePerturbEquiv_apply (u v : HeatState1D) (huv : ⟪u, v⟫_ℂ = 0)
    (x : HeatState1D) :
    rankOnePerturbEquiv u v huv x = x + ⟪u, x⟫_ℂ • v := by unfold rankOnePerturbEquiv; rfl

@[simp] theorem rankOnePerturbEquiv_symm_apply (u v : HeatState1D) (huv : ⟪u, v⟫_ℂ = 0)
    (y : HeatState1D) :
    (rankOnePerturbEquiv u v huv).symm y = y - ⟪u, y⟫_ℂ • v := by unfold rankOnePerturbEquiv; rfl

section ConjSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Similarity-conjugated strongly continuous semigroup $t \mapsto e S(t) e^{-1}$. -/
def conjSemigroup (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (e : X ≃L[ℂ] X) :
    TauCeti.Semigroups.StronglyContinuousSemigroup X where
  toFun t := ((e.toContinuousLinearMap.restrictScalars ℝ).comp (S t)).comp
    (e.symm.toContinuousLinearMap.restrictScalars ℝ)
  map_zero' := by ext x; simp [S.map_zero]
  map_add' s t := by ext x; simp [S.map_add]
  continuousAt_zero' x := by
    change ContinuousAt (fun t : ℝ≥0 ↦ e (S t (e.symm x))) 0
    exact (e.continuous.tendsto (S 0 (e.symm x))).comp (S.continuousAt_zero (e.symm x))

@[simp] theorem conjSemigroup_apply
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (e : X ≃L[ℂ] X) (t : ℝ≥0) (x : X) :
    conjSemigroup S e t x = e (S t (e.symm x)) := by unfold conjSemigroup; rfl

theorem conjSemigroup_realOperator
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (e : X ≃L[ℂ] X) (t : ℝ) (x : X) :
    (conjSemigroup S e).realOperator t x = e (S.realOperator t (e.symm x)) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]; rfl

theorem conjSemigroup_isComplexLinear
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (e : X ≃L[ℂ] X) :
    (conjSemigroup S e).IsComplexLinear :=
  (conjSemigroup S e).isComplexLinear_iff.mpr fun t z x ↦ by
    have hsmul := hS.map_smul t z (e.symm x)
    exact (congrArg (fun w ↦ e (S t w)) (e.symm.map_smul z x)).trans
      ((congrArg e hsmul).trans (e.map_smul z (S t (e.symm x))))

theorem conjSemigroup_isExponentiallyStable
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hstab : IsExponentiallyStable S) (e : X ≃L[ℂ] X) :
    IsExponentiallyStable (conjSemigroup S e) := by
  obtain ⟨M, ω, _, hω, hb⟩ := hstab
  let eR : X →L[ℝ] X := e.toContinuousLinearMap.restrictScalars ℝ
  let eiR : X →L[ℝ] X := e.symm.toContinuousLinearMap.restrictScalars ℝ
  let M' : ℝ := max 1 (‖eR‖ * ‖eiR‖ * M)
  refine ⟨M', ω, le_max_left 1 _, hω,
    TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_left 1 _)
      fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  rw [conjSemigroup_realOperator]
  calc ‖e (S.realOperator t (e.symm x))‖ ≤ ‖eR‖ * ‖S.realOperator t (e.symm x)‖ := eR.le_opNorm _
    _ ≤ ‖eR‖ * (‖S.realOperator t‖ * ‖e.symm x‖) := by gcongr; exact (S.realOperator t).le_opNorm _
    _ ≤ ‖eR‖ * ((M * Real.exp (ω * t)) * (‖eiR‖ * ‖x‖)) := by
        gcongr
        · exact hb.bound t ht
        · exact eiR.le_opNorm x
    _ = (‖eR‖ * ‖eiR‖ * M) * Real.exp (ω * t) * ‖x‖ := by ring
    _ ≤ M' * Real.exp (ω * t) * ‖x‖ := by gcongr; exact le_max_right _ _

theorem conjSemigroup_mem_complexGenerator_domain_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (e : X ≃L[ℂ] X) (x : X) :
    x ∈ ((conjSemigroup S e).complexGenerator (conjSemigroup_isComplexLinear hS e)).domain ↔
      e.symm x ∈ (S.complexGenerator hS).domain := by
  rw [(conjSemigroup S e).complexGenerator_domain,
    (conjSemigroup S e).mem_complexDomain_iff,
    S.complexGenerator_domain, S.mem_complexDomain_iff,
    (conjSemigroup S e).mem_domain_iff_tendsto x,
    S.mem_domain_iff_tendsto (e.symm x)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ((e.symm.continuous.tendsto y).comp hy).congr fun t ↦ ?_⟩
    dsimp only [Function.comp_apply]
    have hsmul_t :
        e.symm ((1 / t) • (e (S.realOperator t (e.symm x)) - x)) =
          (1 / t) • e.symm (e (S.realOperator t (e.symm x)) - x) :=
      (e.symm.toContinuousLinearMap.restrictScalars ℝ).map_smul (1 / t) _
    rw [conjSemigroup_realOperator, hsmul_t, map_sub, e.symm_apply_apply]
  · rintro ⟨w, hw⟩
    refine ⟨e w, ((e.continuous.tendsto w).comp hw).congr fun t ↦ ?_⟩
    dsimp only [Function.comp_apply]
    have hsmul_t :
        e ((1 / t) • (S.realOperator t (e.symm x) - e.symm x)) =
          (1 / t) • e (S.realOperator t (e.symm x) - e.symm x) :=
      (e.toContinuousLinearMap.restrictScalars ℝ).map_smul (1 / t) _
    rw [conjSemigroup_realOperator, hsmul_t, map_sub, e.apply_symm_apply]

theorem conjSemigroup_complexGenerator_apply
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (e : X ≃L[ℂ] X)
    (x : ((conjSemigroup S e).complexGenerator (conjSemigroup_isComplexLinear hS e)).domain) :
    ((conjSemigroup S e).complexGenerator (conjSemigroup_isComplexLinear hS e)) x =
      e ((S.complexGenerator hS)
        ⟨e.symm (x : X),
          (conjSemigroup_mem_complexGenerator_domain_iff hS e (x : X)).mp x.property⟩) := by
  let hS_conj := conjSemigroup_isComplexLinear hS e
  have hxDom : (x : X) ∈ (conjSemigroup S e).complexDomain hS_conj := by
    rw [← (conjSemigroup S e).complexGenerator_domain hS_conj]; exact x.property
  have hxR : (x : X) ∈ (conjSemigroup S e).domain :=
    ((conjSemigroup S e).mem_complexDomain_iff hS_conj _).mp hxDom
  have hsymmDom : e.symm (x : X) ∈ (S.complexGenerator hS).domain :=
    (conjSemigroup_mem_complexGenerator_domain_iff hS e (x : X)).mp x.property
  have hsymmCDom : e.symm (x : X) ∈ S.complexDomain hS := by
    rw [← S.complexGenerator_domain hS]; exact hsymmDom
  have hsymmR : e.symm (x : X) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp hsymmCDom
  have h1 := (e.symm.continuous.tendsto _).comp ((conjSemigroup S e).generator_tendsto ⟨x, hxR⟩)
  have h2 : Tendsto
      (fun t : ℝ ↦ (1 / t) • (S.realOperator t (e.symm (x : X)) - e.symm (x : X)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (e.symm (((conjSemigroup S e).complexGenerator hS_conj) x))) := by
    rw [(conjSemigroup S e).complexGenerator_apply hS_conj x]
    refine h1.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    have hsmul_t :
        e.symm ((1 / t) • (e (S.realOperator t (e.symm (x : X))) - (x : X))) =
          (1 / t) • e.symm (e (S.realOperator t (e.symm (x : X))) - (x : X)) :=
      (e.symm.toContinuousLinearMap.restrictScalars ℝ).map_smul (1 / t) _
    rw [conjSemigroup_realOperator, hsmul_t, map_sub, e.symm_apply_apply]
  have heq := S.generator_eq_of_tendsto hsymmR h2
  rw [S.complexGenerator_apply hS ⟨e.symm (x : X), hsymmDom⟩]
  exact ((congrArg e heq).trans (e.apply_symm_apply _)).symm

end ConjSemigroup

theorem conj_lpDiagSemigroup_resolvent_den_ne_zero (m : ℕ → ℝ≥0)
    (e : HeatState1D ≃L[ℂ] HeatState1D) {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet
      ((conjSemigroup (lpDiagSemigroup m) e).complexGenerator
        (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear m) e)))
    (k : ℕ) : lambda + (m k : ℂ) ≠ 0 := by
  intro h0
  let v : HeatState1D := e (heatBasis1D k)
  have hv_dom : v ∈ ((conjSemigroup (lpDiagSemigroup m) e).complexGenerator
      (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear m) e)).domain := by
    rw [conjSemigroup_mem_complexGenerator_domain_iff (lpDiagSemigroup_isComplexLinear m),
      e.symm_apply_apply, lpDiagSemigroup_complexGenerator_eq]
    exact heatBasis1D_mem_lpDiagGenerator_domain m k
  have heig : ((conjSemigroup (lpDiagSemigroup m) e).complexGenerator
      (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear m) e)) ⟨v, hv_dom⟩ =
      lambda • v := by
    rw [conjSemigroup_complexGenerator_apply (lpDiagSemigroup_isComplexLinear m),
      linearPMap_apply_eq (lpDiagSemigroup_complexGenerator_eq m) _
        ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain m k⟩ (e.symm_apply_apply _),
      lpDiagGenerator_apply_heatBasis1D, e.map_smul]
    congr 1; linear_combination -h0
  have hv_zero := LinearPMap.eq_zero_of_apply_eq_smul hlambda ⟨v, hv_dom⟩ heig
  have hv_eq : e (heatBasis1D k) = 0 := congrArg Subtype.val hv_zero
  exact heatBasis1D_ne_zero k (by simpa using congrArg e.symm hv_eq)

theorem conj_lpDiagSemigroup_resolvent_apply (m : ℕ → ℝ≥0)
    (e : HeatState1D ≃L[ℂ] HeatState1D) {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet
      ((conjSemigroup (lpDiagSemigroup m) e).complexGenerator
        (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear m) e)))
    (x : HeatState1D) (k : ℕ) :
    e.symm (LinearPMap.resolvent
      ((conjSemigroup (lpDiagSemigroup m) e).complexGenerator
        (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear m) e)) lambda x) k =
      (lambda + (m k : ℂ))⁻¹ * e.symm x k := by
  let S_sim := conjSemigroup (lpDiagSemigroup m) e
  let hS_sim := conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear m) e
  let y := LinearPMap.resolvent (S_sim.complexGenerator hS_sim) lambda x
  have hy_dom := LinearPMap.resolvent_mem_domain hlambda x
  have hsub := LinearPMap.smul_sub_apply_resolvent hlambda x
  rw [conjSemigroup_complexGenerator_apply (lpDiagSemigroup_isComplexLinear m),
    linearPMap_apply_eq (lpDiagSemigroup_complexGenerator_eq m) _
      ⟨e.symm y, by
        rw [← lpDiagSemigroup_complexGenerator_eq m]
        exact (conjSemigroup_mem_complexGenerator_domain_iff
          (lpDiagSemigroup_isComplexLinear m) e y).mp hy_dom⟩ rfl] at hsub
  have hsymm := congrArg (fun z : HeatState1D ↦ e.symm z k) hsub
  rw [map_sub, e.symm.map_smul, e.symm_apply_apply] at hsymm
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpDiagGenerator_apply] at hsymm
  have hne := conj_lpDiagSemigroup_resolvent_den_ne_zero m e hlambda k
  have hmul : (lambda + (m k : ℂ)) * e.symm y k = e.symm x k := by linear_combination hsymm
  rw [← hmul, inv_mul_cancel_left₀ hne]

end Papers.arxiv_2203_09871
