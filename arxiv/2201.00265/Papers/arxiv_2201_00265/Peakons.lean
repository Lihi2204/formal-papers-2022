module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2201_00265.Introduction

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 1 (Part II): $N$-Peakons and Conserved Integrals

This module formalizes Section 1.3 (lines 244–277) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v5`), building
on the PDE and Helmholtz Green's function framework in
`Papers.arxiv_2201_00265.Introduction`.

## Main declarations

* `Papers.arxiv_2201_00265.realSign`, `Papers.arxiv_2201_00265.peakonSuperposition`,
  `Papers.arxiv_2201_00265.peakonSuperposition_distributional_momentum`:
  the $N$-peakon superposition $u(x, t) = \sum_{j=1}^N p_j \exp(-|x - q_j|)$ and its
  distributional momentum identity $(1 - D_x^2) u = 2 \sum_{j=1}^N p_j \delta_{q_j}$.
* `Papers.arxiv_2201_00265.peakonHamiltonian`,
  `Papers.arxiv_2201_00265.peakonHamiltonianGradP`,
  `Papers.arxiv_2201_00265.peakonHamiltonianGradQ`,
  `Papers.arxiv_2201_00265.IsPeakonODESol`,
  `Papers.arxiv_2201_00265.peakonTotalMomentum`,
  `Papers.arxiv_2201_00265.peakonProductIntegral`,
  `Papers.arxiv_2201_00265.hasDerivWithinAt_peakonTotalMomentum_eq_zero`,
  `Papers.arxiv_2201_00265.hasDerivWithinAt_peakonProductIntegral_eq_zero`:
  finite-dimensional peakon ODEs and conservation of $H = \sum p_j$ and arbitrary-$N$
  $P = \prod p_j \prod (1 - e^{-|q_k - q_{k+1}|})^{b-1}$.
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2201_00265

/-! ### 1.3 $N$-peakon superposition, Hamiltonian ODE system, and first integrals -/

/-- The real sign function $\mathrm{sign}(x) \in \{-1, 0, 1\}$, used for the internal pairwise
peakon interaction forces. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional formula for `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp, grind =]
theorem realSign_apply (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-- The real sign function vanishes at $0$. -/
theorem realSign_zero : realSign 0 = 0 := by
  rw [realSign_def]
  norm_num

/-- The real sign function equals $1$ on positive arguments. -/
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  rw [realSign_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- The real sign function equals $-1$ on negative arguments. -/
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnot : ¬(0 < x) := not_lt.mpr hx.le
  rw [realSign_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- The real sign function is odd: $\mathrm{sign}(-x) = -\mathrm{sign}(x)$. -/
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx), neg_neg]
  · rw [neg_zero, realSign_zero, neg_zero]
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

/-- The $N$-peakon velocity superposition
$u(x, t) = \sum_{j=1}^N p_j(t) \exp(-|x - q_j(t)|)$. -/
def peakonSuperposition {N : ℕ} (q p : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, p j * Real.exp (-|x - q j|)

/-- Definitional formula for `peakonSuperposition`. -/
theorem peakonSuperposition_def {N : ℕ} (q p : Fin N → ℝ) (x : ℝ) :
    peakonSuperposition q p x = ∑ j : Fin N, p j * Real.exp (-|x - q j|) := by rfl

@[simp, grind =]
theorem peakonSuperposition_apply {N : ℕ} (q p : Fin N → ℝ) (x : ℝ) :
    peakonSuperposition q p x = ∑ j : Fin N, p j * Real.exp (-|x - q j|) := by rfl

private lemma testFunction_lineDerivOp_one_eq_deriv (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    (∂_{(1 : ℝ)} φ) x = deriv (φ : ℝ → ℝ) x := by
  have h1 : (∂_{(1 : ℝ)} φ) x = TestFunction.lineDerivCLM ℝ (1 : ℝ) φ x := rfl
  rw [h1, TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- **Shifted Helmholtz Green's identity**: for any shift $a \in \mathbb{R}$,
$(1 - D_x^2) g(\cdot - a) = \delta_a$ in $\mathcal{D}'(\mathbb{R})$. -/
theorem helmholtzGreen_shift_distributional_ode (a : ℝ) :
    Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - a)) volume ⊤ -
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
          (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - a)) volume ⊤)) =
      Distribution.delta a := by
  ext φ
  let gₐ : ℝ → ℝ := fun x ↦ helmholtzGreen (x - a)
  have hgₐ_cont : Continuous gₐ :=
    continuous_helmholtzGreen.comp (continuous_id.sub continuous_const)
  have hgₐ_loc : LocallyIntegrableOn gₐ (⊤ : Opens ℝ) volume :=
    hgₐ_cont.locallyIntegrable.locallyIntegrableOn _
  let φ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := ∂_{(1 : ℝ)} φ
  let φ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := ∂_{(1 : ℝ)} φ₁
  have hφ₁ : ∀ x : ℝ, deriv (φ : ℝ → ℝ) x = φ₁ x := fun x ↦
    (testFunction_lineDerivOp_one_eq_deriv φ x).symm
  have hφ₂ : ∀ x : ℝ, deriv (φ₁ : ℝ → ℝ) x = φ₂ x := fun x ↦
    (testFunction_lineDerivOp_one_eq_deriv φ₁ x).symm
  have h_of : (Distribution.ofFun (⊤ : Opens ℝ) gₐ volume ⊤) φ =
      ∫ x : ℝ, φ x * gₐ x := by
    rw [Distribution.ofFun_apply hgₐ_loc]
    simp_rw [smul_eq_mul]
  have h_d2 : (∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
        (Distribution.ofFun (⊤ : Opens ℝ) gₐ volume ⊤))) φ =
      ∫ x : ℝ, φ₂ x * gₐ x := by
    rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.lineDerivOp_apply_apply,
      map_neg, neg_neg, Distribution.ofFun_apply hgₐ_loc]
    simp_rw [smul_eq_mul]
    rfl
  have h_sub :
      (Distribution.ofFun (⊤ : Opens ℝ) gₐ volume ⊤ -
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) gₐ volume ⊤))) φ =
      ∫ x : ℝ, (φ x - φ₂ x) * gₐ x := by
    change (Distribution.ofFun (⊤ : Opens ℝ) gₐ volume ⊤) φ -
        (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) gₐ volume ⊤))) φ = _
    rw [h_of, h_d2, ← integral_sub
      (by simpa [smul_eq_mul] using φ.integrable_smul hgₐ_loc)
      (by simpa [smul_eq_mul] using φ₂.integrable_smul hgₐ_loc)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  obtain ⟨R, hR_pos, hRa_neg, hRa_pos, hR_ball⟩ :
      ∃ R : ℝ, 0 < R ∧ -R < a ∧ a < R ∧ tsupport (φ : ℝ → ℝ) ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball 0
    refine ⟨max R₀ (|a| + 1), by positivity, ?_, ?_,
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
    · linarith [neg_abs_le a, le_max_right R₀ (|a| + 1)]
    · linarith [le_abs_self a, le_max_right R₀ (|a| + 1)]
  have h_out : ∀ x : ℝ, R ≤ |x| → φ x = 0 ∧ φ₁ x = 0 ∧ φ₂ x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
      have hb := hR_ball hm
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      linarith
    have hev0 : (φ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev1 : (φ₁ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev0.eventually_nhds] with y hy
      rw [← hφ₁ y, Filter.EventuallyEq.deriv_eq hy, deriv_const]
    have hev2 : (φ₂ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev1.eventually_nhds] with y hy
      rw [← hφ₂ y, Filter.EventuallyEq.deriv_eq hy, deriv_const]
    exact ⟨hev0.self_of_nhds, hev1.self_of_nhds, hev2.self_of_nhds⟩
  have hφ_mR := h_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hφ_R := h_out R (by rw [abs_of_pos hR_pos])
  have h_int_eq :
      (∫ x : ℝ, (φ x - φ₂ x) * gₐ x) =
      ∫ x in (-R)..R, (φ x - φ₂ x) * gₐ x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hxR : R ≤ |x| := by
      rcases hx with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rcases h_out x hxR with ⟨h0, _, h2⟩
    simp [h0, h2]
  have hcont_int : Continuous fun x : ℝ ↦ (φ x - φ₂ x) * gₐ x :=
    (φ.continuous.sub φ₂.continuous).mul hgₐ_cont
  have hdφ : ∀ x : ℝ, HasDerivAt (φ : ℝ → ℝ) (φ₁ x) x := fun x ↦ by
    rw [← hφ₁ x]
    exact (φ.contDiff.differentiable (by simp) x).hasDerivAt
  have hdφ₁ : ∀ x : ℝ, HasDerivAt (φ₁ : ℝ → ℝ) (φ₂ x) x := fun x ↦ by
    rw [← hφ₂ x]
    exact (φ₁.contDiff.differentiable (by simp) x).hasDerivAt
  let uL : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (x - a)
  have hduL : ∀ x : ℝ, HasDerivAt uL (uL x) x := fun x ↦ by
    simpa [uL] using (((hasDerivAt_id' x).sub_const a).exp.const_mul (1 / 2 : ℝ))
  have huL_cont : Continuous uL := by
    dsimp only [uL]; fun_prop
  have h_left :
      ∫ x in (-R)..a, (φ x - φ₂ x) * gₐ x =
        (1 / 2 : ℝ) * φ a - (1 / 2 : ℝ) * φ₁ a := by
    have hcongr :
        ∫ x in (-R)..a, (φ x - φ₂ x) * gₐ x =
        ∫ x in (-R)..a, (uL x * φ x - uL x * φ₂ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hRa_neg.le] at hx
      change (φ x - φ₂ x) * helmholtzGreen (x - a) = _
      rw [helmholtzGreen_of_nonpos (sub_nonpos.mpr hx.2)]
      dsimp only [uL]
      ring
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := a) (fun x _ ↦ hduL x) (fun x _ ↦ hdφ₁ x)
      (huL_cont.intervalIntegrable (-R) a) (φ₂.continuous.intervalIntegrable (-R) a)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := a) (fun x _ ↦ hduL x) (fun x _ ↦ hdφ x)
      (huL_cont.intervalIntegrable (-R) a) (φ₁.continuous.intervalIntegrable (-R) a)
    rw [hcongr, intervalIntegral.integral_sub
      (f := fun x ↦ uL x * φ x) (g := fun x ↦ uL x * φ₂ x)
      ((huL_cont.mul φ.continuous).intervalIntegrable (-R) a)
      ((huL_cont.mul φ₂.continuous).intervalIntegrable (-R) a), hibp1, hibp2]
    simp only [uL, sub_self, Real.exp_zero, mul_one, hφ_mR.1, hφ_mR.2.1, mul_zero, sub_zero]
    ring
  let uR : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x - a))
  let uR' : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * Real.exp (-(x - a))
  have hduR : ∀ x : ℝ, HasDerivAt uR (uR' x) x := fun x ↦ by
    refine ((((hasDerivAt_id' x).sub_const a).fun_neg).exp.const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [uR']
    ring
  have hduR' : ∀ x : ℝ, HasDerivAt uR' (uR x) x := fun x ↦ by
    refine ((((hasDerivAt_id' x).sub_const a).fun_neg).exp.const_mul
      (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp only [uR]
    ring
  have huR_cont : Continuous uR := by
    dsimp only [uR]; fun_prop
  have huR'_cont : Continuous uR' := by
    dsimp only [uR']; fun_prop
  have h_right :
      ∫ x in a..R, (φ x - φ₂ x) * gₐ x =
        (1 / 2 : ℝ) * φ a + (1 / 2 : ℝ) * φ₁ a := by
    have hcongr :
        ∫ x in a..R, (φ x - φ₂ x) * gₐ x =
        ∫ x in a..R, (uR x * φ x - uR x * φ₂ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hRa_pos.le] at hx
      change (φ x - φ₂ x) * helmholtzGreen (x - a) = _
      rw [helmholtzGreen_of_nonneg (sub_nonneg.mpr hx.1)]
      dsimp only [uR]
      ring
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := R) (fun x _ ↦ hduR x) (fun x _ ↦ hdφ₁ x)
      (huR'_cont.intervalIntegrable a R) (φ₂.continuous.intervalIntegrable a R)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := R) (fun x _ ↦ hduR' x) (fun x _ ↦ hdφ x)
      (huR_cont.intervalIntegrable a R) (φ₁.continuous.intervalIntegrable a R)
    rw [hcongr, intervalIntegral.integral_sub
      (f := fun x ↦ uR x * φ x) (g := fun x ↦ uR x * φ₂ x)
      ((huR_cont.mul φ.continuous).intervalIntegrable a R)
      ((huR_cont.mul φ₂.continuous).intervalIntegrable a R), hibp1, hibp2]
    simp only [uR, uR', sub_self, neg_zero, Real.exp_zero, mul_one,
      hφ_R.1, hφ_R.2.1, mul_zero, zero_sub]
    ring
  rw [h_sub, h_int_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_int.intervalIntegrable (-R) a) (hcont_int.intervalIntegrable a R),
    h_left, h_right, Distribution.delta_apply]
  ring

private lemma ofFun_peakonSuperposition_eq {N : ℕ} (q p : Fin N → ℝ) :
    Distribution.ofFun (⊤ : Opens ℝ) (peakonSuperposition q p) volume ⊤ =
      ∑ j : Fin N, (2 * p j) •
        Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - q j)) volume ⊤ := by
  ext φ
  have hpeak_cont : Continuous (peakonSuperposition q p) := by
    rw [show peakonSuperposition q p = fun x ↦ ∑ j : Fin N, p j * Real.exp (-|x - q j|) from
      funext fun x ↦ peakonSuperposition_def q p x]
    fun_prop
  have hpeak_loc : LocallyIntegrableOn (peakonSuperposition q p) (⊤ : Opens ℝ) volume :=
    hpeak_cont.locallyIntegrable.locallyIntegrableOn _
  have hg_loc : ∀ j : Fin N,
      LocallyIntegrableOn (fun x ↦ helmholtzGreen (x - q j)) (⊤ : Opens ℝ) volume := fun j ↦
    (continuous_helmholtzGreen.comp
      (continuous_id.sub continuous_const)).locallyIntegrable.locallyIntegrableOn _
  rw [Distribution.ofFun_apply hpeak_loc]
  simp_rw [smul_eq_mul, peakonSuperposition_apply, Finset.mul_sum]
  have hcongr :
      (fun x : ℝ ↦ ∑ j : Fin N, φ x * (p j * Real.exp (-|x - q j|))) =
        fun x : ℝ ↦ ∑ j : Fin N, (2 * p j) * (φ x * helmholtzGreen (x - q j)) := by
    ext x
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [helmholtzGreen_def]
    ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x ↦ (2 * p j) * (φ x * helmholtzGreen (x - q j))) := fun j _ ↦ by
    have hj : Integrable (fun x ↦ φ x * helmholtzGreen (x - q j)) := by
      simpa [smul_eq_mul] using φ.integrable_smul (hg_loc j)
    exact hj.const_mul (2 * p j)
  have hdist_eval : ∀ s : Finset (Fin N),
      (∑ j ∈ s, (2 * p j) •
        Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - q j)) volume ⊤) φ =
      ∑ j ∈ s, (2 * p j) *
        Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - q j)) volume ⊤ φ := by
    intro s
    refine Finset.induction_on s (by simp) fun j s hjs ih ↦ ?_
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    change ((2 * p j) •
        Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - q j)) volume ⊤) φ +
      (∑ i ∈ s, (2 * p i) •
        Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ helmholtzGreen (x - q i)) volume ⊤) φ = _
    rw [ih]
    simp [smul_eq_mul]
  rw [hcongr, integral_finsetSum Finset.univ hint, hdist_eval Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, Distribution.ofFun_apply (hg_loc j)]
  simp_rw [smul_eq_mul]

/-- **Distributional $N$-peakon momentum**: the $N$-peakon velocity superposition
$u(x) = \sum_{j=1}^N p_j e^{-|x - q_j|}$ satisfies $(1 - D_x^2) u = 2 \sum_{j=1}^N p_j \delta_{q_j}$
in $\mathcal{D}'(\mathbb{R})$. -/
theorem peakonSuperposition_distributional_momentum {N : ℕ} (q p : Fin N → ℝ) :
    Distribution.ofFun (⊤ : Opens ℝ) (peakonSuperposition q p) volume ⊤ -
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
          (Distribution.ofFun (⊤ : Opens ℝ) (peakonSuperposition q p) volume ⊤)) =
      ∑ j : Fin N, (2 * p j) • Distribution.delta (q j) := by
  rw [ofFun_peakonSuperposition_eq]
  simp_rw [Distribution.lineDerivOp_eq_lineDerivCLM]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, ← smul_sub, ← Distribution.lineDerivOp_eq_lineDerivCLM,
    ← Distribution.lineDerivOp_eq_lineDerivCLM, helmholtzGreen_shift_distributional_ode]

/-- The finite-dimensional $N$-peakon Hamiltonian
$\tilde{H}(q, p) = \frac{1}{2} \sum_{j, k = 1}^N p_j p_k \exp(-|q_j - q_k|)$. -/
def peakonHamiltonian {N : ℕ} (q p : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, p j * p k * Real.exp (-|q j - q k|)

/-- Definitional formula for `peakonHamiltonian`. -/
theorem peakonHamiltonian_def {N : ℕ} (q p : Fin N → ℝ) :
    peakonHamiltonian q p =
      (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, p j * p k * Real.exp (-|q j - q k|) := by rfl

@[simp, grind =]
theorem peakonHamiltonian_apply {N : ℕ} (q p : Fin N → ℝ) :
    peakonHamiltonian q p =
      (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, p j * p k * Real.exp (-|q j - q k|) := by rfl

/-- The momentum gradient
$\frac{\partial \tilde{H}}{\partial p_j} = \sum_{k=1}^N p_k e^{-|q_j - q_k|}$ of the $N$-peakon
Hamiltonian, which coincides with the peakon velocity $u(q_j)$ at the $j$-th peak. -/
def peakonHamiltonianGradP {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin N, p k * Real.exp (-|q j - q k|)

/-- Definitional formula for `peakonHamiltonianGradP`. -/
theorem peakonHamiltonianGradP_def {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    peakonHamiltonianGradP q p j = ∑ k : Fin N, p k * Real.exp (-|q j - q k|) := by rfl

@[simp, grind =]
theorem peakonHamiltonianGradP_apply {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    peakonHamiltonianGradP q p j = ∑ k : Fin N, p k * Real.exp (-|q j - q k|) := by rfl

/-- The momentum gradient $\frac{\partial \tilde{H}}{\partial p_j}$ equals the $N$-peakon
superposition evaluated at the peak position $x = q_j$. -/
theorem peakonHamiltonianGradP_eq_peakonSuperposition {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    peakonHamiltonianGradP q p j = peakonSuperposition q p (q j) := by rfl

/-- The position gradient
$\frac{\partial \tilde{H}}{\partial q_j} =
-\sum_{k=1}^N p_j p_k \mathrm{sign}(q_j - q_k) e^{-|q_j - q_k|}$
of the $N$-peakon Hamiltonian for distinct peak positions. -/
def peakonHamiltonianGradQ {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) : ℝ :=
  -∑ k : Fin N, p j * p k * realSign (q j - q k) * Real.exp (-|q j - q k|)

/-- Definitional formula for `peakonHamiltonianGradQ`. -/
theorem peakonHamiltonianGradQ_def {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    peakonHamiltonianGradQ q p j =
      -∑ k : Fin N, p j * p k * realSign (q j - q k) * Real.exp (-|q j - q k|) := by rfl

@[simp, grind =]
theorem peakonHamiltonianGradQ_apply {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    peakonHamiltonianGradQ q p j =
      -∑ k : Fin N, p j * p k * realSign (q j - q k) * Real.exp (-|q j - q k|) := by rfl

/-- Partial derivative of `peakonHamiltonian` with respect to the $j$-th amplitude $p_j$. -/
theorem hasDerivAt_peakonHamiltonian_p {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun s : ℝ ↦ peakonHamiltonian q (Function.update p j s))
      (peakonHamiltonianGradP q p j) (p j) := by
  simp only [peakonHamiltonian_def, peakonHamiltonianGradP_def]
  have h1 (i k : Fin N) :
      HasDerivAt (fun s : ℝ ↦ Function.update p j s i * Function.update p j s k *
          Real.exp (-|q i - q k|))
        (((if i = j then 1 else 0) * p k + p i * (if k = j then 1 else 0)) *
          Real.exp (-|q i - q k|)) (p j) := by
    have hi : HasDerivAt (fun s : ℝ ↦ Function.update p j s i)
        (if i = j then 1 else 0) (p j) := by
      by_cases hij : i = j
      · subst hij
        simpa [Function.update_self] using hasDerivAt_id' (p i)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        simpa [Function.update_of_ne hij] using hasDerivAt_const (p j) (p i)
    have hk : HasDerivAt (fun s : ℝ ↦ Function.update p j s k)
        (if k = j then 1 else 0) (p j) := by
      by_cases hkj : k = j
      · subst hkj
        simpa [Function.update_self] using hasDerivAt_id' (p k)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
        simpa [Function.update_of_ne hkj] using hasDerivAt_const (p j) (p k)
    have hpi : Function.update p j (p j) i = p i := by simp
    have hpk : Function.update p j (p j) k = p k := by simp
    simpa only [hpi, hpk] using (hi.fun_mul hk).mul_const (Real.exp (-|q i - q k|))
  refine ((HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ h1 i k).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hsum1 :
      ∑ i : Fin N, ∑ k : Fin N,
        (if i = j then (1 : ℝ) else 0) * p k * Real.exp (-|q i - q k|) =
      ∑ k : Fin N, p k * Real.exp (-|q j - q k|) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  have hsum2 :
      ∑ i : Fin N, ∑ k : Fin N,
        p i * (if k = j then (1 : ℝ) else 0) * Real.exp (-|q i - q k|) =
      ∑ i : Fin N, p i * Real.exp (-|q j - q i|) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [abs_sub_comm]
    · intro k _ hkj; simp [hkj]
    · simp
  rw [hsum1, hsum2]
  ring

private lemma hasDerivAt_exp_neg_abs_sub_right {a b : ℝ} (hab : a ≠ b) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-|s - b|))
      (-realSign (a - b) * Real.exp (-|a - b|)) a := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hneg : a - b < 0 := sub_neg.mpr hlt
    have hev : (fun s : ℝ ↦ Real.exp (-|s - b|)) =ᶠ[𝓝 a] fun s : ℝ ↦ Real.exp (s - b) := by
      filter_upwards [gt_mem_nhds hlt] with s hs
      rw [abs_of_neg (sub_neg.mpr hs), neg_neg]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s - b)) (Real.exp (a - b)) a := by
      simpa using ((hasDerivAt_id' a).sub_const b).exp
    rw [realSign_of_neg hneg, abs_of_neg hneg, neg_neg]
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [neg_neg, one_mul])
  · have hpos : 0 < a - b := sub_pos.mpr hgt
    have hev : (fun s : ℝ ↦ Real.exp (-|s - b|)) =ᶠ[𝓝 a] fun s : ℝ ↦ Real.exp (-(s - b)) := by
      filter_upwards [lt_mem_nhds hgt] with s hs
      rw [abs_of_pos (sub_pos.mpr hs)]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - b))) (-Real.exp (-(a - b))) a := by
      simpa using ((hasDerivAt_id' a).sub_const b).fun_neg.exp
    rw [realSign_of_pos hpos, abs_of_pos hpos]
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_abs_sub_left {a b : ℝ} (hab : a ≠ b) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-|a - s|))
      (realSign (a - b) * Real.exp (-|a - b|)) b := by
  have heq : (fun s : ℝ ↦ Real.exp (-|a - s|)) = fun s : ℝ ↦ Real.exp (-|s - a|) := by
    ext s; rw [abs_sub_comm]
  rw [heq]
  refine (hasDerivAt_exp_neg_abs_sub_right hab.symm).congr_deriv ?_
  rw [show b - a = -(a - b) by ring, realSign_neg, abs_neg]
  ring

/-- Partial derivative of `peakonHamiltonian` with respect to the $j$-th peak position $q_j$
when $q_j \ne q_k$ for all $k \ne j$. -/
theorem hasDerivAt_peakonHamiltonian_q {N : ℕ}
    (q p : Fin N → ℝ) (j : Fin N) (hq : ∀ k : Fin N, k ≠ j → q j ≠ q k) :
    HasDerivAt (fun s : ℝ ↦ peakonHamiltonian (Function.update q j s) p)
      (peakonHamiltonianGradQ q p j) (q j) := by
  simp only [peakonHamiltonian_def, peakonHamiltonianGradQ_def]
  have h1 (i k : Fin N) :
      HasDerivAt (fun s : ℝ ↦ p i * p k *
          Real.exp (-|Function.update q j s i - Function.update q j s k|))
        (p i * p k *
          ((if i = j then -1 else 0) * realSign (q i - q k) * Real.exp (-|q i - q k|) +
            (if k = j then 1 else 0) * realSign (q i - q k) * Real.exp (-|q i - q k|))) (q j) := by
    by_cases hij : i = j
    · subst hij
      by_cases hki : k = i
      · subst hki
        simpa [Function.update_self] using hasDerivAt_const (q k) (p k * p k)
      · have h0 : (if k = i then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hki)
        have heq : (fun s : ℝ ↦ p i * p k *
            Real.exp (-|Function.update q i s i - Function.update q i s k|)) =
          fun s : ℝ ↦ p i * p k * Real.exp (-|s - q k|) := by
          ext s; simp [Function.update_self, Function.update_of_ne hki]
        rw [heq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0]
        refine ((hasDerivAt_exp_neg_abs_sub_right (hq k hki)).const_mul (p i * p k)).congr_deriv ?_
        ring
    · have hi0 : (if i = j then (-1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)
      by_cases hkj : k = j
      · subst hkj
        have heq : (fun s : ℝ ↦ p i * p k *
            Real.exp (-|Function.update q k s i - Function.update q k s k|)) =
          fun s : ℝ ↦ p i * p k * Real.exp (-|q i - s|) := by
          ext s; simp [Function.update_self, Function.update_of_ne hij]
        rw [heq, hi0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        refine ((hasDerivAt_exp_neg_abs_sub_left (hq i hij).symm).const_mul
          (p i * p k)).congr_deriv ?_
        ring
      · have hk0 : (if k = j then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)
        have heq : (fun s : ℝ ↦ p i * p k *
            Real.exp (-|Function.update q j s i - Function.update q j s k|)) =
          fun _ : ℝ ↦ p i * p k * Real.exp (-|q i - q k|) := by
          ext s; simp [Function.update_of_ne hij, Function.update_of_ne hkj]
        rw [heq, hi0, hk0]
        simpa using hasDerivAt_const (q j) (p i * p k * Real.exp (-|q i - q k|))
  refine ((HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ h1 i k).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum1 :
      ∑ i : Fin N, ∑ k : Fin N,
        p i * p k *
          ((if i = j then (-1 : ℝ) else 0) * realSign (q i - q k) * Real.exp (-|q i - q k|)) =
      -∑ k : Fin N, p j * p k * realSign (q j - q k) * Real.exp (-|q j - q k|) := by
    rw [Finset.sum_eq_single j]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by simp only [↓reduceIte]; ring
    · intro i _ hij; simp [hij]
    · simp
  have hsum2 :
      ∑ i : Fin N, ∑ k : Fin N,
        p i * p k *
          ((if k = j then (1 : ℝ) else 0) * realSign (q i - q k) * Real.exp (-|q i - q k|)) =
      -∑ i : Fin N, p j * p i * realSign (q j - q i) * Real.exp (-|q j - q i|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · have hsign : realSign (q i - q j) = -realSign (q j - q i) := by
        rw [show q i - q j = -(q j - q i) by ring, realSign_neg]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsign, abs_sub_comm]
      ring
    · intro k _ hkj; simp [hkj]
    · simp
  rw [hsum1, hsum2]
  ring

/-- In the Camassa–Holm case $b = 2$, the $N$-peakon ODE system is a canonical Hamiltonian system
$\dot{q}_j = \frac{\partial \tilde{H}}{\partial p_j}$,
$\dot{p}_j = -\frac{\partial \tilde{H}}{\partial q_j}$, so the canonical Poisson bracket
$\sum_{j=1}^N \bigl(\frac{\partial \tilde{H}}{\partial q_j}\dot{q}_j +
\frac{\partial \tilde{H}}{\partial p_j}\dot{p}_j\bigr)$ vanishes identically. -/
theorem canonical_peakonHamiltonian_rate_eq_zero {N : ℕ} (q p : Fin N → ℝ) :
    ∑ j : Fin N,
      (peakonHamiltonianGradQ q p j * peakonHamiltonianGradP q p j +
        peakonHamiltonianGradP q p j * (-(2 - 1 : ℝ) * peakonHamiltonianGradQ q p j)) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  ring

/-- A time-dependent configuration $(q(t), p(t))$ of $N$ peakon positions and amplitudes solves the
$b$-family peakon ODE system on $S \subseteq \mathbb{R}$ if
$\dot{q}_j = \frac{\partial \tilde{H}}{\partial p_j}$ and
$\dot{p}_j = -(b - 1) \frac{\partial \tilde{H}}{\partial q_j}$ for all $j$ and $t \in S$. -/
def IsPeakonODESol (b : ℝ) {N : ℕ} (q p : ℝ → Fin N → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ j : Fin N,
    HasDerivWithinAt (fun s ↦ q s j) (peakonHamiltonianGradP (q t) (p t) j) S t ∧
      HasDerivWithinAt (fun s ↦ p s j)
        (-(b - 1) * peakonHamiltonianGradQ (q t) (p t) j) S t

/-- Definitional formula for `IsPeakonODESol`. -/
theorem isPeakonODESol_def (b : ℝ) {N : ℕ} (q p : ℝ → Fin N → ℝ) (S : Set ℝ) :
    IsPeakonODESol b q p S =
      (∀ t ∈ S, ∀ j : Fin N,
        HasDerivWithinAt (fun s ↦ q s j) (peakonHamiltonianGradP (q t) (p t) j) S t ∧
          HasDerivWithinAt (fun s ↦ p s j)
            (-(b - 1) * peakonHamiltonianGradQ (q t) (p t) j) S t) := by rfl

@[simp, grind =]
theorem isPeakonODESol_iff {b : ℝ} {N : ℕ} {q p : ℝ → Fin N → ℝ} {S : Set ℝ} :
    IsPeakonODESol b q p S ↔
      ∀ t ∈ S, ∀ j : Fin N,
        HasDerivWithinAt (fun s ↦ q s j) (peakonHamiltonianGradP (q t) (p t) j) S t ∧
          HasDerivWithinAt (fun s ↦ p s j)
            (-(b - 1) * peakonHamiltonianGradQ (q t) (p t) j) S t := by exact Iff.rfl

/-- For distinct peakon positions $q_j(t) \ne q_k(t)$ ($j \ne k$), the $b = 2$ peakon ODE system
`IsPeakonODESol 2 q p S` is equivalent to Hamilton's canonical equations
$\dot{q}_j = \frac{\partial \tilde{H}}{\partial p_j}$ and
$\dot{p}_j = -\frac{\partial \tilde{H}}{\partial q_j}$. -/
theorem isPeakonODESol_b_eq_two_canonical_hamilton {N : ℕ}
    {q p : ℝ → Fin N → ℝ} {S : Set ℝ}
    (hq : ∀ t ∈ S, ∀ j k : Fin N, k ≠ j → q t j ≠ q t k) :
    IsPeakonODESol 2 q p S ↔
      ∀ t ∈ S, ∀ j : Fin N,
        HasDerivWithinAt (fun s ↦ q s j)
          (deriv (fun r ↦ peakonHamiltonian (q t) (Function.update (p t) j r)) (p t j)) S t ∧
        HasDerivWithinAt (fun s ↦ p s j)
          (-deriv (fun r ↦ peakonHamiltonian (Function.update (q t) j r) (p t)) (q t j)) S t := by
  rw [isPeakonODESol_iff]
  refine ⟨fun h t ht j ↦ ?_, fun h t ht j ↦ ?_⟩
  · have hp := (hasDerivAt_peakonHamiltonian_p (q t) (p t) j).deriv
    have hq' := (hasDerivAt_peakonHamiltonian_q (q t) (p t) j (hq t ht j)).deriv
    rcases h t ht j with ⟨hdq, hdp⟩
    refine ⟨?_, ?_⟩
    · rwa [hp]
    · rw [hq']
      exact hdp.congr_deriv (by ring)
  · have hp := (hasDerivAt_peakonHamiltonian_p (q t) (p t) j).deriv
    have hq' := (hasDerivAt_peakonHamiltonian_q (q t) (p t) j (hq t ht j)).deriv
    rcases h t ht j with ⟨hdq, hdp⟩
    refine ⟨?_, ?_⟩
    · rwa [← hp]
    · rw [hq'] at hdp
      exact hdp.congr_deriv (by ring)

/-- **Canonical Hamiltonian conservation ($b = 2$)**: along any solution of the $b = 2$ peakon ODE
system with distinct positions $q_j(t) \ne q_k(t)$ ($j \ne k$), the finite-dimensional Hamiltonian
$\tilde{H}(q, p)$ has zero time derivative at $t$. -/
theorem hasDerivWithinAt_peakonHamiltonian_eq_zero {N : ℕ}
    {q p : ℝ → Fin N → ℝ} {S : Set ℝ}
    (hsol : IsPeakonODESol 2 q p S) {t : ℝ} (ht : t ∈ S)
    (hq : ∀ j k : Fin N, j ≠ k → q t j ≠ q t k) :
    HasDerivWithinAt (fun s ↦ peakonHamiltonian (q s) (p s)) 0 S t := by
  let E : Fin N → Fin N → ℝ := fun j k ↦ Real.exp (-|q t j - q t k|)
  let dq : Fin N → ℝ := fun j ↦ peakonHamiltonianGradP (q t) (p t) j
  let dp : Fin N → ℝ := fun j ↦ -(2 - 1 : ℝ) * peakonHamiltonianGradQ (q t) (p t) j
  have hterm : ∀ j k : Fin N,
      HasDerivWithinAt (fun s ↦ p s j * p s k * Real.exp (-|q s j - q s k|))
        ((dp j * p t k + p t j * dp k) * E j k +
          p t j * p t k * (-realSign (q t j - q t k) * E j k * (dq j - dq k))) S t := by
    intro j k
    have hpj := (hsol t ht j).2
    have hpk := (hsol t ht k).2
    have hE : HasDerivWithinAt (fun s ↦ Real.exp (-|q s j - q s k|))
        (-realSign (q t j - q t k) * E j k * (dq j - dq k)) S t := by
      by_cases hjk : j = k
      · subst hjk
        have heq : (fun s ↦ Real.exp (-|q s j - q s j|)) = fun _ ↦ (1 : ℝ) := by
          ext s; simp
        rw [heq, sub_self, realSign_zero, neg_zero, zero_mul, zero_mul]
        exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
      · have hne : q t j - q t k ≠ 0 := sub_ne_zero.mpr (hq j k hjk)
        have hexp0 : HasDerivAt (fun x : ℝ ↦ Real.exp (-|x - 0|))
            (-realSign (q t j - q t k - 0) * Real.exp (-|q t j - q t k - 0|))
            (q t j - q t k) :=
          hasDerivAt_exp_neg_abs_sub_right hne
        have hcomp := hexp0.comp_hasDerivWithinAt t ((hsol t ht j).1.sub (hsol t ht k).1)
        refine hcomp.congr (fun s _ ↦ by simp) (by simp) |>.congr_deriv ?_
        simp only [sub_zero, E, dq]
    exact ((hpj.fun_mul hpk).fun_mul hE).congr_deriv (by ring)
  simp only [peakonHamiltonian_def]
  have hsum :
      HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N,
          p s j * p s k * Real.exp (-|q s j - q s k|))
        ((1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N,
          ((dp j * p t k + p t j * dp k) * E j k +
            p t j * p t k * (-realSign (q t j - q t k) * E j k * (dq j - dq k)))) S t :=
    (HasDerivWithinAt.fun_sum fun j _ ↦
      HasDerivWithinAt.fun_sum fun k _ ↦ hterm j k).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  have hdp_sum :
      (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, (dp j * p t k + p t j * dp k) * E j k =
        ∑ j : Fin N, peakonHamiltonianGradP (q t) (p t) j * dp j := by
    have hsplit :
        (∑ j : Fin N, ∑ k : Fin N, (dp j * p t k + p t j * dp k) * E j k) =
          (∑ j : Fin N, ∑ k : Fin N, dp j * (p t k * E j k)) +
          (∑ j : Fin N, ∑ k : Fin N, dp k * (p t j * E j k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hswap :
        (∑ j : Fin N, ∑ k : Fin N, dp k * (p t j * E j k)) =
          ∑ j : Fin N, ∑ k : Fin N, dp j * (p t k * E j k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hEsym : E k j = E j k := by dsimp only [E]; rw [abs_sub_comm]
      rw [hEsym]
    rw [hsplit, hswap]
    have hdiag : (1 / 2 : ℝ) *
        ((∑ j : Fin N, ∑ k : Fin N, dp j * (p t k * E j k)) +
          (∑ j : Fin N, ∑ k : Fin N, dp j * (p t k * E j k))) =
        ∑ j : Fin N, (∑ k : Fin N, p t k * E j k) * dp j := by
      rw [← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm]
    exact hdiag
  have hdq_sum :
      (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N,
          p t j * p t k * (-realSign (q t j - q t k) * E j k * (dq j - dq k)) =
        ∑ j : Fin N, peakonHamiltonianGradQ (q t) (p t) j * dq j := by
    have hsplit :
        (∑ j : Fin N, ∑ k : Fin N,
            p t j * p t k * (-realSign (q t j - q t k) * E j k * (dq j - dq k))) =
          (∑ j : Fin N, ∑ k : Fin N,
            -(p t j * p t k * realSign (q t j - q t k) * E j k) * dq j) +
          (∑ j : Fin N, ∑ k : Fin N,
            (p t j * p t k * realSign (q t j - q t k) * E j k) * dq k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hswap :
        (∑ j : Fin N, ∑ k : Fin N,
            (p t j * p t k * realSign (q t j - q t k) * E j k) * dq k) =
          ∑ j : Fin N, ∑ k : Fin N,
            -(p t j * p t k * realSign (q t j - q t k) * E j k) * dq j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hsign : realSign (q t k - q t j) = -realSign (q t j - q t k) := by
        rw [show q t k - q t j = -(q t j - q t k) by ring, realSign_neg]
      have hEsym : E k j = E j k := by dsimp only [E]; rw [abs_sub_comm]
      rw [hsign, hEsym]
      ring
    rw [hsplit, hswap]
    have hdiag : (1 / 2 : ℝ) *
        ((∑ j : Fin N, ∑ k : Fin N,
            -(p t j * p t k * realSign (q t j - q t k) * E j k) * dq j) +
          (∑ j : Fin N, ∑ k : Fin N,
            -(p t j * p t k * realSign (q t j - q t k) * E j k) * dq j)) =
        ∑ j : Fin N, (-∑ k : Fin N, p t j * p t k * realSign (q t j - q t k) * E j k) * dq j := by
      rw [← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    exact hdiag
  calc
    (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N,
        ((dp j * p t k + p t j * dp k) * E j k +
          p t j * p t k * (-realSign (q t j - q t k) * E j k * (dq j - dq k)))
      = (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, (dp j * p t k + p t j * dp k) * E j k +
          (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N,
            p t j * p t k * (-realSign (q t j - q t k) * E j k * (dq j - dq k)) := by
          simp_rw [Finset.sum_add_distrib, mul_add]
    _ = (∑ j : Fin N, peakonHamiltonianGradP (q t) (p t) j * dp j) +
          (∑ j : Fin N, peakonHamiltonianGradQ (q t) (p t) j * dq j) := by
          rw [hdp_sum, hdq_sum]
    _ = ∑ j : Fin N, (peakonHamiltonianGradQ (q t) (p t) j * dq j +
          peakonHamiltonianGradP (q t) (p t) j * dp j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = 0 := canonical_peakonHamiltonian_rate_eq_zero (q t) (p t)

/-- The first conserved integral $H = \sum_{j=1}^N p_j$ (total momentum) of the $N$-peakon ODE
system. -/
def peakonTotalMomentum {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, p j

/-- Definitional formula for `peakonTotalMomentum`. -/
theorem peakonTotalMomentum_def {N : ℕ} (p : Fin N → ℝ) :
    peakonTotalMomentum p = ∑ j : Fin N, p j := by rfl

@[simp, grind =]
theorem peakonTotalMomentum_apply {N : ℕ} (p : Fin N → ℝ) :
    peakonTotalMomentum p = ∑ j : Fin N, p j := by rfl

/-- Skew-symmetry of the double sum of internal peakon forces
$\sum_{j, k} p_j p_k \mathrm{sign}(q_j - q_k) e^{-|q_j - q_k|} = 0$. -/
theorem sum_peakonHamiltonianGradQ_eq_zero {N : ℕ} (q p : Fin N → ℝ) :
    ∑ j : Fin N, peakonHamiltonianGradQ q p j = 0 := by
  simp only [peakonHamiltonianGradQ_def, Finset.sum_neg_distrib, neg_eq_zero]
  have hswap :
      (∑ j : Fin N, ∑ k : Fin N,
        p j * p k * realSign (q j - q k) * Real.exp (-|q j - q k|)) =
      -(∑ j : Fin N, ∑ k : Fin N,
        p j * p k * realSign (q j - q k) * Real.exp (-|q j - q k|)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : realSign (q k - q j) = -realSign (q j - q k) := by
      rw [show q k - q j = -(q j - q k) by ring, realSign_neg]
    rw [hsign, abs_sub_comm]
    ring
  linarith

/-- **Conservation of total momentum $H = \sum_{j=1}^N p_j$**: along any solution of the $N$-peakon
ODE system, the total momentum $H(t) = \sum_{j=1}^N p_j(t)$ has zero time derivative for every
$b \in \mathbb{R}$. -/
theorem hasDerivWithinAt_peakonTotalMomentum_eq_zero {b : ℝ} {N : ℕ}
    {q p : ℝ → Fin N → ℝ} {S : Set ℝ} (hsol : IsPeakonODESol b q p S) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ peakonTotalMomentum (p s)) 0 S t := by
  simp only [peakonTotalMomentum_def]
  refine (HasDerivWithinAt.fun_sum fun j _ ↦ (hsol t ht j).2).congr_deriv ?_
  rw [← Finset.mul_sum, sum_peakonHamiltonianGradQ_eq_zero, mul_zero]

/-- The second conserved integral
$P = \prod_{j=1}^N p_j \prod_{k=1}^{N-1} (1 - \exp(-|q_k - q_{k+1}|))^{b-1}$
of the $N$-peakon ODE system (indexed on `Fin (N + 1)` so there are $N + 1$ peakons and $N$
adjacent gaps). -/
def peakonProductIntegral (b : ℝ) {N : ℕ} (q p : Fin (N + 1) → ℝ) : ℝ :=
  (∏ j : Fin (N + 1), p j) *
    ∏ k : Fin N, (1 - Real.exp (-|q k.castSucc - q k.succ|)) ^ (b - 1)

/-- Definitional formula for `peakonProductIntegral`. -/
theorem peakonProductIntegral_def (b : ℝ) {N : ℕ} (q p : Fin (N + 1) → ℝ) :
    peakonProductIntegral b q p =
      (∏ j : Fin (N + 1), p j) *
        ∏ k : Fin N, (1 - Real.exp (-|q k.castSucc - q k.succ|)) ^ (b - 1) := by rfl

@[simp, grind =]
theorem peakonProductIntegral_apply (b : ℝ) {N : ℕ} (q p : Fin (N + 1) → ℝ) :
    peakonProductIntegral b q p =
      (∏ j : Fin (N + 1), p j) *
        ∏ k : Fin N, (1 - Real.exp (-|q k.castSucc - q k.succ|)) ^ (b - 1) := by rfl

private lemma sum_sign_add_gap_eq_zero :
    ∀ (N : ℕ) (m : Fin (N + 1)) (A : Fin (N + 1) → ℝ),
      (∑ j : Fin (N + 1), if j < m then -A j else if m < j then A j else 0) +
        (∑ k : Fin N, if k.succ ≤ m then A k.castSucc else -A k.succ) = 0
  | 0, m, A => by
    have hm : m = 0 := Fin.eq_zero m
    subst hm
    simp
  | N + 1, m, A => by
    refine Fin.cases ?_ ?_ m
    · rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      have h1 : ∀ j : Fin (N + 1),
          (if j.succ < (0 : Fin (N + 2)) then -A j.succ
            else if (0 : Fin (N + 2)) < j.succ then A j.succ else 0) = A j.succ := by
        intro j
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.not_lt_zero _)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.succ_pos j) h)]
      have h2 : ∀ k : Fin (N + 1),
          (if k.succ ≤ (0 : Fin (N + 2)) then A k.castSucc else -A k.succ) = -A k.succ := by
        intro k
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.not_le.mpr (Fin.succ_pos k)))
      simp_rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel]
    · intro m'
      rw [Fin.sum_univ_succ]
      conv_lhs => rhs; rw [Fin.sum_univ_succ]
      have h0j : (if (0 : Fin (N + 2)) < m'.succ then -A 0
          else if m'.succ < (0 : Fin (N + 2)) then A 0 else 0) = -A 0 :=
        ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.succ_pos m') h)
      have h0k : (if (0 : Fin (N + 1)).succ ≤ m'.succ then A (0 : Fin (N + 1)).castSucc
          else -A (0 : Fin (N + 1)).succ) = A 0 := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.succ_le_succ_iff.mpr (Fin.zero_le m')) h)]
        rfl
      have hj : ∀ j : Fin (N + 1),
          (if j.succ < m'.succ then -A j.succ else if m'.succ < j.succ then A j.succ else 0) =
          if j < m' then -(A ∘ Fin.succ) j else if m' < j then (A ∘ Fin.succ) j else 0 := by
        intro j
        simp only [Fin.succ_lt_succ_iff, Function.comp_apply]
      have hk : ∀ k : Fin N,
          (if k.succ.succ ≤ m'.succ then A k.succ.castSucc else -A k.succ.succ) =
          if k.succ ≤ m' then (A ∘ Fin.succ) k.castSucc else -(A ∘ Fin.succ) k.succ := by
        intro k
        simp only [Fin.succ_le_succ_iff, Fin.castSucc_succ, Function.comp_apply]
      rw [h0j, h0k]
      simp_rw [hj, hk]
      have ih := sum_sign_add_gap_eq_zero N m' (A ∘ Fin.succ)
      linarith

/-- **Arbitrary-$N$ conservation of $P = \prod_{j=1}^N p_j \prod_{k=1}^{N-1}
(1 - e^{-|q_k - q_{k+1}|})^{b-1}$**: for ordered peakons $q_1(t) < \dots < q_{N+1}(t)$, the
product integral $P$ has zero time derivative along any solution of the peakon ODE system. -/
theorem hasDerivWithinAt_peakonProductIntegral_eq_zero {b : ℝ} {N : ℕ}
    {q p : ℝ → Fin (N + 1) → ℝ} {S : Set ℝ}
    (hsol : IsPeakonODESol b q p S) {t : ℝ} (ht : t ∈ S) (hq : StrictMono (q t)) :
    HasDerivWithinAt (fun s ↦ peakonProductIntegral b (q s) (p s)) 0 S t := by
  let E : Fin N → ℝ := fun k ↦ Real.exp (-|q t k.castSucc - q t k.succ|)
  have hE_gap : ∀ k : Fin N, 0 < 1 - E k := by
    intro k
    have hlt : q t k.castSucc < q t k.succ := hq k.castSucc_lt_succ
    have hneg : q t k.castSucc - q t k.succ < 0 := sub_neg.mpr hlt
    have hE_lt : E k < 1 := by
      dsimp only [E]
      rw [Real.exp_lt_one_iff, neg_lt_zero, abs_of_neg hneg, neg_pos]
      exact hneg
    linarith
  have hprod_p :
      HasDerivWithinAt (fun s ↦ ∏ j : Fin (N + 1), p s j)
        (∑ j : Fin (N + 1), (∏ i ∈ Finset.univ.erase j, p t i) *
          (-(b - 1) * peakonHamiltonianGradQ (q t) (p t) j)) S t := by
    simpa only [smul_eq_mul] using
      HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun j _ ↦ (hsol t ht j).2
  have hgap_term : ∀ k : Fin N,
      HasDerivWithinAt (fun s ↦ (1 - Real.exp (-|q s k.castSucc - q s k.succ|)) ^ (b - 1))
        ((1 - E k) ^ (b - 1) * ((b - 1) * (E k / (1 - E k)) *
          (peakonHamiltonianGradP (q t) (p t) k.succ -
            peakonHamiltonianGradP (q t) (p t) k.castSucc))) S t := by
    intro k
    have hlt : q t k.castSucc < q t k.succ := hq k.castSucc_lt_succ
    have hdiff_neg : q t k.castSucc - q t k.succ < 0 := sub_neg.mpr hlt
    have hsub := (hsol t ht k.castSucc).1.sub (hsol t ht k.succ).1
    have habs_at : HasDerivAt abs (-1) (q t k.castSucc - q t k.succ) := by
      have hev : abs =ᶠ[𝓝 (q t k.castSucc - q t k.succ)] fun x : ℝ ↦ -x := by
        filter_upwards [gt_mem_nhds hdiff_neg] with x hx
        exact abs_of_neg hx
      exact (hasDerivAt_neg (q t k.castSucc - q t k.succ)).congr_of_eventuallyEq hev
    have hgap_deriv :
        HasDerivWithinAt (fun s ↦ 1 - Real.exp (-|q s k.castSucc - q s k.succ|))
          (E k * (peakonHamiltonianGradP (q t) (p t) k.succ -
            peakonHamiltonianGradP (q t) (p t) k.castSucc)) S t := by
      refine (((habs_at.comp_hasDerivWithinAt t hsub).fun_neg).exp.const_sub 1).congr_deriv ?_
      dsimp only [E]
      simp only [Function.comp_def, Pi.sub_apply]
      ring
    refine (hgap_deriv.rpow_const (p := b - 1) (Or.inl (hE_gap k).ne')).congr_deriv ?_
    have hE_ne : 1 - E k ≠ 0 := (hE_gap k).ne'
    have hrpow_split : (1 - E k) ^ (b - 1) = (1 - E k) ^ (b - 2) * (1 - E k) := by
      rw [← Real.rpow_add_one hE_ne]
      congr 2
      ring
    rw [show b - 1 - 1 = b - 2 by ring, hrpow_split]
    field_simp [hE_ne]
    ring
  have hprod_g :
      HasDerivWithinAt
        (fun s ↦ ∏ k : Fin N, (1 - Real.exp (-|q s k.castSucc - q s k.succ|)) ^ (b - 1))
        (∑ k : Fin N,
          (∏ l ∈ Finset.univ.erase k, (1 - E l) ^ (b - 1)) *
            ((1 - E k) ^ (b - 1) * ((b - 1) * (E k / (1 - E k)) *
              (peakonHamiltonianGradP (q t) (p t) k.succ -
                peakonHamiltonianGradP (q t) (p t) k.castSucc)))) S t := by
    simpa only [smul_eq_mul] using
      HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun k _ ↦ hgap_term k
  refine (hprod_p.fun_mul hprod_g).congr_deriv ?_
  set Pprod := ∏ j : Fin (N + 1), p t j
  set Gprod := ∏ k : Fin N, (1 - E k) ^ (b - 1)
  have hP_sum :
      (∑ j : Fin (N + 1), (∏ i ∈ Finset.univ.erase j, p t i) *
        (-(b - 1) * peakonHamiltonianGradQ (q t) (p t) j)) =
      (b - 1) * Pprod * ∑ m : Fin (N + 1), p t m *
        ∑ j : Fin (N + 1), realSign (q t j - q t m) * Real.exp (-|q t j - q t m|) := by
    have hterm : ∀ j : Fin (N + 1),
        (∏ i ∈ Finset.univ.erase j, p t i) *
          (-(b - 1) * peakonHamiltonianGradQ (q t) (p t) j) =
        (b - 1) * Pprod *
          ∑ m : Fin (N + 1), p t m * realSign (q t j - q t m) * Real.exp (-|q t j - q t m|) := by
      intro j
      rw [peakonHamiltonianGradQ_def]
      have he : (∏ i ∈ Finset.univ.erase j, p t i) * p t j = Pprod :=
        Finset.prod_erase_mul Finset.univ (p t) (Finset.mem_univ j)
      have hfactor :
          (-(b - 1) * -∑ m : Fin (N + 1),
            p t j * p t m * realSign (q t j - q t m) * Real.exp (-|q t j - q t m|)) =
          p t j * ((b - 1) * ∑ m : Fin (N + 1),
            p t m * realSign (q t j - q t m) * Real.exp (-|q t j - q t m|)) := by
        rw [mul_neg, neg_mul, neg_neg]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hfactor, ← mul_assoc, he]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hG_sum :
      (∑ k : Fin N,
        (∏ l ∈ Finset.univ.erase k, (1 - E l) ^ (b - 1)) *
          ((1 - E k) ^ (b - 1) * ((b - 1) * (E k / (1 - E k)) *
            (peakonHamiltonianGradP (q t) (p t) k.succ -
              peakonHamiltonianGradP (q t) (p t) k.castSucc)))) =
      (b - 1) * Gprod * ∑ m : Fin (N + 1), p t m *
        ∑ k : Fin N, (E k / (1 - E k)) *
          (Real.exp (-|q t k.succ - q t m|) - Real.exp (-|q t k.castSucc - q t m|)) := by
    have hterm : ∀ k : Fin N,
        (∏ l ∈ Finset.univ.erase k, (1 - E l) ^ (b - 1)) *
          ((1 - E k) ^ (b - 1) * ((b - 1) * (E k / (1 - E k)) *
            (peakonHamiltonianGradP (q t) (p t) k.succ -
              peakonHamiltonianGradP (q t) (p t) k.castSucc))) =
        (b - 1) * Gprod * ((E k / (1 - E k)) *
          (peakonHamiltonianGradP (q t) (p t) k.succ -
            peakonHamiltonianGradP (q t) (p t) k.castSucc)) := by
      intro k
      have he : (∏ l ∈ Finset.univ.erase k, (1 - E l) ^ (b - 1)) * (1 - E k) ^ (b - 1) = Gprod :=
        Finset.prod_erase_mul Finset.univ (fun l ↦ (1 - E l) ^ (b - 1)) (Finset.mem_univ k)
      rw [← mul_assoc, he]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp only [peakonHamiltonianGradP_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hP_sum, hG_sum]
  have hcancel : ∀ m : Fin (N + 1),
      (∑ j : Fin (N + 1), realSign (q t j - q t m) * Real.exp (-|q t j - q t m|)) +
        (∑ k : Fin N, (E k / (1 - E k)) *
          (Real.exp (-|q t k.succ - q t m|) - Real.exp (-|q t k.castSucc - q t m|))) = 0 := by
    intro m
    let A : Fin (N + 1) → ℝ := fun j ↦ Real.exp (-|q t j - q t m|)
    have hsign_eq : ∀ j : Fin (N + 1),
        realSign (q t j - q t m) * A j =
          if j < m then -A j else if m < j then A j else 0 := by
      intro j
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          realSign_of_neg (sub_neg.mpr (hq hlt))]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), sub_self, realSign_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.asymm),
          ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
          realSign_of_pos (sub_pos.mpr (hq hgt)), one_mul]
    have hgap_eq : ∀ k : Fin N,
        (E k / (1 - E k)) * (A k.succ - A k.castSucc) =
          if k.succ ≤ m then A k.castSucc else -A k.succ := by
      intro k
      have hEk_def : E k = Real.exp (q t k.castSucc - q t k.succ) := by
        dsimp only [E]
        rw [abs_of_neg (sub_neg.mpr (hq k.castSucc_lt_succ))]
        congr 1; ring
      have hE_ne : 1 - E k ≠ 0 := (hE_gap k).ne'
      rcases le_or_gt k.succ m with hle | hlt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        have hk1 : q t k.succ ≤ q t m := hq.monotone hle
        have hk0 : q t k.castSucc ≤ q t m := hq.monotone (k.castSucc_lt_succ.le.trans hle)
        have hA1 : A k.succ = Real.exp (q t k.succ - q t m) := by
          dsimp only [A]
          rw [abs_of_nonpos (sub_nonpos.mpr hk1)]; congr 1; ring
        have hA0 : A k.castSucc = Real.exp (q t k.castSucc - q t m) := by
          dsimp only [A]
          rw [abs_of_nonpos (sub_nonpos.mpr hk0)]; congr 1; ring
        have hsplit : A k.castSucc = E k * A k.succ := by
          rw [hA0, hA1, hEk_def, ← Real.exp_add]
          congr 1; ring
        rw [hsplit]
        field_simp [hE_ne]
      · have hnot : ¬(k.succ ≤ m) := not_le.mpr hlt
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        have hmk : m ≤ k.castSucc := by
          change m.val ≤ k.val
          have hlt' : m.val < k.val + 1 := hlt
          omega
        have hm0 : q t m ≤ q t k.castSucc := hq.monotone hmk
        have hm1 : q t m ≤ q t k.succ := hq.monotone (hmk.trans k.castSucc_lt_succ.le)
        have hA0 : A k.castSucc = Real.exp (q t m - q t k.castSucc) := by
          dsimp only [A]
          rw [abs_of_nonneg (sub_nonneg.mpr hm0)]; congr 1; ring
        have hA1 : A k.succ = Real.exp (q t m - q t k.succ) := by
          dsimp only [A]
          rw [abs_of_nonneg (sub_nonneg.mpr hm1)]; congr 1; ring
        have hsplit : A k.succ = E k * A k.castSucc := by
          rw [hA1, hA0, hEk_def, ← Real.exp_add]
          congr 1; ring
        rw [hsplit]
        field_simp [hE_ne]
        ring
    change (∑ j : Fin (N + 1), realSign (q t j - q t m) * A j) +
        (∑ k : Fin N, (E k / (1 - E k)) * (A k.succ - A k.castSucc)) = 0
    simp_rw [hsign_eq, hgap_eq]
    exact sum_sign_add_gap_eq_zero N m A
  calc
    ((b - 1) * Pprod * ∑ m : Fin (N + 1), p t m *
        ∑ j : Fin (N + 1), realSign (q t j - q t m) * Real.exp (-|q t j - q t m|)) * Gprod +
      Pprod * ((b - 1) * Gprod * ∑ m : Fin (N + 1), p t m *
        ∑ k : Fin N, (E k / (1 - E k)) *
          (Real.exp (-|q t k.succ - q t m|) - Real.exp (-|q t k.castSucc - q t m|)))
      = (b - 1) * Pprod * Gprod * ∑ m : Fin (N + 1), p t m *
          ((∑ j : Fin (N + 1), realSign (q t j - q t m) * Real.exp (-|q t j - q t m|)) +
            (∑ k : Fin N, (E k / (1 - E k)) *
              (Real.exp (-|q t k.succ - q t m|) - Real.exp (-|q t k.castSucc - q t m|)))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          ring
    _ = 0 := by simp only [hcancel, mul_zero, Finset.sum_const_zero]

/-- **Two-body ($N = 2$) conservation of $P = p_1 p_2 (1 - e^{-|q_1 - q_2|})^{b-1}$**: for two
ordered peakons $q_1(t) < q_2(t)$, the product integral $P$ has zero time derivative along any
solution of the peakon ODE system. -/
theorem hasDerivWithinAt_peakonProductIntegral_two_eq_zero {b : ℝ}
    {q p : ℝ → Fin 2 → ℝ} {S : Set ℝ} (hsol : IsPeakonODESol b q p S)
    {t : ℝ} (ht : t ∈ S) (hq : q t 0 < q t 1) :
    HasDerivWithinAt (fun s ↦ peakonProductIntegral b (q s) (p s)) 0 S t :=
  hasDerivWithinAt_peakonProductIntegral_eq_zero hsol ht
    (Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ ↦ by
      have : i = 0 := by omega
      subst this
      exact hq)

/-- **Non-vacuity witness ($N = 1$, arbitrary $b$)**: for any wave speed $c \in \mathbb{R}$,
initial position $q_0 \in \mathbb{R}$, and parameter $b \in \mathbb{R}$, the travelling 1-peakon
$(q_1(t), p_1(t)) = (q_0 + c t, c)$ solves `IsPeakonODESol b` globally on $\mathbb{R}$, with
conserved integrals $H = c$ and $P = c$. -/
theorem isPeakonODESol_one (b c q₀ : ℝ) :
    let q : ℝ → Fin 1 → ℝ := fun t _ ↦ q₀ + c * t
    let p : ℝ → Fin 1 → ℝ := fun _ _ ↦ c
    IsPeakonODESol b q p Set.univ ∧
      (∀ t : ℝ, peakonTotalMomentum (p t) = c) ∧
      (∀ t : ℝ, peakonProductIntegral b (q t) (p t) = c) := by
  intro q p
  refine ⟨fun t _ j ↦ ?_, fun _ ↦ by simp [p], fun _ ↦ by simp [p]⟩
  have hqp : peakonHamiltonianGradP (q t) (p t) j = c := by
    simp [q, p]
  have hqq : peakonHamiltonianGradQ (q t) (p t) j = 0 := by
    simp [q, p]
  refine ⟨?_, ?_⟩
  · rw [hqp]
    have hd : HasDerivAt (fun s : ℝ ↦ q₀ + c * s) c t :=
      ((hasDerivAt_const t q₀).add ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  · rw [hqq, mul_zero]
    exact (hasDerivAt_const t c).hasDerivWithinAt

/-- **Two-body strictly-ordered non-vacuity witness ($N = 2, b = 1$)**: for any amplitude
$c \in \mathbb{R}$, initial offset $a \in \mathbb{R}$, and spacing $L > 0$, setting
$v = c (1 + e^{-L})$, $q(t) = (a + v t, a + L + v t)$, and $p(t) = (c, c)$ yields a strictly
ordered global solution of `IsPeakonODESol 1` on $\mathbb{R}$, jointly satisfying
`hasDerivWithinAt_peakonProductIntegral_two_eq_zero` with nonzero amplitudes when $c \ne 0$. -/
theorem isPeakonODESol_two_bOne (c a : ℝ) {L : ℝ} (hL : 0 < L) :
    let v : ℝ := c * (1 + Real.exp (-L))
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![a + v * t, a + L + v * t]
    let p : ℝ → Fin 2 → ℝ := fun _ ↦ ![c, c]
    IsPeakonODESol 1 q p Set.univ ∧
      (∀ t : ℝ, q t 0 < q t 1) ∧
      (∀ t : ℝ, peakonTotalMomentum (p t) = 2 * c) ∧
      (∀ t : ℝ, peakonProductIntegral 1 (q t) (p t) = c ^ 2) := by
  intro v q p
  refine ⟨fun t _ j ↦ ?_, fun t ↦ by dsimp [q]; linarith,
    fun t ↦ by simp [p]; ring, fun t ↦ by simp [p]; ring⟩
  have hgap : ∀ s : ℝ, |q s 0 - q s 1| = L := fun s ↦ by
    dsimp [q]
    rw [show a + v * s - (a + L + v * s) = -L by ring, abs_neg, abs_of_pos hL]
  fin_cases j
  · have hqp : peakonHamiltonianGradP (q t) (p t) 0 = v := by
      rw [peakonHamiltonianGradP_def, Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero,
        neg_zero, Real.exp_zero, mul_one, hgap t]
      dsimp only [v]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ q s 0) v t := by
      dsimp only [q, Matrix.cons_val_zero]
      exact ((hasDerivAt_const t a).add ((hasDerivAt_id' t).const_mul v)).congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · change HasDerivWithinAt (fun s ↦ q s 0) (peakonHamiltonianGradP (q t) (p t) 0) Set.univ t
      rw [hqp]
      exact hd.hasDerivWithinAt
    · change HasDerivWithinAt (fun s ↦ p s 0)
        (-(1 - 1) * peakonHamiltonianGradQ (q t) (p t) 0) Set.univ t
      rw [show -(1 - 1 : ℝ) * peakonHamiltonianGradQ (q t) (p t) 0 = 0 by ring]
      exact (hasDerivAt_const t c).hasDerivWithinAt
  · have hqp : peakonHamiltonianGradP (q t) (p t) 1 = v := by
      rw [peakonHamiltonianGradP_def, Fin.sum_univ_two]
      have hgap10 : |q t 1 - q t 0| = L := by rw [abs_sub_comm, hgap t]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero,
        neg_zero, Real.exp_zero, mul_one, hgap10]
      dsimp only [v]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ q s 1) v t := by
      dsimp only [q, Matrix.cons_val_one, Matrix.head_cons]
      exact ((hasDerivAt_const t (a + L)).add ((hasDerivAt_id' t).const_mul v)).congr_deriv
        (by ring)
    refine ⟨?_, ?_⟩
    · change HasDerivWithinAt (fun s ↦ q s 1) (peakonHamiltonianGradP (q t) (p t) 1) Set.univ t
      rw [hqp]
      exact hd.hasDerivWithinAt
    · change HasDerivWithinAt (fun s ↦ p s 1)
        (-(1 - 1) * peakonHamiltonianGradQ (q t) (p t) 1) Set.univ t
      rw [show -(1 - 1 : ℝ) * peakonHamiltonianGradQ (q t) (p t) 1 = 0 by ring]
      exact (hasDerivAt_const t c).hasDerivWithinAt

end Papers.arxiv_2201_00265

end
