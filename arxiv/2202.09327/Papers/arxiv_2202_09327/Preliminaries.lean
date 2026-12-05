module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milen Ivanov, Nadia Zlateva, "Hadamard
   Inverse Function Theorem Proved by Variational Analysis", arXiv:2202.09327v1,
   https://arxiv.org/abs/2202.09327v1, DOI: https://doi.org/10.55630/serdica.2023.49.97-106.
===
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Analytic and Variational Preliminaries for Hadamard's Theorem

This module formalizes the preliminary results in Banach spaces used in the variational proof of
Hadamard's global inverse function theorem: the local $C^1$ inverse function theorem, uniform
first-order Taylor remainder bounds on compact sets, norm-to-norm continuity of operator
inversion, and the Ekeland--Temam variational iteration lemma.

## Main declarations

- `Papers.arxiv_2202_09327.classical_inverse_function`: local $C^1$ inverse function theorem
  around a point with invertible Fréchet derivative.
- `Papers.arxiv_2202_09327.uniform_taylor_on_compact`: uniform $o(t)$ Taylor remainder bound
  for $C^1$ maps on compact base sets and bounded directions.
- `Papers.arxiv_2202_09327.continuousAt_ringInverse_operator`: norm-to-norm continuity of the
  operator inverse near an invertible bounded linear operator.
- `Papers.arxiv_2202_09327.ekeland_temam_iteration`: existence of a zero of a lower
  semicontinuous extended-nonnegative functional admitting strict linear-rate descent steps.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:prelim}`):
  `classical_inverse_function` (`\label{thm:inverse-classical}`, `\label{eq:inv-der}`),
  `uniform_taylor_on_compact` (`\label{lem:uniform-on-compact}`),
  `continuousAt_ringInverse_operator` (`\label{lem:cont-1}`), and
  `ekeland_temam_iteration` (`\label{lem-ek-tem}`, `\label{eq:nu-def}`, `\label{eq:x-n+1-def}`,
  `\label{vuh}`).
-/

public section

namespace Papers.arxiv_2202_09327

open Filter Metric Set Topology
open scoped ENNReal Pointwise

section LocalInverse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If a bounded linear operator `A : X →L[ℝ] X` on a Banach space is a unit, it upgrades to a
continuous linear equivalence whose inverse has underlying linear map `Ring.inverse A`. -/
noncomputable def continuousLinearEquivOfIsUnit {A : X →L[ℝ] X} (hA : IsUnit A) :
    X ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective A
    (by
      rcases hA with ⟨u, rfl⟩
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have h1 : (↑(u⁻¹ * u) : X →L[ℝ] X) x = (↑(u⁻¹ * u) : X →L[ℝ] X) y := by
        rw [Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply]
        exact congrArg (↑u⁻¹ : X →L[ℝ] X) hxy
      simpa using h1)
    (by
      rcases hA with ⟨u, rfl⟩
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨(↑u⁻¹ : X →L[ℝ] X) y, ?_⟩
      have h1 : (↑(u * u⁻¹) : X →L[ℝ] X) y = y := by rw [mul_inv_cancel]; rfl
      rw [Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1
      exact h1)

@[simp]
theorem coe_continuousLinearEquivOfIsUnit {A : X →L[ℝ] X} (hA : IsUnit A) :
    (continuousLinearEquivOfIsUnit hA : X →L[ℝ] X) = A := by
  ext x
  rfl

@[simp]
theorem coe_symm_continuousLinearEquivOfIsUnit {A : X →L[ℝ] X} (hA : IsUnit A) :
    ((continuousLinearEquivOfIsUnit hA).symm : X →L[ℝ] X) = Ring.inverse A := by
  rcases hA with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  ext y
  apply (continuousLinearEquivOfIsUnit u.isUnit).injective
  change (continuousLinearEquivOfIsUnit u.isUnit)
      ((continuousLinearEquivOfIsUnit u.isUnit).symm y) =
    (u : X →L[ℝ] X) ((↑u⁻¹ : X →L[ℝ] X) y)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h1 : (↑(u * u⁻¹) : X →L[ℝ] X) y = y := by rw [mul_inv_cancel]; rfl
  rw [Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1
  exact h1.symm

/-- Classical local $C^1$ inverse function theorem in a Banach space: if `f : X → X` is $C^1$ and
its Fréchet derivative at `x₀` is invertible, then there exist `ε, δ > 0` and a local inverse
`g : X → X` on `Metric.ball (f x₀) ε` taking values in `Metric.ball x₀ δ`, unique in that ball,
which is $C^1$ on `Metric.ball (f x₀) ε` with derivative `[f'(x₀)]⁻¹` at `f x₀`. -/
theorem classical_inverse_function {f : X → X} (hf : ContDiff ℝ 1 f) {x₀ : X}
    (hinv : IsUnit (fderiv ℝ f x₀)) :
    ∃ (ε δ : ℝ) (g : X → X), 0 < ε ∧ 0 < δ ∧
      (∀ y ∈ Metric.ball (f x₀) ε, g y ∈ Metric.ball x₀ δ ∧ f (g y) = y) ∧
      (∀ y ∈ Metric.ball (f x₀) ε, ∀ x ∈ Metric.ball x₀ δ, f x = y → x = g y) ∧
      (∀ y ∈ Metric.ball (f x₀) ε, ContDiffAt ℝ 1 g y) ∧
      fderiv ℝ g (f x₀) = Ring.inverse (fderiv ℝ f x₀) := by
  let e₀ : X ≃L[ℝ] X := continuousLinearEquivOfIsUnit hinv
  have hf' : HasFDerivAt f (e₀ : X →L[ℝ] X) x₀ :=
    (hf.differentiable one_ne_zero x₀).hasFDerivAt
  let φ : OpenPartialHomeomorph X X :=
    hf.contDiffAt.toOpenPartialHomeomorph f hf' one_ne_zero
  have hx₀_src : x₀ ∈ φ.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have hfx₀_tgt : f x₀ ∈ φ.target :=
    hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp φ.open_source x₀ hx₀_src
  have hsymm_cont : ContinuousAt φ.symm (f x₀) := φ.continuousAt_symm hfx₀_tgt
  have hsymm_eq : φ.symm (f x₀) = x₀ := φ.left_inv hx₀_src
  have hball : Metric.ball x₀ δ ∈ 𝓝 (φ.symm (f x₀)) := by
    rw [hsymm_eq]
    exact Metric.ball_mem_nhds x₀ hδ_pos
  have hunit_nhds : {y : X | IsUnit (fderiv ℝ f (φ.symm y))} ∈ 𝓝 (f x₀) := by
    have hcont_comp : ContinuousAt (fun y => fderiv ℝ f (φ.symm y)) (f x₀) :=
      ((hf.continuous_fderiv one_ne_zero).continuousAt (x := φ.symm (f x₀))).comp hsymm_cont
    have hunit0 : IsUnit (fderiv ℝ f (φ.symm (f x₀))) := by
      rw [hsymm_eq]
      exact hinv
    exact hcont_comp.preimage_mem_nhds (Units.isOpen.mem_nhds hunit0)
  have h_nhds :
      φ.target ∩ (φ.symm ⁻¹' Metric.ball x₀ δ ∩ {y : X | IsUnit (fderiv ℝ f (φ.symm y))}) ∈
        𝓝 (f x₀) :=
    Filter.inter_mem (φ.open_target.mem_nhds hfx₀_tgt)
      (Filter.inter_mem (hsymm_cont.preimage_mem_nhds hball) hunit_nhds)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  refine ⟨ε, δ, φ.symm, hε_pos, hδ_pos, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy' := hε_sub hy
    refine ⟨hy'.2.1, ?_⟩
    simpa [φ] using φ.right_inv hy'.1
  · intro y hy x hx hfx
    have hy' := hε_sub hy
    have hx_src : x ∈ φ.source := hδ_sub hx
    have h_eq : φ x = φ (φ.symm y) := by
      change f x = φ (φ.symm y)
      rw [hfx, φ.right_inv hy'.1]
    exact φ.injOn hx_src (φ.map_target hy'.1) h_eq
  · intro y hy
    have hy_tgt : y ∈ φ.target := (hε_sub hy).1
    have hy_unit : IsUnit (fderiv ℝ f (φ.symm y)) := (hε_sub hy).2.2
    let ey : X ≃L[ℝ] X := continuousLinearEquivOfIsUnit hy_unit
    have h_diff_y : HasFDerivAt (φ : X → X) (ey : X →L[ℝ] X) (φ.symm y) :=
      (hf.differentiable one_ne_zero (φ.symm y)).hasFDerivAt
    have h_eq_y : f (φ.symm y) = y := φ.right_inv hy_tgt
    exact φ.contDiffAt_symm hy_tgt h_diff_y (h_eq_y.symm ▸ hf.contDiffAt)
  · have h_fderiv : HasFDerivAt (φ.symm : X → X) (e₀.symm : X →L[ℝ] X) (f x₀) :=
      (hf.contDiffAt.hasStrictFDerivAt hf' one_ne_zero).to_localInverse.hasFDerivAt
    rw [h_fderiv.fderiv]
    exact coe_symm_continuousLinearEquivOfIsUnit hinv

end LocalInverse

section UniformTaylor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_uniform_fderiv_oscillation {f : X → X} (hf : ContDiff ℝ 1 f)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ z : X, ‖z - x‖ < δ → ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩
  have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let δfun : X → ℝ := fun c => Classical.choose
    (Metric.continuousAt_iff.mp (hcont.continuousAt (x := c)) (ε / 2) (half_pos hε))
  have hδpos : ∀ c : X, 0 < δfun c := fun c =>
    (Classical.choose_spec
      (Metric.continuousAt_iff.mp (hcont.continuousAt (x := c)) (ε / 2) (half_pos hε))).1
  have hδspec : ∀ c z : X, dist z c < δfun c → dist (fderiv ℝ f z) (fderiv ℝ f c) < ε / 2 :=
    fun c => (Classical.choose_spec
      (Metric.continuousAt_iff.mp (hcont.continuousAt (x := c)) (ε / 2) (half_pos hε))).2
  have hcover : K ⊆ ⋃ x ∈ K, Metric.ball x (δfun x / 2) := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hδpos x))⟩
  obtain ⟨sf, _, hsf_fin, hscover⟩ := hK.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcover
  let sfin : Finset X := hsf_fin.toFinset
  have hsfne : sfin.Nonempty := by
    rcases hKne with ⟨x₀, hx₀⟩
    obtain ⟨c, hcs, _⟩ := Set.mem_iUnion₂.mp (hscover hx₀)
    exact ⟨c, hsf_fin.mem_toFinset.mpr hcs⟩
  refine ⟨sfin.inf' hsfne (fun c => δfun c / 2),
    (Finset.lt_inf'_iff hsfne).mpr fun c _ => half_pos (hδpos c), ?_⟩
  intro x hx z hz
  obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hscover hx)
  have hδc : sfin.inf' hsfne (fun c => δfun c / 2) ≤ δfun c / 2 :=
    Finset.inf'_le (fun c => δfun c / 2) (hsf_fin.mem_toFinset.mpr hcs)
  rw [Metric.mem_ball, dist_eq_norm] at hxc
  have hzc : dist z c < δfun c := by
    rw [dist_eq_norm]
    calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < sfin.inf' hsfne (fun c => δfun c / 2) + δfun c / 2 := add_lt_add hz hxc
      _ ≤ δfun c / 2 + δfun c / 2 := add_le_add hδc le_rfl
      _ = δfun c := add_halves _
  have hxc_dist : dist x c < δfun c / 2 := by
    rw [dist_eq_norm]
    exact hxc
  have h1 : ‖fderiv ℝ f z - fderiv ℝ f c‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδspec c z hzc
  have h2 : ‖fderiv ℝ f x - fderiv ℝ f c‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδspec c x (lt_trans hxc_dist (half_lt_self (hδpos c)))
  calc ‖fderiv ℝ f z - fderiv ℝ f x‖
      = ‖(fderiv ℝ f z - fderiv ℝ f c) - (fderiv ℝ f x - fderiv ℝ f c)‖ := by abel_nf
    _ ≤ ‖fderiv ℝ f z - fderiv ℝ f c‖ + ‖fderiv ℝ f x - fderiv ℝ f c‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma norm_sub_fderiv_le_of_fderiv_bound {f : X → X} (hf : ContDiff ℝ 1 f)
    {x h : X} {r t C : ℝ} (hr : 0 < r) (hh : h ∈ r • Metric.closedBall (0 : X) 1)
    (hC : ∀ z ∈ Metric.closedBall x (|t| * r), ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C) :
    ‖f (x + t • h) - f x - t • fderiv ℝ f x h‖ ≤ C * (|t| * r) := by
  rcases Set.mem_smul_set.mp hh with ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hth_norm : ‖t • (r • u)‖ ≤ |t| * r := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hr.le]
    calc |t| * (r * ‖u‖) ≤ |t| * (r * 1) := by gcongr
      _ = |t| * r := by ring
  let g : X → X := fun z => f z - fderiv ℝ f x z
  have hg_diff : ∀ z ∈ Metric.closedBall x (|t| * r),
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f x) (Metric.closedBall x (|t| * r)) z :=
    fun z _ => ((hf.differentiable one_ne_zero z).hasFDerivAt.sub
      (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hx_mem : x ∈ Metric.closedBall x (|t| * r) :=
    Metric.mem_closedBall_self (by positivity)
  have hxth_mem : x + t • (r • u) ∈ Metric.closedBall x (|t| * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hth_norm
  have hmvt := (convex_closedBall x (|t| * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_diff hC hx_mem hxth_mem
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC x hx_mem)
  have h_eq : g (x + t • (r • u)) - g x =
      f (x + t • (r • u)) - f x - t • fderiv ℝ f x (r • u) := by
    simp only [g, map_add, map_smul]
    abel
  rw [h_eq, add_sub_cancel_left] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left hth_norm hC0)

/-- The set of first-order Taylor remainder norms `‖f (x + t • h) - f x - t • fderiv ℝ f x h‖`
as `x` ranges over `K` and `h` ranges over `r • Metric.closedBall 0 1`. -/
def taylorRemainderSet (f : X → X) (K : Set X) (r t : ℝ) : Set ℝ :=
  {v : ℝ | ∃ x ∈ K, ∃ h ∈ r • Metric.closedBall (0 : X) 1,
    v = ‖f (x + t • h) - f x - t • fderiv ℝ f x h‖}

/-- Uniform first-order Taylor remainder lemma on compact sets: if `f : X → X` is $C^1$,
`K ⊆ X` is compact, and `r > 0`, then there exists `α : ℝ → ℝ` with `α t → 0` as `t → 0` such
that for every `t : ℝ`,
`sSup {‖f (x + t • h) - f x - t • fderiv ℝ f x h‖ | x ∈ K, h ∈ r • closedBall 0 1} ≤ α t * t`.
Moreover, for all `t` sufficiently close to `0`, every individual remainder on `K × r • B_X`
is bounded by `α t * t`. -/
theorem uniform_taylor_on_compact {f : X → X} (hf : ContDiff ℝ 1 f)
    {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ → ℝ, Tendsto α (𝓝 0) (𝓝 0) ∧
      (∀ t : ℝ, sSup (taylorRemainderSet f K r t) ≤ α t * t) ∧
      (∀ᶠ t in 𝓝 0, BddAbove (taylorRemainderSet f K r t) ∧
        ∀ x ∈ K, ∀ h ∈ r • Metric.closedBall (0 : X) 1,
          ‖f (x + t • h) - f x - t • fderiv ℝ f x h‖ ≤ α t * t) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_uniform_fderiv_oscillation hf hK zero_lt_one
  let α : ℝ → ℝ := fun t =>
    if t = 0 then 0
    else (if 0 ≤ t then 1 else -1) * (sSup (taylorRemainderSet f K r t) / |t|)
  have h_sSup_nonneg : ∀ t : ℝ, 0 ≤ sSup (taylorRemainderSet f K r t) := by
    intro t
    rcases (taylorRemainderSet f K r t).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
    · simp [hemp]
    · by_cases hbdd : BddAbove (taylorRemainderSet f K r t)
      · rcases hv with ⟨x, hx, h, hh, rfl⟩
        exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨x, hx, h, hh, rfl⟩)
      · exact (Real.sSup_of_not_bddAbove hbdd).ge
  have h_alpha_mul : ∀ t : ℝ, sSup (taylorRemainderSet f K r t) = α t * t := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      have hsub : taylorRemainderSet f K r 0 ⊆ {0} := by
        rintro v ⟨x, _, h, _, rfl⟩
        simp
      have hle : sSup (taylorRemainderSet f K r 0) ≤ 0 := by
        rcases (taylorRemainderSet f K r 0).eq_empty_or_nonempty with hemp | hne
        · simp [hemp]
        · exact csSup_le hne fun v hv => le_of_eq (Set.mem_singleton_iff.mp (hsub hv))
      simp [α, le_antisymm hle (h_sSup_nonneg 0)]
    · have hαt : α t = (if 0 ≤ t then 1 else -1) * (sSup (taylorRemainderSet f K r t) / |t|) :=
        ite_eq_right_iff.mpr (fun h => False.elim (ht0 h))
      rw [hαt]
      by_cases hpos : 0 ≤ t
      · have habs : |t| = t := abs_of_nonneg hpos
        have hsign : (if 0 ≤ t then (1 : ℝ) else -1) = 1 :=
          ite_eq_left_iff.mpr (fun h => False.elim (h hpos))
        rw [hsign, one_mul, habs]
        exact (div_mul_cancel₀ _ ht0).symm
      · have hneg : t < 0 := lt_of_not_ge hpos
        have habs : |t| = -t := abs_of_neg hneg
        have hsign : (if 0 ≤ t then (1 : ℝ) else -1) = -1 :=
          ite_eq_right_iff.mpr (fun h => False.elim (hpos h))
        rw [hsign, habs]
        calc sSup (taylorRemainderSet f K r t)
            = (sSup (taylorRemainderSet f K r t) / (-t)) * (-t) :=
              (div_mul_cancel₀ _ (neg_ne_zero.mpr ht0)).symm
          _ = -1 * (sSup (taylorRemainderSet f K r t) / (-t)) * t := by ring
  refine ⟨α, ?_, fun t => (h_alpha_mul t).le, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δε, hδε_pos, hδε⟩ :=
      exists_uniform_fderiv_oscillation hf hK (div_pos hε (mul_pos zero_lt_two hr))
    rw [Metric.eventually_nhds_iff]
    refine ⟨δε / r, div_pos hδε_pos hr, ?_⟩
    intro t ht
    rw [dist_zero_right, Real.norm_eq_abs] at ht ⊢
    have ht_lt_δε : |t| * r < δε := (lt_div_iff₀ hr).mp ht
    by_cases ht0 : t = 0
    · simp [α, ht0, hε]
    · have hαt : α t = (if 0 ≤ t then 1 else -1) * (sSup (taylorRemainderSet f K r t) / |t|) :=
        ite_eq_right_iff.mpr (fun h => False.elim (ht0 h))
      have habs_α : |α t| = sSup (taylorRemainderSet f K r t) / |t| := by
        rw [hαt, abs_mul]
        have hsign : |(if 0 ≤ t then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hsign, one_mul, abs_of_nonneg (div_nonneg (h_sSup_nonneg t) (abs_nonneg t))]
      rw [habs_α, div_lt_iff₀ (abs_pos.mpr ht0)]
      rcases (taylorRemainderSet f K r t).eq_empty_or_nonempty with hemp | hne
      · simp [hemp, mul_pos hε (abs_pos.mpr ht0)]
      · have hle_sup : sSup (taylorRemainderSet f K r t) ≤ (ε / (2 * r)) * (|t| * r) := by
          refine csSup_le hne ?_
          rintro v ⟨x, hx, h, hh, rfl⟩
          refine norm_sub_fderiv_le_of_fderiv_bound hf hr hh fun z hz => ?_
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          exact (hδε x hx z (lt_of_le_of_lt hz ht_lt_δε)).le
        have hr_ne : r ≠ 0 := hr.ne'
        have ht_pos : 0 < |t| := abs_pos.mpr ht0
        have heq_half : (ε / (2 * r)) * (|t| * r) = (ε / 2) * |t| := by field_simp [hr_ne]
        calc sSup (taylorRemainderSet f K r t)
            ≤ (ε / (2 * r)) * (|t| * r) := hle_sup
          _ = (ε / 2) * |t| := heq_half
          _ < ε * |t| := mul_lt_mul_of_pos_right (half_lt_self hε) ht_pos
  · rw [Metric.eventually_nhds_iff]
    refine ⟨δ₀ / r, div_pos hδ₀_pos hr, ?_⟩
    intro t ht
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    have ht_lt_δ₀ : |t| * r < δ₀ := (lt_div_iff₀ hr).mp ht
    have hbdd : BddAbove (taylorRemainderSet f K r t) := by
      refine ⟨|t| * r, ?_⟩
      rintro v ⟨x', hx', h', hh', rfl⟩
      have hosc : ∀ z ∈ Metric.closedBall x' (|t| * r),
          ‖fderiv ℝ f z - fderiv ℝ f x'‖ ≤ 1 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        exact (hδ₀ x' hx' z (lt_of_le_of_lt hz ht_lt_δ₀)).le
      simpa [one_mul] using norm_sub_fderiv_le_of_fderiv_bound hf hr hh' hosc
    refine ⟨hbdd, fun x hx h hh => ?_⟩
    calc ‖f (x + t • h) - f x - t • fderiv ℝ f x h‖
        ≤ sSup (taylorRemainderSet f K r t) := le_csSup hbdd ⟨x, hx, h, hh, rfl⟩
      _ = α t * t := h_alpha_mul t

end UniformTaylor

section OperatorInverseContinuity

variable {T : Type*} [TopologicalSpace T]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If `A : T → (X →L[ℝ] X)` is norm-to-norm continuous at `x₀` and `A x₀` is invertible, then
`A x` remains invertible for all `x` in a neighborhood of `x₀`. -/
theorem eventually_isUnit_of_continuousAt {A : T → (X →L[ℝ] X)} {x₀ : T}
    (hA : ContinuousAt A x₀) (hinv : IsUnit (A x₀)) :
    ∀ᶠ x in 𝓝 x₀, IsUnit (A x) :=
  hA.preimage_mem_nhds (Units.isOpen.mem_nhds hinv)

/-- Norm-to-norm continuity of bounded linear operator inversion: if `A : T → (X →L[ℝ] X)` is
continuous at `x₀` and `A x₀` is invertible, then `x ↦ Ring.inverse (A x)` is continuous at
`x₀`. -/
theorem continuousAt_ringInverse_operator {A : T → (X →L[ℝ] X)} {x₀ : T}
    (hA : ContinuousAt A x₀) (hinv : IsUnit (A x₀)) :
    ContinuousAt (fun x => Ring.inverse (A x)) x₀ := by
  rcases hinv with ⟨u, hu⟩
  have hcont : ContinuousAt Ring.inverse (A x₀) := hu ▸ NormedRing.inverse_continuousAt u
  exact hcont.comp hA

end OperatorInverseContinuity

section EkelandTemam

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def descentSet (μ : X → ℝ≥0∞) (r : ℝ) (x : X) : Set X :=
  {z : X | μ z + ENNReal.ofReal (r * ‖z - x‖) < μ x}

private noncomputable def supRadius (μ : X → ℝ≥0∞) (r : ℝ) (x : X) : ℝ :=
  sSup ((fun z => ‖z - x‖) '' descentSet μ r x)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma descentSet_nonempty {μ : X → ℝ≥0∞} {r : ℝ}
    (hstep : ∀ x : X, 0 < μ x → μ x < ⊤ →
      ∃ y : X, μ y + ENNReal.ofReal (r * ‖y - x‖) < μ x)
    {x : X} (hpos : 0 < μ x) (hfin : μ x < ⊤) :
    (descentSet μ r x).Nonempty :=
  hstep x hpos hfin

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma supRadius_bddAbove {μ : X → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    {x : X} (hfin : μ x < ⊤) :
    BddAbove ((fun z => ‖z - x‖) '' descentSet μ r x) := by
  refine ⟨(μ x).toReal / r, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [le_div_iff₀ hr, mul_comm]
  have hle : ENNReal.ofReal (r * ‖z - x‖) ≤ μ x :=
    le_trans le_add_self hz.le
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma supRadius_pos {μ : X → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hstep : ∀ x : X, 0 < μ x → μ x < ⊤ →
      ∃ y : X, μ y + ENNReal.ofReal (r * ‖y - x‖) < μ x)
    {x : X} (hpos : 0 < μ x) (hfin : μ x < ⊤) :
    0 < supRadius μ r x := by
  obtain ⟨y, hy⟩ := descentSet_nonempty hstep hpos hfin
  have hy_ne : y ≠ x := by
    rintro rfl
    simp [descentSet] at hy
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
  exact lt_of_lt_of_le hnorm_pos
    (le_csSup (supRadius_bddAbove hr hfin) ⟨y, hy, rfl⟩)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma exists_descent_next {μ : X → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hstep : ∀ x : X, 0 < μ x → μ x < ⊤ →
      ∃ y : X, μ y + ENNReal.ofReal (r * ‖y - x‖) < μ x)
    {x : X} (hpos : 0 < μ x) (hfin : μ x < ⊤) :
    ∃ y ∈ descentSet μ r x, supRadius μ r x / 2 < ‖y - x‖ := by
  have hν_pos : 0 < supRadius μ r x := supRadius_pos hr hstep hpos hfin
  have hne : ((fun z => ‖z - x‖) '' descentSet μ r x).Nonempty :=
    (descentSet_nonempty hstep hpos hfin).image _
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hne (half_lt_self hν_pos)
  exact ⟨y, hy, hy_gt⟩

omit [NormedSpace ℝ X] in
/-- Ekeland--Temam variational iteration lemma: let `μ : X → ℝ≥0∞` be lower semicontinuous on a
Banach space `X`, and suppose there exists `r > 0` such that whenever `0 < μ x < ⊤`, there is
`y : X` with `μ y + r * ‖y - x‖ < μ x`. Then for every `x₀` with `μ x₀ ≠ ⊤`, there exists
`y : X` such that `μ y = 0` and `r * ‖y - x₀‖ ≤ μ x₀`. -/
theorem ekeland_temam_iteration {μ : X → ℝ≥0∞} (hμ : LowerSemicontinuous μ)
    {r : ℝ} (hr : 0 < r)
    (hstep : ∀ x : X, 0 < μ x → μ x < ⊤ →
      ∃ y : X, μ y + ENNReal.ofReal (r * ‖y - x‖) < μ x)
    {x₀ : X} (hx₀ : μ x₀ ≠ ⊤) :
    ∃ y : X, μ y = 0 ∧ ENNReal.ofReal (r * ‖y - x₀‖) ≤ μ x₀ := by
  classical
  let next : X → X := fun x =>
    if h : 0 < μ x ∧ μ x < ⊤ then
      Classical.choose (exists_descent_next hr hstep h.1 h.2)
    else x
  let seq : ℕ → X := Nat.rec x₀ (fun _ xn => next xn)
  have hstep_seq : ∀ n : ℕ,
      μ (seq (n + 1)) + ENNReal.ofReal (r * ‖seq (n + 1) - seq n‖) ≤ μ (seq n) := by
    intro n
    change μ (next (seq n)) + ENNReal.ofReal (r * ‖next (seq n) - seq n‖) ≤ μ (seq n)
    by_cases h : 0 < μ (seq n) ∧ μ (seq n) < ⊤
    · have hnext : next (seq n) = Classical.choose (exists_descent_next hr hstep h.1 h.2) :=
        dite_eq_left h
      rw [hnext]
      exact (Classical.choose_spec (exists_descent_next hr hstep h.1 h.2)).1.le
    · have hnext : next (seq n) = seq n :=
        dite_eq_right h
      simp [hnext]
  have hmono : Antitone (fun n => μ (seq n)) :=
    antitone_nat_of_succ_le fun n => le_trans le_self_add (hstep_seq n)
  have hfin_seq : ∀ n : ℕ, μ (seq n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hx₀ (hmono (Nat.zero_le n))
  have hreal_step : ∀ n : ℕ,
      r * ‖seq (n + 1) - seq n‖ ≤ (μ (seq n)).toReal - (μ (seq (n + 1))).toReal := by
    intro n
    have h1 := hstep_seq n
    have h2 : (μ (seq (n + 1)) + ENNReal.ofReal (r * ‖seq (n + 1) - seq n‖)).toReal ≤
        (μ (seq n)).toReal :=
      (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hfin_seq (n + 1), ENNReal.ofReal_ne_top⟩)
        (hfin_seq n)).mpr h1
    rw [ENNReal.toReal_add (hfin_seq (n + 1)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
    linarith
  have hsum_bound : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ‖seq (i + 1) - seq i‖ ≤ (μ x₀).toReal / r := by
    intro n
    rw [le_div_iff₀ hr, mul_comm, Finset.mul_sum]
    calc ∑ i ∈ Finset.range n, r * ‖seq (i + 1) - seq i‖
        ≤ ∑ i ∈ Finset.range n, ((μ (seq i)).toReal - (μ (seq (i + 1))).toReal) :=
          Finset.sum_le_sum fun i _ => hreal_step i
      _ = (μ (seq 0)).toReal - (μ (seq n)).toReal := Finset.sum_range_sub' _ n
      _ ≤ (μ x₀).toReal := sub_le_self _ ENNReal.toReal_nonneg
  have hdist_x₀ : ∀ n : ℕ, r * ‖seq n - x₀‖ ≤ (μ x₀).toReal := by
    intro n
    have htri : ‖seq n - x₀‖ ≤ ∑ i ∈ Finset.range n, ‖seq (i + 1) - seq i‖ := by
      induction n with
      | zero => simp [seq]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        calc ‖seq (k + 1) - x₀‖
            = ‖(seq k - x₀) + (seq (k + 1) - seq k)‖ := by abel_nf
          _ ≤ ‖seq k - x₀‖ + ‖seq (k + 1) - seq k‖ := norm_add_le _ _
          _ ≤ (∑ i ∈ Finset.range k, ‖seq (i + 1) - seq i‖) + ‖seq (k + 1) - seq k‖ :=
            add_le_add ih le_rfl
    calc r * ‖seq n - x₀‖
        ≤ r * ∑ i ∈ Finset.range n, ‖seq (i + 1) - seq i‖ :=
          mul_le_mul_of_nonneg_left htri hr.le
      _ ≤ r * ((μ x₀).toReal / r) :=
          mul_le_mul_of_nonneg_left (hsum_bound n) hr.le
      _ = (μ x₀).toReal := mul_div_cancel₀ _ hr.ne'
  have hsummable : Summable (fun i => dist (seq i) (seq (i + 1))) := by
    have hs : Summable (fun i => ‖seq (i + 1) - seq i‖) :=
      summable_of_sum_range_le (fun _ => norm_nonneg _) hsum_bound
    refine hs.congr fun i => ?_
    rw [dist_comm, dist_eq_norm]
  have hcauchy : CauchySeq seq := cauchySeq_of_summable_dist hsummable
  obtain ⟨xbar, hxbar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxbar_dist : ENNReal.ofReal (r * ‖xbar - x₀‖) ≤ μ x₀ := by
    refine (ENNReal.ofReal_le_iff_le_toReal hx₀).mpr ?_
    have hlim_norm : Tendsto (fun n => r * ‖seq n - x₀‖) atTop (𝓝 (r * ‖xbar - x₀‖)) :=
      tendsto_const_nhds.mul (hxbar_lim.sub tendsto_const_nhds).norm
    exact le_of_tendsto' hlim_norm hdist_x₀
  have hdiff_lim : Tendsto (fun n => ‖seq (n + 1) - seq n‖) atTop (𝓝 0) := by
    simpa using ((hxbar_lim.comp (tendsto_add_atTop_nat 1)).sub hxbar_lim).norm
  have h2diff_lim : Tendsto (fun n => 2 * ‖seq (n + 1) - seq n‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hdiff_lim
  have hν_lim : Tendsto (fun n => supRadius μ r (seq n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2diff_lim
      (fun n => ?_) (fun n => ?_)
    · by_cases h : 0 < μ (seq n) ∧ μ (seq n) < ⊤
      · exact (supRadius_pos hr hstep h.1 h.2).le
      · have hemp : descentSet μ r (seq n) = ∅ := by
          ext z
          simp only [descentSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          by_cases h0 : μ (seq n) = 0
          · simp [h0]
          · have htop : μ (seq n) = ⊤ := by
              push Not at h
              exact top_le_iff.mp (h (pos_iff_ne_zero.mpr h0))
            exact False.elim (hfin_seq n htop)
        simp [supRadius, hemp]
    · by_cases h : 0 < μ (seq n) ∧ μ (seq n) < ⊤
      · have hnext : next (seq n) = Classical.choose (exists_descent_next hr hstep h.1 h.2) :=
          dite_eq_left h
        have hgt : supRadius μ r (seq n) / 2 < ‖next (seq n) - seq n‖ := by
          rw [hnext]
          exact (Classical.choose_spec (exists_descent_next hr hstep h.1 h.2)).2
        change supRadius μ r (seq n) ≤ 2 * ‖next (seq n) - seq n‖
        linarith
      · have hemp : descentSet μ r (seq n) = ∅ := by
          ext z
          simp only [descentSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          by_cases h0 : μ (seq n) = 0
          · simp [h0]
          · have htop : μ (seq n) = ⊤ := by
              push Not at h
              exact top_le_iff.mp (h (pos_iff_ne_zero.mpr h0))
            exact False.elim (hfin_seq n htop)
        simp [supRadius, hemp]
  have hμ_xbar_le : μ xbar ≤ μ x₀ := by
    refine le_of_forall_lt fun c hc => ?_
    have hev : ∀ᶠ n in atTop, c < μ (seq n) := hxbar_lim.eventually (hμ xbar c hc)
    obtain ⟨n, hn⟩ := hev.exists
    exact lt_of_lt_of_le hn (hmono (Nat.zero_le n))
  refine ⟨xbar, ?_, hxbar_dist⟩
  by_contra hne0
  have hxbar_pos : 0 < μ xbar := pos_iff_ne_zero.mpr hne0
  have hxbar_fin : μ xbar < ⊤ := lt_of_le_of_lt hμ_xbar_le (lt_top_iff_ne_top.mpr hx₀)
  obtain ⟨ybar, hybar⟩ := descentSet_nonempty hstep hxbar_pos hxbar_fin
  let c : ℝ≥0∞ := μ ybar + ENNReal.ofReal (r * ‖ybar - xbar‖)
  have hc_lt : c < μ xbar := hybar
  obtain ⟨m, hm_lt⟩ := exists_between hc_lt
  have hev1 : ∀ᶠ n in atTop, m < μ (seq n) :=
    hxbar_lim.eventually (hμ xbar m hm_lt.2)
  have hcont_rhs : ContinuousAt (fun z => μ ybar + ENNReal.ofReal (r * ‖ybar - z‖)) xbar :=
    continuousAt_const.add (ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id).norm))
  have hev2 : ∀ᶠ n in atTop,
      μ ybar + ENNReal.ofReal (r * ‖ybar - seq n‖) < m :=
    hxbar_lim.eventually (hcont_rhs (Iio_mem_nhds hm_lt.1))
  have hev_mem : ∀ᶠ n in atTop, ybar ∈ descentSet μ r (seq n) := by
    filter_upwards [hev1, hev2] with n hn1 hn2
    exact lt_trans hn2 hn1
  have hev_le : ∀ᶠ n in atTop, ‖ybar - seq n‖ ≤ supRadius μ r (seq n) := by
    filter_upwards [hev_mem] with n hn
    exact le_csSup (supRadius_bddAbove hr (lt_top_iff_ne_top.mpr (hfin_seq n))) ⟨ybar, hn, rfl⟩
  have hlim_y : Tendsto (fun n => ‖ybar - seq n‖) atTop (𝓝 ‖ybar - xbar‖) :=
    (tendsto_const_nhds.sub hxbar_lim).norm
  have hnorm_zero : ‖ybar - xbar‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_y hν_lim hev_le
  have hybar_eq : ybar = xbar := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
  simp only [descentSet, Set.mem_ofPred_eq, hybar_eq, sub_self, norm_zero, mul_zero,
    ENNReal.ofReal_zero, add_zero] at hybar
  exact lt_irrefl _ hybar

end EkelandTemam

end Papers.arxiv_2202_09327
