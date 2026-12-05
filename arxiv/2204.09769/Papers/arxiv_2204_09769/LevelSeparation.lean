module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2204_09769.CriticalPoints

import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.FirstHit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.Separation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Topology.JordanCurve.Path

/-!
# Superlevel Separation at Interior Critical Points and Boundary Max Constancy

Constancy of a continuous-on-closure function along any connected subset of its boundary local
maximum set `Max_u`, and separation of distinct superlevel components of `{z ∈ Ω | u a < u z}`
emerging from an interior critical point `a ∈ C(u)` of a non-constant planar harmonic function on
a bounded Jordan domain `Ω ⊆ ℂ` (verified under standard Lean axioms).

## Main declarations

* `Papers.«arxiv-2204.09769».eqOn_const_of_isConnected_of_isLocalMaxOn`: constancy of `u` along
  any connected subset `S ⊆ boundaryLocalMaxSet u Ω` on a bounded Jordan domain `Ω`.
* `Papers.«arxiv-2204.09769».not_mem_connectedComponentIn_levelGt_of_mem_criticalSet`: two
  explicit superlevel branch points near `a ∈ criticalSet u Ω` lie in distinct connected
  components of `{z ∈ Ω | u a < u z}`.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769`): topological and harmonic
  separation lemmas supporting Theorem `\ref{cu}` (`lines 514-517`, building on Lemma
  `\ref{Property2}` at `lines 477-483`).
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology

section LevelSeparationHelpers

private lemma eqOn_const_of_isConnected_Icc_of_isLocalMaxOn {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hmax : ∀ t ∈ Icc a b, IsLocalMaxOn g (Icc a b) t) : ∀ t ∈ Icc a b, g t = g a := by
  obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hg
  let B : Set (Icc a b) := {t | g t.1 = g c}
  have hB_closed : IsClosed B :=
    isClosed_singleton.preimage (hg.comp_continuous continuous_subtype_val fun t ↦ t.2)
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨t, ht⟩ (htc : g t = g c)
    have hloc := hmax t ht
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ρ, hρ, hball⟩ := hloc
    refine Metric.mem_nhds_iff.mpr ⟨ρ, hρ, fun ⟨y, hy⟩ hy_ball ↦ ?_⟩
    exact le_antisymm (htc ▸ hball (by simpa [Subtype.dist_eq] using hy_ball) hy) (hcmin hy)
  have : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.mp (isConnected_Icc hab)
  have hB_univ : B = univ :=
    (isClopen_iff.mp ⟨hB_closed, hB_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨⟨c, hc⟩, rfl⟩)
  have hall (t : ℝ) (ht : t ∈ Icc a b) : g t = g c := by
    have : (⟨t, ht⟩ : Icc a b) ∈ B := hB_univ ▸ trivial; exact this
  exact fun t ht ↦ (hall t ht).trans (hall a (left_mem_Icc.mpr hab)).symm

private lemma eqOn_const_circle_of_isLocalMax {f : Circle → ℝ} (hf : Continuous f)
    (hmax : ∀ x : Circle, IsLocalMax f x) (x y : Circle) : f x = f y := by
  obtain ⟨c, -, hcmin⟩ := isCompact_univ.exists_isMinOn ⟨1, trivial⟩ hf.continuousOn
  let B : Set Circle := {z | f z = f c}
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun z (hzc : f z = f c) ↦
    (hmax z).mono fun w hw ↦ le_antisymm (hzc ▸ hw) (hcmin trivial)
  have hB_univ : B = univ :=
    (isClopen_iff.mp ⟨isClosed_singleton.preimage hf, hB_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨c, rfl⟩)
  have hcx : f x = f c := by have : x ∈ B := hB_univ ▸ trivial; exact this
  have hcy : f y = f c := by have : y ∈ B := hB_univ ▸ trivial; exact this
  exact hcx.trans hcy.symm

/-- If `u : ℂ → ℝ` is continuous on `closure Ω` for a Jordan domain `Ω` and `S` is a connected
subset of `boundaryLocalMaxSet u Ω`, then `u` is constant on `S`. -/
theorem eqOn_const_of_isConnected_of_isLocalMaxOn {u : ℂ → ℝ} {Ω S : Set ℂ}
    (hΩ : IsJordanDomain Ω) (huc : ContinuousOn u (closure Ω))
    (hS_sub : S ⊆ boundaryLocalMaxSet u Ω) (hS : IsConnected S) :
    ∀ x ∈ S, ∀ y ∈ S, u x = u y := by
  obtain ⟨γ⟩ := isJordanCurve_iff.mp hΩ.isJordanCurve_frontier
  let f : Circle → ℝ := fun z ↦ u (γ.symm z : ℂ)
  have hf_cont : Continuous f :=
    huc.comp_continuous (continuous_subtype_val.comp γ.symm.continuous) fun z ↦
      frontier_subset_closure (γ.symm z).2
  let T : Set Circle := γ '' ((Subtype.val : frontier Ω → ℂ) ⁻¹' S)
  have hS_fr : S ⊆ frontier Ω := hS_sub.trans fun _ h ↦ (mem_boundaryLocalMaxSet_iff.mp h).1
  have hT_pre : IsPreconnected T :=
    (Topology.IsEmbedding.subtypeVal.isPreconnected_image.mp (by
      rw [Subtype.image_preimage_val, inter_eq_self_of_subset_right hS_fr]
      exact hS.isPreconnected)).image γ γ.continuous.continuousOn
  have hf_max : ∀ z ∈ T, IsLocalMaxOn f T z := by
    rintro z ⟨⟨w, hwfr⟩, hwS, rfl⟩
    have hloc : IsLocalMaxOn u (closure Ω) w := (mem_boundaryLocalMaxSet_iff.mp (hS_sub hwS)).2
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hcont : ContinuousAt (fun q : Circle ↦ (γ.symm q : ℂ)) (γ ⟨w, hwfr⟩) :=
      (continuous_subtype_val.comp γ.symm.continuous).continuousAt
    have hw_eq : (γ.symm (γ ⟨w, hwfr⟩) : ℂ) = w := by simp
    filter_upwards [hcont.eventually (hw_eq ▸ hloc)] with q hq _
    simpa [f] using hq (frontier_subset_closure (γ.symm q).2)
  intro x hx y hy
  let zx : Circle := γ ⟨x, hS_fr hx⟩
  let zy : Circle := γ ⟨y, hS_fr hy⟩
  have hzxT : zx ∈ T := ⟨⟨x, hS_fr hx⟩, hx, rfl⟩
  have hzyT : zy ∈ T := ⟨⟨y, hS_fr hy⟩, hy, rfl⟩
  suffices f zx = f zy by simpa [f, zx, zy] using this
  by_cases hTun : T = univ
  · exact eqOn_const_circle_of_isLocalMax hf_cont (fun z ↦ by
      have hloc := hf_max z (hTun ▸ trivial)
      rwa [hTun, IsLocalMaxOn, IsMaxFilter, nhdsWithin_univ] at hloc) zx zy
  · obtain ⟨p₀, hp₀⟩ := (ne_univ_iff_exists_notMem T).mp hTun
    let C₀ := {z : Circle // z ≠ p₀}
    let φ : C₀ → ℝ := fun z ↦ Complex.arg (-(p₀ : ℂ)⁻¹ * (z.1 : ℂ))
    have hnorm_p (z : C₀) : ‖-(p₀ : ℂ)⁻¹ * (z.1 : ℂ)‖ = 1 := by
      rw [norm_mul, norm_neg, norm_inv, Circle.norm_coe, Circle.norm_coe, inv_one, mul_one]
    have hφ_slit (z : C₀) : -(p₀ : ℂ)⁻¹ * (z.1 : ℂ) ∈ slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun harg ↦ z.2 ?_,
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (Circle.coe_ne_zero p₀)))
          (Circle.coe_ne_zero z.1)⟩
      have hneg1 : -(p₀ : ℂ)⁻¹ * (z.1 : ℂ) = -1 := by
        rw [← Complex.norm_mul_exp_arg_mul_I (-(p₀ : ℂ)⁻¹ * (z.1 : ℂ)), hnorm_p z, harg]
        simp [Complex.exp_pi_mul_I]
      have h1 : (p₀ : ℂ)⁻¹ * (z.1 : ℂ) = 1 := by linear_combination -hneg1
      apply Circle.ext
      calc (z.1 : ℂ) = (p₀ : ℂ) * ((p₀ : ℂ)⁻¹ * (z.1 : ℂ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero p₀), one_mul]
        _ = (p₀ : ℂ) := by rw [h1, mul_one]
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun z ↦ by
      have hc : Continuous (fun w : C₀ ↦ -(p₀ : ℂ)⁻¹ * (w.1 : ℂ)) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)
      exact Filter.Tendsto.comp (Complex.continuousAt_arg (hφ_slit z)) hc.continuousAt
    have hψ_φ (z : C₀) : (-p₀) * Circle.exp (φ z) = z.1 := by
      have hexp : ((Circle.exp (φ z) : Circle) : ℂ) = -(p₀ : ℂ)⁻¹ * (z.1 : ℂ) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (-(p₀ : ℂ)⁻¹ * (z.1 : ℂ))
        rw [hnorm_p z, Complex.ofReal_one, one_mul] at h1; simpa [φ, Circle.coe_exp] using h1
      apply Circle.ext; rw [Circle.coe_mul, Circle.coe_neg, hexp]
      have hp₀_ne : (p₀ : ℂ) ≠ 0 := Circle.coe_ne_zero p₀; field_simp
    let S₀ : Set C₀ := (Subtype.val : C₀ → Circle) ⁻¹' T
    have hS₀_pre : IsPreconnected S₀ :=
      Topology.IsEmbedding.subtypeVal.isPreconnected_image.mp (by
        have himg : (Subtype.val : C₀ → Circle) '' S₀ = T := by
          ext z; simp only [S₀, mem_image, mem_preimage, Subtype.exists]
          exact ⟨fun ⟨w, _, hwT, hw⟩ ↦ hw ▸ hwT, fun hzT ↦ ⟨z, fun h ↦ hp₀ (h ▸ hzT), hzT, rfl⟩⟩
        rwa [himg])
    let J : Set ℝ := φ '' S₀
    have hJ_ord : OrdConnected J := (hS₀_pre.image φ hφ_cont.continuousOn).ordConnected
    let hx0 : C₀ := ⟨zx, fun h ↦ hp₀ (h ▸ hzxT)⟩
    let hy0 : C₀ := ⟨zy, fun h ↦ hp₀ (h ▸ hzyT)⟩
    have hθx : φ hx0 ∈ J := ⟨hx0, hzxT, rfl⟩
    have hθy : φ hy0 ∈ J := ⟨hy0, hzyT, rfl⟩
    have ha0_mem : min (φ hx0) (φ hy0) ∈ J :=
      (min_choice (φ hx0) (φ hy0)).elim (fun h ↦ h.symm ▸ hθx) (fun h ↦ h.symm ▸ hθy)
    have hb0_mem : max (φ hx0) (φ hy0) ∈ J :=
      (max_choice (φ hx0) (φ hy0)).elim (fun h ↦ h.symm ▸ hθx) (fun h ↦ h.symm ▸ hθy)
    have hJ_sub_T : ∀ θ ∈ J, (-p₀) * Circle.exp θ ∈ T := by rintro θ ⟨z, hzT, rfl⟩; rwa [hψ_φ z]
    let g : ℝ → ℝ := fun θ ↦ f ((-p₀) * Circle.exp θ)
    have hg_cont : ContinuousOn g (Icc (min (φ hx0) (φ hy0)) (max (φ hx0) (φ hy0))) :=
      (hf_cont.comp (continuous_const.mul Circle.exp.continuous)).continuousOn
    have hg_max : ∀ θ ∈ Icc (min (φ hx0) (φ hy0)) (max (φ hx0) (φ hy0)),
        IsLocalMaxOn g (Icc (min (φ hx0) (φ hy0)) (max (φ hx0) (φ hy0))) θ := fun θ hθ ↦ by
      have hloc := hf_max ((-p₀) * Circle.exp θ) (hJ_sub_T θ (hJ_ord.out ha0_mem hb0_mem hθ))
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hloc ⊢
      filter_upwards [(continuous_const.mul Circle.exp.continuous).continuousAt.preimage_mem_nhds
        hloc] with t ht htIcc
      exact ht (hJ_sub_T t (hJ_ord.out ha0_mem hb0_mem htIcc))
    have hconst := eqOn_const_of_isConnected_Icc_of_isLocalMaxOn min_le_max hg_cont hg_max
    have hgx : g (φ hx0) = f zx := by dsimp [g]; rw [hψ_φ hx0]
    have hgy : g (φ hy0) = f zy := by dsimp [g]; rw [hψ_φ hy0]
    rw [← hgx, ← hgy]
    exact (hconst _ ⟨min_le_left _ _, le_max_left _ _⟩).trans
      (hconst _ ⟨min_le_right _ _, le_max_right _ _⟩).symm

private lemma mem_ray_inter_eq_zero {n : ℕ} (hn : 2 ≤ n) {r t₀ t₁ : ℝ} (hr : 0 < r)
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (heq : t₀ • ((r / 2 : ℝ) : ℂ) =
      t₁ • (((r / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))) :
    t₀ = 0 ∧ t₁ = 0 := by
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, add_zero] at hre him
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [show (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi by push_cast; ring, Real.cos_pi] at hre
    have hsum : (t₀ + t₁) * (r / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hsum with h0 | h0
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · have h2pi_lt : 2 * Real.pi / (n : ℝ) < Real.pi := by
      have hn3' : (2 : ℝ) < n := by exact_mod_cast hn3
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (2 * Real.pi / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) h2pi_lt
    have ht1_0 : t₁ = 0 := by
      rw [mul_zero, eq_comm] at him
      exact (mul_eq_zero.mp him).resolve_right (mul_pos hr2 hsin_pos).ne'
    rw [ht1_0, zero_mul] at hre
    exact ⟨(mul_eq_zero.mp hre).resolve_right hr2.ne', ht1_0⟩

/-- Given a non-constant harmonic function `u` on a bounded Jordan domain `Ω` and an interior
critical point `a ∈ criticalSet u Ω`, the local chart from `Lemma \ref{Property2}` produces two
points `z₀, z₁ ∈ {z ∈ Ω | u a < u z}` lying in distinct connected components of `{z ∈ Ω | u a <
u z}`. -/
theorem not_mem_connectedComponentIn_levelGt_of_mem_criticalSet {u : ℂ → ℝ} {Ω : Set ℂ}
    {a : ℂ} (hΩ : IsJordanDomain Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (ha : a ∈ criticalSet u Ω) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (r : ℝ) (_ : 0 < r) (e : OpenPartialHomeomorph ℂ ℂ),
      a ∈ e.source ∧ e a = 0 ∧ e.source ⊆ Ω ∧ ball (0 : ℂ) r ⊆ e.target ∧
      (∀ z ∈ e.source, u z - u a = ((e z) ^ n).re) ∧
      let z₀ := e.symm ((r / 2 : ℝ) : ℂ)
      let z₁ := e.symm (((r / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))
      let Uplus := {z ∈ Ω | u a < u z}
      z₀ ∈ Uplus ∧ z₁ ∈ Uplus ∧ z₁ ∉ connectedComponentIn Uplus z₀ := by
  obtain ⟨n, hn2, r, hr, e, hae, hea, hesub, hball_t, hea_ana, hesymm_ana, he_u, _, _⟩ :=
    exists_level_branches_of_mem_criticalSet hΩ.isOpen hΩ.isConnected.isPreconnected hu hnc ha
  let ζ₁ : ℂ := Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)
  let w₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  let w₁ : ℂ := ((r / 2 : ℝ) : ℂ) * ζ₁
  have hw₀_mem : w₀ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hw₁_mem : w₁ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact half_lt_self hr
  have hζ₁_pow : ζ₁ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (n : ℂ) * (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by
      push_cast; field_simp]
    exact Complex.exp_two_pi_mul_I
  have hw₀_pow : (w₀ ^ n).re = (r / 2) ^ n := by
    rw [show w₀ = ((r / 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hw₁_pow : (w₁ ^ n).re = (r / 2) ^ n := by
    rw [show w₁ = ((r / 2 : ℝ) : ℂ) * ζ₁ from rfl, mul_pow, hζ₁_pow, mul_one,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  let z₀ := e.symm w₀
  let z₁ := e.symm w₁
  have hz₀_src : z₀ ∈ e.source := e.map_target (hball_t hw₀_mem)
  have hz₁_src : z₁ ∈ e.source := e.map_target (hball_t hw₁_mem)
  have hez₀ : e z₀ = w₀ := e.right_inv (hball_t hw₀_mem)
  have hez₁ : e z₁ = w₁ := e.right_inv (hball_t hw₁_mem)
  let Uplus : Set ℂ := {z ∈ Ω | u a < u z}
  have hz₀U : z₀ ∈ Uplus := ⟨hesub hz₀_src, by
    have := he_u z₀ hz₀_src; rw [hez₀, hw₀_pow] at this; linarith [pow_pos (half_pos hr) n]⟩
  have hz₁U : z₁ ∈ Uplus := ⟨hesub hz₁_src, by
    have := he_u z₁ hz₁_src; rw [hez₁, hw₁_pow] at this; linarith [pow_pos (half_pos hr) n]⟩
  refine ⟨n, hn2, r, hr, e, hae, hea, hesub, hball_t, he_u, hz₀U, hz₁U, ?_⟩
  intro hz₁_comp
  have hU_open : IsOpen Uplus := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hzu⟩ ↦
    Filter.inter_mem (hΩ.isOpen.mem_nhds hzΩ)
      ((hu z hzΩ).1.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hzu))
  obtain ⟨γ₀, hγ₀⟩ := (hU_open.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hz₀U)).joinedIn z₀ (mem_connectedComponentIn hz₀U)
    z₁ hz₁_comp
  have hz₀_ne_z₁ : z₀ ≠ z₁ := fun heq ↦ by
    have hw_smul : (1 : ℝ) • w₀ = (1 : ℝ) • w₁ := by rw [one_smul, one_smul, ← hez₀, ← hez₁, heq]
    exact one_ne_zero (mem_ray_inter_eq_zero hn2 hr zero_le_one zero_le_one hw_smul).1
  obtain ⟨α, hα_inj, hα_range⟩ := Path.exists_injective_of_ne hz₀_ne_z₁ γ₀
  have hα_U : range α ⊆ Uplus :=
    hα_range.trans fun _ ⟨t, ht⟩ ↦ ht ▸ connectedComponentIn_subset _ _ (hγ₀ t)
  have ha_not_α : a ∉ range α := fun ha_mem ↦ lt_irrefl (u a) (hα_U ha_mem).2
  let R₀ : Set ℂ := AffineMap.lineMap 0 w₀ '' Icc (0 : ℝ) 1
  let R₁ : Set ℂ := AffineMap.lineMap 0 w₁ '' Icc (0 : ℝ) 1
  have hR₀_sub : R₀ ⊆ ball 0 r := by
    rintro _ ⟨t, ht, rfl⟩
    rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg ht.1, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    nlinarith [ht.2, hr]
  have hR₁_sub : R₁ ⊆ ball 0 r := by
    rintro _ ⟨t, ht, rfl⟩
    rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg ht.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith [ht.2, hr]
  let F₀ : Set ℂ := e.symm '' R₀
  let F₁ : Set ℂ := e.symm '' R₁
  have hF₀_closed : IsClosed F₀ := ((isCompact_Icc.image AffineMap.lineMap_continuous
    ).image_of_continuousOn (hesymm_ana.continuousOn.mono (hR₀_sub.trans hball_t))).isClosed
  have hF₁_closed : IsClosed F₁ := ((isCompact_Icc.image AffineMap.lineMap_continuous
    ).image_of_continuousOn (hesymm_ana.continuousOn.mono (hR₁_sub.trans hball_t))).isClosed
  have hF_inter : F₀ ∩ F₁ = {a} := Subset.antisymm
    (by
      rintro z ⟨⟨x₀, ⟨t₀, ht₀, rfl⟩, rfl⟩, ⟨x₁, ⟨t₁, ht₁, rfl⟩, hxeq⟩⟩
      have heq_w : t₀ • w₀ = t₁ • w₁ := by
        have h1 := congrArg e hxeq
        rw [e.right_inv (hball_t (hR₁_sub ⟨t₁, ht₁, rfl⟩)),
          e.right_inv (hball_t (hR₀_sub ⟨t₀, ht₀, rfl⟩))] at h1
        simpa [AffineMap.lineMap_apply_module'] using h1.symm
      obtain ⟨rfl, _⟩ := mem_ray_inter_eq_zero hn2 hr ht₀.1 ht₁.1 heq_w
      simp [AffineMap.lineMap_apply_module', hea ▸ e.left_inv hae])
    (by
      rintro z rfl
      exact ⟨⟨0, ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩, hea ▸ e.left_inv hae⟩,
        ⟨0, ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩, hea ▸ e.left_inv hae⟩⟩)
  have hα_F₀ : (range α ∩ F₀).Nonempty := ⟨z₀, ⟨0, α.source⟩,
    ⟨w₀, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩, rfl⟩⟩
  let s₀ : unitInterval := α.lastExit hF₀_closed hα_F₀
  have hz₁_not_F₀ : z₁ ∉ F₀ := fun h1 ↦ ha_not_α ⟨1, α.target.trans <|
    hF_inter.subset ⟨h1, ⟨w₁, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩, rfl⟩⟩⟩
  have hs₀_lt1 : s₀ < 1 := (α.lastExit_lt_one_iff hF₀_closed hα_F₀).mpr hz₁_not_F₀
  let α₁ : Path (α s₀) z₁ := (α.subpath s₀ 1).cast rfl α.target.symm
  have hα₁_inj : Function.Injective α₁ :=
    (Path.injective_cast_iff _ _ _).mpr ((Path.injective_subpath_iff hα_inj s₀ 1).mpr hs₀_lt1.ne)
  have hα₁_F₁ : (range α₁ ∩ F₁).Nonempty := ⟨z₁, ⟨1, α₁.target⟩,
    ⟨w₁, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩, rfl⟩⟩
  have hs₀_not_F₁ : α s₀ ∉ F₁ := fun hmem ↦ ha_not_α ⟨s₀, hF_inter.subset
    ⟨α.lastExit_mem hF₀_closed hα_F₀, hmem⟩⟩
  let s₁ : unitInterval := α₁.firstHit hF₁_closed hα₁_F₁
  have hs₁_pos : 0 < s₁ := (α₁.firstHit_pos_iff hF₁_closed hα₁_F₁).mpr hs₀_not_F₁
  let α' : Path (α s₀) (α₁ s₁) := (α₁.subpath 0 s₁).cast (by simp) rfl
  have hα'_inj : Function.Injective α' := (Path.injective_cast_iff _ _ _).mpr
    ((Path.injective_subpath_iff hα₁_inj 0 s₁).mpr hs₁_pos.ne)
  have hα'_U : range α' ⊆ Uplus := by rintro _ ⟨t, rfl⟩; exact hα_U ⟨_, rfl⟩
  have hα'_miss : ∀ t ∈ Ioo (0 : unitInterval) 1, α' t ∉ F₀ ∪ F₁ := by
    intro t ht
    let ts : unitInterval := ⟨(t : ℝ) * (s₁ : ℝ), mul_nonneg t.2.1 s₁.2.1,
      by nlinarith [t.2.1, t.2.2, s₁.2.1, s₁.2.2]⟩
    have hts_pos : (0 : unitInterval) < ts := Subtype.mk_lt_mk.mpr (mul_pos ht.1 hs₁_pos)
    have hts_lt : ts < s₁ := Subtype.mk_lt_mk.mpr
      (mul_lt_of_lt_one_left (Subtype.mk_lt_mk.mp hs₁_pos) (Subtype.mk_lt_mk.mp ht.2))
    have hlt_eq : α₁ ts = α' t := by dsimp [α', Path.subpath, ts]; congr 1; ext; simp
    refine fun h ↦ h.elim (fun hmem ↦ ?_) (fun hmem ↦ ?_)
    · rw [← hlt_eq] at hmem
      exact hts_pos.ne' ((α.subpath_lastExit_one_mem_iff hF₀_closed hα_F₀ hz₁_not_F₀ ts).mp hmem)
    · rw [← hlt_eq] at hmem
      exact α₁.notMem_of_lt_firstHit hF₁_closed hα₁_F₁ hts_lt hmem
  obtain ⟨_, ⟨t₀_p, ht₀_p, rfl⟩, hp₀_eq⟩ := α.lastExit_mem hF₀_closed hα_F₀
  obtain ⟨_, ⟨t₁_p, ht₁_p, rfl⟩, hp₁_eq⟩ := α₁.firstHit_mem hF₁_closed hα₁_F₁
  have ht₀_pos : 0 < t₀_p := ht₀_p.1.lt_of_ne' fun h0 ↦ ha_not_α ⟨s₀, by
    change α (α.lastExit hF₀_closed hα_F₀) = a; rw [← hp₀_eq, h0]; simp [hea ▸ e.left_inv hae]⟩
  have ht₁_pos : 0 < t₁_p := ht₁_p.1.lt_of_ne' fun h0 ↦ ha_not_α (by
    have hp₁_a : α₁ (α₁.firstHit hF₁_closed hα₁_F₁) = a := by
      rw [← hp₁_eq, h0]; simp [hea ▸ e.left_inv hae]
    exact hp₁_a ▸ (⟨_, rfl⟩ : α₁ (α₁.firstHit hF₁_closed hα₁_F₁) ∈ range α))
  let segMap : ℝ → ℂ := fun t ↦
    if t ≤ 1 / 2 then (1 - 2 * t) • (t₀_p • w₀) else (2 * t - 1) • (t₁_p • w₁)
  have hsegMap_cont : Continuous segMap :=
    Continuous.if_le ((continuous_const.sub (continuous_const.mul continuous_id)).smul
        continuous_const)
      (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
      continuous_id continuous_const fun t ht ↦ by simp [ht]
  have hsegMap_ball : ∀ t ∈ unitInterval, segMap t ∈ ball (0 : ℂ) r := fun t ht ↦ by
    dsimp only [segMap]; split_ifs with h12 <;> rw [smul_smul]
    · exact hR₀_sub ⟨(1 - 2 * t) * t₀_p, ⟨mul_nonneg (by linarith) ht₀_pos.le,
        by nlinarith [ht.1, ht₀_p.2]⟩, by simp [AffineMap.lineMap_apply_module']⟩
    · exact hR₁_sub ⟨(2 * t - 1) * t₁_p, ⟨mul_nonneg (by linarith [not_le.mp h12]) ht₁_pos.le,
        by nlinarith [ht.2, ht₁_p.2]⟩, by simp [AffineMap.lineMap_apply_module']⟩
  let β : Path (α s₀) (α₁ s₁) :=
    { toFun := fun t ↦ e.symm (segMap t)
      continuous_toFun := (hesymm_ana.continuousOn.mono hball_t).comp_continuous
        (hsegMap_cont.comp continuous_subtype_val) fun t ↦ hsegMap_ball t t.2
      source' := by
        have h0 : segMap 0 = AffineMap.lineMap 0 w₀ t₀_p := by
          simp [segMap, AffineMap.lineMap_apply_module']
        change e.symm (segMap 0) = α (α.lastExit hF₀_closed hα_F₀); rw [h0, hp₀_eq]
      target' := by
        have h1 : segMap 1 = AffineMap.lineMap 0 w₁ t₁_p := by
          dsimp only [segMap]; rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
          simp [AffineMap.lineMap_apply_module']; ring
        change e.symm (segMap 1) = α₁ (α₁.firstHit hF₁_closed hα₁_F₁); rw [h1, hp₁_eq] }
  have hβ_inj : Function.Injective β := by
    intro s t hst
    have hseg_eq : segMap s = segMap t := by
      have h1 : e (e.symm (segMap s)) = e (e.symm (segMap t)) := congrArg e hst
      rwa [e.right_inv (hball_t (hsegMap_ball s s.2)),
        e.right_inv (hball_t (hsegMap_ball t t.2))] at h1
    apply Subtype.ext
    have hw₀_ne : w₀ ≠ 0 := by simp [w₀, hr.ne']
    have hw₁_ne : w₁ ≠ 0 := mul_ne_zero (by simp [hr.ne']) (Complex.exp_ne_zero _)
    dsimp only [segMap] at hseg_eq
    split_ifs at hseg_eq with hs12 ht12 <;> rw [smul_smul, smul_smul] at hseg_eq
    · nlinarith [smul_left_injective ℝ hw₀_ne hseg_eq, ht₀_pos]
    · obtain ⟨h1, h2⟩ := mem_ray_inter_eq_zero hn2 hr (mul_nonneg (by linarith) ht₀_pos.le)
        (mul_nonneg (by linarith [not_le.mp ht12]) ht₁_pos.le) hseg_eq
      linarith [(mul_eq_zero.mp h1).resolve_right ht₀_pos.ne',
        (mul_eq_zero.mp h2).resolve_right ht₁_pos.ne']
    · obtain ⟨h1, h2⟩ := mem_ray_inter_eq_zero hn2 hr (mul_nonneg (by linarith) ht₀_pos.le)
        (mul_nonneg (by linarith [not_le.mp hs12]) ht₁_pos.le) hseg_eq.symm
      linarith [(mul_eq_zero.mp h1).resolve_right ht₀_pos.ne',
        (mul_eq_zero.mp h2).resolve_right ht₁_pos.ne']
    · nlinarith [smul_left_injective ℝ hw₁_ne hseg_eq, ht₁_pos]
  have hβ_sub_F : range β ⊆ F₀ ∪ F₁ := by
    rintro _ ⟨t, rfl⟩; change e.symm (segMap t) ∈ F₀ ∪ F₁; dsimp only [segMap]
    split_ifs with ht12
    · exact Or.inl ⟨_, ⟨(1 - 2 * (t : ℝ)) * t₀_p, ⟨mul_nonneg (by linarith) ht₀_pos.le,
        by nlinarith [t.2.1, ht₀_p.2]⟩, by simp [AffineMap.lineMap_apply_module']; ring⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨(2 * (t : ℝ) - 1) * t₁_p,
        ⟨mul_nonneg (by linarith [not_le.mp ht12]) ht₁_pos.le, by nlinarith [t.2.2, ht₁_p.2]⟩,
        by simp [AffineMap.lineMap_apply_module']; ring⟩, rfl⟩
  have hmeet : range α' ∩ range β = {α s₀, α₁ s₁} := Subset.antisymm
    (by
      rintro z ⟨⟨t, rfl⟩, hzβ⟩
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ α'.source)
      · by_cases ht1 : t = 1
        · exact Or.inr (ht1 ▸ α'.target)
        · exact (hα'_miss t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
            (hβ_sub_F hzβ)).elim)
    (by rintro z (rfl | rfl); exacts [⟨⟨0, α'.source⟩, ⟨0, β.source⟩⟩,
      ⟨⟨1, α'.target⟩, ⟨1, β.target⟩⟩])
  let C : Set ℂ := range α' ∪ range β
  have hC_jc : IsJordanCurve C :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα'_inj hβ_inj hmeet
  have hC_sub_Ω : C ⊆ Ω := union_subset (hα'_U.trans fun _ h ↦ h.1) (by
    rintro _ ⟨t, rfl⟩; exact hesub (e.map_target (hball_t (hsegMap_ball t t.2))))
  have hu_ge_C : ∀ z ∈ C, u a ≤ u z := by
    rintro z (hzα | ⟨t, rfl⟩)
    · exact (hα'_U hzα).2.le
    · have heβ : e (β t) = segMap t := e.right_inv (hball_t (hsegMap_ball t t.2))
      have hu_eq := he_u (β t) (e.map_target (hball_t (hsegMap_ball t t.2))); rw [heβ] at hu_eq
      have hre_nn : 0 ≤ (segMap t ^ n).re := by
        dsimp only [segMap]; split_ifs with ht12
        · rw [show (1 - 2 * (t : ℝ)) • (t₀_p • w₀) =
            (((1 - 2 * (t : ℝ)) * t₀_p * (r / 2) : ℝ) : ℂ) by simp [w₀, Complex.real_smul]; ring,
            ← Complex.ofReal_pow, Complex.ofReal_re]
          exact pow_nonneg (mul_nonneg (mul_nonneg (by linarith) ht₀_pos.le) (half_pos hr).le) n
        · rw [show (2 * (t : ℝ) - 1) • (t₁_p • w₁) =
            (((2 * (t : ℝ) - 1) * t₁_p * (r / 2) : ℝ) : ℂ) * ζ₁ by
              simp [w₁, Complex.real_smul]; ring,
            mul_pow, hζ₁_pow, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
          exact pow_nonneg
            (mul_nonneg (mul_nonneg (by linarith [not_le.mp ht12]) ht₁_pos.le) (half_pos hr).le) n
      linarith
  have hdenom : 0 < t₀_p * (r / 2) := mul_pos ht₀_pos (half_pos hr)
  have hseg_left : ∀ x ∈ Icc (0 : ℝ) (t₀_p * (r / 2)), e.symm (x : ℂ) ∈ C := fun x hx ↦ by
    have hdiv_le : x / (t₀_p * (r / 2)) ≤ 1 := (div_le_one hdenom).mpr hx.2
    have hdiv_nn : 0 ≤ x / (t₀_p * (r / 2)) := div_nonneg hx.1 hdenom.le
    refine Or.inr ⟨⟨(1 - x / (t₀_p * (r / 2))) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    change e.symm (segMap ((1 - x / (t₀_p * (r / 2))) / 2)) = e.symm (x : ℂ)
    dsimp only [segMap]; rw [ite_eq_left_iff.mpr fun h ↦ by linarith]; congr 1
    have hreal : (1 - 2 * ((1 - x / (t₀_p * (r / 2))) / 2)) * (t₀_p * (r / 2)) = x := by
      have hd_ne : t₀_p * (r / 2) ≠ 0 := hdenom.ne'; field_simp; ring
    calc (1 - 2 * ((1 - x / (t₀_p * (r / 2))) / 2)) • (t₀_p • w₀)
        = (((1 - 2 * ((1 - x / (t₀_p * (r / 2))) / 2)) * (t₀_p * (r / 2)) : ℝ) : ℂ) := by
          rw [smul_smul]; dsimp only [w₀]; rw [Complex.real_smul, ← Complex.ofReal_mul, mul_assoc]
      _ = (x : ℂ) := by rw [hreal]
  have hα'_comp : IsClosed (range α') := (isCompact_range α'.continuous).isClosed
  have ha_not_α' : a ∉ range α' := fun ha_mem ↦ lt_irrefl (u a) (hα'_U ha_mem).2
  obtain ⟨ε₁, hε₁, hball_ε₁⟩ := Metric.mem_nhds_iff.mp
    ((hesymm_ana 0 (hball_t (mem_ball_self hr))).continuousAt.preimage_mem_nhds
      (hα'_comp.isOpen_compl.mem_nhds (by simpa [hea ▸ e.left_inv hae] using ha_not_α')))
  let ε₀ : ℝ := min (t₀_p * (r / 2)) (t₁_p * (r / 2))
  have hε₀ : 0 < ε₀ := lt_min hdenom (mul_pos ht₁_pos (half_pos hr))
  let ε : ℝ := min (ε₀ / 2) (min (ε₁ / 2) (r / 2))
  have hε : 0 < ε := lt_min (half_pos hε₀) (lt_min (half_pos hε₁) (half_pos hr))
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_lt_ε₁ : ε < ε₁ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁))
  have hε_lt_r : ε < r :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hε_le_den : ε ≤ t₀_p * (r / 2) := hε_lt_ε₀.le.trans (min_le_left _ _)
  have hmiss_α' : ∀ w ∈ ball (0 : ℂ) ε, e.symm w ∉ range α' := fun w hw ↦
    hball_ε₁ (ball_subset_ball hε_lt_ε₁.le hw)
  let p : ℂ := e.symm ((ε / 2 : ℝ) : ℂ)
  have hε2_ball : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hp_src : p ∈ e.source := e.map_target (hball_t (ball_subset_ball hε_lt_r.le hε2_ball))
  have hep : e p = ((ε / 2 : ℝ) : ℂ) :=
    e.right_inv (hball_t (ball_subset_ball hε_lt_r.le hε2_ball))
  have hp_C : p ∈ C := hseg_left (ε / 2) ⟨(half_pos hε).le, by linarith⟩
  have hderiv_ne : deriv e p ≠ 0 := by
    have hcomp : (e.symm ∘ e) =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hp_src] with z hz; exact e.left_inv hz
    have h1 : deriv (e.symm ∘ e) p = 1 := by simpa using hcomp.deriv_eq
    rw [deriv_comp p (hesymm_ana (e p) (e.map_source hp_src)).differentiableAt
      (hea_ana p hp_src).differentiableAt] at h1
    exact right_ne_zero_of_mul_eq_one h1
  let v : ℂ := Complex.I / deriv e p
  have hv : v ≠ 0 := div_ne_zero Complex.I_ne_zero hderiv_ne
  let K₂ : Set ℂ := e.symm '' (AffineMap.lineMap 0 (t₁_p • w₁) '' Icc (0 : ℝ) 1)
  have hK₂_closed : IsClosed K₂ := by
    have hsub : AffineMap.lineMap 0 (t₁_p • w₁) '' Icc (0 : ℝ) 1 ⊆ ball 0 r := by
      rintro _ ⟨t, ht, rfl⟩
      rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, smul_smul]
      exact hR₁_sub ⟨t * t₁_p, ⟨mul_nonneg ht.1 ht₁_pos.le, by nlinarith [ht.2, ht₁_p.2]⟩,
        by simp [AffineMap.lineMap_apply_module']⟩
    exact ((isCompact_Icc.image AffineMap.lineMap_continuous).image_of_continuousOn
      (hesymm_ana.continuousOn.mono (hsub.trans hball_t))).isClosed
  have hp_not_K₂ : p ∉ K₂ := by
    rintro ⟨_, ⟨t, ht, rfl⟩, hpeq⟩
    have hp_F₀ : p ∈ F₀ := ⟨((ε / 2 : ℝ) : ℂ), ⟨ε / r,
      ⟨by positivity, (div_le_one hr).mpr hε_lt_r.le⟩, by
        have hreal : ε / r * (r / 2) = ε / 2 := by have := hr.ne'; field_simp
        calc AffineMap.lineMap (0 : ℂ) w₀ (ε / r)
            = ((ε / r * (r / 2) : ℝ) : ℂ) := by
              simp [AffineMap.lineMap_apply_module', w₀, Complex.real_smul]
          _ = ((ε / 2 : ℝ) : ℂ) := by rw [hreal]⟩, rfl⟩
    have hp_F₁ : p ∈ F₁ := ⟨AffineMap.lineMap 0 (t₁_p • w₁) t,
      ⟨t * t₁_p, ⟨mul_nonneg ht.1 ht₁_pos.le, by nlinarith [ht.2, ht₁_p.2]⟩, by
        simp [AffineMap.lineMap_apply_module']; ring⟩, hpeq⟩
    have hre0 := congrArg Complex.re (hep.symm.trans (hF_inter.subset ⟨hp_F₀, hp_F₁⟩ ▸ hea))
    simp only [Complex.ofReal_re, Complex.zero_re] at hre0; linarith [half_pos hε]
  have hsin_2pi_pos (hn3 : 3 ≤ n) : 0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
    have hn3' : (2 : ℝ) < n := by exact_mod_cast hn3
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by nlinarith [Real.pi_pos]))
  let tol : ℝ := if 3 ≤ n then min (ε / 4) ((ε / 4) * Real.sin (2 * Real.pi / n)) else ε / 4
  have htol_pos : 0 < tol := by
    dsimp only [tol]; split_ifs with hn3
    · exact lt_min (by positivity) (mul_pos (by positivity) (hsin_2pi_pos hn3))
    · positivity
  have htol_le : tol ≤ ε / 4 := by dsimp only [tol]; split_ifs; exacts [min_le_left _ _, le_rfl]
  have hderiv_cont : ContinuousAt (fun z ↦ (deriv e z * v).im) p :=
    Filter.Tendsto.comp Complex.continuous_im.continuousAt
      ((hea_ana.deriv p hp_src).continuousAt.mul continuousAt_const)
  have hderiv_p : (deriv e p * v).im = 1 := by
    rw [show deriv e p * v = Complex.I by dsimp [v]; field_simp, Complex.I_im]
  have hnhds_p : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ z ∉ range α' ∧ z ∉ K₂ ∧
      e z ∈ ball (((ε / 2 : ℝ) : ℂ)) tol ∧ 0 < (deriv e z * v).im :=
    Filter.Eventually.and (e.open_source.mem_nhds hp_src) <|
      Filter.Eventually.and (hα'_comp.isOpen_compl.mem_nhds (hmiss_α' _ hε2_ball)) <|
      Filter.Eventually.and (hK₂_closed.isOpen_compl.mem_nhds hp_not_K₂) <|
      Filter.Eventually.and
        ((hea_ana p hp_src).continuousAt.preimage_mem_nhds (hep ▸ ball_mem_nhds _ htol_pos))
        (hderiv_cont.eventually (Ioi_mem_nhds (by linarith [hderiv_p])))
  obtain ⟨η, hη, hball_η⟩ := Metric.eventually_nhds_iff.mp hnhds_p
  let s_cross : ℝ := η / (2 * ‖v‖)
  have hs_cross : 0 < s_cross := div_pos hη (mul_pos two_pos (norm_pos_iff.mpr hv))
  have hcross_ball : ∀ t ∈ Icc (-s_cross) s_cross, v * (t : ℂ) + p ∈ ball p η := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real]
    calc ‖v‖ * |t| ≤ ‖v‖ * (η / (2 * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (abs_le.mpr ht) (norm_nonneg v)
      _ = η / 2 := by have hvn : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'; field_simp
      _ < η := half_lt_self hη
  have he_ball_ε : ∀ z ∈ ball p η, e z ∈ ball (0 : ℂ) ε := fun z hz ↦ by
    have hez : ‖e z - ((ε / 2 : ℝ) : ℂ)‖ < ε / 4 :=
      (mem_ball_iff_norm.mp (hball_η hz).2.2.2.1).trans_le htol_le
    have h1 := norm_add_le (e z - ((ε / 2 : ℝ) : ℂ)) ((ε / 2 : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le] at h1
    rw [mem_ball_zero_iff]; linarith
  have hC_iff : ∀ z ∈ ball p η, (z ∈ C ↔ (e z).im = 0) := fun z hz ↦ by
    obtain ⟨hz_src, hz_α', hz_K₂, hz_tol, _⟩ := hball_η hz
    refine ⟨?_, fun him0 ↦ ?_⟩
    · rintro (hzα | ⟨t, rfl⟩)
      · exact (hz_α' hzα).elim
      · have hseg_eq : e (β t) = segMap t := e.right_inv (hball_t (hsegMap_ball t t.2))
        dsimp only [segMap] at hseg_eq ⊢; split_ifs at hseg_eq with ht12
        · rw [hseg_eq]; simp [w₀, Complex.real_smul]
        · refine (hz_K₂ ⟨(2 * (t : ℝ) - 1) • (t₁_p • w₁), ⟨2 * (t : ℝ) - 1,
            ⟨by linarith [not_le.mp ht12], by linarith [t.2.2]⟩,
            by simp [AffineMap.lineMap_apply_module']⟩, ?_⟩).elim
          change e.symm _ = e.symm (segMap t)
          congr 1; dsimp only [segMap]; rw [ite_eq_right_iff.mpr fun h ↦ (ht12 h).elim]
    · have hre_lt : |(e z).re - ε / 2| < ε / 4 := by
        simpa using (Complex.abs_re_le_norm (e z - ((ε / 2 : ℝ) : ℂ))).trans_lt
          ((mem_ball_iff_norm.mp hz_tol).trans_le htol_le)
      have hez_eq : (((e z).re : ℝ) : ℂ) = e z := Complex.ext rfl him0.symm
      rw [← e.left_inv hz_src, ← hez_eq]
      exact hseg_left (e z).re ⟨by linarith [(abs_lt.mp hre_lt).1],
        by linarith [(abs_lt.mp hre_lt).2, hε_le_den]⟩
  let h : ℝ → ℝ := fun t ↦ (e (v * (t : ℂ) + p)).im
  have hh_deriv : ∀ t ∈ Icc (-s_cross) s_cross,
      HasDerivAt h ((deriv e (v * (t : ℂ) + p) * v).im) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ v * (s : ℂ) + p) v t := by
      simpa using (((Complex.ofRealCLM.hasFDerivAt (x := t)).comp_hasDerivAt t
        (hasDerivAt_id t)).const_mul v).add_const p
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hea_ana _ (hball_η (hcross_ball t ht)).1).differentiableAt.hasDerivAt.comp t hlin)
  have hh_mono : StrictMonoOn h (Icc (-s_cross) s_cross) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-s_cross) s_cross)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [(hh_deriv t (interior_subset ht)).deriv]
        exact (hball_η (hcross_ball t (interior_subset ht))).2.2.2.2
  have hh0 : h 0 = 0 := by simp [h, hep]
  have hseg_cross : ∀ t ∈ Icc (-s_cross) s_cross, v * (t : ℂ) + p ∈ C → t = 0 := fun t ht hC ↦ by
    have him : h t = 0 := (hC_iff _ (hcross_ball t ht)).mp hC
    have h0_mem : (0 : ℝ) ∈ Icc (-s_cross) s_cross := ⟨by linarith, hs_cross.le⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · linarith [hh_mono ht h0_mem hlt, hh0]
    · rfl
    · linarith [hh_mono h0_mem ht hgt, hh0]
  let σ : ℝ → ℂ := fun u ↦ e.symm (((ε / 2 + u : ℝ) : ℂ))
  have hσ_mem : ∀ u : ℝ, |u| ≤ ε / 4 → σ u ∈ C := fun u hu_le ↦
    hseg_left (ε / 2 + u) ⟨by linarith [(abs_le.mp hu_le).1],
      by linarith [(abs_le.mp hu_le).2, hε_le_den]⟩
  have hσ_deriv : HasDerivAt σ ((deriv e p)⁻¹) 0 := by
    have hmem_t : ((ε / 2 : ℝ) : ℂ) ∈ e.target := hball_t (ball_subset_ball hε_lt_r.le hε2_ball)
    have hcomp : (e ∘ e.symm) =ᶠ[𝓝 ((ε / 2 : ℝ) : ℂ)] id := by
      filter_upwards [e.open_target.mem_nhds hmem_t] with w hw; exact e.right_inv hw
    have hchain : deriv e p * deriv e.symm ((ε / 2 : ℝ) : ℂ) = 1 := by
      have h1 : deriv (e ∘ e.symm) ((ε / 2 : ℝ) : ℂ) = 1 := by simpa using hcomp.deriv_eq
      have hd_e : DifferentiableAt ℂ e (e.symm ((ε / 2 : ℝ) : ℂ)) :=
        (hea_ana p hp_src).differentiableAt
      rwa [deriv_comp _ hd_e (hesymm_ana _ hmem_t).differentiableAt] at h1
    have hes : HasDerivAt e.symm ((deriv e p)⁻¹) (((ε / 2 + 0 : ℝ) : ℂ)) := by
      rw [add_zero, ← eq_inv_of_mul_eq_one_right hchain]
      exact (hesymm_ana _ hmem_t).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ ↦ ((ε / 2 + u : ℝ) : ℂ)) 1 0 := by
      have h2 : HasDerivAt (fun u : ℝ ↦ ((ε / 2 + u : ℝ) : ℂ)) (Complex.ofRealCLM 1) 0 :=
        (Complex.ofRealCLM.hasFDerivAt (x := ε / 2 + 0)).comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).const_add (ε / 2))
      rwa [Complex.ofRealCLM_apply, Complex.ofReal_one] at h2
    exact ((hes.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (f := fun u : ℝ ↦ ((ε / 2 + u : ℝ) : ℂ)) 0 hlin).congr_deriv (by simp [smul_eq_mul])
  have hg_im_deriv : HasDerivAt (fun u : ℝ ↦ ((σ u - p) / v).im) (-1) 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hσ_deriv.sub_const p).div_const v)).congr_deriv ?_
    have heq : (deriv e p)⁻¹ / v = -Complex.I := by
      dsimp only [v]; field_simp [hderiv_ne, Complex.I_ne_zero]; simp [Complex.I_sq]
    simp [heq]
  have hσ0_eq : σ 0 = p := by simp [σ, p]
  have hsub_0 : (fun t : ℝ ↦ t⁻¹ • (((σ (0 + t) - p) / v).im - ((σ 0 - p) / v).im)) =
      fun u : ℝ ↦ ((σ u - p) / v).im / u := by ext u; simp [hσ0_eq, div_eq_inv_mul]
  have hsl_ev_ne : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ((σ u - p) / v).im / u < -1 / 2 :=
    (hsub_0 ▸ hg_im_deriv.tendsto_slope_zero).eventually
      (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))
  have hε4_nhds : ∀ᶠ u in 𝓝 (0 : ℝ), |u| ≤ ε / 4 :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (by positivity : 0 < ε / 4))
      fun _ h ↦ by simpa [Real.dist_eq] using h
  have hδ_nhds (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ u in 𝓝 (0 : ℝ), σ u ∈ ball p δ :=
    hσ_deriv.continuousAt.preimage_mem_nhds (hσ0_eq.symm ▸ ball_mem_nhds p hδ)
  have hleft : v * (0 : ℂ) + p ∈ closure (C ∩ {q | 0 < ((q - (v * (0 : ℂ) + p)) / v).im}) := by
    rw [mul_zero, zero_add, Metric.mem_closure_iff]; intro δ hδ
    have hjoint : ∀ᶠ u in 𝓝[<] (0 : ℝ),
        u < 0 ∧ |u| ≤ ε / 4 ∧ σ u ∈ ball p δ ∧ ((σ u - p) / v).im / u < -1 / 2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hε4_nhds,
        nhdsWithin_le_nhds (hδ_nhds δ hδ),
        hsl_ev_ne.filter_mono (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h)] with u hu0 hu4 huδ hsl
      exact ⟨hu0, hu4, huδ, hsl⟩
    obtain ⟨u, hu0, hu4, huδ, hsl⟩ := hjoint.exists
    have hmul := mul_pos_of_neg_of_neg (hsl.trans (by norm_num)) hu0
    rw [div_mul_cancel₀ _ (ne_of_lt hu0)] at hmul
    exact ⟨σ u, ⟨hσ_mem u hu4, hmul⟩, by simpa [dist_comm] using huδ⟩
  have hright : v * (0 : ℂ) + p ∈ closure (C ∩ {q | ((q - (v * (0 : ℂ) + p)) / v).im < 0}) := by
    rw [mul_zero, zero_add, Metric.mem_closure_iff]; intro δ hδ
    have hjoint : ∀ᶠ u in 𝓝[>] (0 : ℝ),
        0 < u ∧ |u| ≤ ε / 4 ∧ σ u ∈ ball p δ ∧ ((σ u - p) / v).im / u < -1 / 2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hε4_nhds,
        nhdsWithin_le_nhds (hδ_nhds δ hδ),
        hsl_ev_ne.filter_mono (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)] with u hu0 hu4 huδ hsl
      exact ⟨hu0, hu4, huδ, hsl⟩
    obtain ⟨u, hu0, hu4, huδ, hsl⟩ := hjoint.exists
    have hmul := mul_neg_of_neg_of_pos (hsl.trans (by norm_num)) hu0
    rw [div_mul_cancel₀ _ (ne_of_gt hu0)] at hmul
    exact ⟨σ u, ⟨hσ_mem u hu4, hmul⟩, by simpa [dist_comm] using huδ⟩
  have hsep := TauCeti.Contour.mem_filledHull_or_mem_filledHull_of_isPreconnected_sdiff_singleton
    hC_jc.isCompact.isClosed hC_jc.isCompact.isBounded
    (⟨by linarith, hs_cross⟩ : (0 : ℝ) ∈ Ioo (-s_cross) s_cross)
    hseg_cross
    (by simpa using (hC_jc.isPathConnected_sdiff_singleton p).isConnected.isPreconnected)
    hleft hright
  have hD : IsJordanDomain (filledHull C \ C) := hC_jc.isJordanDomain_filledHull_sdiff
  have hfh_sub : filledHull C ⊆ Ω :=
    (TauCeti.filledHull_mono hC_sub_Ω).trans (hΩ.isSimplyConnected.filledHull_subset hΩ.isOpen)
  have hu_ge_D : ∀ z ∈ filledHull C \ C, u a ≤ u z := fun z hz ↦ by
    have hneg_le := hu.neg.subharmonicOn.mono (sdiff_subset.trans hfh_sub) |>.le_of_le_frontier
      hD.isOpen hD.isBounded
      (hu.continuousOn.mono (hC_jc.closure_filledHull_sdiff.symm ▸ hfh_sub)).neg
      (harmonicOnNhd_const (-u a)) continuousOn_const (fun x hx ↦ by
        change -u x ≤ -u a; linarith [hu_ge_C x (hC_jc.frontier_filledHull_sdiff ▸ hx)])
      z (subset_closure hz)
    change -u z ≤ -u a at hneg_le; linarith
  let w_ray (θ : ℝ) : ℂ := ((ε / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_ray_ball (θ : ℝ) : w_ray θ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact half_lt_self hε
  have hw_ray_im (θ : ℝ) : (w_ray θ).im = (ε / 2) * Real.sin θ := by
    simp [w_ray, Complex.exp_ofReal_mul_I_im]
  have hw_ray_pow (θ : ℝ) (hθ : (n : ℝ) * θ = Real.pi ∨ (n : ℝ) * θ = -Real.pi) :
      (w_ray θ ^ n).re < 0 := by
    have hexp : Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases hθ with h1 | h1 <;> rw [h1]
      · exact Complex.exp_pi_mul_I
      · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hp_eq : (w_ray θ ^ n).re = -(ε / 2) ^ n := by
      dsimp only [w_ray]; rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
      rw [show (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [hexp, mul_neg_one, Complex.neg_re, Complex.ofReal_re]
    linarith [hp_eq, pow_pos (half_pos hε) n]
  have h_sector_contra : ∀ (q_in : ℂ), q_in ∈ filledHull C → q_in ∈ e.source →
      ∀ (S : Set ℂ), S ⊆ ball (0 : ℂ) ε → Convex ℝ S → e q_in ∈ S →
      (∀ w ∈ S, e.symm w ∉ C) → ∀ (w_neg : ℂ), w_neg ∈ S → (w_neg ^ n).re < 0 → False := by
    intro q_in hq_fh hq_src S hS_ball hS_conv hq_S hS_miss w_neg hw_S hw_pow
    have hS_im_pre : IsPreconnected (e.symm '' S) := hS_conv.isPreconnected.image e.symm
      (hesymm_ana.continuousOn.mono (hS_ball.trans ((ball_subset_ball hε_lt_r.le).trans hball_t)))
    have hdisj : Disjoint (e.symm '' S) C :=
      Set.disjoint_left.mpr fun _ ⟨w, hwS, hweq⟩ hC ↦ hS_miss w hwS (hweq ▸ hC)
    have hwn_fh := hS_im_pre.subset_filledHull hdisj
      ⟨q_in, ⟨e q_in, hq_S, e.left_inv hq_src⟩, hq_fh⟩ ⟨w_neg, hw_S, rfl⟩
    have hwt : w_neg ∈ e.target := hball_t (ball_subset_ball hε_lt_r.le (hS_ball hw_S))
    have heq := he_u (e.symm w_neg) (e.map_target hwt); rw [e.right_inv hwt] at heq
    linarith [hu_ge_D (e.symm w_neg) ⟨hwn_fh, hS_miss w_neg hw_S⟩]
  have hseg_inv {w : ℂ} {t : unitInterval} (hw : w ∈ ball (0 : ℂ) ε)
      (ht : e.symm (segMap t) = e.symm w) : w = segMap t := by
    have h1 : e (e.symm (segMap t)) = e (e.symm w) := congrArg e ht
    rwa [e.right_inv (hball_t (hsegMap_ball t t.2)),
      e.right_inv (hball_t (ball_subset_ball hε_lt_r.le hw)), eq_comm] at h1
  have hpi_lt : Real.pi / (n : ℝ) < Real.pi := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    linarith [mul_lt_mul_of_pos_left hn1 Real.pi_pos]
  have hsin_pi_n : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) hpi_lt
  have hn_ne_r : (n : ℝ) ≠ 0 := by positivity
  rcases hsep with hq_neg | hq_pos
  · let q_neg := v * ((-s_cross : ℝ) : ℂ) + p
    have hq_ball : q_neg ∈ ball p η := hcross_ball (-s_cross) ⟨le_rfl, by linarith⟩
    have heq_im : (e q_neg).im < 0 := by
      simpa [h, hh0, q_neg] using hh_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, hs_cross.le⟩
        (by linarith : (-s_cross : ℝ) < 0)
    let S : Set ℂ := {w ∈ ball (0 : ℂ) ε | w.im < 0}
    have hS_conv : Convex ℝ S :=
      (convex_ball 0 ε).inter (convex_halfSpace_lt Complex.imLm.isLinear 0)
    have hS_miss : ∀ w ∈ S, e.symm w ∉ C := fun w hw hC ↦ by
      rcases hC with hα | ⟨t, ht⟩
      · exact hmiss_α' w hw.1 hα
      · have hweq := hseg_inv hw.1 ht
        have him_nn : 0 ≤ (segMap t).im := by
          dsimp only [segMap]; split_ifs with ht12
          · simp [w₀, Complex.real_smul]
          · simp only [w₁, ζ₁, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
            have h2pi_le : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
              have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
              linarith [mul_le_mul_of_nonneg_left hn2' Real.pi_pos.le]
            have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h2pi_le
            have ht_nn : 0 ≤ 2 * (t : ℝ) - 1 := by linarith [not_le.mp ht12]
            positivity
        linarith [hw.2, hweq ▸ him_nn]
    have hw_S : w_ray (-Real.pi / (n : ℝ)) ∈ S := ⟨hw_ray_ball _, by
      rw [hw_ray_im, show -Real.pi / (n : ℝ) = -(Real.pi / n) by ring, Real.sin_neg]
      exact mul_neg_of_pos_of_neg (half_pos hε) (neg_lt_zero.mpr hsin_pi_n)⟩
    exact h_sector_contra q_neg hq_neg (hball_η hq_ball).1 S (fun _ h ↦ h.1) hS_conv
      ⟨he_ball_ε q_neg hq_ball, heq_im⟩ hS_miss (w_ray (-Real.pi / (n : ℝ))) hw_S
      (hw_ray_pow _ (Or.inr (by field_simp)))
  · let q_pos := v * ((s_cross : ℝ) : ℂ) + p
    have hq_ball : q_pos ∈ ball p η := hcross_ball s_cross ⟨by linarith, le_rfl⟩
    have heq_im : 0 < (e q_pos).im := by
      simpa [h, hh0, q_pos] using
        hh_mono ⟨by linarith, hs_cross.le⟩ ⟨by linarith, le_rfl⟩ hs_cross
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · let S : Set ℂ := {w ∈ ball (0 : ℂ) ε | 0 < w.im}
      have hS_conv : Convex ℝ S :=
        (convex_ball 0 ε).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
      have hS_miss : ∀ w ∈ S, e.symm w ∉ C := fun w hw hC ↦ by
        rcases hC with hα | ⟨t, ht⟩
        · exact hmiss_α' w hw.1 hα
        · have hweq := hseg_inv hw.1 ht
          have hζ : ζ₁ = -1 := by
            dsimp only [ζ₁]
            rw [show ((2 * Real.pi / ((2 : ℕ) : ℝ) : ℝ) : ℂ) = Real.pi by push_cast; ring]
            exact Complex.exp_pi_mul_I
          have him0 : (segMap t).im = 0 := by
            dsimp only [segMap]; split_ifs <;> simp [w₀, w₁, hζ, Complex.real_smul]
          linarith [hw.2, hweq ▸ him0]
      have hw_S : w_ray (Real.pi / ((2 : ℕ) : ℝ)) ∈ S :=
        ⟨hw_ray_ball _, by rw [hw_ray_im]; exact mul_pos (half_pos hε) hsin_pi_n⟩
      exact h_sector_contra q_pos hq_pos (hball_η hq_ball).1 S (fun _ h ↦ h.1) hS_conv
        ⟨he_ball_ε q_pos hq_ball, heq_im⟩ hS_miss (w_ray (Real.pi / ((2 : ℕ) : ℝ))) hw_S
        (hw_ray_pow _ (Or.inl (by field_simp)))
    · let ζ₁c : ℂ := Complex.exp (((-2 * Real.pi / n : ℝ) : ℂ) * Complex.I)
      let S : Set ℂ := {w ∈ ball (0 : ℂ) ε | 0 < w.im ∧ (w * ζ₁c).im < 0}
      have hS_conv : Convex ℝ S := (convex_ball 0 ε).inter
        ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter
          (convex_halfSpace_lt (Complex.imLm.comp (LinearMap.mulRight ℝ ζ₁c)).isLinear 0))
      have hS_miss : ∀ w ∈ S, e.symm w ∉ C := fun w hw hC ↦ by
        rcases hC with hα | ⟨t, ht⟩
        · exact hmiss_α' w hw.1 hα
        · have hweq := hseg_inv hw.1 ht
          dsimp only [segMap] at hweq; split_ifs at hweq
          · have him0 : w.im = 0 := by rw [hweq]; simp [w₀, Complex.real_smul]
            linarith [hw.2.1]
          · have hzz : ζ₁ * ζ₁c = 1 := by
              dsimp only [ζ₁, ζ₁c]; rw [← Complex.exp_add]
              rw [show ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I +
                ((-2 * Real.pi / n : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
            have hmul0 : (w * ζ₁c).im = 0 := by
              rw [hweq, show (2 * (t : ℝ) - 1) • (t₁_p • w₁) * ζ₁c =
                (((2 * (t : ℝ) - 1) * t₁_p * (r / 2) : ℝ) : ℂ) * (ζ₁ * ζ₁c) by
                  simp [w₁, Complex.real_smul]; ring, hzz, mul_one, Complex.ofReal_im]
            linarith [hw.2.2]
      have hw_S : w_ray (Real.pi / (n : ℝ)) ∈ S := ⟨hw_ray_ball _,
        by rw [hw_ray_im]; exact mul_pos (half_pos hε) hsin_pi_n, by
          have hmul : w_ray (Real.pi / (n : ℝ)) * ζ₁c = w_ray (-Real.pi / (n : ℝ)) := by
            dsimp only [w_ray, ζ₁c]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [hmul, hw_ray_im, show -Real.pi / (n : ℝ) = -(Real.pi / n) by ring, Real.sin_neg]
          exact mul_neg_of_pos_of_neg (half_pos hε) (neg_lt_zero.mpr hsin_pi_n)⟩
      have hq_mul_im : (e q_pos * ζ₁c).im < 0 := by
        have htol_eq : tol = min (ε / 4) ((ε / 4) * Real.sin (2 * Real.pi / n)) :=
          ite_eq_left_iff.mpr fun h ↦ (h hn3).elim
        have hdiff_norm : ‖(e q_pos - ((ε / 2 : ℝ) : ℂ)) * ζ₁c‖ <
            (ε / 4) * Real.sin (2 * Real.pi / n) := by
          rw [norm_mul, show ‖ζ₁c‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
          exact (mem_ball_iff_norm.mp (hball_η hq_ball).2.2.2.1).trans_le
            (htol_eq ▸ min_le_right _ _)
        have him_mid : (((ε / 2 : ℝ) : ℂ) * ζ₁c).im = -(ε / 2) * Real.sin (2 * Real.pi / n) := by
          simp only [ζ₁c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            add_zero, Complex.exp_ofReal_mul_I_im,
            show -2 * Real.pi / (n : ℝ) = -(2 * Real.pi / n) by ring, Real.sin_neg]; ring
        have hlt_q := mul_lt_mul_of_pos_right (by linarith : ε / 4 < ε / 2) (hsin_2pi_pos hn3)
        rw [show e q_pos * ζ₁c =
          ((ε / 2 : ℝ) : ℂ) * ζ₁c + (e q_pos - ((ε / 2 : ℝ) : ℂ)) * ζ₁c by ring,
          Complex.add_im, him_mid]
        linarith [(abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hdiff_norm)).2, hlt_q]
      exact h_sector_contra q_pos hq_pos (hball_η hq_ball).1 S (fun _ h ↦ h.1) hS_conv
        ⟨he_ball_ε q_pos hq_ball, heq_im, hq_mul_im⟩ hS_miss (w_ray (Real.pi / (n : ℝ))) hw_S
        (hw_ray_pow _ (Or.inl (by field_simp)))

end LevelSeparationHelpers

end Papers.arxiv_2204_09769
