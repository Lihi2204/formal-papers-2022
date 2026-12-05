module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Characteristic Flows and Common Forward-Invariant Domains

Formalizes Section 2.1 (Common Forward-Invariant Domains, Definition 8) of `arXiv:2201.04526v4`,
together with the 1D holomorphic characteristic flow API for nonvanishing holomorphic vector
fields `V = lam⁻¹ ∂_x` on an open domain `X ⊆ ℂ`.

## Main definitions

- `Papers.arxiv_2201_04526.IsForwardTrajectory`: real-time forward integral curve `γ : ℝ → ℂ`
  of `γ'(t) = (lam (γ t))⁻¹` on `[0, ∞)` staying in `X`.
- `Papers.arxiv_2201_04526.IsForwardInvariantDomain`: open subset `U ⊆ X` admitting a global
  real forward trajectory in `U` from every initial point `x ∈ U`.
- `Papers.arxiv_2201_04526.IsCommonForwardInvariantDomain`: Definition 8 of `arXiv:2201.04526v4`,
  an open subset `U ⊆ X` that is simultaneously forward-invariant for all `N` vector fields
  `(lam i)⁻¹ ∂_x`.
- `Papers.arxiv_2201_04526.forwardFlow`: the canonical forward flow `(t, x) ↦ Φ^t(x)` on a
  forward-invariant domain `U`.

## Main results

- `Papers.arxiv_2201_04526.isForwardTrajectory_unique`: global uniqueness of forward
  trajectories on `[0, ∞)` for a nonvanishing holomorphic `lam` on an open set `X`.
- `Papers.arxiv_2201_04526.forwardFlow_add`: semigroup law `Φ^{s+t}(x) = Φ^t(Φ^s(x))`.
- `Papers.arxiv_2201_04526.differentiableOn_forwardFlow`: holomorphy of `x ↦ Φ^t(x)` on `U`
  for every `t ≥ 0`.
- `Papers.arxiv_2201_04526.continuousOn_forwardFlow`: joint continuity of `(t, x) ↦ Φ^t(x)` on
  `[0, ∞) × U`.
- `Papers.arxiv_2201_04526.forwardFlow_const` and
  `Papers.arxiv_2201_04526.isForwardInvariantDomain_const_iff`: explicit linear flows for
  constant vector fields.
- `Papers.arxiv_2201_04526.firstQuadrant_isCommonForwardInvariantDomain`: non-vacuity witness
  for Definition 8 on the first quadrant with constant fields `1` and `-I`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2201_04526

/-! ### Core Definitions -/

/-- A real-time forward trajectory of the holomorphic vector field `lam⁻¹ ∂_x` in `X` starting at
`x` is a curve `γ : ℝ → ℂ` with `γ 0 = x`, staying in `X` for `t ≥ 0`, and satisfying
`γ'(t) = (lam (γ t))⁻¹` within `[0, ∞)` for all `t ≥ 0`. -/
@[expose]
def IsForwardTrajectory (X : Set ℂ) (lam : ℂ → ℂ) (x : ℂ) (γ : ℝ → ℂ) : Prop :=
  γ 0 = x ∧ (∀ t : ℝ, 0 ≤ t → γ t ∈ X) ∧
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (lam (γ t))⁻¹ (Ici 0) t

/-- An open subset `U ⊆ X` is forward-invariant for `lam⁻¹ ∂_x` if from every `x ∈ U` there
exists a forward trajectory remaining in `U` for all `t ≥ 0`. -/
@[expose]
def IsForwardInvariantDomain (X : Set ℂ) (lam : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ U ⊆ X ∧ ∀ x ∈ U, ∃ γ : ℝ → ℂ, IsForwardTrajectory U lam x γ

/-- Definition 8 of `arXiv:2201.04526v4`: an open subset `U ⊆ X` is a common forward-invariant
domain for the vector fields `(lam 0)⁻¹ ∂_x, …, (lam (N - 1))⁻¹ ∂_x` if it is forward-invariant
for each `lam i`. -/
@[expose]
def IsCommonForwardInvariantDomain {N : ℕ} (X : Set ℂ) (lam : Fin N → ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ U ⊆ X ∧ ∀ i : Fin N, IsForwardInvariantDomain X (lam i) U

/-- Monotonicity of `IsForwardTrajectory` under enlargement of the ambient set. -/
theorem IsForwardTrajectory.mono {X Y : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {γ : ℝ → ℂ}
    (hγ : IsForwardTrajectory X lam x γ) (hXY : X ⊆ Y) :
    IsForwardTrajectory Y lam x γ :=
  ⟨hγ.1, fun t ht ↦ hXY (hγ.2.1 t ht), hγ.2.2⟩

/-- Every forward trajectory is continuous on `[0, ∞)`. -/
theorem IsForwardTrajectory.continuousOn {X : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {γ : ℝ → ℂ}
    (hγ : IsForwardTrajectory X lam x γ) :
    ContinuousOn γ (Ici 0) :=
  fun t ht ↦ (hγ.2.2 t ht).continuousWithinAt

/-- Shifting a forward trajectory by `s ≥ 0` yields a forward trajectory starting at `γ s`. -/
theorem IsForwardTrajectory.shift {X : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {γ : ℝ → ℂ}
    (hγ : IsForwardTrajectory X lam x γ) {s : ℝ} (hs : 0 ≤ s) :
    IsForwardTrajectory X lam (γ s) (fun t ↦ γ (s + t)) := by
  refine ⟨by simp, fun t ht ↦ hγ.2.1 (s + t) (add_nonneg hs ht), fun t ht ↦ ?_⟩
  have hlin : HasDerivWithinAt (fun u : ℝ ↦ s + u) 1 (Ici 0) t :=
    ((hasDerivAt_id t).const_add s).hasDerivWithinAt
  have hmaps : MapsTo (fun u : ℝ ↦ s + u) (Ici 0) (Ici 0) :=
    fun u hu ↦ add_nonneg hs hu
  have hcomp := (hγ.2.2 (s + t) (add_nonneg hs ht)).scomp t hlin hmaps
  rw [one_smul] at hcomp
  exact hcomp

/-! ### Local Rectification Charts and Uniqueness -/

/-- Chain rule for composing a `ℂ`-differentiable function `f : ℂ → ℂ` with an `ℝ`-differentiable
curve `γ : ℝ → ℂ`. -/
private lemma hasDerivWithinAt_comp_complex {f : ℂ → ℂ} {γ : ℝ → ℂ} {f' v : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivAt f f' (γ t)) (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun u ↦ f (γ u)) (f' * v) s t := by
  have hfR : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) (γ t) :=
    hf.hasFDerivAt.restrictScalars ℝ
  have hcomp := hfR.comp_hasDerivWithinAt t hγ
  have hval :
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) v = f' * v := by
    simp [mul_comm]
  rw [hval] at hcomp
  exact hcomp

/-- Chain rule for composing a `ℂ`-differentiable function `f : ℂ → ℂ` with an `ℝ`-differentiable
curve `γ : ℝ → ℂ` (unrestricted derivative). -/
private lemma hasDerivAt_comp_complex {f : ℂ → ℂ} {γ : ℝ → ℂ} {f' v : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun u ↦ f (γ u)) (f' * v) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_comp_complex hf hγ.hasDerivWithinAt

/-- A curve with zero derivative within a convex subset of `ℝ` is constant on that subset. -/
private lemma eq_of_hasDerivWithinAt_zero_convex {f : ℝ → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f b = f a := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) ha hb
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- Clopenness bootstrap on `[0, T]`: two continuous curves agreeing at `0` that agree locally
around every point of equality agree on all of `[0, T]`. -/
private lemma eqOn_Icc_of_local_eq {f g : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (h0 : f 0 = g 0)
    (hloc : ∀ t ∈ Icc 0 T, f t = g t →
      ∃ η > 0, ∀ s ∈ Icc 0 T, |s - t| < η → f s = g s) :
    ∀ t ∈ Icc 0 T, f t = g t := by
  let S : Set (Icc (0 : ℝ) T) := {t | f t.1 = g t.1}
  have hclosed : IsClosed S := isClosed_eq hf.domRestrict hg.domRestrict
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨η, hη, hη_eq⟩ := hloc t.1 t.2 ht
    rw [Metric.mem_nhds_iff]
    refine ⟨η, hη, fun s hs ↦ hη_eq s.1 s.2 ?_⟩
    simpa [Subtype.dist_eq, Real.dist_eq] using hs
  have hne : S.Nonempty := ⟨⟨0, left_mem_Icc.mpr hT⟩, h0⟩
  have : ConnectedSpace (Icc (0 : ℝ) T) := Subtype.connectedSpace (isConnected_Icc hT)
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  intro t ht
  have : (⟨t, ht⟩ : Icc (0 : ℝ) T) ∈ S := by rw [huniv]; trivial
  exact this

/-- Straight-line primitive of a holomorphic function `lam` on an open ball `ball z₀ r ⊆ X`. -/
private lemma exists_local_primitive {X : Set ℂ} {lam : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hball : ball z₀ r ⊆ X) :
    ∃ F : ℂ → ℂ, ∀ z ∈ ball z₀ r, HasDerivAt F (lam z) z := by
  let g : ℂ → ℝ → ℂ := fun z s ↦ lam (z₀ + (s : ℂ) * (z - z₀)) * (z - z₀)
  let g' : ℂ → ℝ → ℂ := fun z s ↦
    deriv lam (z₀ + (s : ℂ) * (z - z₀)) * (s : ℂ) * (z - z₀) +
      lam (z₀ + (s : ℂ) * (z - z₀))
  refine ⟨fun z ↦ ∫ s in (0 : ℝ)..1, g z s, fun z hz ↦ ?_⟩
  have hseg : ∀ w ∈ ball z₀ r, ∀ s ∈ [[(0 : ℝ), 1]],
      z₀ + (s : ℂ) * (w - z₀) ∈ ball z₀ r := by
    intro w hw s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    have hw' : ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    calc s * ‖w - z₀‖ ≤ 1 * ‖w - z₀‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖w - z₀‖ := one_mul _
      _ < r := hw'
  have hlam_deriv : DifferentiableOn ℂ (deriv lam) X := hlam.deriv hX
  have hlam_hasDeriv : ∀ w ∈ ball z₀ r, ∀ s ∈ [[(0 : ℝ), 1]],
      HasDerivAt lam (deriv lam (z₀ + (s : ℂ) * (w - z₀))) (z₀ + (s : ℂ) * (w - z₀)) :=
    fun w hw s hs ↦ (hlam.differentiableAt (hX.mem_nhds (hball (hseg w hw s hs)))).hasDerivAt
  have hg_hasDeriv : ∀ w ∈ ball z₀ r, ∀ s ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun u ↦ g u s) (g' w s) w := by
    intro w hw s hs
    have haff : HasDerivAt (fun u : ℂ ↦ z₀ + (s : ℂ) * (u - z₀)) (s : ℂ) w := by
      simpa using (((hasDerivAt_id w).sub_const z₀).const_mul (s : ℂ)).const_add z₀
    have hcomp := (hlam_hasDeriv w hw s hs).comp w haff
    have hprod := hcomp.mul ((hasDerivAt_id w).sub_const z₀)
    convert hprod using 1
    · ext u; rfl
    · simp only [g', Function.comp_def, id_eq]; ring
  have hseg_cont : ContinuousOn (fun p : ℂ × ℝ ↦ z₀ + (p.2 : ℂ) * (p.1 - z₀))
      (ball z₀ r ×ˢ [[(0 : ℝ), 1]]) :=
    continuousOn_const.add
      ((Complex.continuous_ofReal.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).mul
        (continuousOn_fst.sub continuousOn_const))
  have hseg_maps : MapsTo (fun p : ℂ × ℝ ↦ z₀ + (p.2 : ℂ) * (p.1 - z₀))
      (ball z₀ r ×ˢ [[(0 : ℝ), 1]]) X :=
    fun p hp ↦ hball (hseg p.1 hp.1 p.2 hp.2)
  have hF₁ : ContinuousOn g.uncurry (ball z₀ r ×ˢ [[(0 : ℝ), 1]]) :=
    (hlam.continuousOn.comp hseg_cont hseg_maps).mul
      (continuousOn_fst.sub continuousOn_const)
  have hF₂ : ∀ s ∈ [[(0 : ℝ), 1]], DifferentiableOn ℂ (fun w ↦ g w s) (ball z₀ r) :=
    fun s hs w hw ↦ (hg_hasDeriv w hw s hs).differentiableAt.differentiableWithinAt
  have hfderiv_eq : ∀ p ∈ ball z₀ r ×ˢ [[(0 : ℝ), 1]],
      fderiv ℂ (fun u ↦ g u p.2) p.1 =
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g' p.1 p.2) :=
    fun p hp ↦ (hg_hasDeriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hg'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ g' p.1 p.2)
      (ball z₀ r ×ˢ [[(0 : ℝ), 1]]) :=
    (((hlam_deriv.continuousOn.comp hseg_cont hseg_maps).mul
      (Complex.continuous_ofReal.continuousOn.comp continuousOn_snd
        (mapsTo_univ _ _))).mul (continuousOn_fst.sub continuousOn_const)).add
      (hlam.continuousOn.comp hseg_cont hseg_maps)
  have hsmul_cont : Continuous
      (fun c : ℂ ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous
  have hF₃ : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun u ↦ g u p.2) p.1)
      (ball z₀ r ×ˢ [[(0 : ℝ), 1]]) :=
    (hsmul_cont.continuousOn.comp hg'_cont (mapsTo_univ _ _)).congr hfderiv_eq
  have hFderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (isOpen_ball.mem_nhds hz) hF₁ hF₂ hF₃
  have hint_fderiv : IntervalIntegrable (fun s : ℝ ↦ fderiv ℂ (fun u ↦ g u s) z)
      volume 0 1 :=
    (hF₃.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨hz, hs⟩)).intervalIntegrable
  have hval : (∫ s in (0 : ℝ)..1, fderiv ℂ (fun u ↦ g u s) z) 1 =
      ∫ s in (0 : ℝ)..1, g' z s := by
    have hcomm :=
      (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).intervalIntegral_comp_comm hint_fderiv
    change ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
        (∫ s in (0 : ℝ)..1, fderiv ℂ (fun u ↦ g u s) z) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp [hfderiv_eq (z, s) ⟨hz, hs⟩]
  have hFTC : ∫ s in (0 : ℝ)..1, g' z s = lam z := by
    let h : ℝ → ℂ := fun s ↦ (s : ℂ) * lam (z₀ + (s : ℂ) * (z - z₀))
    have hh : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt h (g' z s) s := by
      intro s hs
      have hline : HasDerivAt (fun u : ℝ ↦ z₀ + (u : ℂ) * (z - z₀)) (z - z₀) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (z - z₀)).const_add z₀
      have hcomp := hasDerivAt_comp_complex (γ := fun u : ℝ ↦ z₀ + (u : ℂ) * (z - z₀))
        (hlam_hasDeriv z hz s hs) hline
      have hprod := Complex.ofRealCLM.hasDerivAt.mul hcomp
      convert hprod using 1
      · ext u; rfl
      · simp only [g', Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
    have hint_g' : IntervalIntegrable (fun s : ℝ ↦ g' z s) volume 0 1 :=
      (hg'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hz, hs⟩)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hint_g']
    simp [h]
  have hderiv := hFderiv.hasDerivAt
  rw [hval, hFTC] at hderiv
  exact hderiv

/-- Local holomorphic rectification chart around `z₀ ∈ X`: a local primitive `F` of `lam` and
its holomorphic inverse `G` mapping `ball (F z₀) ε` into `ball z₀ δ₁`, with `ball z₀ δ` mapped
into `ball (F z₀) (ε / 2)`. -/
private structure LocalChart (X : Set ℂ) (lam : ℂ → ℂ) (z₀ : ℂ) where
  F : ℂ → ℂ
  G : ℂ → ℂ
  δ₁ : ℝ
  ε : ℝ
  δ : ℝ
  hδ₁_pos : 0 < δ₁
  hε_pos : 0 < ε
  hδ_pos : 0 < δ
  hδ_le : δ ≤ δ₁
  hball_sub : ball z₀ δ₁ ⊆ X
  hF_deriv : ∀ z ∈ ball z₀ δ₁, HasDerivAt F (lam z) z
  hGF : ∀ z ∈ ball z₀ δ₁, G (F z) = z
  hFG : ∀ w ∈ ball (F z₀) ε, F (G w) = w
  hG_maps : ∀ w ∈ ball (F z₀) ε, G w ∈ ball z₀ δ₁
  hG_diff : DifferentiableOn ℂ G (ball (F z₀) ε)
  hF_maps : ∀ z ∈ ball z₀ δ, F z ∈ ball (F z₀) (ε / 2)

/-- Existence of a local holomorphic rectification chart around any `z₀ ∈ X` where `lam` is
holomorphic and nonvanishing. -/
private lemma exists_localChart {X : Set ℂ} {lam : ℂ → ℂ} {z₀ : ℂ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hz₀ : z₀ ∈ X) : Nonempty (LocalChart X lam z₀) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hX z₀ hz₀
  obtain ⟨F, hF_deriv⟩ := exists_local_primitive hX hlam hr_sub
  have hF_strict : ∀ z ∈ ball z₀ r, HasStrictDerivAt F (lam z) z := by
    intro z hz
    have hder : ∀ᶠ y in 𝓝 z, HasDerivAt F (lam y) y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hF_deriv
    have hcont : ContinuousAt lam z :=
      hlam.continuousOn.continuousAt (hX.mem_nhds (hr_sub hz))
    exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt hder hcont
  have hF0 : HasStrictDerivAt F (lam z₀) z₀ := hF_strict z₀ (mem_ball_self hr_pos)
  have hlam0 : lam z₀ ≠ 0 := hlam_ne z₀ hz₀
  let G : ℂ → ℂ := hF0.localInverse F (lam z₀) z₀ hlam0
  have hleft : ∀ᶠ z in 𝓝 z₀, G (F z) = z := hF0.eventually_left_inverse hlam0
  have hright : ∀ᶠ w in 𝓝 (F z₀), F (G w) = w := hF0.eventually_right_inverse hlam0
  have hG0_deriv : HasStrictDerivAt G (lam z₀)⁻¹ (F z₀) := hF0.to_localInverse hlam0
  have hG0_val : G (F z₀) = z₀ := hleft.self_of_nhds
  obtain ⟨δ₁', hδ₁'_pos, hδ₁'_left⟩ := Metric.eventually_nhds_iff_ball.mp hleft
  let δ₁ : ℝ := min r δ₁'
  have hδ₁_pos : 0 < δ₁ := lt_min hr_pos hδ₁'_pos
  have hδ₁_sub_r : ball z₀ δ₁ ⊆ ball z₀ r := Metric.ball_subset_ball (min_le_left _ _)
  have hδ₁_left : ∀ z ∈ ball z₀ δ₁, G (F z) = z :=
    fun z hz ↦ hδ₁'_left z (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hG_ev_mem : ∀ᶠ w in 𝓝 (F z₀), G w ∈ ball z₀ δ₁ := by
    have : G ⁻¹' ball z₀ δ₁ ∈ 𝓝 (F z₀) :=
      hG0_deriv.hasDerivAt.continuousAt.preimage_mem_nhds
        (by rw [hG0_val]; exact isOpen_ball.mem_nhds (mem_ball_self hδ₁_pos))
    exact this
  obtain ⟨ε, hε_pos, hε_prop⟩ := Metric.eventually_nhds_iff_ball.mp (hright.and hG_ev_mem)
  have hG_diff : DifferentiableOn ℂ G (ball (F z₀) ε) := by
    intro w hw
    have hGw : G w ∈ ball z₀ δ₁ := (hε_prop w hw).2
    have hFGw : F (G w) = w := (hε_prop w hw).1
    have hF_gw : HasStrictDerivAt F (lam (G w)) (G w) := hF_strict (G w) (hδ₁_sub_r hGw)
    have hlam_gw : lam (G w) ≠ 0 := hlam_ne (G w) (hr_sub (hδ₁_sub_r hGw))
    have hleft_gw : ∀ᶠ y in 𝓝 (G w), G (F y) = y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hGw) hδ₁_left
    have hG_w : HasStrictDerivAt G (lam (G w))⁻¹ (F (G w)) :=
      hF_gw.to_local_left_inverse hlam_gw hleft_gw
    rw [hFGw] at hG_w
    exact hG_w.hasDerivAt.differentiableAt.differentiableWithinAt
  have hF_ev_mem : ∀ᶠ z in 𝓝 z₀, F z ∈ ball (F z₀) (ε / 2) :=
    hF0.hasDerivAt.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hε_pos)))
  obtain ⟨δ', hδ'_pos, hδ'_maps⟩ := Metric.eventually_nhds_iff_ball.mp hF_ev_mem
  let δ : ℝ := min δ₁ δ'
  refine ⟨⟨F, G, δ₁, ε, δ, hδ₁_pos, hε_pos, lt_min hδ₁_pos hδ'_pos, min_le_left _ _,
    hδ₁_sub_r.trans hr_sub, fun z hz ↦ hF_deriv z (hδ₁_sub_r hz), hδ₁_left,
    fun w hw ↦ (hε_prop w hw).1, fun w hw ↦ (hε_prop w hw).2, hG_diff,
    fun z hz ↦ hδ'_maps z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩⟩

/-- Along any forward trajectory staying inside a chart's ball `ball z₀ δ₁` on a convex subset
`J ⊆ [0, ∞)`, `t ↦ F (γ t) - (t : ℂ)` is constant on `J`. -/
private lemma LocalChart.sub_const_along_trajectory {X : Set ℂ} {lam : ℂ → ℂ} {z₀ x : ℂ}
    {γ : ℝ → ℂ} (c : LocalChart X lam z₀) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hγ : IsForwardTrajectory X lam x γ) {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_nonneg : J ⊆ Ici 0) (hJ_ball : ∀ t ∈ J, γ t ∈ ball z₀ c.δ₁)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    c.F (γ b) - (b : ℂ) = c.F (γ a) - (a : ℂ) := by
  refine eq_of_hasDerivWithinAt_zero_convex (f := fun t : ℝ ↦ c.F (γ t) - (t : ℂ))
    hJ_conv (fun t ht ↦ ?_) ha hb
  have hFγ := hasDerivWithinAt_comp_complex (c.hF_deriv (γ t) (hJ_ball t ht))
    ((hγ.2.2 t (hJ_nonneg ht)).mono hJ_nonneg)
  have hmul : lam (γ t) * (lam (γ t))⁻¹ = 1 :=
    mul_inv_cancel₀ (hlam_ne (γ t) (c.hball_sub (hJ_ball t ht)))
  rw [hmul] at hFγ
  have hsub := hFγ.sub Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt
  convert hsub using 1
  · ext u; rfl
  · simp

/-- Global uniqueness of forward trajectories on `[0, ∞)` for a nonvanishing holomorphic
vector field `lam⁻¹ ∂_x` on an open set `X`. -/
theorem isForwardTrajectory_unique {X : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hγ₁ : IsForwardTrajectory X lam x γ₁) (hγ₂ : IsForwardTrajectory X lam x γ₂)
    {t : ℝ} (ht : 0 ≤ t) :
    γ₁ t = γ₂ t := by
  refine eqOn_Icc_of_local_eq ht (hγ₁.continuousOn.mono Icc_subset_Ici_self)
    (hγ₂.continuousOn.mono Icc_subset_Ici_self) (by rw [hγ₁.1, hγ₂.1]) ?_ t
    (right_mem_Icc.mpr ht)
  intro t₀ ht₀ heq
  have hz₀ : γ₁ t₀ ∈ X := hγ₁.2.1 t₀ ht₀.1
  obtain ⟨c⟩ := exists_localChart hX hlam hlam_ne hz₀
  have h1_ev : ∀ᶠ s in 𝓝[Ici 0] t₀, γ₁ s ∈ ball (γ₁ t₀) c.δ₁ :=
    (hγ₁.continuousOn t₀ ht₀.1).preimage_mem_nhdsWithin
      (isOpen_ball.mem_nhds (mem_ball_self c.hδ₁_pos))
  have h2_ev : ∀ᶠ s in 𝓝[Ici 0] t₀, γ₂ s ∈ ball (γ₁ t₀) c.δ₁ := by
    have hmem : ball (γ₁ t₀) c.δ₁ ∈ 𝓝 (γ₂ t₀) := by
      rw [← heq]; exact isOpen_ball.mem_nhds (mem_ball_self c.hδ₁_pos)
    exact (hγ₂.continuousOn t₀ ht₀.1).preimage_mem_nhdsWithin hmem
  obtain ⟨η₁, hη₁, h1_ball⟩ := Metric.mem_nhdsWithin_iff.mp h1_ev
  obtain ⟨η₂, hη₂, h2_ball⟩ := Metric.mem_nhdsWithin_iff.mp h2_ev
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hdist ↦ ?_⟩
  let J : Set ℝ := Icc 0 t ∩ Ioo (t₀ - min η₁ η₂) (t₀ + min η₁ η₂)
  have hJ_conv : Convex ℝ J := (convex_Icc 0 t).inter (convex_Ioo _ _)
  have hJ_nonneg : J ⊆ Ici 0 := fun u hu ↦ hu.1.1
  have hJ_mem1 : ∀ u ∈ J, γ₁ u ∈ ball (γ₁ t₀) c.δ₁ := fun u hu ↦
    h1_ball ⟨by rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hu.2.1,
      hu.2.2, min_le_left η₁ η₂], hu.1.1⟩
  have hJ_mem2 : ∀ u ∈ J, γ₂ u ∈ ball (γ₁ t₀) c.δ₁ := fun u hu ↦
    h2_ball ⟨by rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hu.2.1,
      hu.2.2, min_le_right η₁ η₂], hu.1.1⟩
  have ht₀J : t₀ ∈ J := ⟨ht₀, by linarith [lt_min hη₁ hη₂], by linarith [lt_min hη₁ hη₂]⟩
  have hsJ : s ∈ J := ⟨hs, (abs_sub_lt_iff.mp hdist).2 |> fun h ↦ by linarith,
    (abs_sub_lt_iff.mp hdist).1 |> fun h ↦ by linarith⟩
  have hF1 := c.sub_const_along_trajectory hlam_ne hγ₁ hJ_conv hJ_nonneg hJ_mem1 ht₀J hsJ
  have hF2 := c.sub_const_along_trajectory hlam_ne hγ₂ hJ_conv hJ_nonneg hJ_mem2 ht₀J hsJ
  have hF0 : c.F (γ₁ t₀) = c.F (γ₂ t₀) := congrArg c.F heq
  have hFeq : c.F (γ₁ s) = c.F (γ₂ s) := by linear_combination hF1 - hF2 + hF0
  calc γ₁ s = c.G (c.F (γ₁ s)) := (c.hGF (γ₁ s) (hJ_mem1 s hsJ)).symm
    _ = c.G (c.F (γ₂ s)) := by rw [hFeq]
    _ = γ₂ s := c.hGF (γ₂ s) (hJ_mem2 s hsJ)

/-- Explicit local formula in a rectification chart: any forward trajectory starting at
`x ∈ ball z₀ c.δ` agrees with `t ↦ c.G (c.F x + (t : ℂ))` for all `t ∈ [0, c.ε / 2)`. -/
private lemma LocalChart.trajectory_eq_local {X : Set ℂ} {lam : ℂ → ℂ} {z₀ x : ℂ} {γ : ℝ → ℂ}
    (c : LocalChart X lam z₀) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hγ : IsForwardTrajectory X lam x γ) (hx : x ∈ ball z₀ c.δ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < c.ε / 2) :
    γ t = c.G (c.F x + (t : ℂ)) := by
  have hmaps_t : ∀ s ∈ Icc 0 t, c.F x + (s : ℂ) ∈ ball (c.F z₀) c.ε := by
    intro s hs
    have hFx : dist (c.F x) (c.F z₀) < c.ε / 2 := c.hF_maps x hx
    rw [dist_eq_norm] at hFx
    rw [mem_ball, dist_eq_norm]
    calc ‖c.F x + (s : ℂ) - c.F z₀‖
        = ‖(c.F x - c.F z₀) + (s : ℂ)‖ := by ring_nf
      _ ≤ ‖c.F x - c.F z₀‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ = ‖c.F x - c.F z₀‖ + s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
      _ < c.ε / 2 + c.ε / 2 := add_lt_add hFx (lt_of_le_of_lt hs.2 ht)
      _ = c.ε := add_halves c.ε
  have hg_cont : ContinuousOn (fun s : ℝ ↦ c.G (c.F x + (s : ℂ))) (Icc 0 t) :=
    c.hG_diff.continuousOn.comp
      (continuousOn_const.add Complex.continuous_ofReal.continuousOn) hmaps_t
  have h0 : γ 0 = c.G (c.F x + ((0 : ℝ) : ℂ)) := by
    rw [hγ.1, Complex.ofReal_zero, add_zero, c.hGF x (Metric.ball_subset_ball c.hδ_le hx)]
  refine eqOn_Icc_of_local_eq ht0 (hγ.continuousOn.mono Icc_subset_Ici_self) hg_cont h0 ?_ t
    (right_mem_Icc.mpr ht0)
  intro t₀ ht₀ heq
  have hmem₀ : γ t₀ ∈ ball z₀ c.δ₁ := by
    rw [heq]; exact c.hG_maps _ (hmaps_t t₀ ht₀)
  have h_ev : ∀ᶠ s in 𝓝[Ici 0] t₀, γ s ∈ ball z₀ c.δ₁ :=
    (hγ.continuousOn t₀ ht₀.1).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds hmem₀)
  obtain ⟨η, hη, hball_η⟩ := Metric.mem_nhdsWithin_iff.mp h_ev
  refine ⟨η, hη, fun s hs hdist ↦ ?_⟩
  let J : Set ℝ := Icc 0 t ∩ Ioo (t₀ - η) (t₀ + η)
  have hJ_conv : Convex ℝ J := (convex_Icc 0 t).inter (convex_Ioo _ _)
  have hJ_nonneg : J ⊆ Ici 0 := fun u hu ↦ hu.1.1
  have hJ_ball : ∀ u ∈ J, γ u ∈ ball z₀ c.δ₁ := fun u hu ↦
    hball_η ⟨by rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hu.2.1,
      hu.2.2], hu.1.1⟩
  have ht₀J : t₀ ∈ J := ⟨ht₀, by linarith, by linarith⟩
  have hsJ : s ∈ J := ⟨hs, (abs_sub_lt_iff.mp hdist).2 |> fun h ↦ by linarith,
    (abs_sub_lt_iff.mp hdist).1 |> fun h ↦ by linarith⟩
  have hconst := c.sub_const_along_trajectory hlam_ne hγ hJ_conv hJ_nonneg hJ_ball ht₀J hsJ
  have hFt₀ : c.F (γ t₀) = c.F x + (t₀ : ℂ) := by
    rw [heq, c.hFG _ (hmaps_t t₀ ht₀)]
  have hFs : c.F (γ s) = c.F x + (s : ℂ) := by
    rw [hFt₀] at hconst
    linear_combination hconst
  calc γ s = c.G (c.F (γ s)) := (c.hGF (γ s) (hJ_ball s hsJ)).symm
    _ = c.G (c.F x + (s : ℂ)) := by rw [hFs]

/-! ### Canonical Forward Flow and Full API -/

/-- The canonical forward flow `Φ^t(x)` of `lam⁻¹ ∂_x` on a forward-invariant domain `U ⊆ X`.
For `x ∈ U` when `IsForwardInvariantDomain X lam U`, it evaluates a chosen forward trajectory in
`U` starting at `x`; outside that regime it defaults to `x`. -/
noncomputable def forwardFlow (X : Set ℂ) (lam : ℂ → ℂ) (U : Set ℂ) (t : ℝ) (x : ℂ) : ℂ := by
  classical
  exact if h : IsForwardInvariantDomain X lam U ∧ x ∈ U then
    Classical.choose (h.1.2.2 x h.2) t
  else x

/-- At time `t = 0`, the forward flow is the identity map. -/
@[simp]
theorem forwardFlow_zero (X : Set ℂ) (lam : ℂ → ℂ) (U : Set ℂ) (x : ℂ) :
    forwardFlow X lam U 0 x = x := by
  classical
  unfold forwardFlow
  split_ifs with h
  · exact (Classical.choose_spec (h.1.2.2 x h.2)).1
  · rfl

/-- For `x ∈ U` and `t ≥ 0`, `forwardFlow X lam U t x` remains in `U`. -/
theorem forwardFlow_mem {X U : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {t : ℝ}
    (hinv : IsForwardInvariantDomain X lam U) (hx : x ∈ U) (ht : 0 ≤ t) :
    forwardFlow X lam U t x ∈ U := by
  classical
  unfold forwardFlow
  split_ifs with h
  · exact (Classical.choose_spec (hinv.2.2 x hx)).2.1 t ht
  · exact (h ⟨hinv, hx⟩).elim

/-- Along `[0, ∞)`, `s ↦ forwardFlow X lam U s x` solves `γ'(t) = (lam (γ t))⁻¹`. -/
theorem hasDerivWithinAt_forwardFlow {X U : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {t : ℝ}
    (hinv : IsForwardInvariantDomain X lam U) (hx : x ∈ U) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ forwardFlow X lam U s x)
      (lam (forwardFlow X lam U t x))⁻¹ (Ici 0) t := by
  classical
  have hfun : (fun s : ℝ ↦ forwardFlow X lam U s x) = Classical.choose (hinv.2.2 x hx) := by
    ext s
    unfold forwardFlow
    split_ifs with h
    · rfl
    · exact (h ⟨hinv, hx⟩).elim
  have htval : forwardFlow X lam U t x = Classical.choose (hinv.2.2 x hx) t :=
    congr_fun hfun t
  rw [hfun, htval]
  exact (Classical.choose_spec (hinv.2.2 x hx)).2.2 t ht

/-- The curve `t ↦ forwardFlow X lam U t x` is a forward trajectory in `U` starting at `x`. -/
theorem isForwardTrajectory_forwardFlow {X U : Set ℂ} {lam : ℂ → ℂ} {x : ℂ}
    (hinv : IsForwardInvariantDomain X lam U) (hx : x ∈ U) :
    IsForwardTrajectory U lam x (fun t ↦ forwardFlow X lam U t x) :=
  ⟨forwardFlow_zero X lam U x, fun _ ht ↦ forwardFlow_mem hinv hx ht,
    fun _ ht ↦ hasDerivWithinAt_forwardFlow hinv hx ht⟩

/-- Chain rule along the forward flow: composing a `ℂ`-differentiable function `f` with
`s ↦ forwardFlow X lam U s x` has derivative `f' * (lam (forwardFlow X lam U t x))⁻¹`. -/
theorem hasDerivWithinAt_comp_forwardFlow {X U : Set ℂ} {lam f : ℂ → ℂ} {f' x : ℂ} {t : ℝ}
    (hinv : IsForwardInvariantDomain X lam U) (hx : x ∈ U) (ht : 0 ≤ t)
    (hf : HasDerivAt f f' (forwardFlow X lam U t x)) :
    HasDerivWithinAt (fun s : ℝ ↦ f (forwardFlow X lam U s x))
      (f' * (lam (forwardFlow X lam U t x))⁻¹) (Ici 0) t :=
  hasDerivWithinAt_comp_complex hf (hasDerivWithinAt_forwardFlow hinv hx ht)

/-- Uniqueness matching any forward trajectory in `X` starting at `x ∈ U` to `forwardFlow`. -/
theorem forwardFlow_eq_of_isForwardTrajectory {X U : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {γ : ℝ → ℂ}
    {t : ℝ} (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hinv : IsForwardInvariantDomain X lam U) (hx : x ∈ U)
    (hγ : IsForwardTrajectory X lam x γ) (ht : 0 ≤ t) :
    forwardFlow X lam U t x = γ t :=
  isForwardTrajectory_unique hX hlam hlam_ne
    ((isForwardTrajectory_forwardFlow hinv hx).mono hinv.2.1) hγ ht

/-- Semigroup law for the forward flow: `Φ^{s + t}(x) = Φ^t(Φ^s(x))` for `s, t ≥ 0`. -/
theorem forwardFlow_add {X U : Set ℂ} {lam : ℂ → ℂ} {x : ℂ} {s t : ℝ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hinv : IsForwardInvariantDomain X lam U) (hx : x ∈ U) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    forwardFlow X lam U (s + t) x = forwardFlow X lam U t (forwardFlow X lam U s x) := by
  have h1 : IsForwardTrajectory X lam (forwardFlow X lam U s x)
      (fun u ↦ forwardFlow X lam U (s + u) x) :=
    ((isForwardTrajectory_forwardFlow hinv hx).mono hinv.2.1).shift hs
  have h2 : IsForwardTrajectory X lam (forwardFlow X lam U s x)
      (fun u ↦ forwardFlow X lam U u (forwardFlow X lam U s x)) :=
    (isForwardTrajectory_forwardFlow hinv (forwardFlow_mem hinv hx hs)).mono hinv.2.1
  exact isForwardTrajectory_unique hX hlam hlam_ne h1 h2 ht

/-- Local holomorphy and explicit formula for `forwardFlow` around any `z₀ ∈ U`: there exist
`δ > 0`, `τ > 0` with `ball z₀ δ ⊆ U` such that `forwardFlow X lam U t` is holomorphic on
`ball z₀ δ` for all `0 ≤ t < τ`, and jointly continuous on `Ico 0 τ ×ˢ ball z₀ δ`. -/
private lemma exists_local_flow_regularity {X U : Set ℂ} {lam : ℂ → ℂ} {z₀ : ℂ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hinv : IsForwardInvariantDomain X lam U) (hz₀ : z₀ ∈ U) :
    ∃ δ > 0, ∃ τ > 0, ball z₀ δ ⊆ U ∧
      (∀ t : ℝ, 0 ≤ t → t < τ → DifferentiableOn ℂ (forwardFlow X lam U t) (ball z₀ δ)) ∧
      ContinuousOn (fun p : ℝ × ℂ ↦ forwardFlow X lam U p.1 p.2) (Ico 0 τ ×ˢ ball z₀ δ) := by
  obtain ⟨c⟩ := exists_localChart hX hlam hlam_ne (hinv.2.1 hz₀)
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hinv.1 z₀ hz₀
  let δ : ℝ := min c.δ rU
  have hδ_pos : 0 < δ := lt_min c.hδ_pos hrU_pos
  have hδ_sub_c : ball z₀ δ ⊆ ball z₀ c.δ := Metric.ball_subset_ball (min_le_left _ _)
  have hδ_sub_U : ball z₀ δ ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hrU_sub
  have hτ_pos : 0 < c.ε / 2 := half_pos c.hε_pos
  have hformula : ∀ t : ℝ, 0 ≤ t → t < c.ε / 2 → ∀ x ∈ ball z₀ δ,
      forwardFlow X lam U t x = c.G (c.F x + (t : ℂ)) :=
    fun t ht0 ht x hx ↦ c.trajectory_eq_local hlam_ne
      ((isForwardTrajectory_forwardFlow hinv (hδ_sub_U hx)).mono hinv.2.1)
      (hδ_sub_c hx) ht0 ht
  have hmaps : ∀ t : ℝ, 0 ≤ t → t < c.ε / 2 → ∀ x ∈ ball z₀ δ,
      c.F x + (t : ℂ) ∈ ball (c.F z₀) c.ε := by
    intro t ht0 ht x hx
    have hFx : dist (c.F x) (c.F z₀) < c.ε / 2 := c.hF_maps x (hδ_sub_c hx)
    rw [dist_eq_norm] at hFx
    rw [mem_ball, dist_eq_norm]
    calc ‖c.F x + (t : ℂ) - c.F z₀‖
        = ‖(c.F x - c.F z₀) + (t : ℂ)‖ := by ring_nf
      _ ≤ ‖c.F x - c.F z₀‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ = ‖c.F x - c.F z₀‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
      _ < c.ε / 2 + c.ε / 2 := add_lt_add hFx ht
      _ = c.ε := add_halves c.ε
  have hF_diff : DifferentiableOn ℂ c.F (ball z₀ δ) := fun x hx ↦
    (c.hF_deriv x (Metric.ball_subset_ball c.hδ_le (hδ_sub_c hx))).differentiableAt
      |>.differentiableWithinAt
  refine ⟨δ, hδ_pos, c.ε / 2, hτ_pos, hδ_sub_U, ?_, ?_⟩
  · intro t ht0 ht
    have hcomp : DifferentiableOn ℂ (fun x ↦ c.G (c.F x + (t : ℂ))) (ball z₀ δ) :=
      c.hG_diff.comp (hF_diff.add (differentiableOn_const _)) (hmaps t ht0 ht)
    exact hcomp.congr (fun x hx ↦ hformula t ht0 ht x hx)
  · have hpair_cont : ContinuousOn (fun p : ℝ × ℂ ↦ c.G (c.F p.2 + (p.1 : ℂ)))
        (Ico 0 (c.ε / 2) ×ˢ ball z₀ δ) :=
      c.hG_diff.continuousOn.comp
        ((hF_diff.continuousOn.comp continuousOn_snd
          (fun (p : ℝ × ℂ) (hp : p ∈ Ico 0 (c.ε / 2) ×ˢ ball z₀ δ) ↦ hp.2)).add
          (Complex.continuous_ofReal.continuousOn.comp continuousOn_fst (mapsTo_univ _ _)))
        (fun p hp ↦ hmaps p.1 hp.1.1 hp.1.2 p.2 hp.2)
    exact hpair_cont.congr (fun p hp ↦ hformula p.1 hp.1.1 hp.1.2 p.2 hp.2)

/-- For every fixed `t ≥ 0`, the forward flow `x ↦ forwardFlow X lam U t x` is holomorphic on
`U`. -/
theorem differentiableOn_forwardFlow {X U : Set ℂ} {lam : ℂ → ℂ} {t : ℝ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hinv : IsForwardInvariantDomain X lam U) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (forwardFlow X lam U t) U := by
  intro x₀ hx₀
  refine (?_ : DifferentiableAt ℂ (forwardFlow X lam U t) x₀).differentiableWithinAt
  let γ : ℝ → ℂ := fun s ↦ forwardFlow X lam U s x₀
  have hγ : IsForwardTrajectory U lam x₀ γ := isForwardTrajectory_forwardFlow hinv hx₀
  let K : Set ℂ := γ '' Icc 0 t
  have hK_compact : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self)
  have hcover : ∀ z ∈ K, ∃ δ > 0, ∃ τ > 0, ball z δ ⊆ U ∧
      ∀ s : ℝ, 0 ≤ s → s < τ → DifferentiableOn ℂ (forwardFlow X lam U s) (ball z δ) := by
    rintro z ⟨s, hs, rfl⟩
    obtain ⟨δ, hδ, τ, hτ, hsub, hdiff, _⟩ :=
      exists_local_flow_regularity hX hlam hlam_ne hinv (hγ.2.1 s hs.1)
    exact ⟨δ, hδ, τ, hτ, hsub, hdiff⟩
  choose δ hδ τ hτ hsub hdiff using hcover
  classical
  obtain ⟨S, hSK, hS_fin, hK_sub⟩ := hK_compact.elim_finite_subcover_image
    (b := K) (c := fun z ↦ if hz : z ∈ K then ball z (δ z hz) else ∅)
    (fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact isOpen_ball)
    (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, by
      simp only [hz, ↓reduceDIte]; exact mem_ball_self (hδ z hz)⟩)
  let F' : Finset ℂ := hS_fin.toFinset
  have hF'_sub_K : ∀ w ∈ F', w ∈ K := fun w hw ↦ hSK (hS_fin.mem_toFinset.mp hw)
  have hFK' : K ⊆ ⋃ z ∈ F', if hz : z ∈ K then ball z (δ z hz) else ∅ := by
    intro z hz
    obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hK_sub hz)
    exact mem_iUnion₂.mpr ⟨w, hS_fin.mem_toFinset.mpr hwS, hzw⟩
  have hK_ne : K.Nonempty := ⟨γ 0, ⟨0, left_mem_Icc.mpr ht, rfl⟩⟩
  have hF'_ne : F'.Nonempty := by
    obtain ⟨z, hz⟩ := hK_ne
    obtain ⟨w, hwF', _⟩ := mem_iUnion₂.mp (hFK' hz)
    exact ⟨w, hwF'⟩
  let τmin : ℝ := F'.inf' hF'_ne (fun w ↦ if hw : w ∈ K then τ w hw else 1)
  have hτmin_pos : 0 < τmin := by
    rw [Finset.lt_inf'_iff]
    intro w hw
    have hwK : w ∈ K := hF'_sub_K w hw
    simpa only [hwK, ↓reduceDIte] using hτ w hwK
  have hstep_diff : ∀ s : ℝ, 0 ≤ s → s < τmin → ∀ z ∈ K,
      DifferentiableAt ℂ (forwardFlow X lam U s) z := by
    intro s hs0 hs z hz
    obtain ⟨w, hwF', hzw⟩ := mem_iUnion₂.mp (hFK' hz)
    have hwK : w ∈ K := hF'_sub_K w hwF'
    simp only [hwK, ↓reduceDIte] at hzw
    have hs_lt : s < τ w hwK := lt_of_lt_of_le hs (by
      have := Finset.inf'_le (f := fun w ↦ if hw : w ∈ K then τ w hw else 1) hwF'
      simpa only [hwK, ↓reduceDIte] using this)
    exact (hdiff w hwK s hs0 hs_lt).differentiableAt (isOpen_ball.mem_nhds hzw)
  obtain ⟨M, hM⟩ := exists_nat_gt (t / τmin)
  let h : ℝ := t / ((M + 1 : ℕ) : ℝ)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hh_nonneg : 0 ≤ h := div_nonneg ht hM1_pos.le
  have hh_lt : h < τmin := by
    rw [div_lt_iff₀ hM1_pos]
    have h1 : t < (M : ℝ) * τmin := (div_lt_iff₀ hτmin_pos).mp hM
    have h2 : (M : ℝ) * τmin < ((M + 1 : ℕ) : ℝ) * τmin := by
      push_cast
      nlinarith
    linarith
  have hstep : ∀ k : ℕ, k ≤ M + 1 → DifferentiableAt ℂ (forwardFlow X lam U (k * h)) x₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : forwardFlow X lam U ((0 : ℕ) * h) = id := by
        ext x; simp
      rw [heq]
      exact differentiableAt_id
    | succ k ih =>
      intro hk
      have hk_le : k ≤ M + 1 := Nat.le_of_succ_le hk
      have hkh_nonneg : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_nonneg
      have hkh_le_t : (k : ℝ) * h ≤ t := by
        have hk_cast : (k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
        calc (k : ℝ) * h ≤ ((M + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hk_cast hh_nonneg
          _ = t := mul_div_cancel₀ t hM1_pos.ne'
      have hγk_mem : γ ((k : ℝ) * h) ∈ K := ⟨(k : ℝ) * h, ⟨hkh_nonneg, hkh_le_t⟩, rfl⟩
      have hcomp_diff : DifferentiableAt ℂ
          (forwardFlow X lam U h ∘ forwardFlow X lam U ((k : ℝ) * h)) x₀ :=
        (hstep_diff h hh_nonneg hh_lt (γ ((k : ℝ) * h)) hγk_mem).comp x₀ (ih hk_le)
      have hev : forwardFlow X lam U (((k + 1 : ℕ) : ℝ) * h) =ᶠ[𝓝 x₀]
          (forwardFlow X lam U h ∘ forwardFlow X lam U ((k : ℝ) * h)) := by
        refine Filter.eventually_of_mem (hinv.1.mem_nhds hx₀) fun x hx ↦ ?_
        have hsum : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
        rw [hsum]
        exact forwardFlow_add hX hlam hlam_ne hinv hx hkh_nonneg hh_nonneg
      exact hcomp_diff.congr_of_eventuallyEq hev
  have hfinal := hstep (M + 1) le_rfl
  have hMt : ((M + 1 : ℕ) : ℝ) * h = t := mul_div_cancel₀ t hM1_pos.ne'
  rwa [hMt] at hfinal

/-- Joint continuity of `(t, x) ↦ forwardFlow X lam U t x` on `[0, ∞) × U`. -/
theorem continuousOn_forwardFlow {X U : Set ℂ} {lam : ℂ → ℂ}
    (hX : IsOpen X) (hlam : DifferentiableOn ℂ lam X) (hlam_ne : ∀ z ∈ X, lam z ≠ 0)
    (hinv : IsForwardInvariantDomain X lam U) :
    ContinuousOn (fun p : ℝ × ℂ ↦ forwardFlow X lam U p.1 p.2) (Ici 0 ×ˢ U) := by
  rintro ⟨T, x₀⟩ ⟨hT, hx₀⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · obtain ⟨δ, hδ, τ, hτ, hsub, _, hcont⟩ :=
      exists_local_flow_regularity hX hlam hlam_ne hinv hx₀
    have hmem : Ico 0 τ ×ˢ ball x₀ δ ∈ 𝓝[Ici 0 ×ˢ U] ((0 : ℝ), x₀) := by
      rw [nhdsWithin_prod_eq]
      refine Filter.prod_mem_prod ?_ ?_
      · rw [mem_nhdsWithin]
        refine ⟨Iio τ, isOpen_Iio, hτ, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
      · exact nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact (hcont (0, x₀) ⟨⟨le_rfl, hτ⟩, mem_ball_self hδ⟩).mono_of_mem_nhdsWithin hmem
  · let z₀ : ℂ := forwardFlow X lam U T x₀
    have hz₀ : z₀ ∈ U := forwardFlow_mem hinv hx₀ hT_pos.le
    obtain ⟨c⟩ := exists_localChart hX hlam hlam_ne (hinv.2.1 hz₀)
    obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hinv.1 z₀ hz₀
    let δ : ℝ := min c.δ rU
    have hδ_pos : 0 < δ := lt_min c.hδ_pos hrU_pos
    have hδ_sub_c : ball z₀ δ ⊆ ball z₀ c.δ := Metric.ball_subset_ball (min_le_left _ _)
    have hδ_sub_U : ball z₀ δ ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hrU_sub
    have hτ_pos : 0 < c.ε / 2 := half_pos c.hε_pos
    have hγ_cont : ContinuousAt (fun s : ℝ ↦ forwardFlow X lam U s x₀) T :=
      ((isForwardTrajectory_forwardFlow hinv hx₀).continuousOn T hT_pos.le).continuousAt
        (Ici_mem_nhds hT_pos)
    have hγ_ev : ∀ᶠ s in 𝓝 T, forwardFlow X lam U s x₀ ∈ ball z₀ δ :=
      hγ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hγ_ev
    let η : ℝ := min (min (ρ / 2) (T / 2)) (c.ε / 4)
    have hη_pos : 0 < η :=
      lt_min (lt_min (half_pos hρ_pos) (half_pos hT_pos)) (div_pos c.hε_pos (by norm_num))
    let S : ℝ := T - η
    have hS_pos : 0 < S := by
      have : η ≤ T / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hη_lt_τ : η < c.ε / 2 := by
      have : η ≤ c.ε / 4 := min_le_right _ _
      linarith
    have hS_mem : forwardFlow X lam U S x₀ ∈ ball z₀ δ := by
      refine hρ_ball S ?_
      rw [mem_ball, Real.dist_eq]
      have h1 : η ≤ ρ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      rw [show S - T = -η by ring, abs_neg, abs_of_pos hη_pos]
      linarith
    have hΦS_cont : ContinuousAt (forwardFlow X lam U S) x₀ :=
      (differentiableOn_forwardFlow hX hlam hlam_ne hinv hS_pos.le).continuousOn.continuousAt
        (hinv.1.mem_nhds hx₀)
    have hV_ev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ forwardFlow X lam U S x ∈ ball z₀ δ :=
      (Filter.eventually_of_mem (hinv.1.mem_nhds hx₀) fun _ hx ↦ hx).and
        (hΦS_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hS_mem))
    obtain ⟨rV, hrV_pos, hV_prop⟩ := Metric.eventually_nhds_iff_ball.mp hV_ev
    let g : ℝ × ℂ → ℂ := fun p ↦ c.G (c.F (forwardFlow X lam U S p.2) + ((p.1 - S : ℝ) : ℂ))
    have hF_cont_at : ContinuousAt c.F (forwardFlow X lam U S x₀) :=
      (c.hF_deriv _ (Metric.ball_subset_ball c.hδ_le (hδ_sub_c hS_mem))).continuousAt
    have harg_mem : c.F (forwardFlow X lam U S x₀) + ((T - S : ℝ) : ℂ) ∈ ball (c.F z₀) c.ε := by
      have hFx : dist (c.F (forwardFlow X lam U S x₀)) (c.F z₀) < c.ε / 2 :=
        c.hF_maps _ (hδ_sub_c hS_mem)
      rw [dist_eq_norm] at hFx
      rw [mem_ball, dist_eq_norm]
      have hTS : T - S = η := by ring
      rw [hTS]
      calc ‖c.F (forwardFlow X lam U S x₀) + (η : ℂ) - c.F z₀‖
          = ‖(c.F (forwardFlow X lam U S x₀) - c.F z₀) + (η : ℂ)‖ := by ring_nf
        _ ≤ ‖c.F (forwardFlow X lam U S x₀) - c.F z₀‖ + ‖(η : ℂ)‖ := norm_add_le _ _
        _ = ‖c.F (forwardFlow X lam U S x₀) - c.F z₀‖ + η := by
              rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
        _ < c.ε / 2 + c.ε / 2 := add_lt_add hFx hη_lt_τ
        _ = c.ε := add_halves c.ε
    have hG_cont_at : ContinuousAt c.G
        (c.F (forwardFlow X lam U S x₀) + ((T - S : ℝ) : ℂ)) :=
      c.hG_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds harg_mem)
    have harg1 : ContinuousAt (fun p : ℝ × ℂ ↦ c.F (forwardFlow X lam U S p.2)) (T, x₀) := by
      have h1 : ContinuousAt (c.F ∘ forwardFlow X lam U S) x₀ := hF_cont_at.comp hΦS_cont
      have h2 : ContinuousAt ((c.F ∘ forwardFlow X lam U S) ∘ Prod.snd) (T, x₀) :=
        h1.comp continuousAt_snd
      exact h2
    have harg2 : ContinuousAt (fun p : ℝ × ℂ ↦ ((p.1 - S : ℝ) : ℂ)) (T, x₀) :=
      Complex.continuous_ofReal.continuousAt.comp (f := fun p : ℝ × ℂ ↦ p.1 - S)
        (continuousAt_fst.sub continuousAt_const)
    have hg_cont : ContinuousAt g (T, x₀) :=
      hG_cont_at.comp (f := fun p : ℝ × ℂ ↦
          c.F (forwardFlow X lam U S p.2) + ((p.1 - S : ℝ) : ℂ)) (harg1.add harg2)
    have hev : (fun p : ℝ × ℂ ↦ forwardFlow X lam U p.1 p.2) =ᶠ[𝓝 (T, x₀)] g := by
      have hnhds : Ioo S (S + c.ε / 2) ×ˢ ball x₀ rV ∈ 𝓝 (T, x₀) := by
        rw [nhds_prod_eq]
        refine Filter.prod_mem_prod ?_ (isOpen_ball.mem_nhds (mem_ball_self hrV_pos))
        exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      refine Filter.eventually_of_mem hnhds ?_
      rintro ⟨t, x⟩ ⟨⟨htS, ht_hi⟩, hxV⟩
      have hxU : x ∈ U := (hV_prop x hxV).1
      have hΦSx : forwardFlow X lam U S x ∈ ball z₀ δ := (hV_prop x hxV).2
      have hts : t = S + (t - S) := by ring
      calc forwardFlow X lam U t x
          = forwardFlow X lam U (S + (t - S)) x := by rw [← hts]
        _ = forwardFlow X lam U (t - S) (forwardFlow X lam U S x) :=
              forwardFlow_add hX hlam hlam_ne hinv hxU hS_pos.le (by linarith)
        _ = c.G (c.F (forwardFlow X lam U S x) + ((t - S : ℝ) : ℂ)) :=
              c.trajectory_eq_local hlam_ne
                ((isForwardTrajectory_forwardFlow hinv (hδ_sub_U hΦSx)).mono hinv.2.1)
                (hδ_sub_c hΦSx) (by linarith) (by linarith)
    exact (hg_cont.congr hev.symm).continuousWithinAt

/-! ### Constant Vector Fields and Non-Vacuity Witness -/

/-- For a constant field `lam = fun _ ↦ c`, the forward flow is linear translation
`x + (t : ℂ) * c⁻¹`. -/
theorem forwardFlow_const {X U : Set ℂ} {c x : ℂ} {t : ℝ}
    (hinv : IsForwardInvariantDomain X (fun _ ↦ c) U) (hx : x ∈ U) (ht : 0 ≤ t) :
    forwardFlow X (fun _ ↦ c) U t x = x + (t : ℂ) * c⁻¹ := by
  let h : ℝ → ℂ := fun s ↦ forwardFlow X (fun _ ↦ c) U s x - (x + (s : ℂ) * c⁻¹)
  have hh_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt h 0 (Ici 0) s := by
    intro s hs
    have h1 := hasDerivWithinAt_forwardFlow hinv hx hs
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ x + (u : ℂ) * c⁻¹) c⁻¹ (Ici 0) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const c⁻¹).const_add x).hasDerivWithinAt
    convert h1.sub h2 using 1
    ring
  have hconst := eq_of_hasDerivWithinAt_zero_convex (convex_Ici 0) hh_deriv
    (self_mem_Ici) ht
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hconst
  exact sub_eq_zero.mp hconst

/-- Characterization of forward-invariant domains for a constant vector field `lam = fun _ ↦ c`:
an open subset `U ⊆ X` is forward-invariant if and only if it is closed under forward rays
`x ↦ x + (t : ℂ) * c⁻¹` for `t ≥ 0`. -/
theorem isForwardInvariantDomain_const_iff {X U : Set ℂ} {c : ℂ}
    (hU : IsOpen U) (hUX : U ⊆ X) :
    IsForwardInvariantDomain X (fun _ ↦ c) U ↔
      ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x + (t : ℂ) * c⁻¹ ∈ U := by
  constructor
  · intro hinv x hx t ht
    rw [← forwardFlow_const hinv hx ht]
    exact forwardFlow_mem hinv hx ht
  · intro hstay
    refine ⟨hU, hUX, fun x hx ↦ ⟨fun t ↦ x + (t : ℂ) * c⁻¹, ?_, hstay x hx, fun t _ ↦ ?_⟩⟩
    · simp
    · simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const c⁻¹).const_add x).hasDerivWithinAt

/-- Non-vacuity witness for Definition 8 (`IsCommonForwardInvariantDomain`): the open first
quadrant `{x : ℂ | 0 < x.re ∧ 0 < x.im}` is a nonempty common forward-invariant domain on `ℂ`
for the two constant vector fields with eigenvalues `lam 0 = 1` and `lam 1 = -I` (whose vector
fields are `∂_x` and `I ∂_x`). -/
theorem firstQuadrant_isCommonForwardInvariantDomain :
    let U : Set ℂ := {x : ℂ | 0 < x.re ∧ 0 < x.im}
    U.Nonempty ∧
      IsCommonForwardInvariantDomain (N := 2) Set.univ
        ![fun _ ↦ (1 : ℂ), fun _ ↦ -Complex.I] U := by
  dsimp only
  have hU_open : IsOpen {x : ℂ | 0 < x.re ∧ 0 < x.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  refine ⟨⟨1 + Complex.I, by simp⟩, hU_open, subset_univ _, fun i ↦ ?_⟩
  fin_cases i
  · change IsForwardInvariantDomain Set.univ (fun _ ↦ (1 : ℂ)) {x : ℂ | 0 < x.re ∧ 0 < x.im}
    rw [isForwardInvariantDomain_const_iff hU_open (subset_univ _)]
    intro x hx t ht
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  · change IsForwardInvariantDomain Set.univ (fun _ ↦ -Complex.I) {x : ℂ | 0 < x.re ∧ 0 < x.im}
    rw [isForwardInvariantDomain_const_iff hU_open (subset_univ _)]
    intro x hx t ht
    have hinvI : (-Complex.I)⁻¹ = Complex.I := by
      rw [inv_neg, Complex.inv_I, neg_neg]
    rw [hinvI]
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]

end Papers.arxiv_2201_04526
