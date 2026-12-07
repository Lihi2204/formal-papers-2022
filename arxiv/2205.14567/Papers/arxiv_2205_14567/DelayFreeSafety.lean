module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v2), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2205_14567.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Delay-Free Control Barrier Functions and Safety Guarantees

Formalization of Section 3.1 of `arXiv:2205.14567v2` (*Input-to-State Safety with Input Delay in
Longitudinal Vehicle Control*):

1. **Control Barrier Functions (CBFs)** (`IsCBFWith`, `IsCBF`):
   existence of an extended class-$\mathcal{K}_\infty$ function
   $\alpha \in \mathcal{K}_{\infty}^{\rm e}$ such that
   $\sup_{u \in \mathbb{R}^m} \dot{h}(t, x, u) > -\alpha(h(x))$ for all $t \ge 0$ and
   $x \in S = \{x \mid h(x) \ge 0\}$.
2. **Forward Invariance / Safety Theorem** (`safety_of_cbf`, `safety_of_cbfWith`,
   `safety_of_cbf_classical`): any locally Lipschitz feedback controller
   $k : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^m$ satisfying
   $\dot{h}(t, x, k(t, x)) \ge -\alpha(h(x))$ on $[0, \infty) \times S$ renders $S$ forward
   invariant ($x(0) \in S \implies x(t) \in S$ for all $t \ge 0$), proved via time-state
   augmentation, radial cutoff globalization, and Nagumo's viability theorem
   (`ODE.nagumo_viability`).

## Main declarations

- `Papers.arxiv_2205_14567.closedLoopField`,
  `Papers.arxiv_2205_14567.locallyLipschitz_closedLoopField`.
- `Papers.arxiv_2205_14567.IsCBFWith`, `Papers.arxiv_2205_14567.IsCBF`,
  `Papers.arxiv_2205_14567.isCBFWith_def`, `Papers.arxiv_2205_14567.isCBF_def`.
- `Papers.arxiv_2205_14567.safety_of_cbf`, `Papers.arxiv_2205_14567.safety_of_cbfWith`,
  `Papers.arxiv_2205_14567.safety_of_cbf_classical`.

## Source correspondence

- `tds2022.tex`, Section 3.1:
  Eq. `(5)`, Definition 1 (`\label{def:CBF}`, Eq. `(8)`
  `\label{eq:CBF_condition}`), and Theorem 1 (`\label{thm:safety}`, Eq. `(9)`
  `\label{eq:safety_condition}`).

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2205_14567

section DelayFreeCBF

/-- Closed-loop vector field `f t x + g t x (k t x)` for delay-free feedback control. -/
def closedLoopField {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) (t : ℝ) (x : State n) : State n :=
  f t x + g t x (k t x)

theorem closedLoopField_def {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) (t : ℝ) (x : State n) :
    closedLoopField f g k t x = f t x + g t x (k t x) := by rfl

@[simp, grind =]
theorem closedLoopField_apply {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) (t : ℝ) (x : State n) :
    closedLoopField f g k t x = f t x + g t x (k t x) := by rfl

/-- Local Lipschitz regularity of the closed-loop vector field `(t, x) ↦ f t x + g t x (k t x)`. -/
theorem locallyLipschitz_closedLoopField {n m : ℕ} {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)} {k : ℝ → State n → Input m}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    (hk : LocallyLipschitz (uncurry k)) :
    LocallyLipschitz (uncurry (closedLoopField f g k)) := by
  have happ : @LocallyLipschitz (ℝ × State n) (State n) _
      PseudoMetricSpace.toPseudoEMetricSpace (fun p ↦ g p.1 p.2 (k p.1 p.2)) := by
    intro p
    obtain ⟨Kg, U₁, hU₁_nhds, hU₁⟩ := hg p
    obtain ⟨Kk, U₂, hU₂_nhds, hU₂⟩ := hk p
    have hg_cont : Continuous (uncurry g) := hg.continuous
    have hk_cont : Continuous (uncurry k) := hk.continuous
    have hU₃_nhds : {q : ℝ × State n | dist (g q.1 q.2) (g p.1 p.2) < 1} ∈ 𝓝 p :=
      hg_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g p.1 p.2) zero_lt_one)
    have hU₄_nhds : {q : ℝ × State n | dist (k q.1 q.2) (k p.1 p.2) < 1} ∈ 𝓝 p :=
      hk_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (k p.1 p.2) zero_lt_one)
    let Ck : ℝ≥0 := ‖k p.1 p.2‖₊ + 1
    let Cg : ℝ≥0 := ‖g p.1 p.2‖₊ + 1
    refine ⟨Ck * Kg + Cg * Kk, U₁ ∩ U₂ ∩
      ({q | dist (g q.1 q.2) (g p.1 p.2) < 1} ∩ {q | dist (k q.1 q.2) (k p.1 p.2) < 1}),
      inter_mem (inter_mem hU₁_nhds hU₂_nhds) (inter_mem hU₃_nhds hU₄_nhds),
      fun a ha b hb ↦ ?_⟩
    have ha1 : a ∈ U₁ := ha.1.1
    have hb1 : b ∈ U₁ := hb.1.1
    have ha2 : a ∈ U₂ := ha.1.2
    have hb2 : b ∈ U₂ := hb.1.2
    have hb3 : dist (g b.1 b.2) (g p.1 p.2) < 1 := hb.2.1
    have ha4 : dist (k a.1 a.2) (k p.1 p.2) < 1 := ha.2.2
    have hka : ‖k a.1 a.2‖ ≤ Ck := by
      have hsub : ‖k a.1 a.2‖ - ‖k p.1 p.2‖ ≤ 1 :=
        (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using ha4.le)
      change ‖k a.1 a.2‖ ≤ ‖k p.1 p.2‖ + 1
      linarith
    have hgb : ‖g b.1 b.2‖ ≤ Cg := by
      have hsub : ‖g b.1 b.2‖ - ‖g p.1 p.2‖ ≤ 1 :=
        (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using hb3.le)
      change ‖g b.1 b.2‖ ≤ ‖g p.1 p.2‖ + 1
      linarith
    have hsplit : g a.1 a.2 (k a.1 a.2) - g b.1 b.2 (k b.1 b.2) =
        (g a.1 a.2 - g b.1 b.2) (k a.1 a.2) + g b.1 b.2 (k a.1 a.2 - k b.1 b.2) := by
      simp only [sub_apply, map_sub]; abel
    have hnorm : ‖g a.1 a.2 (k a.1 a.2) - g b.1 b.2 (k b.1 b.2)‖ ≤
        (Ck : ℝ) * ‖g a.1 a.2 - g b.1 b.2‖ + (Cg : ℝ) * ‖k a.1 a.2 - k b.1 b.2‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((g a.1 a.2 - g b.1 b.2).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left hka (norm_nonneg _)).trans_eq (mul_comm _ _))
      · exact (g b.1 b.2).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))
    have hed : edist (g a.1 a.2 (k a.1 a.2)) (g b.1 b.2 (k b.1 b.2)) ≤
        (Ck : ℝ≥0∞) * edist (g a.1 a.2) (g b.1 b.2) +
        (Cg : ℝ≥0∞) * edist (k a.1 a.2) (k b.1 b.2) := by
      rw [edist_dist, dist_eq_norm, edist_dist (g a.1 a.2) (g b.1 b.2), dist_eq_norm,
        edist_dist (k a.1 a.2) (k b.1 b.2), dist_eq_norm]
      calc ENNReal.ofReal ‖g a.1 a.2 (k a.1 a.2) - g b.1 b.2 (k b.1 b.2)‖
        _ ≤ ENNReal.ofReal
              ((Ck : ℝ) * ‖g a.1 a.2 - g b.1 b.2‖ + (Cg : ℝ) * ‖k a.1 a.2 - k b.1 b.2‖) :=
            ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal ((Ck : ℝ) * ‖g a.1 a.2 - g b.1 b.2‖) +
              ENNReal.ofReal ((Cg : ℝ) * ‖k a.1 a.2 - k b.1 b.2‖) :=
            ENNReal.ofReal_add (mul_nonneg Ck.coe_nonneg (norm_nonneg _))
              (mul_nonneg Cg.coe_nonneg (norm_nonneg _))
        _ = (Ck : ℝ≥0∞) * ENNReal.ofReal ‖g a.1 a.2 - g b.1 b.2‖ +
              (Cg : ℝ≥0∞) * ENNReal.ofReal ‖k a.1 a.2 - k b.1 b.2‖ := by
            rw [ENNReal.ofReal_mul Ck.coe_nonneg, ENNReal.ofReal_mul Cg.coe_nonneg,
              ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    calc edist (g a.1 a.2 (k a.1 a.2)) (g b.1 b.2 (k b.1 b.2))
      _ ≤ (Ck : ℝ≥0∞) * edist (g a.1 a.2) (g b.1 b.2) +
            (Cg : ℝ≥0∞) * edist (k a.1 a.2) (k b.1 b.2) := hed
      _ ≤ (Ck : ℝ≥0∞) * ((Kg : ℝ≥0∞) * edist a b) +
            (Cg : ℝ≥0∞) * ((Kk : ℝ≥0∞) * edist a b) := by
          gcongr
          · exact hU₁ ha1 hb1
          · exact hU₂ ha2 hb2
      _ = ((Ck * Kg + Cg * Kk : ℝ≥0) : ℝ≥0∞) * edist a b := by
          push_cast; ring
  have hfun : uncurry (closedLoopField f g k) = fun p ↦ f p.1 p.2 + g p.1 p.2 (k p.1 p.2) := by
    ext ⟨t, x⟩ i; simp [closedLoopField_apply]
  rw [hfun]
  exact hf.add happ

/-- Control barrier function (CBF) condition with explicit extended class-$\mathcal{K}_\infty$
witness `α`. -/
def IsCBFWith {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (α : ℝ → ℝ) : Prop :=
  IsExtendedClassKInf α ∧
    ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h,
      ((-α (h x) : ℝ) : EReal) < supBarrierDeriv h f g t x

/-- Function `h : State n → ℝ` is a **control barrier function (CBF)** for the control-affine
system `(f, g)` if there exists $\alpha \in \mathcal{K}_{\infty}^{\rm e}$ such that
$\sup_{u \in \mathbb{R}^m} \dot{h}(t, x, u) > -\alpha(h(x))$ for all $t \ge 0$ and
$x \in \mathrm{safeSet}\, h$. -/
def IsCBF {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n)) : Prop :=
  ∃ α : ℝ → ℝ, IsCBFWith h f g α

theorem isCBFWith_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (α : ℝ → ℝ) :
    IsCBFWith h f g α = (IsExtendedClassKInf α ∧
      ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h,
        ((-α (h x) : ℝ) : EReal) < supBarrierDeriv h f g t x) := by rfl

theorem isCBF_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n)) :
    IsCBF h f g = (∃ α : ℝ → ℝ, IsCBFWith h f g α) := by rfl

@[simp, grind =]
theorem isCBFWith_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} :
    IsCBFWith h f g α ↔ IsExtendedClassKInf α ∧
      ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h,
        ((-α (h x) : ℝ) : EReal) < supBarrierDeriv h f g t x := by rfl

@[simp, grind =]
theorem isCBF_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)} :
    IsCBF h f g ↔ ∃ α : ℝ → ℝ, IsCBFWith h f g α := by rfl

private lemma hasDerivAt_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z v : E) :
    HasDerivAt (fun δ : ℝ ↦ z + δ • v) v 0 := by
  have h0 : HasDerivAt (fun δ : ℝ ↦ z + δ • v) ((1 : ℝ) • v) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  rwa [one_smul] at h0

private lemma hasDerivWithinAt_add_smul_one_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) (z v : E) :
    HasDerivWithinAt (fun δ : ℝ ↦ (t, z) + δ • ((1 : ℝ), v)) ((1 : ℝ), v) (Ici 0) 0 := by
  have h1 : HasDerivAt (fun δ : ℝ ↦ t + δ * 1) 1 0 := by
    have h0 : HasDerivAt (fun δ : ℝ ↦ t + δ * 1) ((1 : ℝ) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add t
    rwa [mul_one] at h0
  exact (h1.prodMk (hasDerivAt_const_add_smul z v)).hasDerivWithinAt

private lemma mem_tangentConeAt_prod_safeSet_of_pos_dir {n : ℕ}
    {h : State n → ℝ} {t : ℝ} {z v : State n} (ht : 0 ≤ t) (hz0 : h z = 0)
    (hh_diff : DifferentiableAt ℝ h z) (hpos : 0 < fderiv ℝ h z v) :
    ((1 : ℝ), v) ∈ tangentConeAt ℝ≥0 (Ici (0 : ℝ) ×ˢ safeSet h) (t, z) := by
  have hz_eq : z + (0 : ℝ) • v = z := by simp
  have hcomp : HasDerivAt (fun δ : ℝ ↦ h (z + δ • v)) (fderiv ℝ h z v) 0 := by
    have h0 : HasFDerivAt h (fderiv ℝ h z) (z + (0 : ℝ) • v) := hz_eq.symm ▸ hh_diff.hasFDerivAt
    exact h0.comp_hasDerivAt 0 (hasDerivAt_const_add_smul z v)
  have hslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (h (z + δ • v) - h z)) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ h z v)) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (hδ : 0 < _) ↦ ne_of_gt hδ
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    refine h0.congr' (Eventually.of_forall fun δ ↦ ?_)
    rw [slope_def_field, hz_eq, sub_zero]; ring
  have hmem : ∀ᶠ δ in 𝓝[≥] (0 : ℝ), (t, z) + δ • ((1 : ℝ), v) ∈ Ici (0 : ℝ) ×ˢ safeSet h := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp (hslope.eventually (Ioi_mem_nhds hpos))] with
      δ hδ_pos hδ0
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hδ0) with rfl | hδ_lt
    · simpa only [zero_smul, add_zero, mem_prod, mem_Ici, mem_safeSet_iff, hz0] using ⟨ht, le_rfl⟩
    · have hquot : 0 < δ⁻¹ * (h (z + δ • v) - h z) := hδ_pos hδ_lt
      have hhz : 0 ≤ h (z + δ • v) := by
        have hmul := mul_pos hδ_lt hquot
        rw [← mul_assoc, mul_inv_cancel₀ hδ_lt.ne', one_mul, hz0, sub_zero] at hmul
        exact hmul.le
      refine ⟨?_, ?_⟩
      · change 0 ≤ t + δ * 1; linarith
      · simpa only [Prod.snd_add, Prod.smul_snd, mem_safeSet_iff] using hhz
  exact ODE.hasDerivWithinAt_mem_tangentConeAt (by simp)
    (hasDerivWithinAt_add_smul_one_prod t z v) hmem

private lemma mem_tangentConeAt_prod_safeSet {n m : ℕ}
    {h : State n → ℝ} {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)} {k : ℝ → State n → Input m}
    {α : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hcbf : IsCBF h f g) (hα : IsExtendedClassKInf α)
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, -α (h x) ≤ barrierDeriv h f g t x (k t x))
    {t : ℝ} {z : State n} (ht : 0 ≤ t) (hz : z ∈ safeSet h) :
    ((1 : ℝ), closedLoopField f g k t z) ∈
      tangentConeAt ℝ≥0 (Ici (0 : ℝ) ×ˢ safeSet h) (t, z) := by
  let v : State n := closedLoopField f g k t z
  rcases lt_or_eq_of_le (mem_safeSet_iff.mp hz) with hz_pos | hz_eq
  · have hcont : ContinuousAt (fun δ : ℝ ↦ h (z + δ • v)) 0 :=
      hh.continuous.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hmem : ∀ᶠ δ in 𝓝[≥] (0 : ℝ),
        (t, z) + δ • ((1 : ℝ), v) ∈ Ici (0 : ℝ) ×ˢ safeSet h := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hcont.eventually (Ioi_mem_nhds (by simpa using hz_pos))] with δ hδ hδ0
      refine ⟨?_, ?_⟩
      · change 0 ≤ t + δ * 1; linarith [Set.mem_Ici.mp hδ0]
      · simpa only [Prod.snd_add, Prod.smul_snd, mem_safeSet_iff] using hδ.le
    exact ODE.hasDerivWithinAt_mem_tangentConeAt (by simp)
      (hasDerivWithinAt_add_smul_one_prod t z v) hmem
  · have hz0 : h z = 0 := hz_eq.symm
    obtain ⟨α₁, hcbf₁⟩ := isCBF_iff.mp hcbf
    obtain ⟨hα₁, hcbf₁'⟩ := isCBFWith_iff.mp hcbf₁
    have hsup0 : ((0 : ℝ) : EReal) < supBarrierDeriv h f g t z := by
      have h0 : -α₁ (h z) = 0 := by rw [hz0, hα₁.map_zero, neg_zero]
      simpa only [h0] using hcbf₁' t ht z hz
    obtain ⟨w, hw⟩ := exists_dir_pos_of_zero_lt_supBarrierDeriv hsup0
    have hv_nonneg : 0 ≤ fderiv ℝ h z v := by
      have h0 : -α (h z) = 0 := by rw [hz0, hα.map_zero, neg_zero]
      have hle := hk_cbf t ht z hz
      rw [h0, barrierDeriv_eq_fderiv] at hle
      exact hle
    have hh_diff : DifferentiableAt ℝ h z := hh.differentiable one_ne_zero z
    have hlim : Tendsto (fun ε : ℝ ↦ ((1 : ℝ), v + ε • w)) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 : ℝ), v)) := by
      have hcont : Continuous (fun ε : ℝ ↦ ((1 : ℝ), v + ε • w)) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
      have hca : ContinuousAt (fun ε : ℝ ↦ ((1 : ℝ), v + ε • w)) 0 := hcont.continuousAt
      have hval : ((1 : ℝ), v + (0 : ℝ) • w) = ((1 : ℝ), v) := by simp
      have htend :
          Tendsto (fun ε : ℝ ↦ ((1 : ℝ), v + ε • w)) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ), v)) :=
        hval ▸ hca.tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    refine (ODE.isClosed_tangentConeAt (Ici (0 : ℝ) ×ˢ safeSet h) (t, z)).mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < fderiv ℝ h z (v + ε • w) := by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [mul_pos (Set.mem_Ioi.mp hε) hw]
    exact mem_tangentConeAt_prod_safeSet_of_pos_dir ht hz0 hh_diff hpos

/-- **Delay-Free CBF Safety Theorem**:
if `h` is a control barrier function for `(f, g)` (`IsCBF h f g`), then any locally Lipschitz
continuous controller `k : ℝ → State n → Input m` satisfying
$\dot{h}(t, x, k(t, x)) \ge -\alpha(h(x))$ for all $t \ge 0$ and $x \in \mathrm{safeSet}\, h$
renders `safeSet h` forward invariant along all closed-loop Carathéodory trajectories. -/
theorem safety_of_cbf {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} {k : ℝ → State n → Input m} {x : ℝ → State n}
    (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hcbf : IsCBF h f g)
    (hα : IsExtendedClassKInf α) (hk_lip : LocallyLipschitz (uncurry k))
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, -α (h x) ≤ barrierDeriv h f g t x (k t x))
    (hx_sol : IsCaratheodorySol (closedLoopField f g k) x) (hx0 : x 0 ∈ safeSet h) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet h := by
  intro T hT
  let F : ℝ × State n → ℝ × State n := fun p ↦ (1, closedLoopField f g k p.1 p.2)
  have hF_lip : LocallyLipschitz F :=
    (LipschitzWith.const (1 : ℝ)).locallyLipschitz.prodMk
      (locallyLipschitz_closedLoopField hf hg hk_lip)
  have hγ_cont : ContinuousOn (fun t : ℝ ↦ (t, x t)) (Icc 0 T) :=
    continuousOn_id.prodMk (hx_sol.continuousOn_Icc T)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hγ_cont).isBounded.exists_norm_le
  let G : ℝ × State n → ℝ × State n := radialCutoffField R F
  obtain ⟨L, hG_lip⟩ := exists_lipschitzWith_radialCutoffField R hF_lip
  have hG_norm : ∀ p q : ℝ × State n, ‖G p - G q‖ ≤ (L : ℝ) * ‖p - q‖ := fun p q ↦ by
    simpa only [dist_eq_norm] using hG_lip.dist_le_mul p q
  let S_aug : Set (ℝ × State n) := Ici (0 : ℝ) ×ˢ safeSet h
  have hS_closed : IsClosed S_aug := isClosed_Ici.prod (isClosed_safeSet hh.continuous)
  have htan : ∀ p ∈ S_aug, G p ∈ tangentConeAt ℝ≥0 S_aug p := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    dsimp only [G]
    rw [radialCutoffField_def]
    exact ODE.smul_mem_tangentConeAt
      (mem_tangentConeAt_prod_safeSet hh hcbf hα hk_cbf ht hz) ⟨_, le_max_left _ _⟩
  have hG_cont : Continuous (uncurry fun (_ : ℝ) (p : ℝ × State n) ↦ G p) :=
    hG_lip.continuous.comp continuous_snd
  let γ_flow : ℝ → ℝ × State n := ODE.nonautFlowGlobal (fun _ p ↦ G p) 0 (0, x 0)
  have hflow_deriv : ∀ t : ℝ, HasDerivAt γ_flow (G (γ_flow t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hG_cont (fun _ ↦ hG_norm) 0 (0, x 0)
  have hflow_mem : ∀ t ∈ Icc 0 T, γ_flow t ∈ S_aug :=
    ODE.nagumo_viability hS_closed hG_lip htan
      (by simpa only [γ_flow, ODE.nonautFlowGlobal_init] using ⟨le_rfl, hx0⟩)
      (fun t _ ↦ hflow_deriv t)
  have hcl_cont : Continuous (uncurry (closedLoopField f g k)) :=
    (locallyLipschitz_closedLoopField hf hg hk_lip).continuous
  have hfx_cont : Continuous (fun s : ℝ ↦ closedLoopField f g k (projIcc 0 T hT s)
      (x (projIcc 0 T hT s))) := by
    have hcomp : ContinuousOn (fun s ↦ closedLoopField f g k s (x s)) (Icc 0 T) :=
      hcl_cont.comp_continuousOn hγ_cont
    exact hcomp.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      (fun s ↦ (projIcc 0 T hT s).2)
  have hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (closedLoopField f g k t (x t)) t := by
    intro t ht
    have hprim := (hfx_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)
    have hval : closedLoopField f g k (projIcc 0 T hT t) (x (projIcc 0 T hT t)) =
        closedLoopField f g k t (x t) := by
      rw [projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
    rw [hval] at hprim
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hx_sol.eq_add_intervalIntegral hs.1]
    congr 1
    exact intervalIntegral.integral_congr (fun r hr ↦ by
      rw [projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ hs hr)])
  have heq : EqOn (fun t : ℝ ↦ (t, x t)) γ_flow (Icc 0 T) := by
    intro t ht
    have hsub := ODE.eq_nonautFlow_of_hasDerivAt (F := fun _ p ↦ G p) ⟨le_rfl, hT⟩
      hG_cont.continuousOn (fun _ _ ↦ hG_norm) hγ_cont rfl (fun s hs ↦ by
        have hsIcc := Ioo_subset_Icc_self hs
        have hnorm : ‖(s, x s)‖ ≤ R := hR _ (mem_image_of_mem _ hsIcc)
        have hGeq : G (s, x s) = (1, closedLoopField f g k s (x s)) :=
          radialCutoffField_eq_of_norm_le F hnorm
        rw [hGeq]
        exact (hasDerivAt_id s).prodMk (hx_deriv s hs)) ht
    have hglob := ODE.nonautFlowGlobal_eq_nonautFlow (F := fun _ p ↦ G p) ⟨le_rfl, hT⟩ ht
      hG_cont.continuousOn (fun _ _ ↦ hG_norm) (0, x 0)
    exact hsub.trans hglob.symm
  have hT_mem := hflow_mem T ⟨hT, le_rfl⟩
  rw [← heq ⟨hT, le_rfl⟩] at hT_mem
  exact hT_mem.2

/-- Same-$\alpha$ variant of `safety_of_cbf`. -/
theorem safety_of_cbfWith {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} {k : ℝ → State n → Input m} {x : ℝ → State n}
    (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hcbf : IsCBFWith h f g α)
    (hk_lip : LocallyLipschitz (uncurry k))
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, -α (h x) ≤ barrierDeriv h f g t x (k t x))
    (hx_sol : IsCaratheodorySol (closedLoopField f g k) x) (hx0 : x 0 ∈ safeSet h) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet h :=
  safety_of_cbf hh hf hg (isCBF_iff.mpr ⟨α, hcbf⟩) (isCBFWith_iff.mp hcbf).1
    hk_lip hk_cbf hx_sol hx0

/-- Classical everywhere-differentiable specialization of `safety_of_cbf` for
`ODE.IsGlobalODESolutionIci`. -/
theorem safety_of_cbf_classical {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} {k : ℝ → State n → Input m} {x₀ : State n} {x : ℝ → State n}
    (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hcbf : IsCBF h f g)
    (hα : IsExtendedClassKInf α) (hk_lip : LocallyLipschitz (uncurry k))
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, -α (h x) ≤ barrierDeriv h f g t x (k t x))
    (hx_sol : ODE.IsGlobalODESolutionIci (closedLoopField f g k) x₀ x)
    (hx0 : x₀ ∈ safeSet h) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet h := by
  have hcl_cont : Continuous (uncurry (closedLoopField f g k)) :=
    (locallyLipschitz_closedLoopField hf hg hk_lip).continuous
  have hcont : ContinuousOn (fun t ↦ closedLoopField f g k t (x t)) (Ici 0) :=
    hcl_cont.comp_continuousOn (continuousOn_id.prodMk hx_sol.continuousOn)
  have hx0' : x 0 ∈ safeSet h := by simpa only [hx_sol.apply_zero] using hx0
  rw [← hx_sol.apply_zero] at hx_sol
  exact safety_of_cbf hh hf hg hcbf hα hk_lip hk_cbf
    (IsCaratheodorySol.of_hasDerivWithinAt hx_sol hcont) hx0'

end DelayFreeCBF

end Papers.arxiv_2205_14567
