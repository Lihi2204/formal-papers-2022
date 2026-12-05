module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.DBalanced
public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import PaperLib.Geometry.Complex.KobayashiMetric

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Geometric Radii and Carathéodory–Minkowski–Lempert Comparisons

Boundary distance $\alpha(\Omega) = \mathrm{dist}(0, \partial\Omega)$, circumradius
$R(\Omega) = \frac{1}{2}\mathrm{diam}(\Omega)$, and invariant metric estimates from Sections 2–3
of Naveen Gupta and Sanjay Kumar Pant, *A note on squeezing function and its generalizations*
(`arXiv:2211.14971`):

* Geometric ball inclusions $\mathbb{B}^n(0, \alpha(\Omega)) \subseteq \Omega \subseteq
  \mathbb{B}^n(0, R(\Omega))$ for bounded balanced domains (and $\Omega \subseteq
  \mathbb{B}^n(0, 2 R(\Omega) + 1)$ for arbitrary bounded domains containing `0`).
* Exact Carathéodory distance on Euclidean balls `caratheodoryDistOn_ball_zero`.
* Rong–Yang identity $c_\Omega^*(0, z) = h_\Omega(z)$ on bounded balanced convex domains
  (`caratheodoryDistOn_zero_eq_minkowskiFunction`).
* Lempert and Carathéodory bounds for $d$-balanced domains
  (`lempertDistOn_zero_le_artanh_dMinkowskiFunction`,
  `caratheodoryDistOn_zero_le_dMinkowskiFunction`,
  `caratheodoryDistOn_zero_ge_dMinkowskiFunction_pow`).

## Main declarations

* `Papers.arxiv_2211_14971.innerBoundaryDist`, `Papers.arxiv_2211_14971.halfDiam`:
  inradius $\alpha(\Omega) = \mathrm{dist}(0, \partial\Omega)$ and half-diameter
  $R(\Omega) = \frac{1}{2}\mathrm{diam}(\Omega)$.
* `Papers.arxiv_2211_14971.innerBoundaryDist_pos`,
  `Papers.arxiv_2211_14971.ball_innerBoundaryDist_subset`,
  `Papers.arxiv_2211_14971.subset_ball_halfDiam_of_balanced`,
  `Papers.arxiv_2211_14971.innerBoundaryDist_le_halfDiam`.
* `Papers.arxiv_2211_14971.caratheodoryDistOn_ball_zero`,
  `Papers.arxiv_2211_14971.caratheodoryDistOn_zero_eq_minkowskiFunction`.
* `Papers.arxiv_2211_14971.lempertDistOn_zero_le_artanh_dMinkowskiFunction`,
  `Papers.arxiv_2211_14971.caratheodoryDistOn_zero_le_dMinkowskiFunction`,
  `Papers.arxiv_2211_14971.caratheodoryDistOn_zero_ge_dMinkowskiFunction_pow`.

## Source correspondence

In `main.tex`:

* Section 2 (lines 160, 169, 182–204): $\alpha = \mathrm{dist}(0, \partial\Omega)$,
  $R = \frac{1}{2}\mathrm{diam}(\Omega)$, $\mathbb{B}^n(0, \alpha) \subseteq \Omega \subseteq
  \mathbb{B}^n(0, R)$, $c_\Omega^*(0, z) = h_\Omega(z)$, and $c_{\mathbb{B}^n(0, r)}^*(0, z) =
  \frac{1}{r} \|z\|$.
* Section 3 (lines 298–300, 312, 326–331, 439, 450–451): $P = R + 1$,
  $L = \max_{1 \le i \le n} d_i$, and Carathéodory/Lempert bounds in terms of $h_{d,\Omega}$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

section GeometricRadii

variable {n : ℕ}

/-- Distance $\alpha(\Omega) = \mathrm{dist}(0, \partial\Omega)$ from the origin to the frontier
of $\Omega \subseteq \mathbb{C}^n$. -/
noncomputable def innerBoundaryDist (Ω : Set (EuclideanSpace ℂ (Fin n))) : ℝ :=
  Metric.infDist 0 (frontier Ω)

/-- Definitional unfolding of `innerBoundaryDist`. -/
lemma innerBoundaryDist_def (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    innerBoundaryDist Ω = Metric.infDist 0 (frontier Ω) :=
  rfl

/-- Half-diameter $R(\Omega) = \frac{1}{2} \mathrm{diam}(\Omega)$ of
$\Omega \subseteq \mathbb{C}^n$. -/
noncomputable def halfDiam (Ω : Set (EuclideanSpace ℂ (Fin n))) : ℝ :=
  Metric.diam Ω / 2

/-- Definitional unfolding of `halfDiam`. -/
lemma halfDiam_def (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    halfDiam Ω = Metric.diam Ω / 2 :=
  rfl

private lemma not_isBounded_univ_euclidean [NeZero n]
    (hbdd : Bornology.IsBounded (univ : Set (EuclideanSpace ℂ (Fin n)))) : False := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  let w : EuclideanSpace ℂ (Fin n) := ((max C 0 + 1 : ℝ) : ℂ) • EuclideanSpace.single 0 1
  have hw := hC (mem_univ w)
  rw [mem_closedBall, dist_zero_right] at hw
  have hnorm : ‖w‖ = max C 0 + 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one]
  linarith [le_max_left C 0]

/-- For an open, bounded set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$) containing `0`, the
frontier $\partial\Omega$ is nonempty. -/
theorem frontier_nonempty_of_isOpen_isBounded [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) :
    (frontier Ω).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
  rcases hemp with rfl | rfl
  · exact notMem_empty 0 h0
  · exact not_isBounded_univ_euclidean hbdd

/-- For an open, bounded set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$) containing `0`,
$\alpha(\Omega) = \mathrm{dist}(0, \partial\Omega) > 0$. -/
theorem innerBoundaryDist_pos [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) :
    0 < innerBoundaryDist Ω := by
  have hfront_ne := frontier_nonempty_of_isOpen_isBounded hopen hbdd h0
  have h0_not_front : (0 : EuclideanSpace ℂ (Fin n)) ∉ frontier Ω := by
    intro hf
    have h1 := hf.2
    rw [hopen.interior_eq] at h1
    exact h1 h0
  rw [innerBoundaryDist_def]
  exact (isClosed_frontier.notMem_iff_infDist_pos hfront_ne).mp h0_not_front

/-- For an open set $\Omega \subseteq \mathbb{C}^n$ containing `0`, the open ball
$\mathbb{B}^n(0, \alpha(\Omega))$ is contained in $\Omega$. -/
theorem ball_innerBoundaryDist_subset {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) :
    ball (0 : EuclideanSpace ℂ (Fin n)) (innerBoundaryDist Ω) ⊆ Ω := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  by_cases hz0 : z = 0
  · subst hz0; exact h0
  · by_contra hz_not
    let S : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ((t : ℂ) • z) ∉ Ω}
    have h1_mem : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa using hz_not⟩
    have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := by
      have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • z) :=
        Complex.continuous_ofReal.smul (continuous_const : Continuous (fun _ : ℝ ↦ z))
      exact isClosed_Icc.inter (hopen.isClosed_compl.preimage hcont)
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 fun hzero ↦ ?_
      have hmem0 := ht₀_mem.2
      rw [← hzero, Complex.ofReal_zero, zero_smul] at hmem0
      exact hmem0 h0
    have ht₀_cl : ((t₀ : ℂ) • z) ∈ closure Ω := by
      rw [mem_closure_iff_seq_limit]
      let u : ℕ → ℝ := fun k ↦ t₀ * (1 - 1 / ((k : ℝ) + 2))
      refine ⟨fun k ↦ (u k : ℂ) • z, fun k ↦ ?_, ?_⟩
      · by_contra hu_not
        have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        have hfrac_le : 1 / ((k : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hu_mem : u k ∈ S := by
          refine ⟨⟨mul_nonneg ht₀_mem.1.1 (by linarith), ?_⟩, hu_not⟩
          have h1 : 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by linarith
          nlinarith [ht₀_mem.1.2]
        have hle : t₀ ≤ u k := csInf_le hS_bdd hu_mem
        have hlt : u k < t₀ := by
          dsimp [u]
          nlinarith
        linarith
      · have hu_lim : Tendsto u atTop (𝓝 t₀) := by
          have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            have hcomp :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine hcomp.congr fun k ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          have h1 : Tendsto (fun k : ℕ ↦ t₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (t₀ * (1 - 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
          simpa [u] using h1
        have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • z) :=
          Complex.continuous_ofReal.smul (continuous_const : Continuous (fun _ : ℝ ↦ z))
        exact (hcont.tendsto t₀).comp hu_lim
    have ht₀_front : ((t₀ : ℂ) • z) ∈ frontier Ω := by
      refine ⟨ht₀_cl, ?_⟩
      rw [hopen.interior_eq]
      exact ht₀_mem.2
    have hinf_le : innerBoundaryDist Ω ≤ dist (0 : EuclideanSpace ℂ (Fin n)) ((t₀ : ℂ) • z) :=
      Metric.infDist_le_dist_of_mem ht₀_front
    rw [dist_zero_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at hinf_le
    have hmul_le : t₀ * ‖z‖ ≤ 1 * ‖z‖ :=
      mul_le_mul_of_nonneg_right ht₀_mem.1.2 (norm_nonneg z)
    linarith

/-- For an open, bounded, balanced set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$), every
point $z \in \Omega$ satisfies $\|z\| < R(\Omega)$, i.e.,
$\Omega \subseteq \mathbb{B}^n(0, R(\Omega))$. -/
theorem norm_lt_halfDiam_of_balanced [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hbal : Balanced ℂ Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    ‖z‖ < halfDiam Ω := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen z hz
  by_cases hz0 : z = 0
  · subst hz0
    let w : EuclideanSpace ℂ (Fin n) := ((δ / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1
    have hw_norm : ‖w‖ = δ / 2 := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
    have hw_mem : w ∈ Ω := hδ (by simpa [mem_ball_zero_iff, hw_norm] using half_lt_self hδ_pos)
    have hnw_mem : -w ∈ Ω := by
      have h1 := hbal.smul_mem (a := (-1 : ℂ)) (by simp) hw_mem
      simpa using h1
    have hdiam : dist w (-w) ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hbdd hw_mem hnw_mem
    have hdist : dist w (-w) = δ := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul,
        Real.norm_of_nonneg (by norm_num), hw_norm]
      ring
    rw [halfDiam_def, norm_zero]
    linarith
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let c : ℝ := 1 + δ / (2 * ‖z‖)
    have hc_gt : 1 < c := by
      have : 0 < δ / (2 * ‖z‖) := by positivity
      linarith
    let w : EuclideanSpace ℂ (Fin n) := (c : ℂ) • z
    have hw_mem : w ∈ Ω := by
      refine hδ ?_
      rw [mem_ball, dist_eq_norm]
      have hsub : w - z = ((c - 1 : ℝ) : ℂ) • z := by
        change (c : ℂ) • z - z = ((c - 1 : ℝ) : ℂ) • z
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hc1 : c - 1 = δ / (2 * ‖z‖) := by dsimp [c]; ring
      rw [hc1]
      calc δ / (2 * ‖z‖) * ‖z‖ = δ / 2 := by field_simp [hz_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hnw_mem : -w ∈ Ω := by
      have h1 := hbal.smul_mem (a := (-1 : ℂ)) (by simp) hw_mem
      simpa using h1
    have hdiam : dist w (-w) ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hbdd hw_mem hnw_mem
    have hdist : dist w (-w) = 2 * (c * ‖z‖) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      change 2 * ‖(c : ℂ) • z‖ = 2 * (c * ‖z‖)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [halfDiam_def]
    nlinarith

/-- For an open, bounded, balanced set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$),
$\Omega \subseteq \mathbb{B}^n(0, R(\Omega))$. -/
theorem subset_ball_halfDiam_of_balanced [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hbal : Balanced ℂ Ω) :
    Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) (halfDiam Ω) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (norm_lt_halfDiam_of_balanced hopen hbdd hbal hz)

/-- For any bounded set $\Omega \subseteq \mathbb{C}^n$ containing `0`,
$\Omega \subseteq \mathbb{B}^n(0, 2 R(\Omega) + 1)$. -/
theorem subset_ball_two_mul_halfDiam_add_one {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) :
    Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) (2 * halfDiam Ω + 1) := by
  intro z hz
  rw [mem_ball_zero_iff, halfDiam_def]
  have h1 : dist z 0 ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hbdd hz h0
  rw [dist_zero_right] at h1
  linarith

/-- For an open, nonempty, bounded, balanced set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$),
$0 < \alpha(\Omega) \le R(\Omega)$. -/
theorem innerBoundaryDist_le_halfDiam [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (hbal : Balanced ℂ Ω) :
    innerBoundaryDist Ω ≤ halfDiam Ω := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := by
    obtain ⟨w, hw⟩ := hne
    simpa using hbal.smul_mem (a := (0 : ℂ)) (by simp) hw
  have hα : 0 < innerBoundaryDist Ω := innerBoundaryDist_pos hopen hbdd h0
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := max (innerBoundaryDist Ω / 2) (innerBoundaryDist Ω - ε / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hα) (le_max_left _ _)
  have hr_lt : r < innerBoundaryDist Ω :=
    max_lt (half_lt_self hα) (by linarith)
  let w : EuclideanSpace ℂ (Fin n) := (r : ℂ) • EuclideanSpace.single 0 1
  have hw_norm : ‖w‖ = r := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  have hw_mem : w ∈ Ω :=
    ball_innerBoundaryDist_subset hopen h0 (mem_ball_zero_iff.mpr (hw_norm.trans_lt hr_lt))
  have hlt_R : r < halfDiam Ω :=
    hw_norm ▸ norm_lt_halfDiam_of_balanced hopen hbdd hbal hw_mem
  have hle_r : innerBoundaryDist Ω - ε / 2 ≤ r := le_max_right _ _
  linarith

end GeometricRadii

/-! ### Carathéodory Distance on Balls and Balanced Convex Domains -/

section CaratheodoryBalanced

variable {n : ℕ}

/-- On an open Euclidean ball $\mathbb{B}^n(0, r)$ ($r > 0$), the Carathéodory Möbius distance
from the origin satisfies $c_{\mathbb{B}^n(0, r)}^*(0, z) = \frac{\|z\|}{r}$ for all
$z \in \mathbb{B}^n(0, r)$. -/
theorem caratheodoryDistOn_ball_zero {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r) :
    Complex.caratheodoryDistOn (ball (0 : EuclideanSpace ℂ (Fin n)) r) 0 z = ‖z‖ / r := by
  let L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun w ↦ ((r : ℂ)⁻¹) • w
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ smul_comm ((r : ℂ)⁻¹) c x
      invFun := fun w ↦ (r : ℂ) • w
      left_inv := fun w ↦ by
        change (r : ℂ) • ((r : ℂ)⁻¹ • w) = w
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
      right_inv := fun w ↦ by
        change (r : ℂ)⁻¹ • ((r : ℂ) • w) = w
        rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
      continuous_toFun :=
        Continuous.smul (X := EuclideanSpace ℂ (Fin n)) (M := ℂ) continuous_const continuous_id
      continuous_invFun :=
        Continuous.smul (X := EuclideanSpace ℂ (Fin n)) (M := ℂ) continuous_const continuous_id }
  have hL_apply : ∀ w : EuclideanSpace ℂ (Fin n), L w = ((r : ℂ)⁻¹) • w := fun _ ↦ rfl
  have himg : L '' ball (0 : EuclideanSpace ℂ (Fin n)) r =
      ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    ext w
    simp only [mem_image, mem_ball_zero_iff, hL_apply]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr]
      exact hx
    · refine ⟨(r : ℂ) • w, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr hw
      · rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
  have hbih : Complex.IsBiholomorphicOn L
      (ball (0 : EuclideanSpace ℂ (Fin n)) r) (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    rw [← himg]
    exact L.isBiholomorphicOn _
  have hinv := Complex.caratheodoryDistOn_of_isBiholomorphicOn hbih
    (mem_ball_self hr) hz
  rw [← hinv, map_zero, Complex.caratheodoryDistOn_comm,
    Complex.caratheodoryDistOn_unitBall_zero (himg ▸ mem_image_of_mem L hz), hL_apply,
    norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

private noncomputable def complexifyRealDual (ℓ : StrongDual ℝ (EuclideanSpace ℂ (Fin n))) :
    StrongDual ℂ (EuclideanSpace ℂ (Fin n)) where
  toFun v := (ℓ v : ℂ) - Complex.I * (ℓ (Complex.I • v) : ℂ)
  map_add' u v := by simp only [smul_add, map_add, Complex.ofReal_add]; ring
  map_smul' c v := by
    have hsmul : c • v = c.re • v + c.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
    have hIsmul : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
      rw [← smul_assoc, smul_eq_mul]
      have hIc : Complex.I * c = (((-c.im : ℝ) : ℂ)) + (c.re : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hIc, add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
    have h1 : ℓ (c • v) = c.re * ℓ v + c.im * ℓ (Complex.I • v) := by
      rw [hsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h2 : ℓ (Complex.I • (c • v)) = (-c.im) * ℓ v + c.re * ℓ (Complex.I • v) := by
      rw [hIsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_eq_mul, h1, h2]
    apply Complex.ext <;> simp
  cont := (Complex.continuous_ofReal.comp ℓ.continuous).sub
    (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (ℓ.continuous.comp
          (Continuous.smul (X := EuclideanSpace ℂ (Fin n)) (M := ℂ)
            continuous_const continuous_id))))

private lemma complexifyRealDual_re (ℓ : StrongDual ℝ (EuclideanSpace ℂ (Fin n)))
    (v : EuclideanSpace ℂ (Fin n)) :
    (complexifyRealDual ℓ v).re = ℓ v := by
  dsimp [complexifyRealDual]
  simp

private lemma minkowskiFunction_pos_of_ne_zero {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    0 < minkowskiFunction Ω z := by
  refine lt_of_le_of_ne (minkowskiFunction_nonneg Ω z) fun hzero ↦ ?_
  have hne : {t : ℝ | 0 < t ∧ ((t : ℂ)⁻¹ • z) ∈ Ω}.Nonempty := by
    have hcont : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ • z)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
        simpa using h1
      simpa using (hinv.smul (tendsto_const_nhds (x := z)))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hcont.eventually (hopen.mem_nhds h0))
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), hM _ (le_max_left M 1)⟩
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let ε : ℝ := ‖z‖ / (max C 0 + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨t, ⟨ht_pos, ht_mem⟩, ht_lt⟩ := exists_lt_of_csInf_lt hne (hzero.symm ▸ hε_pos)
  have hnorm_le : ‖((t : ℂ)⁻¹ • z)‖ ≤ C := by
    simpa [mem_closedBall, dist_zero_right] using hC ht_mem
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
    inv_mul_eq_div, div_le_iff₀ ht_pos] at hnorm_le
  have hC_lt : C < max C 0 + 1 := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  have hmul_lt : C * t < (max C 0 + 1) * ε :=
    calc C * t ≤ (max C 0 + 1) * t := mul_le_mul_of_nonneg_right hC_lt.le ht_pos.le
      _ < (max C 0 + 1) * ε := mul_lt_mul_of_pos_left ht_lt (by positivity)
  have heps_eq : (max C 0 + 1) * ε = ‖z‖ := mul_div_cancel₀ _ (by positivity)
  linarith

/-- Carathéodory–Minkowski identity: for an open, nonempty, bounded, balanced, convex set
$\Omega \subseteq \mathbb{C}^n$ and every $z \in \Omega$, $c_\Omega^*(0, z) = h_\Omega(z)$. -/
theorem caratheodoryDistOn_zero_eq_minkowskiFunction {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hbal : Balanced ℂ Ω) (hconv : Convex ℝ Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.caratheodoryDistOn Ω 0 z = minkowskiFunction Ω z := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := by
    obtain ⟨w, hw⟩ := hne
    simpa using hbal.smul_mem (a := (0 : ℂ)) (by simp) hw
  refine le_antisymm ?_ ?_
  · rw [Complex.caratheodoryDistOn_comm, Complex.caratheodoryDistOn_eq_sSup_zero z h0]
    refine csSup_le ⟨0, fun _ ↦ 0, differentiableOn_const 0,
      fun _ _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ ?_
    rintro _ ⟨f, hf, hmaps, hf0, rfl⟩
    rw [minkowskiFunction_def]
    have hneS : {t : ℝ | 0 < t ∧ ((t : ℂ)⁻¹ • z) ∈ Ω}.Nonempty :=
      ⟨1, zero_lt_one, by simpa using hz⟩
    refine le_csInf hneS ?_
    rintro t ⟨ht_pos, htw⟩
    by_cases ht1 : 1 ≤ t
    · exact (mem_ball_zero_iff.mp (hmaps hz)).le.trans ht1
    · push Not at ht1
      let w : EuclideanSpace ℂ (Fin n) := (t : ℂ)⁻¹ • z
      let φ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ ζ • w
      have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) Ω := fun ζ hζ ↦
        hbal.smul_mem (mem_ball_zero_iff.mp hζ).le htw
      have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
        (differentiable_id.smul_const w).differentiableOn
      have hcomp_diff : DifferentiableOn ℂ (f ∘ φ) (ball (0 : ℂ) 1) :=
        hf.comp hφ_diff hφ_maps
      have hcomp_maps : MapsTo (f ∘ φ) (ball (0 : ℂ) 1) (closedBall 0 1) :=
        fun ζ hζ ↦ ball_subset_closedBall (hmaps (hφ_maps hζ))
      have ht_mem : (-(t : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact ht1
      have hschwarz := Complex.norm_le_norm_of_mapsTo_ball hcomp_diff hcomp_maps
        (by simp [φ, w, hf0]) ht_mem
      have hφt : φ (t : ℂ) = z := by
        change (t : ℂ) • ((t : ℂ)⁻¹ • z) = z
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'), one_smul]
      simpa [Function.comp_apply, hφt, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        using hschwarz
  · by_cases hz0 : z = 0
    · subst hz0
      rw [minkowskiFunction_zero, Complex.caratheodoryDistOn_self]
    · set r : ℝ := minkowskiFunction Ω z
      have hr_pos : 0 < r := minkowskiFunction_pos_of_ne_zero hopen hbdd h0 hz0
      let z₀ : EuclideanSpace ℂ (Fin n) := (r : ℂ)⁻¹ • z
      have hz₀_not : z₀ ∉ Ω := by
        intro hz₀_mem
        have hcont : ContinuousAt (fun t : ℝ ↦ (t : ℂ)⁻¹ • z) r :=
          (Complex.continuous_ofReal.continuousAt.inv₀
            (Complex.ofReal_ne_zero.mpr hr_pos.ne')).smul continuousAt_const
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
          (hcont.tendsto.eventually (hopen.mem_nhds hz₀_mem))
        let t' : ℝ := r - min (δ / 2) (r / 2)
        have ht'_pos : 0 < t' := by
          have : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
          linarith
        have ht'_lt : t' < r := by
          have : 0 < min (δ / 2) (r / 2) := lt_min (half_pos hδ_pos) (half_pos hr_pos)
          linarith
        have ht'_dist : dist t' r < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
          linarith
        have hle : r ≤ t' := by
          rw [show r = minkowskiFunction Ω z from rfl, minkowskiFunction_def]
          exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht'_pos, hδ ht'_dist⟩
        linarith
      obtain ⟨ℓ₀, hℓ₀_lt⟩ := geometric_hahn_banach_open_point hconv hopen hz₀_not
      have hℓ₀_z₀_pos : 0 < ℓ₀ z₀ := by simpa using hℓ₀_lt 0 h0
      let ℓ : StrongDual ℝ (EuclideanSpace ℂ (Fin n)) := (ℓ₀ z₀)⁻¹ • ℓ₀
      have hℓ_z₀ : ℓ z₀ = 1 := inv_mul_cancel₀ hℓ₀_z₀_pos.ne'
      have hℓ_lt : ∀ w ∈ Ω, ℓ w < 1 := fun w hw ↦ by
        change (ℓ₀ z₀)⁻¹ * ℓ₀ w < 1
        rw [inv_mul_lt_one₀ hℓ₀_z₀_pos]
        exact hℓ₀_lt w hw
      let L : StrongDual ℂ (EuclideanSpace ℂ (Fin n)) := complexifyRealDual ℓ
      have hL_maps : MapsTo L Ω (ball (0 : ℂ) 1) := fun w hw ↦ by
        rw [mem_ball_zero_iff]
        by_cases hLw : L w = 0
        · simp [hLw]
        · have hLw_pos : 0 < ‖L w‖ := norm_pos_iff.mpr hLw
          let c : ℂ := starRingEnd ℂ (L w) / (‖L w‖ : ℂ)
          have hc_norm : ‖c‖ = 1 := by
            simp [c, div_self hLw_pos.ne']
          have hcw_mem : c • w ∈ Ω := hbal.smul_mem hc_norm.le hw
          have hre_eq : (L (c • w)).re = ‖L w‖ := by
            rw [L.map_smul, smul_eq_mul]
            dsimp [c]
            rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow,
              ← Complex.ofReal_div, Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hLw_pos.ne']
          rw [← hre_eq, complexifyRealDual_re]
          exact hℓ_lt (c • w) hcw_mem
      have hle := Complex.le_caratheodoryDistOn h0 hz L.differentiable.differentiableOn hL_maps
      rw [map_zero, TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_zero_right]
        at hle
      have hz_eq : z = (r : ℂ) • z₀ := by
        change z = (r : ℂ) • ((r : ℂ)⁻¹ • z)
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
      have hLz_ge : r ≤ ‖L z‖ := by
        rw [hz_eq, L.map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        have h1 : 1 ≤ ‖L z₀‖ := by
          have hre : (L z₀).re = 1 := by rw [complexifyRealDual_re, hℓ_z₀]
          linarith [Complex.re_le_norm (L z₀)]
        nlinarith
      exact hLz_ge.trans hle

end CaratheodoryBalanced

/-! ### Lempert and Carathéodory Bounds on $d$-Balanced Domains -/

section CaratheodoryDBalanced

variable {n : ℕ}

private lemma dMinkowskiFunction_pos_of_ne_zero {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    0 < dMinkowskiFunction d Ω z := by
  refine lt_of_le_of_ne (dMinkowskiFunction_nonneg d Ω z) fun hzero ↦ ?_
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  have hi₀ : ∃ i₀ : Fin n, z i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    ext i
    exact hall i
  obtain ⟨i₀, hi₀_ne⟩ := hi₀
  have hzi₀_pos : 0 < ‖z i₀‖ := norm_pos_iff.mpr hi₀_ne
  let ε : ℝ := min (1 / 2) (‖z i₀‖ / (max C 0 + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨t, ⟨ht_pos, ht_mem⟩, ht_lt⟩ := exists_lt_of_csInf_lt
    (dMinkowskiFunction_set_nonempty hd hopen hne hbal z) (hzero.symm ▸ hε_pos)
  have ht_lt_one : t < 1 := lt_of_lt_of_le ht_lt ((min_le_left _ _).trans (by norm_num))
  have hnorm_le : ‖dBalancedDilate d ((t : ℂ)⁻¹) z‖ ≤ C := by
    simpa [mem_closedBall, dist_zero_right] using hC ht_mem
  have hcoord_le : ‖dBalancedDilate d ((t : ℂ)⁻¹) z i₀‖ ≤ C :=
    (PiLp.norm_apply_le _ i₀).trans hnorm_le
  rw [dBalancedDilate_apply, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ht_pos.le, inv_pow, inv_mul_eq_div] at hcoord_le
  have hpow_le : t ^ d i₀ ≤ t := pow_le_of_le_one ht_pos.le ht_lt_one.le (by have := hd i₀; omega)
  have hdiv_ge : ‖z i₀‖ / t ≤ ‖z i₀‖ / t ^ d i₀ :=
    div_le_div_of_nonneg_left hzi₀_pos.le (pow_pos ht_pos _) hpow_le
  have hle1 : ‖z i₀‖ / t ≤ C := hdiv_ge.trans hcoord_le
  rw [div_le_iff₀ ht_pos] at hle1
  have hC_lt : C < max C 0 + 1 := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  have ht_lt2 : t < ‖z i₀‖ / (max C 0 + 1) := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hmul_lt : C * t < (max C 0 + 1) * (‖z i₀‖ / (max C 0 + 1)) :=
    calc C * t ≤ (max C 0 + 1) * t := mul_le_mul_of_nonneg_right hC_lt.le ht_pos.le
      _ < (max C 0 + 1) * (‖z i₀‖ / (max C 0 + 1)) := mul_lt_mul_of_pos_left ht_lt2 (by positivity)
  have heps_eq : (max C 0 + 1) * (‖z i₀‖ / (max C 0 + 1)) = ‖z i₀‖ :=
    mul_div_cancel₀ _ (by positivity)
  linarith

/-- For an open, nonempty, $d$-balanced set $\Omega \subseteq \mathbb{C}^n$ ($d_i \ge 1$) and
$z \in \Omega$, the Lempert function satisfies
$l_\Omega(0, z) \le \mathrm{artanh}(h_{d,\Omega}(z))$
(hence $\tanh l_\Omega(0, z) \le h_{d,\Omega}(z)$). -/
theorem lempertDistOn_zero_le_artanh_dMinkowskiFunction {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.lempertDistOn Ω 0 z ≤ Real.artanh (dMinkowskiFunction d Ω z) := by
  set r : ℝ := dMinkowskiFunction d Ω z
  have hr_nn : 0 ≤ r := dMinkowskiFunction_nonneg d Ω z
  have hr_lt1 : r < 1 := (mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal z).mp hz
  have hstep : ∀ t : ℝ, r < t → t < 1 → Complex.lempertDistOn Ω 0 z ≤ Real.artanh t := by
    intro t hrt ht1
    obtain ⟨s, ⟨hs_pos, hsu⟩, hst⟩ := exists_lt_of_csInf_lt
      (dMinkowskiFunction_set_nonempty hd hopen hne hbal z) hrt
    have ht_pos : 0 < t := hs_pos.trans hst
    let w : EuclideanSpace ℂ (Fin n) := dBalancedDilate d ((t : ℂ)⁻¹) z
    have hw_mem : w ∈ Ω := by
      have heq : w = dBalancedDilate d (((s / t : ℝ) : ℂ)) (dBalancedDilate d ((s : ℂ)⁻¹) z) := by
        change dBalancedDilate d ((t : ℂ)⁻¹) z =
          dBalancedDilate d (((s / t : ℝ) : ℂ)) (dBalancedDilate d ((s : ℂ)⁻¹) z)
        rw [dBalancedDilate_mul]
        congr 1
        simp only [Complex.ofReal_div]
        field_simp [hs_pos.ne', ht_pos.ne']
      rw [heq]
      refine hbal _ hsu (((s / t : ℝ) : ℂ)) ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs_pos.le ht_pos.le)]
      exact (div_le_one ht_pos).mpr hst.le
    let φ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ dBalancedDilate d ζ w
    have hφ_disc : Complex.IsHolomorphicDisc Ω φ :=
      ⟨(differentiable_dBalancedDilate_scalar d w).differentiableOn,
        fun ζ hζ ↦ hbal w hw_mem ζ (mem_ball_zero_iff.mp hζ).le⟩
    have hφ0 : φ 0 = 0 := dBalancedDilate_zero_scalar hd w
    have hφt : φ (t : ℂ) = z := by
      dsimp [φ, w]
      rw [dBalancedDilate_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        dBalancedDilate_one_scalar]
    rw [Complex.lempertDistOn_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, ρ, _, ⟨hρ0, _⟩, _, _, rfl⟩; exact Real.artanh_nonneg hρ0⟩
      ⟨φ, t, hφ_disc, ⟨ht_pos.le, ht1⟩, hφ0, hφt, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt Real.artanh r :=
    (Real.continuousOn_artanh.continuousAt (Ioo_mem_nhds (by linarith) hr_lt1))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.tendsto.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))
  let t : ℝ := r + min (δ / 2) ((1 - r) / 2)
  have ht_gt : r < t := by
    have : 0 < min (δ / 2) ((1 - r) / 2) := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr_lt1))
    linarith
  have ht_lt1 : t < 1 := by
    have : min (δ / 2) ((1 - r) / 2) ≤ (1 - r) / 2 := min_le_right _ _
    linarith
  have ht_dist : dist t r < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
    have : min (δ / 2) ((1 - r) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  exact (hstep t ht_gt ht_lt1).trans (hδ ht_dist).le

/-- Upper bound $c_\Omega^*(0, z) \le h_{d,\Omega}(z)$ for any open, nonempty, $d$-balanced set
$\Omega \subseteq \mathbb{C}^n$ ($d_i \ge 1$) and $z \in \Omega$. -/
theorem caratheodoryDistOn_zero_le_dMinkowskiFunction {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.caratheodoryDistOn Ω 0 z ≤ dMinkowskiFunction d Ω z := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := zero_mem_of_isDBalanced hd hne hbal
  rw [Complex.caratheodoryDistOn_comm, Complex.caratheodoryDistOn_eq_sSup_zero z h0]
  refine csSup_le ⟨0, fun _ ↦ 0, differentiableOn_const 0,
    fun _ _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ ?_
  rintro _ ⟨f, hf, hmaps, hf0, rfl⟩
  rw [dMinkowskiFunction_def]
  refine le_csInf (dMinkowskiFunction_set_nonempty hd hopen hne hbal z) ?_
  rintro t ⟨ht_pos, htw⟩
  by_cases ht1 : 1 ≤ t
  · exact (mem_ball_zero_iff.mp (hmaps hz)).le.trans ht1
  · push Not at ht1
    let w : EuclideanSpace ℂ (Fin n) := dBalancedDilate d ((t : ℂ)⁻¹) z
    let φ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ dBalancedDilate d ζ w
    have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) Ω := fun ζ hζ ↦
      hbal w htw ζ (mem_ball_zero_iff.mp hζ).le
    have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
      (differentiable_dBalancedDilate_scalar d w).differentiableOn
    have hcomp_diff : DifferentiableOn ℂ (f ∘ φ) (ball (0 : ℂ) 1) :=
      hf.comp hφ_diff hφ_maps
    have hcomp_maps : MapsTo (f ∘ φ) (ball (0 : ℂ) 1) (closedBall 0 1) :=
      fun ζ hζ ↦ ball_subset_closedBall (hmaps (hφ_maps hζ))
    have ht_mem : (-(t : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht1
    have hschwarz := Complex.norm_le_norm_of_mapsTo_ball hcomp_diff hcomp_maps
      (by simp [φ, w, dBalancedDilate_zero_scalar hd, hf0]) ht_mem
    have hφt : φ (t : ℂ) = z := by
      dsimp [φ, w]
      rw [dBalancedDilate_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        dBalancedDilate_one_scalar]
    simpa [Function.comp_apply, hφt, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      using hschwarz

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hcont_s : Continuous (fun θ ↦ ∑ j ∈ s, f j θ) := by
      have : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (hf i (Finset.mem_insert_self i s)) _ _)
        (Continuous.intervalIntegrable hcont_s _ _),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_exp_I_mul_nat_eq_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) /
        (Complex.I * (k : ℂ)))
        (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((k : ℂ) * (t : ℂ)))
        (Complex.I * ((k : ℂ) * 1)) θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (k : ℂ)).const_mul Complex.I
    have h2 := (Complex.hasDerivAt_exp _).comp θ h1
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr hk)
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hne] using h2.div_const (Complex.I * (k : ℂ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h2pi : Complex.exp (Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
    have heq : Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  push_cast at h2pi
  simp [h2pi]

private lemma integral_exp_neg_I_mul_nat_eq_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) /
        (-Complex.I * (k : ℂ)))
        (Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ)))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ (-Complex.I * (k : ℂ)) * (t : ℂ))
        ((-Complex.I * (k : ℂ)) * 1) θ :=
      (Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I * (k : ℂ))
    have h1' : HasDerivAt (fun t : ℝ ↦ -Complex.I * ((k : ℂ) * (t : ℂ)))
        ((-Complex.I * (k : ℂ)) * 1) θ := by
      convert h1 using 1
      ext t; ring
    have h2 := (Complex.hasDerivAt_exp _).comp θ h1'
    have hne : -Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Nat.cast_ne_zero.mpr hk)
    have hdiv := h2.div_const (-Complex.I * (k : ℂ))
    rwa [Function.comp_def, mul_one, mul_div_cancel_right₀ _ hne] at hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h2pi : Complex.exp (-Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
    have heq2 : -Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        -((k : ℂ) * (2 * Real.pi * Complex.I)) := by push_cast; ring
    rw [heq2, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  rw [h2pi]
  simp

/-- Quantitative Carathéodory–Hahn–Banach lower bound on bounded, $d$-balanced, convex domains:
for $z \in \Omega$ and $L = \max_{1 \le i \le n} d_i$,
$\frac{1}{2 L} h_{d,\Omega}(z)^L \le c_\Omega^*(0, z)$. -/
theorem caratheodoryDistOn_zero_ge_dMinkowskiFunction_pow [NeZero n]
    {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω) (hconv : Convex ℝ Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    (1 / (2 * ((Finset.univ.sup d : ℕ) : ℝ))) *
        (dMinkowskiFunction d Ω z) ^ (Finset.univ.sup d) ≤
      Complex.caratheodoryDistOn Ω 0 z := by
  classical
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := zero_mem_of_isDBalanced hd hne hbal
  by_cases hz0 : z = 0
  · subst hz0
    rw [dMinkowskiFunction_zero d h0, zero_pow (by omega), mul_zero,
      Complex.caratheodoryDistOn_self]
  · set r : ℝ := dMinkowskiFunction d Ω z
    have hr_pos : 0 < r := dMinkowskiFunction_pos_of_ne_zero hd hopen hne hbdd hbal hz0
    have hr_lt1 : r < 1 := (mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal z).mp hz
    let z₀ : EuclideanSpace ℂ (Fin n) := dBalancedDilate d ((r : ℂ)⁻¹) z
    have hz₀_not : z₀ ∉ Ω := by
      intro hz₀_mem
      have hcont : ContinuousAt (fun t : ℝ ↦ dBalancedDilate d ((t : ℂ)⁻¹) z) r := by
        have hinv : ContinuousAt (fun t : ℝ ↦ (t : ℂ)⁻¹) r :=
          Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        exact ((differentiable_dBalancedDilate_scalar d z).continuous.tendsto _).comp hinv
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.tendsto.eventually (hopen.mem_nhds hz₀_mem))
      let t' : ℝ := r - min (δ / 2) (r / 2)
      have ht'_pos : 0 < t' := by
        have : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
        linarith
      have ht'_lt : t' < r := by
        have : 0 < min (δ / 2) (r / 2) := lt_min (half_pos hδ_pos) (half_pos hr_pos)
        linarith
      have ht'_dist : dist t' r < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hle : r ≤ t' := by
        rw [show r = dMinkowskiFunction d Ω z from rfl, dMinkowskiFunction_def]
        exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht'_pos, hδ ht'_dist⟩
      linarith
    obtain ⟨ℓ₀, hℓ₀_lt⟩ := geometric_hahn_banach_open_point hconv hopen hz₀_not
    have hℓ₀_z₀_pos : 0 < ℓ₀ z₀ := by simpa using hℓ₀_lt 0 h0
    let ℓ : StrongDual ℝ (EuclideanSpace ℂ (Fin n)) := (ℓ₀ z₀)⁻¹ • ℓ₀
    have hℓ_z₀ : ℓ z₀ = 1 := inv_mul_cancel₀ hℓ₀_z₀_pos.ne'
    have hℓ_lt : ∀ w ∈ Ω, ℓ w < 1 := fun w hw ↦ by
      change (ℓ₀ z₀)⁻¹ * ℓ₀ w < 1
      rw [inv_mul_lt_one₀ hℓ₀_z₀_pos]
      exact hℓ₀_lt w hw
    let L₀ : StrongDual ℂ (EuclideanSpace ℂ (Fin n)) := complexifyRealDual ℓ
    have hL₀_re_lt : ∀ w ∈ Ω, (L₀ w).re < 1 := fun w hw ↦ by
      rw [complexifyRealDual_re]
      exact hℓ_lt w hw
    let compFunctional (m : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = m),
        (L₀ (EuclideanSpace.single i 1)) • (EuclideanSpace.proj (𝕜 := ℂ) i)
    have hcomp_dilate : ∀ (m : ℕ) (c : ℂ) (w : EuclideanSpace ℂ (Fin n)),
        compFunctional m (dBalancedDilate d c w) = c ^ m * compFunctional m w := by
      intro m c w
      simp only [compFunctional, sum_apply, smul_apply, PiLp.proj_apply, dBalancedDilate_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hdi : d i = m := (Finset.mem_filter.mp hi).2
      rw [hdi]
      ring
    have hcomp_sum : ∀ w : EuclideanSpace ℂ (Fin n),
        ∑ m ∈ Finset.Icc 1 L, compFunctional m w = L₀ w := by
      intro w
      have hw_basis : w = ∑ i : Fin n, (w i) • EuclideanSpace.single i (1 : ℂ) := by
        ext j
        simp [Pi.single_apply]
      have hL₀_expand : L₀ w = ∑ i : Fin n, L₀ (EuclideanSpace.single i 1) * w i := by
        conv_lhs => rw [hw_basis]
        simp [map_sum, L₀.map_smul, smul_eq_mul, mul_comm]
      rw [hL₀_expand]
      simp only [compFunctional, sum_apply, smul_apply, smul_eq_mul]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨d i, ⟨hd i, Finset.le_sup (Finset.mem_univ i)⟩, rfl⟩
      · intro m₁ _ m₂ _ hne_m
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne_m ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hL₀_dilate_expand : ∀ (c : ℂ) (w : EuclideanSpace ℂ (Fin n)),
        L₀ (dBalancedDilate d c w) = ∑ m ∈ Finset.Icc 1 L, c ^ m * compFunctional m w := by
      intro c w
      rw [← hcomp_sum (dBalancedDilate d c w)]
      exact Finset.sum_congr rfl fun m _ ↦ hcomp_dilate m c w
    -- Carathéodory coefficient bound: `‖compFunctional m w‖ ≤ 2` for all `w ∈ Ω` and `m ∈ [1, L]`.
    have hcoeff_le_two : ∀ {m : ℕ} (hm : m ∈ Finset.Icc 1 L) {w : EuclideanSpace ℂ (Fin n)}
        (hw : w ∈ Ω), ‖compFunctional m w‖ ≤ 2 := by
      intro m hm w hw
      have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      by_cases hzero_m : compFunctional m w = 0
      · simp [hzero_m]
      · have hnorm_pos : 0 < ‖compFunctional m w‖ := norm_pos_iff.mpr hzero_m
        let u : ℂ := starRingEnd ℂ (compFunctional m w) / (‖compFunctional m w‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by simp [u, div_self hnorm_pos.ne']
        have hu_mul : u * compFunctional m w = (‖compFunctional m w‖ : ℂ) := by
          dsimp [u]
          rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_div, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
        let A : ℝ → ℝ := fun θ ↦
          1 - (L₀ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) w)).re
        let B : ℝ → ℝ := fun θ ↦
          1 + (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))).re
        have hAB_nonneg : ∀ θ : ℝ, 0 ≤ A θ * B θ := by
          intro θ
          have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          have hA_pos : 0 < A θ := sub_pos.mpr (hL₀_re_lt _ (hbal w hw _ hexp_norm.le))
          have hB_nn : 0 ≤ B θ := by
            have hnormB : ‖u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))‖ = 1 := by
              rw [norm_mul, hu_norm, one_mul]
              have heq : -Complex.I * ((m : ℂ) * (θ : ℂ)) =
                  (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [heq, Complex.norm_exp_ofReal_mul_I]
            have hre_ge : -1 ≤ (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))).re := by
              have h1 := Complex.re_le_norm (-(u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))))
              rw [Complex.neg_re, norm_neg, hnormB] at h1
              linarith
            dsimp [B]
            linarith
          exact mul_nonneg hA_pos.le hB_nn
        have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), A θ * B θ :=
          intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ hAB_nonneg θ
        let F : ℝ → ℂ := fun θ ↦
          (1 - ∑ k ∈ Finset.Icc 1 L,
              Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
            (1 + u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))
        have hF_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
            ((2 * Real.pi : ℝ) : ℂ) * (1 - u * compFunctional m w) := by
          have hF_expand : ∀ θ : ℝ, F θ =
              (1 - u * compFunctional m w) +
                (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))) -
                  ∑ k ∈ Finset.Icc 1 L,
                    compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) -
                  ∑ k ∈ (Finset.Icc 1 L).erase m,
                    (u * compFunctional k w) *
                      (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                        Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))) := by
            intro θ
            dsimp [F]
            have hsplit : ∑ k ∈ Finset.Icc 1 L,
                (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                  (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) =
                (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) * compFunctional m w) *
                  (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) +
                ∑ k ∈ (Finset.Icc 1 L).erase m,
                  (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                    (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) :=
              (Finset.add_sum_erase _ _ hm).symm
            have hdiag : (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) * compFunctional m w) *
                (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) =
                u * compFunctional m w := by
              calc (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) * compFunctional m w) *
                    (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))
                  = (u * compFunctional m w) *
                      (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
                        Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) := by ring
                _ = (u * compFunctional m w) *
                      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)) +
                        -Complex.I * ((m : ℂ) * (θ : ℂ))) := by rw [← Complex.exp_add]
                _ = u * compFunctional m w := by simp
            calc (1 - ∑ k ∈ Finset.Icc 1 L,
                    Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                  (1 + u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))
                = 1 + u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))) -
                    ∑ k ∈ Finset.Icc 1 L,
                      Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w -
                    ∑ k ∈ Finset.Icc 1 L,
                      (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                        (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) := by
                  rw [sub_mul, mul_add, mul_one, mul_add, mul_one, Finset.sum_mul]
                  ring
              _ = (1 - u * compFunctional m w) +
                    (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))) -
                      ∑ k ∈ Finset.Icc 1 L,
                        compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) -
                      ∑ k ∈ (Finset.Icc 1 L).erase m,
                        (u * compFunctional k w) *
                          (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                            Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))) := by
                  rw [hsplit, hdiag]
                  have hs1 : ∑ k ∈ Finset.Icc 1 L,
                      Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w =
                      ∑ k ∈ Finset.Icc 1 L,
                        compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) :=
                    Finset.sum_congr rfl fun k _ ↦ by ring
                  have hs2 : ∑ k ∈ (Finset.Icc 1 L).erase m,
                      (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                        (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) =
                      ∑ k ∈ (Finset.Icc 1 L).erase m,
                        (u * compFunctional k w) *
                          (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                            Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) :=
                    Finset.sum_congr rfl fun k _ ↦ by ring
                  rw [hs1, hs2]
                  ring
          simp_rw [hF_expand]
          rw [intervalIntegral.integral_add
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const, sub_zero, Complex.real_smul]
          have htail0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))) -
                ∑ k ∈ Finset.Icc 1 L,
                  compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) -
                ∑ k ∈ (Finset.Icc 1 L).erase m,
                  (u * compFunctional k w) *
                    (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                      Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))) = 0 := by
            rw [intervalIntegral.integral_sub
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _),
              intervalIntegral.integral_sub
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _),
              intervalIntegral.integral_const_mul,
              integral_exp_neg_I_mul_nat_eq_zero (by omega), mul_zero,
              intervalIntegral_sum _ _ _ _ (fun _ _ ↦ by fun_prop),
              intervalIntegral_sum _ _ _ _ (fun _ _ ↦ by fun_prop)]
            have hsum1 : ∑ k ∈ Finset.Icc 1 L, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hk_pos : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
              rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_nat_eq_zero hk_pos,
                mul_zero]
            have hsum2 : ∑ k ∈ (Finset.Icc 1 L).erase m, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (u * compFunctional k w) *
                  (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                    Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hne_km : k ≠ m := (Finset.mem_erase.mp hk).1
              rw [intervalIntegral.integral_const_mul]
              rcases lt_or_gt_of_ne hne_km with hlt | hgt
              · have hrew : ∀ θ : ℝ,
                    Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                      Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))) =
                    Complex.exp (-Complex.I * (((m - k : ℕ) : ℂ) * (θ : ℂ))) := fun θ ↦ by
                  rw [← Complex.exp_add, Nat.cast_sub hlt.le]
                  congr 1; ring
                simp_rw [hrew]
                rw [integral_exp_neg_I_mul_nat_eq_zero (by omega), mul_zero]
              · have hrew : ∀ θ : ℝ,
                    Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                      Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))) =
                    Complex.exp (Complex.I * (((k - m : ℕ) : ℂ) * (θ : ℂ))) := fun θ ↦ by
                  rw [← Complex.exp_add, Nat.cast_sub hgt.le]
                  congr 1; ring
                simp_rw [hrew]
                rw [integral_exp_I_mul_nat_eq_zero (by omega), mul_zero]
            rw [hsum1, hsum2]
            simp
          rw [htail0, add_zero]
        have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ).re =
            2 * Real.pi * (1 - ‖compFunctional m w‖) := by
          have h1 := Complex.reCLM.intervalIntegral_comp_comm
            (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (f := F)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          change ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ).re =
            (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ).re at h1
          rw [h1, hF_int, hu_mul]
          simp
        let G : ℝ → ℂ := fun θ ↦
          (1 - ∑ k ∈ Finset.Icc 1 L,
              Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
            (1 + starRingEnd ℂ u * Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))))
        have hG_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ = ((2 * Real.pi : ℝ) : ℂ) := by
          have hG_expand : ∀ θ : ℝ, G θ = 1 +
              (starRingEnd ℂ u * Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) -
                ∑ k ∈ Finset.Icc 1 L,
                  compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) -
                ∑ k ∈ Finset.Icc 1 L,
                  (starRingEnd ℂ u * compFunctional k w) *
                    Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) * (θ : ℂ)))) := by
            intro θ
            dsimp [G]
            rw [sub_mul, mul_add, mul_one, mul_add, mul_one, Finset.sum_mul]
            have hs1 : ∑ k ∈ Finset.Icc 1 L,
                Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w =
                ∑ k ∈ Finset.Icc 1 L,
                  compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
            have hs2 : ∑ k ∈ Finset.Icc 1 L,
                (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                  (starRingEnd ℂ u * Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) =
                ∑ k ∈ Finset.Icc 1 L,
                  (starRingEnd ℂ u * compFunctional k w) *
                    Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) * (θ : ℂ))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              calc (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) *
                    (starRingEnd ℂ u * Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))))
                  = (starRingEnd ℂ u * compFunctional k w) *
                      (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) *
                        Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) := by ring
                _ = (starRingEnd ℂ u * compFunctional k w) *
                      Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) * (θ : ℂ))) := by
                  rw [← Complex.exp_add, Nat.cast_add]
                  congr 2; ring
            rw [hs1, hs2]
            ring
          simp_rw [hG_expand]
          rw [intervalIntegral.integral_add
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
          have htailG : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (starRingEnd ℂ u * Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) -
                ∑ k ∈ Finset.Icc 1 L,
                  compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) -
                ∑ k ∈ Finset.Icc 1 L,
                  (starRingEnd ℂ u * compFunctional k w) *
                    Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) * (θ : ℂ)))) = 0 := by
            rw [intervalIntegral.integral_sub
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _),
              intervalIntegral.integral_sub
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _),
              intervalIntegral.integral_const_mul,
              integral_exp_I_mul_nat_eq_zero (by omega), mul_zero,
              intervalIntegral_sum _ _ _ _ (fun _ _ ↦ by fun_prop),
              intervalIntegral_sum _ _ _ _ (fun _ _ ↦ by fun_prop)]
            have hs1 : ∑ k ∈ Finset.Icc 1 L, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                compFunctional k w * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hk_pos : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
              rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_nat_eq_zero hk_pos,
                mul_zero]
            have hs2 : ∑ k ∈ (Finset.Icc 1 L), ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (starRingEnd ℂ u * compFunctional k w) *
                  Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) * (θ : ℂ))) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hk_pos : k + m ≠ 0 := by omega
              rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_nat_eq_zero hk_pos,
                mul_zero]
            rw [hs1, hs2]
            simp
          rw [htailG, add_zero]
        have hFG_re : ∀ θ : ℝ, (F θ).re + (G θ).re = 2 * (A θ * B θ) := by
          intro θ
          have h1 : (1 - ∑ k ∈ Finset.Icc 1 L,
              Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w).re = A θ := by
            dsimp [A]
            rw [hL₀_dilate_expand]
            congr 2
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Complex.exp_nat_mul]
            congr 2; ring
          have hconj_eq : starRingEnd ℂ u * Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) =
              starRingEnd ℂ (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ)))) := by
            rw [map_mul, ← Complex.exp_conj]
            congr 2
            simp
          have hsum_FG : F θ + G θ =
              (((2 * B θ : ℝ) : ℂ)) *
                (1 - ∑ k ∈ Finset.Icc 1 L,
                  Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) * compFunctional k w) := by
            dsimp [F, G, B]
            rw [← mul_add, mul_comm, hconj_eq]
            congr 1
            have hadd_conj := Complex.add_conj (u * Complex.exp (-Complex.I * ((m : ℂ) * (θ : ℂ))))
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hadd_conj
            push_cast
            linear_combination hadd_conj
          rw [← Complex.add_re, hsum_FG, Complex.re_ofReal_mul, h1]
          ring
        have h2int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * (A θ * B θ)) =
            2 * Real.pi * (2 - ‖compFunctional m w‖) := by
          simp_rw [← hFG_re]
          rw [intervalIntegral.integral_add
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _), hre_int]
          have hG_re_int := Complex.reCLM.intervalIntegral_comp_comm
            (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (f := G)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          change ∫ θ in (0 : ℝ)..(2 * Real.pi), (G θ).re =
            (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ).re at hG_re_int
          rw [hG_re_int, hG_int, Complex.ofReal_re]
          ring
        rw [intervalIntegral.integral_const_mul] at h2int
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
    -- Since `Ω` is open, `‖compFunctional m w‖ < 2` for every `w ∈ Ω`.
    have hcoeff_lt_two : ∀ {m : ℕ} (hm : m ∈ Finset.Icc 1 L) {w : EuclideanSpace ℂ (Fin n)}
        (hw : w ∈ Ω), ‖compFunctional m w‖ < 2 := by
      intro m hm w hw
      by_cases hw0 : w = 0
      · subst hw0; simp
      · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen w hw
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let c : ℝ := 1 + δ / (2 * ‖w‖)
        have hc_gt : 1 < c := by
          have : 0 < δ / (2 * ‖w‖) := by positivity
          linarith
        have hcw_mem : (c : ℂ) • w ∈ Ω := by
          refine hδ ?_
          rw [mem_ball, dist_eq_norm, show (c : ℂ) • w - w = ((c - 1 : ℝ) : ℂ) • w by
            rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul],
            norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have hc1 : c - 1 = δ / (2 * ‖w‖) := by dsimp [c]; ring
          rw [hc1]
          calc δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw_pos.ne']
            _ < δ := half_lt_self hδ_pos
        have hle2 := hcoeff_le_two hm hcw_mem
        rw [(compFunctional m).map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hle2
        nlinarith [norm_nonneg (compFunctional m w)]
    -- By pigeonhole, some `m₀ ∈ [1, L]` has `(compFunctional m₀ z₀).re ≥ 1 / L`.
    have hex_m₀ : ∃ m₀ ∈ Finset.Icc 1 L, 1 / (L : ℝ) ≤ (compFunctional m₀ z₀).re := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ m ∈ Finset.Icc 1 L, (compFunctional m z₀).re <
          ∑ _m ∈ Finset.Icc 1 L, (1 / (L : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL_pos⟩⟩ hall
      have hsum_eq1 : ∑ m ∈ Finset.Icc 1 L, (compFunctional m z₀).re = 1 := by
        have h1 := congrArg Complex.re (hcomp_sum z₀)
        rw [Complex.re_sum] at h1
        rw [h1, complexifyRealDual_re, hℓ_z₀]
      have hcard : (Finset.Icc 1 L).card = L := by simp
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel hL_real_pos.ne'] at hsum_lt
      linarith
    obtain ⟨m₀, hm₀, hm₀_ge⟩ := hex_m₀
    let f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := ((1 / 2 : ℝ) : ℂ) • compFunctional m₀
    have hf_maps : MapsTo f Ω (ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      simp only [f, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [hcoeff_lt_two hm₀ hw]
    have hle := Complex.le_caratheodoryDistOn h0 hz f.differentiable.differentiableOn hf_maps
    rw [map_zero, TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_zero_right]
      at hle
    have hz_eq : z = dBalancedDilate d (r : ℂ) z₀ := by
      dsimp [z₀]
      rw [dBalancedDilate_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        dBalancedDilate_one_scalar]
    have hfz_ge : (1 / (2 * (L : ℝ))) * r ^ L ≤ ‖f z‖ := by
      rw [hz_eq]
      simp only [f, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hcomp_dilate]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hnorm_ge : 1 / (L : ℝ) ≤ ‖compFunctional m₀ z₀‖ :=
        hm₀_ge.trans (Complex.re_le_norm _)
      have hpow_ge : r ^ L ≤ r ^ m₀ :=
        pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Finset.mem_Icc.mp hm₀).2
      calc (1 / (2 * (L : ℝ))) * r ^ L
          = (1 / 2) * (r ^ L * (1 / (L : ℝ))) := by ring
        _ ≤ (1 / 2) * (r ^ m₀ * ‖compFunctional m₀ z₀‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hpow_ge hnorm_ge (by positivity) (pow_nonneg hr_pos.le _)
    exact hfz_ge.trans hle

end CaratheodoryDBalanced

end Papers.arxiv_2211_14971
