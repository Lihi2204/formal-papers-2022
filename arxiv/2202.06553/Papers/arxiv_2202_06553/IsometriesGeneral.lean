module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, A. Ebadian, S. Esmaeili,
   "Composition operators on Harmonic Bloch-type spaces", arXiv:2202.06553,
   https://arxiv.org/abs/2202.06553. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import PaperLib.Analysis.Complex.HarmonicBloch.Defs
public import Papers.arxiv_2202_06553.Defs

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Isometric Composition Operators on Harmonic $\alpha$-Bloch Spaces for $\alpha \neq 1$

Establishes the characterization of isometric composition operators $C_\varphi$ on
`HarmonicBlochSpace α` (`HB(α)`) for $\alpha > 0$ with $\alpha \neq 1$, under standard Lean
axioms:

* `Papers.arxiv_2202_06553.lemma2_2`: if $C_\varphi$ is an isometry on `HarmonicBlochSpace α`
  with $\alpha > 0$, then $\varphi(0) = 0$ (and `lemma2_2_of_one_le` for the bounded operator
  `compCLMOfOneLe` when $\alpha \ge 1$).
* `Papers.arxiv_2202_06553.theorem2_4`: for $0 < \alpha < 1$, $C_\varphi$ is an isometry on
  `HarmonicBlochSpace α` if and only if $\varphi$ is a rotation of the open unit disk.
* `Papers.arxiv_2202_06553.theorem2_5`,
  `Papers.arxiv_2202_06553.theorem2_5_isCompositionIsometry`: for $\alpha > 1$, $C_\varphi$
  is an isometry on `HarmonicBlochSpace α` if and only if $\varphi$ is a rotation of the open
  unit disk.
* `Papers.arxiv_2202_06553.theorem2_3`: combined characterization for $\alpha > 0$,
  $\alpha \neq 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.06553`, Section 2,
lines 414–478):

* Lemma 2.2 (, lines 415–440): `lemma2_2`, `lemma2_2_of_one_le`.
* Theorem 2.3 (, lines 442–444): `theorem2_3`.
* Theorem 2.4 (, lines 448–461): `theorem2_4`.
* Theorem 2.5 (, lines 469–478): `theorem2_5`, `theorem2_5_isCompositionIsometry`.

## Formalization Notes

In `main.tex:422-423` (Lemma 2.2), testing $L(z) = z + \bar z$ gives
$\|L \circ \varphi\|_{HB(\alpha)} = 2|\mathrm{Re}\,\varphi(0)| +
\sup_{z \in D} 2(1 - |z|^2)^\alpha |\varphi'(z)|$;
instead of ignoring $|\mathrm{Re}\,\varphi(0)|$, testing the holomorphic coordinate $z$
directly gives $|\varphi(0)| + \sup_{z \in D}(1 - |z|^2)^\alpha |\varphi'(z)| = 1$, whence the
supremum is at most $1$ (and equals $1$ once $\varphi(0) = 0$). In `main.tex:430`, the evaluation
$|f_a(a)|$ equals $|1 - 2|a|^2| < 1$ rather than $1 - 2|a|^2$ when $|a|^2 > 1/2$, which still
yields the strict contradiction $|1 - 2|a|^2| + 2|a| S < 1 + 2|a|$. In `main.tex:460`
(Theorem 2.4), the proof omitted via a missing reference to Zorboska is proved in full using
`HarmonicBlochSpace.norm_sub_rad_le_of_lt_one` and Osserman's Schwarz contraction bound on
iterates $\varphi^{[n]}$.
-/

public section

namespace Papers.arxiv_2202_06553

open Complex Filter Metric PaperLib.Complex Set Topology
open scoped ComplexConjugate Real

section PrivateHelpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma one_sub_norm_sq_le_one (z : ℂ) : 1 - ‖z‖ ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg ‖z‖]

private lemma eventuallyEq_on_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

private lemma harmonicBlochENorm_congr (α : ℝ) {f₁ f₂ : ℂ → ℂ}
    (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    harmonicBlochENorm α f₁ = harmonicBlochENorm α f₂ := by
  simp only [harmonicBlochENorm_def, harmonicBlochESeminorm_def]
  rw [heq (mem_ball_self one_pos)]
  congr 1
  refine iSup_congr fun z ↦ ?_
  rw [harmonicBlochWeight_congr α heq z.2]

private lemma seminorm_comp_monomial_one {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : IsCompositionIsometry α φ) :
    (∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ 1) ∧
      (φ 0 = 0 → ∀ C : ℝ, (∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C) →
        1 ≤ C) := by
  let m₁ := HarmonicBlochSpace.monomial hα 1
  obtain ⟨hbd, hnorm⟩ := norm_mkOfHarmonicOnNhd_comp_eq hφ_diff hφ_maps hiso m₁
  let g := HarmonicBlochSpace.mkOfHarmonicOnNhd α (m₁ ∘ φ)
    (harmonicOnNhd_comp_analyticOnNhd m₁.harmonicOnNhd hφ_diff hφ_maps) hbd
  change ‖g‖ = ‖m₁‖ at hnorm
  have hcongr : EqOn g (m₁ ∘ φ) (ball (0 : ℂ) 1) := fun _ hz ↦
    HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem α (m₁ ∘ φ) _ _ hz
  have hwt_eq : ∀ z ∈ ball (0 : ℂ) 1,
      harmonicBlochWeight α g z = (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ := by
    intro z hz
    have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
    rw [harmonicBlochWeight_congr α hcongr hz,
      harmonicBlochWeight_comp_of_differentiableAt α (m₁.differentiableAt_real hφz)
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)),
      HarmonicBlochSpace.planarWirtingerDeriv_monomial_of_mem hα 1 hφz,
      HarmonicBlochSpace.planarWirtingerDerivBar_monomial_of_mem hα 1 hφz]
    simp
  have hg0 : g 0 = φ 0 := by
    rw [hcongr (mem_ball_self one_pos), Function.comp_apply,
      HarmonicBlochSpace.monomial_apply_of_mem hα 1 (hφ_maps (mem_ball_self one_pos)), pow_one]
  have hsum : ‖φ 0‖ + g.seminorm = 1 := by
    rw [← hg0, ← HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm g, hnorm,
      HarmonicBlochSpace.norm_monomial_one hα]
  have hsem_le : g.seminorm ≤ 1 := by linarith [norm_nonneg (φ 0)]
  refine ⟨fun z hz ↦ ?_, fun h0 C hC ↦ ?_⟩
  · rw [← hwt_eq z hz]
    exact (g.harmonicBlochWeight_le_seminorm hz).trans hsem_le
  · have hsem1 : g.seminorm = 1 := by simpa [h0] using hsum
    rw [← hsem1, HarmonicBlochSpace.seminorm_le_iff]
    intro z hz
    rw [hwt_eq z hz]
    exact hC z hz

private lemma differentiableOn_iterate {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ) :
    DifferentiableOn ℂ (φ^[n]) (ball (0 : ℂ) 1) ∧
      MapsTo (φ^[n]) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  induction n with
  | zero => exact ⟨differentiableOn_id, mapsTo_id _⟩
  | succ n ih =>
      rw [Function.iterate_succ']
      exact ⟨hφ_diff.comp ih.1 ih.2, hφ_maps.comp ih.2⟩

private lemma iterate_zero_eq_zero {φ : ℂ → ℂ} (h0 : φ 0 = 0) (n : ℕ) :
    (φ^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h0]

private lemma isCompositionIsometry_iterate {α : ℝ} {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : IsCompositionIsometry α φ) (n : ℕ) :
    IsCompositionIsometry α (φ^[n]) := by
  induction n with
  | zero =>
      rw [isCompositionIsometry_iff]
      intro f
      rfl
  | succ n ih =>
      obtain ⟨hn_diff, hn_maps⟩ := differentiableOn_iterate hφ_diff hφ_maps n
      rw [isCompositionIsometry_iff]
      intro f
      obtain ⟨hbd, _⟩ := norm_mkOfHarmonicOnNhd_comp_eq hn_diff hn_maps ih f
      let g := HarmonicBlochSpace.mkOfHarmonicOnNhd α (f ∘ φ^[n])
        (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hn_diff hn_maps) hbd
      have hcongr_g : EqOn g (f ∘ φ^[n]) (ball (0 : ℂ) 1) := fun _ hz ↦
        HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem α (f ∘ φ^[n]) _ _ hz
      have hcongr_comp : EqOn (f ∘ φ^[n + 1]) (g ∘ φ) (ball (0 : ℂ) 1) := fun z hz ↦ by
        rw [Function.comp_apply, Function.iterate_succ_apply, Function.comp_apply]
        exact (hcongr_g (hφ_maps hz)).symm
      rw [harmonicBlochENorm_congr α hcongr_comp, isCompositionIsometry_iff.mp hiso g,
        harmonicBlochENorm_congr α hcongr_g, isCompositionIsometry_iff.mp ih f]

private lemma iterate_norm_le_of_not_isDiscRotation {φ : ℂ → ℂ} (hφ : IsSchwarzMap φ)
    (hrot : ¬ IsDiscRotation φ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) r) :
    φ^[n] w ∈ closedBall (0 : ℂ) r ∧
      ‖φ^[n] w‖ ≤ ((r + ‖deriv φ 0‖) / (1 + ‖deriv φ 0‖ * r)) ^ n * ‖w‖ := by
  let c : ℝ := (r + ‖deriv φ 0‖) / (1 + ‖deriv φ 0‖ * r)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_lt : c < 1 := by
    have hr_pos_mul := (mapsTo_closedBall_shrunk_of_not_isDiscRotation hφ hrot hr0 hr1).2
    nlinarith
  have hstep : ∀ u ∈ closedBall (0 : ℂ) r, u ∈ closedBall (0 : ℂ) r →
      φ u ∈ closedBall (0 : ℂ) r ∧ ‖φ u‖ ≤ c * ‖u‖ := by
    intro u hu _
    rw [mem_closedBall_zero_iff] at hu ⊢
    have hu_ball : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu.trans_lt hr1)
    have hoss := norm_le_ossermanInteriorBound hφ hu_ball
    have ha_lt : ‖deriv φ 0‖ < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hφ).mpr hrot
    have hden1 : 0 < 1 + ‖deriv φ 0‖ * ‖u‖ := by positivity
    have hden2 : 0 < 1 + ‖deriv φ 0‖ * r := by positivity
    have hfrac_le : (‖u‖ + ‖deriv φ 0‖) / (1 + ‖deriv φ 0‖ * ‖u‖) ≤ c := by
      dsimp only [c]
      rw [div_le_div_iff₀ hden1 hden2]
      have hdiff : (r + ‖deriv φ 0‖) * (1 + ‖deriv φ 0‖ * ‖u‖) -
          (‖u‖ + ‖deriv φ 0‖) * (1 + ‖deriv φ 0‖ * r) =
          (1 - ‖deriv φ 0‖ ^ 2) * (r - ‖u‖) := by ring
      have hnonneg : 0 ≤ (1 - ‖deriv φ 0‖ ^ 2) * (r - ‖u‖) :=
        mul_nonneg (by nlinarith [norm_nonneg (deriv φ 0)]) (by linarith)
      linarith
    have hnorm_le : ‖φ u‖ ≤ c * ‖u‖ := by
      calc ‖φ u‖ ≤ ‖u‖ * ((‖u‖ + ‖deriv φ 0‖) / (1 + ‖deriv φ 0‖ * ‖u‖)) := hoss
        _ ≤ ‖u‖ * c := mul_le_mul_of_nonneg_left hfrac_le (norm_nonneg u)
        _ = c * ‖u‖ := mul_comm _ _
    refine ⟨hnorm_le.trans ?_, hnorm_le⟩
    calc c * ‖u‖ ≤ 1 * r := mul_le_mul hc_lt.le hu (norm_nonneg u) zero_le_one
      _ = r := one_mul r
  induction n with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hw, le_rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h_in, h_bd⟩ := ih
      obtain ⟨h_next_in, h_next_bd⟩ := hstep (φ^[n] w) h_in h_in
      refine ⟨h_next_in, h_next_bd.trans ?_⟩
      calc c * ‖φ^[n] w‖ ≤ c * (c ^ n * ‖w‖) := mul_le_mul_of_nonneg_left h_bd hc_nonneg
        _ = c ^ (n + 1) * ‖w‖ := by rw [pow_succ']; ring

end PrivateHelpers

/-! ### Main Results of Section 2 ($\alpha \neq 1$) -/

section MainResults

/-- Any holomorphic self-map of the open unit disk inducing an isometric composition operator on
`HarmonicBlochSpace α` ($\alpha > 0$) fixes the origin. -/
theorem lemma2_2 {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : IsCompositionIsometry α φ) : φ 0 = 0 := by
  have hbd_φ := (seminorm_comp_monomial_one hα.le hφ_diff hφ_maps hiso).1
  by_contra ha0
  set a : ℂ := φ 0
  have ha_ball : a ∈ ball (0 : ℂ) 1 := hφ_maps (mem_ball_self one_pos)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
  let f : HarmonicBlochSpace α :=
    HarmonicBlochSpace.const α 1 -
      (star a • HarmonicBlochSpace.monomial hα.le 1 +
        a • HarmonicBlochSpace.conjMonomial hα.le 1)
  have hf_eq : EqOn f (fun w : ℂ ↦ (1 - star a * w) + conj (-(star a * w))) (ball (0 : ℂ) 1) := by
    intro w hw
    simp only [f, HarmonicBlochSpace.sub_apply, HarmonicBlochSpace.add_apply,
      HarmonicBlochSpace.smul_apply, HarmonicBlochSpace.const_apply_of_mem α 1 hw,
      HarmonicBlochSpace.monomial_apply_of_mem hα.le 1 hw,
      HarmonicBlochSpace.conjMonomial_apply_of_mem hα.le 1 hw, pow_one]
    simp [mul_comm, sub_eq_add_neg]
    ring
  have hf_deriv : ∀ z ∈ ball (0 : ℂ) 1,
      planarWirtingerDeriv f z = -(star a) ∧ planarWirtingerDerivBar f z = -a := by
    intro z hz
    have hev := eventuallyEq_on_ball hf_eq hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - star a * w) z :=
      (differentiableAt_const 1).sub ((differentiableAt_const (star a)).mul differentiableAt_id)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ -(star a * w)) z :=
      ((differentiableAt_const (star a)).mul differentiableAt_id).neg
    have hd1 : deriv (fun w : ℂ ↦ 1 - star a * w) z = -(star a) := by
      have hh : (fun w : ℂ ↦ 1 - star a * w) = fun w : ℂ ↦ 1 + (-(star a)) * w := by
        ext w; ring
      rw [hh]
      simp
    have hd2 : deriv (fun w : ℂ ↦ -(star a * w)) z = -(star a) := by
      have hh : (fun w : ℂ ↦ -(star a * w)) = fun w : ℂ ↦ (-(star a)) * w := by
        ext w; ring
      rw [hh]
      simp
    rw [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj h1 h2, planarWirtingerDerivBar_add_conj h1 h2, hd1, hd2]
    exact ⟨rfl, by simp⟩
  have hf0 : f 0 = 1 := by
    rw [hf_eq (mem_ball_self one_pos)]
    simp
  have hfa : f a = ((1 - 2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [hf_eq ha_ball]
    have hca : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    simp only [Complex.star_def, map_neg, map_mul, starRingEnd_self_apply]
    rw [show (starRingEnd ℂ) a = star a from rfl,
      show a * star a = star a * a by ring, hca]
    push_cast; ring
  have hf_wt : ∀ z ∈ ball (0 : ℂ) 1,
      harmonicBlochWeight α f z = (1 - ‖z‖ ^ 2) ^ α * (2 * ‖a‖) := by
    intro z hz
    rw [harmonicBlochWeight_apply, (hf_deriv z hz).1, (hf_deriv z hz).2,
      norm_neg, norm_neg, norm_star]
    ring
  have hf_sem : f.seminorm = 2 * ‖a‖ := by
    refine le_antisymm ((HarmonicBlochSpace.seminorm_le_iff f).mpr fun z hz ↦ ?_) ?_
    · rw [hf_wt z hz]
      have hpow : (1 - ‖z‖ ^ 2) ^ α ≤ 1 :=
        Real.rpow_le_one (one_sub_norm_sq_pos hz).le (one_sub_norm_sq_le_one z) hα.le
      nlinarith [norm_nonneg a]
    · have h0 := f.harmonicBlochWeight_le_seminorm (mem_ball_self one_pos)
      rw [hf_wt 0 (mem_ball_self one_pos)] at h0
      simpa using h0
  have hf_norm : ‖f‖ = 1 + 2 * ‖a‖ := by
    rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, hf0, norm_one, hf_sem]
  obtain ⟨hbd, hnorm_g⟩ := norm_mkOfHarmonicOnNhd_comp_eq hφ_diff hφ_maps hiso f
  let g := HarmonicBlochSpace.mkOfHarmonicOnNhd α (f ∘ φ)
    (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ_diff hφ_maps) hbd
  change ‖g‖ = ‖f‖ at hnorm_g
  have hg_congr : EqOn g (f ∘ φ) (ball (0 : ℂ) 1) := fun _ hz ↦
    HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem α (f ∘ φ) _ _ hz
  have hg0_norm : ‖g 0‖ < 1 := by
    rw [hg_congr (mem_ball_self one_pos), Function.comp_apply, hfa, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_pos
    have ha_sq_lt : ‖a‖ ^ 2 < 1 := by nlinarith
    constructor <;> linarith
  have hg_sem : g.seminorm ≤ 2 * ‖a‖ := by
    refine (HarmonicBlochSpace.seminorm_le_iff g).mpr fun z hz ↦ ?_
    have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
    rw [harmonicBlochWeight_congr α hg_congr hz,
      harmonicBlochWeight_comp_of_differentiableAt α (f.differentiableAt_real hφz)
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)),
      (hf_deriv (φ z) hφz).1, (hf_deriv (φ z) hφz).2, norm_neg, norm_neg, norm_star]
    have h1 := hbd_φ z hz
    calc (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ * (‖a‖ + ‖a‖)
        = ((1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖) * (2 * ‖a‖) := by ring
      _ ≤ 1 * (2 * ‖a‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * ‖a‖ := one_mul _
  have hg_lt : ‖g‖ < 1 + 2 * ‖a‖ := by
    rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm]
    linarith
  linarith [hnorm_g, hf_norm, hg_lt]

/-- Any holomorphic self-map of the open unit disk inducing an isometric `compCLMOfOneLe` operator
on `HarmonicBlochSpace α` (`1 ≤ α`) fixes the origin. -/
theorem lemma2_2_of_one_le {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : Isometry (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps)) : φ 0 = 0 :=
  lemma2_2 (by linarith) hφ_diff hφ_maps
    ((isCompositionIsometry_iff_isometry_compCLMOfOneLe hα hφ_diff hφ_maps).mpr hiso)

/-- For `0 < α < 1`, a holomorphic self-map `φ` of the open unit disk induces an isometric
composition operator on `HarmonicBlochSpace α` if and only if `φ` is a disk rotation. -/
theorem theorem2_4 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsCompositionIsometry α φ ↔ IsDiscRotation φ := by
  refine ⟨fun hiso ↦ ?_, fun hrot ↦ isCompositionIsometry_of_isDiscRotation α hrot⟩
  have hφ0 : φ 0 = 0 := lemma2_2 hα0 hφ_diff hφ_maps hiso
  have hφ_schw : IsSchwarzMap φ := isSchwarzMap_iff.mpr ⟨hφ_diff, hφ_maps, hφ0⟩
  by_contra hnot
  let m₂ := HarmonicBlochSpace.monomial hα0.le 2
  have hm₂_pos : 0 < ‖m₂‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hval := DFunLike.congr_fun h0 (1 / 2 : ℂ)
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
      norm_num
    rw [HarmonicBlochSpace.zero_apply,
      HarmonicBlochSpace.monomial_apply_of_mem hα0.le 2 hhalf] at hval
    norm_num at hval
  set ε : ℝ := ‖m₂‖ / 4
  have hε_pos : 0 < ε := by positivity
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  set δ : ℝ := min (1 / 2 : ℝ) (((ε / 4) * (1 - α)) ^ (1 - α)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  set r : ℝ := 1 - δ
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hr_rad : (1 - r) ^ (1 - α) / (1 - α) < ε / 2 := by
    have h1r : 1 - r = δ := by ring
    have hδ_le : δ ≤ ((ε / 4) * (1 - α)) ^ (1 - α)⁻¹ := min_le_right _ _
    have hpow : (1 - r) ^ (1 - α) ≤ (ε / 4) * (1 - α) := by
      rw [h1r]
      calc δ ^ (1 - α) ≤ (((ε / 4) * (1 - α)) ^ (1 - α)⁻¹) ^ (1 - α) :=
            Real.rpow_le_rpow hδ_pos.le hδ_le h1mα.le
        _ = (ε / 4) * (1 - α) := Real.rpow_inv_rpow (by positivity) h1mα.ne'
    have hdiv : (1 - r) ^ (1 - α) / (1 - α) ≤ ε / 4 := by
      rw [div_le_iff₀ h1mα]
      exact hpow
    linarith
  let c : ℝ := (r + ‖deriv φ 0‖) / (1 + ‖deriv φ 0‖ * r)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_lt : c < 1 := by
    have hshrunk := (mapsTo_closedBall_shrunk_of_not_isDiscRotation hφ_schw hnot hr0 hr1).2
    nlinarith
  obtain ⟨n, hn_pow⟩ := exists_pow_lt_of_lt_one (half_pos hε_pos) hc_lt
  obtain ⟨hn_diff, hn_maps⟩ := differentiableOn_iterate hφ_diff hφ_maps n
  have hn_iso : IsCompositionIsometry α (φ^[n]) :=
    isCompositionIsometry_iterate hφ_diff hφ_maps hiso n
  let m₁ := HarmonicBlochSpace.monomial hα0.le 1
  obtain ⟨hbd₁, hnorm₁⟩ := norm_mkOfHarmonicOnNhd_comp_eq hn_diff hn_maps hn_iso m₁
  let g₁ := HarmonicBlochSpace.mkOfHarmonicOnNhd α (m₁ ∘ φ^[n])
    (harmonicOnNhd_comp_analyticOnNhd m₁.harmonicOnNhd hn_diff hn_maps) hbd₁
  change ‖g₁‖ = ‖m₁‖ at hnorm₁
  have hg₁_congr : EqOn g₁ (m₁ ∘ φ^[n]) (ball (0 : ℂ) 1) := fun _ hz ↦
    HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem α (m₁ ∘ φ^[n]) _ _ hz
  have hg₁_eq : ∀ z ∈ ball (0 : ℂ) 1, g₁ z = φ^[n] z := fun z hz ↦ by
    rw [hg₁_congr hz, Function.comp_apply,
      HarmonicBlochSpace.monomial_apply_of_mem hα0.le 1 (hn_maps hz), pow_one]
  have hg₁_sem : g₁.seminorm = 1 := by
    have h0 : g₁ 0 = 0 := by rw [hg₁_eq 0 (mem_ball_self one_pos), iterate_zero_eq_zero hφ0 n]
    have hsum := HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm g₁
    rw [h0, norm_zero, zero_add] at hsum
    rw [← hsum, hnorm₁, HarmonicBlochSpace.norm_monomial_one hα0.le]
  have hunif : ∀ z ∈ ball (0 : ℂ) 1, ‖φ^[n] z‖ < ε := by
    intro z hz
    have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [mem_ball_zero_iff.mp hz]
    have hrz_cb : (r : ℂ) * z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [mem_ball_zero_iff.mp hz]
    have hdiff_rad : ‖φ^[n] z - φ^[n] ((r : ℂ) * z)‖ < ε / 2 := by
      rw [← hg₁_eq z hz, ← hg₁_eq ((r : ℂ) * z) hrz]
      have hrad := g₁.norm_sub_rad_le_of_lt_one hα0 hα1 hr0.le hr1 hz
      rw [hg₁_sem, mul_one] at hrad
      exact hrad.trans_lt hr_rad
    have hiter_rad : ‖φ^[n] ((r : ℂ) * z)‖ < ε / 2 := by
      have hcb := (iterate_norm_le_of_not_isDiscRotation hφ_schw hnot hr0 hr1 n hrz_cb).2
      have hnorm_rz : ‖(r : ℂ) * z‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_of_nonneg hr0.le]
        nlinarith [mem_ball_zero_iff.mp hz]
      calc ‖φ^[n] ((r : ℂ) * z)‖ ≤ c ^ n * ‖(r : ℂ) * z‖ := hcb
        _ ≤ c ^ n * 1 := mul_le_mul_of_nonneg_left hnorm_rz (pow_nonneg hc_nonneg n)
        _ = c ^ n := mul_one _
        _ < ε / 2 := hn_pow
    calc ‖φ^[n] z‖ = ‖(φ^[n] z - φ^[n] ((r : ℂ) * z)) + φ^[n] ((r : ℂ) * z)‖ := by ring_nf
      _ ≤ ‖φ^[n] z - φ^[n] ((r : ℂ) * z)‖ + ‖φ^[n] ((r : ℂ) * z)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff_rad hiter_rad
      _ = ε := add_halves ε
  have hwt₁ : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖deriv (φ^[n]) z‖ ≤ 1 :=
    (seminorm_comp_monomial_one hα0.le hn_diff hn_maps hn_iso).1
  obtain ⟨hbd₂, hnorm₂⟩ := norm_mkOfHarmonicOnNhd_comp_eq hn_diff hn_maps hn_iso m₂
  let g₂ := HarmonicBlochSpace.mkOfHarmonicOnNhd α (m₂ ∘ φ^[n])
    (harmonicOnNhd_comp_analyticOnNhd m₂.harmonicOnNhd hn_diff hn_maps) hbd₂
  change ‖g₂‖ = ‖m₂‖ at hnorm₂
  have hg₂_congr : EqOn g₂ (m₂ ∘ φ^[n]) (ball (0 : ℂ) 1) := fun _ hz ↦
    HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem α (m₂ ∘ φ^[n]) _ _ hz
  have hg₂_0 : g₂ 0 = 0 := by
    rw [hg₂_congr (mem_ball_self one_pos), Function.comp_apply, iterate_zero_eq_zero hφ0 n,
      HarmonicBlochSpace.monomial_apply_of_mem hα0.le 2 (mem_ball_self one_pos)]
    norm_num
  have hg₂_sem : g₂.seminorm ≤ ‖m₂‖ / 2 := by
    refine (HarmonicBlochSpace.seminorm_le_iff g₂).mpr fun z hz ↦ ?_
    have hφz : φ^[n] z ∈ ball (0 : ℂ) 1 := hn_maps hz
    rw [harmonicBlochWeight_congr α hg₂_congr hz,
      harmonicBlochWeight_comp_of_differentiableAt α (m₂.differentiableAt_real hφz)
        (hn_diff.differentiableAt (isOpen_ball.mem_nhds hz)),
      HarmonicBlochSpace.planarWirtingerDeriv_monomial_of_mem hα0.le 2 hφz,
      HarmonicBlochSpace.planarWirtingerDerivBar_monomial_of_mem hα0.le 2 hφz]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, norm_zero, add_zero, norm_mul,
      Complex.norm_ofNat]
    have h1 := hwt₁ z hz
    have h2 := (hunif z hz).le
    calc (1 - ‖z‖ ^ 2) ^ α * ‖deriv (φ^[n]) z‖ * (2 * ‖φ^[n] z‖)
        ≤ 1 * (2 * ε) := mul_le_mul h1 (by linarith) (by positivity) zero_le_one
      _ = ‖m₂‖ / 2 := by dsimp only [ε]; ring
  have hcontr : ‖m₂‖ ≤ ‖m₂‖ / 2 := by
    calc ‖m₂‖ = ‖g₂‖ := hnorm₂.symm
      _ = ‖g₂ 0‖ + g₂.seminorm := HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm g₂
      _ = g₂.seminorm := by rw [hg₂_0, norm_zero, zero_add]
      _ ≤ ‖m₂‖ / 2 := hg₂_sem
  linarith

/-- For `1 < α`, a holomorphic self-map `φ` of the open unit disk induces an isometric composition
operator on `HarmonicBlochSpace α` if and only if `φ` is a disk rotation. -/
theorem theorem2_5_isCompositionIsometry {α : ℝ} (hα : 1 < α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsCompositionIsometry α φ ↔ IsDiscRotation φ := by
  refine ⟨fun hiso ↦ ?_, fun hrot ↦ isCompositionIsometry_of_isDiscRotation α hrot⟩
  have hα0 : 0 < α := by linarith
  have hφ0 : φ 0 = 0 := lemma2_2 hα0 hφ_diff hφ_maps hiso
  obtain ⟨hbd_φ, hsup_φ⟩ := seminorm_comp_monomial_one hα0.le hφ_diff hφ_maps hiso
  let w : ℂ → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖
  have hw_fac : ∀ z ∈ ball (0 : ℂ) 1,
      w z = (1 - ‖z‖ ^ 2) ^ (α - 1) * tauWeight 1 φ z * (1 - ‖φ z‖ ^ 2) := by
    intro z hz
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
    have hφz_pos : 0 < 1 - ‖φ z‖ ^ 2 := one_sub_norm_sq_pos (hφ_maps hz)
    have hsplit : (1 - ‖z‖ ^ 2) ^ α = (1 - ‖z‖ ^ 2) ^ (α - 1) * (1 - ‖z‖ ^ 2) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hz_pos, Real.rpow_one]
    dsimp only [w]
    rw [tauWeight_apply, Real.rpow_one, Real.rpow_one, hsplit]
    field_simp [hφz_pos.ne']
  have hw_le_rpow : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ (1 - ‖z‖ ^ 2) ^ (α - 1) := by
    intro z hz
    rw [hw_fac z hz]
    have h1 : tauWeight 1 φ z ≤ 1 := tauWeight_one_le_one hφ_diff hφ_maps hz
    have h2 : 1 - ‖φ z‖ ^ 2 ≤ 1 := one_sub_norm_sq_le_one (φ z)
    have hτ_nn : 0 ≤ tauWeight 1 φ z := tauWeight_nonneg 1 hz (hφ_maps hz)
    have hφz_nn : 0 ≤ 1 - ‖φ z‖ ^ 2 := (one_sub_norm_sq_pos (hφ_maps hz)).le
    have hrpow_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (α - 1) :=
      Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _
    calc (1 - ‖z‖ ^ 2) ^ (α - 1) * tauWeight 1 φ z * (1 - ‖φ z‖ ^ 2)
        ≤ (1 - ‖z‖ ^ 2) ^ (α - 1) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hrpow_nn) h2 hφz_nn ?_
          exact mul_nonneg hrpow_nn zero_le_one
      _ = (1 - ‖z‖ ^ 2) ^ (α - 1) := by ring
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα
  set t₀ : ℝ := min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ (α - 1)⁻¹)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
  set R : ℝ := Real.sqrt (1 - t₀)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_lt : R < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hR_sq : R ^ 2 = 1 - t₀ := Real.sq_sqrt (by linarith)
  have hR_bound : (1 - R ^ 2) ^ (α - 1) ≤ 1 / 2 := by
    rw [show 1 - R ^ 2 = t₀ by linarith [hR_sq]]
    calc t₀ ^ (α - 1) ≤ ((1 / 2 : ℝ) ^ (α - 1)⁻¹) ^ (α - 1) :=
          Real.rpow_le_rpow ht₀_pos.le (min_le_right _ _) hαm1.le
      _ = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hαm1.ne'
  have hw_outer : ∀ z ∈ ball (0 : ℂ) 1, z ∉ closedBall (0 : ℂ) R → w z ≤ 1 / 2 := by
    intro z hz hz_out
    rw [mem_closedBall_zero_iff, not_le] at hz_out
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 - R ^ 2 := by nlinarith [hR_pos, hz_out]
    have hrpow_mono : (1 - ‖z‖ ^ 2) ^ (α - 1) ≤ (1 - R ^ 2) ^ (α - 1) :=
      Real.rpow_le_rpow (one_sub_norm_sq_pos hz).le h1z_le hαm1.le
    exact (hw_le_rpow z hz).trans (hrpow_mono.trans hR_bound)
  have hcb_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR_lt
  have hw_cont : ContinuousOn w (closedBall (0 : ℂ) R) := by
    have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ_diff.analyticOnNhd isOpen_ball
    have hderiv_cont : ContinuousOn (deriv φ) (ball (0 : ℂ) 1) := hφ_an.deriv.continuousOn
    have hwt_cont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α) (ball (0 : ℂ) 1) :=
      fun z hz ↦ ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).rpow_const
        (Or.inl (one_sub_norm_sq_pos hz).ne')).continuousWithinAt
    exact (hwt_cont.mul hderiv_cont.norm).mono hcb_sub
  obtain ⟨z₀, hz₀_cb, hz₀_max⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn (nonempty_closedBall.mpr hR_pos.le) hw_cont
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := hcb_sub hz₀_cb
  have hw_z₀_eq : w z₀ = 1 := by
    refine le_antisymm (hbd_φ z₀ hz₀_ball) ?_
    by_contra hlt
    rw [not_le] at hlt
    set M : ℝ := max (w z₀) (1 / 2)
    have hM_lt : M < 1 := max_lt hlt (by norm_num)
    have hall_le : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ M := by
      intro z hz
      by_cases hz_cb : z ∈ closedBall (0 : ℂ) R
      · exact (hz₀_max hz_cb).trans (le_max_left _ _)
      · exact (hw_outer z hz hz_cb).trans (le_max_right _ _)
    have h1M := hsup_φ hφ0 M hall_le
    linarith
  by_contra hnot_rot
  have hnot_auto : ¬ IsDiscAutomorphism φ := fun hauto ↦
    hnot_rot (isDiscRotation_of_isDiscAutomorphism_of_map_zero hauto hφ0)
  have hτ_lt : tauWeight 1 φ z₀ < 1 :=
    tauWeight_one_lt_one_of_not_isDiscAutomorphism hφ_diff hφ_maps hnot_auto hz₀_ball
  have h1 : (1 - ‖z₀‖ ^ 2) ^ (α - 1) ≤ 1 :=
    Real.rpow_le_one (one_sub_norm_sq_pos hz₀_ball).le (one_sub_norm_sq_le_one z₀) hαm1.le
  have h2 : 1 - ‖φ z₀‖ ^ 2 ≤ 1 := one_sub_norm_sq_le_one (φ z₀)
  have hτ_nn : 0 ≤ tauWeight 1 φ z₀ := tauWeight_nonneg 1 hz₀_ball (hφ_maps hz₀_ball)
  have hrpow_nn : 0 ≤ (1 - ‖z₀‖ ^ 2) ^ (α - 1) :=
    Real.rpow_nonneg (one_sub_norm_sq_pos hz₀_ball).le _
  have hw_lt : w z₀ < 1 := by
    rw [hw_fac z₀ hz₀_ball]
    calc (1 - ‖z₀‖ ^ 2) ^ (α - 1) * tauWeight 1 φ z₀ * (1 - ‖φ z₀‖ ^ 2)
        ≤ (1 - ‖z₀‖ ^ 2) ^ (α - 1) * tauWeight 1 φ z₀ * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hrpow_nn hτ_nn)
      _ = (1 - ‖z₀‖ ^ 2) ^ (α - 1) * tauWeight 1 φ z₀ := mul_one _
      _ ≤ 1 * tauWeight 1 φ z₀ := mul_le_mul_of_nonneg_right h1 hτ_nn
      _ = tauWeight 1 φ z₀ := one_mul _
      _ < 1 := hτ_lt
  linarith

/-- Bounded-operator characterization for `1 < α`: `compCLMOfOneLe` is an isometry on
`HarmonicBlochSpace α` if and only if `φ` is a disk rotation. -/
theorem theorem2_5 {α : ℝ} (hα : 1 < α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    Isometry (HarmonicBlochSpace.compCLMOfOneLe hα.le hφ_diff hφ_maps) ↔ IsDiscRotation φ :=
  (isCompositionIsometry_iff_isometry_compCLMOfOneLe hα.le hφ_diff hφ_maps).symm.trans
    (theorem2_5_isCompositionIsometry hα hφ_diff hφ_maps)

/-- Combined characterization of isometric composition operators on `HarmonicBlochSpace α` for
`α > 0` and `α ≠ 1`: `C_φ` is an isometry if and only if `φ` is a disk rotation. -/
theorem theorem2_3 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsCompositionIsometry α φ ↔ IsDiscRotation φ := by
  rcases hα1.lt_or_gt with hlt | hgt
  · exact theorem2_4 hα0 hlt hφ_diff hφ_maps
  · exact theorem2_5_isCompositionIsometry hgt hφ_diff hφ_maps

end MainResults

end Papers.arxiv_2202_06553
