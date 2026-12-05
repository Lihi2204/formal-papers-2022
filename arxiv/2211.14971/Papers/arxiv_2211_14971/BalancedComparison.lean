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

public import Papers.arxiv_2211_14971.CaratheodoryBharali

/-!
# Comparison Between $S_D$ and $S_D^\Omega$ on Balanced Convex Model Domains

Main results of Section 2 (`\section{$S_D$ and $S_D^{\Omega}$}`) of Naveen Gupta and Sanjay Kumar
Pant, *A note on squeezing function and its generalizations* (`arXiv:2211.14971`):

* **Proposition 2.1**: two-sided comparison
  $S_D(a) \ge \frac{\alpha}{R} S_D^\Omega(a)$ and $S_D^\Omega(a) \ge \frac{\alpha}{R} S_D(a)$
  for $\alpha = \mathrm{dist}(0, \partial\Omega)$ and $R = \frac{1}{2}\mathrm{diam}(\Omega)$.
* **Remark 2.2**: simultaneous equality at a point with positive squeezing function forces
  $\alpha = R$ and $\Omega = \mathbb{B}^n(0, R)$ ($\Omega = \mathbb{B}^n$ when $\alpha = 1$).
* **Corollary 2.3**: comparison between $S_D^{\Omega_1}$ and
  $S_D^{\Omega_2}$ with constant $\frac{\alpha_1 \alpha_2}{R_1 R_2}$, and equivalence of
  holomorphic homogeneous regularity (`IsHHR D ↔ IsGeneralizedHHR Ω D` and
  `IsGeneralizedHHR Ω₁ D ↔ IsGeneralizedHHR Ω₂ D`).

## Main declarations

* `Papers.arxiv_2211_14971.squeezingFunction_ge_of_generalizedSqueezingFunction`,
  `Papers.arxiv_2211_14971.generalizedSqueezingFunction_ge_of_squeezingFunction`,
  `Papers.arxiv_2211_14971.prop_rel_sq_gensq`: Proposition 2.1.
* `Papers.arxiv_2211_14971.squeezingFunction_pos_of_isOpen_isBounded`,
  `Papers.arxiv_2211_14971.eq_ball_of_rel_sq_gensq_eq`,
  `Papers.arxiv_2211_14971.eq_ball_of_rel_sq_gensq_eq_of_mem`: Remark 2.2.
* `Papers.arxiv_2211_14971.cor_rel_gensq`,
  `Papers.arxiv_2211_14971.isHHR_iff_isGeneralizedHHR`,
  `Papers.arxiv_2211_14971.isGeneralizedHHR_iff_isGeneralizedHHR`: Corollary 2.3 and HHR
  invariance.

## Source correspondence

In `main.tex`, Section 2 (`\section{$S_D$ and $S_D^{\Omega}$}`,
lines 149–283):

* Proposition 2.1 (, lines 162–210): `prop_rel_sq_gensq`.
* Remark 2.2 (lines 213–217): `eq_ball_of_rel_sq_gensq_eq`.
* Corollary 2.3 (, lines 230–245): `cor_rel_gensq`.
* HHR equivalence (lines 218–219, 279–280): `isHHR_iff_isGeneralizedHHR`,
  `isGeneralizedHHR_iff_isGeneralizedHHR`.

## Formalization notes

See `Papers/arxiv_2211_14971/README.md#formalization-notes` and
`Papers/arxiv_2211_14971/Errata.lean` (`erratum_remark_ball_radius_two`): Remark 2.2 characterizes
concentric Euclidean balls $\Omega = \mathbb{B}^n(0, R)$ of arbitrary radius $R > 0$, reducing to
$\mathbb{B}^n$ only under the normalization $\alpha = 1$ (or $R = 1$).
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

section BalancedComparison

variable {n : ℕ}

private lemma balanced_zero_mem {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := by
  obtain ⟨w, hw⟩ := hne
  simpa using hbal.smul_mem (a := (0 : ℂ)) (by simp) hw

private lemma balanced_ne_univ_of_isBounded [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) : Ω ≠ univ := by
  intro h
  have hfront := frontier_nonempty_of_isOpen_isBounded (h ▸ isOpen_univ) hbdd (h ▸ mem_univ 0)
  simp [h] at hfront

private lemma balanced_radii_props [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω ∧
      0 < innerBoundaryDist Ω ∧
      innerBoundaryDist Ω ≤ halfDiam Ω ∧
      0 < halfDiam Ω ∧
      0 < innerBoundaryDist Ω / halfDiam Ω := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := balanced_zero_mem hΩ_ne hΩ_bal
  have hα_pos : 0 < innerBoundaryDist Ω := innerBoundaryDist_pos hΩ_open hΩ_bdd h0
  have hα_le_R : innerBoundaryDist Ω ≤ halfDiam Ω :=
    innerBoundaryDist_le_halfDiam hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hR_pos : 0 < halfDiam Ω := lt_of_lt_of_le hα_pos hα_le_R
  exact ⟨h0, hα_pos, hα_le_R, hR_pos, div_pos hα_pos hR_pos⟩

/-- For $n \ge 1$, any subset $D \subseteq \mathbb{C}^n$, any open, nonempty, bounded, balanced,
convex set $\Omega \subseteq \mathbb{C}^n$, and any $a \in \mathbb{C}^n$,
$S_D(a) \ge \frac{\alpha}{R} S_D^\Omega(a)$, where $\alpha = \mathrm{dist}(0, \partial\Omega)$
and $R = \frac{1}{2}\mathrm{diam}(\Omega)$. -/
theorem squeezingFunction_ge_of_generalizedSqueezingFunction [NeZero n]
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) (hΩ_conv : Convex ℝ Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / halfDiam Ω) * generalizedSqueezingFunction Ω D a ≤
      squeezingFunction D a := by
  obtain ⟨h0, hα_pos, hα_le_R, hR_pos, hratio_pos⟩ :=
    balanced_radii_props hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hratio_le_one : innerBoundaryDist Ω / halfDiam Ω ≤ 1 := (div_le_one hR_pos).mpr hα_le_R
  have hproper : Ω ≠ univ := balanced_ne_univ_of_isBounded hΩ_bdd
  rw [generalizedSqueezingFunction_def]
  have hmul : (innerBoundaryDist Ω / halfDiam Ω) *
      sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
        f a = 0 ∧ minkowskiSublevel Ω r ⊆ f '' D} ≤ squeezingFunction D a := by
    rw [← le_div_iff₀' hratio_pos]
    refine Real.sSup_le ?_ (div_nonneg (squeezingFunction_nonneg D a) hratio_pos.le)
    rintro r ⟨hr_pos, f, hf, hfa, hsub⟩
    rw [le_div_iff₀' hratio_pos]
    have hr_le_one : r ≤ 1 :=
      generalizedSqueezingFunction_le_one hΩ_open hΩ_ne hΩ_bal hproper D a |>.trans'
        (le_csSup (generalizedSqueezingFunction_set_bddAbove hΩ_open hΩ_ne hΩ_bal hproper D a)
          ⟨hr_pos, f, hf, hfa, hsub⟩)
    let g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun z ↦ ((halfDiam Ω : ℂ)⁻¹) • f z
    have hg_maps : MapsTo g D (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      dsimp [g]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        inv_mul_lt_one₀ hR_pos]
      exact mem_ball_zero_iff.mp
        (subset_ball_halfDiam_of_balanced hΩ_open hΩ_bdd hΩ_bal (hf.2.1 hz))
    have hg_inj : InjOn g D := fun x hx y hy hxy ↦ by
      dsimp [g] at hxy
      have hinv := congrArg (fun v ↦ (halfDiam Ω : ℂ) • v) hxy
      simp only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'),
        one_smul] at hinv
      exact hf.2.2 hx hy hinv
    have hg_mem : g ∈ univalentHolomorphicMaps D (ball 0 1) :=
      ⟨hf.1.const_smul ((halfDiam Ω : ℂ)⁻¹), hg_maps, hg_inj⟩
    have hga : g a = 0 := by simp [g, hfa]
    have hball_sub : ball (0 : EuclideanSpace ℂ (Fin n))
        ((innerBoundaryDist Ω / halfDiam Ω) * r) ⊆ g '' D := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      let Rw : EuclideanSpace ℂ (Fin n) := (halfDiam Ω : ℂ) • w
      have hRw_norm : ‖Rw‖ = halfDiam Ω * ‖w‖ := by
        dsimp [Rw]
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
      have hRw_lt_αr : ‖Rw‖ < innerBoundaryDist Ω * r := by
        rw [hRw_norm]
        have h1 := mul_lt_mul_of_pos_left hw hR_pos
        have heq : halfDiam Ω * ((innerBoundaryDist Ω / halfDiam Ω) * r) =
            innerBoundaryDist Ω * r := by
          field_simp [hR_pos.ne']
        linarith
      have hRw_lt_α : ‖Rw‖ < innerBoundaryDist Ω := by
        nlinarith
      have hRw_ball_α : Rw ∈ ball (0 : EuclideanSpace ℂ (Fin n)) (innerBoundaryDist Ω) :=
        mem_ball_zero_iff.mpr hRw_lt_α
      have hRw_Ω : Rw ∈ Ω := ball_innerBoundaryDist_subset hΩ_open h0 hRw_ball_α
      have hcara_le := Complex.caratheodoryDistOn_mono
        (ball_innerBoundaryDist_subset hΩ_open h0) (mem_ball_self hα_pos) hRw_ball_α
      rw [caratheodoryDistOn_zero_eq_minkowskiFunction hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv hRw_Ω,
        caratheodoryDistOn_ball_zero hα_pos hRw_ball_α] at hcara_le
      have hmink_lt : minkowskiFunction Ω Rw < r :=
        hcara_le.trans_lt ((div_lt_iff₀ hα_pos).mpr (by linarith [hRw_lt_αr]))
      obtain ⟨x, hxD, hfx⟩ := hsub hmink_lt
      refine ⟨x, hxD, ?_⟩
      change ((halfDiam Ω : ℂ)⁻¹) • f x = w
      rw [hfx]
      change ((halfDiam Ω : ℂ)⁻¹) • ((halfDiam Ω : ℂ) • w) = w
      rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_smul]
    exact squeezingFunction_ge_of_subset_image (mul_pos hratio_pos hr_pos) hg_mem hga hball_sub
  exact hmul

/-- For $n \ge 1$, any subset $D \subseteq \mathbb{C}^n$, any open, nonempty, bounded, balanced,
convex set $\Omega \subseteq \mathbb{C}^n$, and any $a \in \mathbb{C}^n$,
$S_D^\Omega(a) \ge \frac{\alpha}{R} S_D(a)$, where $\alpha = \mathrm{dist}(0, \partial\Omega)$
and $R = \frac{1}{2}\mathrm{diam}(\Omega)$. -/
theorem generalizedSqueezingFunction_ge_of_squeezingFunction [NeZero n]
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) (hΩ_conv : Convex ℝ Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a ≤
      generalizedSqueezingFunction Ω D a := by
  obtain ⟨h0, hα_pos, hα_le_R, hR_pos, hratio_pos⟩ :=
    balanced_radii_props hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hratio_le_one : innerBoundaryDist Ω / halfDiam Ω ≤ 1 := (div_le_one hR_pos).mpr hα_le_R
  have hproper : Ω ≠ univ := balanced_ne_univ_of_isBounded hΩ_bdd
  rw [squeezingFunction_def, ← le_div_iff₀' hratio_pos]
  refine Real.sSup_le ?_ (div_nonneg (generalizedSqueezingFunction_nonneg Ω D a) hratio_pos.le)
  rintro r ⟨hr_pos, f, hf, hfa, hsub⟩
  rw [le_div_iff₀' hratio_pos]
  have hr_le_one : r ≤ 1 :=
    squeezingFunction_le_one D a |>.trans'
      (le_csSup (squeezingFunction_set_bddAbove D a) ⟨hr_pos, f, hf, hfa, hsub⟩)
  let g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun z ↦ (innerBoundaryDist Ω : ℂ) • f z
  have hg_maps : MapsTo g D Ω := fun z hz ↦ by
    apply ball_innerBoundaryDist_subset hΩ_open h0
    rw [mem_ball_zero_iff]
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf.2.1 hz)
    nlinarith
  have hg_inj : InjOn g D := fun x hx y hy hxy ↦ by
    change (innerBoundaryDist Ω : ℂ) • f x = (innerBoundaryDist Ω : ℂ) • f y at hxy
    have hinv := congrArg (fun v ↦ ((innerBoundaryDist Ω : ℂ)⁻¹) • v) hxy
    simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne'),
      one_smul] at hinv
    exact hf.2.2 hx hy hinv
  have hg_mem : g ∈ univalentHolomorphicMaps D Ω :=
    ⟨hf.1.const_smul (innerBoundaryDist Ω : ℂ), hg_maps, hg_inj⟩
  have hga : g a = 0 := by simp [g, hfa]
  have hsub_Ω : minkowskiSublevel Ω ((innerBoundaryDist Ω / halfDiam Ω) * r) ⊆ g '' D := by
    intro w hw
    rw [mem_minkowskiSublevel_iff] at hw
    have hmink_lt1 : minkowskiFunction Ω w < 1 := by nlinarith
    have hw_Ω : w ∈ Ω := (mem_iff_minkowskiFunction_lt_one hΩ_open hΩ_ne hΩ_bal w).mpr hmink_lt1
    have hw_ball_R : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) (halfDiam Ω) :=
      subset_ball_halfDiam_of_balanced hΩ_open hΩ_bdd hΩ_bal hw_Ω
    have hcara_le := Complex.caratheodoryDistOn_mono
      (subset_ball_halfDiam_of_balanced hΩ_open hΩ_bdd hΩ_bal) h0 hw_Ω
    rw [caratheodoryDistOn_zero_eq_minkowskiFunction hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv hw_Ω,
      caratheodoryDistOn_ball_zero hR_pos hw_ball_R] at hcara_le
    have hnorm_lt : ‖w‖ < innerBoundaryDist Ω * r := by
      have h1 : ‖w‖ / halfDiam Ω < (innerBoundaryDist Ω / halfDiam Ω) * r := hcara_le.trans_lt hw
      rw [div_lt_iff₀ hR_pos] at h1
      have heq : (innerBoundaryDist Ω / halfDiam Ω) * r * halfDiam Ω =
          innerBoundaryDist Ω * r := by
        field_simp [hR_pos.ne']
      linarith
    have hscaled_mem : ((innerBoundaryDist Ω : ℂ)⁻¹) • w ∈
        ball (0 : EuclideanSpace ℂ (Fin n)) r := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le, inv_mul_lt_iff₀ hα_pos]
      exact hnorm_lt
    obtain ⟨x, hxD, hfx⟩ := hsub hscaled_mem
    refine ⟨x, hxD, ?_⟩
    change (innerBoundaryDist Ω : ℂ) • f x = w
    rw [hfx, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne'), one_smul]
  exact generalizedSqueezingFunction_ge_of_subset_image hΩ_open hΩ_ne hΩ_bal hproper
    (mul_pos hratio_pos hr_pos) hg_mem hga hsub_Ω

/-- Combined two-sided comparison between $S_D(a)$ and $S_D^\Omega(a)$ for $n \ge 1$, any
subset $D \subseteq \mathbb{C}^n$, any open, nonempty, bounded, balanced, convex set
$\Omega \subseteq \mathbb{C}^n$, and any $a \in \mathbb{C}^n$. -/
theorem prop_rel_sq_gensq [NeZero n] {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) (hΩ_conv : Convex ℝ Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / halfDiam Ω) * generalizedSqueezingFunction Ω D a ≤
        squeezingFunction D a ∧
      (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a ≤
        generalizedSqueezingFunction Ω D a :=
  ⟨squeezingFunction_ge_of_generalizedSqueezingFunction hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv a,
   generalizedSqueezingFunction_ge_of_squeezingFunction hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv a⟩

/-- Positivity of the classical squeezing function $S_D(a) > 0$ at any interior point $a \in D$
of a bounded open set $D \subseteq \mathbb{C}^n$ ($n \ge 1$). -/
theorem squeezingFunction_pos_of_isOpen_isBounded [NeZero n]
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ D) :
    0 < squeezingFunction D a := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hD_open a ha
  obtain ⟨M₀, hM₀⟩ := hD_bdd.subset_closedBall a
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  let f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ ((M : ℂ)⁻¹) • (z - a)
  have hf_diff : DifferentiableOn ℂ f D :=
    ((differentiable_id.sub_const a).const_smul ((M : ℂ)⁻¹)).differentiableOn
  have hf_maps : MapsTo f D (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp [f]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      inv_mul_lt_one₀ hM_pos]
    have hdist : ‖z - a‖ ≤ M₀ := by
      simpa [mem_closedBall, dist_eq_norm] using hM₀ hz
    exact hdist.trans_lt ((le_max_left M₀ 0).trans_lt (lt_add_one _))
  have hf_inj : InjOn f D := fun x _ y _ hxy ↦ by
    dsimp [f] at hxy
    have h1 := congrArg (fun v ↦ (M : ℂ) • v) hxy
    simp only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM_pos.ne'),
      one_smul] at h1
    exact sub_left_inj.mp h1
  have hf_mem : f ∈ univalentHolomorphicMaps D (ball 0 1) := ⟨hf_diff, hf_maps, hf_inj⟩
  have hsub : ball (0 : EuclideanSpace ℂ (Fin n)) (δ / M) ⊆ f '' D := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    let x : EuclideanSpace ℂ (Fin n) := a + (M : ℂ) • w
    have hx_ball : x ∈ ball a δ := by
      rw [mem_ball, dist_eq_norm, show x - a = (M : ℂ) • w by simp [x]]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
      calc M * ‖w‖ < M * (δ / M) := mul_lt_mul_of_pos_left hw hM_pos
        _ = δ := mul_div_cancel₀ δ hM_pos.ne'
    refine ⟨x, hδ hx_ball, ?_⟩
    change ((M : ℂ)⁻¹) • (a + (M : ℂ) • w - a) = w
    rw [add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hM_pos.ne'), one_smul]
  exact lt_of_lt_of_le (div_pos hδ_pos hM_pos)
    (squeezingFunction_ge_of_subset_image (div_pos hδ_pos hM_pos) hf_mem (by simp [f]) hsub)

/-- Simultaneous equality in the two-sided $S_D$ vs. $S_D^\Omega$ bounds at a point $a$ with
$S_D(a) > 0$ (for $n \ge 1$ and open, nonempty, bounded, balanced $\Omega \subseteq \mathbb{C}^n$)
implies $\alpha = R$ and $\Omega = \mathbb{B}^n(0, R)$ (in particular $\Omega = \mathbb{B}^n$ when
$\alpha = 1$). -/
theorem eq_ball_of_rel_sq_gensq_eq [NeZero n] {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) {a : EuclideanSpace ℂ (Fin n)}
    (hpos : 0 < squeezingFunction D a)
    (heq1 : squeezingFunction D a =
      (innerBoundaryDist Ω / halfDiam Ω) * generalizedSqueezingFunction Ω D a)
    (heq2 : generalizedSqueezingFunction Ω D a =
      (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a) :
    innerBoundaryDist Ω = halfDiam Ω ∧
      Ω = ball (0 : EuclideanSpace ℂ (Fin n)) (halfDiam Ω) := by
  obtain ⟨h0, hα_pos, hα_le_R, hR_pos, -⟩ :=
    balanced_radii_props hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  set q : ℝ := innerBoundaryDist Ω / halfDiam Ω
  have hq_pos : 0 < q := div_pos hα_pos hR_pos
  have hq_le1 : q ≤ 1 := (div_le_one hR_pos).mpr hα_le_R
  have hsq : squeezingFunction D a = q ^ 2 * squeezingFunction D a := by
    calc squeezingFunction D a = q * generalizedSqueezingFunction Ω D a := heq1
      _ = q * (q * squeezingFunction D a) := by rw [heq2]
      _ = q ^ 2 * squeezingFunction D a := by ring
  have hq2_eq1 : q ^ 2 = 1 := by
    have hmul : (q ^ 2 - 1) * squeezingFunction D a = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · linarith
  have hq_eq1 : q = 1 := by nlinarith
  have hα_eq_R : innerBoundaryDist Ω = halfDiam Ω := (div_eq_one_iff_eq hR_pos.ne').mp hq_eq1
  refine ⟨hα_eq_R, Subset.antisymm (subset_ball_halfDiam_of_balanced hΩ_open hΩ_bdd hΩ_bal) ?_⟩
  rw [← hα_eq_R]
  exact ball_innerBoundaryDist_subset hΩ_open h0

/-- For a bounded open set $D \subseteq \mathbb{C}^n$ ($n \ge 1$), $a \in D$, and an open,
nonempty, bounded, balanced set $\Omega \subseteq \mathbb{C}^n$, simultaneous equality in the
two-sided $S_D$ vs. $S_D^\Omega$ comparison implies $\alpha = R$ and
$\Omega = \mathbb{B}^n(0, R)$. -/
theorem eq_ball_of_rel_sq_gensq_eq_of_mem [NeZero n]
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ D)
    (heq1 : squeezingFunction D a =
      (innerBoundaryDist Ω / halfDiam Ω) * generalizedSqueezingFunction Ω D a)
    (heq2 : generalizedSqueezingFunction Ω D a =
      (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a) :
    innerBoundaryDist Ω = halfDiam Ω ∧
      Ω = ball (0 : EuclideanSpace ℂ (Fin n)) (halfDiam Ω) :=
  eq_ball_of_rel_sq_gensq_eq hΩ_open hΩ_ne hΩ_bdd hΩ_bal
    (squeezingFunction_pos_of_isOpen_isBounded hD_open hD_bdd ha) heq1 heq2

/-- For $n \ge 1$, any subset $D \subseteq \mathbb{C}^n$, two open, nonempty, bounded, balanced,
convex sets $\Omega_1, \Omega_2 \subseteq \mathbb{C}^n$, and any $a \in \mathbb{C}^n$,
1. $S_D^{\Omega_2}(a) \ge \frac{\alpha_1 \alpha_2}{R_1 R_2} S_D^{\Omega_1}(a)$,
2. $S_D^{\Omega_1}(a) \ge \frac{\alpha_1 \alpha_2}{R_1 R_2} S_D^{\Omega_2}(a)$. -/
theorem cor_rel_gensq [NeZero n] {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : Balanced ℂ Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : Balanced ℂ Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (a : EuclideanSpace ℂ (Fin n)) :
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * halfDiam Ω₂)) *
        generalizedSqueezingFunction Ω₁ D a ≤ generalizedSqueezingFunction Ω₂ D a ∧
      ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * halfDiam Ω₂)) *
        generalizedSqueezingFunction Ω₂ D a ≤ generalizedSqueezingFunction Ω₁ D a := by
  have h0_1 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₁ := balanced_zero_mem hΩ₁_ne hΩ₁_bal
  have h0_2 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₂ := balanced_zero_mem hΩ₂_ne hΩ₂_bal
  have hq1_nn : 0 ≤ innerBoundaryDist Ω₁ / halfDiam Ω₁ :=
    div_nonneg (innerBoundaryDist_pos hΩ₁_open hΩ₁_bdd h0_1).le
      (lt_of_lt_of_le (innerBoundaryDist_pos hΩ₁_open hΩ₁_bdd h0_1)
        (innerBoundaryDist_le_halfDiam hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal)).le
  have hq2_nn : 0 ≤ innerBoundaryDist Ω₂ / halfDiam Ω₂ :=
    div_nonneg (innerBoundaryDist_pos hΩ₂_open hΩ₂_bdd h0_2).le
      (lt_of_lt_of_le (innerBoundaryDist_pos hΩ₂_open hΩ₂_bdd h0_2)
        (innerBoundaryDist_le_halfDiam hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal)).le
  obtain ⟨h1_low, h1_upp⟩ := prop_rel_sq_gensq (D := D) hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv a
  obtain ⟨h2_low, h2_upp⟩ := prop_rel_sq_gensq (D := D) hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv a
  refine ⟨?_, ?_⟩
  · calc ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * halfDiam Ω₂)) *
            generalizedSqueezingFunction Ω₁ D a
        = (innerBoundaryDist Ω₂ / halfDiam Ω₂) *
            ((innerBoundaryDist Ω₁ / halfDiam Ω₁) * generalizedSqueezingFunction Ω₁ D a) := by
          ring
      _ ≤ (innerBoundaryDist Ω₂ / halfDiam Ω₂) * squeezingFunction D a :=
          mul_le_mul_of_nonneg_left h1_low hq2_nn
      _ ≤ generalizedSqueezingFunction Ω₂ D a := h2_upp
  · calc ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * halfDiam Ω₂)) *
            generalizedSqueezingFunction Ω₂ D a
        = (innerBoundaryDist Ω₁ / halfDiam Ω₁) *
            ((innerBoundaryDist Ω₂ / halfDiam Ω₂) * generalizedSqueezingFunction Ω₂ D a) := by
          ring
      _ ≤ (innerBoundaryDist Ω₁ / halfDiam Ω₁) * squeezingFunction D a :=
          mul_le_mul_of_nonneg_left h2_low hq1_nn
      _ ≤ generalizedSqueezingFunction Ω₁ D a := h1_upp

/-- Holomorphic homogeneous regularity (`IsHHR D`) is equivalent to uniform generalized squeezing
regularity (`IsGeneralizedHHR Ω D`) for any subset $D \subseteq \mathbb{C}^n$ ($n \ge 1$) and
any open, nonempty, bounded, balanced, convex set $\Omega \subseteq \mathbb{C}^n$. -/
theorem isHHR_iff_isGeneralizedHHR [NeZero n] {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : Balanced ℂ Ω) (hΩ_conv : Convex ℝ Ω) :
    IsHHR D ↔ IsGeneralizedHHR Ω D := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := balanced_zero_mem hΩ_ne hΩ_bal
  have hα_pos : 0 < innerBoundaryDist Ω := innerBoundaryDist_pos hΩ_open hΩ_bdd h0
  have hR_pos : 0 < halfDiam Ω :=
    lt_of_lt_of_le hα_pos (innerBoundaryDist_le_halfDiam hΩ_open hΩ_ne hΩ_bdd hΩ_bal)
  have hq_pos : 0 < innerBoundaryDist Ω / halfDiam Ω := div_pos hα_pos hR_pos
  refine ⟨fun ⟨c, hc, hbound⟩ ↦ ?_, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  · refine ⟨(innerBoundaryDist Ω / halfDiam Ω) * c, mul_pos hq_pos hc, fun z hz ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (hbound z hz) hq_pos.le).trans
      (generalizedSqueezingFunction_ge_of_squeezingFunction hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv z)
  · refine ⟨(innerBoundaryDist Ω / halfDiam Ω) * c, mul_pos hq_pos hc, fun z hz ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (hbound z hz) hq_pos.le).trans
      (squeezingFunction_ge_of_generalizedSqueezingFunction hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv z)

/-- Uniform generalized squeezing regularity `IsGeneralizedHHR Ω D` is independent of the choice
of open, nonempty, bounded, balanced, convex model set $\Omega \subseteq \mathbb{C}^n$
($n \ge 1$) for any subset $D \subseteq \mathbb{C}^n$. -/
theorem isGeneralizedHHR_iff_isGeneralizedHHR [NeZero n] {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : Balanced ℂ Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : Balanced ℂ Ω₂) (hΩ₂_conv : Convex ℝ Ω₂) :
    IsGeneralizedHHR Ω₁ D ↔ IsGeneralizedHHR Ω₂ D :=
  (isHHR_iff_isGeneralizedHHR hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv).symm.trans
    (isHHR_iff_isGeneralizedHHR hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv)

end BalancedComparison

end Papers.arxiv_2211_14971
