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

public import Papers.arxiv_2211_14971.BharaliEstimate

import Papers.arxiv_2211_14971.HolomorphicInverse

/-!
# Comparison Between $S_D$ and $S_{d,D}^\Omega$ on $d$-Balanced Convex Model Domains

Section 3 (`\section{$S_D$ and $S_{d,D}^{\Omega}$}`) of Naveen Gupta and Sanjay Kumar Pant,
*A note on squeezing function and its generalizations* (`arXiv:2211.14971`), proved unconditionally
under standard Lean axioms via `BharaliEstimate`.

## Main declarations

* `Papers.arxiv_2211_14971.prop_sq_dbal_one_uncond`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_one_sqrt_two`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_one_of_subset_ball`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_one_of_odd`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_two_uncond`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_two_sqrt_two`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_two_of_subset_ball`,
  `Papers.arxiv_2211_14971.prop_sq_dbal_two_of_odd`: Proposition 3.2 comparisons.
* `Papers.arxiv_2211_14971.cor_dbal_uncond`,
  `Papers.arxiv_2211_14971.cor_dbal_sqrt_two`,
  `Papers.arxiv_2211_14971.cor_dbal_of_subset_ball`,
  `Papers.arxiv_2211_14971.cor_dbal_of_odd`,
  `Papers.arxiv_2211_14971.isHHR_iff_isDBalancedHHR`,
  `Papers.arxiv_2211_14971.isDBalancedHHR_iff_isDBalancedHHR`: Corollary 3.3 and HHR
  invariance.
* `Papers.arxiv_2211_14971.thm_analogue`: Theorem 3.4 (exact constant `1`, corrected weight
  indices $S_{d',\Omega_1}^{\Omega_2}(0)$ and $S_{d,\Omega_2}^{\Omega_1}(0)$, unconditional
  without homogeneity).

## Formalization notes

See `Papers/arxiv_2211_14971/README.md#formalization-notes` (`ErrataSec3.lean`, `Errata.lean`):
literal $\alpha / P$ and $\alpha / R$ bounds in Prop. 3.2 and Cor. 3.3 fail without
$\Omega \subseteq \mathbb{B}^n(0, R)$ (or $P$), and are repaired unconditionally via
$\sqrt{2(1 - 1/(L+1))}\, R$ and $\sqrt{2}\, R$ (recovered under explicit ball inclusions or odd
weights). The proof of Prop. 3.2(1) bypasses the weighted-dilation claim (`main.tex` lines
317–334) via linear scaling $g(z) = R_0^{-1} f(z)$, and Thm. 3.4 uses corrected weight indices
(`main.tex` lines 399–400, 425).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2211_14971

section DBalancedComparison

variable {n : ℕ}

private lemma dBalanced_ne_univ_of_isBounded [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) : Ω ≠ univ := by
  intro h
  have hfront := frontier_nonempty_of_isOpen_isBounded (h ▸ isOpen_univ) hbdd (h ▸ mem_univ 0)
  simp [h] at hfront

private lemma innerBoundaryDist_le_halfDiam_of_isOpen [NeZero n]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) :
    innerBoundaryDist Ω ≤ halfDiam Ω := by
  have hα : 0 < innerBoundaryDist Ω := innerBoundaryDist_pos hopen hbdd h0
  refine le_of_forall_pos_lt_add fun ε _ ↦ ?_
  let r : ℝ := max (innerBoundaryDist Ω / 2) (innerBoundaryDist Ω - ε / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hα) (le_max_left _ _)
  have hr_lt : r < innerBoundaryDist Ω := max_lt (half_lt_self hα) (by linarith)
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hw : (r : ℂ) • e₀ ∈ Ω := ball_innerBoundaryDist_subset hopen h0 <| by
    rwa [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      he₀, mul_one]
  have hnw : ((-r : ℝ) : ℂ) • e₀ ∈ Ω := ball_innerBoundaryDist_subset hopen h0 <| by
    rwa [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hr_pos.le, he₀, mul_one]
  have hdiam := Metric.dist_le_diam_of_mem hbdd hw hnw
  have hsub : (r : ℂ) • e₀ - ((-r : ℝ) : ℂ) • e₀ = ((2 * r : ℝ) : ℂ) • e₀ := by
    rw [← sub_smul]; congr 1; push_cast; ring
  rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    he₀, mul_one] at hdiam
  rw [halfDiam_def]
  linarith [le_max_right (innerBoundaryDist Ω / 2) (innerBoundaryDist Ω - ε / 2)]

private lemma dBalanced_radii_props [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω ∧ 0 < innerBoundaryDist Ω ∧
      innerBoundaryDist Ω ≤ halfDiam Ω ∧ 0 < halfDiam Ω := by
  have h0 := zero_mem_of_isDBalanced hd hne hbal
  have hα := innerBoundaryDist_pos hopen hbdd h0
  have hle := innerBoundaryDist_le_halfDiam_of_isOpen hopen hbdd h0
  exact ⟨h0, hα, hle, lt_of_lt_of_le hα hle⟩

private lemma one_le_sqrt_two_mul_one_sub_inv {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ Real.sqrt (2 * (1 - 1 / ((L : ℝ) + 1))) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have hinv : 1 / ((L : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (2 * (1 - 1 / ((L : ℝ) + 1))) := Real.sqrt_le_sqrt (by linarith)

private lemma mul_sSup_pow_le {A : Set ℝ} {C B : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (hC : 0 < C) (hB : 0 ≤ B) (hS_nn : 0 ≤ sSup A)
    (hstep : ∀ r ∈ A, 0 < r ∧ C * r ^ L ≤ B) :
    C * (sSup A) ^ L ≤ B := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsup_le : sSup A ≤ (B / C) ^ ((L : ℝ)⁻¹) := by
    refine Real.sSup_le (fun r hr ↦ ?_) (Real.rpow_nonneg (div_nonneg hB hC.le) _)
    obtain ⟨hr_pos, h1⟩ := hstep r hr
    rw [← le_div_iff₀' hC] at h1
    have h2 := Real.rpow_le_rpow (pow_nonneg hr_pos.le L) h1
      (by positivity : (0 : ℝ) ≤ (L : ℝ)⁻¹)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hL0, Real.rpow_one] at h2
  have h1 := Real.rpow_le_rpow hS_nn hsup_le (Nat.cast_nonneg L)
  rw [← Real.rpow_mul (div_nonneg hB hC.le), inv_mul_cancel₀ hL0, Real.rpow_one,
    Real.rpow_natCast] at h1
  rwa [le_div_iff₀' hC] at h1

private lemma prop_sq_dbal_one_core [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_conv : Convex ℝ Ω)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hΩ_ball : Ω ⊆ ball 0 R₀)
    (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / R₀) *
        (dBalancedSqueezingFunction d Ω D a) ^ (Finset.univ.sup d) ≤
      squeezingFunction D a := by
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  obtain ⟨h0, hα_pos, -, -⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hproper : Ω ≠ univ := dBalanced_ne_univ_of_isBounded hΩ_bdd
  have hS_nn := dBalancedSqueezingFunction_nonneg d Ω D a
  have hS_le1 := dBalancedSqueezingFunction_le_one hd hΩ_open hΩ_ne hΩ_bal hproper D a
  rw [dBalancedSqueezingFunction_def] at hS_nn ⊢
  refine mul_sSup_pow_le hL_pos (div_pos hα_pos hR₀_pos) (squeezingFunction_nonneg D a) hS_nn ?_
  rintro r ⟨hr_pos, f, hf, hfa, hsub⟩
  refine ⟨hr_pos, ?_⟩
  have hr_le1 : r ≤ 1 := hS_le1.trans' (le_csSup (dBalancedSqueezingFunction_set_bddAbove
    hd hΩ_open hΩ_ne hΩ_bal hproper D a) ⟨hr_pos, f, hf, hfa, hsub⟩)
  let g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ ((R₀ : ℂ)⁻¹) • f z
  have hg_maps : MapsTo g D (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; dsimp [g]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le,
      inv_mul_lt_one₀ hR₀_pos]
    exact mem_ball_zero_iff.mp (hΩ_ball (hf.2.1 hz))
  have hg_inj : InjOn g D := fun x hx y hy hxy ↦ by
    have hinv := congrArg (fun v ↦ (R₀ : ℂ) • v) hxy
    simp only [g, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'),
      one_smul] at hinv
    exact hf.2.2 hx hy hinv
  have hg_mem : g ∈ univalentHolomorphicMaps D (ball 0 1) :=
    ⟨hf.1.const_smul ((R₀ : ℂ)⁻¹), hg_maps, hg_inj⟩
  have hball_sub : ball (0 : EuclideanSpace ℂ (Fin n))
      ((innerBoundaryDist Ω / R₀) * r ^ L) ⊆ g '' D := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    let u : EuclideanSpace ℂ (Fin n) := (R₀ : ℂ) • w
    have hu_norm : ‖u‖ = R₀ * ‖w‖ := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg hR₀_pos.le]
    have hu_lt : ‖u‖ < innerBoundaryDist Ω * r ^ L := by
      rw [hu_norm]
      have h1 := mul_lt_mul_of_pos_left hw hR₀_pos
      have heq : R₀ * ((innerBoundaryDist Ω / R₀) * r ^ L) = innerBoundaryDist Ω * r ^ L := by
        field_simp [hR₀_pos.ne']
      linarith
    have hu_lt_α : ‖u‖ < innerBoundaryDist Ω := by
      have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1 : r ^ L ≤ 1) hα_pos.le
      linarith
    have hbhar := dMinkowskiFunction_pow_le_norm_div_innerBoundaryDist
      hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv (mem_ball_zero_iff.mpr hu_lt_α)
    obtain ⟨x, hxD, hfx⟩ := hsub (lt_of_pow_lt_pow_left₀ L hr_pos.le
      (hbhar.trans_lt ((div_lt_iff₀ hα_pos).mpr (by linarith))))
    refine ⟨x, hxD, ?_⟩
    change ((R₀ : ℂ)⁻¹) • f x = w
    rw [hfx]
    change ((R₀ : ℂ)⁻¹) • ((R₀ : ℂ) • w) = w
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'), one_smul]
  exact squeezingFunction_ge_of_subset_image (by positivity) hg_mem (by simp [g, hfa]) hball_sub

/-- Sharp-circumradius lower bound on $S_D(a)$ in terms of $S_{d,D}^\Omega(a)^L$ ($n \ge 1$,
$d_i \ge 1$, open nonempty bounded convex $d$-balanced $\Omega \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$):
$S_D(a) \ge \frac{\alpha}{\sqrt{2(1 - 1/(L+1))}\, R}\, S_{d,D}^\Omega(a)^L$. -/
theorem prop_sq_dbal_one_uncond [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_conv : Convex ℝ Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω /
        (Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1))) * halfDiam Ω)) *
        (dBalancedSqueezingFunction d Ω D a) ^ (Finset.univ.sup d) ≤
      squeezingFunction D a := by
  have hL_pos : 1 ≤ Finset.univ.sup d :=
    le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  obtain ⟨-, -, -, hR_pos⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  exact prop_sq_dbal_one_core hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv
    (mul_pos (lt_of_lt_of_le zero_lt_one (one_le_sqrt_two_mul_one_sub_inv hL_pos)) hR_pos)
    (subset_ball_sqrt_one_sub_inv_mul_halfDiam hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal) a

/-- Universal $\sqrt{2}\, R$ lower bound on $S_D(a)$ in terms of $S_{d,D}^\Omega(a)^L$ ($n \ge 1$,
$d_i \ge 1$, open nonempty bounded convex $d$-balanced $\Omega \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$):
$S_D(a) \ge \frac{\alpha}{\sqrt{2}\, R}\, S_{d,D}^\Omega(a)^L$. -/
theorem prop_sq_dbal_one_sqrt_two [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_conv : Convex ℝ Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / (Real.sqrt 2 * halfDiam Ω)) *
        (dBalancedSqueezingFunction d Ω D a) ^ (Finset.univ.sup d) ≤
      squeezingFunction D a := by
  obtain ⟨-, -, -, hR_pos⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  exact prop_sq_dbal_one_core hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hR_pos)
    (subset_ball_sqrt_two_mul_halfDiam hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal) a

/-- Under the explicit ball inclusion $\Omega \subseteq \mathbb{B}^n(0, R + 1)$ ($n \ge 1$,
$d_i \ge 1$, open nonempty bounded convex $d$-balanced $\Omega \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$),
$S_D(a) \ge \frac{\alpha}{R + 1}\, S_{d,D}^\Omega(a)^L$. -/
theorem prop_sq_dbal_one_of_subset_ball [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_ball : Ω ⊆ ball 0 (halfDiam Ω + 1)) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / (halfDiam Ω + 1)) *
        (dBalancedSqueezingFunction d Ω D a) ^ (Finset.univ.sup d) ≤
      squeezingFunction D a := by
  obtain ⟨-, -, -, hR_pos⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  exact prop_sq_dbal_one_core hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv (by linarith) hΩ_ball a

/-- When every weight $d_i$ is odd ($n \ge 1$, open nonempty bounded convex $d$-balanced
$\Omega \subseteq \mathbb{C}^n$, arbitrary $D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$),
$S_D(a) \ge \frac{\alpha}{R}\, S_{d,D}^\Omega(a)^L$ (and hence also with $R + 1$). -/
theorem prop_sq_dbal_one_of_odd [NeZero n] {d : Fin n → ℕ} (hd_odd : ∀ i, Odd (d i))
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_conv : Convex ℝ Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / halfDiam Ω) *
        (dBalancedSqueezingFunction d Ω D a) ^ (Finset.univ.sup d) ≤
      squeezingFunction D a := by
  obtain ⟨-, -, -, hR_pos⟩ :=
    dBalanced_radii_props (fun i ↦ (hd_odd i).pos) hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  exact prop_sq_dbal_one_core (fun i ↦ (hd_odd i).pos) hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv
    hR_pos (subset_ball_halfDiam_of_odd hd_odd hΩ_open hΩ_bdd hΩ_bal) a

private lemma prop_sq_dbal_two_core [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω)
    {R₀ : ℝ} (hα_le_R₀ : innerBoundaryDist Ω ≤ R₀) (hΩ_ball : Ω ⊆ ball 0 R₀)
    (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / R₀) * squeezingFunction D a ≤
      dBalancedSqueezingFunction d Ω D a := by
  obtain ⟨h0, hα_pos, -, -⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hα_pos hα_le_R₀
  have hratio_pos : 0 < innerBoundaryDist Ω / R₀ := div_pos hα_pos hR₀_pos
  have hratio_le1 : innerBoundaryDist Ω / R₀ ≤ 1 := (div_le_one hR₀_pos).mpr hα_le_R₀
  have hproper : Ω ≠ univ := dBalanced_ne_univ_of_isBounded hΩ_bdd
  rw [squeezingFunction_def, ← le_div_iff₀' hratio_pos]
  refine Real.sSup_le ?_ (div_nonneg (dBalancedSqueezingFunction_nonneg d Ω D a) hratio_pos.le)
  rintro r ⟨hr_pos, f, hf, hfa, hsub⟩
  rw [le_div_iff₀' hratio_pos]
  have hr_le1 : r ≤ 1 := squeezingFunction_le_one D a |>.trans'
    (le_csSup (squeezingFunction_set_bddAbove D a) ⟨hr_pos, f, hf, hfa, hsub⟩)
  let g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun z ↦ (innerBoundaryDist Ω : ℂ) • f z
  have hg_maps : MapsTo g D Ω := fun z hz ↦ by
    refine ball_innerBoundaryDist_subset hΩ_open h0 (mem_ball_zero_iff.mpr ?_)
    dsimp [g]; rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf.2.1 hz)
    nlinarith
  have hg_inj : InjOn g D := fun x hx y hy hxy ↦ by
    have hinv := congrArg (fun v ↦ ((innerBoundaryDist Ω : ℂ)⁻¹) • v) hxy
    simp only [g, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne'),
      one_smul] at hinv
    exact hf.2.2 hx hy hinv
  have hg_mem : g ∈ univalentHolomorphicMaps D Ω :=
    ⟨hf.1.const_smul (innerBoundaryDist Ω : ℂ), hg_maps, hg_inj⟩
  have hsub_Ω : dMinkowskiSublevel d Ω ((innerBoundaryDist Ω / R₀) * r) ⊆ g '' D := by
    intro w hw
    rw [mem_dMinkowskiSublevel_iff] at hw
    have hw_Ω : w ∈ Ω := (mem_iff_dMinkowskiFunction_lt_one hd hΩ_open hΩ_ne hΩ_bal w).mpr
      (by nlinarith)
    have hcara_le := Complex.caratheodoryDistOn_mono hΩ_ball h0 hw_Ω
    rw [caratheodoryDistOn_ball_zero hR₀_pos (hΩ_ball hw_Ω)] at hcara_le
    have hcara_upp := caratheodoryDistOn_zero_le_dMinkowskiFunction hd hΩ_open hΩ_ne hΩ_bal hw_Ω
    have hnorm_lt : ‖w‖ < innerBoundaryDist Ω * r := by
      have h1 : ‖w‖ / R₀ < (innerBoundaryDist Ω / R₀) * r := (hcara_le.trans hcara_upp).trans_lt hw
      rw [div_lt_iff₀ hR₀_pos] at h1
      have heq : (innerBoundaryDist Ω / R₀) * r * R₀ = innerBoundaryDist Ω * r := by
        field_simp [hR₀_pos.ne']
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
  exact dBalancedSqueezingFunction_ge_of_subset_image hd hΩ_open hΩ_ne hΩ_bal hproper
    (mul_pos hratio_pos hr_pos) hg_mem (by simp [g, hfa]) hsub_Ω

/-- Sharp-circumradius lower bound on $S_{d,D}^\Omega(a)$ in terms of $S_D(a)$ ($n \ge 1$,
$d_i \ge 1$, open nonempty bounded $d$-balanced $\Omega \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$):
$S_{d,D}^\Omega(a) \ge \frac{\alpha}{\sqrt{2(1 - 1/(L+1))}\, R}\, S_D(a)$. -/
theorem prop_sq_dbal_two_uncond [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω /
        (Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1))) * halfDiam Ω)) *
        squeezingFunction D a ≤
      dBalancedSqueezingFunction d Ω D a := by
  have hL_pos : 1 ≤ Finset.univ.sup d :=
    le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  obtain ⟨-, -, hα_le_R, hR_pos⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  exact prop_sq_dbal_two_core hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
    (hα_le_R.trans (le_mul_of_one_le_left hR_pos.le (one_le_sqrt_two_mul_one_sub_inv hL_pos)))
    (subset_ball_sqrt_one_sub_inv_mul_halfDiam hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal) a

/-- Universal $\sqrt{2}\, R$ lower bound on $S_{d,D}^\Omega(a)$ in terms of $S_D(a)$ ($n \ge 1$,
$d_i \ge 1$, open nonempty bounded $d$-balanced $\Omega \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$):
$S_{d,D}^\Omega(a) \ge \frac{\alpha}{\sqrt{2}\, R}\, S_D(a)$. -/
theorem prop_sq_dbal_two_sqrt_two [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / (Real.sqrt 2 * halfDiam Ω)) * squeezingFunction D a ≤
      dBalancedSqueezingFunction d Ω D a := by
  obtain ⟨-, -, hα_le_R, hR_pos⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  exact prop_sq_dbal_two_core hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
    (hα_le_R.trans (le_mul_of_one_le_left hR_pos.le hsqrt2_ge))
    (subset_ball_sqrt_two_mul_halfDiam hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal) a

/-- Under the explicit ball inclusion $\Omega \subseteq \mathbb{B}^n(0, R)$ ($n \ge 1$,
$d_i \ge 1$, open nonempty bounded $d$-balanced $\Omega \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$),
$S_{d,D}^\Omega(a) \ge \frac{\alpha}{R}\, S_D(a)$. -/
theorem prop_sq_dbal_two_of_subset_ball [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_ball : Ω ⊆ ball 0 (halfDiam Ω))
    (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a ≤
      dBalancedSqueezingFunction d Ω D a := by
  obtain ⟨-, -, hα_le_R, -⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  exact prop_sq_dbal_two_core hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal hα_le_R hΩ_ball a

/-- When every weight $d_i$ is odd ($n \ge 1$, open nonempty bounded $d$-balanced
$\Omega \subseteq \mathbb{C}^n$, arbitrary $D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$),
$S_{d,D}^\Omega(a) \ge \frac{\alpha}{R}\, S_D(a)$. -/
theorem prop_sq_dbal_two_of_odd [NeZero n] {d : Fin n → ℕ} (hd_odd : ∀ i, Odd (d i))
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (a : EuclideanSpace ℂ (Fin n)) :
    (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a ≤
      dBalancedSqueezingFunction d Ω D a :=
  prop_sq_dbal_two_of_subset_ball (fun i ↦ (hd_odd i).pos) hΩ_open hΩ_ne hΩ_bdd hΩ_bal
    (subset_ball_halfDiam_of_odd hd_odd hΩ_open hΩ_bdd hΩ_bal) a

private lemma cor_dbal_of_bounds {α₁ α₂ P₁ R₁ P₂ R₂ S₁ S₂ S_D : ℝ} {L₁ L₂ : ℕ}
    (hA1 : 0 ≤ α₂ / R₂) (hA2 : 0 ≤ α₁ / R₁)
    (h1a : (α₁ / P₁) * S₁ ^ L₁ ≤ S_D) (h1b : (α₂ / R₂) * S_D ≤ S₂)
    (h2a : (α₂ / P₂) * S₂ ^ L₂ ≤ S_D) (h2b : (α₁ / R₁) * S_D ≤ S₁) :
    ((α₁ * α₂) / (P₁ * R₂)) * S₁ ^ L₁ ≤ S₂ ∧ ((α₁ * α₂) / (R₁ * P₂)) * S₂ ^ L₂ ≤ S₁ := by
  refine ⟨?_, ?_⟩
  · calc ((α₁ * α₂) / (P₁ * R₂)) * S₁ ^ L₁
        = (α₂ / R₂) * ((α₁ / P₁) * S₁ ^ L₁) := by ring
      _ ≤ (α₂ / R₂) * S_D := mul_le_mul_of_nonneg_left h1a hA1
      _ ≤ S₂ := h1b
  · calc ((α₁ * α₂) / (R₁ * P₂)) * S₂ ^ L₂
        = (α₁ / R₁) * ((α₂ / P₂) * S₂ ^ L₂) := by ring
      _ ≤ (α₁ / R₁) * S_D := mul_le_mul_of_nonneg_left h2a hA2
      _ ≤ S₁ := h2b

/-- Sharp-circumradius two-sided comparison between $S_{d,D}^{\Omega_1}$ and
$S_{d',D}^{\Omega_2}$ ($n \ge 1$, $d_i, d'_i \ge 1$, open nonempty bounded convex $d$- and
$d'$-balanced sets $\Omega_1, \Omega_2 \subseteq \mathbb{C}^n$, arbitrary $D \subseteq \mathbb{C}^n$
and $a \in \mathbb{C}^n$) with $C_1 = \sqrt{2(1 - 1/(L+1))}$ and $C_2 = \sqrt{2(1 - 1/(L'+1))}$. -/
theorem cor_dbal_uncond [NeZero n] {d d' : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) (hd' : ∀ i, 1 ≤ d' i)
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (a : EuclideanSpace ℂ (Fin n)) :
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) /
        ((Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1))) * halfDiam Ω₁) *
          (Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d' : ℕ) : ℝ) + 1))) * halfDiam Ω₂))) *
        (dBalancedSqueezingFunction d Ω₁ D a) ^ (Finset.univ.sup d) ≤
      dBalancedSqueezingFunction d' Ω₂ D a ∧
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) /
        ((Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1))) * halfDiam Ω₁) *
          (Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d' : ℕ) : ℝ) + 1))) * halfDiam Ω₂))) *
        (dBalancedSqueezingFunction d' Ω₂ D a) ^ (Finset.univ.sup d') ≤
      dBalancedSqueezingFunction d Ω₁ D a := by
  obtain ⟨-, hα₁, -, hR₁⟩ := dBalanced_radii_props hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal
  obtain ⟨-, hα₂, -, hR₂⟩ := dBalanced_radii_props hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal
  exact cor_dbal_of_bounds
    (div_nonneg hα₂.le (mul_nonneg (Real.sqrt_nonneg _) hR₂.le))
    (div_nonneg hα₁.le (mul_nonneg (Real.sqrt_nonneg _) hR₁.le))
    (prop_sq_dbal_one_uncond hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv a)
    (prop_sq_dbal_two_uncond hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal a)
    (prop_sq_dbal_one_uncond hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv a)
    (prop_sq_dbal_two_uncond hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal a)

/-- Universal $\sqrt{2}$ two-sided comparison between $S_{d,D}^{\Omega_1}$ and
$S_{d',D}^{\Omega_2}$ ($n \ge 1$, $d_i, d'_i \ge 1$, open nonempty bounded convex $d$- and
$d'$-balanced sets $\Omega_1, \Omega_2 \subseteq \mathbb{C}^n$, arbitrary $D \subseteq \mathbb{C}^n$
and $a \in \mathbb{C}^n$) with factor $\frac{\alpha_1 \alpha_2}{2 R_1 R_2}$. -/
theorem cor_dbal_sqrt_two [NeZero n] {d d' : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hd' : ∀ i, 1 ≤ d' i)
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (a : EuclideanSpace ℂ (Fin n)) :
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (2 * halfDiam Ω₁ * halfDiam Ω₂)) *
        (dBalancedSqueezingFunction d Ω₁ D a) ^ (Finset.univ.sup d) ≤
      dBalancedSqueezingFunction d' Ω₂ D a ∧
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (2 * halfDiam Ω₁ * halfDiam Ω₂)) *
        (dBalancedSqueezingFunction d' Ω₂ D a) ^ (Finset.univ.sup d') ≤
      dBalancedSqueezingFunction d Ω₁ D a := by
  obtain ⟨-, hα₁, -, hR₁⟩ := dBalanced_radii_props hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal
  obtain ⟨-, hα₂, -, hR₂⟩ := dBalanced_radii_props hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal
  have hden : (Real.sqrt 2 * halfDiam Ω₁) * (Real.sqrt 2 * halfDiam Ω₂) =
      2 * halfDiam Ω₁ * halfDiam Ω₂ := by
    calc (Real.sqrt 2 * halfDiam Ω₁) * (Real.sqrt 2 * halfDiam Ω₂)
        = (Real.sqrt 2 * Real.sqrt 2) * halfDiam Ω₁ * halfDiam Ω₂ := by ring
      _ = 2 * halfDiam Ω₁ * halfDiam Ω₂ := by rw [Real.mul_self_sqrt (by norm_num)]
  rw [← hden]
  exact cor_dbal_of_bounds
    (div_nonneg hα₂.le (mul_nonneg (Real.sqrt_nonneg _) hR₂.le))
    (div_nonneg hα₁.le (mul_nonneg (Real.sqrt_nonneg _) hR₁.le))
    (prop_sq_dbal_one_sqrt_two hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv a)
    (prop_sq_dbal_two_sqrt_two hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal a)
    (prop_sq_dbal_one_sqrt_two hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv a)
    (prop_sq_dbal_two_sqrt_two hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal a)

/-- Two-sided comparison between $S_{d,D}^{\Omega_1}$ and $S_{d',D}^{\Omega_2}$ under the
explicit ball inclusions $\Omega_i \subseteq \mathbb{B}^n(0, R_i)$ and
$\Omega_i \subseteq \mathbb{B}^n(0, R_i + 1)$ ($n \ge 1$, $d_i, d'_i \ge 1$, open nonempty bounded
convex $d$- and $d'$-balanced $\Omega_1, \Omega_2 \subseteq \mathbb{C}^n$, arbitrary
$D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$). -/
theorem cor_dbal_of_subset_ball [NeZero n] {d d' : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hd' : ∀ i, 1 ≤ d' i)
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₁_ball_R : Ω₁ ⊆ ball 0 (halfDiam Ω₁)) (hΩ₁_ball_P : Ω₁ ⊆ ball 0 (halfDiam Ω₁ + 1))
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (hΩ₂_ball_R : Ω₂ ⊆ ball 0 (halfDiam Ω₂)) (hΩ₂_ball_P : Ω₂ ⊆ ball 0 (halfDiam Ω₂ + 1))
    (a : EuclideanSpace ℂ (Fin n)) :
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / ((halfDiam Ω₁ + 1) * halfDiam Ω₂)) *
        (dBalancedSqueezingFunction d Ω₁ D a) ^ (Finset.univ.sup d) ≤
      dBalancedSqueezingFunction d' Ω₂ D a ∧
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * (halfDiam Ω₂ + 1))) *
        (dBalancedSqueezingFunction d' Ω₂ D a) ^ (Finset.univ.sup d') ≤
      dBalancedSqueezingFunction d Ω₁ D a := by
  obtain ⟨-, hα₁, -, hR₁⟩ := dBalanced_radii_props hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal
  obtain ⟨-, hα₂, -, hR₂⟩ := dBalanced_radii_props hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal
  exact cor_dbal_of_bounds (div_nonneg hα₂.le hR₂.le) (div_nonneg hα₁.le hR₁.le)
    (prop_sq_dbal_one_of_subset_ball hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv hΩ₁_ball_P a)
    (prop_sq_dbal_two_of_subset_ball hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_ball_R a)
    (prop_sq_dbal_one_of_subset_ball hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv hΩ₂_ball_P a)
    (prop_sq_dbal_two_of_subset_ball hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_ball_R a)

/-- Two-sided comparison between $S_{d,D}^{\Omega_1}$ and $S_{d',D}^{\Omega_2}$ with constant
$\frac{\alpha_1 \alpha_2}{R_1 R_2}$ when all weights $d_i, d'_i$ are odd ($n \ge 1$, open
nonempty bounded convex $d$- and $d'$-balanced $\Omega_1, \Omega_2 \subseteq \mathbb{C}^n$,
arbitrary $D \subseteq \mathbb{C}^n$ and $a \in \mathbb{C}^n$). -/
theorem cor_dbal_of_odd [NeZero n] {d d' : Fin n → ℕ}
    (hd_odd : ∀ i, Odd (d i)) (hd'_odd : ∀ i, Odd (d' i))
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (a : EuclideanSpace ℂ (Fin n)) :
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * halfDiam Ω₂)) *
        (dBalancedSqueezingFunction d Ω₁ D a) ^ (Finset.univ.sup d) ≤
      dBalancedSqueezingFunction d' Ω₂ D a ∧
    ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) / (halfDiam Ω₁ * halfDiam Ω₂)) *
        (dBalancedSqueezingFunction d' Ω₂ D a) ^ (Finset.univ.sup d') ≤
      dBalancedSqueezingFunction d Ω₁ D a := by
  obtain ⟨-, hα₁, -, hR₁⟩ :=
    dBalanced_radii_props (fun i ↦ (hd_odd i).pos) hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal
  obtain ⟨-, hα₂, -, hR₂⟩ :=
    dBalanced_radii_props (fun i ↦ (hd'_odd i).pos) hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal
  exact cor_dbal_of_bounds (div_nonneg hα₂.le hR₂.le) (div_nonneg hα₁.le hR₁.le)
    (prop_sq_dbal_one_of_odd hd_odd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv a)
    (prop_sq_dbal_two_of_odd hd'_odd hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal a)
    (prop_sq_dbal_one_of_odd hd'_odd hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv a)
    (prop_sq_dbal_two_of_odd hd_odd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal a)

/-- Holomorphic homogeneous regularity (`IsHHR D`) is equivalent to uniform $d$-balanced
squeezing regularity (`IsDBalancedHHR d Ω D`) for any subset $D \subseteq \mathbb{C}^n$ ($n \ge 1$)
and any open, nonempty, bounded, $d$-balanced, convex set $\Omega \subseteq \mathbb{C}^n$
($d_i \ge 1$). -/
theorem isHHR_iff_isDBalancedHHR [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bal : IsDBalanced d Ω) (hΩ_conv : Convex ℝ Ω) :
    IsHHR D ↔ IsDBalancedHHR d Ω D := by
  let L : ℕ := Finset.univ.sup d
  obtain ⟨-, hα_pos, -, hR_pos⟩ := dBalanced_radii_props hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal
  have hq_pos : 0 < innerBoundaryDist Ω / (Real.sqrt 2 * halfDiam Ω) := by positivity
  refine ⟨fun ⟨c, hc, hbound⟩ ↦ ?_, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  · refine ⟨(innerBoundaryDist Ω / (Real.sqrt 2 * halfDiam Ω)) * c, mul_pos hq_pos hc,
        fun z hz ↦ (mul_le_mul_of_nonneg_left (hbound z hz) hq_pos.le).trans
          (prop_sq_dbal_two_sqrt_two hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal z)⟩
  · refine ⟨(innerBoundaryDist Ω / (Real.sqrt 2 * halfDiam Ω)) * c ^ L,
        mul_pos hq_pos (pow_pos hc L), fun z hz ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (hbound z hz) L) hq_pos.le).trans
      (prop_sq_dbal_one_sqrt_two hd hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv z)

/-- Uniform $d$-balanced squeezing regularity `IsDBalancedHHR d Ω D` is independent of the choice
of open, nonempty, bounded, $d$-balanced, convex model set $\Omega \subseteq \mathbb{C}^n$ and
weight tuple $d$ ($n \ge 1$, $d_i, d'_i \ge 1$) for any subset $D \subseteq \mathbb{C}^n$. -/
theorem isDBalancedHHR_iff_isDBalancedHHR [NeZero n] {d d' : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hd' : ∀ i, 1 ≤ d' i)
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂) (hΩ₂_conv : Convex ℝ Ω₂) :
    IsDBalancedHHR d Ω₁ D ↔ IsDBalancedHHR d' Ω₂ D :=
  (isHHR_iff_isDBalancedHHR hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv).symm.trans
    (isHHR_iff_isDBalancedHHR hd' hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv)

/-! ### Intrinsic Comparison Between $S_{d,D}^{\Omega_1}$ and $S_{d',D}^{\Omega_2}$ -/

private lemma lempertDistOn_le_of_isBiholomorphicOn
    {U V : Set (EuclideanSpace ℂ (Fin n))}
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hg : Complex.IsBiholomorphicOn g U V) {x y : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ U) (hy : y ∈ U) :
    Complex.lempertDistOn U x y ≤ Complex.lempertDistOn V (g x) (g y) := by
  rw [Complex.isBiholomorphicOn_def] at hg
  obtain ⟨hg_diff, hbij, ginv, hginv_diff, hleft, -⟩ := hg
  have hginv_maps : MapsTo ginv V U := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := hbij.surjOn hw; simpa only [hleft hu] using hu
  rw [Complex.lempertDistOn_def, Complex.lempertDistOn_def]
  by_cases hne : {d : ℝ | ∃ (φ : ℂ → EuclideanSpace ℂ (Fin n)) (r : ℝ),
      Complex.IsHolomorphicDisc V φ ∧ r ∈ Ico (0 : ℝ) 1 ∧
      φ 0 = g x ∧ φ (r : ℂ) = g y ∧ d = Real.artanh r}.Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨φ, r, hφ, hr, hφ0, hφr, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨_, ρ, _, ⟨hρ0, _⟩, _, _, rfl⟩; exact Real.artanh_nonneg hρ0⟩
      ⟨ginv ∘ φ, r, hφ.comp_map hginv_diff hginv_maps, hr,
        by simp [hφ0, hleft hx], by simp [hφr, hleft hy], rfl⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    have hU_empty : {d : ℝ | ∃ (φ : ℂ → EuclideanSpace ℂ (Fin n)) (r : ℝ),
        Complex.IsHolomorphicDisc U φ ∧ r ∈ Ico (0 : ℝ) 1 ∧
        φ 0 = x ∧ φ (r : ℂ) = y ∧ d = Real.artanh r} = ∅ := by
      ext d
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro φ r hφ hr hφ0 hφr rfl
      exact (not_nonempty_iff_eq_empty.mpr hne)
        ⟨Real.artanh r, g ∘ φ, r, hφ.comp_map hg_diff hbij.mapsTo, hr,
          by simp [hφ0], by simp [hφr], rfl⟩
    rw [hU_empty, hne, Real.sInf_empty]

private lemma thm_analogue_one_core [NeZero n] {d d' : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hd' : ∀ i, 1 ≤ d' i)
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂)
    (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 *
        (dBalancedSqueezingFunction d Ω₁ D z) ^ (Finset.univ.sup d) ≤
      dBalancedSqueezingFunction d' Ω₂ D z := by
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  have hproper₁ : Ω₁ ≠ univ := dBalanced_ne_univ_of_isBounded hΩ₁_bdd
  have hproper₂ : Ω₂ ≠ univ := dBalanced_ne_univ_of_isBounded hΩ₂_bdd
  have hS1_nn := dBalancedSqueezingFunction_nonneg d' Ω₂ Ω₁ 0
  have hS2_nn := dBalancedSqueezingFunction_nonneg d Ω₁ D z
  have hS2_le1 := dBalancedSqueezingFunction_le_one hd hΩ₁_open hΩ₁_ne hΩ₁_bal hproper₁ D z
  by_cases hS1_zero : dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 = 0
  · rw [hS1_zero, zero_mul]; exact dBalancedSqueezingFunction_nonneg d' Ω₂ D z
  · have hS1_pos : 0 < dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 :=
      lt_of_le_of_ne hS1_nn (Ne.symm hS1_zero)
    have hpair : ∀ {s r : ℝ},
        s ∈ {s : ℝ | 0 < s ∧ ∃ g ∈ univalentHolomorphicMaps Ω₁ Ω₂,
          g 0 = 0 ∧ dMinkowskiSublevel d' Ω₂ s ⊆ g '' Ω₁} →
        r ∈ {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω₁,
          f z = 0 ∧ dMinkowskiSublevel d Ω₁ r ⊆ f '' D} →
        s * r ^ L ≤ dBalancedSqueezingFunction d' Ω₂ D z := by
      rintro s r ⟨hs_pos, g, hg, hg0, hsub_g⟩ ⟨hr_pos, f, hf, hfz, hsub_f⟩
      have hr_le1 : r ≤ 1 := hS2_le1.trans' (le_csSup (dBalancedSqueezingFunction_set_bddAbove
        hd hΩ₁_open hΩ₁_ne hΩ₁_bal hproper₁ D z) ⟨hr_pos, f, hf, hfz, hsub_f⟩)
      obtain ⟨_, hg_bih⟩ := isBiholomorphicOn_image_of_differentiableOn_injOn hΩ₁_open hg.1 hg.2.2
      have h0_1 := zero_mem_of_isDBalanced hd hΩ₁_ne hΩ₁_bal
      have h0_2 := zero_mem_of_isDBalanced hd' hΩ₂_ne hΩ₂_bal
      let Ωsub := dMinkowskiSublevel d' Ω₂ s
      have hΩsub_open := isOpen_dMinkowskiSublevel hd' hΩ₂_open hΩ₂_ne hΩ₂_bal s
      have hΩsub_ne : Ωsub.Nonempty := ⟨0, by
        rw [mem_dMinkowskiSublevel_iff, dMinkowskiFunction_zero d' h0_2]; exact hs_pos⟩
      have hΩsub_bal := isDBalanced_dMinkowskiSublevel hd' hΩ₂_open hΩ₂_ne hΩ₂_bal s
      have hsub_comp : dMinkowskiSublevel d' Ω₂ (s * r ^ L) ⊆ (g ∘ f) '' D := by
        intro w hw
        rw [mem_dMinkowskiSublevel_iff] at hw
        have hw_sub : w ∈ Ωsub := by
          rw [mem_dMinkowskiSublevel_iff]
          have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1 : r ^ L ≤ 1) hs_pos.le
          linarith
        have hmink_Ωsub : dMinkowskiFunction d' Ωsub w < r ^ L := by
          rw [dMinkowskiFunction_dMinkowskiSublevel hd' hΩ₂_open hΩ₂_ne hΩ₂_bal hs_pos w,
            inv_mul_lt_iff₀ hs_pos]
          exact hw
        obtain ⟨u, huΩ₁, hgu⟩ := hsub_g hw_sub
        have hmink_u : dMinkowskiFunction d Ω₁ u < r := by
          rcases eq_or_lt_of_le hr_le1 with rfl | hr_lt1
          · exact (mem_iff_dMinkowskiFunction_lt_one hd hΩ₁_open hΩ₁_ne hΩ₁_bal u).mp huΩ₁
          · have hrL_lt1 : r ^ L < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
            have hmink_nn := dMinkowskiFunction_nonneg d' Ωsub w
            have hlemp_lt : Complex.lempertDistOn Ωsub 0 w < Real.artanh (r ^ L) :=
              (lempertDistOn_zero_le_artanh_dMinkowskiFunction hd' hΩsub_open hΩsub_ne
                hΩsub_bal hw_sub).trans_lt ((Real.artanh_lt_artanh_iff
                  ⟨by linarith, hmink_Ωsub.trans hrL_lt1⟩ ⟨by linarith, hrL_lt1⟩).mpr hmink_Ωsub)
            have hlemp_u : Complex.lempertDistOn Ω₁ 0 u < Real.artanh (r ^ L) := by
              have hbih_le := lempertDistOn_le_of_isBiholomorphicOn hg_bih h0_1 huΩ₁
              rw [hg0, hgu] at hbih_le
              obtain ⟨t, ⟨ht_pos, htw⟩, ht_lt1⟩ := exists_lt_of_csInf_lt
                (dMinkowskiFunction_set_nonempty hd' hΩsub_open hΩsub_ne hΩsub_bal w)
                ((mem_iff_dMinkowskiFunction_lt_one hd' hΩsub_open hΩsub_ne hΩsub_bal w).mp hw_sub)
              let φ : ℂ → EuclideanSpace ℂ (Fin n) :=
                fun ζ ↦ dBalancedDilate d' ζ (dBalancedDilate d' ((t : ℂ)⁻¹) w)
              have hφ_disc : Complex.IsHolomorphicDisc Ωsub φ :=
                ⟨(differentiable_dBalancedDilate_scalar d' _).differentiableOn,
                  fun ζ hζ ↦ hΩsub_bal _ htw ζ (mem_ball_zero_iff.mp hζ).le⟩
              have hφt : φ (t : ℂ) = w := by
                dsimp [φ]
                rw [dBalancedDilate_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
                  dBalancedDilate_one_scalar]
              have hmono : Complex.lempertDistOn (g '' Ω₁) 0 w ≤
                  Complex.lempertDistOn Ωsub 0 w := by
                rw [Complex.lempertDistOn_def, Complex.lempertDistOn_def]
                refine csInf_le_csInf
                  ⟨0, by rintro _ ⟨_, ρ, _, ⟨hρ0, _⟩, _, _, rfl⟩; exact Real.artanh_nonneg hρ0⟩
                  ⟨Real.artanh t, φ, t, hφ_disc, ⟨ht_pos.le, ht_lt1⟩,
                    dBalancedDilate_zero_scalar hd' _, hφt, rfl⟩ ?_
                rintro _ ⟨φ', ρ, hφ', hρ, hφ'0, hφ'ρ, rfl⟩
                exact ⟨φ', ρ, ⟨hφ'.1, hφ'.2.mono_right hsub_g⟩, hρ, hφ'0, hφ'ρ, rfl⟩
              exact hbih_le.trans_lt (hmono.trans_lt hlemp_lt)
            have htanh_lt : Real.tanh (Complex.lempertDistOn Ω₁ 0 u) < r ^ L := by
              have h1 := Real.tanh_strictMono hlemp_u
              rwa [Real.tanh_artanh ⟨by linarith, hrL_lt1⟩] at h1
            exact lt_of_pow_lt_pow_left₀ L hr_pos.le
              ((dMinkowskiFunction_pow_le_tanh_lempertDistOn
                hd hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv huΩ₁).trans_lt htanh_lt)
        obtain ⟨x, hxD, hfx⟩ := hsub_f hmink_u
        exact ⟨x, hxD, by simp [hfx, hgu]⟩
      exact dBalancedSqueezingFunction_ge_of_subset_image hd' hΩ₂_open hΩ₂_ne hΩ₂_bal hproper₂
        (by positivity) (univalentHolomorphicMaps_comp hf hg) (by simp [hfz, hg0]) hsub_comp
    rw [dBalancedSqueezingFunction_def] at hS2_nn ⊢
    refine mul_sSup_pow_le hL_pos hS1_pos (dBalancedSqueezingFunction_nonneg d' Ω₂ D z) hS2_nn
      fun r hr ↦ ⟨hr.1, ?_⟩
    have hrL_pos : 0 < r ^ L := pow_pos hr.1 L
    rw [mul_comm _ (r ^ L), dBalancedSqueezingFunction_def, ← le_div_iff₀' hrL_pos]
    refine Real.sSup_le (fun s hs ↦ (le_div_iff₀' hrL_pos).mpr ?_)
      (div_nonneg (dBalancedSqueezingFunction_nonneg d' Ω₂ D z) hrL_pos.le)
    rw [mul_comm (r ^ L)]
    exact hpair hs hr

/-- Intrinsic comparison between $S_{d,D}^{\Omega_1}$ and $S_{d',D}^{\Omega_2}$ ($n \ge 1$,
$d_i, d'_i \ge 1$, open nonempty bounded convex $d$- and $d'$-balanced sets
$\Omega_1, \Omega_2 \subseteq \mathbb{C}^n$, arbitrary $D \subseteq \mathbb{C}^n$ and
$z \in \mathbb{C}^n$):
$S_{d',D}^{\Omega_2}(z) \ge S_{d',\Omega_1}^{\Omega_2}(0)\, S_{d,D}^{\Omega_1}(z)^L$ and
$S_{d,D}^{\Omega_1}(z) \ge S_{d,\Omega_2}^{\Omega_1}(0)\, S_{d',D}^{\Omega_2}(z)^{L'}$. -/
theorem thm_analogue [NeZero n] {d d' : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hd' : ∀ i, 1 ≤ d' i)
    {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_bal : IsDBalanced d Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₂_bal : IsDBalanced d' Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 *
        (dBalancedSqueezingFunction d Ω₁ D z) ^ (Finset.univ.sup d) ≤
      dBalancedSqueezingFunction d' Ω₂ D z ∧
    dBalancedSqueezingFunction d Ω₁ Ω₂ 0 *
        (dBalancedSqueezingFunction d' Ω₂ D z) ^ (Finset.univ.sup d') ≤
      dBalancedSqueezingFunction d Ω₁ D z :=
  ⟨thm_analogue_one_core hd hd' hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal hΩ₁_conv
      hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal z,
   thm_analogue_one_core hd' hd hΩ₂_open hΩ₂_ne hΩ₂_bdd hΩ₂_bal hΩ₂_conv
      hΩ₁_open hΩ₁_ne hΩ₁_bdd hΩ₁_bal z⟩

end DBalancedComparison

end Papers.arxiv_2211_14971
