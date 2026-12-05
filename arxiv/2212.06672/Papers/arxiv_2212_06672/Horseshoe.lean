module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina A. Grechko, Vladimir N. Belykh, Nikita
   V. Barabash, "Existence of an attractor and Horseshoe in multidimensional H\'{e}non map",
   arXiv:2212.06672, https://arxiv.org/abs/2212.06672. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06672.MapAndAuxiliary
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smale Horseshoe in the Multidimensional Hénon Map

This module formalizes Section 5 of Grechko–Belykh–Barabash (`arXiv:2212.06672`) for the
$(n + 1)$-dimensional Hénon map $T$ with quadratic nonlinearity $f(x) = \mu - x^2$ in Lean with
standard axioms.

For $0 \le a_{\mathrm{bd}} < 1$ with $|a_i| \le a_{\mathrm{bd}}$, the balanced horseshoe parameters
$\gamma = \frac{\mu |b|}{1 - a_{\mathrm{bd}} + |b|}$ and
$\alpha = \mu - \gamma = \frac{\mu (1 - a_{\mathrm{bd}})}{1 - a_{\mathrm{bd}} + |b|}$ solve
$\gamma = \alpha |b| / (1 - a_{\mathrm{bd}})$. Under the horseshoe condition
$\sqrt{2(\mu + \gamma)} < \mu - \gamma$, we establish:

1. Exact characterizations for the auxiliary 1-D comparison maps $f^\pm(x) = \mu \pm \gamma - x^2$
   and the geometric crossing lemma (`horseshoe_arc_crossing`) on horizontal lines in
   $D_\alpha = (-\alpha, \alpha) \times D_y$.
2. A shrunken topological horseshoe pair of compact rectangles $Q_0 = I_0 \times Y'$ and
   $Q_1 = I_1 \times Y'$ inside $D_\alpha$ whose images stretch across $[-\alpha', \alpha']$,
   together with a Tychonoff fixed-point construction (`exists_isFixedPt_of_locallyConvexSpace` on
   $\mathbb{Z} \to \mathbb{R}$) lifting arbitrary symbol sequences
   $\sigma \in \{0, 1\}^{\mathbb{Z}}$ and periodic sequences to genuine orbits and periodic orbits
   of $T$.
3. `theorem_4_smale_horseshoe`: when $b \neq 0$, the maximal invariant set
   $\Lambda \subseteq Q_0 \cup Q_1$ inside $D_\alpha$ is nonempty, compact, and $T$-invariant,
   with a continuous surjective symbolic coding $\pi : \Lambda \to \{0, 1\}^{\mathbb{Z}}$
   semiconjugating $T|_\Lambda$ to the two-sided full shift `Dynamics.twoSidedShift (Fin 2)` and
   lifting every periodic itinerary to a periodic point of $T$ in $\Lambda$.
4. A concrete 3-D ($n = 2$) witness verifying joint satisfiability of all hypotheses.

## Main declarations

- `Papers.arxiv_2212_06672.horseshoeGamma`, `Papers.arxiv_2212_06672.horseshoeAlpha`:
  balanced horseshoe domain parameters $\gamma$ and $\alpha = \mu - \gamma$.
- `Papers.arxiv_2212_06672.horseshoe_arc_crossing`,
  `Papers.arxiv_2212_06672.horseshoe_arc_crossing_shrunk`: geometric arc crossing on horizontal
  lines in $D_\alpha$ and on the shrunken horseshoe boxes.
- `Papers.arxiv_2212_06672.horseshoeInvariantSet`,
  `Papers.arxiv_2212_06672.horseshoeRestrictHomeomorph`,
  `Papers.arxiv_2212_06672.horseshoeCoding`: compact invariant horseshoe set, restricted
  homeomorphism, and continuous surjective shift semiconjugacy.
- `Papers.arxiv_2212_06672.theorem_4_smale_horseshoe`: main Smale horseshoe theorem.
- `Papers.arxiv_2212_06672.henon3d_horseshoe_witness`: 3-D benchmark witness.

## Source correspondence

Corresponds to `ms.tex` Section 5.

## Formalization Notes

- In the proof sketch of Section 5, `ms.tex` writes that $f(x) - \gamma < \alpha^-$ gives
  $|x| > \sqrt{2(\mu + \gamma)}$ and that $\bar{x}(\alpha^-) < -(\mu - 1)$ at $\alpha^-$.
  With $\alpha^- = -(\mu - \gamma)$, $f(x) - \gamma < \alpha^-$ is $|x| > \sqrt{2(\mu - \gamma)}$,
  while $|x| > \sqrt{2(\mu + \gamma)}$ is a strictly stronger sufficient condition
  (when $\gamma \ge 0$) ensuring $f(x) + \gamma < -(\mu - \gamma)$ and hence
  $\bar{x} < -(\mu - \gamma)$ across all $\|y\|_1 \le \gamma$.
- The same proof sketch states $\bar{x} > \mu - \gamma$ for all
  $x \in (-\sqrt{2\gamma}, \sqrt{2\gamma})$ on an arbitrary line $y \in D_y$. While
  $f^+(x) > \mu - \gamma$ holds iff $|x| < \sqrt{2\gamma}$, for $y \in D_y$ with
  $\sum_i y_i < 0$ (witnessed by `exists_mem_domainY_sqrt_gamma_fst_lt`), $\bar{x}$ drops below
  $\mu - \gamma$ near $\pm\sqrt{2\gamma}$; the crossing $\bar{x} > \mu - \gamma$ holds uniformly on
  $|x| < \sqrt{\gamma - \|y\|_1}$ (and at $x = 0$ for every $y \in D_y$).
-/

@[expose] public section

namespace Papers.arxiv_2212_06672

open Set

/-! ### Balanced horseshoe parameters and algebraic inequalities -/

/-- Critical $y$-radius $\gamma = \mu |b| / (1 - a_{\mathrm{bd}} + |b|)$ solving
$\gamma = (\mu - \gamma)|b|/(1 - a_{\mathrm{bd}})$ for the quadratic horseshoe domain. -/
noncomputable def horseshoeGamma (μ b aBound : ℝ) : ℝ :=
  μ * |b| / (1 - aBound + |b|)

/-- Definitional equality for `horseshoeGamma`. -/
lemma horseshoeGamma_def (μ b aBound : ℝ) :
    horseshoeGamma μ b aBound = μ * |b| / (1 - aBound + |b|) :=
  rfl

/-- Balanced $x$-radius $\alpha = \mu (1 - a_{\mathrm{bd}}) / (1 - a_{\mathrm{bd}} + |b|) =
\mu - \gamma$ for the quadratic horseshoe domain. -/
noncomputable def horseshoeAlpha (μ b aBound : ℝ) : ℝ :=
  μ * (1 - aBound) / (1 - aBound + |b|)

/-- Definitional equality for `horseshoeAlpha`. -/
lemma horseshoeAlpha_def (μ b aBound : ℝ) :
    horseshoeAlpha μ b aBound = μ * (1 - aBound) / (1 - aBound + |b|) :=
  rfl

/-- Under $a_{\mathrm{bd}} < 1$, $\alpha = \mu - \gamma$. -/
theorem horseshoeAlpha_eq_sub (μ b : ℝ) {aBound : ℝ} (ha1 : aBound < 1) :
    horseshoeAlpha μ b aBound = μ - horseshoeGamma μ b aBound := by
  have hden : 1 - aBound + |b| ≠ 0 := by linarith [abs_nonneg b]
  rw [horseshoeAlpha_def, horseshoeGamma_def]
  field_simp
  ring

/-- Under $a_{\mathrm{bd}} < 1$, $\gamma = \mathrm{gammaVal}(\alpha, b, a_{\mathrm{bd}})$. -/
theorem gammaVal_horseshoeAlpha (μ b : ℝ) {aBound : ℝ} (ha1 : aBound < 1) :
    gammaVal (horseshoeAlpha μ b aBound) b aBound = horseshoeGamma μ b aBound := by
  have h1ma : 1 - aBound ≠ 0 := by linarith
  have hden : 1 - aBound + |b| ≠ 0 := by linarith [abs_nonneg b]
  rw [gammaVal_def, horseshoeAlpha_def, horseshoeGamma_def]
  field_simp

/-- For $\alpha \ge 0$, $\mathrm{alphaMax}(-\alpha, \alpha) = \alpha$. -/
lemma alphaMax_neg_self {α : ℝ} (hα : 0 ≤ α) : alphaMax (-α) α = α := by
  rw [alphaMax_def, abs_neg, max_self, abs_of_nonneg hα]

private lemma horseshoe_param_pos_of_cond {μ b aBound : ℝ} (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    0 < horseshoeAlpha μ b aBound ∧ 0 < μ ∧ 0 ≤ horseshoeGamma μ b aBound ∧
      2 * (μ + horseshoeGamma μ b aBound) < horseshoeAlpha μ b aBound ^ 2 ∧
      2 * μ < horseshoeAlpha μ b aBound ^ 2 := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hden : 0 < 1 - aBound + |b| := by linarith [abs_nonneg b]
  have hα_pos : 0 < horseshoeAlpha μ b aBound :=
    lt_of_le_of_lt (Real.sqrt_nonneg _) h_cond
  have hratio : 0 < (1 - aBound) / (1 - aBound + |b|) := div_pos h1ma hden
  have hα_mul : horseshoeAlpha μ b aBound = μ * ((1 - aBound) / (1 - aBound + |b|)) := by
    rw [horseshoeAlpha_def, mul_div_assoc]
  have hμ_pos : 0 < μ := by
    rw [hα_mul] at hα_pos
    exact (mul_pos_iff_of_pos_right hratio).mp hα_pos
  have hγ_nn : 0 ≤ horseshoeGamma μ b aBound := by
    rw [horseshoeGamma_def]
    exact div_nonneg (mul_nonneg hμ_pos.le (abs_nonneg b)) hden.le
  have hsq : 2 * (μ + horseshoeGamma μ b aBound) < horseshoeAlpha μ b aBound ^ 2 := by
    have hlt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * (μ + horseshoeGamma μ b aBound))])
      h_cond
    rwa [Real.sq_sqrt (by linarith)] at hlt
  exact ⟨hα_pos, hμ_pos, hγ_nn, hsq, by linarith⟩

/-- From the horseshoe condition $\sqrt{2(\mu + \gamma)} < \alpha$, one has $\gamma > 0$ whenever
$b \neq 0$. -/
theorem horseshoeGamma_pos_of_cond {μ b aBound : ℝ} (ha1 : aBound < 1) (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    0 < horseshoeGamma μ b aBound := by
  have hμ_pos := (horseshoe_param_pos_of_cond ha1 h_cond).2.1
  have hden : 0 < 1 - aBound + |b| := by linarith [abs_nonneg b]
  rw [horseshoeGamma_def]
  exact div_pos (mul_pos hμ_pos (abs_pos.mpr hb)) hden

/-! ### Auxiliary 1-D characterizations and geometric arc crossing -/

/-- Exact characterization of $f^+(x) > \mu - \gamma$ for $f(x) = \mu - x^2$:
$\mu - x^2 + \gamma > \mu - \gamma$ if and only if $|x| < \sqrt{2\gamma}$. -/
theorem auxPlus_horseshoe_gt_iff (μ γ x : ℝ) :
    auxPlus (fun t ↦ μ - t ^ 2) γ x > μ - γ ↔ |x| < Real.sqrt (2 * γ) := by
  rw [auxPlus_def, gt_iff_lt, Real.lt_sqrt (abs_nonneg x), sq_abs]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact characterization of $f^+(x) < -(\mu - \gamma)$ for $f(x) = \mu - x^2$ when $\mu \ge 0$:
$\mu - x^2 + \gamma < -(\mu - \gamma)$ if and only if $\sqrt{2\mu} < |x|$. -/
theorem auxPlus_horseshoe_lt_iff {μ : ℝ} (hμ : 0 ≤ μ) (γ x : ℝ) :
    auxPlus (fun t ↦ μ - t ^ 2) γ x < -(μ - γ) ↔ Real.sqrt (2 * μ) < |x| := by
  rw [auxPlus_def]
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, abs_zero]
    constructor <;> intro h <;> linarith [Real.sqrt_nonneg (2 * μ)]
  · rw [Real.sqrt_lt' (abs_pos.mpr hx), sq_abs]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact characterization of $f^-(x) < -(\mu - \gamma)$ for $f(x) = \mu - x^2$ when
$\mu - \gamma \ge 0$: $\mu - x^2 - \gamma < -(\mu - \gamma)$ if and only if
$\sqrt{2(\mu - \gamma)} < |x|$. -/
theorem auxMinus_horseshoe_lt_iff {μ γ : ℝ} (hα : 0 ≤ μ - γ) (x : ℝ) :
    auxMinus (fun t ↦ μ - t ^ 2) γ x < -(μ - γ) ↔ Real.sqrt (2 * (μ - γ)) < |x| := by
  rw [auxMinus_def]
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, abs_zero]
    constructor <;> intro h <;> linarith [Real.sqrt_nonneg (2 * (μ - γ))]
  · rw [Real.sqrt_lt' (abs_pos.mpr hx), sq_abs]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Counterexample clarifying the proof-sketch range $(-\sqrt{2\gamma}, \sqrt{2\gamma})$: whenever
$0 < \gamma$, the point $x = \sqrt{\gamma}$ and $y = \mathrm{Pi.single}\ 0\ (-\gamma / 2)$ satisfy
$y \in D_y$ and $|x| < \sqrt{2\gamma}$, yet $(T(x, y))_1 < \mu - \gamma$. -/
theorem exists_mem_domainY_sqrt_gamma_fst_lt {n : ℕ} [NeZero n] (μ b : ℝ)
    (a : Fin (n - 1) → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ x : ℝ, ∃ y ∈ domainY n γ, |x| < Real.sqrt (2 * γ) ∧
      (henonMap n (fun t ↦ μ - t ^ 2) b a (x, y)).1 < μ - γ := by
  refine ⟨Real.sqrt γ, Pi.single 0 (-γ / 2), ?_, ?_, ?_⟩
  · rw [mem_domainY_iff, Dynamics.l1Norm_def]
    have heq : (fun i : Fin n ↦ |(Pi.single 0 (-γ / 2) : Fin n → ℝ) i|) =
        Pi.single 0 (γ / 2) := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [abs_div, abs_neg, abs_of_pos hγ]
      · simp [hi]
    rw [heq]
    simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    linarith
  · rw [abs_of_nonneg (Real.sqrt_nonneg γ), Real.sqrt_lt_sqrt_iff (le_of_lt hγ)]
    linarith
  · rw [henonMap_fst, Real.sq_sqrt hγ.le]
    simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    linarith

/-- **Geometric arc-crossing lemma** on horizontal lines
$L_y = \{ (x, y) \mid x \in [-\alpha, \alpha] \}$ under the horseshoe condition
$\sqrt{2(\mu + \gamma)} < \alpha = \mu - \gamma$:
1. For any $y$ with $\|y\|_1 \le \gamma$, $(T(x, y))_1 < -\alpha$ at $x = \pm\alpha$ and for every
   $|x| > \sqrt{2(\mu + \gamma)}$, while $\|(T(x, y))_2\|_1 \le \gamma$ for all
   $x \in [-\alpha, \alpha]$.
2. For any $y \in D_y$ ($\|y\|_1 < \gamma$), $(T(0, y))_1 > \alpha$ (and $(T(x, y))_1 > \alpha$ for
   $|x| < \sqrt{\gamma - \|y\|_1}$), $(T(x, y))_2 \in D_y$ for $x \in D_x$, and the images of both
   $[-\alpha, 0] \times \{y\}$ and $[0, \alpha] \times \{y\}$ stretch across $[-\alpha, \alpha]$. -/
theorem horseshoe_arc_crossing {n : ℕ} [NeZero n] {μ b aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    let γ := horseshoeGamma μ b aBound
    let α := horseshoeAlpha μ b aBound
    let f : ℝ → ℝ := fun t ↦ μ - t ^ 2
    (∀ y : Fin n → ℝ, Dynamics.l1Norm y ≤ γ →
      (henonMap n f b a (-α, y)).1 < -α ∧
      (henonMap n f b a (α, y)).1 < -α ∧
      (∀ x : ℝ, Real.sqrt (2 * (μ + γ)) < |x| → (henonMap n f b a (x, y)).1 < -α) ∧
      (∀ x ∈ Set.Icc (-α) α, Dynamics.l1Norm (henonMap n f b a (x, y)).2 ≤ γ)) ∧
    (∀ y ∈ domainY n γ,
      (henonMap n f b a (0, y)).1 > α ∧
      (∀ x : ℝ, |x| < Real.sqrt (γ - Dynamics.l1Norm y) → (henonMap n f b a (x, y)).1 > α) ∧
      (∀ x ∈ domainX (-α) α, (henonMap n f b a (x, y)).2 ∈ domainY n γ) ∧
      Set.Icc (-α) α ⊆ (fun x ↦ (henonMap n f b a (x, y)).1) '' Set.Icc (-α) 0 ∧
      Set.Icc (-α) α ⊆ (fun x ↦ (henonMap n f b a (x, y)).1) '' Set.Icc 0 α) := by
  intro γ α f
  obtain ⟨hα_pos, hμ_pos, hγ_nn, hsq, h2μ⟩ := horseshoe_param_pos_of_cond ha1 h_cond
  have hα_sub : α = μ - γ := horseshoeAlpha_eq_sub μ b ha1
  have hγ_val : γ = gammaVal α b aBound := (gammaVal_horseshoeAlpha μ b ha1).symm
  have htail : ∀ y : Fin n → ℝ, Dynamics.l1Norm y ≤ γ →
      ∀ x : ℝ, Real.sqrt (2 * (μ + γ)) < |x| → (henonMap n f b a (x, y)).1 < -α := by
    intro y hy x hx
    have hx2 : 2 * (μ + γ) < x ^ 2 := by
      have hlt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * (μ + γ))]) hx
      rw [Real.sq_sqrt (by linarith), sq_abs] at hlt
      exact hlt
    have hsum : ∑ i : Fin n, y i ≤ Dynamics.l1Norm y := (abs_le.mp (abs_sum_le_l1Norm y)).2
    rw [henonMap_fst]
    dsimp only [f]
    linarith
  have hat_alpha : ∀ y : Fin n → ℝ, Dynamics.l1Norm y ≤ γ →
      (henonMap n f b a (α, y)).1 < -α := fun y hy ↦
    htail y hy α (by rwa [abs_of_pos hα_pos])
  have hat_neg_alpha : ∀ y : Fin n → ℝ, Dynamics.l1Norm y ≤ γ →
      (henonMap n f b a (-α, y)).1 < -α := fun y hy ↦
    htail y hy (-α) (by rwa [abs_neg, abs_of_pos hα_pos])
  refine ⟨fun y hy ↦ ⟨hat_neg_alpha y hy, hat_alpha y hy, htail y hy, fun x hx ↦ ?_⟩,
      fun y hy ↦ ?_⟩
  · have hx_abs : |x| ≤ α := abs_le.mpr ⟨hx.1, hx.2⟩
    have hy' : Dynamics.l1Norm y ≤ gammaVal α b aBound := hγ_val ▸ hy
    exact hγ_val.symm ▸ l1Norm_henonMap_snd_le_gamma f ha ha_nn ha1 (p := (x, y)) hx_abs hy'
  · rw [mem_domainY_iff] at hy
    have hsum_ge : -Dynamics.l1Norm y ≤ ∑ i : Fin n, y i :=
      (abs_le.mp (abs_sum_le_l1Norm y)).1
    have h0 : (henonMap n f b a (0, y)).1 > α := by
      rw [henonMap_fst]
      dsimp only [f]
      linarith
    have hmid : ∀ x : ℝ, |x| < Real.sqrt (γ - Dynamics.l1Norm y) →
        (henonMap n f b a (x, y)).1 > α := by
      intro x hx
      have hx2 : x ^ 2 < γ - Dynamics.l1Norm y := by
        rw [Real.lt_sqrt (abs_nonneg x), sq_abs] at hx
        exact hx
      rw [henonMap_fst]
      dsimp only [f]
      linarith
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hγ0 : γ = 0 := by simp [γ, horseshoeGamma, hb0]
      linarith [Dynamics.l1Norm_nonneg y]
    have hstrip : ∀ x ∈ domainX (-α) α, (henonMap n f b a (x, y)).2 ∈ domainY n γ := by
      intro x hx
      rw [mem_domainY_iff]
      have hx_abs : |x| < α := abs_lt.mpr ⟨hx.1, hx.2⟩
      have hlt := l1Norm_henonMap_snd_lt f ha ha_nn hb_ne (p := (x, y)) hx_abs
      have hay : aBound * Dynamics.l1Norm y ≤ aBound * γ := mul_le_mul_of_nonneg_left hy.le ha_nn
      have hγ_eq : α * |b| + aBound * γ = γ := by
        have h1ma : 1 - aBound ≠ 0 := by linarith
        rw [hγ_val, gammaVal_def]
        field_simp
        ring
      linarith
    have hcont : Continuous (fun x : ℝ ↦ (henonMap n f b a (x, y)).1) := by
      simp only [henonMap_fst]
      dsimp only [f]
      fun_prop
    have hleft_sub : Set.Icc (-α) α ⊆
        (fun x ↦ (henonMap n f b a (x, y)).1) '' Set.Icc (-α) 0 := by
      have himg := intermediate_value_Icc (neg_nonpos.mpr hα_pos.le) hcont.continuousOn
      exact (Set.Icc_subset_Icc (hat_neg_alpha y hy.le).le h0.le).trans himg
    have hright_sub : Set.Icc (-α) α ⊆
        (fun x ↦ (henonMap n f b a (x, y)).1) '' Set.Icc 0 α := by
      have himg := intermediate_value_Icc' hα_pos.le hcont.continuousOn
      exact (Set.Icc_subset_Icc (hat_alpha y hy.le).le h0.le).trans himg
    exact ⟨h0, hmid, hstrip, hleft_sub, hright_sub⟩

/-! ### Shrunken horseshoe rectangles, delay orbits, and fixed-point construction -/

/-- Shrunken $x$-radius $\alpha' = (\sqrt{2\mu} + \alpha) / 2 < \alpha$ used to obtain strict
uniform crossing margins on closed horseshoe boxes. -/
noncomputable def horseshoeShrinkAlpha (μ b aBound : ℝ) : ℝ :=
  (Real.sqrt (2 * μ) + horseshoeAlpha μ b aBound) / 2

/-- Definitional equality for `horseshoeShrinkAlpha`. -/
lemma horseshoeShrinkAlpha_def (μ b aBound : ℝ) :
    horseshoeShrinkAlpha μ b aBound =
      (Real.sqrt (2 * μ) + horseshoeAlpha μ b aBound) / 2 :=
  rfl

/-- Shrunken $y$-radius $\gamma' = \mathrm{gammaVal}(\alpha', b, a_{\mathrm{bd}}) \le \gamma$. -/
noncomputable def horseshoeShrinkGamma (μ b aBound : ℝ) : ℝ :=
  gammaVal (horseshoeShrinkAlpha μ b aBound) b aBound

/-- Definitional equality for `horseshoeShrinkGamma`. -/
lemma horseshoeShrinkGamma_def (μ b aBound : ℝ) :
    horseshoeShrinkGamma μ b aBound = gammaVal (horseshoeShrinkAlpha μ b aBound) b aBound :=
  rfl

/-- Inner gap half-width $\delta = \min(\alpha', \sqrt{\mu - \gamma' - \alpha'}) / 2$ separating
the left and right horseshoe intervals $[-\alpha', -\delta]$ and $[\delta, \alpha']$. -/
noncomputable def horseshoeGapDelta (μ b aBound : ℝ) : ℝ :=
  min (horseshoeShrinkAlpha μ b aBound)
    (Real.sqrt (μ - horseshoeShrinkGamma μ b aBound - horseshoeShrinkAlpha μ b aBound)) / 2

/-- Definitional equality for `horseshoeGapDelta`. -/
lemma horseshoeGapDelta_def (μ b aBound : ℝ) :
    horseshoeGapDelta μ b aBound =
      min (horseshoeShrinkAlpha μ b aBound)
        (Real.sqrt (μ - horseshoeShrinkGamma μ b aBound - horseshoeShrinkAlpha μ b aBound)) /
        2 :=
  rfl

private lemma horseshoe_shrink_bounds {μ b aBound : ℝ} (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    let α := horseshoeAlpha μ b aBound
    let γ := horseshoeGamma μ b aBound
    let α' := horseshoeShrinkAlpha μ b aBound
    let γ' := horseshoeShrinkGamma μ b aBound
    let δ := horseshoeGapDelta μ b aBound
    0 < α' ∧ α' < α ∧ 2 * μ < α' ^ 2 ∧
      0 ≤ γ' ∧ γ' ≤ γ ∧ (b ≠ 0 → γ' < γ) ∧
      0 < μ - γ' - α' ∧ μ + γ' + α' < α' ^ 2 ∧
      0 < δ ∧ δ < α' ∧ δ ^ 2 < μ - γ' - α' := by
  intro α γ α' γ' δ
  obtain ⟨hα_pos, hμ_pos, hγ_nn, _, h2μ⟩ := horseshoe_param_pos_of_cond ha1 h_cond
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hsqrt_pos : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (2 * μ) < α := by
    rw [Real.sqrt_lt' hα_pos]
    exact h2μ
  have hα'_gt : Real.sqrt (2 * μ) < α' := by
    dsimp only [α', horseshoeShrinkAlpha]
    linarith
  have hα'_pos : 0 < α' := lt_trans hsqrt_pos hα'_gt
  have hα'_lt : α' < α := by
    dsimp only [α', horseshoeShrinkAlpha]
    linarith
  have h2μ_lt : 2 * μ < α' ^ 2 := by
    have hlt := sq_lt_sq' (by linarith) hα'_gt
    rwa [Real.sq_sqrt (by linarith)] at hlt
  have hγ'_nn : 0 ≤ γ' := by
    dsimp only [γ']
    rw [horseshoeShrinkGamma_def, gammaVal_def]
    exact div_nonneg (mul_nonneg hα'_pos.le (abs_nonneg b)) h1ma.le
  have hγ_eq : γ = gammaVal α b aBound := (gammaVal_horseshoeAlpha μ b ha1).symm
  have hγ'_le : γ' ≤ γ := by
    rw [hγ_eq, gammaVal_def]
    dsimp only [γ']
    rw [horseshoeShrinkGamma_def, gammaVal_def]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hα'_lt.le (abs_nonneg b)) h1ma.le
  have hγ'_lt_of_ne : b ≠ 0 → γ' < γ := by
    intro hb
    rw [hγ_eq, gammaVal_def]
    dsimp only [γ']
    rw [horseshoeShrinkGamma_def, gammaVal_def]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hα'_lt (abs_pos.mpr hb)) h1ma
  have hμ_eq_ratio : μ = α * (1 - aBound + |b|) / (1 - aBound) := by
    have h1ma_ne : 1 - aBound ≠ 0 := h1ma.ne'
    have hden_ne : 1 - aBound + |b| ≠ 0 := by linarith [abs_nonneg b]
    dsimp only [α, horseshoeAlpha]
    field_simp
  have hsum_eq_ratio : γ' + α' = α' * (1 - aBound + |b|) / (1 - aBound) := by
    have h1ma_ne : 1 - aBound ≠ 0 := h1ma.ne'
    dsimp only [γ']
    rw [horseshoeShrinkGamma_def, gammaVal_def]
    field_simp
    ring
  have hsum_lt_μ : γ' + α' < μ := by
    rw [hsum_eq_ratio, hμ_eq_ratio]
    have hden_pos : 0 < 1 - aBound + |b| := by linarith [abs_nonneg b]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hα'_lt hden_pos) h1ma
  have hgap_pos : 0 < μ - γ' - α' := by linarith
  have hup_lt : μ + γ' + α' < α' ^ 2 := by linarith
  have hsqrt_gap_pos : 0 < Real.sqrt (μ - γ' - α') := Real.sqrt_pos.mpr hgap_pos
  have hmin_pos : 0 < min α' (Real.sqrt (μ - γ' - α')) := lt_min hα'_pos hsqrt_gap_pos
  have hδ_pos : 0 < δ := by
    dsimp only [δ, horseshoeGapDelta]
    linarith
  have hδ_lt_α' : δ < α' := by
    dsimp only [δ, horseshoeGapDelta]
    have hm : min α' (Real.sqrt (μ - γ' - α')) ≤ α' := min_le_left _ _
    linarith
  have hδ_lt_sqrt : δ < Real.sqrt (μ - γ' - α') := by
    dsimp only [δ, horseshoeGapDelta]
    have hm : min α' (Real.sqrt (μ - γ' - α')) ≤ Real.sqrt (μ - γ' - α') := min_le_right _ _
    linarith
  have hδ_sq : δ ^ 2 < μ - γ' - α' := by
    have hlt := sq_lt_sq' (by linarith) hδ_lt_sqrt
    rwa [Real.sq_sqrt hgap_pos.le] at hlt
  exact ⟨hα'_pos, hα'_lt, h2μ_lt, hγ'_nn, hγ'_le, hγ'_lt_of_ne, hgap_pos, hup_lt, hδ_pos,
    hδ_lt_α', hδ_sq⟩

/-- Left horseshoe $x$-interval $I_0 = [-\alpha', -\delta]$. -/
noncomputable def horseshoeLeftInterval (μ b aBound : ℝ) : Set ℝ :=
  Set.Icc (-horseshoeShrinkAlpha μ b aBound) (-horseshoeGapDelta μ b aBound)

/-- Definitional equality for `horseshoeLeftInterval`. -/
lemma horseshoeLeftInterval_def (μ b aBound : ℝ) :
    horseshoeLeftInterval μ b aBound =
      Set.Icc (-horseshoeShrinkAlpha μ b aBound) (-horseshoeGapDelta μ b aBound) :=
  rfl

/-- Right horseshoe $x$-interval $I_1 = [\delta, \alpha']$. -/
noncomputable def horseshoeRightInterval (μ b aBound : ℝ) : Set ℝ :=
  Set.Icc (horseshoeGapDelta μ b aBound) (horseshoeShrinkAlpha μ b aBound)

/-- Definitional equality for `horseshoeRightInterval`. -/
lemma horseshoeRightInterval_def (μ b aBound : ℝ) :
    horseshoeRightInterval μ b aBound =
      Set.Icc (horseshoeGapDelta μ b aBound) (horseshoeShrinkAlpha μ b aBound) :=
  rfl

/-- Closed shrunken $y$-strip $Y' = \{y \in \mathbb{R}^n \mid \|y\|_1 \le \gamma'\}$. -/
noncomputable def horseshoeShrunkY (n : ℕ) (μ b aBound : ℝ) : Set (Fin n → ℝ) :=
  {y | Dynamics.l1Norm y ≤ horseshoeShrinkGamma μ b aBound}

/-- Definitional equality for `horseshoeShrunkY`. -/
lemma horseshoeShrunkY_def (n : ℕ) (μ b aBound : ℝ) :
    horseshoeShrunkY n μ b aBound = {y | Dynamics.l1Norm y ≤ horseshoeShrinkGamma μ b aBound} :=
  rfl

/-- Membership characterization for `horseshoeShrunkY`. -/
@[simp, grind =]
lemma mem_horseshoeShrunkY_iff {n : ℕ} {μ b aBound : ℝ} {y : Fin n → ℝ} :
    y ∈ horseshoeShrunkY n μ b aBound ↔ Dynamics.l1Norm y ≤ horseshoeShrinkGamma μ b aBound :=
  Iff.rfl

/-- Left horseshoe rectangle $Q_0 = I_0 \times Y' \subseteq \mathbb{R} \times \mathbb{R}^n$. -/
noncomputable def horseshoeLeftBox (n : ℕ) (μ b aBound : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  horseshoeLeftInterval μ b aBound ×ˢ horseshoeShrunkY n μ b aBound

/-- Definitional equality for `horseshoeLeftBox`. -/
lemma horseshoeLeftBox_def (n : ℕ) (μ b aBound : ℝ) :
    horseshoeLeftBox n μ b aBound =
      horseshoeLeftInterval μ b aBound ×ˢ horseshoeShrunkY n μ b aBound :=
  rfl

/-- Right horseshoe rectangle $Q_1 = I_1 \times Y' \subseteq \mathbb{R} \times \mathbb{R}^n$. -/
noncomputable def horseshoeRightBox (n : ℕ) (μ b aBound : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  horseshoeRightInterval μ b aBound ×ˢ horseshoeShrunkY n μ b aBound

/-- Definitional equality for `horseshoeRightBox`. -/
lemma horseshoeRightBox_def (n : ℕ) (μ b aBound : ℝ) :
    horseshoeRightBox n μ b aBound =
      horseshoeRightInterval μ b aBound ×ˢ horseshoeShrunkY n μ b aBound :=
  rfl

/-- Compactness of the closed $\ell^1$-ball `horseshoeShrunkY n μ b aBound`. -/
theorem isCompact_horseshoeShrunkY (n : ℕ) (μ b aBound : ℝ) :
    IsCompact (horseshoeShrunkY n μ b aBound) := by
  have hclosed : IsClosed (horseshoeShrunkY n μ b aBound) :=
    isClosed_le Dynamics.continuous_l1Norm continuous_const
  have hsub : horseshoeShrunkY n μ b aBound ⊆
      Metric.closedBall (0 : Fin n → ℝ) (horseshoeShrinkGamma μ b aBound) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Dynamics.norm_le_l1Norm y).trans hy
  exact (isCompact_closedBall (0 : Fin n → ℝ) _).of_isClosed_subset hclosed hsub

/-- **Shrunken horseshoe crossing**: for every $y \in Y'$, $T$ maps the outer endpoints
$\pm\alpha'$ strictly to the left of $-\alpha'$, maps the inner endpoints $\pm\delta$ strictly to
the right of $\alpha'$, stretches both $I_0 \times \{y\}$ and $I_1 \times \{y\}$ across
$[-\alpha', \alpha']$, and preserves $Y'$ on $(I_0 \cup I_1) \times Y'$. -/
theorem horseshoe_arc_crossing_shrunk {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    let α' := horseshoeShrinkAlpha μ b aBound
    let δ := horseshoeGapDelta μ b aBound
    let f : ℝ → ℝ := fun t ↦ μ - t ^ 2
    ∀ y ∈ horseshoeShrunkY n μ b aBound,
      (henonMap n f b a (-α', y)).1 < -α' ∧
      (henonMap n f b a (α', y)).1 < -α' ∧
      (henonMap n f b a (-δ, y)).1 > α' ∧
      (henonMap n f b a (δ, y)).1 > α' ∧
      Set.Icc (-α') α' ⊆
        (fun x ↦ (henonMap n f b a (x, y)).1) '' horseshoeLeftInterval μ b aBound ∧
      Set.Icc (-α') α' ⊆
        (fun x ↦ (henonMap n f b a (x, y)).1) '' horseshoeRightInterval μ b aBound ∧
      (∀ x ∈ horseshoeLeftInterval μ b aBound ∪ horseshoeRightInterval μ b aBound,
        (henonMap n f b a (x, y)).2 ∈ horseshoeShrunkY n μ b aBound) := by
  intro α' δ f y hy
  obtain ⟨hα'_pos, _, _, _, _, _, _, hup_lt, hδ_pos, hδ_lt_α', hδ_sq⟩ :=
    horseshoe_shrink_bounds ha1 h_cond
  rw [mem_horseshoeShrunkY_iff] at hy
  have hsum_bounds := abs_le.mp (abs_sum_le_l1Norm y)
  have hout_p : (henonMap n f b a (α', y)).1 < -α' := by
    rw [henonMap_fst]
    dsimp only [f]
    linarith [hy, hsum_bounds.2]
  have hout_m : (henonMap n f b a (-α', y)).1 < -α' := by
    rw [henonMap_fst]
    dsimp only [f]
    linarith [hy, hsum_bounds.2]
  have hin_p : (henonMap n f b a (δ, y)).1 > α' := by
    rw [henonMap_fst]
    dsimp only [f]
    linarith [hy, hsum_bounds.1]
  have hin_m : (henonMap n f b a (-δ, y)).1 > α' := by
    rw [henonMap_fst]
    dsimp only [f]
    linarith [hy, hsum_bounds.1]
  have hcont : Continuous (fun x : ℝ ↦ (henonMap n f b a (x, y)).1) := by
    simp only [henonMap_fst]
    dsimp only [f]
    fun_prop
  have hleft : Set.Icc (-α') α' ⊆
      (fun x ↦ (henonMap n f b a (x, y)).1) '' horseshoeLeftInterval μ b aBound := by
    have himg := intermediate_value_Icc (by linarith : -α' ≤ -δ) hcont.continuousOn
    exact (Set.Icc_subset_Icc hout_m.le hin_m.le).trans himg
  have hright : Set.Icc (-α') α' ⊆
      (fun x ↦ (henonMap n f b a (x, y)).1) '' horseshoeRightInterval μ b aBound := by
    have himg := intermediate_value_Icc' hδ_lt_α'.le hcont.continuousOn
    exact (Set.Icc_subset_Icc hout_p.le hin_p.le).trans himg
  refine ⟨hout_m, hout_p, hin_m, hin_p, hleft, hright, fun x hx ↦ ?_⟩
  rw [mem_horseshoeShrunkY_iff, horseshoeShrinkGamma_def]
  have hx_abs : |x| ≤ α' := by
    rcases hx with hxL | hxR
    · exact abs_le.mpr ⟨hxL.1, hxL.2.trans (by linarith)⟩
    · exact abs_le.mpr ⟨(by linarith : -α' ≤ δ).trans hxR.1, hxR.2⟩
  exact l1Norm_henonMap_snd_le_gamma f ha ha_nn ha1 (p := (x, y)) hx_abs hy

/-- Explicit delay-coordinate $y$-vector $y_k(x)_i = q_i x_{k - 1 - i}$ determined by a bi-infinite
$x$-orbit $x : \mathbb{Z} \to \mathbb{R}$. -/
def henonOrbitY (n : ℕ) (b : ℝ) (a : Fin (n - 1) → ℝ) (x : ℤ → ℝ) (k : ℤ) : Fin n → ℝ :=
  fun i ↦ henonDelayCoeff n b a i * x (k - 1 - (i.val : ℤ))

/-- Definitional equality for `henonOrbitY`. -/
lemma henonOrbitY_def (n : ℕ) (b : ℝ) (a : Fin (n - 1) → ℝ) (x : ℤ → ℝ) (k : ℤ) :
    henonOrbitY n b a x k = fun i ↦ henonDelayCoeff n b a i * x (k - 1 - (i.val : ℤ)) :=
  rfl

/-- Coordinatewise evaluation of `henonOrbitY`. -/
@[simp, grind =]
lemma henonOrbitY_apply (n : ℕ) (b : ℝ) (a : Fin (n - 1) → ℝ) (x : ℤ → ℝ) (k : ℤ)
    (i : Fin n) :
    henonOrbitY n b a x k i = henonDelayCoeff n b a i * x (k - 1 - (i.val : ℤ)) :=
  rfl

/-- Shifting compatibility of `henonOrbitY` with the second component of `henonMap`. -/
theorem henonMap_snd_henonOrbitY {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (x : ℤ → ℝ) (k : ℤ) :
    (henonMap n f b a (x k, henonOrbitY n b a x k)).2 = henonOrbitY n b a x (k + 1) := by
  ext i
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [henonMap_snd_zero, henonOrbitY_apply, henonDelayCoeff_zero]
    simp
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hlt : j + 1 < n := by have := i.isLt; omega
    have hij : i = ⟨j + 1, hlt⟩ := Fin.ext hj
    rw [hij, henonMap_snd_succ (i := ⟨j, by omega⟩)]
    dsimp only
    rw [henonOrbitY_apply, henonOrbitY_apply, henonDelayCoeff_succ, mul_assoc]
    congr 2
    exact congrArg x (by change k - 1 - (j : ℤ) = k + 1 - 1 - ((j + 1 : ℕ) : ℤ); omega)

private lemma abs_henonDelayCoeff_le_aux {n : ℕ} (b : ℝ) {aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) :
    ∀ (m : ℕ) (hm : m < n), |henonDelayCoeff n b a ⟨m, hm⟩| ≤ |b| * aBound ^ m
  | 0, hm => by
    have hn0 : NeZero n := ⟨by omega⟩
    have h0 : (⟨0, hm⟩ : Fin n) = 0 := Fin.ext rfl
    rw [h0, henonDelayCoeff_zero, pow_zero, mul_one]
  | m + 1, hm => by
    rw [henonDelayCoeff_succ, abs_mul, pow_succ, ← mul_assoc, mul_comm (|a ⟨m, by omega⟩|)]
    exact mul_le_mul (abs_henonDelayCoeff_le_aux b ha m (by omega)) (ha _) (abs_nonneg _)
      (mul_nonneg (abs_nonneg b)
        (pow_nonneg (le_trans (abs_nonneg _) (ha ⟨m, by omega⟩)) m))

private lemma abs_henonDelayCoeff_le {n : ℕ} (b : ℝ) {aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (i : Fin n) :
    |henonDelayCoeff n b a i| ≤ |b| * aBound ^ i.val := by
  simpa using abs_henonDelayCoeff_le_aux b ha i.val i.isLt

/-- $\ell^1$ norm bound on `henonOrbitY` when $|x_m| \le \alpha'$ for all $m \in \mathbb{Z}$. -/
theorem l1Norm_henonOrbitY_le {n : ℕ} {b aBound α' : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hα' : 0 ≤ α')
    {x : ℤ → ℝ} (hx : ∀ m : ℤ, |x m| ≤ α') (k : ℤ) :
    Dynamics.l1Norm (henonOrbitY n b a x k) ≤ gammaVal α' b aBound := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hgeom : (∑ i : Fin n, aBound ^ i.val) ≤ 1 / (1 - aBound) := by
    have hsum_eq : (∑ i : Fin n, aBound ^ i.val) = ∑ i ∈ Finset.range n, aBound ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ aBound ^ i)]
    have hmul : (∑ i ∈ Finset.range n, aBound ^ i) * (1 - aBound) = 1 - aBound ^ n :=
      geom_sum_mul_neg aBound n
    have hle1 : 1 - aBound ^ n ≤ 1 := by linarith [pow_nonneg ha_nn n]
    rw [hsum_eq, le_div_iff₀ h1ma, hmul]
    exact hle1
  rw [Dynamics.l1Norm_def, gammaVal_def]
  calc ∑ i : Fin n, |henonOrbitY n b a x k i|
      = ∑ i : Fin n, |henonDelayCoeff n b a i| * |x (k - 1 - (i.val : ℤ))| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [henonOrbitY_apply, abs_mul]
    _ ≤ ∑ i : Fin n, (|b| * aBound ^ i.val) * α' := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (abs_henonDelayCoeff_le b ha i) (hx _) (abs_nonneg _)
          (mul_nonneg (abs_nonneg b) (pow_nonneg ha_nn i.val))
    _ = α' * |b| * ∑ i : Fin n, aBound ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ α' * |b| * (1 / (1 - aBound)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hα' (abs_nonneg b))
    _ = α' * |b| / (1 - aBound) := by ring

private noncomputable def horseshoeRadicand (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (x : ℤ → ℝ) (k : ℤ) : ℝ :=
  μ + ∑ i : Fin n, henonOrbitY n b a x k i - x (k + 1)

private noncomputable def horseshoeFixedOp (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (σ : ℤ → Fin 2) (x : ℤ → ℝ) (k : ℤ) : ℝ :=
  (if σ k = 0 then (-1 : ℝ) else 1) * Real.sqrt (horseshoeRadicand n μ b a x k)

private noncomputable def horseshoeCodeCube (μ b aBound : ℝ) (σ : ℤ → Fin 2) : Set (ℤ → ℝ) :=
  Set.pi Set.univ fun k ↦
    if σ k = 0 then horseshoeLeftInterval μ b aBound else horseshoeRightInterval μ b aBound

private lemma continuous_horseshoeFixedOp (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (σ : ℤ → Fin 2) : Continuous (horseshoeFixedOp n μ b a σ) := by
  refine continuous_pi fun k ↦ ?_
  refine continuous_const.mul (Real.continuous_sqrt.comp ?_)
  dsimp only [horseshoeRadicand]
  refine (continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)).sub
    (continuous_apply (k + 1))
  exact continuous_const.mul (continuous_apply _)

private lemma abs_le_of_mem_horseshoeCodeCube {μ b aBound : ℝ} (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    {σ : ℤ → Fin 2} {x : ℤ → ℝ} (hx : x ∈ horseshoeCodeCube μ b aBound σ) (m : ℤ) :
    |x m| ≤ horseshoeShrinkAlpha μ b aBound := by
  obtain ⟨hα'_pos, _, _, _, _, _, _, _, hδ_pos, hδ_lt_α', _⟩ :=
    horseshoe_shrink_bounds ha1 h_cond
  have hm := hx m trivial
  dsimp only at hm
  split_ifs at hm with h0
  · exact abs_le.mpr ⟨hm.1, hm.2.trans (by linarith)⟩
  · exact abs_le.mpr ⟨(by linarith : -horseshoeShrinkAlpha μ b aBound ≤
      horseshoeGapDelta μ b aBound).trans hm.1, hm.2⟩

private lemma horseshoeRadicand_bounds {n : ℕ} {μ b aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    {σ : ℤ → Fin 2} {x : ℤ → ℝ} (hx : x ∈ horseshoeCodeCube μ b aBound σ) (k : ℤ) :
    horseshoeGapDelta μ b aBound < Real.sqrt (horseshoeRadicand n μ b a x k) ∧
      Real.sqrt (horseshoeRadicand n μ b a x k) < horseshoeShrinkAlpha μ b aBound := by
  obtain ⟨hα'_pos, _, _, _, _, _, _, hup_lt, hδ_pos, _, hδ_sq⟩ :=
    horseshoe_shrink_bounds ha1 h_cond
  have h_abs := abs_le_of_mem_horseshoeCodeCube ha1 h_cond hx
  have hy_norm : Dynamics.l1Norm (henonOrbitY n b a x k) ≤ horseshoeShrinkGamma μ b aBound :=
    l1Norm_henonOrbitY_le ha ha_nn ha1 hα'_pos.le h_abs k
  have hsum := abs_le.mp ((abs_sum_le_l1Norm (henonOrbitY n b a x k)).trans hy_norm)
  have hx1 := abs_le.mp (h_abs (k + 1))
  have hrad_lo : horseshoeGapDelta μ b aBound ^ 2 < horseshoeRadicand n μ b a x k := by
    dsimp only [horseshoeRadicand]
    linarith
  have hrad_hi : horseshoeRadicand n μ b a x k < horseshoeShrinkAlpha μ b aBound ^ 2 := by
    dsimp only [horseshoeRadicand]
    linarith
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt hδ_pos.le]
    exact hrad_lo
  · rw [Real.sqrt_lt' hα'_pos]
    exact hrad_hi

private lemma mapsTo_horseshoeFixedOp {n : ℕ} {μ b aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    (σ : ℤ → Fin 2) :
    MapsTo (horseshoeFixedOp n μ b a σ)
      (horseshoeCodeCube μ b aBound σ) (horseshoeCodeCube μ b aBound σ) := by
  intro x hx k _
  obtain ⟨hlo, hhi⟩ := horseshoeRadicand_bounds ha ha_nn ha1 h_cond hx k
  dsimp only [horseshoeFixedOp]
  split_ifs with h0
  · simp only [horseshoeLeftInterval_def, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · simp only [horseshoeRightInterval_def, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

private lemma horseshoeCodeCube_nonempty {μ b aBound : ℝ} (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    (σ : ℤ → Fin 2) : (horseshoeCodeCube μ b aBound σ).Nonempty := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hδ_lt_α', _⟩ := horseshoe_shrink_bounds ha1 h_cond
  refine Set.univ_pi_nonempty_iff.mpr fun k ↦ ?_
  split_ifs
  · exact ⟨-horseshoeGapDelta μ b aBound, by linarith, le_rfl⟩
  · exact ⟨horseshoeGapDelta μ b aBound, le_rfl, hδ_lt_α'.le⟩

private lemma isCompact_horseshoeCodeCube (μ b aBound : ℝ) (σ : ℤ → Fin 2) :
    IsCompact (horseshoeCodeCube μ b aBound σ) := by
  refine isCompact_univ_pi fun k ↦ ?_
  split_ifs <;> exact isCompact_Icc

private lemma convex_horseshoeCodeCube (μ b aBound : ℝ) (σ : ℤ → Fin 2) :
    Convex ℝ (horseshoeCodeCube μ b aBound σ) := by
  refine convex_pi fun k _ ↦ ?_
  split_ifs <;> exact convex_Icc _ _

private lemma henonOrbit_of_isFixedPt {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    {σ : ℤ → Fin 2} {x : ℤ → ℝ} (hx : x ∈ horseshoeCodeCube μ b aBound σ)
    (hfp : Function.IsFixedPt (horseshoeFixedOp n μ b a σ) x) :
    let f : ℝ → ℝ := fun t ↦ μ - t ^ 2
    (∀ k : ℤ, henonMap n f b a (x k, henonOrbitY n b a x k) =
      (x (k + 1), henonOrbitY n b a x (k + 1))) ∧
    (∀ k : ℤ, (x k, henonOrbitY n b a x k) ∈
      if σ k = 0 then horseshoeLeftBox n μ b aBound else horseshoeRightBox n μ b aBound) := by
  intro f
  obtain ⟨hα'_pos, _, _, _, _, _, _, _, hδ_pos, _, _⟩ := horseshoe_shrink_bounds ha1 h_cond
  have h_abs := abs_le_of_mem_horseshoeCodeCube ha1 h_cond hx
  refine ⟨fun k ↦ Prod.ext ?_ (henonMap_snd_henonOrbitY f b a x k), fun k ↦ ?_⟩
  · have hrad_pos : 0 < horseshoeRadicand n μ b a x k := by
      have hlo := (horseshoeRadicand_bounds ha ha_nn ha1 h_cond hx k).1
      exact lt_of_le_of_lt (sq_nonneg _) ((Real.lt_sqrt hδ_pos.le).mp hlo)
    have hxk : x k = horseshoeFixedOp n μ b a σ x k := (congrFun hfp.eq k).symm
    have hsq : x k ^ 2 = horseshoeRadicand n μ b a x k := by
      rw [hxk, horseshoeFixedOp, mul_pow]
      have hsign : (if σ k = 0 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
      rw [hsign, one_mul, Real.sq_sqrt hrad_pos.le]
    rw [henonMap_fst]
    dsimp only [f]
    dsimp only [horseshoeRadicand] at hsq
    linarith
  · have hy_mem : henonOrbitY n b a x k ∈ horseshoeShrunkY n μ b aBound := by
      rw [mem_horseshoeShrunkY_iff, horseshoeShrinkGamma_def]
      exact l1Norm_henonOrbitY_le ha ha_nn ha1 hα'_pos.le h_abs k
    have hxk := hx k trivial
    dsimp only at hxk
    split_ifs at hxk ⊢
    · exact ⟨hxk, hy_mem⟩
    · exact ⟨hxk, hy_mem⟩

private lemma exists_horseshoe_orbit_of_itinerary {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    (σ : ℤ → Fin 2) :
    ∃ x : ℤ → ℝ,
      (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (x k, henonOrbitY n b a x k) =
        (x (k + 1), henonOrbitY n b a x (k + 1))) ∧
      (∀ k : ℤ, (x k, henonOrbitY n b a x k) ∈
        if σ k = 0 then horseshoeLeftBox n μ b aBound else horseshoeRightBox n μ b aBound) := by
  obtain ⟨x, hx, hfp⟩ := exists_isFixedPt_of_locallyConvexSpace
    (horseshoeCodeCube_nonempty ha1 h_cond σ) (isCompact_horseshoeCodeCube μ b aBound σ)
    (convex_horseshoeCodeCube μ b aBound σ) (continuous_horseshoeFixedOp n μ b a σ).continuousOn
    (mapsTo_horseshoeFixedOp ha ha_nn ha1 h_cond σ)
  exact ⟨x, henonOrbit_of_isFixedPt ha ha_nn ha1 h_cond hx hfp⟩

private lemma exists_horseshoe_periodic_orbit_of_itinerary {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    {p : ℕ} (σ : ℤ → Fin 2) (hσ : ∀ k : ℤ, σ (k + (p : ℤ)) = σ k) :
    ∃ x : ℤ → ℝ,
      (∀ k : ℤ, x (k + (p : ℤ)) = x k) ∧
      (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (x k, henonOrbitY n b a x k) =
        (x (k + 1), henonOrbitY n b a x (k + 1))) ∧
      (∀ k : ℤ, (x k, henonOrbitY n b a x k) ∈
        if σ k = 0 then horseshoeLeftBox n μ b aBound else horseshoeRightBox n μ b aBound) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hδ_lt_α', _⟩ := horseshoe_shrink_bounds ha1 h_cond
  let P : Set (ℤ → ℝ) := ⋂ k : ℤ, {x : ℤ → ℝ | x (k + (p : ℤ)) = x k}
  let K : Set (ℤ → ℝ) := horseshoeCodeCube μ b aBound σ ∩ P
  have hP_closed : IsClosed P :=
    isClosed_iInter fun k ↦ isClosed_eq (continuous_apply (k + (p : ℤ))) (continuous_apply k)
  have hP_conv : Convex ℝ P := by
    refine convex_iInter fun k x hx y hy u v _ _ _ ↦ ?_
    change x (k + (p : ℤ)) = x k at hx
    change y (k + (p : ℤ)) = y k at hy
    change u * x (k + (p : ℤ)) + v * y (k + (p : ℤ)) = u * x k + v * y k
    rw [hx, hy]
  have hK_ne : K.Nonempty := by
    let x₀ : ℤ → ℝ :=
      fun k ↦ if σ k = 0 then -horseshoeGapDelta μ b aBound else horseshoeGapDelta μ b aBound
    refine ⟨x₀, ⟨fun k _ ↦ ?_, Set.mem_iInter.mpr fun k ↦ ?_⟩⟩
    · dsimp only [x₀]
      split_ifs
      · exact ⟨by linarith, le_rfl⟩
      · exact ⟨le_rfl, hδ_lt_α'.le⟩
    · change (if σ (k + (p : ℤ)) = 0 then -horseshoeGapDelta μ b aBound else
          horseshoeGapDelta μ b aBound) =
        if σ k = 0 then -horseshoeGapDelta μ b aBound else horseshoeGapDelta μ b aBound
      rw [hσ k]
  have hK_cpt : IsCompact K := (isCompact_horseshoeCodeCube μ b aBound σ).inter_right hP_closed
  have hK_conv : Convex ℝ K := (convex_horseshoeCodeCube μ b aBound σ).inter hP_conv
  have hK_maps : MapsTo (horseshoeFixedOp n μ b a σ) K K := by
    intro x hx
    refine ⟨mapsTo_horseshoeFixedOp ha ha_nn ha1 h_cond σ hx.1, Set.mem_iInter.mpr fun k ↦ ?_⟩
    have hxP : ∀ m : ℤ, x (m + (p : ℤ)) = x m := fun m ↦ Set.mem_iInter.mp hx.2 m
    have hyP : henonOrbitY n b a x (k + (p : ℤ)) = henonOrbitY n b a x k := by
      ext i
      rw [henonOrbitY_apply, henonOrbitY_apply]
      have hidx : k + (p : ℤ) - 1 - (i.val : ℤ) = (k - 1 - (i.val : ℤ)) + (p : ℤ) := by omega
      rw [hidx, hxP]
    have hrad : horseshoeRadicand n μ b a x (k + (p : ℤ)) = horseshoeRadicand n μ b a x k := by
      dsimp only [horseshoeRadicand]
      have hx1 : x (k + (p : ℤ) + 1) = x (k + 1) := by
        rw [show k + (p : ℤ) + 1 = (k + 1) + (p : ℤ) by omega, hxP]
      rw [hyP, hx1]
    change horseshoeFixedOp n μ b a σ x (k + (p : ℤ)) = horseshoeFixedOp n μ b a σ x k
    rw [horseshoeFixedOp, horseshoeFixedOp, hσ k, hrad]
  obtain ⟨x, hxK, hfp⟩ := exists_isFixedPt_of_locallyConvexSpace
    hK_ne hK_cpt hK_conv (continuous_horseshoeFixedOp n μ b a σ).continuousOn hK_maps
  have hxP : ∀ k : ℤ, x (k + (p : ℤ)) = x k := fun k ↦ Set.mem_iInter.mp hxK.2 k
  obtain ⟨horb, hbox⟩ := henonOrbit_of_isFixedPt ha ha_nn ha1 h_cond hxK.1 hfp
  exact ⟨x, hxP, horb, hbox⟩

/-! ### Invariant horseshoe set, symbolic semiconjugacy, and Theorem 4 -/

/-- Maximal $T$-invariant Smale horseshoe set $\Lambda \subseteq Q_0 \cup Q_1$ consisting of all
points admitting a bi-infinite `henonMap`-orbit inside $Q_0 \cup Q_1$. -/
noncomputable def horseshoeInvariantSet (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | ∃ orb : ℤ → ℝ × (Fin n → ℝ),
    orb 0 = p ∧
    (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)) ∧
    (∀ k : ℤ, orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)}

/-- Definitional equality for `horseshoeInvariantSet`. -/
lemma horseshoeInvariantSet_def (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) :
    horseshoeInvariantSet n μ b a aBound =
      {p | ∃ orb : ℤ → ℝ × (Fin n → ℝ),
        orb 0 = p ∧
        (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)) ∧
        (∀ k : ℤ, orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)} :=
  rfl

/-- Membership characterization for `horseshoeInvariantSet`. -/
@[simp, grind =]
lemma mem_horseshoeInvariantSet_iff {n : ℕ} {μ b : ℝ} {a : Fin (n - 1) → ℝ}
    {aBound : ℝ} {p : ℝ × (Fin n → ℝ)} :
    p ∈ horseshoeInvariantSet n μ b a aBound ↔
      ∃ orb : ℤ → ℝ × (Fin n → ℝ),
        orb 0 = p ∧
        (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)) ∧
        (∀ k : ℤ, orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound) :=
  Iff.rfl

/-- Under $b \neq 0$, $a_{\mathrm{bd}} < 1$, and the horseshoe condition, the invariant set
$\Lambda$ lies strictly inside $D_\alpha = (-\alpha, \alpha) \times D_y$. -/
theorem horseshoeInvariantSet_subset_domainAlpha {n : ℕ} {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha1 : aBound < 1) (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    horseshoeInvariantSet n μ b a aBound ⊆
      domainAlpha n (-horseshoeAlpha μ b aBound) (horseshoeAlpha μ b aBound)
        (horseshoeGamma μ b aBound) := by
  obtain ⟨_, hα'_lt, _, _, _, hγ'_lt, _, _, _, _, _⟩ := horseshoe_shrink_bounds ha1 h_cond
  rintro p ⟨orb, horb0, _, hQ⟩
  have hp0 := hQ 0
  rw [horb0] at hp0
  rcases hp0 with ⟨hxL, hy⟩ | ⟨hxR, hy⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [hxL.1]
    · linarith [hxL.2]
    · exact lt_of_le_of_lt hy (hγ'_lt hb)
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [hxR.1]
    · linarith [hxR.2]
    · exact lt_of_le_of_lt hy (hγ'_lt hb)

private lemma isCompact_horseshoeOrbitSet (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) :
    IsCompact {orb : ℤ → ℝ × (Fin n → ℝ) |
      (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)) ∧
      (∀ k : ℤ, orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)} := by
  let Q := horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound
  have hQ_cpt : IsCompact Q :=
    (isCompact_Icc.prod (isCompact_horseshoeShrunkY n μ b aBound)).union
      (isCompact_Icc.prod (isCompact_horseshoeShrunkY n μ b aBound))
  have heq : {orb : ℤ → ℝ × (Fin n → ℝ) |
      (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)) ∧
      (∀ k : ℤ, orb k ∈ Q)} =
      (Set.pi Set.univ fun _ : ℤ ↦ Q) ∩
        ⋂ k : ℤ, {orb : ℤ → ℝ × (Fin n → ℝ) |
          henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)} := by
    ext orb
    simp [and_comm]
  rw [heq]
  refine (isCompact_univ_pi fun _ ↦ hQ_cpt).inter_right (isClosed_iInter fun k ↦ ?_)
  exact isClosed_eq
    ((continuous_henonMap (by fun_prop) b a).comp (continuous_apply k))
    (continuous_apply (k + 1))

/-- Compactness of `horseshoeInvariantSet`. -/
theorem isCompact_horseshoeInvariantSet (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) :
    IsCompact (horseshoeInvariantSet n μ b a aBound) := by
  have himg : horseshoeInvariantSet n μ b a aBound =
      (fun orb : ℤ → ℝ × (Fin n → ℝ) ↦ orb 0) ''
        {orb : ℤ → ℝ × (Fin n → ℝ) |
          (∀ k : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb k) = orb (k + 1)) ∧
          (∀ k : ℤ, orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)} := by
    ext p
    simp [horseshoeInvariantSet_def, and_comm]
  rw [himg]
  exact (isCompact_horseshoeOrbitSet n μ b a aBound).image (continuous_apply 0)

/-- Closedness of `horseshoeInvariantSet`. -/
theorem isClosed_horseshoeInvariantSet (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) :
    IsClosed (horseshoeInvariantSet n μ b a aBound) :=
  (isCompact_horseshoeInvariantSet n μ b a aBound).isClosed

/-- Forward invariance of `horseshoeInvariantSet` under `henonMap`. -/
theorem mapsTo_henonMap_horseshoeInvariantSet (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) :
    MapsTo (henonMap n (fun t ↦ μ - t ^ 2) b a)
      (horseshoeInvariantSet n μ b a aBound)
      (horseshoeInvariantSet n μ b a aBound) := by
  rintro p ⟨orb, rfl, horb, hQ⟩
  refine ⟨fun k ↦ orb (k + 1), ?_, fun k ↦ horb (k + 1), fun k ↦ hQ (k + 1)⟩
  simpa using (horb 0).symm

/-- Exact invariance $T(\Lambda) = \Lambda$ for `horseshoeInvariantSet`. -/
theorem image_henonMap_horseshoeInvariantSet (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) :
    henonMap n (fun t ↦ μ - t ^ 2) b a '' horseshoeInvariantSet n μ b a aBound =
      horseshoeInvariantSet n μ b a aBound := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact mapsTo_henonMap_horseshoeInvariantSet n μ b a aBound hq
  · rintro ⟨orb, rfl, horb, hQ⟩
    refine ⟨orb (-1), ⟨fun k ↦ orb (k - 1), ?_, fun k ↦ ?_, fun k ↦ hQ (k - 1)⟩, ?_⟩
    · simp
    · simpa [sub_add_eq_add_sub, add_comm] using horb (k - 1)
    · simpa using horb (-1)

private lemma henonOrbit_snd_eq_henonOrbitY_aux {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (orb : ℤ → ℝ × (Fin n → ℝ))
    (horb : ∀ k : ℤ, henonMap n f b a (orb k) = orb (k + 1)) :
    ∀ (m : ℕ) (hm : m < n) (k : ℤ),
      (orb k).2 ⟨m, hm⟩ = henonOrbitY n b a (fun t ↦ (orb t).1) k ⟨m, hm⟩
  | 0, hm, k => by
    have hk1 := congrArg Prod.snd (horb (k - 1))
    rw [sub_add_cancel] at hk1
    have h0 : (⟨0, hm⟩ : Fin n) = 0 := Fin.ext rfl
    rw [h0, ← hk1, henonMap_snd_zero, henonOrbitY_apply, henonDelayCoeff_zero]
    simp
  | m + 1, hm, k => by
    have hk1 := congrArg Prod.snd (horb (k - 1))
    rw [sub_add_cancel] at hk1
    have hsucc := congrFun hk1 ⟨m + 1, hm⟩
    rw [henonMap_snd_succ (i := ⟨m, by omega⟩)] at hsucc
    have ih := henonOrbit_snd_eq_henonOrbitY_aux f b a orb horb m (by omega) (k - 1)
    rw [← hsucc, ih, henonOrbitY_apply, henonOrbitY_apply, henonDelayCoeff_succ, mul_assoc]
    congr 2
    exact congrArg (fun t ↦ (orb t).1) (by dsimp only; omega)

private lemma henonOrbit_inj_step {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b : ℝ} (hb : b ≠ 0)
    (a : Fin (n - 1) → ℝ) (orb₁ orb₂ : ℤ → ℝ × (Fin n → ℝ))
    (h₁ : ∀ k : ℤ, henonMap n f b a (orb₁ k) = orb₁ (k + 1))
    (h₂ : ∀ k : ℤ, henonMap n f b a (orb₂ k) = orb₂ (k + 1))
    {k₁ k₂ : ℤ} (heq : henonMap n f b a (orb₁ k₁) = henonMap n f b a (orb₂ k₂)) :
    orb₁ k₁ = orb₂ k₂ := by
  have hx : (orb₁ k₁).1 = (orb₂ k₂).1 := by
    have h0 := congrFun (congrArg Prod.snd heq) 0
    rw [henonMap_snd_zero, henonMap_snd_zero] at h0
    exact mul_left_cancel₀ hb h0
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ henonDelayCoeff n b a i ≠ 0)
  have h0S : (0 : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [hb]⟩
  let i₀ : Fin n := S.max' ⟨0, h0S⟩
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hi₀_ne : henonDelayCoeff n b a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hy_ne : ∀ j : Fin n, j ≠ i₀ → (orb₁ k₁).2 j = (orb₂ k₂).2 j := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hj_lt : j.val < i₀.val := hlt
      have ha_j : a ⟨j.val, by have := i₀.isLt; omega⟩ ≠ 0 := by
        intro ha0
        apply hi₀_ne
        rw [henonDelayCoeff_def]
        have hprod0 : (∏ l : Fin i₀.val, a ⟨l.val, by have := i₀.isLt; omega⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨j.val, hj_lt⟩ : Fin i₀.val)) ha0
        rw [hprod0, mul_zero]
      have hs := congrFun (congrArg Prod.snd heq) ⟨j.val + 1, by have := i₀.isLt; omega⟩
      rw [henonMap_snd_succ (i := ⟨j.val, by have := i₀.isLt; omega⟩),
        henonMap_snd_succ (i := ⟨j.val, by have := i₀.isLt; omega⟩)] at hs
      exact mul_left_cancel₀ ha_j hs
    · have hj_not : j ∉ S := fun hjS ↦ not_lt_of_ge (Finset.le_max' S j hjS) hgt
      have hq0 : henonDelayCoeff n b a j = 0 := by
        by_contra hne
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have hj1 := henonOrbit_snd_eq_henonOrbitY_aux f b a orb₁ h₁ j.val j.isLt k₁
      have hj2 := henonOrbit_snd_eq_henonOrbitY_aux f b a orb₂ h₂ j.val j.isLt k₂
      have hj_eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.ext rfl
      rw [hj_eq, henonOrbitY_apply, hq0, zero_mul] at hj1 hj2
      rw [hj1, hj2]
  refine Prod.ext hx (funext fun j ↦ ?_)
  by_cases hj : j = i₀
  · rw [hj]
    have hfst := congrArg Prod.fst heq
    rw [henonMap_fst, henonMap_fst, hx] at hfst
    have hsum : ∑ r : Fin n, (orb₁ k₁).2 r = ∑ r : Fin n, (orb₂ k₂).2 r :=
      add_left_cancel hfst
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum
    have herase :
        (∑ r ∈ Finset.univ.erase i₀, (orb₁ k₁).2 r) =
          ∑ r ∈ Finset.univ.erase i₀, (orb₂ k₂).2 r :=
      Finset.sum_congr rfl fun r hr ↦ hy_ne r (Finset.mem_erase.mp hr).1
    rw [herase] at hsum
    exact add_right_cancel hsum
  · exact hy_ne j hj

private lemma henonOrbit_unique {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b : ℝ} (hb : b ≠ 0)
    (a : Fin (n - 1) → ℝ) (orb₁ orb₂ : ℤ → ℝ × (Fin n → ℝ))
    (h₁ : ∀ k : ℤ, henonMap n f b a (orb₁ k) = orb₁ (k + 1))
    (h₂ : ∀ k : ℤ, henonMap n f b a (orb₂ k) = orb₂ (k + 1))
    (h0 : orb₁ 0 = orb₂ 0) :
    orb₁ = orb₂ := by
  funext k
  induction k using Int.induction_on with
  | zero => exact h0
  | succ m ih =>
    have hstep := congrArg (henonMap n f b a) ih
    rwa [h₁ (m : ℤ), h₂ (m : ℤ)] at hstep
  | pred m ih =>
    have hstep : henonMap n f b a (orb₁ (-(m : ℤ) - 1)) =
        henonMap n f b a (orb₂ (-(m : ℤ) - 1)) := by
      rw [h₁ (-(m : ℤ) - 1), h₂ (-(m : ℤ) - 1)]
      simpa [sub_add_cancel] using ih
    exact henonOrbit_inj_step f hb a orb₁ orb₂ h₁ h₂ hstep

/-- Bijectivity of `henonMap` restricted to `horseshoeInvariantSet` when $b \neq 0$. -/
lemma henonMap_horseshoeInvariantSet_bijective (n : ℕ) [NeZero n] (μ b : ℝ)
    (a : Fin (n - 1) → ℝ) (aBound : ℝ) (hb : b ≠ 0) :
    Function.Bijective (fun p : horseshoeInvariantSet n μ b a aBound ↦
      (⟨henonMap n (fun t ↦ μ - t ^ 2) b a p.1,
        mapsTo_henonMap_horseshoeInvariantSet n μ b a aBound p.2⟩ :
        horseshoeInvariantSet n μ b a aBound)) := by
  refine ⟨fun p₁ p₂ heq ↦ ?_, fun p ↦ ?_⟩
  · rcases p₁.2 with ⟨orb₁, horb₁0, horb₁, _⟩
    rcases p₂.2 with ⟨orb₂, horb₂0, horb₂, _⟩
    have hmap : henonMap n (fun t ↦ μ - t ^ 2) b a (orb₁ 0) =
        henonMap n (fun t ↦ μ - t ^ 2) b a (orb₂ 0) := by
      rw [horb₁0, horb₂0]
      exact congrArg Subtype.val heq
    exact Subtype.ext (horb₁0 ▸ horb₂0 ▸
      henonOrbit_inj_step (fun t ↦ μ - t ^ 2) hb a orb₁ orb₂ horb₁ horb₂ hmap)
  · have hp : p.1 ∈ henonMap n (fun t ↦ μ - t ^ 2) b a ''
        horseshoeInvariantSet n μ b a aBound := by
      rw [image_henonMap_horseshoeInvariantSet]
      exact p.2
    rcases hp with ⟨q, hq, hTq⟩
    exact ⟨⟨q, hq⟩, Subtype.ext hTq⟩

/-- Restricted self-homeomorphism $T|_\Lambda : \Lambda \simeq_t \Lambda$ on the invariant
horseshoe set when $b \neq 0$. -/
noncomputable def horseshoeRestrictHomeomorph (n : ℕ) [NeZero n] (μ b : ℝ)
    (a : Fin (n - 1) → ℝ) (aBound : ℝ) (hb : b ≠ 0) :
    horseshoeInvariantSet n μ b a aBound ≃ₜ horseshoeInvariantSet n μ b a aBound :=
  let _ : CompactSpace (horseshoeInvariantSet n μ b a aBound) :=
    isCompact_iff_compactSpace.mp (isCompact_horseshoeInvariantSet n μ b a aBound)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (henonMap_horseshoeInvariantSet_bijective n μ b a aBound hb))
    (((continuous_henonMap (by fun_prop) b a).comp continuous_subtype_val).subtype_mk _)

/-- Forward evaluation of `horseshoeRestrictHomeomorph`. -/
@[simp, grind =]
lemma horseshoeRestrictHomeomorph_apply (n : ℕ) [NeZero n] (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) (hb : b ≠ 0) (p : horseshoeInvariantSet n μ b a aBound) :
    (horseshoeRestrictHomeomorph n μ b a aBound hb p : ℝ × (Fin n → ℝ)) =
      henonMap n (fun t ↦ μ - t ^ 2) b a p.1 :=
  rfl

/-- Inverse evaluation identity for `horseshoeRestrictHomeomorph`. -/
@[simp, grind =]
lemma henonMap_horseshoeRestrictHomeomorph_symm (n : ℕ) [NeZero n] (μ b : ℝ)
    (a : Fin (n - 1) → ℝ) (aBound : ℝ) (hb : b ≠ 0)
    (p : horseshoeInvariantSet n μ b a aBound) :
    henonMap n (fun t ↦ μ - t ^ 2) b a
        ((horseshoeRestrictHomeomorph n μ b a aBound hb).symm p : ℝ × (Fin n → ℝ)) =
      p.1 :=
  congrArg Subtype.val ((horseshoeRestrictHomeomorph n μ b a aBound hb).apply_symm_apply p)

/-- Two-sided symbolic itinerary map $\pi(p)_k \in \{0, 1\}$ recording whether $(T^k p)_1 < 0$
along the unique bi-infinite orbit of $p \in \Lambda$ in $Q_0 \cup Q_1$. -/
noncomputable def horseshoeCoding (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ) (aBound : ℝ)
    (p : ℝ × (Fin n → ℝ)) (k : ℤ) : Fin 2 :=
  if (Classical.epsilon (fun orb : ℤ → ℝ × (Fin n → ℝ) ↦
    orb 0 = p ∧
    (∀ m : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb m) = orb (m + 1)) ∧
    (∀ m : ℤ, orb m ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)) k).1 < 0
  then 0 else 1

/-- Definitional equality for `horseshoeCoding`. -/
lemma horseshoeCoding_def (n : ℕ) (μ b : ℝ) (a : Fin (n - 1) → ℝ) (aBound : ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    horseshoeCoding n μ b a aBound p = fun k ↦
      if (Classical.epsilon (fun orb : ℤ → ℝ × (Fin n → ℝ) ↦
        orb 0 = p ∧
        (∀ m : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb m) = orb (m + 1)) ∧
        (∀ m : ℤ, orb m ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)) k).1 < 0
      then 0 else 1 :=
  rfl

private lemma horseshoeCoding_eq_of_orbit {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (hb : b ≠ 0) {orb : ℤ → ℝ × (Fin n → ℝ)}
    (horb : ∀ m : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb m) = orb (m + 1))
    (hq : ∀ m : ℤ, orb m ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)
    (k : ℤ) :
    horseshoeCoding n μ b a aBound (orb 0) k = if (orb k).1 < 0 then 0 else 1 := by
  let P : (ℤ → ℝ × (Fin n → ℝ)) → Prop := fun o ↦
    o 0 = orb 0 ∧
    (∀ m : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (o m) = o (m + 1)) ∧
    (∀ m : ℤ, o m ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)
  have hex : ∃ o, P o := ⟨orb, rfl, horb, hq⟩
  obtain ⟨h0, horb', _⟩ := Classical.epsilon_spec hex
  have heq : Classical.epsilon P = orb :=
    henonOrbit_unique (fun t ↦ μ - t ^ 2) hb a (Classical.epsilon P) orb horb' horb h0
  dsimp only [horseshoeCoding]
  change (if (Classical.epsilon P k).1 < 0 then 0 else 1) = if (orb k).1 < 0 then 0 else 1
  rw [heq]

/-- Continuity of `horseshoeCoding` on `horseshoeInvariantSet` into the product topology on
$\mathbb{Z} \to \mathrm{Fin}\ 2$. -/
theorem continuous_horseshoeCoding {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha1 : aBound < 1) (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    Continuous (fun p : horseshoeInvariantSet n μ b a aBound ↦
      horseshoeCoding n μ b a aBound p.1) := by
  obtain ⟨_, _, _, _, _, _, _, _, hδ_pos, _, _⟩ := horseshoe_shrink_bounds ha1 h_cond
  let OrbSet : Set (ℤ → ℝ × (Fin n → ℝ)) :=
    {orb | (∀ m : ℤ, henonMap n (fun t ↦ μ - t ^ 2) b a (orb m) = orb (m + 1)) ∧
      (∀ m : ℤ, orb m ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound)}
  let eval0 : OrbSet → horseshoeInvariantSet n μ b a aBound :=
    fun orb ↦ ⟨orb.1 0, orb.1, rfl, orb.2.1, orb.2.2⟩
  have heval0_cont : Continuous eval0 :=
    ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
  have heval0_bij : Function.Bijective eval0 := by
    refine ⟨fun o₁ o₂ heq ↦ ?_, fun p ↦ ?_⟩
    · have h0 : o₁.1 0 = o₂.1 0 := congrArg Subtype.val heq
      exact Subtype.ext
        (henonOrbit_unique (fun t ↦ μ - t ^ 2) hb a o₁.1 o₂.1 o₁.2.1 o₂.2.1 h0)
    · rcases p.2 with ⟨orb, horb0, horb, hQ⟩
      exact ⟨⟨orb, horb, hQ⟩, Subtype.ext horb0⟩
  let _ : CompactSpace OrbSet :=
    isCompact_iff_compactSpace.mp (isCompact_horseshoeOrbitSet n μ b a aBound)
  let e : OrbSet ≃ₜ horseshoeInvariantSet n μ b a aBound :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eval0 heval0_bij) heval0_cont
  have hcode_eq : (fun p : horseshoeInvariantSet n μ b a aBound ↦
      horseshoeCoding n μ b a aBound p.1) =
      (fun orb : OrbSet ↦ fun k : ℤ ↦ if (orb.1 k).1 < 0 then 0 else 1) ∘ e.symm := by
    funext p k
    have hp0 : (e.symm p).1 0 = p.1 := congrArg Subtype.val (e.apply_symm_apply p)
    rw [Function.comp_apply, ← hp0]
    exact horseshoeCoding_eq_of_orbit hb (e.symm p).2.1 (e.symm p).2.2 k
  rw [hcode_eq]
  refine Continuous.comp (continuous_pi fun k ↦ ?_) e.symm.continuous
  let coord : OrbSet → ℝ := fun orb ↦ (orb.1 k).1
  have hcoord : Continuous coord :=
    continuous_fst.comp ((continuous_apply k).comp continuous_subtype_val)
  rw [continuous_discrete_rng]
  intro c
  have hne0 : ∀ orb : OrbSet, coord orb ≠ 0 := fun orb ↦ by
    rcases orb.2.2 k with ⟨hxL, _⟩ | ⟨hxR, _⟩
    · linarith [hxL.2]
    · linarith [hxR.1]
  fin_cases c
  · change IsOpen ((fun orb : OrbSet ↦ (if (orb.1 k).1 < 0 then (0 : Fin 2) else 1)) ⁻¹'
      {(0 : Fin 2)})
    rw [show ((fun orb : OrbSet ↦ (if (orb.1 k).1 < 0 then (0 : Fin 2) else 1)) ⁻¹'
        {(0 : Fin 2)}) = coord ⁻¹' Set.Iio 0 by
      ext orb; simp only [Set.mem_preimage, Set.mem_singleton_iff, coord]
      split_ifs with hlt
      · exact ⟨fun _ ↦ hlt, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hlt⟩]
    exact isOpen_Iio.preimage hcoord
  · change IsOpen ((fun orb : OrbSet ↦ (if (orb.1 k).1 < 0 then (0 : Fin 2) else 1)) ⁻¹'
      {(1 : Fin 2)})
    rw [show ((fun orb : OrbSet ↦ (if (orb.1 k).1 < 0 then (0 : Fin 2) else 1)) ⁻¹'
        {(1 : Fin 2)}) = coord ⁻¹' Set.Ioi 0 by
      ext orb; simp only [Set.mem_preimage, Set.mem_singleton_iff, coord]
      split_ifs with hlt
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (Set.mem_Ioi.mp h) (not_lt.mpr hlt.le)⟩
      · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp hlt) (hne0 orb).symm, fun _ ↦ rfl⟩]
    exact isOpen_Ioi.preimage hcoord

/-- Semiconjugacy between `horseshoeRestrictHomeomorph` and `Dynamics.twoSidedShift (Fin 2)` via
`horseshoeCoding`. -/
theorem semiconj_horseshoeCoding (n : ℕ) [NeZero n] (μ b : ℝ) (a : Fin (n - 1) → ℝ)
    (aBound : ℝ) (hb : b ≠ 0) :
    Function.Semiconj
      (fun p : horseshoeInvariantSet n μ b a aBound ↦ horseshoeCoding n μ b a aBound p.1)
      (horseshoeRestrictHomeomorph n μ b a aBound hb)
      (Dynamics.twoSidedShift (Fin 2)) := by
  intro p
  rcases p.2 with ⟨orb, horb0, horb, hQ⟩
  funext k
  have hTp : (horseshoeRestrictHomeomorph n μ b a aBound hb p : ℝ × (Fin n → ℝ)) = orb 1 := by
    rw [horseshoeRestrictHomeomorph_apply, ← horb0]
    exact horb 0
  dsimp only [Function.comp_apply]
  rw [Dynamics.twoSidedShift_apply, hTp]
  have hlhs := horseshoeCoding_eq_of_orbit hb (fun k ↦ horb (k + 1)) (fun k ↦ hQ (k + 1)) k
  have hrhs := horseshoeCoding_eq_of_orbit hb horb hQ (k + 1)
  rw [horb0] at hrhs
  exact hlhs.trans (by simpa [add_comm] using hrhs.symm)

private lemma iterate_henonMap_eq_orbit_nat {n : ℕ} (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (orb : ℤ → ℝ × (Fin n → ℝ)) (horb : ∀ k : ℤ, henonMap n f b a (orb k) = orb (k + 1)) :
    ∀ m : ℕ, (henonMap n f b a)^[m] (orb 0) = orb m
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_henonMap_eq_orbit_nat f b a orb horb m, horb m]
    congr 1

/-- Surjectivity of `horseshoeCoding` on `horseshoeInvariantSet` onto `ℤ → Fin 2`. -/
theorem surjective_horseshoeCoding {n : ℕ} [NeZero n] {μ b aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    Function.Surjective (fun p : horseshoeInvariantSet n μ b a aBound ↦
      horseshoeCoding n μ b a aBound p.1) := by
  obtain ⟨_, _, _, _, _, _, _, _, hδ_pos, _, _⟩ := horseshoe_shrink_bounds ha1 h_cond
  intro σ
  obtain ⟨x, horb, hbox⟩ := exists_horseshoe_orbit_of_itinerary ha ha_nn ha1 h_cond σ
  let orb : ℤ → ℝ × (Fin n → ℝ) := fun k ↦ (x k, henonOrbitY n b a x k)
  have hQ : ∀ k : ℤ,
      orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound := fun k ↦ by
    have hbk := hbox k
    split_ifs at hbk
    · exact Or.inl hbk
    · exact Or.inr hbk
  have hp0_mem : orb 0 ∈ horseshoeInvariantSet n μ b a aBound := ⟨orb, rfl, horb, hQ⟩
  refine ⟨⟨orb 0, hp0_mem⟩, funext fun k ↦ ?_⟩
  dsimp only
  rw [horseshoeCoding_eq_of_orbit hb horb hQ k]
  have hbk := hbox k
  by_cases hσk : σ k = 0
  · simp only [hσk, ↓reduceIte] at hbk
    have hlt : (orb k).1 < 0 := lt_of_le_of_lt hbk.1.2 (neg_lt_zero.mpr hδ_pos)
    dsimp only [orb] at hlt
    simp [hlt, hσk]
  · have hσ1 : σ k = 1 :=
      Fin.ext (by have := (σ k).isLt; have : (σ k).val ≠ 0 := fun h ↦ hσk (Fin.ext h); omega)
    simp only [hσk, ↓reduceIte] at hbk
    have hgt : 0 < (orb k).1 := lt_of_lt_of_le hδ_pos hbk.1.1
    dsimp only [orb] at hgt
    simp [not_lt.mpr hgt.le, hσ1]

/-- Nonemptiness of `horseshoeInvariantSet`. -/
theorem nonempty_horseshoeInvariantSet {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    (horseshoeInvariantSet n μ b a aBound).Nonempty := by
  obtain ⟨p, _⟩ := surjective_horseshoeCoding ha ha_nn ha1 hb h_cond (fun _ ↦ 0)
  exact ⟨p.1, p.2⟩

/-- Lifting of periodic itineraries of `Dynamics.twoSidedShift (Fin 2)` to periodic points of $T$
inside `horseshoeInvariantSet`. -/
theorem exists_isPeriodicPt_horseshoeInvariantSet {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound)
    {p : ℕ} {σ : ℤ → Fin 2}
    (hσ : Function.IsPeriodicPt (⇑(Dynamics.twoSidedShift (Fin 2))) p σ) :
    ∃ q ∈ horseshoeInvariantSet n μ b a aBound,
      Function.IsPeriodicPt (henonMap n (fun t ↦ μ - t ^ 2) b a) p q ∧
      horseshoeCoding n μ b a aBound q = σ := by
  obtain ⟨_, _, _, _, _, _, _, _, hδ_pos, _, _⟩ := horseshoe_shrink_bounds ha1 h_cond
  have hσ_per : ∀ k : ℤ, σ (k + (p : ℤ)) = σ k := fun k ↦ by
    have heq := congrFun hσ.eq k
    rwa [Dynamics.twoSidedShift_iterate_apply] at heq
  obtain ⟨x, hx_per, horb, hbox⟩ :=
    exists_horseshoe_periodic_orbit_of_itinerary ha ha_nn ha1 h_cond σ hσ_per
  let orb : ℤ → ℝ × (Fin n → ℝ) := fun k ↦ (x k, henonOrbitY n b a x k)
  have hQ : ∀ k : ℤ,
      orb k ∈ horseshoeLeftBox n μ b aBound ∪ horseshoeRightBox n μ b aBound := fun k ↦ by
    have hbk := hbox k
    split_ifs at hbk
    · exact Or.inl hbk
    · exact Or.inr hbk
  have hp0_mem : orb 0 ∈ horseshoeInvariantSet n μ b a aBound := ⟨orb, rfl, horb, hQ⟩
  have hq_per : Function.IsPeriodicPt (henonMap n (fun t ↦ μ - t ^ 2) b a) p (orb 0) := by
    change (henonMap n (fun t ↦ μ - t ^ 2) b a)^[p] (orb 0) = orb 0
    rw [iterate_henonMap_eq_orbit_nat _ b a orb horb p]
    apply Prod.ext
    · simpa using hx_per 0
    · ext i
      dsimp only [orb]
      rw [henonOrbitY_apply, henonOrbitY_apply]
      have hidx : (p : ℤ) - 1 - (i.val : ℤ) = (0 - 1 - (i.val : ℤ)) + (p : ℤ) := by omega
      rw [hidx, hx_per]
  have hq_code : horseshoeCoding n μ b a aBound (orb 0) = σ := by
    ext k
    rw [horseshoeCoding_eq_of_orbit hb horb hQ k]
    have hbk := hbox k
    by_cases hσk : σ k = 0
    · simp only [hσk, ↓reduceIte] at hbk
      have hlt : (orb k).1 < 0 := lt_of_le_of_lt hbk.1.2 (neg_lt_zero.mpr hδ_pos)
      dsimp only [orb] at hlt
      simp [hlt, hσk]
    · have hσ1 : σ k = 1 :=
        Fin.ext (by have := (σ k).isLt; have : (σ k).val ≠ 0 := fun h ↦ hσk (Fin.ext h); omega)
      simp only [hσk, ↓reduceIte] at hbk
      have hgt : 0 < (orb k).1 := lt_of_lt_of_le hδ_pos hbk.1.1
      dsimp only [orb] at hgt
      simp [not_lt.mpr hgt.le, hσ1]
  exact ⟨orb 0, hp0_mem, hq_per, hq_code⟩

/-- Infinitely many distinct periodic points in `horseshoeInvariantSet`. -/
theorem infinite_periodicPts_horseshoeInvariantSet {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    {q ∈ horseshoeInvariantSet n μ b a aBound |
      ∃ p : ℕ, 0 < p ∧
        Function.IsPeriodicPt (henonMap n (fun t ↦ μ - t ^ 2) b a) p q}.Infinite := by
  let σ : ℕ → ℤ → Fin 2 := fun m k ↦ if k % ((m + 1 : ℕ) : ℤ) = 0 then 1 else 0
  have hσ_per : ∀ m : ℕ,
      Function.IsPeriodicPt (⇑(Dynamics.twoSidedShift (Fin 2))) (m + 1) (σ m) := by
    intro m
    ext k
    rw [Dynamics.twoSidedShift_iterate_apply]
    dsimp only [σ]
    rw [Int.add_emod_right]
  have hwitness : ∀ m : ℕ, ∃ q ∈ horseshoeInvariantSet n μ b a aBound,
      Function.IsPeriodicPt (henonMap n (fun t ↦ μ - t ^ 2) b a) (m + 1) q ∧
      horseshoeCoding n μ b a aBound q = σ m :=
    fun m ↦ exists_isPeriodicPt_horseshoeInvariantSet ha ha_nn ha1 hb h_cond (hσ_per m)
  choose q hq_mem hq_per hq_code using hwitness
  refine Set.infinite_of_injective_forall_mem (f := q) ?_ fun m ↦ ⟨hq_mem m, m + 1, Nat.succ_pos m,
    hq_per m⟩
  intro m₁ m₂ heq
  have hcode : σ m₁ = σ m₂ := by rw [← hq_code m₁, ← hq_code m₂, heq]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := congrFun hcode ((m₁ + 1 : ℕ) : ℤ)
    dsimp only [σ] at h1
    have hm1 : ((m₁ + 1 : ℕ) : ℤ) % ((m₁ + 1 : ℕ) : ℤ) = 0 := Int.emod_self
    have hm2 : ((m₁ + 1 : ℕ) : ℤ) % ((m₂ + 1 : ℕ) : ℤ) ≠ 0 := by
      have h12 : (0 : ℤ) < (m₁ + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m₁)
      have hltz : ((m₁ + 1 : ℕ) : ℤ) < ((m₂ + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_lt_succ hlt
      rw [Int.emod_eq_of_lt h12.le hltz]
      exact h12.ne'
    simp only [hm1, ↓reduceIte, hm2] at h1
    exact absurd h1 (by decide)
  · have h1 := congrFun hcode ((m₂ + 1 : ℕ) : ℤ)
    dsimp only [σ] at h1
    have hm2 : ((m₂ + 1 : ℕ) : ℤ) % ((m₂ + 1 : ℕ) : ℤ) = 0 := Int.emod_self
    have hm1 : ((m₂ + 1 : ℕ) : ℤ) % ((m₁ + 1 : ℕ) : ℤ) ≠ 0 := by
      have h21 : (0 : ℤ) < (m₂ + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m₂)
      have hltz : ((m₂ + 1 : ℕ) : ℤ) < ((m₁ + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_lt_succ hlt
      rw [Int.emod_eq_of_lt h21.le hltz]
      exact h21.ne'
    simp only [hm1, ↓reduceIte, hm2] at h1
    exact absurd h1 (by decide)

/-- Smale horseshoe for the multidimensional Hénon map: for $f(x) = \mu - x^2$,
$0 \le a_{\mathrm{bd}} < 1$ with $|a_i| \le a_{\mathrm{bd}}$, $b \neq 0$, and
$\sqrt{2(\mu + \gamma)} < \alpha = \mu - \gamma$, the invariant set
$\Lambda = \mathrm{horseshoeInvariantSet} \subseteq D_\alpha$ is nonempty, compact, and
$T$-invariant, its restricted homeomorphism $T|_\Lambda : \Lambda \simeq_t \Lambda$ is continuously
and surjectively semiconjugate via $\pi$ to `Dynamics.twoSidedShift (Fin 2)`, every periodic
symbol sequence lifts to a periodic point in $\Lambda$, and $\Lambda$ contains infinitely many
periodic points. -/
theorem theorem_4_smale_horseshoe {n : ℕ} [NeZero n] {μ b aBound : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hb : b ≠ 0)
    (h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound) :
    let Λ := horseshoeInvariantSet n μ b a aBound
    let T_Λ := horseshoeRestrictHomeomorph n μ b a aBound hb
    let π : Λ → (ℤ → Fin 2) := fun p ↦ horseshoeCoding n μ b a aBound p.1
    Λ ⊆ domainAlpha n (-horseshoeAlpha μ b aBound) (horseshoeAlpha μ b aBound)
        (horseshoeGamma μ b aBound) ∧
      IsCompact Λ ∧
      Λ.Nonempty ∧
      henonMap n (fun t ↦ μ - t ^ 2) b a '' Λ = Λ ∧
      Continuous π ∧
      Function.Surjective π ∧
      Function.Semiconj π ⇑T_Λ ⇑(Dynamics.twoSidedShift (Fin 2)) ∧
      (∀ {p : ℕ} {σ : ℤ → Fin 2},
        Function.IsPeriodicPt (⇑(Dynamics.twoSidedShift (Fin 2))) p σ →
        ∃ q ∈ Λ, Function.IsPeriodicPt (henonMap n (fun t ↦ μ - t ^ 2) b a) p q ∧
          horseshoeCoding n μ b a aBound q = σ) ∧
      {q ∈ Λ | ∃ p : ℕ, 0 < p ∧
        Function.IsPeriodicPt (henonMap n (fun t ↦ μ - t ^ 2) b a) p q}.Infinite :=
  ⟨horseshoeInvariantSet_subset_domainAlpha ha1 hb h_cond,
    isCompact_horseshoeInvariantSet n μ b a aBound,
    nonempty_horseshoeInvariantSet ha ha_nn ha1 hb h_cond,
    image_henonMap_horseshoeInvariantSet n μ b a aBound,
    continuous_horseshoeCoding ha1 hb h_cond,
    surjective_horseshoeCoding ha ha_nn ha1 hb h_cond,
    semiconj_horseshoeCoding n μ b a aBound hb,
    fun hσ ↦ exists_isPeriodicPt_horseshoeInvariantSet ha ha_nn ha1 hb h_cond hσ,
    infinite_periodicPts_horseshoeInvariantSet ha ha_nn ha1 hb h_cond⟩

/-! ### Non-degenerate 3-D benchmark witness -/

/-- Non-degenerate 3-D ($n = 2$) benchmark witness verifying joint satisfiability of all hypotheses
of `theorem_4_smale_horseshoe` (along with $|b| < 1$ and $|a_i| < a_{\mathrm{bd}} < 1$) at
$\mu = 4$, $b = 1/8$, $a_0 = 1/4$, and $a_{\mathrm{bd}} = 1/2$, where $\gamma = 4/5$,
$\alpha = 16/5$, and $2(\mu + \gamma) = 48/5 < 256/25 = \alpha^2$. -/
theorem henon3d_horseshoe_witness :
    let μ : ℝ := 4
    let b : ℝ := 1 / 8
    let aBound : ℝ := 1 / 2
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let hb : b ≠ 0 := by norm_num
    let Λ := horseshoeInvariantSet 2 μ b a aBound
    let T_Λ := horseshoeRestrictHomeomorph 2 μ b a aBound hb
    let π : Λ → (ℤ → Fin 2) := fun p ↦ horseshoeCoding 2 μ b a aBound p.1
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧
      horseshoeGamma μ b aBound = 4 / 5 ∧
      horseshoeAlpha μ b aBound = 16 / 5 ∧
      Λ ⊆ domainAlpha 2 (-(16 / 5)) (16 / 5) (4 / 5) ∧
      IsCompact Λ ∧ Λ.Nonempty ∧
      Continuous π ∧ Function.Surjective π ∧
      Function.Semiconj π ⇑T_Λ ⇑(Dynamics.twoSidedShift (Fin 2)) ∧
      {q ∈ Λ | ∃ p : ℕ, 0 < p ∧
        Function.IsPeriodicPt (henonMap 2 (fun t ↦ μ - t ^ 2) b a) p q}.Infinite := by
  have ha : ∀ i : Fin 1, |((fun _ : Fin 1 ↦ (1 / 4 : ℝ)) i)| ≤ (1 / 2 : ℝ) :=
    fun _ ↦ by norm_num
  have ha_lt : ∀ i : Fin 1, |((fun _ : Fin 1 ↦ (1 / 4 : ℝ)) i)| < (1 / 2 : ℝ) :=
    fun _ ↦ by norm_num
  have ha_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hb : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hγ : horseshoeGamma 4 (1 / 8) (1 / 2) = 4 / 5 := by
    rw [horseshoeGamma_def]
    norm_num
  have hα : horseshoeAlpha 4 (1 / 8) (1 / 2) = 16 / 5 := by
    rw [horseshoeAlpha_def]
    norm_num
  have h_cond : Real.sqrt (2 * (4 + horseshoeGamma 4 (1 / 8) (1 / 2))) <
      horseshoeAlpha 4 (1 / 8) (1 / 2) := by
    rw [hγ, hα, Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨hsub, hcpt, hne, _, hcont, hsurj, hsemi, _, hinf⟩ :=
    theorem_4_smale_horseshoe (n := 2) ha ha_nn ha1 hb h_cond
  refine ⟨by norm_num, ha_lt, hγ, hα, ?_, hcpt, hne, hcont, hsurj, hsemi, hinf⟩
  simpa only [hγ, hα] using hsub

end Papers.arxiv_2212_06672
