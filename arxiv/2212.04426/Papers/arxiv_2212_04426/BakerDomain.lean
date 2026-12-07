module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2212_04426.EssentialSingularity

import Mathlib.Analysis.Convex.Topology

/-!
# Construction of the Baker Domain for the Transcendental Skew-Product $F$

This module formalizes the forward-invariant domains $L_\alpha$ and $L$, the iterate growth
bounds, the telescoping coordinate-difference formula, the locally uniform convergence of
iterates on $L$ and on the Baker domain $U$, Theorem 1 (`\label{T1}`), and the absorbing union
$A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$ from Ramanpreet Kaur, *Baker domain for a
transcendental skew-product* (`arXiv:2212.04426v2`, Section 1 Theorem 1, lines 69--71, and
Section 2, lines 83--116), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.invariantSlice`, `Papers.arxiv_2212_04426.invariantSet`,
  `Papers.arxiv_2212_04426.rightQuadrant`: the domains $L_\alpha$, $L = \bigcup_{\alpha > 1}
  L_\alpha$, and $\{\mathrm{Re}\,z > 1,\; \mathrm{Re}\,w > 1\}$, together with openness,
  convexity, connectedness, and forward invariance under `skewMap`.
* `Papers.arxiv_2212_04426.re_snd_iterate_gt`, `Papers.arxiv_2212_04426.re_fst_iterate_gt`,
  `Papers.arxiv_2212_04426.eventually_norm_iterate_ge_on_isCompact`,
  `Papers.arxiv_2212_04426.coord_diff_iterate`: real-part lower bounds, uniform escape on
  compact subsets of $L$, and telescoping identity for $w_n - z_n$.
* `Papers.arxiv_2212_04426.tendstoLocallyUniformlyOn_iterate_oneOneZero_rightQuadrant`,
  `Papers.arxiv_2212_04426.tendstoLocallyUniformlyOn_iterate_oneOneZero`,
  `Papers.arxiv_2212_04426.tendstoUniformlyOn_iterate_oneOneZero_of_isCompact`,
  `Papers.arxiv_2212_04426.tendstoUniformlyOn_ratio_iterate_one_of_isCompact`: repaired
  Lemma 1 establishing locally uniform convergence of $F^n$ to $[1 : 1 : 0]$ and
  $w_n / z_n \to 1$.
* `Papers.arxiv_2212_04426.not_tendsto_embedCP2_iterate_twoOneZero`,
  `Papers.arxiv_2212_04426.not_tendstoLocallyUniformlyOn_iterate_twoOneZero`: counterexamples
  to the stated limit $[2 : 1 : 0]$ in Lemma 1.
* `Papers.arxiv_2212_04426.bakerDomain`, `Papers.arxiv_2212_04426.isBakerDomain_bakerDomain`,
  `Papers.arxiv_2212_04426.exists_transcendentalSkewProduct_hasBakerDomain`,
  `Papers.arxiv_2212_04426.absorbingUnion`: the Baker domain $U$, proof of Theorem 1,
  and basic properties of $A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$.

## Source correspondence

* `main.tex`, Section 1 Theorem 1 (lines 69--71)
  and Section 2 (`L_\alpha`, `L`, Remark, Lemma 1, Proof of Theorem 1, and `A`,
  lines 83--116).

## Formalization notes

* In `arXiv:2212.04426v2`, Section 2, Lemma 1 (`\label{l1}`, lines 103--111) states that $F^n$
  converges uniformly on compact subsets of $L$ to $[2 : 1 : 0]$ and that $w_n / z_n \to 2$.
  Because $w_{n+1} = e^{-2w_n} + 2w_n + 1$ grows exponentially ($\mathrm{Re}\,w_n \ge 2^n
  \mathrm{Re}\,w_0$) whereas $w_n - z_n = w_0 - z_0 + n + O(1)$ grows only linearly, the ratio
  $w_n / z_n$ converges uniformly on compact subsets of $L$ to $1$ and $F^n$ converges locally
  uniformly on $L$ (and on $U$) to $[1 : 1 : 0]$ (`oneOneZero`), which is itself an essential
  singularity at infinity (`isEssentialSingularityAtInfty_oneOneZero`). Consequently Theorem 1
  (`\label{T1}`) holds with limit point $[1 : 1 : 0]$, while convergence to $[2 : 1 : 0]$ fails
  at $(2, 4) \in L$ (`not_tendsto_embedCP2_iterate_twoOneZero`).
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

/-! ### Forward-Invariant Domains $L_\alpha$, $L$, and the Right Quadrant -/

/-- The slice domain
$L_\alpha = \{(z, w) \in \mathbb{C}^2 : \mathrm{Re}\,z + \alpha < \mathrm{Re}\,w,\;
1 < \mathrm{Re}\,z,\; 1 < \mathrm{Re}\,w\}$. -/
def invariantSlice (α : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1.re + α < p.2.re ∧ 1 < p.1.re ∧ 1 < p.2.re}

/-- Definitional formula for `invariantSlice`. -/
theorem invariantSlice_def (α : ℝ) :
    invariantSlice α = {p | p.1.re + α < p.2.re ∧ 1 < p.1.re ∧ 1 < p.2.re} := by rfl

/-- Simp characterization of membership in `invariantSlice`. -/
@[simp, grind =]
theorem mem_invariantSlice_iff {α : ℝ} {p : ℂ × ℂ} :
    p ∈ invariantSlice α ↔ p.1.re + α < p.2.re ∧ 1 < p.1.re ∧ 1 < p.2.re := by rfl

/-- The union domain $L = \bigcup_{\alpha > 1} L_\alpha \subseteq \mathbb{C}^2$. -/
def invariantSet : Set (ℂ × ℂ) := ⋃ α > (1 : ℝ), invariantSlice α

/-- Definitional formula for `invariantSet`. -/
theorem invariantSet_def : invariantSet = ⋃ α > (1 : ℝ), invariantSlice α := by rfl

/-- Characterization of membership in `invariantSet` as an existential over $\alpha > 1$. -/
theorem mem_invariantSet_iff {p : ℂ × ℂ} :
    p ∈ invariantSet ↔ ∃ α > (1 : ℝ), p ∈ invariantSlice α := by
  simp only [invariantSet, mem_iUnion, exists_prop, gt_iff_lt]

/-- Real-part characterization of membership in `invariantSet`:
$(z, w) \in L \iff \mathrm{Re}\,z + 1 < \mathrm{Re}\,w \land 1 < \mathrm{Re}\,z$. -/
@[simp, grind =]
theorem mem_invariantSet_iff_re {p : ℂ × ℂ} :
    p ∈ invariantSet ↔ p.1.re + 1 < p.2.re ∧ 1 < p.1.re := by
  rw [mem_invariantSet_iff]
  refine ⟨fun ⟨α, hα, hp⟩ ↦ ⟨by linarith [(mem_invariantSlice_iff.mp hp).1],
    (mem_invariantSlice_iff.mp hp).2.1⟩, fun ⟨h12, h1⟩ ↦ ?_⟩
  exact ⟨(p.2.re - p.1.re + 1) / 2, by linarith,
    mem_invariantSlice_iff.mpr ⟨by linarith, h1, by linarith⟩⟩

/-- The open right quadrant $\{(z, w) \in \mathbb{C}^2 : 1 < \mathrm{Re}\,z \land
1 < \mathrm{Re}\,w\}$. -/
def rightQuadrant : Set (ℂ × ℂ) := {p | 1 < p.1.re ∧ 1 < p.2.re}

/-- Definitional formula for `rightQuadrant`. -/
theorem rightQuadrant_def : rightQuadrant = {p | 1 < p.1.re ∧ 1 < p.2.re} := by rfl

/-- Simp characterization of membership in `rightQuadrant`. -/
@[simp, grind =]
theorem mem_rightQuadrant_iff {p : ℂ × ℂ} :
    p ∈ rightQuadrant ↔ 1 < p.1.re ∧ 1 < p.2.re := by rfl

/-- Each slice `invariantSlice α` is open in `ℂ × ℂ`. -/
theorem isOpen_invariantSlice (α : ℝ) : IsOpen (invariantSlice α) := by
  rw [invariantSlice_def]
  exact (isOpen_lt ((Complex.continuous_re.comp continuous_fst).add continuous_const)
    (Complex.continuous_re.comp continuous_snd)).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)))

/-- Each slice `invariantSlice α` is convex over `ℝ`. -/
theorem convex_invariantSlice (α : ℝ) : Convex ℝ (invariantSlice α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_invariantSlice_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.smul_re, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp [hy.1, hy.2.1, hy.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The family `invariantSlice` is antitone in the parameter `α`. -/
theorem invariantSlice_antitone : Antitone invariantSlice := fun _ _ hαβ _ hp ↦
  mem_invariantSlice_iff.mpr ⟨by linarith [(mem_invariantSlice_iff.mp hp).1],
    (mem_invariantSlice_iff.mp hp).2.1, (mem_invariantSlice_iff.mp hp).2.2⟩

/-- The basepoint `(2, 4)` belongs to `invariantSlice (3 / 2)`. -/
theorem two_four_mem_invariantSlice : ((2 : ℂ), (4 : ℂ)) ∈ invariantSlice (3 / 2) := by
  simp; norm_num

/-- The basepoint `(2, 4)` belongs to `invariantSet`. -/
theorem two_four_mem_invariantSet : ((2 : ℂ), (4 : ℂ)) ∈ invariantSet := by simp; norm_num

/-- The domain `invariantSet` is open in `ℂ × ℂ`. -/
theorem isOpen_invariantSet : IsOpen invariantSet := by
  rw [invariantSet_def]
  exact isOpen_iUnion fun α ↦ isOpen_iUnion fun _ ↦ isOpen_invariantSlice α

/-- The domain `invariantSet` is convex over `ℝ`. -/
theorem convex_invariantSet : Convex ℝ invariantSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_invariantSet_iff_re] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.smul_re, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp [hy.1, hy.2]
  · refine ⟨?_, ?_⟩ <;> nlinarith

/-- The domain `invariantSet` is connected. -/
theorem isConnected_invariantSet : IsConnected invariantSet :=
  convex_invariantSet.isConnected ⟨(2, 4), two_four_mem_invariantSet⟩

/-- `invariantSet` is contained in `rightQuadrant`. -/
theorem invariantSet_subset_rightQuadrant : invariantSet ⊆ rightQuadrant := fun _ hp ↦ by
  rw [mem_invariantSet_iff_re] at hp
  exact mem_rightQuadrant_iff.mpr ⟨hp.2, by linarith⟩

/-- `rightQuadrant` is open in `ℂ × ℂ`. -/
theorem isOpen_rightQuadrant : IsOpen rightQuadrant := by
  rw [rightQuadrant_def]
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

/-- `rightQuadrant` is convex over `ℝ`. -/
theorem convex_rightQuadrant : Convex ℝ rightQuadrant := by
  intro x hx y hy a b ha hb hab
  rw [mem_rightQuadrant_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.smul_re, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp [hy.1, hy.2]
  · refine ⟨?_, ?_⟩ <;> nlinarith

/-- `rightQuadrant` is connected. -/
theorem isConnected_rightQuadrant : IsConnected rightQuadrant :=
  convex_rightQuadrant.isConnected
    ⟨(2, 4), invariantSet_subset_rightQuadrant two_four_mem_invariantSet⟩

/-! ### Forward Invariance, Iterate Growth Bounds, and Telescoping Identity -/

private lemma exp_neg_two_lt_quarter : Real.exp (-2) < 1 / 4 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hmul : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul'' h1 h1 (by positivity) (by positivity)
    rw [← Real.exp_add, one_add_one_eq_two] at hmul
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) h2

private lemma norm_exp_neg_lt_quarter {ζ : ℂ} (hζ : 2 < ζ.re) :
    ‖Complex.exp (-ζ)‖ < 1 / 4 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact (Real.exp_lt_exp.mpr (by linarith)).trans exp_neg_two_lt_quarter

private lemma abs_re_exp_neg_lt_quarter {ζ : ℂ} (hζ : 2 < ζ.re) :
    |(Complex.exp (-ζ)).re| < 1 / 4 :=
  (Complex.abs_re_le_norm _).trans_lt (norm_exp_neg_lt_quarter hζ)

private lemma re_skewFst_gt_of_mem_rightQuadrant {p : ℂ × ℂ} (hp : p ∈ rightQuadrant) :
    p.1.re + 3 / 4 < (skewFst p).re := by
  rw [mem_rightQuadrant_iff] at hp
  have hlow := (abs_lt.mp (abs_re_exp_neg_lt_quarter (ζ := p.1 + p.2)
    (by simp only [Complex.add_re]; linarith))).1
  rw [skewFst_def]; simp only [Complex.add_re]; linarith

/-- The second coordinate of `skewMap^[n] p` is `skewSnd^[n] p.2`. -/
theorem skewMap_iterate_snd (n : ℕ) (p : ℂ × ℂ) : (skewMap^[n] p).2 = skewSnd^[n] p.2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', skewMap_snd, ih]

/-- For $\mathrm{Re}\,w > 1$, the second coordinate map satisfies
$2\,\mathrm{Re}\,w + 1 / 2 < \mathrm{Re}(\mathrm{skewSnd}(w))$. -/
theorem re_skewSnd_gt_two_mul {w : ℂ} (hw : 1 < w.re) : 2 * w.re + 1 / 2 < (skewSnd w).re := by
  have harg : -2 * w = -(2 * w) := by ring
  have hlow : -(1 / 4 : ℝ) < (Complex.exp (-2 * w)).re := by
    rw [harg]; exact (abs_lt.mp (abs_re_exp_neg_lt_quarter (by simp; linarith))).1
  rw [skewSnd_def]
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.one_re]
  linarith

/-- Exponential real-part growth of `skewSnd^[n]`: for $\mathrm{Re}\,w > 1$ and $n \in \mathbb{N}$,
$2^n\,\mathrm{Re}\,w \le \mathrm{Re}(\mathrm{skewSnd}^n(w))$. -/
theorem re_skewSnd_iterate_ge_two_pow {w : ℂ} (hw : 1 < w.re) (n : ℕ) :
    (2 : ℝ) ^ n * w.re ≤ (skewSnd^[n] w).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hstep : 2 * (skewSnd^[n] w).re + 1 / 2 < (skewSnd^[n + 1] w).re := by
      simpa only [Function.iterate_succ_apply'] using re_skewSnd_gt_two_mul (by nlinarith)
    have hpow_succ : (2 : ℝ) ^ (n + 1) * w.re = 2 * ((2 : ℝ) ^ n * w.re) := by ring
    linarith

/-- `rightQuadrant` is forward invariant under `skewMap`. -/
theorem mapsTo_skewMap_rightQuadrant : MapsTo skewMap rightQuadrant rightQuadrant := fun p hp ↦ by
  have h1 := re_skewFst_gt_of_mem_rightQuadrant hp
  rw [mem_rightQuadrant_iff] at hp ⊢
  have h2 := re_skewSnd_gt_two_mul hp.2
  simp only [skewMap_fst, skewMap_snd]; exact ⟨by linarith, by linarith⟩

/-- On `rightQuadrant`, one application of `skewMap` increases $\mathrm{Re}\,w - \mathrm{Re}\,z$
by at least $1 / 2$. -/
theorem re_diff_skewMap_ge_of_mem_rightQuadrant {p : ℂ × ℂ} (hp : p ∈ rightQuadrant) :
    p.2.re - p.1.re + 1 / 2 ≤ (skewMap p).2.re - (skewMap p).1.re := by
  rw [mem_rightQuadrant_iff] at hp
  have harg : -2 * p.2 = -(2 * p.2) := by ring
  have hlow1 : -(1 / 4 : ℝ) < (Complex.exp (-2 * p.2)).re := by
    rw [harg]; exact (abs_lt.mp (abs_re_exp_neg_lt_quarter (by simp; linarith))).1
  have hupp2 : (Complex.exp (-(p.1 + p.2))).re < 1 / 4 :=
    (abs_lt.mp (abs_re_exp_neg_lt_quarter (by simp only [Complex.add_re]; linarith))).2
  simp only [skewMap_fst, skewMap_snd, skewFst_def, skewSnd_def, Complex.add_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.one_re]
  linarith

/-- For every $\alpha > 1$, the slice `invariantSlice α` is forward invariant under `skewMap`. -/
theorem mapsTo_skewMap_invariantSlice {α : ℝ} (hα : 1 < α) :
    MapsTo skewMap (invariantSlice α) (invariantSlice α) := fun p hp ↦ by
  rw [mem_invariantSlice_iff] at hp ⊢
  have hquad : p ∈ rightQuadrant := mem_rightQuadrant_iff.mpr ⟨hp.2.1, hp.2.2⟩
  have hdiff := re_diff_skewMap_ge_of_mem_rightQuadrant hquad
  have hfst : 1 < (skewMap p).1.re := (mapsTo_skewMap_rightQuadrant hquad).1
  exact ⟨by linarith, hfst, by linarith [hα]⟩

/-- The union domain `invariantSet` is forward invariant under `skewMap`. -/
theorem mapsTo_skewMap_invariantSet : MapsTo skewMap invariantSet invariantSet := fun _ hp ↦ by
  obtain ⟨α, hα, hpα⟩ := mem_invariantSet_iff.mp hp
  exact mem_invariantSet_iff.mpr ⟨α, hα, mapsTo_skewMap_invariantSlice hα hpα⟩

/-- Real-part lower bound on the second coordinate of iterates starting in `invariantSlice α`
($\alpha > 1$): for $n \ge 1$, $2\,\mathrm{Re}\,w_0 + n / 2 < \mathrm{Re}\,w_n$. -/
theorem re_snd_iterate_gt {α : ℝ} (hα : 1 < α) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ invariantSlice α)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * p₀.2.re + (n : ℝ) / 2 < (skewMap^[n] p₀).2.re := by
  have hmem : ∀ k : ℕ, skewMap^[k] p₀ ∈ invariantSlice α :=
    fun k ↦ (mapsTo_skewMap_invariantSlice hα).iterate k hp₀
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using re_skewSnd_gt_two_mul (hmem 0).2.2
  | succ k ih =>
    have hstep : 2 * (skewMap^[1 + k] p₀).2.re + 1 / 2 < (skewMap^[1 + (k + 1)] p₀).2.re := by
      have heq : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [heq, Function.iterate_succ_apply', skewMap_snd]
      exact re_skewSnd_gt_two_mul (hmem (1 + k)).2.2
    have hw0 : 1 < p₀.2.re := (mem_invariantSlice_iff.mp hp₀).2.2
    have ih' := ih (Nat.le_add_right 1 k)
    push_cast at ih' ⊢; linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Real-part lower bound on the first coordinate of iterates starting in `invariantSlice α`
($\alpha > 1$): for $n \ge 1$, $\mathrm{Re}\,z_0 + n / 2 < \mathrm{Re}\,z_n$. -/
theorem re_fst_iterate_gt {α : ℝ} (hα : 1 < α) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ invariantSlice α)
    {n : ℕ} (hn : 1 ≤ n) :
    p₀.1.re + (n : ℝ) / 2 < (skewMap^[n] p₀).1.re := by
  have hmem : ∀ k : ℕ, skewMap^[k] p₀ ∈ invariantSlice α :=
    fun k ↦ (mapsTo_skewMap_invariantSlice hα).iterate k hp₀
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    have h0 := mem_invariantSlice_iff.mp (hmem 0)
    have hstep := re_skewFst_gt_of_mem_rightQuadrant (mem_rightQuadrant_iff.mpr ⟨h0.2.1, h0.2.2⟩)
    simp only [Function.iterate_zero_apply] at hstep
    simp only [Nat.add_zero, Function.iterate_one, Nat.cast_one, skewMap_fst]; linarith
  | succ k ih =>
    have hstep : (skewMap^[1 + k] p₀).1.re + 3 / 4 < (skewMap^[1 + (k + 1)] p₀).1.re := by
      have heq : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [heq, Function.iterate_succ_apply', skewMap_fst]
      exact re_skewFst_gt_of_mem_rightQuadrant
        (mem_rightQuadrant_iff.mpr ⟨(hmem (1 + k)).2.1, (hmem (1 + k)).2.2⟩)
    have ih' := ih (Nat.le_add_right 1 k)
    push_cast at ih' ⊢; linarith

private lemma exists_subset_invariantSlice_of_isCompact {K : Set (ℂ × ℂ)}
    (hKL : K ⊆ invariantSet) (hK : IsCompact K) : ∃ α > (1 : ℝ), K ⊆ invariantSlice α := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨2, by norm_num, empty_subset _⟩
  · obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hKne
      (((Complex.continuous_re.comp continuous_snd).sub
        (Complex.continuous_re.comp continuous_fst)).continuousOn)
    have hp₀L := mem_invariantSet_iff_re.mp (hKL hp₀K)
    refine ⟨(p₀.2.re - p₀.1.re + 1) / 2, by linarith, fun p hpK ↦ ?_⟩
    have hpL := mem_invariantSet_iff_re.mp (hKL hpK)
    have hle : p₀.2.re - p₀.1.re ≤ p.2.re - p.1.re := hp₀_min hpK
    exact mem_invariantSlice_iff.mpr ⟨by linarith, hpL.2, by linarith⟩

/-- Both coordinates of `skewMap^[n]` diverge in norm to $+\infty$ uniformly on every compact
subset $K \subseteq L$. -/
theorem eventually_norm_iterate_ge_on_isCompact {K : Set (ℂ × ℂ)} (hKL : K ⊆ invariantSet)
    (hK : IsCompact K) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, M ≤ ‖(skewMap^[n] p).1‖ ∧ M ≤ ‖(skewMap^[n] p).2‖ := by
  obtain ⟨α, hα, hKα⟩ := exists_subset_invariantSlice_of_isCompact hKL hK
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (2 * M))
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn p hpK
  have hn1 : 1 ≤ n := by omega
  have hpα : p ∈ invariantSlice α := hKα hpK
  have hfst_re := re_fst_iterate_gt hα hpα hn1
  have hsnd_re := re_snd_iterate_gt hα hpα hn1
  rw [mem_invariantSlice_iff] at hpα
  have h2M : 2 * M < (n : ℝ) :=
    ((le_max_right 0 (2 * M)).trans_lt hN).trans (by exact_mod_cast (by omega : N < n))
  exact ⟨by linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (skewMap^[n] p).1)],
    by linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (skewMap^[n] p).2)]⟩

/-- Telescoping formula for the coordinate difference $w_n - z_n$ along any orbit of `skewMap`. -/
theorem coord_diff_iterate (n : ℕ) (p₀ : ℂ × ℂ) :
    (skewMap^[n] p₀).2 - (skewMap^[n] p₀).1 =
      p₀.2 - p₀.1 + (n : ℂ) +
        (∑ i ∈ Finset.range n, Complex.exp (-2 * (skewMap^[i] p₀).2)) -
        ∑ i ∈ Finset.range n, Complex.exp (-((skewMap^[i] p₀).1 + (skewMap^[i] p₀).2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', skewMap_fst, skewMap_snd, skewFst_def, skewSnd_def,
      Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linear_combination ih

/-! ### Locally Uniform Convergence to $[1 : 1 : 0]$ and Counterexample to $[2 : 1 : 0]$ -/

private lemma sq_add_one_le_four_mul_two_pow (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · rcases eq_or_ne n 1 with rfl | hn1
      · norm_num
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hstep : ((n : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hpow : 4 * (2 : ℝ) ^ (n + 1) = 2 * (4 * (2 : ℝ) ^ n) := by ring
        push_cast; linarith

private lemma norm_coord_diff_iterate_le_of_mem_rightQuadrant {p : ℂ × ℂ}
    (hp : p ∈ rightQuadrant) (n : ℕ) :
    ‖(skewMap^[n] p).2 - (skewMap^[n] p).1‖ ≤ ‖p.2 - p.1‖ + 3 * (n : ℝ) := by
  have hmem : ∀ i : ℕ, skewMap^[i] p ∈ rightQuadrant :=
    fun i ↦ mapsTo_skewMap_rightQuadrant.iterate i hp
  have hsum1 : ‖∑ i ∈ Finset.range n, Complex.exp (-2 * (skewMap^[i] p).2)‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp))
    have hwi : 1 < (skewMap^[i] p).2.re := (hmem i).2
    have harg : -2 * (skewMap^[i] p).2 = -(2 * (skewMap^[i] p).2) := by ring
    rw [harg]; exact (norm_exp_neg_lt_quarter (by simp; linarith)).le.trans (by norm_num)
  have hsum2 : ‖∑ i ∈ Finset.range n, Complex.exp (-((skewMap^[i] p).1 + (skewMap^[i] p).2))‖ ≤
      (n : ℝ) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp))
    have hi := hmem i
    have hsum_re : 2 < ((skewMap^[i] p).1 + (skewMap^[i] p).2).re := by
      simp only [Complex.add_re]; linarith [hi.1, hi.2]
    exact (norm_exp_neg_lt_quarter hsum_re).le.trans (by norm_num)
  rw [coord_diff_iterate]
  have htri1 := norm_sub_le
    (p.2 - p.1 + (n : ℂ) + ∑ i ∈ Finset.range n, Complex.exp (-2 * (skewMap^[i] p).2))
    (∑ i ∈ Finset.range n, Complex.exp (-((skewMap^[i] p).1 + (skewMap^[i] p).2)))
  have htri2 := norm_add_le (p.2 - p.1 + (n : ℂ))
    (∑ i ∈ Finset.range n, Complex.exp (-2 * (skewMap^[i] p).2))
  have htri3 := norm_add_le (p.2 - p.1) (n : ℂ)
  linarith [Complex.norm_natCast n]

/-- The iterates `embedCP2 ∘ skewMap^[n]` converge locally uniformly on `rightQuadrant` to
`oneOneZero = [1 : 1 : 0]`. -/
theorem tendstoLocallyUniformlyOn_iterate_oneOneZero_rightQuadrant :
    TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ skewMap^[n]) (fun _ ↦ oneOneZero) atTop
      rightQuadrant := by
  have hnorm_ge : ∀ p ∈ rightQuadrant, ∀ n : ℕ, (2 : ℝ) ^ n ≤ ‖(skewMap^[n] p).2‖ := by
    intro p hp n
    rw [skewMap_iterate_snd]
    have hw : 1 < p.2.re := hp.2
    have h1 : (2 : ℝ) ^ n * 1 ≤ (2 : ℝ) ^ n * p.2.re := by gcongr
    have hre : (skewSnd^[n] p.2).re ≤ ‖skewSnd^[n] p.2‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith [re_skewSnd_iterate_ge_two_pow hw n]
  have hne : ∀ K ⊆ rightQuadrant, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, (skewMap^[n] x).2 ≠ 0 :=
    fun _ hKU _ ↦ Eventually.of_forall fun n x hxK h0 ↦
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ n).not_ge
        (by simpa [h0] using hnorm_ge x (hKU hxK) n)
  have hinv_seq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpow_inv : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ ≤ 4 * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_add_one_le_four_mul_two_pow n, Nat.cast_nonneg (α := ℝ) n]
  have hratio : TendstoLocallyUniformlyOn
      (fun n x ↦ (skewMap^[n] x).1 / (skewMap^[n] x).2) (fun _ ↦ (1 : ℂ)) atTop rightQuadrant := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_rightQuadrant]
    intro K hKU hK
    obtain ⟨C₀, hC₀⟩ :=
      hK.exists_bound_of_continuousOn (continuous_snd.sub continuous_fst).continuousOn
    let C : ℝ := max C₀ 0
    have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
    have hC_bound : ∀ x ∈ K, ‖x.2 - x.1‖ ≤ C := fun x hx ↦ (hC₀ x hx).trans (le_max_left C₀ 0)
    have hmaj : Tendsto (fun n : ℕ ↦ (4 * C + 12) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv_seq
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hmaj) ε hε] with n hn x hxK
    have hxQ : x ∈ rightQuadrant := hKU hxK
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hw_norm : (2 : ℝ) ^ n ≤ ‖(skewMap^[n] x).2‖ := hnorm_ge x hxQ n
    have hw_ne : (skewMap^[n] x).2 ≠ 0 := fun h0 ↦ h2pos.not_ge (by simpa [h0] using hw_norm)
    have hsub_eq : (1 : ℂ) - (skewMap^[n] x).1 / (skewMap^[n] x).2 =
        ((skewMap^[n] x).2 - (skewMap^[n] x).1) / (skewMap^[n] x).2 := by field_simp [hw_ne]
    have hnum_le : ‖(skewMap^[n] x).2 - (skewMap^[n] x).1‖ ≤ C + 3 * (n : ℝ) := by
      linarith [norm_coord_diff_iterate_le_of_mem_rightQuadrant hxQ n, hC_bound x hxK]
    have hsq := sq_add_one_le_four_mul_two_pow n
    have hlin : (n : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hClin := mul_le_mul_of_nonneg_left hlin hC_nonneg
    have hfrac_le : (C + 3 * (n : ℝ)) / (2 : ℝ) ^ n ≤ (4 * C + 12) * ((n : ℝ) + 1)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ h2pos (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hmaj_nn : 0 ≤ (4 * C + 12) * ((n : ℝ) + 1)⁻¹ := by positivity
    have hmaj_lt : (4 * C + 12) * ((n : ℝ) + 1)⁻¹ < ε := by
      simpa [dist_zero_right, Real.norm_of_nonneg hmaj_nn] using hn
    rw [dist_eq_norm, hsub_eq, norm_div]
    exact ((div_le_div₀ (by positivity) hnum_le h2pos hw_norm).trans hfrac_le).trans_lt hmaj_lt
  have hinv : TendstoLocallyUniformlyOn
      (fun n x ↦ ((skewMap^[n] x).2)⁻¹) (fun _ ↦ (0 : ℂ)) atTop rightQuadrant := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_rightQuadrant]
    intro K hKU _
    have hmaj : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv_seq
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hmaj) ε hε] with n hn x hxK
    have hmaj_nn : 0 ≤ 4 * ((n : ℝ) + 1)⁻¹ := by positivity
    have hmaj_lt : 4 * ((n : ℝ) + 1)⁻¹ < ε := by
      simpa [dist_zero_right, Real.norm_of_nonneg hmaj_nn] using hn
    rw [dist_zero_left, norm_inv]
    exact ((inv_anti₀ (by positivity) (hnorm_ge x (hKU hxK) n)).trans (hpow_inv n)).trans_lt hmaj_lt
  exact tendstoLocallyUniformlyOn_embedCP2_oneOneZero isOpen_rightQuadrant hne hratio hinv

/-- The iterates `embedCP2 ∘ skewMap^[n]` converge locally uniformly on `invariantSet` to
`oneOneZero = [1 : 1 : 0]`. -/
theorem tendstoLocallyUniformlyOn_iterate_oneOneZero :
    TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ skewMap^[n]) (fun _ ↦ oneOneZero) atTop
      invariantSet :=
  tendstoLocallyUniformlyOn_iterate_oneOneZero_rightQuadrant.mono invariantSet_subset_rightQuadrant

/-- On every compact subset $K \subseteq L$, the iterates `embedCP2 ∘ skewMap^[n]` converge
uniformly to `oneOneZero = [1 : 1 : 0]`. -/
theorem tendstoUniformlyOn_iterate_oneOneZero_of_isCompact {K : Set (ℂ × ℂ)}
    (hKL : K ⊆ invariantSet) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ skewMap^[n]) (fun _ ↦ oneOneZero) atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_invariantSet).mp
    tendstoLocallyUniformlyOn_iterate_oneOneZero K hKL hK

/-- On every compact subset $K \subseteq L$, the coordinate ratio $w_n / z_n$ converges uniformly
to $1$. -/
theorem tendstoUniformlyOn_ratio_iterate_one_of_isCompact {K : Set (ℂ × ℂ)}
    (hKL : K ⊆ invariantSet) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n p ↦ (skewMap^[n] p).2 / (skewMap^[n] p).1) (fun _ ↦ (1 : ℂ))
      atTop K :=
  (tendstoUniformlyOn_coords_of_embedCP2_oneOneZero isOpen_invariantSet
    tendstoLocallyUniformlyOn_iterate_oneOneZero hKL hK).2.2.1

/-- Pointwise counterexample to convergence to `[2 : 1 : 0]` on `invariantSet`: at
$(2, 4) \in L$, the orbit `embedCP2 (skewMap^[n] (2, 4))` does not converge to `twoOneZero`. -/
theorem not_tendsto_embedCP2_iterate_twoOneZero :
    ¬ Tendsto (fun n : ℕ ↦ embedCP2 (skewMap^[n] (2, 4))) atTop (𝓝 twoOneZero) := fun h ↦
  oneOneZero_ne_twoOneZero (tendsto_nhds_unique
    (tendstoLocallyUniformlyOn_iterate_oneOneZero.tendsto_at two_four_mem_invariantSet) h)

/-- Locally uniform counterexample to convergence to `[2 : 1 : 0]` on `invariantSet`: the iterates
`embedCP2 ∘ skewMap^[n]` do not converge locally uniformly on $L$ to `twoOneZero`. -/
theorem not_tendstoLocallyUniformlyOn_iterate_twoOneZero :
    ¬ TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ skewMap^[n]) (fun _ ↦ twoOneZero) atTop
      invariantSet := fun h ↦
  not_tendsto_embedCP2_iterate_twoOneZero (h.tendsto_at two_four_mem_invariantSet)

/-! ### The Baker Domain $U$ and the Absorbing Union $A$ -/

/-- The Baker domain $U \subseteq \mathbb{C}^2$ of `skewMap`, defined as the Fatou component of
`skewMap` containing $(2, 4) \in L$. -/
def bakerDomain : Set (ℂ × ℂ) := connectedComponentIn (fatouSet skewMap) (2, 4)

/-- Definitional formula for `bakerDomain`. -/
theorem bakerDomain_def : bakerDomain = connectedComponentIn (fatouSet skewMap) (2, 4) := by rfl

/-- `rightQuadrant` is contained in `fatouSet skewMap`. -/
theorem rightQuadrant_subset_fatouSet : rightQuadrant ⊆ fatouSet skewMap :=
  subset_fatouSet_of_tendstoLocallyUniformlyOn_const differentiable_skewMap isOpen_rightQuadrant
    tendstoLocallyUniformlyOn_iterate_oneOneZero_rightQuadrant

/-- `invariantSet` is contained in `fatouSet skewMap`. -/
theorem invariantSet_subset_fatouSet : invariantSet ⊆ fatouSet skewMap :=
  invariantSet_subset_rightQuadrant.trans rightQuadrant_subset_fatouSet

/-- The basepoint `(2, 4)` belongs to `fatouSet skewMap`. -/
theorem two_four_mem_fatouSet : ((2 : ℂ), (4 : ℂ)) ∈ fatouSet skewMap :=
  invariantSet_subset_fatouSet two_four_mem_invariantSet

/-- `rightQuadrant` is contained in `bakerDomain`. -/
theorem rightQuadrant_subset_bakerDomain : rightQuadrant ⊆ bakerDomain := by
  rw [bakerDomain_def]
  exact isConnected_rightQuadrant.isPreconnected.subset_connectedComponentIn
    (invariantSet_subset_rightQuadrant two_four_mem_invariantSet) rightQuadrant_subset_fatouSet

/-- `invariantSet` is contained in `bakerDomain`. -/
theorem invariantSet_subset_bakerDomain : invariantSet ⊆ bakerDomain :=
  invariantSet_subset_rightQuadrant.trans rightQuadrant_subset_bakerDomain

/-- For every point $p \in L$, `bakerDomain` coincides with the connected component of
`fatouSet skewMap` containing $p$. -/
theorem bakerDomain_eq_connectedComponentIn {p : ℂ × ℂ} (hp : p ∈ invariantSet) :
    bakerDomain = connectedComponentIn (fatouSet skewMap) p := by
  rw [bakerDomain_def]
  exact connectedComponentIn_eq
    (by rw [← bakerDomain_def]; exact invariantSet_subset_bakerDomain hp)

/-- `bakerDomain` is a Fatou component of `skewMap`. -/
theorem isFatouComponent_bakerDomain : IsFatouComponent skewMap bakerDomain :=
  isFatouComponent_iff.mpr ⟨(2, 4), two_four_mem_fatouSet, bakerDomain_def⟩

/-- `bakerDomain` is forward invariant under `skewMap`. -/
theorem mapsTo_skewMap_bakerDomain : MapsTo skewMap bakerDomain bakerDomain :=
  isFatouComponent_bakerDomain.mapsTo_of_exists_mem differentiable_skewMap isOpenMap_skewMap
    (invariantSet_subset_bakerDomain two_four_mem_invariantSet)
    (invariantSet_subset_bakerDomain (mapsTo_skewMap_invariantSet two_four_mem_invariantSet))

/-- The iterates `embedCP2 ∘ skewMap^[n]` converge locally uniformly on `bakerDomain` to
`oneOneZero = [1 : 1 : 0]`. -/
theorem tendstoLocallyUniformlyOn_iterate_oneOneZero_bakerDomain :
    TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ skewMap^[n]) (fun _ ↦ oneOneZero) atTop
      bakerDomain :=
  tendstoLocallyUniformlyOn_of_isNormalFamilyCP2On_of_open_subset
    isFatouComponent_bakerDomain.isOpen isFatouComponent_bakerDomain.isConnected.isPreconnected
    ((isNormalFamilyCP2On_fatouSet skewMap).mono isFatouComponent_bakerDomain.subset_fatouSet)
    isOpen_invariantSet invariantSet_subset_bakerDomain isConnected_invariantSet.nonempty
    tendstoLocallyUniformlyOn_iterate_oneOneZero

/-- `bakerDomain` is a Baker domain of `skewMap`. -/
theorem isBakerDomain_bakerDomain : IsBakerDomain skewMap bakerDomain :=
  isBakerDomain_iff.mpr ⟨isFatouComponent_bakerDomain, mapsTo_skewMap_bakerDomain,
    oneOneZero, oneOneZero_mem_lineAtInfty, isEssentialSingularityAtInfty_oneOneZero,
    tendstoLocallyUniformlyOn_iterate_oneOneZero_bakerDomain⟩

/-- Existence of a transcendental skew-product on $\mathbb{C}^2$ possessing a Baker domain. -/
theorem exists_transcendentalSkewProduct_hasBakerDomain :
    ∃ (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)), IsTranscendentalSkewProduct F ∧ IsBakerDomain F U :=
  ⟨skewMap, bakerDomain, isTranscendentalSkewProduct_skewMap, isBakerDomain_bakerDomain⟩

/-- The union $A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$ of iterated preimages of `invariantSet`
under `skewMap`. -/
def absorbingUnion : Set (ℂ × ℂ) := ⋃ n : ℕ, skewMap^[n] ⁻¹' invariantSet

/-- Definitional formula for `absorbingUnion`. -/
theorem absorbingUnion_def : absorbingUnion = ⋃ n : ℕ, skewMap^[n] ⁻¹' invariantSet := by rfl

/-- Simp characterization of membership in `absorbingUnion`. -/
@[simp, grind =]
theorem mem_absorbingUnion_iff {p : ℂ × ℂ} :
    p ∈ absorbingUnion ↔ ∃ n : ℕ, skewMap^[n] p ∈ invariantSet := by
  simp [absorbingUnion]

/-- `absorbingUnion` is open in `ℂ × ℂ`. -/
theorem isOpen_absorbingUnion : IsOpen absorbingUnion := by
  rw [absorbingUnion_def]
  exact isOpen_iUnion fun n ↦
    isOpen_invariantSet.preimage (differentiable_skewMap.continuous.iterate n)

/-- `invariantSet` is contained in `absorbingUnion`. -/
theorem invariantSet_subset_absorbingUnion : invariantSet ⊆ absorbingUnion :=
  fun _ hp ↦ mem_absorbingUnion_iff.mpr ⟨0, hp⟩

/-- `rightQuadrant` is contained in `absorbingUnion`. -/
theorem rightQuadrant_subset_absorbingUnion : rightQuadrant ⊆ absorbingUnion := by
  intro p hp
  have hdiff_iter : ∀ n : ℕ,
      p.2.re - p.1.re + (n : ℝ) / 2 ≤ (skewMap^[n] p).2.re - (skewMap^[n] p).1.re := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := re_diff_skewMap_ge_of_mem_rightQuadrant
        (mapsTo_skewMap_rightQuadrant.iterate n hp)
      simp only [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (1 - (p.2.re - p.1.re)))
  refine mem_absorbingUnion_iff.mpr ⟨n, mem_invariantSet_iff_re.mpr ?_⟩
  have hqn : skewMap^[n] p ∈ rightQuadrant := mapsTo_skewMap_rightQuadrant.iterate n hp
  exact ⟨by linarith [hdiff_iter n], hqn.1⟩

/-- `absorbingUnion` is forward invariant under `skewMap`. -/
theorem mapsTo_skewMap_absorbingUnion : MapsTo skewMap absorbingUnion absorbingUnion := by
  intro p hp
  obtain ⟨n, hn⟩ := mem_absorbingUnion_iff.mp hp
  refine mem_absorbingUnion_iff.mpr ⟨n, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact mapsTo_skewMap_invariantSet hn

end Papers.arxiv_2212_04426
