module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Patrik Lundström, "Primitives of continuous functions via
polynomials", arXiv:2204.05012 (v1, 2022-04-11), https://arxiv.org/abs/2204.05012.
Original paper copyright (c) 2022 Patrik Lundström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Supremum Norm and Uniform Limits on the Closed Unit Interval

Formalizes the supremum norm `‖g‖ = sup_{x ∈ [0, 1]} |g(x)|` on `I = [0, 1]` and the uniform
Cauchy convergence criterion and continuity of uniform limits of continuous real-valued functions
on `[0, 1]` from Patrik Lundström, *Primitives of continuous functions via polynomials*
(`arXiv:2204.05012v1`).

## Main declarations

- `Papers.arxiv_2204_05012.unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_def`: supremum norm
  `sSup ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1)` on `[0, 1]`.
- `Papers.arxiv_2204_05012.unitIntervalSupNorm_const`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_zero`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_neg`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_abs`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_sub_comm`: algebraic and normalization
  identities for `Papers.arxiv_2204_05012.unitIntervalSupNorm`.
- `Papers.arxiv_2204_05012.bddAbove_abs_image_unitInterval_of_continuousOn`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_nonneg`,
  `Papers.arxiv_2204_05012.abs_le_unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_le`: boundedness, nonnegativity, and upper/lower
  order bounds for `Papers.arxiv_2204_05012.unitIntervalSupNorm`.
- `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_iff`: equivalence between
  convergence of `‖g_m - g_n‖ → 0` along `Filter.atTop ×ˢ Filter.atTop` (`min(m, n) → ∞`) and
  the explicit `ε`-`N` uniform Cauchy condition with `N ≥ 1`.
- `Papers.arxiv_2204_05012.tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.continuousOn_limUnder_of_tendsto_unitIntervalSupNorm`: a sequence
  of continuous functions `g_1, g_2, …` on `[0, 1]` satisfying `‖g_m - g_n‖ → 0` as
  `min(m, n) → ∞` converges pointwise and uniformly on `[0, 1]` to `x ↦ lim_{n → ∞} g_n(x)`, and
  this limiting function is continuous on `[0, 1]`.
- `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_zero_of_tendstoUniformlyOn`,
  `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_of_tendstoUniformlyOn`: bridges
  from `TendstoUniformlyOn` on `[0, 1]` to supremum-norm convergence to the limit and pairwise
  supremum-norm Cauchy convergence.

## Source correspondence

- `main.tex`, lines 144–151 (standing notation `I = [0, 1]` and
  `‖g‖ = sup_{x ∈ I} |g(x)|`): `Papers.arxiv_2204_05012.unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_def`,
  `Papers.arxiv_2204_05012.bddAbove_abs_image_unitInterval_of_continuousOn`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_nonneg`,
  `Papers.arxiv_2204_05012.abs_le_unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_le`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_sub_comm`.
- `main.tex`, lines 153–184 (unnumbered Proposition and proof):
  `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_iff`,
  `Papers.arxiv_2204_05012.tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.continuousOn_limUnder_of_tendsto_unitIntervalSupNorm`,
  `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_zero_of_tendstoUniformlyOn`,
  `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_of_tendstoUniformlyOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05012

open scoped Topology

/-- The supremum norm `‖g‖ = sup_{x ∈ [0, 1]} |g(x)|` of a real-valued function `g` on the closed
unit interval `[0, 1]`. -/
noncomputable def unitIntervalSupNorm (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1)

/-- Explicit formula unfolding `Papers.arxiv_2204_05012.unitIntervalSupNorm`. -/
theorem unitIntervalSupNorm_def (g : ℝ → ℝ) :
    unitIntervalSupNorm g = sSup ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1) := by
  unfold unitIntervalSupNorm
  rfl

/-- The supremum norm of a constant function `x ↦ c` on `[0, 1]` equals `|c|`. -/
@[simp]
theorem unitIntervalSupNorm_const (c : ℝ) : unitIntervalSupNorm (fun _ ↦ c) = |c| := by
  have h_img : ((fun _ : ℝ ↦ |c|) '' Set.Icc (0 : ℝ) 1) = {|c|} :=
    (Set.nonempty_Icc.mpr zero_le_one).image_const |c|
  rw [unitIntervalSupNorm_def, h_img, csSup_singleton]

/-- The supremum norm of the zero function on `[0, 1]` is `0`. -/
@[simp]
theorem unitIntervalSupNorm_zero : unitIntervalSupNorm 0 = 0 := by
  simpa only [Pi.zero_def, abs_zero] using unitIntervalSupNorm_const 0

/-- Negating a function preserves its supremum norm on `[0, 1]`. -/
@[simp]
theorem unitIntervalSupNorm_neg (g : ℝ → ℝ) :
    unitIntervalSupNorm (fun x ↦ -g x) = unitIntervalSupNorm g := by
  simp only [unitIntervalSupNorm_def, abs_neg]

/-- Taking pointwise absolute values preserves the supremum norm on `[0, 1]`. -/
@[simp]
theorem unitIntervalSupNorm_abs (g : ℝ → ℝ) :
    unitIntervalSupNorm (fun x ↦ |g x|) = unitIntervalSupNorm g := by
  simp only [unitIntervalSupNorm_def, abs_abs]

/-- If `g` is continuous on `[0, 1]`, then `{|g(x)| : x ∈ [0, 1]}` is bounded above. -/
theorem bddAbove_abs_image_unitInterval_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    BddAbove ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hg)

/-- Every pointwise value `|g(x)|` for `x ∈ [0, 1]` is bounded above by `unitIntervalSupNorm g`,
provided `{|g(y)| : y ∈ [0, 1]}` is bounded above. -/
theorem abs_le_unitIntervalSupNorm {g : ℝ → ℝ} {x : ℝ}
    (hg : BddAbove ((fun y ↦ |g y|) '' Set.Icc (0 : ℝ) 1))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |g x| ≤ unitIntervalSupNorm g :=
  le_csSup hg (Set.mem_image_of_mem (fun y ↦ |g y|) hx)

/-- The supremum norm on `[0, 1]` is nonnegative whenever `{|g(x)| : x ∈ [0, 1]}` is bounded
above. -/
theorem unitIntervalSupNorm_nonneg {g : ℝ → ℝ}
    (hg : BddAbove ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1)) :
    0 ≤ unitIntervalSupNorm g :=
  (abs_nonneg (g 0)).trans
    (abs_le_unitIntervalSupNorm hg (Set.left_mem_Icc.mpr zero_le_one))

/-- If `|g(x)| ≤ M` for every `x ∈ [0, 1]`, then `unitIntervalSupNorm g ≤ M`. -/
theorem unitIntervalSupNorm_le {g : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M) :
    unitIntervalSupNorm g ≤ M := by
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image (fun x ↦ |g x|)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- Symmetry of the supremum distance on `[0, 1]`: `‖g - h‖ = ‖h - g‖`. -/
theorem unitIntervalSupNorm_sub_comm (g h : ℝ → ℝ) :
    unitIntervalSupNorm (fun x ↦ g x - h x) = unitIntervalSupNorm (fun x ↦ h x - g x) := by
  simp only [unitIntervalSupNorm_def, abs_sub_comm]

/-- For a sequence `g` whose pairwise differences `g m - g n` (`m, n ≥ 1`) have bounded absolute
value on `[0, 1]`, convergence of `‖g_m - g_n‖` to `0` along `Filter.atTop ×ˢ Filter.atTop`
(`min(m, n) → ∞`) is equivalent to the explicit `ε`-`N` Cauchy condition with `N ≥ 1`. -/
theorem tendsto_unitIntervalSupNorm_sub_iff {g : ℕ → ℝ → ℝ}
    (hg : ∀ m ≥ 1, ∀ n ≥ 1, BddAbove ((fun x ↦ |g m x - g n x|) '' Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ unitIntervalSupNorm (fun x ↦ g p.1 x - g p.2 x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) ↔
      ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧
        ∀ m ≥ N, ∀ n ≥ N, unitIntervalSupNorm (fun x ↦ g m x - g n x) < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have h_ev := h ε hε
    rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop] at h_ev
    rcases h_ev with ⟨⟨N₁, N₂⟩, hN⟩
    refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun m hm n hn ↦ ?_⟩
    have hm₁ : N₁ ≤ m := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hm
    have hn₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn
    have hdist := hN (m, n) ⟨hm₁, hn₂⟩
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  · intro h ε hε
    rcases h ε hε with ⟨N, hN₁, hN⟩
    rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop]
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    have hm₁ : 1 ≤ p.1 := hN₁.trans hp.1
    have hn₁ : 1 ≤ p.2 := hN₁.trans hp.2
    have h_nonneg : 0 ≤ unitIntervalSupNorm (fun x ↦ g p.1 x - g p.2 x) :=
      unitIntervalSupNorm_nonneg (hg p.1 hm₁ p.2 hn₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]
    exact hN p.1 hp.1 p.2 hp.2

/-- If `g_n` is continuous on `[0, 1]` for every `n ≥ 1` and `‖g_m - g_n‖ → 0` as
`min(m, n) → ∞`, then `g_n(x)` converges pointwise on `[0, 1]` to its limit
`lim_{n → ∞} g_n(x)`, `g_n` converges uniformly on `[0, 1]` to that pointwise limit, and the
limiting function is continuous on `[0, 1]`. -/
theorem tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ n ≥ 1, ContinuousOn (g n) (Set.Icc (0 : ℝ) 1))
    (hg_cauchy : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ unitIntervalSupNorm (fun x ↦ g p.1 x - g p.2 x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0)) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun n ↦ g n x) Filter.atTop
      (𝓝 (Filter.limUnder Filter.atTop (fun n ↦ g n x)))) ∧
    TendstoUniformlyOn g (fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x))
      Filter.atTop (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn (fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x))
      (Set.Icc (0 : ℝ) 1) := by
  have hg_bdd :
      ∀ m ≥ 1, ∀ n ≥ 1, BddAbove ((fun x ↦ |g m x - g n x|) '' Set.Icc (0 : ℝ) 1) :=
    fun m hm n hn ↦
      bddAbove_abs_image_unitInterval_of_continuousOn ((hg_cont m hm).sub (hg_cont n hn))
  have hg_uc : UniformCauchySeqOn g Filter.atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    rcases (tendsto_unitIntervalSupNorm_sub_iff hg_bdd).mp hg_cauchy ε hε with ⟨N, hN₁, hN⟩
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_le_unitIntervalSupNorm
      (hg_bdd m (hN₁.trans hm) n (hN₁.trans hn)) hx).trans_lt (hN m hm n hn)
  have h_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun n ↦ g n x) Filter.atTop
      (𝓝 (Filter.limUnder Filter.atTop (fun n ↦ g n x))) :=
    fun x hx ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hg_uc.cauchySeq hx))
  have h_unif : TendstoUniformlyOn g
      (fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x))
      Filter.atTop (Set.Icc (0 : ℝ) 1) :=
    hg_uc.tendstoUniformlyOn_of_tendsto h_pt
  have h_cont : ContinuousOn
      (fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x))
      (Set.Icc (0 : ℝ) 1) :=
    h_unif.continuousOn ((Filter.eventually_ge_atTop 1).mono hg_cont).frequently
  exact ⟨h_pt, h_unif, h_cont⟩

/-- If `g_n` is continuous on `[0, 1]` for every `n ≥ 1` and `‖g_m - g_n‖ → 0` as
`min(m, n) → ∞`, then the pointwise limit `x ↦ lim_{n → ∞} g_n(x)` is continuous on `[0, 1]`. -/
theorem continuousOn_limUnder_of_tendsto_unitIntervalSupNorm {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ n ≥ 1, ContinuousOn (g n) (Set.Icc (0 : ℝ) 1))
    (hg_cauchy : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ unitIntervalSupNorm (fun x ↦ g p.1 x - g p.2 x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0)) :
    ContinuousOn (fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x))
      (Set.Icc (0 : ℝ) 1) :=
  (tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm hg_cont hg_cauchy).2.2

/-- Uniform convergence of `g` to `h` on `[0, 1]` implies that the supremum-norm distance
`‖g_n - h‖` on `[0, 1]` tends to `0` as `n → ∞`. -/
theorem tendsto_unitIntervalSupNorm_sub_zero_of_tendstoUniformlyOn
    {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hgh : TendstoUniformlyOn g h Filter.atTop (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun n ↦ unitIntervalSupNorm (fun x ↦ g n x - h x))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hgh (ε / 2) hε2] with n hn
  have h_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g n x - h x| ≤ ε / 2 := by
    intro x hx
    have hdist : dist (h x) (g n x) < ε / 2 := hn x hx
    rw [dist_comm, Real.dist_eq] at hdist
    exact hdist.le
  have h_bdd : BddAbove ((fun x ↦ |g n x - h x|) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h_bound x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitIntervalSupNorm_nonneg h_bdd)]
  exact (unitIntervalSupNorm_le h_bound).trans_lt (half_lt_self hε)

/-- Uniform convergence of `g` to `h` on `[0, 1]` implies pairwise supremum-norm Cauchy
convergence `‖g_m - g_n‖ → 0` along `Filter.atTop ×ˢ Filter.atTop` (`min(m, n) → ∞`). -/
theorem tendsto_unitIntervalSupNorm_sub_of_tendstoUniformlyOn
    {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hgh : TendstoUniformlyOn g h Filter.atTop (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ unitIntervalSupNorm (fun x ↦ g p.1 x - g p.2 x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 2 / 2 := half_pos (half_pos hε)
  have h_ev := Metric.tendstoUniformlyOn_iff.mp hgh (ε / 2 / 2) hε4
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨N, hN⟩
  rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop]
  refine ⟨(N, N), fun p hp ↦ ?_⟩
  have h_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g p.1 x - g p.2 x| ≤ ε / 2 := by
    intro x hx
    have h₁ : |g p.1 x - h x| < ε / 2 / 2 := by
      simpa only [dist_comm, Real.dist_eq] using hN p.1 hp.1 x hx
    have h₂ : |h x - g p.2 x| < ε / 2 / 2 := by
      simpa only [Real.dist_eq] using hN p.2 hp.2 x hx
    calc
      |g p.1 x - g p.2 x| ≤ |g p.1 x - h x| + |h x - g p.2 x| :=
        abs_sub_le (g p.1 x) (h x) (g p.2 x)
      _ ≤ ε / 2 / 2 + ε / 2 / 2 := add_le_add h₁.le h₂.le
      _ = ε / 2 := add_halves (ε / 2)
  have h_bdd : BddAbove ((fun x ↦ |g p.1 x - g p.2 x|) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h_bound x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitIntervalSupNorm_nonneg h_bdd)]
  exact (unitIntervalSupNorm_le h_bound).trans_lt (half_lt_self hε)

end Papers.arxiv_2204_05012
