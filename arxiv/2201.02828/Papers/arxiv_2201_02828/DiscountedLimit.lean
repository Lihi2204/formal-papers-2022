module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02828.Discounted

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Papers.arxiv_2201_02828.Verification

/-!
# Discounted Value Iteration, Existence, Span Bounds, and Convexity

Continuation of Section 3 of Marcin Pitera and Łukasz Stettner,
*"Discrete-time risk sensitive portfolio optimization with proportional transaction costs"*
(`arXiv:2201.02828v1`), building on `Papers.arxiv_2201_02828.Discounted` under standard Lean
axioms.

## Main declarations

- `discountedIterate`, `discountedValueFn`, `abs_discountedIterate_sub_le`,
  `tendsto_discountedIterate`, `abs_discountedIterate_sub_discountedValueFn_le`: value-iteration
  sequence $(T_\alpha^n 0)_{n \in \mathbb{N}}$, uniform Cauchy bound
  (`\eqref{eq:T0n1}`–`\eqref{eq:Tn.limit}`), and uniform convergence to $v_\alpha$.
- `discountedValueFn_continuousOn`, `discountedValueFn_bdd`,
  `discountedValueFn_isDiscountedBellmanSol`, `exists_discountedBellmanSol`: existence of a
  continuous bounded solution $v_\alpha$ to `\eqref{eq:Bellman1.d}` (Theorem 3.2,
  ).
- `finiteDiscountedObj`, `discountedIterate_eq_mul_sSup_finiteDiscountedObj`,
  `tendsto_finiteDiscountedValue_eq_discountedValueFn`: finite-horizon discounted dynamic
  programming identity (`main.tex:371`) and optimal control limit representation of $v_\alpha$
  (Remark 3.3, `main.tex:404-409`).
- `discountedBellmanSol_sub_le`, `le_discountedBellmanSol_sub`,
  `abs_discountedBellmanSol_sub_le`: span bounds on $v_\alpha$ (Lemma 3.4,
  ).
- `convexOn_discountedBellmanSol_param`, `exists_convex_discountedBellmanSol`: convexity of
  $\delta \mapsto v_\alpha(\pi, \delta)$ on $(0, \gamma]$ for $\gamma > 0$.

## Source correspondence

- Theorem 3.2 (, `main.tex:339-341`): `discountedIterate`,
  `discountedValueFn`, `abs_discountedIterate_sub_le`,
  `abs_discountedIterate_sub_discountedValueFn_le`,
  `discountedValueFn_continuousOn`, `discountedValueFn_bdd`, `exists_discountedBellmanSol`
- Finite-horizon discounted DP identity (`main.tex:371`) and Remark 3.3 (`main.tex:404-409`):
  `finiteDiscountedObj`, `discountedIterate_eq_mul_sSup_finiteDiscountedObj`,
  `tendsto_finiteDiscountedValue_eq_discountedValueFn`
- Lemma 3.4 (, `main.tex:413-419`): `discountedBellmanSol_sub_le`,
  `le_discountedBellmanSol_sub`, `abs_discountedBellmanSol_sub_le`
- Convexity of $v_\alpha(\pi, \cdot)$ on $(0, \gamma]$ (`main.tex:520`):
  `convexOn_discountedBellmanSol_param`, `exists_convex_discountedBellmanSol`

## Formalization Notes

- None in this part; see `Papers.arxiv_2201_02828.Discounted` for the dominated-convergence sign
  erratum in Theorem 3.2 (`main.tex:357`).
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2201_02828

/-! ### 1. Value iteration $(T_\alpha^n 0)_{n \in \mathbb{N}}$, Theorem 3.2, and Remark 3.3 -/

section ValueIteration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Iterates $(T_\alpha^n 0)_{n \in \mathbb{N}}$ of the discounted Bellman operator starting from
the zero function. -/
noncomputable def discountedIterate (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (α : ℝ)
    (r₁ : Ω → Fin d → ℝ) : ℕ → (Fin d → ℝ) → ℝ → ℝ
  | 0 => fun _ _ ↦ 0
  | n + 1 => discountedBellmanOp P c h α r₁ (discountedIterate P c h α r₁ n)

@[simp] lemma discountedIterate_zero (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (π : Fin d → ℝ) (δ : ℝ) : discountedIterate P c h α r₁ 0 π δ = 0 := rfl

@[simp] lemma discountedIterate_succ (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (n : ℕ) (π : Fin d → ℝ) (δ : ℝ) :
    discountedIterate P c h α r₁ (n + 1) π δ =
      discountedBellmanOp P c h α r₁ (discountedIterate P c h α r₁ n) π δ := rfl

/-- Pointwise limit $v_\alpha(\pi, \delta) = \lim_{n \to \infty} T_\alpha^n 0(\pi, \delta)$
constructing the solution to `\eqref{eq:Bellman1.d}` in Theorem 3.2. -/
noncomputable def discountedValueFn (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (π : Fin d → ℝ) (δ : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ discountedIterate P c h α r₁ n π δ)

private lemma discountedIterate_continuousOn_and_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α) (n : ℕ) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ discountedIterate P c h α (r 1) n p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ,
      |discountedIterate P c h α (r 1) n π δ| ≤ M := by
  induction n with
  | zero => exact ⟨continuousOn_const, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩
  | succ n ih =>
    rcases ih with ⟨hcont, M, hM0, hMbdd⟩
    have hC0 : 0 ≤ |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) :=
      mul_nonneg (abs_nonneg γ) (sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ (r 1)))
    exact ⟨continuousOn_discountedBellmanOp hr hch hcont hM0 hMbdd hα,
      ⟨_, add_nonneg hC0 hM0, fun π hπ δ hδ ↦
        abs_discountedBellmanOp_le hr hch hcont hM0 hMbdd hα hπ hδ⟩⟩

private noncomputable def discountedGeomBound (P : Measure Ω) {d : ℕ} [NeZero d]
    (c h : Fin d → ℝ) (γ α : ℝ) (r₁ : Ω → Fin d → ℝ) (n : ℕ) : ℝ :=
  |γ| * (zUpperBound P c h γ r₁ - zLowerBound P c h γ r₁) *
    Real.exp (-(n : ℝ) * α) / (1 - Real.exp (-α))

private lemma discountedGeomBound_nonneg (P : Measure Ω) {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {γ α : ℝ} (hα : 0 < α) (r₁ : Ω → Fin d → ℝ) (n : ℕ) :
    0 ≤ discountedGeomBound P c h γ α r₁ n :=
  div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg γ)
    (sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ r₁))) (Real.exp_pos _).le)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

private lemma tendsto_discountedGeomBound (P : Measure Ω) {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    {γ α : ℝ} (hα : 0 < α) (r₁ : Ω → Fin d → ℝ) :
    Tendsto (fun n ↦ discountedGeomBound P c h γ α r₁ n) atTop (nhds 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.exp_pos (-α)).le (Real.exp_lt_one_iff.mpr (by linarith))
  have h_eq : (fun n : ℕ ↦ discountedGeomBound P c h γ α r₁ n) = fun n : ℕ ↦
      (|γ| * (zUpperBound P c h γ r₁ - zLowerBound P c h γ r₁) / (1 - Real.exp (-α))) *
        (Real.exp (-α)) ^ n := by
    ext n; dsimp [discountedGeomBound]
    rw [← Real.exp_nat_mul, show -(n : ℝ) * α = (n : ℝ) * (-α) by ring]; ring
  rw [h_eq]; simpa using tendsto_const_nhds.mul h1

private lemma abs_discountedIterate_le_geom_delta {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α) (k : ℕ) :
    ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ,
      |discountedIterate P c h α (r 1) k π δ| ≤
        |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) / (1 - Real.exp (-α)) := by
  let S := zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)
  have hS0 : 0 ≤ S := sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ (r 1))
  have h1s : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  induction k with
  | zero =>
    intro _ _ _ _; simp only [discountedIterate_zero, abs_zero]
    exact div_nonneg (mul_nonneg (abs_nonneg _) hS0) h1s.le
  | succ k ih =>
    intro π hπ δ hδ
    rcases discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα k with ⟨hk_c, _, _, hk_b⟩
    have h0_b : ∀ x ∈ PortfolioSimplex d, ∀ t ∈ discountedParamSet γ, |(0 : ℝ)| ≤ 0 := by simp
    have hD0 : 0 ≤ |δ * Real.exp (-α)| * S / (1 - Real.exp (-α)) :=
      div_nonneg (mul_nonneg (abs_nonneg _) hS0) h1s.le
    have h_step := abs_discountedBellmanOp_sub_le hr hch hk_c hk_b continuousOn_const h0_b
      hα hπ hδ hD0 fun x hx ↦ by
        simpa using ih x hx (δ * Real.exp (-α)) (mul_exp_neg_mem_discountedParamSet hδ hα)
    have h_one := abs_discountedBellmanOp_zero_le_of_delta hr hch hα hπ hδ
    have h_tri := abs_add_le
      (discountedBellmanOp P c h α (r 1) (discountedIterate P c h α (r 1) k) π δ -
        discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) π δ)
      (discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) π δ)
    rw [sub_add_cancel] at h_tri
    have h_alg : |δ * Real.exp (-α)| * S / (1 - Real.exp (-α)) + |δ| * S =
        |δ| * S / (1 - Real.exp (-α)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-α))]; field_simp [h1s.ne']; ring
    rw [discountedIterate_succ]; linarith

private lemma abs_discountedIterate_sub_le_of_delta {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α) (n k : ℕ)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedIterate P c h α (r 1) (n + k) π δ - discountedIterate P c h α (r 1) n π δ| ≤
      |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) *
        Real.exp (-(n : ℝ) * α) / (1 - Real.exp (-α)) := by
  let S := zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)
  have hS0 : 0 ≤ S := sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ (r 1))
  have h1s : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  induction n generalizing π δ with
  | zero => simpa [Nat.zero_add] using abs_discountedIterate_le_geom_delta hr hch hα k π hπ δ hδ
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega, discountedIterate_succ, discountedIterate_succ]
    rcases discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα (n + k) with ⟨c1, _, _, b1⟩
    rcases discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα n with ⟨c2, _, _, b2⟩
    have hD0 : 0 ≤ |δ * Real.exp (-α)| * S * Real.exp (-(n : ℝ) * α) / (1 - Real.exp (-α)) :=
      div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hS0) (Real.exp_pos _).le) h1s.le
    have h_step := abs_discountedBellmanOp_sub_le hr hch c1 b1 c2 b2 hα hπ hδ
      hD0 fun x hx ↦ ih hx (mul_exp_neg_mem_discountedParamSet hδ hα)
    have h_eq : |δ * Real.exp (-α)| * S * Real.exp (-(n : ℝ) * α) / (1 - Real.exp (-α)) =
        |δ| * S * Real.exp (-((n + 1 : ℕ) : ℝ) * α) / (1 - Real.exp (-α)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-α))]; push_cast
      rw [show -((n : ℝ) + 1) * α = -(n : ℝ) * α + (-α) by ring, Real.exp_add]; ring
    rwa [h_eq] at h_step

/-- Uniform Cauchy bound for $(T_\alpha^n 0)_{n \in \mathbb{N}}$ (`\eqref{eq:T0n1}`,
`\eqref{eq:T0n2}`): $|T_\alpha^{n+k} 0(\pi, \delta) - T_\alpha^n 0(\pi, \delta)| \le
|\gamma|(z^+ - z^-) \frac{e^{-n\alpha}}{1 - e^{-\alpha}}$. -/
theorem abs_discountedIterate_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (hα : 0 < α) (n k : ℕ) {π : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedIterate P c h α (r 1) (n + k) π δ - discountedIterate P c h α (r 1) n π δ| ≤
      |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) *
        Real.exp (-(n : ℝ) * α) / (1 - Real.exp (-α)) :=
  (abs_discountedIterate_sub_le_of_delta hr hch hα n k hπ hδ).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_le_abs_of_mem_discountedParamSet hδ)
        (sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ (r 1))))
      (Real.exp_pos _).le) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))))

/-- Pointwise convergence $T_\alpha^n 0(\pi, \delta) \to v_\alpha(\pi, \delta)$ as
$n \to \infty$ (`\eqref{eq:Tn.limit}`). -/
theorem tendsto_discountedIterate {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    Tendsto (fun n ↦ discountedIterate P c h α (r 1) n π δ) atTop
      (nhds (discountedValueFn P c h α (r 1) π δ)) := by
  have h_cauchy : CauchySeq (fun n ↦ discountedIterate P c h α (r 1) n π δ) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    rcases (Metric.tendsto_atTop.mp (tendsto_discountedGeomBound P (c := c) (h := h)
      (γ := γ) hα (r 1)) ε hε) with ⟨N, hN⟩
    have h_le : ∀ m n : ℕ, N ≤ m → m ≤ n →
        |discountedIterate P c h α (r 1) m π δ - discountedIterate P c h α (r 1) n π δ| < ε := by
      intro m n hm hmn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (discountedGeomBound_nonneg P hch hα (r 1) m)] at h1
      have h_b := abs_discountedIterate_sub_le hr hch hα m k hπ hδ
      dsimp [discountedGeomBound] at h1; rw [abs_sub_comm]; linarith
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · exact h_le m n hm hmn
    · rw [abs_sub_comm]; exact h_le n m hn hnm
  rcases cauchySeq_tendsto_of_complete h_cauchy with ⟨L, hL⟩
  rw [discountedValueFn, hL.limUnder_eq]; exact hL

/-- Uniform convergence rate (`\eqref{eq:Tn.limit}`): $|T_\alpha^n 0(\pi, \delta) -
v_\alpha(\pi, \delta)| \le |\gamma|(z^+ - z^-) \frac{e^{-n\alpha}}{1 - e^{-\alpha}}$
uniformly over $(\pi, \delta) \in \mathcal{S} \times \Gamma$. -/
theorem abs_discountedIterate_sub_discountedValueFn_le {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α) (n : ℕ)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedIterate P c h α (r 1) n π δ - discountedValueFn P c h α (r 1) π δ| ≤
      |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) *
        Real.exp (-(n : ℝ) * α) / (1 - Real.exp (-α)) := by
  have h_shift : Tendsto (fun k ↦ discountedIterate P c h α (r 1) (n + k) π δ) atTop
      (nhds (discountedValueFn P c h α (r 1) π δ)) := by
    simp_rw [Nat.add_comm n]
    exact (tendsto_add_atTop_iff_nat n).mpr (tendsto_discountedIterate hr hch hα hπ hδ)
  rw [abs_sub_comm]
  exact le_of_tendsto' (h_shift.sub tendsto_const_nhds).abs fun k ↦
    abs_discountedIterate_sub_le hr hch hα n k hπ hδ

/-- Continuity of the limiting value function $v_\alpha$ on $\mathcal{S} \times \Gamma$. -/
theorem discountedValueFn_continuousOn {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (hα : 0 < α) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ discountedValueFn P c h α (r 1) p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ) := by
  rw [Metric.continuousOn_iff]; intro p₀ hp₀ ε hε
  rcases (Metric.tendsto_atTop.mp (tendsto_discountedGeomBound P (c := c) (h := h)
    (γ := γ) hα (r 1)) (ε / 3) (by linarith)) with ⟨N, hN⟩
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (discountedGeomBound_nonneg P hch hα (r 1) N)] at hN_lt
  dsimp [discountedGeomBound] at hN_lt
  rcases Metric.continuousOn_iff.mp
    (discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα N).1 p₀ hp₀ (ε / 3) (by linarith)
    with ⟨δ₀, hδ₀_pos, hδ₀⟩
  refine ⟨δ₀, hδ₀_pos, fun p hp hdist ↦ ?_⟩
  have h1 := abs_discountedIterate_sub_discountedValueFn_le hr hch hα N hp.1 hp.2
  have h2 := hδ₀ p hp hdist
  have h3 := abs_discountedIterate_sub_discountedValueFn_le hr hch hα N hp₀.1 hp₀.2
  rw [abs_sub_comm] at h1; rw [Real.dist_eq] at h2 ⊢
  have h_tri1 := abs_add_le
    (discountedValueFn P c h α (r 1) p.1 p.2 - discountedIterate P c h α (r 1) N p.1 p.2)
    (discountedIterate P c h α (r 1) N p.1 p.2 - discountedValueFn P c h α (r 1) p₀.1 p₀.2)
  have h_tri2 := abs_add_le
    (discountedIterate P c h α (r 1) N p.1 p.2 - discountedIterate P c h α (r 1) N p₀.1 p₀.2)
    (discountedIterate P c h α (r 1) N p₀.1 p₀.2 - discountedValueFn P c h α (r 1) p₀.1 p₀.2)
  rw [sub_add_sub_cancel] at h_tri1 h_tri2; linarith

/-- Boundedness of the limiting value function $v_\alpha$ on $\mathcal{S} \times \Gamma$. -/
theorem discountedValueFn_bdd {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (hα : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ,
      |discountedValueFn P c h α (r 1) π δ| ≤ M := by
  refine ⟨discountedGeomBound P c h γ α (r 1) 0,
    discountedGeomBound_nonneg P hch hα (r 1) 0, fun π hπ δ hδ ↦ ?_⟩
  simpa [discountedGeomBound] using
    abs_discountedIterate_sub_discountedValueFn_le hr hch hα 0 hπ hδ

/-- Fixed-point property: $v_\alpha$ solves `\eqref{eq:Bellman1.d}` on
$\mathcal{S} \times \Gamma$. -/
theorem discountedValueFn_isDiscountedBellmanSol {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α) :
    IsDiscountedBellmanSol P c h γ α (r 1) (discountedValueFn P c h α (r 1)) := by
  intro π hπ δ hδ
  rcases discountedValueFn_bdd (γ := γ) hr hch hα with ⟨Mv, _, hMv_bdd⟩
  have h_rhs : Tendsto (fun n ↦ discountedIterate P c h α (r 1) (n + 1) π δ) atTop
      (nhds (discountedBellmanOp P c h α (r 1) (discountedValueFn P c h α (r 1)) π δ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases (Metric.tendsto_atTop.mp (tendsto_discountedGeomBound P (c := c) (h := h)
      (γ := γ) hα (r 1)) ε hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα n with ⟨hn_c, _, _, hn_b⟩
    have h_step := abs_discountedBellmanOp_sub_le hr hch hn_c hn_b
      (discountedValueFn_continuousOn (γ := γ) hr hch hα) hMv_bdd hα hπ hδ
      (discountedGeomBound_nonneg P hch hα (r 1) n) fun x hx ↦
        abs_discountedIterate_sub_discountedValueFn_le hr hch hα n hx
          (mul_exp_neg_mem_discountedParamSet hδ hα)
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (discountedGeomBound_nonneg P hch hα (r 1) n)] at h1
    rw [Real.dist_eq, discountedIterate_succ]; linarith
  exact tendsto_nhds_unique
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_discountedIterate hr hch hα hπ hδ)) h_rhs

/-- Existence of a continuous bounded solution $v_\alpha : \mathcal{S} \times \Gamma \to
\mathbb{R}$ to `\eqref{eq:Bellman1.d}` for every $\gamma \ne 0$ and $\alpha > 0$ under
`\eqref{A.1}`. -/
theorem exists_discountedBellmanSol {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (_hγ : γ ≠ 0) (hα : 0 < α) :
    ∃ v_α : (Fin d → ℝ) → ℝ → ℝ,
      ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
        (PortfolioSimplex d ×ˢ discountedParamSet γ) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M) ∧
      IsDiscountedBellmanSol P c h γ α (r 1) v_α := by
  rcases discountedValueFn_bdd (γ := γ) hr hch hα with ⟨M, _, hM⟩
  exact ⟨discountedValueFn P c h α (r 1), discountedValueFn_continuousOn (γ := γ) hr hch hα,
    ⟨M, hM⟩, discountedValueFn_isDiscountedBellmanSol hr hch hα⟩

/-- Finite-horizon discounted risk-sensitive objective (`main.tex:371`, `main.tex:407`):
$\mu^\delta\!\left(\sum_{t=0}^{n-1} e^{-t\alpha} Z_t(\pi)\right)$. -/
noncomputable def finiteDiscountedObj (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (π₀ : Fin d → ℝ) (r : ℕ → Ω → Fin d → ℝ) (δ α : ℝ) (n : ℕ)
    (π : AdmissibleStrategy d) : ℝ :=
  entropicUtility P δ (fun ω ↦ ∑ t ∈ Finset.range n,
    Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω)

lemma finiteDiscountedObj_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (π₀ : Fin d → ℝ) (r : ℕ → Ω → Fin d → ℝ) (δ α : ℝ) (n : ℕ) (π : AdmissibleStrategy d) :
    finiteDiscountedObj P c h π₀ r δ α n π = entropicUtility P δ (fun ω ↦
      ∑ t ∈ Finset.range n, Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω) := rfl

omit [MeasurableSpace Ω] in
private lemma policy_histVec_eq_eval {d : ℕ} (π : AdmissibleStrategy d)
    (r : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) : π.policy k (histVec r k ω) = π.eval r k ω := by
  rw [histVec_def]; rfl

private lemma isValidLogReturnModel_of_mem_discountedParamSet {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {γ δ' : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hδ' : δ' ∈ discountedParamSet γ) :
    IsValidLogReturnModel P d δ' r :=
  ⟨hr.measurable, hr.indep, hr.identDistrib, hr.integrable_return, fun i ↦
    integrable_exp_mul_of_mem_Icc P ((measurable_pi_apply i).comp
      (hr.measurable 0)).aestronglyMeasurable (hr.integrable_exp_return i) hδ'.1⟩

private lemma mul_exp_neg_nat_mem_discountedParamSet {γ δ α : ℝ}
    (hδ : δ ∈ discountedParamSet γ) (hα : 0 < α) (k : ℕ) :
    δ * Real.exp (-(k : ℝ) * α) ∈ discountedParamSet γ := by
  induction k with
  | zero => simpa using hδ
  | succ k ih =>
    rw [show δ * Real.exp (-((k + 1 : ℕ) : ℝ) * α) =
        (δ * Real.exp (-(k : ℝ) * α)) * Real.exp (-α) by
      push_cast; rw [show -((k : ℝ) + 1) * α = -(k : ℝ) * α + (-α) by ring, Real.exp_add]; ring]
    exact mul_exp_neg_mem_discountedParamSet ih hα

private lemma measurable_log_dot_disc {β : Type*} [MeasurableSpace β] {d : ℕ}
    {f g : β → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ Real.log (f a ⬝ᵥ expVec (g a))) :=
  Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul
      (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp hg)))

private lemma measurable_capitalDecay_disc {β : Type*} [MeasurableSpace β] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {f g : β → Fin d → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfS : ∀ a, f a ∈ PortfolioSimplex d)
    (hgS : ∀ a, g a ∈ PortfolioSimplex d) :
    Measurable (fun a ↦ capitalDecay c h (f a) (g a)) := by
  classical
  let S2 : Set ((Fin d → ℝ) × (Fin d → ℝ)) := PortfolioSimplex d ×ˢ PortfolioSimplex d
  have h_pw := (continuousOn_capitalDecay hch).measurable_piecewise continuousOn_const
    ((isClosed_portfolioSimplex d).prod (isClosed_portfolioSimplex d)).measurableSet
    (g := fun _ ↦ 0)
  rw [show (fun a ↦ capitalDecay c h (f a) (g a)) = fun a ↦ S2.piecewise
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecay c h p.1 p.2) (fun _ ↦ 0) (f a, g a) from
    funext fun a ↦ by simp [Set.piecewise, S2, hfS a, hgS a]]
  exact h_pw.comp (hf.prodMk hg)

private noncomputable def histDiscSumLogWealth {d : ℕ} (c h π₀ : Fin d → ℝ) (α : ℝ)
    (π : AdmissibleStrategy d) : ∀ k : ℕ, (Fin (k + 1) → Fin d → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, H =>
      let H_prev : Fin (k + 1) → Fin d → ℝ := fun j ↦ H j.castSucc
      histDiscSumLogWealth c h π₀ α π k H_prev + Real.exp (-(k : ℝ) * α) *
        (Real.log (π.policy k H_prev ⬝ᵥ expVec (H (Fin.last (k + 1)))) +
          Real.log (capitalDecay c h (histPreWeight π₀ π k H_prev) (π.policy k H_prev)))

private lemma measurable_histDiscSumLogWealth {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (α : ℝ)
    (π : AdmissibleStrategy d) : ∀ k : ℕ, Measurable (histDiscSumLogWealth c h π₀ α π k)
  | 0 => measurable_const
  | k + 1 =>
      have h_pref : Measurable (fun H : Fin (k + 2) → Fin d → ℝ ↦
          fun j : Fin (k + 1) ↦ H j.castSucc) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
      have h_pol := (π.measurable_policy k).comp h_pref
      ((measurable_histDiscSumLogWealth hch hπ₀ α π k).comp h_pref).add
        (((measurable_log_dot_disc h_pol (measurable_pi_apply (Fin.last (k + 1)))).add
          (Real.measurable_log.comp (measurable_capitalDecay_disc hch
            ((measurable_histPreWeight π₀ π k).comp h_pref) h_pol
            (fun _ ↦ histPreWeight_mem_portfolioSimplex hπ₀ π k _)
            (fun _ ↦ π.mem_simplex k _)))).const_mul _)

omit [MeasurableSpace Ω] in
private lemma histDiscSumLogWealth_histVec_eq {d : ℕ} (c h π₀ : Fin d → ℝ) (α : ℝ)
    (π : AdmissibleStrategy d) (r : ℕ → Ω → Fin d → ℝ) :
    ∀ (k : ℕ) (ω : Ω), histDiscSumLogWealth c h π₀ α π k (histVec r k ω) =
        ∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω
  | 0, _ => by simp [histDiscSumLogWealth]
  | k + 1, ω => by
      rw [Finset.sum_range_succ]; dsimp only [histDiscSumLogWealth]
      rw [show (fun j : Fin (k + 1) ↦ histVec r (k + 1) ω j.castSucc) = histVec r k ω from
            funext fun _ ↦ by simp only [histVec_def]; rfl,
        show histVec r (k + 1) ω (Fin.last (k + 1)) = r (k + 1) ω by rw [histVec_def]; rfl,
        policy_histVec_eq_eval, histDiscSumLogWealth_histVec_eq c h π₀ α π r k ω,
        histPreWeight_histVec_eq π₀ π r k ω]; rfl

private lemma integrable_exp_discSum_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ δ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hδ : δ ∈ discountedParamSet γ) (hα : 0 < α) {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    (hg_int : ∀ δ' ∈ Set.Icc (min 0 γ) (max 0 γ),
      Integrable (fun ω ↦ Real.exp (δ' * g (r 0 ω))) P) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (δ *
      ∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * g (r (t + 1) ω))) P := by
  let Y : ℕ → Ω → ℝ := fun s ω ↦ Real.exp (-((s - 1 : ℕ) : ℝ) * α) * g (r s ω)
  have h_ind : iIndepFun Y P :=
    hr.indep.comp (fun s u ↦ Real.exp (-((s - 1 : ℕ) : ℝ) * α) * g u) fun _ ↦ hg.const_mul _
  have h_ico := h_ind.integrable_exp_mul_sum (s := Finset.Ico 1 (k + 1)) (t := δ)
    (fun s ↦ (hg.comp (hr.measurable s)).const_mul _) fun s _ ↦ by
      rw [show (fun ω ↦ Real.exp (δ * Y s ω)) =
          fun ω ↦ Real.exp ((δ * Real.exp (-((s - 1 : ℕ) : ℝ) * α)) * g (r s ω)) from
        funext fun ω ↦ by dsimp only [Y]; rw [mul_assoc]]
      exact ((hr.identDistrib s).comp (Real.continuous_exp.measurable.comp
        (hg.const_mul _))).integrable_iff.mpr
        (hg_int _ (mul_exp_neg_nat_mem_discountedParamSet hδ hα (s - 1)).1)
  rwa [show (fun ω ↦ Real.exp (δ *
        ∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * g (r (t + 1) ω))) =
      fun ω ↦ Real.exp (δ * (∑ s ∈ Finset.Ico 1 (k + 1), Y s) ω) by
    ext ω; rw [Finset.sum_apply, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [Y]; rw [add_comm 1 t, Nat.add_sub_cancel]]

private lemma integrable_exp_discSum {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ δ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hδ : δ ∈ discountedParamSet γ) (hα : 0 < α)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (δ *
      ∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω)) P := by
  have h_meas : Measurable (fun ω ↦ Real.exp (δ *
      ∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω)) := by
    simp_rw [← histDiscSumLogWealth_histVec_eq c h π₀ α π r k]
    exact Real.continuous_exp.measurable.comp
      (((measurable_histDiscSumLogWealth hch hπ₀ α π k).comp
        (measurable_histVec hr.measurable k)).const_mul δ)
  rcases le_total δ 0 with hδn | hδp
  · let C := Real.exp (δ * ((∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α)) *
        Real.log (capitalDecayLowerBound c h)))
    refine ((integrable_exp_discSum_comp hr hδ hα measurable_minLogReturn
      (fun _ h' ↦ hr.integrable_exp_minLogReturn h') k).const_mul C).mono'
      h_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show C * Real.exp (δ * ∑ t ∈ Finset.range k,
        Real.exp (-(t : ℝ) * α) * minLogReturn (r (t + 1) ω)) = Real.exp (δ * ∑ t ∈ Finset.range k,
        Real.exp (-(t : ℝ) * α) * (minLogReturn (r (t + 1) ω) +
          Real.log (capitalDecayLowerBound c h))) by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      dsimp only [C]; rw [mul_add, Real.exp_add, mul_comm]]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (stepLogWealth_bounds hch hπ₀ π r t ω).1 (Real.exp_pos _).le) hδn)
  · refine (integrable_exp_discSum_comp hr hδ hα measurable_maxLogReturn
      (fun _ h' ↦ hr.integrable_exp_maxLogReturn h') k).mono' h_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (stepLogWealth_bounds hch hπ₀ π r t ω).2 (Real.exp_pos _).le) hδp)

private lemma exp_mul_step_add_le_disc {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {δk B t : ℝ} {π π' w : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) (ht : t ≤ B) :
    Real.exp (δk * (Real.log (π' ⬝ᵥ expVec w) + Real.log (capitalDecay c h π π')) + t) ≤
      Real.exp (B + |δk * Real.log (capitalDecayLowerBound c h)|) *
        (Real.exp (δk * minLogReturn w) + Real.exp (δk * maxLogReturn w)) := by
  let a := |δk * Real.log (capitalDecayLowerBound c h)|
  have h_step : Real.exp (δk * (Real.log (π' ⬝ᵥ expVec w) + Real.log (capitalDecay c h π π'))) ≤
      Real.exp a * (Real.exp (δk * minLogReturn w) + Real.exp (δk * maxLogReturn w)) := by
    rcases le_total δk 0 with hδ | hδ
    · have h1 := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (minLogReturn_add_log_lower_le_step hch hπ hπ' w) hδ)
      have h2 : Real.exp (δk * (minLogReturn w + Real.log (capitalDecayLowerBound c h))) ≤
          Real.exp a * Real.exp (δk * minLogReturn w) := by
        rw [mul_add, Real.exp_add, mul_comm (Real.exp (δk * minLogReturn w))]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_pos _).le
      linarith [mul_nonneg (Real.exp_pos a).le (Real.exp_pos (δk * maxLogReturn w)).le]
    · have h1 := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (step_le_maxLogReturn hch hπ hπ' w) hδ)
      have h2 := le_mul_of_one_le_left (Real.exp_pos (δk * maxLogReturn w)).le
        (Real.one_le_exp (abs_nonneg (δk * Real.log (capitalDecayLowerBound c h))))
      linarith [mul_nonneg (Real.exp_pos a).le (Real.exp_pos (δk * minLogReturn w)).le]
  rw [Real.exp_add, Real.exp_add, mul_assoc, mul_comm (Real.exp (δk * _))]
  exact mul_le_mul (Real.exp_le_exp.mpr ht) h_step (Real.exp_pos _).le (Real.exp_pos _).le

private lemma integral_exp_disc_succ {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ δ α : ℝ}
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hδ : δ ∈ discountedParamSet γ) (hα : 0 < α)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) (k : ℕ)
    {v' : (Fin d → ℝ) → ℝ} (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v'))
    {B : ℝ} (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) :
    let δk := δ * Real.exp (-(k : ℝ) * α)
    ∫ ω, Real.exp (δ * (∑ t ∈ Finset.range (k + 1),
        Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω) +
        v' (preWeight π₀ π r (k + 1) ω)) ∂P =
      ∫ H, Real.exp (δ * histDiscSumLogWealth c h π₀ α π k H) *
        Real.exp (δk * bellmanKernel P c h δk (r 1) v'
          (histPreWeight π₀ π k H) (π.policy k H)) ∂(P.map (histVec r k)) ∧
    Integrable (fun H ↦ Real.exp (δ * histDiscSumLogWealth c h π₀ α π k H) *
      Real.exp (δk * bellmanKernel P c h δk (r 1) v'
        (histPreWeight π₀ π k H) (π.policy k H))) (P.map (histVec r k)) := by
  intro δk
  have hδk := mul_exp_neg_nat_mem_discountedParamSet hδ hα k
  let X := histVec r k; let Y := r (k + 1)
  have hX := measurable_histVec hr.measurable k; have hY := hr.measurable (k + 1)
  have h_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp
      (indepFun_histVec_succ hr.indep hr.measurable k)
  have : IsProbabilityMeasure (P.map X) := ⟨by simp⟩
  have : IsProbabilityMeasure (P.map Y) := ⟨by simp⟩
  let A := histDiscSumLogWealth c h π₀ α π k
  let K : (Fin (k + 1) → Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun H w ↦
    Real.log (π.policy k H ⬝ᵥ expVec w) +
      Real.log (capitalDecay c h (histPreWeight π₀ π k H) (π.policy k H)) +
      δk⁻¹ * v' (relativeShift (π.policy k H) (expVec w))
  let F : (Fin (k + 1) → Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun p ↦ Real.exp (δ * A p.1 + δk * K p.1 p.2)
  have hA_meas := measurable_histDiscSumLogWealth hch hπ₀ α π k
  have hK_meas : Measurable (fun p : (Fin (k + 1) → Fin d → ℝ) × (Fin d → ℝ) ↦ K p.1 p.2) := by
    have h_pol : Measurable (fun p : (Fin (k + 1) → Fin d → ℝ) × (Fin d → ℝ) ↦
        π.policy k p.1) := (π.measurable_policy k).comp measurable_fst
    exact ((measurable_log_dot_disc h_pol measurable_snd).add
      (Real.measurable_log.comp (measurable_capitalDecay_disc hch
        ((measurable_histPreWeight π₀ π k).comp measurable_fst) h_pol
        (fun p ↦ histPreWeight_mem_portfolioSimplex hπ₀ π k p.1)
        (fun p ↦ π.mem_simplex k p.1)))).add
      ((hv'_meas.comp ((measurable_relativeShift_expVec.comp
        (h_pol.prodMk measurable_snd)).subtype_mk
          (h := fun p ↦ relativeShift_expVec_mem_portfolioSimplex
            (π.mem_simplex k p.1) p.2))).const_mul δk⁻¹)
  have hF_meas : Measurable F := Real.continuous_exp.measurable.comp
    (((hA_meas.comp measurable_fst).const_mul δ).add (hK_meas.const_mul δk))
  have h_left_int : Integrable (fun H ↦ Real.exp (δ * A H)) (P.map X) := by
    have hmA : Measurable (fun H ↦ Real.exp (δ * A H)) :=
      Real.continuous_exp.measurable.comp (hA_meas.const_mul δ)
    rw [integrable_map_measure hmA.aestronglyMeasurable hX.aemeasurable]
    simpa only [Function.comp_def, A, X, histDiscSumLogWealth_histVec_eq] using
      integrable_exp_discSum hch hr hδ hα hπ₀ π k
  let C := B + |δk * Real.log (capitalDecayLowerBound c h)|
  let ψ : (Fin d → ℝ) → ℝ := fun w ↦
    Real.exp C * (Real.exp (δk * minLogReturn w) + Real.exp (δk * maxLogReturn w))
  have h_psi_int : ∀ t : ℕ, Integrable (fun ω ↦ ψ (r t ω)) P := fun t ↦
    ((((hr.identDistrib t).comp (Real.continuous_exp.measurable.comp
      (measurable_minLogReturn.const_mul δk))).integrable_iff.mpr
        (hr.integrable_exp_minLogReturn hδk.1)).add
      (((hr.identDistrib t).comp (Real.continuous_exp.measurable.comp
        (measurable_maxLogReturn.const_mul δk))).integrable_iff.mpr
          (hr.integrable_exp_maxLogReturn hδk.1))).const_mul (Real.exp C)
  have h_exp_K_le : ∀ H w, Real.exp (δk * K H w) ≤ ψ w := fun H w ↦ by
    dsimp only [K, ψ, C]; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδk.2, one_mul]
    exact exp_mul_step_add_le_disc hch (histPreWeight_mem_portfolioSimplex hπ₀ π k H)
      (π.mem_simplex k H) ((le_abs_self _).trans (hv'_bdd _
        (relativeShift_expVec_mem_portfolioSimplex (π.mem_simplex k H) w)))
  have hF_int : Integrable F ((P.map X).prod (P.map Y)) := by
    have hψ_m : Measurable ψ :=
      ((Real.continuous_exp.measurable.comp (measurable_minLogReturn.const_mul δk)).add
        (Real.continuous_exp.measurable.comp (measurable_maxLogReturn.const_mul δk))).const_mul _
    refine (h_left_int.mul_prod ((integrable_map_measure hψ_m.aestronglyMeasurable
      hY.aemeasurable).mpr (h_psi_int (k + 1)))).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_add _ _).le.trans
      (mul_le_mul_of_nonneg_left (h_exp_K_le p.1 p.2) (Real.exp_pos _).le)
  have h_pt_eq : (fun ω ↦ Real.exp (δ * (∑ t ∈ Finset.range (k + 1),
      Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω) +
      v' (preWeight π₀ π r (k + 1) ω))) = fun ω ↦ F (X ω, Y ω) := by
    ext ω; rw [Finset.sum_range_succ, ← histDiscSumLogWealth_histVec_eq c h π₀ α π r k ω,
      stepLogWealth_def, show preWeight π₀ π r (k + 1) ω =
        relativeShift (π.eval r k ω) (expVec (r (k + 1) ω)) from rfl]
    dsimp only [F, K]; congr 1
    rw [← histPreWeight_histVec_eq π₀ π r k ω, ← policy_histVec_eq_eval π r k ω,
      mul_add (a := δk), ← mul_assoc (a := δk), mul_inv_cancel₀ hδk.2, one_mul]
    dsimp only [A, X, Y, δk]; ring
  have h_inner_eq : ∀ H, ∫ w, F (H, w) ∂(P.map Y) = Real.exp (δ * A H) *
      Real.exp (δk * bellmanKernel P c h δk (r 1) v'
        (histPreWeight π₀ π k H) (π.policy k H)) := fun H ↦ by
    rw [show (fun w ↦ F (H, w)) = fun w ↦ Real.exp (δ * A H) * Real.exp (δk * K H w) from
      funext fun w ↦ by dsimp only [F]; rw [Real.exp_add], integral_const_mul]; congr 1
    have hg_m : Measurable (fun w ↦ Real.exp (δk * K H w)) :=
      Real.continuous_exp.measurable.comp
        ((hK_meas.comp (measurable_const.prodMk measurable_id)).const_mul δk)
    rw [show P.map Y = P.map (r 1) by
        rw [(hr.identDistrib (k + 1)).map_eq, (hr.identDistrib 1).map_eq],
      integral_map (hr.measurable 1).aemeasurable hg_m.aestronglyMeasurable]
    have hint_arg : Integrable (fun ω ↦ Real.exp (δk * K H (r 1 ω))) P :=
      (h_psi_int 1).mono' (hg_m.comp (hr.measurable 1)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h_exp_K_le H (r 1 ω))
    rw [bellmanKernel_def, entropicUtility_eq_inv_mul_log P hδk.2, ← mul_assoc,
      mul_inv_cancel₀ hδk.2, one_mul, Real.exp_log (integral_exp_pos hint_arg)]
  refine ⟨?_, by rw [← funext h_inner_eq]; exact hF_int.integral_prod_left⟩
  have h_map : ∫ ω, F (X ω, Y ω) ∂P = ∫ p, F p ∂((P.map X).prod (P.map Y)) := by
    rw [← h_prod]
    exact (integral_map (hX.prodMk hY).aemeasurable hF_meas.aestronglyMeasurable).symm
  rw [h_pt_eq, h_map, integral_prod F hF_int]; simp_rw [h_inner_eq]; rfl

/-- **Finite-horizon discounted dynamic programming identity (`main.tex:371`)**:
$T_\alpha^n 0(\pi_0, \delta) = \delta \sup_{\pi} \mu^\delta\left(\sum_{t=0}^{n-1} e^{-t\alpha}
Z_t(\pi)\right)$, attained by an admissible Markov selector strategy. -/
theorem discountedIterate_eq_mul_sSup_finiteDiscountedObj
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) (n : ℕ) :
    discountedIterate P c h α (r 1) n π₀ δ =
      δ * sSup (Set.range fun π : AdmissibleStrategy d ↦
        finiteDiscountedObj P c h π₀ r δ α n π) := by
  let δ_step : ℕ → ℝ := fun k ↦ δ * Real.exp (-(k : ℝ) * α)
  have hδ_step := fun k ↦ mul_exp_neg_nat_mem_discountedParamSet hδ hα k
  have hδ_succ : ∀ k, δ_step k * Real.exp (-α) = δ_step (k + 1) := fun k ↦ by
    dsimp only [δ_step]; push_cast
    rw [show -((k : ℝ) + 1) * α = -(k : ℝ) * α + (-α) by ring, Real.exp_add]; ring
  let u : ℕ → (Fin d → ℝ) → ℝ := fun k π ↦ discountedIterate P c h α (r 1) (n - k) π (δ_step k)
  have hu_cont : ∀ k, ContinuousOn (u k) (PortfolioSimplex d) := fun k ↦
    (discountedIterate_continuousOn_and_bdd hr hch hα (n - k)).1.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hπ ↦ ⟨hπ, hδ_step k⟩
  have hu_meas := fun k ↦ measurable_domRestrict_of_continuousOn (hu_cont k)
  have hu_bdd : ∀ k, ∃ B : ℝ, ∀ x ∈ PortfolioSimplex d, |u k x| ≤ B := fun k ↦
    let ⟨B, _, hB⟩ := (discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα (n - k)).2
    ⟨B, fun x hx ↦ hB x hx (δ_step k) (hδ_step k)⟩
  let I : AdmissibleStrategy d → ℕ → ℝ := fun π k ↦ ∫ ω, Real.exp (δ *
    (∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω) +
      u k (preWeight π₀ π r k ω)) ∂P
  have hI_zero : ∀ π, I π 0 = Real.exp (u 0 π₀) := fun π ↦ by
    have h0 : ∀ ω, preWeight π₀ π r 0 ω = π₀ := fun _ ↦ rfl; dsimp only [I]; simp [h0]
  have hI_n : ∀ π, I π n = ∫ ω, Real.exp (δ * (∑ t ∈ Finset.range n,
      Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω)) ∂P := fun π ↦ by
    dsimp only [I]; congr 1; ext ω; simp [u]
  have hI_hist : ∀ π k, ∫ H, Real.exp (δ * histDiscSumLogWealth c h π₀ α π k H) *
      Real.exp (u k (histPreWeight π₀ π k H)) ∂(P.map (histVec r k)) = I π k ∧
      Integrable (fun H ↦ Real.exp (δ * histDiscSumLogWealth c h π₀ α π k H) *
        Real.exp (u k (histPreWeight π₀ π k H))) (P.map (histVec r k)) := fun π k ↦ by
    obtain ⟨B, hB⟩ := hu_bdd k
    have hm : Measurable (fun H ↦ Real.exp (δ * histDiscSumLogWealth c h π₀ α π k H) *
        Real.exp (u k (histPreWeight π₀ π k H))) :=
      (Real.continuous_exp.measurable.comp
        ((measurable_histDiscSumLogWealth hch hπ₀ α π k).const_mul δ)).mul
        (Real.continuous_exp.measurable.comp ((hu_meas k).comp
          ((measurable_histPreWeight π₀ π k).subtype_mk
            (h := fun H ↦ histPreWeight_mem_portfolioSimplex hπ₀ π k H))))
    have h_pb : (fun ω ↦ Real.exp (δ * histDiscSumLogWealth c h π₀ α π k (histVec r k ω)) *
        Real.exp (u k (histPreWeight π₀ π k (histVec r k ω)))) = fun ω ↦ Real.exp (δ *
        (∑ t ∈ Finset.range k, Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω) +
        u k (preWeight π₀ π r k ω)) := funext fun ω ↦ by
      rw [← Real.exp_add, histDiscSumLogWealth_histVec_eq, histPreWeight_histVec_eq]
    refine ⟨by rw [integral_map (measurable_histVec hr.measurable k).aemeasurable
        hm.aestronglyMeasurable, h_pb],
      (integrable_map_measure hm.aestronglyMeasurable
        (measurable_histVec hr.measurable k).aemeasurable).mpr ?_⟩
    have h_asm : AEStronglyMeasurable (fun ω ↦ Real.exp (δ * (∑ t ∈ Finset.range k,
        Real.exp (-(t : ℝ) * α) * stepLogWealth c h π₀ π r t ω) +
        u k (preWeight π₀ π r k ω))) P :=
      h_pb ▸ (hm.comp (measurable_histVec hr.measurable k)).aestronglyMeasurable
    rw [show ((fun H ↦ Real.exp (δ * histDiscSumLogWealth c h π₀ α π k H) *
      Real.exp (u k (histPreWeight π₀ π k H))) ∘ histVec r k) = _ from h_pb]
    refine ((integrable_exp_discSum hch hr hδ hα hπ₀ π k).const_mul (Real.exp B)).mono' h_asm
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans
      (hB _ (preWeight_mem_portfolioSimplex hπ₀ π r k ω)))) (Real.exp_pos _).le
  have h_upper : ∀ π : AdmissibleStrategy d,
      finiteDiscountedObj P c h π₀ r δ α n π ≤ δ⁻¹ * u 0 π₀ := fun π ↦ by
    have h_step : ∀ k, k < n →
        (0 < δ → I π (k + 1) ≤ I π k) ∧ (δ < 0 → I π k ≤ I π (k + 1)) := fun k hk ↦ by
      obtain ⟨B1, hB1⟩ := hu_bdd (k + 1)
      obtain ⟨h_eq, h_li⟩ := integral_exp_disc_succ hch hr hδ hα hπ₀ π k (hu_meas (k + 1)) hB1
      obtain ⟨h_re, h_ri⟩ := hI_hist π k
      rcases discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα (n - (k + 1)) with
        ⟨hc1, M1, _, hb1⟩
      have hv1 : IsContBdd γ (discountedIterate P c h α (r 1) (n - (k + 1))) M1 := ⟨hc1, hb1⟩
      have h_rw : ∀ H, δ_step k * bellmanKernel P c h (δ_step k) (r 1) (u (k + 1))
          (histPreWeight π₀ π k H) (π.policy k H) = discountedBellmanInner P c h α (r 1)
            (discountedIterate P c h α (r 1) (n - (k + 1)))
            (histPreWeight π₀ π k H) (π.policy k H) (δ_step k) ∧
          u k (histPreWeight π₀ π k H) = discountedBellmanOp P c h α (r 1)
            (discountedIterate P c h α (r 1) (n - (k + 1))) (histPreWeight π₀ π k H) (δ_step k) :=
        fun H ↦ ⟨by simp only [bellmanKernel_def, discountedBellmanInner_def, u, hδ_succ k], by
          dsimp only [u]; rw [show n - k = (n - (k + 1)) + 1 by omega, discountedIterate_succ]⟩
      refine ⟨fun hδp ↦ ?_, fun hδn ↦ ?_⟩
      · rw [← h_re]; dsimp only [I]; rw [h_eq]
        refine integral_mono h_li h_ri fun H ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        rw [(h_rw H).1, (h_rw H).2, discountedBellmanOp_eq_of_pos_of_bdd hr hch hv1 hα
          (histPreWeight_mem_portfolioSimplex hπ₀ π k H) (hδ_step k)
          (mul_pos hδp (Real.exp_pos _))]
        simpa only [one_mul] using le_csSup (bddAbove_signed_discountedBellmanInner hr hch hv1 hα
          (histPreWeight_mem_portfolioSimplex hπ₀ π k H) (hδ_step k) 1 (by simp))
          (Set.mem_image_of_mem _ (π.mem_simplex k H))
      · rw [← h_re]; dsimp only [I]; rw [h_eq]
        refine integral_mono h_ri h_li fun H ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        rw [(h_rw H).1, (h_rw H).2, discountedBellmanOp_eq_of_neg_of_bdd hr hch hv1 hα
          (histPreWeight_mem_portfolioSimplex hπ₀ π k H) (hδ_step k)
          (mul_neg_of_neg_of_pos hδn (Real.exp_pos _))]
        have h_sup := le_csSup (bddAbove_signed_discountedBellmanInner hr hch hv1 hα
          (histPreWeight_mem_portfolioSimplex hπ₀ π k H) (hδ_step k) (-1) (by simp))
          (Set.mem_image_of_mem _ (π.mem_simplex k H))
        simp only [neg_one_mul] at h_sup; linarith
    have h_ind : ∀ k, k ≤ n → (0 < δ → I π k ≤ I π 0) ∧ (δ < 0 → I π 0 ≤ I π k) := fun k ↦ by
      induction k with
      | zero => intro _; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      | succ k ih =>
        intro hk; have hp := ih (by omega); have hs := h_step k (by omega)
        exact ⟨fun h ↦ (hs.1 h).trans (hp.1 h), fun h ↦ (hp.2 h).trans (hs.2 h)⟩
    rw [finiteDiscountedObj_def, entropicUtility_eq_inv_mul_log P hδ.2, ← hI_n π]
    rcases lt_or_gt_of_ne hδ.2 with hδn | hδp
    · have hl := Real.log_le_log (Real.exp_pos _) ((hI_zero π).symm ▸ (h_ind n le_rfl).2 hδn)
      rw [Real.log_exp] at hl; exact mul_le_mul_of_nonpos_left hl (inv_nonpos.mpr hδn.le)
    · have hp : 0 < I π n :=
        hI_n π ▸ integral_exp_pos (integrable_exp_discSum hch hr hδ hα hπ₀ π n)
      have hl := Real.log_le_log hp ((hI_zero π) ▸ (h_ind n le_rfl).1 hδp)
      rw [Real.log_exp] at hl; exact mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hδp.le)
  choose sel hsel_meas hsel_mem hsel_max using fun k : ℕ ↦
    exists_measurable_bellmanSelector hch (hδ_step k).2
      (isValidLogReturnModel_of_mem_discountedParamSet hr (hδ_step k))
      (hr.measurable 1) (hr.identDistrib 1) (hu_cont (k + 1))
  let π_star := markovStrategy π₀ sel hsel_meas hsel_mem
  have h_star_step : ∀ k, k < n → I π_star (k + 1) = I π_star k := fun k hk ↦ by
    obtain ⟨B1, hB1⟩ := hu_bdd (k + 1)
    obtain ⟨h_eq, _⟩ := integral_exp_disc_succ hch hr hδ hα hπ₀ π_star k (hu_meas (k + 1)) hB1
    obtain ⟨h_re, _⟩ := hI_hist π_star k
    rw [← h_re]; dsimp only [I]; rw [h_eq]; congr 1; ext H; congr 2
    have h_pol : π_star.policy k H = sel k (histPreWeight π₀ π_star k H) := by
      let r_H : ℕ → Unit → Fin d → ℝ := fun j _ ↦ if hj : j < k + 1 then H ⟨j, hj⟩ else 0
      have h_vec : histVec r_H k () = H := funext fun j ↦ by
        simp only [histVec_def, r_H, j.isLt, ↓reduceDIte, Fin.eta]
      have h_ev := markovStrategy_eval_eq (Ω := Unit) π₀ sel hsel_meas hsel_mem r_H k ()
      rw [← policy_histVec_eq_eval, ← histPreWeight_histVec_eq, h_vec] at h_ev; exact h_ev
    rw [h_pol, hsel_max k _ (histPreWeight_mem_portfolioSimplex hπ₀ π_star k H)]
    dsimp only [u]; rw [show n - k = (n - (k + 1)) + 1 by omega, discountedIterate_succ,
      discountedBellmanOp_def]
    congr 2; ext y; simp only [Set.mem_image]
    exact exists_congr fun π' ↦ and_congr_right fun _ ↦ by
      simp only [bellmanKernel_def, hδ_succ k]; rfl
  have h_star_ind : ∀ k, k ≤ n → I π_star k = I π_star 0 := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [h_star_step k (by omega), ih (by omega)]
  have h_star_obj : finiteDiscountedObj P c h π₀ r δ α n π_star = δ⁻¹ * u 0 π₀ := by
    rw [finiteDiscountedObj_def, entropicUtility_eq_inv_mul_log P hδ.2, ← hI_n π_star,
      h_star_ind n le_rfl, hI_zero π_star, Real.log_exp]
  have h_sup : sSup (Set.range fun π : AdmissibleStrategy d ↦
      finiteDiscountedObj P c h π₀ r δ α n π) = δ⁻¹ * u 0 π₀ :=
    le_antisymm (csSup_le ⟨_, π_star, rfl⟩ (by rintro _ ⟨π, rfl⟩; exact h_upper π))
      (h_star_obj ▸ le_csSup ⟨δ⁻¹ * u 0 π₀, by rintro _ ⟨π, rfl⟩; exact h_upper π⟩ ⟨π_star, rfl⟩)
  rw [h_sup, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]; simp [u, δ_step]

/-- **Remark 3.3 (`main.tex:404-409`)**: the continuous bounded solution $v_\alpha$ to
`\eqref{eq:Bellman1.d}` satisfies the finite-horizon discounted optimal control limit
$v_\alpha(\pi_0, \delta) = \lim_{n \to \infty} \delta \sup_{\pi}
\mu^\delta\left(\sum_{t=0}^{n-1} e^{-t\alpha} Z_t(\pi)\right)$. -/
theorem tendsto_finiteDiscountedValue_eq_discountedValueFn
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    Tendsto (fun n : ℕ ↦ δ * sSup (Set.range fun π : AdmissibleStrategy d ↦
        finiteDiscountedObj P c h π₀ r δ α n π))
      atTop (nhds (discountedValueFn P c h α (r 1) π₀ δ)) := by
  simp_rw [← discountedIterate_eq_mul_sSup_finiteDiscountedObj hr hch hα hπ₀ hδ]
  exact tendsto_discountedIterate hr hch hα hπ₀ hδ

end ValueIteration

/-! ### 2. Span bounds (Lemma 3.4) and convexity in the risk-sensitivity parameter -/

section SpanAndConvexity

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma discountedBellmanInner_eq_add_unshifted {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    (hπ' : π' ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    discountedBellmanInner P c h α (r 1) v π π' δ = δ * Real.log (capitalDecay c h π π') +
      δ * entropicUtility P δ (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
        δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) := by
  have h_rew : (fun ω ↦ Real.exp (δ * (Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
      δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))))) =
      fun ω ↦ Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
        v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) := by
    ext ω; congr 1; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]
  rw [discountedBellmanInner_eq_add_log hr hch hv hα hπ hπ' hδ,
    entropicUtility_eq_inv_mul_log P hδ.2, h_rew, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]

private lemma abs_delta_mul_log_capitalDecay_div_le {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {π π_bar π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    (hπ_bar : π_bar ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) (δ : ℝ) :
    |δ * Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π')| ≤
      |δ| * |Real.log (capitalDecayLowerBound c h)| := by
  have hs1 := capitalDecay_mem_Icc hch hπ hπ'; have hs2 := capitalDecay_mem_Icc hch hπ_bar hπ'
  have hs_pos := capitalDecayLowerBound_pos hch
  have _ := Real.log_le_log hs_pos hs1.1; have _ := Real.log_le_log hs_pos hs2.1
  have _ := Real.log_nonpos (capitalDecay_pos hch hπ hπ').le hs1.2
  have _ := Real.log_nonpos (capitalDecay_pos hch hπ_bar hπ').le hs2.2
  rw [abs_mul,
    Real.log_div (capitalDecay_pos hch hπ hπ').ne' (capitalDecay_pos hch hπ_bar hπ').ne',
    abs_of_nonpos (Real.log_nonpos hs_pos.le (capitalDecayLowerBound_lt_one hch).le)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg δ)

/-- Upper span bound: for any continuous bounded solution $v_\alpha$
to `\eqref{eq:Bellman1.d}`, $\pi, \bar{\pi} \in \mathcal{S}$, and $\delta \in \Gamma$,
$v_\alpha(\pi, \delta) - v_\alpha(\bar{\pi}, \delta) \le
\sup_{\pi' \in \mathcal{S}} \delta \ln(s(\pi, \pi') / s(\bar{\pi}, \pi'))$. -/
theorem discountedBellmanSol_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} {v_α : (Fin d → ℝ) → ℝ → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α)
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M)
    (hv_sol : IsDiscountedBellmanSol P c h γ α (r 1) v_α) {π π_bar : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ_bar : π_bar ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) :
    v_α π δ - v_α π_bar δ ≤ sSup ((fun π' ↦ δ * Real.log
      (capitalDecay c h π π' / capitalDecay c h π_bar π')) '' PortfolioSimplex d) := by
  have hv : IsContBdd γ v_α M := ⟨hv_cont, hv_bdd⟩
  let R : Set ℝ := (fun π' ↦
    δ * Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π')) '' PortfolioSimplex d
  have hbdd_ratio : BddAbove R := ⟨|δ| * |Real.log (capitalDecayLowerBound c h)|, by
    rintro _ ⟨π', hπ', rfl⟩
    exact (le_abs_self _).trans (abs_delta_mul_log_capitalDecay_div_le hch hπ hπ_bar hπ' δ)⟩
  have h_pt : ∀ π' ∈ PortfolioSimplex d,
      discountedBellmanInner P c h α (r 1) v_α π π' δ -
        discountedBellmanInner P c h α (r 1) v_α π_bar π' δ ≤ sSup R := by
    intro π' hπ'
    rw [discountedBellmanInner_eq_add_unshifted hr hch hv hα hπ hπ' hδ,
      discountedBellmanInner_eq_add_unshifted hr hch hv hα hπ_bar hπ' hδ,
      show δ * Real.log (capitalDecay c h π π') + _ -
        (δ * Real.log (capitalDecay c h π_bar π') + _) =
        δ * Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π') by
        rw [Real.log_div (capitalDecay_pos hch hπ hπ').ne' (capitalDecay_pos hch hπ_bar hπ').ne']
        ring]
    exact le_csSup hbdd_ratio (Set.mem_image_of_mem _ hπ')
  rw [hv_sol π hπ δ hδ, hv_sol π_bar hπ_bar δ hδ]
  rcases lt_or_gt_of_ne hδ.2 with hδ_neg | hδ_pos
  · rw [discountedBellmanOp_eq_of_neg_of_bdd hr hch hv hα hπ hδ hδ_neg,
      discountedBellmanOp_eq_of_neg_of_bdd hr hch hv hα hπ_bar hδ hδ_neg,
      neg_sub_neg, sub_le_iff_le_add']
    refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩
    have h_bdd := bddAbove_signed_discountedBellmanInner hr hch hv hα hπ hδ (-1) (by simp)
    have h_sup := le_csSup h_bdd (Set.mem_image_of_mem _ hπ')
    simp only [neg_one_mul] at h_sup; have h1 := h_pt π' hπ'; dsimp [R] at h1; linarith
  · rw [discountedBellmanOp_eq_of_pos_of_bdd hr hch hv hα hπ hδ hδ_pos,
      discountedBellmanOp_eq_of_pos_of_bdd hr hch hv hα hπ_bar hδ hδ_pos, sub_le_iff_le_add']
    refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩
    have h_bdd := bddAbove_signed_discountedBellmanInner hr hch hv hα hπ_bar hδ 1 (by simp)
    have h_sup := le_csSup h_bdd (Set.mem_image_of_mem _ hπ')
    simp only [one_mul] at h_sup; have h1 := h_pt π' hπ'; dsimp [R] at h1; linarith

/-- Lower span bound: for any continuous bounded solution $v_\alpha$
to `\eqref{eq:Bellman1.d}`, $\pi, \bar{\pi} \in \mathcal{S}$, and $\delta \in \Gamma$,
$\inf_{\pi' \in \mathcal{S}} \delta \ln(s(\pi, \pi') / s(\bar{\pi}, \pi')) \le
v_\alpha(\pi, \delta) - v_\alpha(\bar{\pi}, \delta)$. -/
theorem le_discountedBellmanSol_sub {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} {v_α : (Fin d → ℝ) → ℝ → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α)
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M)
    (hv_sol : IsDiscountedBellmanSol P c h γ α (r 1) v_α) {π π_bar : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ_bar : π_bar ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) :
    sInf ((fun π' ↦ δ * Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π')) ''
      PortfolioSimplex d) ≤ v_α π δ - v_α π_bar δ := by
  have h_swap := discountedBellmanSol_sub_le hr hch hα hv_cont hv_bdd hv_sol hπ_bar hπ hδ
  have hbdd_lo : BddBelow ((fun π' ↦
      δ * Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π')) '' PortfolioSimplex d) :=
    ⟨-(|δ| * |Real.log (capitalDecayLowerBound c h)|), by
      rintro _ ⟨π', hπ', rfl⟩
      exact (abs_le.mp (abs_delta_mul_log_capitalDecay_div_le hch hπ hπ_bar hπ' δ)).1⟩
  have h_sup_le : sSup ((fun π' ↦
      δ * Real.log (capitalDecay c h π_bar π' / capitalDecay c h π π')) '' PortfolioSimplex d) ≤
      -sInf ((fun π' ↦ δ * Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π')) ''
        PortfolioSimplex d) := by
    refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩; dsimp only
    rw [show Real.log (capitalDecay c h π_bar π' / capitalDecay c h π π') =
        -Real.log (capitalDecay c h π π' / capitalDecay c h π_bar π') by
      rw [← Real.log_inv, inv_div], mul_neg, neg_le_neg_iff]
    exact csInf_le hbdd_lo (Set.mem_image_of_mem _ hπ')
  linarith

/-- Uniform span bound corollary of Lemma 3.4:
$|v_\alpha(\pi, \delta) - v_\alpha(\bar{\pi}, \delta)| \le |\delta| \cdot |\ln \tilde{s}|$. -/
theorem abs_discountedBellmanSol_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} {v_α : (Fin d → ℝ) → ℝ → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α)
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M)
    (hv_sol : IsDiscountedBellmanSol P c h γ α (r 1) v_α) {π π_bar : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ_bar : π_bar ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) :
    |v_α π δ - v_α π_bar δ| ≤ |δ| * |Real.log (capitalDecayLowerBound c h)| := by
  have _ := discountedBellmanSol_sub_le hr hch hα hv_cont hv_bdd hv_sol hπ hπ_bar hδ
  have _ := le_discountedBellmanSol_sub hr hch hα hv_cont hv_bdd hv_sol hπ hπ_bar hδ
  have _ := csSup_le ((portfolioSimplex_nonempty d).image _) (by
    rintro _ ⟨π', hπ', rfl⟩
    exact (abs_le.mp (abs_delta_mul_log_capitalDecay_div_le hch hπ hπ_bar hπ' δ)).2)
  have _ := le_csInf ((portfolioSimplex_nonempty d).image _) (by
    rintro _ ⟨π', hπ', rfl⟩
    exact (abs_le.mp (abs_delta_mul_log_capitalDecay_div_le hch hπ hπ_bar hπ' δ)).1)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma convexOn_log_integral_exp_of_convexOn {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → Ω → ℝ} (h_conv : ∀ ω, ConvexOn ℝ S (fun δ ↦ f δ ω))
    (hint : ∀ δ ∈ S, Integrable (fun ω ↦ Real.exp (f δ ω)) P) :
    ConvexOn ℝ S (fun δ ↦ Real.log (∫ ω, Real.exp (f δ ω) ∂P)) := by
  refine ⟨hS, fun δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  set I₁ := ∫ ω, Real.exp (f δ₁ ω) ∂P; set I₂ := ∫ ω, Real.exp (f δ₂ ω) ∂P
  have hI₁ : 0 < I₁ := integral_exp_pos (hint δ₁ hδ₁)
  have hI₂ : 0 < I₂ := integral_exp_pos (hint δ₂ hδ₂)
  have hIab : 0 < I₁ ^ a * I₂ ^ b :=
    mul_pos (Real.rpow_pos_of_pos hI₁ a) (Real.rpow_pos_of_pos hI₂ b)
  have h_pt : ∀ ω, Real.exp (f (a * δ₁ + b * δ₂) ω) / (I₁ ^ a * I₂ ^ b) ≤
      a * (Real.exp (f δ₁ ω) / I₁) + b * (Real.exp (f δ₂ ω) / I₂) := by
    intro ω
    have hf_le : f (a * δ₁ + b * δ₂) ω ≤ a * f δ₁ ω + b * f δ₂ ω := by
      simpa only [smul_eq_mul] using (h_conv ω).2 hδ₁ hδ₂ ha hb hab
    have h_amgm := Real.geom_mean_le_arith_mean2_weighted ha_pos.le hb_pos.le
      (div_nonneg (Real.exp_pos (f δ₁ ω)).le hI₁.le)
      (div_nonneg (Real.exp_pos (f δ₂ ω)).le hI₂.le) hab
    have h_pow : (Real.exp (f δ₁ ω) / I₁) ^ a * (Real.exp (f δ₂ ω) / I₂) ^ b =
        Real.exp (a * f δ₁ ω + b * f δ₂ ω) / (I₁ ^ a * I₂ ^ b) := by
      rw [Real.div_rpow (Real.exp_pos _).le hI₁.le, Real.div_rpow (Real.exp_pos _).le hI₂.le,
        div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 2; ring
    linarith [div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hf_le) hIab.le]
  have hint_comb := hint _ (hS hδ₁ hδ₂ ha hb hab)
  have h_int_le : (∫ ω, Real.exp (f (a * δ₁ + b * δ₂) ω) ∂P) / (I₁ ^ a * I₂ ^ b) ≤ 1 := by
    have h_rhs : ∫ ω, (a * (Real.exp (f δ₁ ω) / I₁) + b * (Real.exp (f δ₂ ω) / I₂)) ∂P = 1 := by
      rw [integral_add ((hint δ₁ hδ₁).div_const I₁ |>.const_mul a)
        ((hint δ₂ hδ₂).div_const I₂ |>.const_mul b),
        integral_const_mul, integral_const_mul, integral_div, integral_div]
      change a * (I₁ / I₁) + b * (I₂ / I₂) = 1
      rw [div_self hI₁.ne', div_self hI₂.ne']; linarith
    rw [← integral_div (I₁ ^ a * I₂ ^ b), ← h_rhs]
    exact integral_mono (hint_comb.div_const _)
      (((hint δ₁ hδ₁).div_const I₁ |>.const_mul a).add
        ((hint δ₂ hδ₂).div_const I₂ |>.const_mul b)) h_pt
  have hlog := Real.log_le_log (integral_exp_pos hint_comb) ((div_le_one hIab).mp h_int_le)
  rw [Real.log_mul (Real.rpow_pos_of_pos hI₁ a).ne' (Real.rpow_pos_of_pos hI₂ b).ne',
    Real.log_rpow hI₁, Real.log_rpow hI₂] at hlog; simpa only [smul_eq_mul] using hlog

private lemma convexOn_sSup_set {ι : Type*} {K : Set ι} (hK_ne : K.Nonempty) {S : Set ℝ}
    (hS : Convex ℝ S) {g : ι → ℝ → ℝ} (hg_conv : ∀ i ∈ K, ConvexOn ℝ S (g i))
    (hg_bdd : ∀ x ∈ S, BddAbove ((fun i ↦ g i x) '' K)) :
    ConvexOn ℝ S (fun x ↦ sSup ((fun i ↦ g i x) '' K)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ csSup_le (hK_ne.image _) ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  have h1 := (hg_conv i hi).2 hx hy ha hb hab
  have h2 := le_csSup (hg_bdd x hx) (Set.mem_image_of_mem (fun j ↦ g j x) hi)
  have h3 := le_csSup (hg_bdd y hy) (Set.mem_image_of_mem (fun j ↦ g j y) hi)
  simp only [smul_eq_mul] at h1 ⊢; nlinarith

private lemma convexOn_mul_const_right {S : Set ℝ} (hS : Convex ℝ S) (c : ℝ) :
    ConvexOn ℝ S (fun δ : ℝ ↦ δ * c) :=
  ⟨hS, fun x _ y _ a b _ _ _ ↦ by
    simp only [smul_eq_mul]
    linarith [show (a * x + b * y) * c = a * (x * c) + b * (y * c) by ring]⟩

private lemma convexOn_discountedIterate_param {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : 0 < γ) (hα : 0 < α)
    (n : ℕ) : ∀ π ∈ PortfolioSimplex d,
      ConvexOn ℝ (Set.Ioc 0 γ) (fun δ ↦ discountedIterate P c h α (r 1) n π δ) := by
  induction n with
  | zero => intro π _; exact convexOn_const 0 (convex_Ioc 0 γ)
  | succ n ih =>
    intro π hπ
    rcases discountedIterate_continuousOn_and_bdd (γ := γ) hr hch hα n with
      ⟨hn_cont, Mn, _, hn_bdd⟩
    have hn : IsContBdd γ (discountedIterate P c h α (r 1) n) Mn := ⟨hn_cont, hn_bdd⟩
    have h_inner_conv : ∀ π' ∈ PortfolioSimplex d, ConvexOn ℝ (Set.Ioc 0 γ) (fun δ ↦
        discountedBellmanInner P c h α (r 1) (discountedIterate P c h α (r 1) n) π π' δ) := by
      intro π' hπ'
      have h_log_int : ConvexOn ℝ (Set.Ioc 0 γ) (fun δ : ℝ ↦
          Real.log (∫ ω, Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
            discountedIterate P c h α (r 1) n (relativeShift π' (expVec (r 1 ω)))
              (δ * Real.exp (-α))) ∂P)) := by
        refine convexOn_log_integral_exp_of_convexOn (convex_Ioc 0 γ) (fun ω ↦ ?_) (fun δ hδ ↦ ?_)
        · have h_u := ih _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r 1 ω))
          refine (convexOn_mul_const_right (convex_Ioc 0 γ) _).add
            ⟨convex_Ioc 0 γ, fun x hx y hy a b ha hb hab ↦ ?_⟩
          have hx' : x * Real.exp (-α) ∈ Set.Ioc 0 γ := (discountedParamSet_eq_Ioc_of_pos hγ) ▸
            mul_exp_neg_mem_discountedParamSet ((discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hx) hα
          have hy' : y * Real.exp (-α) ∈ Set.Ioc 0 γ := (discountedParamSet_eq_Ioc_of_pos hγ) ▸
            mul_exp_neg_mem_discountedParamSet ((discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hy) hα
          simp only [smul_eq_mul]
          rw [show (a * x + b * y) * Real.exp (-α) =
            a * (x * Real.exp (-α)) + b * (y * Real.exp (-α)) by ring]
          simpa only [smul_eq_mul] using h_u.2 hx' hy' ha hb hab
        · exact integrable_exp_log_dot_add_v hr hch hn hα hπ hπ'
            ((discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hδ)
      refine ((convexOn_mul_const_right (convex_Ioc 0 γ)
        (Real.log (capitalDecay c h π π'))).add h_log_int).congr fun δ hδ ↦ ?_
      exact (discountedBellmanInner_eq_add_log hr hch hn hα hπ hπ'
        ((discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hδ)).symm
    refine (convexOn_sSup_set (portfolioSimplex_nonempty d) (convex_Ioc 0 γ) h_inner_conv
      fun δ hδ ↦ by
        rw [← discountedParamSet_eq_Ioc_of_pos hγ] at hδ
        simpa using bddAbove_signed_discountedBellmanInner hr hch hn hα hπ hδ 1 (by simp)).congr
      fun δ hδ ↦ ?_
    have hδ' : δ ∈ discountedParamSet γ := (discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hδ
    rw [discountedIterate_succ, discountedBellmanOp_eq_of_pos_of_bdd hr hch hn hα hπ hδ' hδ.1]

/-- Convexity in the risk-sensitivity parameter: for $\gamma > 0$, $\alpha > 0$, and
$\pi \in \mathcal{S}$, the map $\delta \mapsto v_\alpha(\pi, \delta)$ is convex on
$(0, \gamma]$. -/
theorem convexOn_discountedBellmanSol_param {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : 0 < γ) (hα : 0 < α)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    ConvexOn ℝ (Set.Ioc 0 γ) (fun δ ↦ discountedValueFn P c h α (r 1) π δ) := by
  refine ⟨convex_Ioc 0 γ, fun δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab ↦ ?_⟩
  have hδ₁' : δ₁ ∈ discountedParamSet γ := (discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hδ₁
  have hδ₂' : δ₂ ∈ discountedParamSet γ := (discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ hδ₂
  have hδ_comb' : a * δ₁ + b * δ₂ ∈ discountedParamSet γ :=
    (discountedParamSet_eq_Ioc_of_pos hγ).symm ▸ (convex_Ioc 0 γ hδ₁ hδ₂ ha hb hab)
  have h_rhs :=
    ((tendsto_const_nhds (x := a)).mul (tendsto_discountedIterate hr hch hα hπ hδ₁')).add
      ((tendsto_const_nhds (x := b)).mul (tendsto_discountedIterate hr hch hα hπ hδ₂'))
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto (tendsto_discountedIterate hr hch hα hπ hδ_comb') h_rhs
    (Eventually.of_forall fun n ↦ by
      simpa only [smul_eq_mul] using
        (convexOn_discountedIterate_param hr hch hγ hα n π hπ).2 hδ₁ hδ₂ ha hb hab)

/-- Existence of a continuous, bounded solution $v_\alpha$ to `\eqref{eq:Bellman1.d}` for
$\gamma > 0$ that is convex in $\delta \in (0, \gamma]$. -/
theorem exists_convex_discountedBellmanSol {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : 0 < γ) (hα : 0 < α) :
    ∃ v_α : (Fin d → ℝ) → ℝ → ℝ,
      ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
        (PortfolioSimplex d ×ˢ discountedParamSet γ) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M) ∧
      IsDiscountedBellmanSol P c h γ α (r 1) v_α ∧
      ∀ π ∈ PortfolioSimplex d, ConvexOn ℝ (Set.Ioc 0 γ) (fun δ ↦ v_α π δ) := by
  rcases discountedValueFn_bdd (γ := γ) hr hch hα with ⟨M, _, hM⟩
  exact ⟨discountedValueFn P c h α (r 1), discountedValueFn_continuousOn (γ := γ) hr hch hα,
    ⟨M, hM⟩, discountedValueFn_isDiscountedBellmanSol hr hch hα,
    fun π hπ ↦ convexOn_discountedBellmanSol_param hr hch hγ hα hπ⟩

end SpanAndConvexity

end Papers.arxiv_2201_02828
