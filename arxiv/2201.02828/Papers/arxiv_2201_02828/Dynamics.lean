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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_2201_02828.Model

/-!
# Portfolio Wealth Dynamics, Lemma 2.1, and Relative Shift Map

This module formalizes portfolio wealth, self-financing rebalancing, loading factors, Lemma 2.1,
the relative shift map $G(x, y) = (x \cdot y)/\langle x, y\rangle$, and
pointwise single-period log-growth bounds from Section 2 and Section 3 of Marcin Pitera and
Łukasz Stettner, *"Discrete-time risk sensitive
portfolio optimization with proportional transaction costs"* (`arXiv:2201.02828v1`).

## Main declarations

- `Papers.arxiv_2201_02828.portfolioWealth`,
  `Papers.arxiv_2201_02828.IsSelfFinancingStep`,
  `Papers.arxiv_2201_02828.loadingFactor`: wealth $\langle N, S\rangle$, self-financing
  rebalancing `\eqref{eq:self-financing}`, and factor loadings `\eqref{eq:pi}`.
- `Papers.arxiv_2201_02828.wealth_ratio_eq_capitalDecay`,
  `exists_capitalDecay_of_validCostRates`: Lemma 2.1 expressing $W(t)/W(t-)$ as $s(\pi(t-),
  \pi(t))$.
- `Papers.arxiv_2201_02828.expVec`, `Papers.arxiv_2201_02828.relativeShift`,
  `Papers.arxiv_2201_02828.loadingFactor_pre_eq_relativeShift`: price shifts $w = e^r$, shift
  map $G(x, y)$, and the pre-rebalancing identity $\pi(t-) = G(\pi(t-1), w(t))$.
- `Papers.arxiv_2201_02828.minLogReturn`, `Papers.arxiv_2201_02828.maxLogReturn`,
  `Papers.arxiv_2201_02828.minLogReturn_add_log_lower_le_step`,
  `Papers.arxiv_2201_02828.step_le_maxLogReturn`: pointwise log-return bounds for single-step
  log-wealth increments.

## Source correspondence

- `\eqref{eq:Wt}`: `portfolioWealth`
- `\eqref{eq:self-financing}`: `IsSelfFinancingStep`
- `\eqref{eq:pi}`: `loadingFactor`
- : `wealth_ratio_eq_capitalDecay`, `exists_capitalDecay_of_validCostRates`
- Section 2 relative shift map $G(x, y)$ and $w(t) = e^{r(t)}$: `expVec`, `relativeShift`,
  `loadingFactor_pre_eq_relativeShift`
- Section 3 pointwise bounds for Lemma 3.1 and Theorem 3.2:
  `minLogReturn_add_log_lower_le_step`, `step_le_maxLogReturn`

## Formalization Notes

None in this module (the $F(1, x, x) = 1$ note for Lemma 2.1 appears in
`Papers/arxiv_2201_02828/Model.lean`).
-/

@[expose] public section

open Finset Filter Topology

namespace Papers.arxiv_2201_02828

/-! ### 1. Wealth, self-financing rebalancing, and Lemma 2.1 -/

/-- Portfolio wealth $W = \langle N, S\rangle$ associated with asset volume vector
$N \in \mathbb{R}^d$ and price vector $S \in \mathbb{R}^d$ (`\eqref{eq:Wt}`). -/
def portfolioWealth {d : ℕ} (N S : Fin d → ℝ) : ℝ :=
  N ⬝ᵥ S

lemma portfolioWealth_def {d : ℕ} (N S : Fin d → ℝ) :
    portfolioWealth N S = N ⬝ᵥ S :=
  rfl

/-- The self-financing rebalancing condition
$W(t) = W(t-) - d((N(t) - N(t-1)) \cdot S(t))$ (`\eqref{eq:self-financing}`). -/
def IsSelfFinancingStep {d : ℕ} (c h N_pre N_post S : Fin d → ℝ) : Prop :=
  portfolioWealth N_post S =
    portfolioWealth N_pre S - transactionCostPenalty c h (hadamardProd (N_post - N_pre) S)

@[simp, grind =]
lemma isSelfFinancingStep_iff {d : ℕ} {c h N_pre N_post S : Fin d → ℝ} :
    IsSelfFinancingStep c h N_pre N_post S ↔
      portfolioWealth N_post S =
        portfolioWealth N_pre S - transactionCostPenalty c h (hadamardProd (N_post - N_pre) S) :=
  Iff.rfl

/-- Portfolio loading factor (capital weight) vector $\pi = (N \cdot S) / W$ (`\eqref{eq:pi}`). -/
noncomputable def loadingFactor {d : ℕ} (N S : Fin d → ℝ) : Fin d → ℝ :=
  (portfolioWealth N S)⁻¹ • hadamardProd N S

lemma loadingFactor_def {d : ℕ} (N S : Fin d → ℝ) :
    loadingFactor N S = (portfolioWealth N S)⁻¹ • hadamardProd N S :=
  rfl

@[simp]
lemma loadingFactor_apply {d : ℕ} (N S : Fin d → ℝ) (i : Fin d) :
    loadingFactor N S i = (portfolioWealth N S)⁻¹ * (N i * S i) :=
  rfl

/-- **Lemma 2.1** (, equation form): for any self-financing rebalancing step
with positive pre- and post-rebalancing wealth and loading factors in $\mathcal{S}$, the wealth
ratio $W(t)/W(t-)$ equals $s(\pi(t-), \pi(t))$. -/
theorem wealth_ratio_eq_capitalDecay {d : ℕ} [NeZero d] {c h N_pre N_post S : Fin d → ℝ}
    (hch : IsValidCostRates c h)
    (hW_pre : 0 < portfolioWealth N_pre S)
    (hW_post : 0 < portfolioWealth N_post S)
    (hπ_pre : loadingFactor N_pre S ∈ PortfolioSimplex d)
    (hπ_post : loadingFactor N_post S ∈ PortfolioSimplex d)
    (hsf : IsSelfFinancingStep c h N_pre N_post S) :
    portfolioWealth N_post S / portfolioWealth N_pre S =
      capitalDecay c h (loadingFactor N_pre S) (loadingFactor N_post S) := by
  symm
  rw [capitalDecay_eq_iff hch hπ_pre hπ_post]
  set W_pre := portfolioWealth N_pre S
  set W_post := portfolioWealth N_post S
  have hW_pre_ne : W_pre ≠ 0 := ne_of_gt hW_pre
  have hW_post_ne : W_post ≠ 0 := ne_of_gt hW_post
  have h_vec : (W_post / W_pre) • loadingFactor N_post S - loadingFactor N_pre S =
      W_pre⁻¹ • hadamardProd (N_post - N_pre) S := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, loadingFactor_apply, hadamardProd_apply]
    have h_cancel : (W_post / W_pre) * (W_post⁻¹ * (N_post i * S i)) =
        W_pre⁻¹ * (N_post i * S i) := by
      field_simp [hW_pre_ne, hW_post_ne]
    rw [h_cancel]
    ring
  rw [capitalDecayAux_def, h_vec,
    transactionCostPenalty_smul_nonneg c h _ (inv_nonneg.mpr (le_of_lt hW_pre))]
  have hsf_eq : W_post + transactionCostPenalty c h (hadamardProd (N_post - N_pre) S) = W_pre := by
    linarith [isSelfFinancingStep_iff.mp hsf]
  calc W_post / W_pre + W_pre⁻¹ * transactionCostPenalty c h (hadamardProd (N_post - N_pre) S)
      = (W_post + transactionCostPenalty c h (hadamardProd (N_post - N_pre) S)) / W_pre := by
        ring
    _ = W_pre / W_pre := by rw [hsf_eq]
    _ = 1 := div_self hW_pre_ne

/-- **Lemma 2.1** (, existential form): under valid cost rates, there exist
$\tilde{s} \in (0, 1)$ and a continuous function $s : \mathcal{S}^2 \to [\tilde{s}, 1]$ such that
$W(t)/W(t-) = s(\pi(t-), \pi(t))$ for every self-financing rebalancing step. -/
theorem exists_capitalDecay_of_validCostRates {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) :
    ∃ s_tilde ∈ Set.Ioo (0 : ℝ) 1,
      ∃ s : (Fin d → ℝ) → (Fin d → ℝ) → ℝ,
        ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ s p.1 p.2)
          (PortfolioSimplex d ×ˢ PortfolioSimplex d) ∧
        (∀ x ∈ PortfolioSimplex d, ∀ y ∈ PortfolioSimplex d, s x y ∈ Set.Icc s_tilde 1) ∧
        ∀ N_pre N_post S : Fin d → ℝ,
          0 < portfolioWealth N_pre S →
          0 < portfolioWealth N_post S →
          loadingFactor N_pre S ∈ PortfolioSimplex d →
          loadingFactor N_post S ∈ PortfolioSimplex d →
          IsSelfFinancingStep c h N_pre N_post S →
          portfolioWealth N_post S / portfolioWealth N_pre S =
            s (loadingFactor N_pre S) (loadingFactor N_post S) :=
  ⟨capitalDecayLowerBound c h, capitalDecayLowerBound_mem_Ioo hch, capitalDecay c h,
    continuousOn_capitalDecay hch, fun _ hx _ hy ↦ capitalDecay_mem_Icc hch hx hy,
    fun _ _ _ hW_pre hW_post hπ_pre hπ_post hsf ↦
      wealth_ratio_eq_capitalDecay hch hW_pre hW_post hπ_pre hπ_post hsf⟩

/-! ### 2. Relative shift process $w(t) = e^{r(t)}$ and shift map $G(x, y)$ -/

/-- Component-wise exponential map $w = e^r = (e^{r_1}, \dots, e^{r_d})$ converting log-returns
$r \in \mathbb{R}^d$ into relative price shifts $w \in (0, \infty)^d$. -/
noncomputable def expVec {d : ℕ} (r : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.exp (r i)

lemma expVec_def {d : ℕ} (r : Fin d → ℝ) : expVec r = fun i ↦ Real.exp (r i) :=
  rfl

@[simp]
lemma expVec_apply {d : ℕ} (r : Fin d → ℝ) (i : Fin d) : expVec r i = Real.exp (r i) :=
  rfl

/-- Every coordinate of the relative price shift vector $e^r$ is strictly positive. -/
lemma expVec_pos {d : ℕ} (r : Fin d → ℝ) (i : Fin d) : 0 < expVec r i :=
  Real.exp_pos (r i)

/-- Measurability of the exponential map $r \mapsto e^r$. -/
lemma measurable_expVec {d : ℕ} : Measurable (expVec (d := d)) := by
  rw [measurable_pi_iff]
  intro i
  exact Real.continuous_exp.measurable.comp (measurable_pi_apply i)

/-- The relative portfolio shift map $G(x, y) = (x \cdot y) / \langle x, y\rangle$ mapping
post-rebalancing weights $x = \pi(t-1)$ and relative asset shifts $y = w(t)$ to pre-rebalancing
weights $\pi(t-) = G(\pi(t-1), w(t))$. -/
noncomputable def relativeShift {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (x i * y i) / (x ⬝ᵥ y)

lemma relativeShift_def {d : ℕ} (x y : Fin d → ℝ) :
    relativeShift x y = fun i ↦ (x i * y i) / (x ⬝ᵥ y) :=
  rfl

@[simp]
lemma relativeShift_apply {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    relativeShift x y i = (x i * y i) / (x ⬝ᵥ y) :=
  rfl

/-- For any portfolio weight $x \in \mathcal{S}$ and strictly positive shift vector
$y \in (0, \infty)^d$, their inner product $\langle x, y\rangle$ is strictly positive. -/
lemma dotProduct_pos_of_mem_portfolioSimplex {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (hy : ∀ i, 0 < y i) :
    0 < x ⬝ᵥ y := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  have h_sum_ne : ∑ i : Fin d, x i ≠ 0 := by rw [hx1]; exact one_ne_zero
  rcases Finset.exists_ne_zero_of_sum_ne_zero h_sum_ne with ⟨i₀, hi₀_mem, hi₀_ne⟩
  have hxi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx0 i₀) (Ne.symm hi₀_ne)
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hx0 i) (le_of_lt (hy i)))
    ⟨i₀, hi₀_mem, mul_pos hxi₀_pos (hy i₀)⟩

/-- For any portfolio weight $x \in \mathcal{S}$ and log-return vector $r \in \mathbb{R}^d$,
$\langle x, e^r\rangle > 0$. -/
lemma dotProduct_expVec_pos {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (r : Fin d → ℝ) :
    0 < x ⬝ᵥ expVec r :=
  dotProduct_pos_of_mem_portfolioSimplex hx (expVec_pos r)

/-- The relative shift map $G(x, y)$ maps $\mathcal{S} \times (0, \infty)^d$ into $\mathcal{S}$. -/
lemma relativeShift_mem_portfolioSimplex {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (hy : ∀ i, 0 < y i) :
    relativeShift x y ∈ PortfolioSimplex d := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have h_pos : 0 < x ⬝ᵥ y := dotProduct_pos_of_mem_portfolioSimplex hx hy
  rw [mem_portfolioSimplex_iff]
  refine ⟨fun i ↦ div_nonneg (mul_nonneg (hx0 i) (le_of_lt (hy i))) (le_of_lt h_pos), ?_⟩
  simp only [relativeShift_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt h_pos)

/-- For any $x \in \mathcal{S}$ and log-return vector $r \in \mathbb{R}^d$,
$G(x, e^r) \in \mathcal{S}$. -/
lemma relativeShift_expVec_mem_portfolioSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (r : Fin d → ℝ) :
    relativeShift x (expVec r) ∈ PortfolioSimplex d :=
  relativeShift_mem_portfolioSimplex hx (expVec_pos r)

/-- For any fixed log-return vector $r \in \mathbb{R}^d$, the relative shift map
$x \mapsto G(x, e^r)$ is continuous on $\mathcal{S}$. -/
lemma continuousOn_relativeShift_expVec {d : ℕ} (r : Fin d → ℝ) :
    ContinuousOn (fun x ↦ relativeShift x (expVec r)) (PortfolioSimplex d) := by
  rw [continuousOn_pi]
  intro i
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((continuous_apply i).mul continuous_const).continuousOn
  · exact (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).mul continuous_const).continuousOn
  · intro x hx
    exact ne_of_gt (dotProduct_expVec_pos hx r)

/-- Joint continuity of $(x, r) \mapsto G(x, e^r)$ on $\mathcal{S} \times \mathbb{R}^d$. -/
lemma continuousOn_relativeShift_expVec_prod {d : ℕ} :
    ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ relativeShift p.1 (expVec p.2))
      (PortfolioSimplex d ×ˢ Set.univ) := by
  rw [continuousOn_pi]
  intro i
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (((continuous_apply i).comp continuous_fst).mul
      (Real.continuous_exp.comp ((continuous_apply i).comp continuous_snd))).continuousOn
  · exact (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_fst).mul
        (Real.continuous_exp.comp ((continuous_apply j).comp continuous_snd))).continuousOn
  · intro p hp
    exact ne_of_gt (dotProduct_expVec_pos hp.1 p.2)

/-- Measurability of $(x, r) \mapsto G(x, e^r)$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
lemma measurable_relativeShift_expVec {d : ℕ} :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ relativeShift p.1 (expVec p.2)) := by
  rw [measurable_pi_iff]
  intro i
  refine Measurable.div ?_ ?_
  · exact ((measurable_pi_apply i).comp measurable_fst).mul
      (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  · exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).mul
        (Real.continuous_exp.measurable.comp ((measurable_pi_apply j).comp measurable_snd))

/-- The pre-rebalancing loading factor $\pi(t-) = (N(t-1) \cdot S(t)) / W(t-)$ satisfies the
controlled Markov evolution identity $\pi(t-) = G(\pi(t-1), w(t))$ where
$w_i(t) = S_i(t) / S_i(t-1)$. -/
lemma loadingFactor_pre_eq_relativeShift {d : ℕ} {N_prev S_prev S_curr : Fin d → ℝ}
    (hS_prev : ∀ i, S_prev i ≠ 0)
    (hW_prev : portfolioWealth N_prev S_prev ≠ 0)
    (hW_curr : portfolioWealth N_prev S_curr ≠ 0) :
    loadingFactor N_prev S_curr =
      relativeShift (loadingFactor N_prev S_prev) (fun i ↦ S_curr i / S_prev i) := by
  have h_term : ∀ i : Fin d,
      loadingFactor N_prev S_prev i * (S_curr i / S_prev i) =
        (portfolioWealth N_prev S_prev)⁻¹ * (N_prev i * S_curr i) := by
    intro i
    simp only [loadingFactor_apply]
    have hSi := hS_prev i
    field_simp [hSi]
  have h_dot : loadingFactor N_prev S_prev ⬝ᵥ (fun i ↦ S_curr i / S_prev i) =
      (portfolioWealth N_prev S_prev)⁻¹ * portfolioWealth N_prev S_curr := by
    simp only [dotProduct, h_term, ← Finset.mul_sum, portfolioWealth_def]
  ext i
  rw [relativeShift_apply, h_term i, h_dot, loadingFactor_apply]
  field_simp [hW_prev, hW_curr]

/-! ### 3. Pointwise single-step log-return bounds -/

/-- Minimum single-period asset log-return $r_-(t) = \min_{i=1,\dots,d} r_i(t)$. -/
noncomputable def minLogReturn {d : ℕ} [NeZero d] (r : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty r

/-- Maximum single-period asset log-return $r_+(t) = \max_{i=1,\dots,d} r_i(t)$. -/
noncomputable def maxLogReturn {d : ℕ} [NeZero d] (r : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

lemma minLogReturn_def {d : ℕ} [NeZero d] (r : Fin d → ℝ) :
    minLogReturn r = Finset.univ.inf' Finset.univ_nonempty r :=
  rfl

lemma maxLogReturn_def {d : ℕ} [NeZero d] (r : Fin d → ℝ) :
    maxLogReturn r = Finset.univ.sup' Finset.univ_nonempty r :=
  rfl

lemma minLogReturn_le {d : ℕ} [NeZero d] (r : Fin d → ℝ) (i : Fin d) :
    minLogReturn r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)

lemma le_maxLogReturn {d : ℕ} [NeZero d] (r : Fin d → ℝ) (i : Fin d) :
    r i ≤ maxLogReturn r :=
  Finset.le_sup' r (Finset.mem_univ i)

lemma measurable_minLogReturn {d : ℕ} [NeZero d] : Measurable (minLogReturn (d := d)) := by
  unfold minLogReturn
  fun_prop

lemma measurable_maxLogReturn {d : ℕ} [NeZero d] : Measurable (maxLogReturn (d := d)) := by
  unfold maxLogReturn
  fun_prop

/-- For any portfolio weight $x \in \mathcal{S}$ and log-return vector $r \in \mathbb{R}^d$,
$\min_i r_i \le \ln \langle x, e^r\rangle$. -/
lemma minLogReturn_le_log_dotProduct_expVec {d : ℕ} [NeZero d] {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (r : Fin d → ℝ) :
    minLogReturn r ≤ Real.log (x ⬝ᵥ expVec r) := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  have h_exp : Real.exp (minLogReturn r) ≤ x ⬝ᵥ expVec r := by
    calc Real.exp (minLogReturn r)
        = (∑ i : Fin d, x i) * Real.exp (minLogReturn r) := by rw [hx1, one_mul]
      _ = ∑ i : Fin d, x i * Real.exp (minLogReturn r) := by rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin d, x i * Real.exp (r i) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hx0 i)
          exact Real.exp_le_exp.mpr (minLogReturn_le r i)
  rw [← Real.log_exp (minLogReturn r)]
  exact Real.log_le_log (Real.exp_pos _) h_exp

/-- For any portfolio weight $x \in \mathcal{S}$ and log-return vector $r \in \mathbb{R}^d$,
$\ln \langle x, e^r\rangle \le \max_i r_i$. -/
lemma log_dotProduct_expVec_le_maxLogReturn {d : ℕ} [NeZero d] {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (r : Fin d → ℝ) :
    Real.log (x ⬝ᵥ expVec r) ≤ maxLogReturn r := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  have h_exp : x ⬝ᵥ expVec r ≤ Real.exp (maxLogReturn r) := by
    calc ∑ i : Fin d, x i * Real.exp (r i)
        ≤ ∑ i : Fin d, x i * Real.exp (maxLogReturn r) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hx0 i)
          exact Real.exp_le_exp.mpr (le_maxLogReturn r i)
      _ = (∑ i : Fin d, x i) * Real.exp (maxLogReturn r) := by rw [← Finset.sum_mul]
      _ = Real.exp (maxLogReturn r) := by rw [hx1, one_mul]
  rw [← Real.log_exp (maxLogReturn r)]
  exact Real.log_le_log (dotProduct_expVec_pos hx r) h_exp

/-- Pointwise single-step log-growth lower bound used in Lemma 3.1 and
Theorem 3.2:
$\min_i r_i + \ln \tilde{s} \le \ln \langle y, e^r\rangle + \ln s(x, y)$ for all
$x, y \in \mathcal{S}$. -/
lemma minLogReturn_add_log_lower_le_step {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d)
    (r : Fin d → ℝ) :
    minLogReturn r + Real.log (capitalDecayLowerBound c h) ≤
      Real.log (y ⬝ᵥ expVec r) + Real.log (capitalDecay c h x y) := by
  refine add_le_add (minLogReturn_le_log_dotProduct_expVec hy r) ?_
  exact Real.log_le_log (capitalDecayLowerBound_pos hch) (capitalDecay_mem_Icc hch hx hy).1

/-- Pointwise single-step log-growth upper bound used in Lemma 3.1 and
Theorem 3.2:
$\ln \langle y, e^r\rangle + \ln s(x, y) \le \max_i r_i$ for all $x, y \in \mathcal{S}$. -/
lemma step_le_maxLogReturn {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d)
    (r : Fin d → ℝ) :
    Real.log (y ⬝ᵥ expVec r) + Real.log (capitalDecay c h x y) ≤ maxLogReturn r := by
  have h_log_le_zero : Real.log (capitalDecay c h x y) ≤ 0 :=
    Real.log_nonpos (le_of_lt (capitalDecay_pos hch hx hy)) (capitalDecay_mem_Icc hch hx hy).2
  linarith [log_dotProduct_expVec_le_maxLogReturn hy r]

end Papers.arxiv_2201_02828
