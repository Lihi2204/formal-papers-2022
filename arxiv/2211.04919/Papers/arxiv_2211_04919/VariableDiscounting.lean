module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Topology.ContinuousMap.Ordered
public import Papers.arxiv_2211_04919.IFSm

/-!
# Variable Discounting, Matkowski Fixed Points, and Discounted Log-Transfer Operators

Variable-discounting dynamic programming machinery (Cioletti–Oliveira 2019) from Section 2
(`\label{basics}`, lines 532–545) of Jader E. Brasil, Elismar R. Oliveira, and Rafael Rigão Souza,
*Thermodynamic formalism for general iterated function systems with measures* (`arXiv:2211.04919v1`,
https://arxiv.org/abs/2211.04919).

## Main declarations

- `IsVariableDiscountFun`, `existsUnique_fixedPt_of_isVariableDiscountFun`, `contractionModulus`,
  `abs_sub_le_contractionModulus`, `IsAdmissibleDiscountSeq`, `stdLinearDiscountSeq`,
  `isAdmissibleDiscountSeq_stdLinearDiscountSeq`: variable discount functions, Matkowski's
  fixed-point theorem, contraction moduli, and admissible discount sequences.
- `nonnegShiftPotential`, `discountedLogTransferOp`, `existsUnique_discountedLogTransferFixedPt`,
  `discountedFixedPoint`, `discountedFixedPoint_nonneg`, `discountedFixedPoint_eq`,
  `existsUnique_unshiftedDiscountedFixedPoint`: discounted log-transfer operators and fixed points
  $w_n$.

## Source correspondence

- `arXiv:2211.04919v1`, Section 2 (`\label{basics}`, lines 532–545):
  `IsVariableDiscountFun`, `contractionModulus`, `IsAdmissibleDiscountSeq`,
  `discountedLogTransferOp`, `existsUnique_discountedLogTransferFixedPt`, `discountedFixedPoint`,
  `existsUnique_unshiftedDiscountedFixedPoint`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 2. Variable Discount Functions, Matkowski's Theorem, and Admissible Sequences -/

section VariableDiscounting
/-- A real function $\delta : \mathbb{R} \to \mathbb{R}$ is a *variable discount function* on $[0,
\infty)$ if $\delta(0) = 0$, $\delta(t) \ge 0$ for all $t \ge 0$, $\delta$ is nondecreasing on $[0,
\infty)$, and $\lim_{k \to \infty} \delta^{[k]}(t) = 0$ for every $t > 0$. -/
def IsVariableDiscountFun (δ : ℝ → ℝ) : Prop :=
  δ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ δ t) ∧ MonotoneOn δ (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun k : ℕ ↦ (δ^[k]) t) atTop (𝓝 0)

theorem isVariableDiscountFun_def (δ : ℝ → ℝ) :
    IsVariableDiscountFun δ = (δ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ δ t) ∧ MonotoneOn δ (Set.Ici 0) ∧
        ∀ t : ℝ, 0 < t → Tendsto (fun k : ℕ ↦ (δ^[k]) t) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isVariableDiscountFun_iff {δ : ℝ → ℝ} : IsVariableDiscountFun δ ↔
      δ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ δ t) ∧ MonotoneOn δ (Set.Ici 0) ∧
        ∀ t : ℝ, 0 < t → Tendsto (fun k : ℕ ↦ (δ^[k]) t) atTop (𝓝 0) := by rfl

/-- Evaluation $\delta(0) = 0$ for a variable discount function. -/
theorem IsVariableDiscountFun.map_zero {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ) : δ 0 = 0 := hδ.1

/-- Nonnegativity $\delta(t) \ge 0$ on $[0, \infty)$ for a variable discount function. -/
theorem IsVariableDiscountFun.apply_nonneg {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ δ t :=
  hδ.2.1 t ht

/-- Monotonicity on $[0, \infty)$ of a variable discount function. -/
theorem IsVariableDiscountFun.monotoneOn {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ) :
    MonotoneOn δ (Set.Ici 0) :=
  hδ.2.2.1

/-- Iterate decay $\lim_{k \to \infty} \delta^{[k]}(t) = 0$ for $t > 0$. -/
theorem IsVariableDiscountFun.tendsto_iterate_of_pos {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ)
    {t : ℝ} (ht : 0 < t) : Tendsto (fun k : ℕ ↦ (δ^[k]) t) atTop (𝓝 0) :=
  hδ.2.2.2 t ht

private lemma IsVariableDiscountFun.iterate_nonneg {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (δ^[k]) t := by
  induction k with
  | zero => exact ht
  | succ m ih => rw [Function.iterate_succ_apply']; exact hδ.apply_nonneg ih

private lemma IsVariableDiscountFun.iterate_zero {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ)
    (k : ℕ) : (δ^[k]) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, hδ.map_zero]

private lemma IsVariableDiscountFun.tendsto_iterate_of_nonneg {δ : ℝ → ℝ}
    (hδ : IsVariableDiscountFun δ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ ↦ (δ^[k]) t) atTop (𝓝 0) :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h, hδ.iterate_zero]) hδ.tendsto_iterate_of_pos

/-- Every variable discount function satisfies strict contraction $\delta(t) < t$ for all $t > 0$.
-/
theorem IsVariableDiscountFun.lt_self {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ) {t : ℝ}
    (ht : 0 < t) : δ t < t := by
  by_contra hge
  have hle : t ≤ δ t := not_lt.mp hge
  have hiter : ∀ k : ℕ, t ≤ (δ^[k]) t := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hle.trans (hδ.monotoneOn ht.le (hδ.iterate_nonneg m ht.le) ih)
  linarith [ge_of_tendsto (hδ.tendsto_iterate_of_pos ht) (Eventually.of_forall hiter)]

/-- Every variable discount function satisfies $\delta(t) \le t$ for all $t \ge 0$. -/
theorem IsVariableDiscountFun.le_self {δ : ℝ → ℝ} (hδ : IsVariableDiscountFun δ) {t : ℝ}
    (ht : 0 ≤ t) : δ t ≤ t :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h, hδ.map_zero]) (fun h ↦ (hδ.lt_self h).le)

/-- **Matkowski's Fixed-Point Theorem**: on any nonempty complete metric space $M$, if $T : M \to
M$ satisfies $d(Tx, Ty) \le \gamma(d(x, y))$ for a variable discount function $\gamma$, then $T$
has a unique fixed point $x_\star \in M$ and every Picard orbit $T^{[k]}(x_0)$ converges to
$x_\star$. -/
theorem existsUnique_fixedPt_of_isVariableDiscountFun {M : Type*} [MetricSpace M]
    [CompleteSpace M] [Nonempty M] {T : M → M} {γ : ℝ → ℝ}
    (hγ : IsVariableDiscountFun γ) (hT : ∀ x y : M, dist (T x) (T y) ≤ γ (dist x y)) :
    ∃! x : M, Function.IsFixedPt T x ∧ ∀ x₀ : M, Tendsto (fun k : ℕ ↦ (T^[k]) x₀) atTop (𝓝 x) := by
  have hT_cont : Continuous T := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa using (hT x y).trans (hγ.le_self dist_nonneg)).continuous
  have hdist_iter : ∀ x y : M, Tendsto (fun k : ℕ ↦ dist ((T^[k]) x) ((T^[k]) y)) atTop (𝓝 0) := by
    intro x y
    have hle : ∀ k : ℕ, dist ((T^[k]) x) ((T^[k]) y) ≤ (γ^[k]) (dist x y) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        simp only [Function.iterate_succ_apply']
        exact (hT _ _).trans (hγ.monotoneOn dist_nonneg (hγ.iterate_nonneg m dist_nonneg) ih)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hγ.tendsto_iterate_of_nonneg dist_nonneg) (fun _ ↦ dist_nonneg) hle
  obtain ⟨z₀⟩ := ‹Nonempty M›
  have hcauchy : CauchySeq (fun k : ℕ ↦ (T^[k]) z₀) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hr : 0 < ε / 3 := by positivity
    have hstep : Tendsto (fun k : ℕ ↦ dist ((T^[k]) z₀) (T ((T^[k]) z₀))) atTop (𝓝 0) :=
      (hdist_iter z₀ (T z₀)).congr fun k ↦ by
        rw [← Function.iterate_succ_apply T k z₀, Function.iterate_succ_apply' T k z₀]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep (ε / 3 - γ (ε / 3))
      (sub_pos.mpr (hγ.lt_self hr))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hz : dist ((T^[N]) z₀) (T ((T^[N]) z₀)) ≤ ε / 3 - γ (ε / 3) := by
      have hNN := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hNN; exact hNN.le
    have hball : Set.MapsTo T (Metric.closedBall ((T^[N]) z₀) (ε / 3))
        (Metric.closedBall ((T^[N]) z₀) (ε / 3)) := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_comm] at hw ⊢
      calc
        dist ((T^[N]) z₀) (T w)
          ≤ dist ((T^[N]) z₀) (T ((T^[N]) z₀)) + dist (T ((T^[N]) z₀)) (T w) := dist_triangle _ _ _
        _ ≤ (ε / 3 - γ (ε / 3)) + γ (dist ((T^[N]) z₀) w) := add_le_add hz (hT _ _)
        _ ≤ (ε / 3 - γ (ε / 3)) + γ (ε / 3) :=
            add_le_add_right (hγ.monotoneOn dist_nonneg hr.le hw) _
        _ = ε / 3 := sub_add_cancel _ _
    have hmem : ∀ k ≥ N, dist ((T^[k]) z₀) ((T^[N]) z₀) ≤ ε / 3 := fun k hk ↦ by
      have hk_eq : (T^[k]) z₀ = (T^[k - N]) ((T^[N]) z₀) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
      rw [hk_eq, ← Metric.mem_closedBall]
      exact (hball.iterate (k - N)) (Metric.mem_closedBall_self hr.le)
    have hmem_n : dist ((T^[N]) z₀) ((T^[n]) z₀) ≤ ε / 3 := by rw [dist_comm]; exact hmem n hn
    calc
      dist ((T^[m]) z₀) ((T^[n]) z₀)
        ≤ dist ((T^[m]) z₀) ((T^[N]) z₀) + dist ((T^[N]) z₀) ((T^[n]) z₀) := dist_triangle _ _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add (hmem m hm) hmem_n
      _ < ε := by linarith
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_fix : Function.IsFixedPt T x_star := tendsto_nhds_unique
      (((hT_cont.tendsto x_star).comp hx_lim).congr fun k ↦
        (Function.iterate_succ_apply' T k z₀).symm)
      ((tendsto_add_atTop_iff_nat 1).mpr hx_lim)
  refine ⟨x_star, ⟨hx_fix, fun x₀ ↦ ?_⟩, ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact (hdist_iter x₀ x_star).congr fun k ↦ by rw [hx_fix.iterate k]
  · rintro y ⟨hy_fix, -⟩
    by_contra hne; exact lt_irrefl (dist y x_star) (calc
        dist y x_star = dist (T y) (T x_star) := by rw [hy_fix.eq, hx_fix.eq]
        _ ≤ γ (dist y x_star) := hT y x_star
        _ < dist y x_star := hγ.lt_self (dist_pos.mpr hne))

/-- The contraction modulus $\gamma_\delta(t) = \sup_{s \ge 0} |\delta(s + t) - \delta(s)|$ of a
function $\delta : \mathbb{R} \to \mathbb{R}$ for $t \ge 0$ (extended by $0$ on $(-\infty, 0)$). -/
noncomputable def contractionModulus (δ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then sSup ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0) else 0

theorem contractionModulus_def (δ : ℝ → ℝ) (t : ℝ) : contractionModulus δ t =
      if 0 ≤ t then sSup ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0) else 0 := by rfl

@[simp, grind =]
theorem contractionModulus_zero (δ : ℝ → ℝ) : contractionModulus δ 0 = 0 := by
  simp [contractionModulus_def]

/-- Fundamental increment bound $|\delta(a) - \delta(b)| \le \gamma_\delta(|a - b|)$ for $a, b \ge
0$ whenever the increment set of $\delta$ is bounded above. -/
theorem abs_sub_le_contractionModulus {δ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |δ a - δ b| ≤ contractionModulus δ |a - b| := by
  rw [contractionModulus_def]; simp only [abs_nonneg, ↓reduceIte]
  rcases le_total b a with hba | hab
  · have h_eq : |δ a - δ b| = |δ (b + |a - b|) - δ b| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hba), add_sub_cancel]
    exact h_eq ▸ le_csSup (hbdd |a - b| (abs_nonneg _)) ⟨b, hb, rfl⟩
  · have h_eq : |δ a - δ b| = |δ (a + |a - b|) - δ a| := by
      rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), add_sub_cancel]
    exact h_eq ▸ le_csSup (hbdd |a - b| (abs_nonneg _)) ⟨a, ha, rfl⟩

/-- Admissibility conditions on a sequence $(\delta_n)_{n \in \mathbb{N}}$ of variable discount
functions (Cioletti–Oliveira 2019, Section 2 lines 540–544). -/
def IsAdmissibleDiscountSeq (δ : ℕ → ℝ → ℝ) : Prop := (∀ n : ℕ, IsVariableDiscountFun (δ n)) ∧
    (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ n (s + t) - δ n s|) '' Set.Ici 0)) ∧
    (∀ n : ℕ, IsVariableDiscountFun (contractionModulus (δ n))) ∧
    (∀ n : ℕ, δ n 0 = 0 ∧ ∀ t : ℝ, 0 < t → δ n t ≤ t) ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ ↦ δ n t) atTop (𝓝 t)) ∧
    ∀ α : ℝ, 0 < α → TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ δ n (t + α) - δ n t)
        (fun _ : ℝ ↦ α) atTop (Set.Ioi 0)

theorem isAdmissibleDiscountSeq_def (δ : ℕ → ℝ → ℝ) :
    IsAdmissibleDiscountSeq δ = ((∀ n : ℕ, IsVariableDiscountFun (δ n)) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ n (s + t) - δ n s|) '' Set.Ici 0)) ∧
        (∀ n : ℕ, IsVariableDiscountFun (contractionModulus (δ n))) ∧
        (∀ n : ℕ, δ n 0 = 0 ∧ ∀ t : ℝ, 0 < t → δ n t ≤ t) ∧
        (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ ↦ δ n t) atTop (𝓝 t)) ∧
        ∀ α : ℝ, 0 < α → TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ δ n (t + α) - δ n t)
            (fun _ : ℝ ↦ α) atTop (Set.Ioi 0)) := by rfl

@[simp, grind =]
theorem isAdmissibleDiscountSeq_iff {δ : ℕ → ℝ → ℝ} : IsAdmissibleDiscountSeq δ ↔
      (∀ n : ℕ, IsVariableDiscountFun (δ n)) ∧ (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
          BddAbove ((fun s : ℝ ↦ |δ n (s + t) - δ n s|) '' Set.Ici 0)) ∧
        (∀ n : ℕ, IsVariableDiscountFun (contractionModulus (δ n))) ∧
        (∀ n : ℕ, δ n 0 = 0 ∧ ∀ t : ℝ, 0 < t → δ n t ≤ t) ∧
        (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ ↦ δ n t) atTop (𝓝 t)) ∧
        ∀ α : ℝ, 0 < α → TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ δ n (t + α) - δ n t)
            (fun _ : ℝ ↦ α) atTop (Set.Ioi 0) := by rfl

/-- Variable-discount property of each member $\delta_n$ of an admissible discount sequence. -/
theorem IsAdmissibleDiscountSeq.isVariableDiscountFun {δ : ℕ → ℝ → ℝ}
    (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) : IsVariableDiscountFun (δ n) :=
  hδ.1 n

/-- Boundedness of increment sets $\{|\delta_n(s + t) - \delta_n(s)| : s \ge 0\}$ for each $n$ and
$t \ge 0$. -/
theorem IsAdmissibleDiscountSeq.bddAbove_increments {δ : ℕ → ℝ → ℝ}
    (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove ((fun s : ℝ ↦ |δ n (s + t) - δ n s|) '' Set.Ici 0) :=
  hδ.2.1 n t ht

/-- Variable-discount property of the contraction modulus $\gamma_{\delta_n}$. -/
theorem IsAdmissibleDiscountSeq.contractionModulus_isVariableDiscountFun {δ : ℕ → ℝ → ℝ}
    (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) : IsVariableDiscountFun (contractionModulus (δ n)) :=
  hδ.2.2.1 n

/-- Pointwise convergence $\delta_n(t) \to t$ on $[0, \infty)$. -/
theorem IsAdmissibleDiscountSeq.tendsto_self {δ : ℕ → ℝ → ℝ}
    (hδ : IsAdmissibleDiscountSeq δ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ δ n t) atTop (𝓝 t) :=
  hδ.2.2.2.2.1 t ht

/-- Uniform convergence $\delta_n(t + \alpha) - \delta_n(t) \to \alpha$ on $(0, \infty)$ for every
$\alpha > 0$. -/
theorem IsAdmissibleDiscountSeq.tendstoUniformlyOn_diff {δ : ℕ → ℝ → ℝ}
    (hδ : IsAdmissibleDiscountSeq δ) {α : ℝ} (hα : 0 < α) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ δ n (t + α) - δ n t)
      (fun _ : ℝ ↦ α) atTop (Set.Ioi 0) :=
  hδ.2.2.2.2.2 α hα

/-- Canonical linear discount sequence $\delta_n(t) = \frac{n + 1}{n + 2} \max(t, 0)$. -/
noncomputable def stdLinearDiscountSeq (n : ℕ) (t : ℝ) : ℝ := ((n + 1 : ℝ) / (n + 2 : ℝ)) * max t 0

theorem stdLinearDiscountSeq_def (n : ℕ) (t : ℝ) :
    stdLinearDiscountSeq n t = ((n + 1 : ℝ) / (n + 2 : ℝ)) * max t 0 := by rfl

@[simp, grind =]
theorem stdLinearDiscountSeq_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    stdLinearDiscountSeq n t = ((n + 1 : ℝ) / (n + 2 : ℝ)) * t := by
  rw [stdLinearDiscountSeq_def, max_eq_left ht]

private lemma linear_mul_max_isVariableDiscountFun {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsVariableDiscountFun (fun t : ℝ ↦ c * max t 0) := by
  refine ⟨by simp, fun t _ ↦ mul_nonneg hc0 (le_max_right _ _), ?_, fun t ht ↦ ?_⟩
  · intro x hx y hy hxy; simp only [Set.mem_Ici] at hx hy; dsimp only
    rw [max_eq_left hx, max_eq_left hy]; exact mul_le_mul_of_nonneg_left hxy hc0
  · have hiter : ∀ k : ℕ, ((fun s : ℝ ↦ c * max s 0)^[k]) t = c ^ k * t := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, max_eq_left (mul_nonneg (pow_nonneg hc0 m) ht.le),
          pow_succ', mul_assoc]
    simp_rw [hiter]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const t

/-- The canonical linear discount sequence $\delta_n(t) = \frac{n + 1}{n + 2}\max(t, 0)$ satisfies
all admissibility conditions `IsAdmissibleDiscountSeq`. -/
theorem isAdmissibleDiscountSeq_stdLinearDiscountSeq :
    IsAdmissibleDiscountSeq stdLinearDiscountSeq := by
  have hc_pos : ∀ n : ℕ, 0 < ((n + 1 : ℝ) / (n + 2 : ℝ)) := fun n ↦ by positivity
  have hc_lt : ∀ n : ℕ, ((n + 1 : ℝ) / (n + 2 : ℝ)) < 1 := fun n ↦ by
    rw [div_lt_one (by positivity)]; linarith
  have hmod_eq : ∀ n : ℕ, contractionModulus (stdLinearDiscountSeq n) = stdLinearDiscountSeq n := by
    intro n; ext t
    by_cases ht : 0 ≤ t
    · have himg : ((fun s : ℝ ↦ |stdLinearDiscountSeq n (s + t) - stdLinearDiscountSeq n s|) ''
          Set.Ici 0) = {((n + 1 : ℝ) / (n + 2 : ℝ)) * t} := by
        ext r; refine ⟨?_, ?_⟩
        · rintro ⟨s, hs, rfl⟩; simp only [Set.mem_Ici] at hs; dsimp only
          rw [stdLinearDiscountSeq_of_nonneg n (add_nonneg hs ht),
            stdLinearDiscountSeq_of_nonneg n hs, ← mul_sub, add_sub_cancel_left,
            abs_of_nonneg (mul_nonneg (hc_pos n).le ht), Set.mem_singleton_iff]
        · rintro rfl; refine ⟨0, le_rfl, ?_⟩; dsimp only
          rw [zero_add, stdLinearDiscountSeq_of_nonneg n ht,
            stdLinearDiscountSeq_of_nonneg n le_rfl, mul_zero, sub_zero,
            abs_of_nonneg (mul_nonneg (hc_pos n).le ht)]
      rw [contractionModulus_def]; simp only [ht, ↓reduceIte]
      rw [himg, csSup_singleton, stdLinearDiscountSeq_of_nonneg n ht]
    · rw [contractionModulus_def]; simp only [ht, ↓reduceIte]
      rw [stdLinearDiscountSeq_def, max_eq_right (not_le.mp ht).le, mul_zero]
  have hvar : ∀ n : ℕ, IsVariableDiscountFun (stdLinearDiscountSeq n) := fun n ↦
    linear_mul_max_isVariableDiscountFun (hc_pos n).le (hc_lt n)
  have hratio : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) =
        fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
      ext n
      have hden : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine ⟨hvar, ?_, ?_, fun n ↦ ⟨(hvar n).map_zero, fun t ht ↦ (hvar n).le_self ht.le⟩, ?_, ?_⟩
  · intro n t ht; refine ⟨((n + 1 : ℝ) / (n + 2 : ℝ)) * t, ?_⟩; rintro _ ⟨s, hs, rfl⟩
    simp only [Set.mem_Ici] at hs; dsimp only
    rw [stdLinearDiscountSeq_of_nonneg n (add_nonneg hs ht), stdLinearDiscountSeq_of_nonneg n hs,
      ← mul_sub, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (hc_pos n).le ht)]
  · intro n; rw [hmod_eq n]; exact hvar n
  · intro t ht; simp_rw [stdLinearDiscountSeq_of_nonneg _ ht]; simpa using hratio.mul_const t
  · intro α hα; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ (1 - (n + 1 : ℝ) / (n + 2 : ℝ)) * α) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).mul_const α
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
    simp only [Set.mem_Ioi] at ht
    rw [stdLinearDiscountSeq_of_nonneg n (add_pos ht hα).le, stdLinearDiscountSeq_of_nonneg n ht.le,
      Real.dist_eq]
    have hsub : α - (((n + 1 : ℝ) / (n + 2 : ℝ)) * (t + α) -
        ((n + 1 : ℝ) / (n + 2 : ℝ)) * t) = (1 - (n + 1 : ℝ) / (n + 2 : ℝ)) * α := by ring
    rwa [hsub, abs_of_pos (mul_pos (sub_pos.mpr (hc_lt n)) hα)]
end VariableDiscounting

/-! ### 3. Discounted Log-Transfer Operator and Fixed Points -/

section NonnegShift
variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Θ] [CompactSpace Θ]
/-- Nonnegative shift $u + \|u\|_\infty \in C(X \times \Theta, \mathbb{R})$ of a continuous
potential $u \in C(X \times \Theta, \mathbb{R})$. -/
noncomputable def nonnegShiftPotential (u : C(X × Θ, ℝ)) : C(X × Θ, ℝ) :=
  u + ContinuousMap.const (X × Θ) ‖u‖

theorem nonnegShiftPotential_def (u : C(X × Θ, ℝ)) :
    nonnegShiftPotential u = u + ContinuousMap.const (X × Θ) ‖u‖ := by rfl

@[simp, grind =]
theorem nonnegShiftPotential_apply (u : C(X × Θ, ℝ)) (p : X × Θ) :
    nonnegShiftPotential u p = u p + ‖u‖ := by rfl

/-- Pointwise nonnegativity $0 \le \mathrm{nonnegShiftPotential}\,u$. -/
theorem nonnegShiftPotential_nonneg (u : C(X × Θ, ℝ)) : 0 ≤ nonnegShiftPotential u :=
  ContinuousMap.le_def.mpr fun p ↦ by
    simp only [ContinuousMap.zero_apply, nonnegShiftPotential_apply]
    linarith [u.neg_norm_le_apply p]
end NonnegShift

section DiscountedTransfer
variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

omit [MetricSpace X] [CompactSpace X] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Any function whose contraction modulus is a variable discount function is $1$-Lipschitz on
$[0, \infty)$. -/
theorem lipschitz_one_of_contractionModulus {δ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |δ a - δ b| ≤ |a - b| :=
  (abs_sub_le_contractionModulus hbdd ha hb).trans (hγ.le_self (abs_nonneg _))

omit [MetricSpace X] [CompactSpace X] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Continuity of the composition $z \mapsto \delta(f(z))$ for nonnegative continuous $f$ and a
variable discount modulus $\delta$. -/
theorem continuous_discount_comp {Z : Type*} [MetricSpace Z] {δ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ))
    {f : Z → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ z : Z, 0 ≤ f z) :
    Continuous (fun z : Z ↦ δ (f z)) := by
  rw [Metric.continuous_iff]; intro z₀ ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt ε hε
  refine ⟨η, hη_pos, fun z hz ↦ ?_⟩
  rw [Real.dist_eq]
  exact (lipschitz_one_of_contractionModulus hbdd hγ (hf_nn z) (hf_nn z₀)).trans_lt
    (by simpa [Real.dist_eq] using hη hz)

omit [CompactSpace X] in
/-- Integrability of $\theta \mapsto \exp(v(x, \theta) + \delta(w(\tau_\theta(x))))$ against
$\mu$. -/
theorem integrable_exp_discounted {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (v : C(X × Θ, ℝ)) {δ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ))
    {w : C(X, ℝ)} (hw : ∀ y : X, 0 ≤ w y) (x : X) :
    Integrable (fun θ : Θ ↦ Real.exp (v (x, θ) + δ (w (τ θ x)))) (μ : Measure Θ) := by
  have hδc := continuous_discount_comp hbdd hγ (w.continuous.comp (hτ.continuous_eval x))
    (fun θ ↦ hw (τ θ x))
  exact (ContinuousMap.equivBoundedOfCompact Θ ℝ ⟨_, Real.continuous_exp.comp
    ((v.continuous.comp (continuous_const.prodMk continuous_id)).add hδc)⟩).integrable _

omit [CompactSpace X] in
/-- Lower bound $1 \le \int_\Theta \exp(v(x, \theta) + \delta(w(\tau_\theta(x)))) \, d\mu(\theta)$
for nonnegative $v, w$ and $\delta$. -/
theorem one_le_integral_exp_discounted {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {v : C(X × Θ, ℝ)} (hv : 0 ≤ v) {δ : ℝ → ℝ}
    (hδ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ δ t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ))
    {w : C(X, ℝ)} (hw : ∀ y : X, 0 ≤ w y) (x : X) :
    (1 : ℝ) ≤ ∫ θ, Real.exp (v (x, θ) + δ (w (τ θ x))) ∂(μ : Measure Θ) := by
  have hint := integrable_exp_discounted hτ μ v hbdd hγ hw x
  simpa using integral_mono (integrable_const (1 : ℝ)) hint fun θ ↦
    Real.one_le_exp (add_nonneg (ContinuousMap.le_def.mp hv (x, θ)) (hδ_nonneg _ (hw (τ θ x))))

private lemma continuous_discountedLogTransferFun {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (v : C(X × Θ, ℝ)) {δ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ)) (w : {w : C(X, ℝ) // 0 ≤ w}) :
    Continuous (fun x : X ↦ Real.log (∫ θ, Real.exp (v (x, θ) + δ (w.1 (τ θ x)))
      ∂(μ : Measure Θ))) := by
  have hδ_cont := continuous_discount_comp hbdd hγ
    (w.1.continuous.comp (hτ.continuous_uncurry.comp continuous_swap))
    (fun p : X × Θ ↦ ContinuousMap.le_def.mp w.2 (τ p.2 p.1))
  let F : C(X × Θ, ℝ) := ⟨fun p ↦ Real.exp (v p + δ (w.1 (τ p.2 p.1))),
    Real.continuous_exp.comp (v.continuous.add hδ_cont)⟩
  have hF_uc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  have hint_cont : Continuous (fun x : X ↦ ∫ θ, F (x, θ) ∂(μ : Measure Θ)) := by
    rw [Metric.continuous_iff]; intro x₀ ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hF_uc (ε / 2) (half_pos hε)
    refine ⟨η, hη_pos, fun x hx ↦ ?_⟩
    have hint_x : Integrable (fun θ ↦ F (x, θ)) (μ : Measure Θ) :=
      (ContinuousMap.equivBoundedOfCompact Θ ℝ
        ⟨fun θ ↦ F (x, θ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩).integrable _
    have hint_x₀ : Integrable (fun θ ↦ F (x₀, θ)) (μ : Measure Θ) :=
      (ContinuousMap.equivBoundedOfCompact Θ ℝ
        ⟨fun θ ↦ F (x₀, θ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩).integrable _
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hint_x hint_x₀]
    calc
      ‖∫ θ, (F (x, θ) - F (x₀, θ)) ∂(μ : Measure Θ)‖
        ≤ ∫ θ, ‖F (x, θ) - F (x₀, θ)‖ ∂(μ : Measure Θ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 2) ∂(μ : Measure Θ) :=
          integral_mono (hint_x.sub hint_x₀).norm (integrable_const _) fun θ ↦ by
            have hd : dist (x, θ) (x₀, θ) < η := by simpa [Prod.dist_eq] using hx
            rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hη hd).le
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε
  refine Continuous.log hint_cont fun x ↦ ?_
  let A : C(X × Θ, ℝ) := v + ⟨_, hδ_cont⟩
  have hint_x : Integrable (fun θ ↦ F (x, θ)) (μ : Measure Θ) :=
    (ContinuousMap.equivBoundedOfCompact Θ ℝ
      ⟨fun θ ↦ F (x, θ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩).integrable _
  have hlow : Real.exp (-‖A‖) ≤ ∫ θ, F (x, θ) ∂(μ : Measure Θ) := by
    simpa using integral_mono (integrable_const _) hint_x fun θ ↦
      Real.exp_le_exp.mpr (A.neg_norm_le_apply (x, θ))
  exact ((Real.exp_pos _).trans_le hlow).ne'

/-- The discounted log-transfer operator on the nonnegative cone $\{w \in C(X, \mathbb{R}) : 0 \le
w\}$ (Cioletti–Oliveira 2019, Definition 3.2). -/
noncomputable def discountedLogTransferOp {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {v : C(X × Θ, ℝ)} (hv : 0 ≤ v) {δ : ℝ → ℝ}
    (hδ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ δ t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ))
    (w : {w : C(X, ℝ) // 0 ≤ w}) : {w : C(X, ℝ) // 0 ≤ w} :=
  ⟨⟨fun x ↦ Real.log (∫ θ, Real.exp (v (x, θ) + δ (w.1 (τ θ x))) ∂(μ : Measure Θ)),
    continuous_discountedLogTransferFun hτ μ v hbdd hγ w⟩,
    ContinuousMap.le_def.mpr fun x ↦ Real.log_nonneg
      (one_le_integral_exp_discounted hτ μ hv hδ_nonneg hbdd hγ (ContinuousMap.le_def.mp w.2) x)⟩

@[simp, grind =]
theorem discountedLogTransferOp_coe_apply {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {v : C(X × Θ, ℝ)} (hv : 0 ≤ v) {δ : ℝ → ℝ}
    (hδ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ δ t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ)) (w : {w : C(X, ℝ) // 0 ≤ w}) (x : X) :
    (discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w).1 x =
      Real.log (∫ θ, Real.exp (v (x, θ) + δ (w.1 (τ θ x))) ∂(μ : Measure Θ)) := by rfl

/-- Contraction estimate for `discountedLogTransferOp` governed by `contractionModulus \delta`. -/
theorem dist_discountedLogTransferOp_le {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {v : C(X × Θ, ℝ)} (hv : 0 ≤ v) {δ : ℝ → ℝ}
    (hδ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ δ t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ)) (w₁ w₂ : {w : C(X, ℝ) // 0 ≤ w}) :
    dist (discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w₁)
      (discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w₂) ≤
      contractionModulus δ (dist w₁ w₂) := by
  let T := discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ
  rw [Subtype.dist_eq, ContinuousMap.dist_le (hγ.apply_nonneg dist_nonneg)]; intro x
  have h_side : ∀ u₁ u₂ : {w : C(X, ℝ) // 0 ≤ w},
      (T u₁).1 x ≤ (T u₂).1 x + contractionModulus δ (dist u₁ u₂) := by
    intro u₁ u₂
    have hg₁ := integrable_exp_discounted hτ μ v hbdd hγ (ContinuousMap.le_def.mp u₁.2) x
    have hg₂ := integrable_exp_discounted hτ μ v hbdd hγ (ContinuousMap.le_def.mp u₂.2) x
    have hpos₁ := zero_lt_one.trans_le
      (one_le_integral_exp_discounted hτ μ hv hδ_nonneg hbdd hγ (ContinuousMap.le_def.mp u₁.2) x)
    have hpos₂ := zero_lt_one.trans_le
      (one_le_integral_exp_discounted hτ μ hv hδ_nonneg hbdd hγ (ContinuousMap.le_def.mp u₂.2) x)
    have hint_le : ∫ θ, Real.exp (v (x, θ) + δ (u₁.1 (τ θ x))) ∂(μ : Measure Θ) ≤
        Real.exp (contractionModulus δ (dist u₁ u₂)) *
          ∫ θ, Real.exp (v (x, θ) + δ (u₂.1 (τ θ x))) ∂(μ : Measure Θ) := by
      rw [← integral_const_mul]; refine integral_mono hg₁ (hg₂.const_mul _) fun θ ↦ ?_
      dsimp only; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have habs : |δ (u₁.1 (τ θ x)) - δ (u₂.1 (τ θ x))| ≤ contractionModulus δ (dist u₁ u₂) := by
        refine (abs_sub_le_contractionModulus hbdd
          (ContinuousMap.le_def.mp u₁.2 _) (ContinuousMap.le_def.mp u₂.2 _)).trans ?_
        refine hγ.monotoneOn (abs_nonneg _) dist_nonneg ?_
        rw [← Real.dist_eq, Subtype.dist_eq]; exact ContinuousMap.dist_apply_le_dist (τ θ x)
      linarith [(abs_le.mp habs).2]
    rw [discountedLogTransferOp_coe_apply, discountedLogTransferOp_coe_apply]
    calc
      Real.log (∫ θ, Real.exp (v (x, θ) + δ (u₁.1 (τ θ x))) ∂(μ : Measure Θ))
        ≤ Real.log (Real.exp (contractionModulus δ (dist u₁ u₂)) *
            ∫ θ, Real.exp (v (x, θ) + δ (u₂.1 (τ θ x))) ∂(μ : Measure Θ)) :=
          Real.log_le_log hpos₁ hint_le
      _ = Real.log (∫ θ, Real.exp (v (x, θ) + δ (u₂.1 (τ θ x))) ∂(μ : Measure Θ)) +
            contractionModulus δ (dist u₁ u₂) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hpos₂.ne', Real.log_exp, add_comm]
  have h12 := h_side w₁ w₂
  have h21 : (T w₂).1 x ≤ (T w₁).1 x + contractionModulus δ (dist w₁ w₂) := by
    simpa [dist_comm w₂ w₁] using h_side w₂ w₁
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

omit [CompactSpace X] [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Completeness of the closed nonnegative cone $\{w \in C(X, \mathbb{R}) : 0 \le w\}$. -/
theorem completeSpace_nonneg_continuousMap : CompleteSpace {w : C(X, ℝ) // 0 ≤ w} := by
  have hclosed : IsClosed {w : C(X, ℝ) | 0 ≤ w} := by
    have heq : {w : C(X, ℝ) | 0 ≤ w} = ⋂ x : X, {w : C(X, ℝ) | 0 ≤ w x} := by
      ext w; simp [ContinuousMap.le_def]
    rw [heq]; exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_eval_const x)
  exact hclosed.completeSpace_coe

/-- **Cioletti–Oliveira Fixed-Point Theorem** (Theorem 3.6 of Cioletti–Oliveira 2019): when $X$ is
nonempty, $0 \le v$, $\delta(0) = 0$, $\delta \ge 0$ on $[0, \infty)$, $\delta$ has bounded
increment sets, and its contraction modulus $\gamma_\delta$ is a variable discount function, the
discounted log-transfer operator has a unique fixed point $w \in \{w \in C(X, \mathbb{R}) : 0 \le
w\}$. -/
theorem existsUnique_discountedLogTransferFixedPt {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {v : C(X × Θ, ℝ)} (hv : 0 ≤ v) {δ : ℝ → ℝ}
    (_hδ_zero : δ 0 = 0) (hδ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ δ t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s : ℝ ↦ |δ (s + t) - δ s|) '' Set.Ici 0))
    (hγ : IsVariableDiscountFun (contractionModulus δ)) : ∃! w : {w : C(X, ℝ) // 0 ≤ w},
      Function.IsFixedPt (discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ) w := by
  let _ : CompleteSpace {w : C(X, ℝ) // 0 ≤ w} := completeSpace_nonneg_continuousMap
  have : Nonempty {w : C(X, ℝ) // 0 ≤ w} := ⟨⟨0, le_rfl⟩⟩
  have hT_contr := dist_discountedLogTransferOp_le hτ μ hv hδ_nonneg hbdd hγ
  obtain ⟨w_star, ⟨hw_fix, -⟩, _⟩ := existsUnique_fixedPt_of_isVariableDiscountFun hγ hT_contr
  refine ⟨w_star, hw_fix, fun w hw ↦ ?_⟩
  by_contra hne
  have heq_w : discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w = w := hw
  have heq_star : discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w_star = w_star := hw_fix
  have hd_eq : dist w w_star = dist (discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w)
      (discountedLogTransferOp hτ μ hv hδ_nonneg hbdd hγ w_star) := by rw [heq_w, heq_star]
  exact lt_irrefl (dist w w_star)
    ((hd_eq.trans_le (hT_contr w w_star)).trans_lt (hγ.lt_self (dist_pos.mpr hne)))

/-- The $n$-th discounted fixed point $w_n \in C(X, \mathbb{R})$ associated to a continuous IFS
$\tau$, *a priori* probability measure $\mu$ on $\Theta$, potential $u \in C(X \times \Theta,
\mathbb{R})$ (via `nonnegShiftPotential u`), and admissible discount sequence $(\delta_n)$. -/
noncomputable def discountedFixedPoint {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) : C(X, ℝ) :=
  (Classical.choose (existsUnique_discountedLogTransferFixedPt hτ μ
    (nonnegShiftPotential_nonneg u) (hδ.1 n).map_zero (hδ.1 n).2.1 (hδ.2.1 n) (hδ.2.2.1 n))).1

/-- Nonnegativity $0 \le w_n(x)$ of `discountedFixedPoint`. -/
theorem discountedFixedPoint_nonneg {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) (x : X) :
    0 ≤ discountedFixedPoint hτ μ u hδ n x := by
  simpa [discountedFixedPoint] using ContinuousMap.le_def.mp
    (Classical.choose (existsUnique_discountedLogTransferFixedPt hτ μ
      (nonnegShiftPotential_nonneg u) (hδ.1 n).map_zero (hδ.1 n).2.1
      (hδ.2.1 n) (hδ.2.2.1 n))).2 x

/-- Fixed-point equation satisfied by `discountedFixedPoint`: $w_n(x) = \log \int_\Theta \exp(u(x,
\theta) + \|u\|_\infty + \delta_n(w_n(\tau_\theta(x)))) \, d\mu(\theta)$. -/
theorem discountedFixedPoint_eq {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) (x : X) :
    discountedFixedPoint hτ μ u hδ n x =
      Real.log (∫ θ, Real.exp (u (x, θ) + ‖u‖ + δ n (discountedFixedPoint hτ μ u hδ n (τ θ x)))
        ∂(μ : Measure Θ)) := by
  have hspec := (Classical.choose_spec (existsUnique_discountedLogTransferFixedPt hτ μ
    (nonnegShiftPotential_nonneg u) (hδ.1 n).map_zero (hδ.1 n).2.1 (hδ.2.1 n) (hδ.2.2.1 n))).1
  simpa [discountedFixedPoint, nonnegShiftPotential_apply] using
    congrArg (fun w : {w : C(X, ℝ) // 0 ≤ w} ↦ w.1 x) hspec.symm

/-- Exponential fixed-point identity for `discountedFixedPoint`. -/
theorem exp_discountedFixedPoint_eq {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) (x : X) :
    Real.exp (discountedFixedPoint hτ μ u hδ n x) =
      ∫ θ, Real.exp (u (x, θ) + ‖u‖ + δ n (discountedFixedPoint hτ μ u hδ n (τ θ x)))
        ∂(μ : Measure Θ) := by
  have hpos : 0 < ∫ θ,
      Real.exp (u (x, θ) + ‖u‖ + δ n (discountedFixedPoint hτ μ u hδ n (τ θ x)))
      ∂(μ : Measure Θ) :=
    zero_lt_one.trans_le (one_le_integral_exp_discounted hτ μ (nonnegShiftPotential_nonneg u)
      (hδ.1 n).2.1 (hδ.2.1 n) (hδ.2.2.1 n) (discountedFixedPoint_nonneg hτ μ u hδ n) x)
  rw [discountedFixedPoint_eq hτ μ u hδ n x, Real.exp_log hpos]

/-- Unshifted fixed-point equation for a nonnegative potential $0 \le u$: there exists a unique
nonnegative $w \in C(X, \mathbb{R})$ solving $w(x) = \log \int_\Theta \exp(u(x, \theta) +
\delta_n(w(\tau_\theta(x)))) \, d\mu(\theta)$. -/
theorem existsUnique_unshiftedDiscountedFixedPoint {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {u : C(X × Θ, ℝ)} (hu : 0 ≤ u)
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) :
    ∃! w : {w : C(X, ℝ) // 0 ≤ w}, ∀ x : X,
      w.1 x = Real.log (∫ θ, Real.exp (u (x, θ) + δ n (w.1 (τ θ x))) ∂(μ : Measure Θ)) := by
  obtain ⟨w_star, hw_fix, hw_uniq⟩ := existsUnique_discountedLogTransferFixedPt hτ μ hu
    (hδ.1 n).map_zero (hδ.1 n).2.1 (hδ.2.1 n) (hδ.2.2.1 n)
  refine ⟨w_star, fun x ↦ congrArg (fun z : {w : C(X, ℝ) // 0 ≤ w} ↦ z.1 x) hw_fix.symm,
    fun w hw ↦ hw_uniq w ?_⟩
  ext x; exact (hw x).symm

/-- Nonnegative continuous-map subtype bundling `discountedFixedPoint`. -/
noncomputable def discountedFixedPointNonneg {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) :
    {w : C(X, ℝ) // 0 ≤ w} :=
  ⟨discountedFixedPoint hτ μ u hδ n,
    ContinuousMap.le_def.mpr fun x ↦ discountedFixedPoint_nonneg hτ μ u hδ n x⟩

/-- Evaluation of `discountedFixedPointNonneg` matches `discountedFixedPoint`. -/
@[simp, grind =]
theorem val_discountedFixedPointNonneg {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) :
    (discountedFixedPointNonneg hτ μ u hδ n).1 = discountedFixedPoint hτ μ u hδ n := by
  rw [discountedFixedPointNonneg]

/-- Uniqueness identification: any fixed point of the shifted `discountedLogTransferOp` equals
`discountedFixedPointNonneg`. -/
theorem eq_discountedFixedPointNonneg_of_isFixedPt {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ)
    {w : {w : C(X, ℝ) // 0 ≤ w}}
    (hw : Function.IsFixedPt (discountedLogTransferOp hτ μ (nonnegShiftPotential_nonneg u)
      (fun _ ht ↦ (hδ.isVariableDiscountFun n).apply_nonneg ht)
      (fun _ ht ↦ hδ.bddAbove_increments n ht)
      (hδ.contractionModulus_isVariableDiscountFun n)) w) :
    discountedFixedPointNonneg hτ μ u hδ n = w := by
  have hex := Classical.choose_spec (existsUnique_discountedLogTransferFixedPt hτ μ
    (nonnegShiftPotential_nonneg u) (hδ.1 n).map_zero (hδ.1 n).2.1 (hδ.2.1 n) (hδ.2.2.1 n))
  exact Subtype.ext (congrArg Subtype.val (hex.2 w hw).symm)
end DiscountedTransfer

end Papers.arxiv_2211_04919
