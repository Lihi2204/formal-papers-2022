module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v4, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06871.AdaptiveStep

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Inertial Forward-Reflected-Backward Iterations and Lyapunov Dissipation

Constant- and variable-inertial forward-reflected-anchored-backward splitting iterations with
self-adaptive step sizes, step-size positivity and convergence, and Lyapunov coercivity and
one-step dissipation estimates under standard Lean axioms in Izuchukwu, Reich, Shehu, and Taiwo
(`arXiv:2208.06871v4`, `IRST.tex`):

1. **Constant- and variable-inertial anchored FRB iterations and step-size properties**:
   two-step state, iterate, and self-adaptive step-size sequences `inertialAnchoredFRBState`,
   `inertialAnchoredFRBSeq`, `inertialAnchoredFRBStep` and `varInertialAnchoredFRBState`,
   `varInertialAnchoredFRBSeq`, `varInertialAnchoredFRBStep`, exact specialization identities
   identifying the constant-inertial scheme with $\vartheta_n \equiv \bar{\vartheta}$, strict
   positivity of all step sizes, and convergence $\delta_n \to \bar{\delta}$.
2. **Inertial Lyapunov functional, coercivity, and eventual dissipation**:
   the energy sequence `varInertialLyapunov`, its lower bound `varInertialLyapunov_lower_bound`,
   its one-step contraction-dissipation inequality `varInertialLyapunov_succ_le`, and its uniform
   eventual coercivity and dissipation `eventually_varInertial_dissipation`.

## Main declarations

- Constant- and variable-inertial anchored FRB iterations and step sizes:
  `Papers.arxiv_2208_06871.inertialAnchoredFRBState`,
  `Papers.arxiv_2208_06871.inertialAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.inertialAnchoredFRBStep`,
  `Papers.arxiv_2208_06871.varInertialAnchoredFRBState`,
  `Papers.arxiv_2208_06871.varInertialAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.varInertialAnchoredFRBStep`,
  `Papers.arxiv_2208_06871.inertialAnchoredFRBState_eq_varInertial`,
  `Papers.arxiv_2208_06871.inertialAnchoredFRBSeq_eq_varInertial`,
  `Papers.arxiv_2208_06871.inertialAnchoredFRBStep_eq_varInertial`,
  `Papers.arxiv_2208_06871.varInertialAnchoredFRBStep_pos`,
  `Papers.arxiv_2208_06871.exists_tendsto_varInertialAnchoredFRBStep`,
  `Papers.arxiv_2208_06871.inertialAnchoredFRBStep_pos`,
  `Papers.arxiv_2208_06871.exists_tendsto_inertialAnchoredFRBStep`.
- Inertial Lyapunov functional and dissipation estimates:
  `Papers.arxiv_2208_06871.varInertialLyapunov`,
  `Papers.arxiv_2208_06871.varInertialLyapunov_def`,
  `Papers.arxiv_2208_06871.varInertialLyapunov_apply`,
  `Papers.arxiv_2208_06871.varInertialLyapunov_lower_bound`,
  `Papers.arxiv_2208_06871.varInertialLyapunov_succ_le`,
  `Papers.arxiv_2208_06871.eventually_varInertial_dissipation`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v4`, lines 409–612):
- Algorithm 4.1 (`IRST.tex:412-419`, inertial anchored FRB splitting with constant
  $\bar{\vartheta}$):
  `inertialAnchoredFRBState`, `inertialAnchoredFRBState_def`, `inertialAnchoredFRBState_zero`,
  `inertialAnchoredFRBState_succ`, `inertialAnchoredFRBSeq`, `inertialAnchoredFRBSeq_def`,
  `inertialAnchoredFRBSeq_zero`, `inertialAnchoredFRBSeq_one`, `inertialAnchoredFRBSeq_add_two`,
  `inertialAnchoredFRBSeq_succ_of_one_le`, `inertialAnchoredFRBStep`,
  `inertialAnchoredFRBStep_def`, `inertialAnchoredFRBStep_zero`, `inertialAnchoredFRBStep_one`,
  `inertialAnchoredFRBStep_add_two`, `inertialAnchoredFRBStep_succ_of_one_le`,
  `inertialAnchoredFRBStep_pos`, `exists_tendsto_inertialAnchoredFRBStep`.
- Remark 4.4 and Algorithm 4.5 (`IRST.tex:565-582`, variable-inertial anchored FRB splitting and
  reduction of Algorithm 4.1 to $\vartheta_n \equiv \bar{\vartheta}$):
  `varInertialAnchoredFRBState`, `varInertialAnchoredFRBState_def`,
  `varInertialAnchoredFRBState_zero`, `varInertialAnchoredFRBState_succ`,
  `varInertialAnchoredFRBSeq`, `varInertialAnchoredFRBSeq_def`, `varInertialAnchoredFRBSeq_zero`,
  `varInertialAnchoredFRBSeq_one`, `varInertialAnchoredFRBSeq_add_two`,
  `varInertialAnchoredFRBSeq_succ_of_one_le`, `varInertialAnchoredFRBStep`,
  `varInertialAnchoredFRBStep_def`, `varInertialAnchoredFRBStep_zero`,
  `varInertialAnchoredFRBStep_one`, `varInertialAnchoredFRBStep_add_two`,
  `varInertialAnchoredFRBStep_succ_of_one_le`, `inertialAnchoredFRBState_eq_varInertial`,
  `inertialAnchoredFRBSeq_eq_varInertial`, `inertialAnchoredFRBStep_eq_varInertial`,
  `varInertialAnchoredFRBStep_pos`, `exists_tendsto_varInertialAnchoredFRBStep`.
- Lyapunov energy $\hat{t}_n$ and one-step dissipation in Lemma 4.2 and Theorem 4.6
  (`IRST.tex:429-488, 586-611`, Eqs. (4.1), (4.4), (4.7), and (4.15)):
  `varInertialLyapunov`, `varInertialLyapunov_def`, `varInertialLyapunov_apply`,
  `varInertialLyapunov_lower_bound`, `varInertialLyapunov_succ_le`,
  `eventually_varInertial_dissipation`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Constant- and Variable-Inertial Anchored FRB Splitting Iterations -/

section Iteration

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Two-step state sequence $(w_n, w_{n+1}, \delta_n, \delta_{n+1})$ for the inertial anchored
forward-reflected-backward splitting method with constant inertial extrapolation parameter
$\bar{\vartheta}$, step-size ratio parameter $\bar{r}$, initial step sizes $\delta_0, \delta_1$,
anchoring weights $\sigma : \mathbb{N} \to \mathbb{R}$, step-size perturbations
$c : \mathbb{N} \to \mathbb{R}$, anchor $\hat{v} \in H$, and initial points $w_0, w_1 \in H$. -/
noncomputable def inertialAnchoredFRBState (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) : ℕ → H × H × ℝ × ℝ
  | 0 => (w₀, w₁, δ₀, δ₁)
  | m + 1 =>
    let (wPrev, wCurr, δPrev, δCurr) :=
      inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ m
    let wNext := resolvent S δCurr
      (σ (m + 1) • vHat + (1 - σ (m + 1)) • (wCurr + ϑBar • (wCurr - wPrev)) -
        δCurr • T wCurr - (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
    (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))

/-- Stepwise definitional equation for `inertialAnchoredFRBState`. -/
theorem inertialAnchoredFRBState_def (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    ∀ n : ℕ, inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁, δ₀, δ₁)
      | m + 1 =>
        let (wPrev, wCurr, δPrev, δCurr) :=
          inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ m
        let wNext := resolvent S δCurr
          (σ (m + 1) • vHat + (1 - σ (m + 1)) • (wCurr + ϑBar • (wCurr - wPrev)) -
            δCurr • T wCurr - (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
        (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial state of `inertialAnchoredFRBState` at index $0$. -/
@[simp, grind =] theorem inertialAnchoredFRBState_zero (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = (w₀, w₁, δ₀, δ₁) := by rfl

/-- Successor state transition of `inertialAnchoredFRBState` at index $m + 1$. -/
@[simp, grind =] theorem inertialAnchoredFRBState_succ (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1) =
      let (wPrev, wCurr, δPrev, δCurr) :=
        inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ m
      let wNext := resolvent S δCurr
        (σ (m + 1) • vHat + (1 - σ (m + 1)) • (wCurr + ϑBar • (wCurr - wPrev)) -
          δCurr • T wCurr - (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
      (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))) := by rfl

/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of the constant-inertial anchored
forward-reflected-backward splitting method: $w_0$ at $0$, $w_1$ at $1$, and
$w_{n+1} = J_{\delta_n}^S\bigl(\sigma_n \hat{v} + (1 - \sigma_n)(w_n + \bar{\vartheta}(w_n -
w_{n-1})) - \delta_n T w_n - \delta_{n-1}(1 - \sigma_n)(T w_n - T w_{n-1})\bigr)$ for $n \ge 1$. -/
noncomputable def inertialAnchoredFRBSeq (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : H :=
  (inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n).1

/-- Definitional unfolding of `inertialAnchoredFRBSeq`. -/
theorem inertialAnchoredFRBSeq_def (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      (inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n).1 := by rfl

/-- Self-adaptive step-size sequence $(\delta_n)_{n \in \mathbb{N}}$ generated alongside
`inertialAnchoredFRBSeq`. -/
noncomputable def inertialAnchoredFRBStep (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : ℝ :=
  (inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n).2.2.1

/-- Definitional unfolding of `inertialAnchoredFRBStep`. -/
theorem inertialAnchoredFRBStep_def (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      (inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n).2.2.1 := by rfl

/-- Initial iterate $w_0$ of `inertialAnchoredFRBSeq`. -/
@[simp, grind =] theorem inertialAnchoredFRBSeq_zero (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = w₀ := by rfl

/-- Second initial iterate $w_1$ of `inertialAnchoredFRBSeq`. -/
@[simp, grind =] theorem inertialAnchoredFRBSeq_one (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ 1 = w₁ := by rfl

/-- Two-step recurrence equation for `inertialAnchoredFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem inertialAnchoredFRBSeq_add_two (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2) =
      let w := inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁
      let δ := inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁
      resolvent S (δ (m + 1)) (σ (m + 1) • vHat +
        (1 - σ (m + 1)) • (w (m + 1) + ϑBar • (w (m + 1) - w m)) -
        δ (m + 1) • T (w (m + 1)) -
        (δ m * (1 - σ (m + 1))) • (T (w (m + 1)) - T (w m))) := by rfl

/-- One-step recurrence for `inertialAnchoredFRBSeq` for every $n \ge 1$. -/
theorem inertialAnchoredFRBSeq_succ_of_one_le (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      let w := inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁
      let δ := inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁
      resolvent S (δ n) (σ n • vHat + (1 - σ n) • (w n + ϑBar • (w n - w (n - 1))) -
        δ n • T (w n) - (δ (n - 1) * (1 - σ n)) • (T (w n) - T (w (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    inertialAnchoredFRBSeq_add_two S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ m

/-- Initial step size $\delta_0$ of `inertialAnchoredFRBStep`. -/
@[simp, grind =] theorem inertialAnchoredFRBStep_zero (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = δ₀ := by rfl

/-- Second initial step size $\delta_1$ of `inertialAnchoredFRBStep`. -/
@[simp, grind =] theorem inertialAnchoredFRBStep_one (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ 1 = δ₁ := by rfl

/-- Two-step recurrence equation for `inertialAnchoredFRBStep` at index $m + 2$. -/
@[simp, grind =] theorem inertialAnchoredFRBStep_add_two (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2) =
      adaptiveFRBStepUpdate T rBar
        (inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1))
        (inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2))
        (inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1))
        (c (m + 1)) := by
  rfl

/-- One-step recurrence for `inertialAnchoredFRBStep` for every $n \ge 1$. -/
theorem inertialAnchoredFRBStep_succ_of_one_le (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar
        (inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
        (inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1))
        (inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n) (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inertialAnchoredFRBStep_add_two S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ m

/-- Two-step state sequence $(w_n, w_{n+1}, \delta_n, \delta_{n+1})$ for the variable-inertial
anchored forward-reflected-backward splitting method with inertial sequence
$\vartheta : \mathbb{N} \to \mathbb{R}$, step-size ratio parameter $\bar{r}$, initial step sizes
$\delta_0, \delta_1$, anchoring weights $\sigma : \mathbb{N} \to \mathbb{R}$, step-size
perturbations $c : \mathbb{N} \to \mathbb{R}$, anchor $\hat{v} \in H$, and initial points
$w_0, w_1 \in H$. -/
noncomputable def varInertialAnchoredFRBState (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) : ℕ → H × H × ℝ × ℝ
  | 0 => (w₀, w₁, δ₀, δ₁)
  | m + 1 =>
    let (wPrev, wCurr, δPrev, δCurr) :=
      varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ m
    let wNext := resolvent S δCurr
      (σ (m + 1) • vHat + (1 - σ (m + 1)) • (wCurr + ϑ (m + 1) • (wCurr - wPrev)) -
        δCurr • T wCurr - (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
    (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))

/-- Stepwise definitional equation for `varInertialAnchoredFRBState`. -/
theorem varInertialAnchoredFRBState_def (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    ∀ n : ℕ, varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁, δ₀, δ₁)
      | m + 1 =>
        let (wPrev, wCurr, δPrev, δCurr) :=
          varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ m
        let wNext := resolvent S δCurr
          (σ (m + 1) • vHat + (1 - σ (m + 1)) • (wCurr + ϑ (m + 1) • (wCurr - wPrev)) -
            δCurr • T wCurr - (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
        (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial state of `varInertialAnchoredFRBState` at index $0$. -/
@[simp, grind =] theorem varInertialAnchoredFRBState_zero (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = (w₀, w₁, δ₀, δ₁) := by rfl

/-- Successor state transition of `varInertialAnchoredFRBState` at index $m + 1$. -/
@[simp, grind =] theorem varInertialAnchoredFRBState_succ (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1) =
      let (wPrev, wCurr, δPrev, δCurr) :=
        varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ m
      let wNext := resolvent S δCurr
        (σ (m + 1) • vHat + (1 - σ (m + 1)) • (wCurr + ϑ (m + 1) • (wCurr - wPrev)) -
          δCurr • T wCurr - (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
      (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))) := by rfl

/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of the variable-inertial anchored
forward-reflected-backward splitting method: $w_0$ at $0$, $w_1$ at $1$, and
$w_{n+1} = J_{\delta_n}^S\bigl(\sigma_n \hat{v} + (1 - \sigma_n)(w_n + \vartheta_n(w_n -
w_{n-1})) - \delta_n T w_n - \delta_{n-1}(1 - \sigma_n)(T w_n - T w_{n-1})\bigr)$ for $n \ge 1$. -/
noncomputable def varInertialAnchoredFRBSeq (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : H :=
  (varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n).1

/-- Definitional unfolding of `varInertialAnchoredFRBSeq`. -/
theorem varInertialAnchoredFRBSeq_def (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      (varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n).1 := by rfl

/-- Self-adaptive step-size sequence $(\delta_n)_{n \in \mathbb{N}}$ generated alongside
`varInertialAnchoredFRBSeq`. -/
noncomputable def varInertialAnchoredFRBStep (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : ℝ :=
  (varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n).2.2.1

/-- Definitional unfolding of `varInertialAnchoredFRBStep`. -/
theorem varInertialAnchoredFRBStep_def (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      (varInertialAnchoredFRBState S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n).2.2.1 := by rfl

/-- Initial iterate $w_0$ of `varInertialAnchoredFRBSeq`. -/
@[simp, grind =] theorem varInertialAnchoredFRBSeq_zero (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = w₀ := by rfl

/-- Second initial iterate $w_1$ of `varInertialAnchoredFRBSeq`. -/
@[simp, grind =] theorem varInertialAnchoredFRBSeq_one (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ 1 = w₁ := by rfl

/-- Two-step recurrence equation for `varInertialAnchoredFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem varInertialAnchoredFRBSeq_add_two (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2) =
      let w := varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
      let δ := varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
      resolvent S (δ (m + 1)) (σ (m + 1) • vHat +
        (1 - σ (m + 1)) • (w (m + 1) + ϑ (m + 1) • (w (m + 1) - w m)) -
        δ (m + 1) • T (w (m + 1)) -
        (δ m * (1 - σ (m + 1))) • (T (w (m + 1)) - T (w m))) := by rfl

/-- One-step recurrence for `varInertialAnchoredFRBSeq` for every $n \ge 1$. -/
theorem varInertialAnchoredFRBSeq_succ_of_one_le (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      let w := varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
      let δ := varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
      resolvent S (δ n) (σ n • vHat + (1 - σ n) • (w n + ϑ n • (w n - w (n - 1))) -
        δ n • T (w n) - (δ (n - 1) * (1 - σ n)) • (T (w n) - T (w (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    varInertialAnchoredFRBSeq_add_two S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ m

/-- Initial step size $\delta_0$ of `varInertialAnchoredFRBStep`. -/
@[simp, grind =] theorem varInertialAnchoredFRBStep_zero (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = δ₀ := by rfl

/-- Second initial step size $\delta_1$ of `varInertialAnchoredFRBStep`. -/
@[simp, grind =] theorem varInertialAnchoredFRBStep_one (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ 1 = δ₁ := by rfl

/-- Two-step recurrence equation for `varInertialAnchoredFRBStep` at index $m + 2$. -/
@[simp, grind =] theorem varInertialAnchoredFRBStep_add_two (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2) =
      adaptiveFRBStepUpdate T rBar
        (varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1))
        (varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2))
        (varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1))
        (c (m + 1)) := by
  rfl

/-- One-step recurrence for `varInertialAnchoredFRBStep` for every $n \ge 1$. -/
theorem varInertialAnchoredFRBStep_succ_of_one_le (S : H → Set H) (T : H → H)
    (ϑ : ℕ → ℝ) (rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar
        (varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
        (varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1))
        (varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n) (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact varInertialAnchoredFRBStep_add_two S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ m

/-- The constant-inertial state sequence `inertialAnchoredFRBState` coincides with the
variable-inertial state sequence `varInertialAnchoredFRBState` specialized to the constant
sequence $\vartheta_n \equiv \bar{\vartheta}$. -/
theorem inertialAnchoredFRBState_eq_varInertial (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBState S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ =
      varInertialAnchoredFRBState S T (fun _ ↦ ϑBar) rBar δ₀ δ₁ σ c vHat w₀ w₁ := by
  ext n : 1
  induction n with
  | zero => simp only [inertialAnchoredFRBState_zero, varInertialAnchoredFRBState_zero]
  | succ m ih =>
    simp only [inertialAnchoredFRBState_succ, varInertialAnchoredFRBState_succ, ih]

/-- The constant-inertial iterate sequence `inertialAnchoredFRBSeq` coincides with
`varInertialAnchoredFRBSeq` for the constant inertial sequence
$\vartheta_n \equiv \bar{\vartheta}$. -/
theorem inertialAnchoredFRBSeq_eq_varInertial (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ =
      varInertialAnchoredFRBSeq S T (fun _ ↦ ϑBar) rBar δ₀ δ₁ σ c vHat w₀ w₁ := by
  ext n
  simp only [inertialAnchoredFRBSeq_def, varInertialAnchoredFRBSeq_def,
    inertialAnchoredFRBState_eq_varInertial]

/-- The constant-inertial step-size sequence `inertialAnchoredFRBStep` coincides with
`varInertialAnchoredFRBStep` for the constant inertial sequence
$\vartheta_n \equiv \bar{\vartheta}$. -/
theorem inertialAnchoredFRBStep_eq_varInertial (S : H → Set H) (T : H → H)
    (ϑBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ =
      varInertialAnchoredFRBStep S T (fun _ ↦ ϑBar) rBar δ₀ δ₁ σ c vHat w₀ w₁ := by
  ext n
  simp only [inertialAnchoredFRBStep_def, varInertialAnchoredFRBStep_def,
    inertialAnchoredFRBState_eq_varInertial]

/-- Strict positivity of all step sizes $\delta_n$ ($n \in \mathbb{N}$) generated by
`varInertialAnchoredFRBStep` when $\delta_0, \delta_1 > 0$, $\bar{r} > 0$, $T$ is $L$-Lipschitz
with $L > 0$, and $c_n \ge 0$ for $n \ge 1$. -/
theorem varInertialAnchoredFRBStep_pos (S : H → Set H) {T : H → H} (ϑ : ℕ → ℝ)
    {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ}
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (vHat w₀ w₁ : H) (n : ℕ) :
    0 < varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n :=
  adaptiveFRBStep_pos
    (varInertialAnchoredFRBStep_zero S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (varInertialAnchoredFRBStep_one S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (fun _ hk ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hk)
    hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg n

/-- Convergence of the self-adaptive step-size sequence `varInertialAnchoredFRBStep` to a positive
limit $\bar{\delta} \in [\min\{\bar{r} L^{-1}, \delta_1\},\, \delta_1 + \sum_{k=0}^\infty c_{k+1}]$
when $\delta_1 > 0$, $\bar{r} > 0$, $T$ is $L$-Lipschitz with $L > 0$, and $(c_{k+1})_{k \in
\mathbb{N}}$ is nonnegative and summable. -/
theorem exists_tendsto_varInertialAnchoredFRBStep (S : H → Set H) {T : H → H} (ϑ : ℕ → ℝ)
    {rBar : ℝ} (δ₀ : ℝ) {δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ}
    (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (vHat w₀ w₁ : H) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto (varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop (𝓝 δBar) :=
  exists_tendsto_adaptiveFRBStep
    (varInertialAnchoredFRBStep_one S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (fun _ hk ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hk)
    hδ₁ hrBar hL hT_lip hc_nonneg hc_sum

/-- Strict positivity of all step sizes $\delta_n$ ($n \in \mathbb{N}$) generated by
`inertialAnchoredFRBStep` when $\delta_0, \delta_1 > 0$, $\bar{r} > 0$, $T$ is $L$-Lipschitz with
$L > 0$, and $c_n \ge 0$ for $n \ge 1$. -/
theorem inertialAnchoredFRBStep_pos (S : H → Set H) {T : H → H} (ϑBar : ℝ)
    {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ}
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (vHat w₀ w₁ : H) (n : ℕ) :
    0 < inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁ n := by
  rw [inertialAnchoredFRBStep_eq_varInertial]
  exact varInertialAnchoredFRBStep_pos S (fun _ ↦ ϑBar) σ hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg
    vHat w₀ w₁ n

/-- Convergence of the self-adaptive step-size sequence `inertialAnchoredFRBStep` to a positive
limit $\bar{\delta} \in [\min\{\bar{r} L^{-1}, \delta_1\},\, \delta_1 + \sum_{k=0}^\infty c_{k+1}]$
when $\delta_1 > 0$, $\bar{r} > 0$, $T$ is $L$-Lipschitz with $L > 0$, and $(c_{k+1})_{k \in
\mathbb{N}}$ is nonnegative and summable. -/
theorem exists_tendsto_inertialAnchoredFRBStep (S : H → Set H) {T : H → H} (ϑBar : ℝ)
    {rBar : ℝ} (δ₀ : ℝ) {δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ}
    (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (vHat w₀ w₁ : H) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto (inertialAnchoredFRBStep S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop (𝓝 δBar) := by
  rw [inertialAnchoredFRBStep_eq_varInertial]
  exact exists_tendsto_varInertialAnchoredFRBStep S (fun _ ↦ ϑBar) δ₀ σ hδ₁ hrBar hL hT_lip
    hc_nonneg hc_sum vHat w₀ w₁

end Iteration

/-! ### Inertial Lyapunov Functional, Coercivity, and Dissipation -/

section LyapunovCoercivity

private lemma norm_sub_sq_le_two_mul_add {H : Type*} [NormedAddCommGroup H] (x y z : H) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have htri : ‖x - z‖ ≤ ‖y - x‖ + ‖y - z‖ := by
    rw [norm_sub_rev y x]
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  have hsq : ‖x - z‖ ^ 2 ≤ (‖y - x‖ + ‖y - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖y - x‖ - ‖y - z‖)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inertial Lyapunov functional
$\hat{t}_n = \|w_n - \widehat{w}\|^2 - \vartheta_n \|w_{n-1} - \widehat{w}\|^2 +
2 \delta_{n-1} \langle T w_n - T w_{n-1}, \widehat{w} - w_n \rangle +
\frac{1}{2} \|w_n - w_{n-1}\|^2$ for the variable-inertial anchored forward-reflected-backward
splitting method. -/
noncomputable def varInertialLyapunov (T : H → H) (ϑ δ : ℕ → ℝ) (w : ℕ → H)
    (wHat : H) (n : ℕ) : ℝ :=
  ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
    2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
    (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2

/-- Definitional unfolding of `varInertialLyapunov` as a scalar sequence. -/
theorem varInertialLyapunov_def (T : H → H) (ϑ δ : ℕ → ℝ) (w : ℕ → H) (wHat : H) :
    varInertialLyapunov T ϑ δ w wHat = fun n ↦
      ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
        2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
        (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `varInertialLyapunov` at index $n$. -/
@[simp, grind =] theorem varInertialLyapunov_apply (T : H → H) (ϑ δ : ℕ → ℝ) (w : ℕ → H)
    (wHat : H) (n : ℕ) :
    varInertialLyapunov T ϑ δ w wHat n =
      ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
        2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
        (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2 := by
  rfl

/-- Lower bound for `varInertialLyapunov`: whenever $\delta_{n-1} \ge 0$, $\delta_n > 0$,
$0 \le \vartheta_n \le \bar{\vartheta}$, $\bar{r} \ge 0$, and
$\delta_n \|T w_n - T w_{n-1}\| \le \bar{r} \|w_n - w_{n-1}\|$, one has
$(1/2 - (\delta_{n-1}/\delta_n)\bar{r} - 2\bar{\vartheta})(\|w_n - \widehat{w}\|^2 +
\|w_n - w_{n-1}\|^2) \le \hat{t}_n$. -/
theorem varInertialLyapunov_lower_bound {T : H → H} {ϑ δ : ℕ → ℝ} {ϑBar rBar : ℝ}
    {w : ℕ → H} (wHat : H) {n : ℕ} (hδPrev_nn : 0 ≤ δ (n - 1)) (hδCurr_pos : 0 < δ n)
    (hϑ_nn : 0 ≤ ϑ n) (hϑ_le : ϑ n ≤ ϑBar) (hr_nn : 0 ≤ rBar)
    (hstep_lip : δ n * ‖T (w n) - T (w (n - 1))‖ ≤ rBar * ‖w n - w (n - 1)‖) :
    (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑBar) *
        (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
      varInertialLyapunov T ϑ δ w wHat n := by
  have hin : -⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      ‖T (w n) - T (w (n - 1))‖ * ‖w n - wHat‖ := by
    rw [← inner_neg_right, neg_sub]; exact real_inner_le_norm _ _
  have h2cs : 2 * δ n * (-⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ) ≤
      rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * δ n)
    have h2 : 2 * (δ n * ‖T (w n) - T (w (n - 1))‖) * ‖w n - wHat‖ ≤
        2 * (rBar * ‖w n - w (n - 1)‖) * ‖w n - wHat‖ := by gcongr
    nlinarith [sq_nonneg (‖w n - w (n - 1)‖ - ‖w n - wHat‖)]
  have hcross : -2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      (δ (n - 1) / δ n) * rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2) := by
    have hmult := mul_le_mul_of_nonneg_left h2cs (div_nonneg hδPrev_nn hδCurr_pos.le)
    have hlhs : (δ (n - 1) / δ n) * (2 * δ n * (-⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ)) =
        -2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ := by
      field_simp [hδCurr_pos.ne']
    rw [hlhs] at hmult; linarith
  have hprev_sq : ϑ n * ‖w (n - 1) - wHat‖ ^ 2 ≤
      2 * ϑBar * ‖w n - w (n - 1)‖ ^ 2 + 2 * ϑBar * ‖w n - wHat‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_add (w (n - 1)) (w n) wHat) hϑ_nn
    have h2 := mul_le_mul_of_nonneg_right hϑ_le
      (by positivity : 0 ≤ 2 * ‖w n - w (n - 1)‖ ^ 2 + 2 * ‖w n - wHat‖ ^ 2)
    linarith
  rw [varInertialLyapunov_apply]
  linarith [sq_nonneg ‖w n - wHat‖]

end LyapunovCoercivity

section LyapunovDissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step contraction-dissipation inequality for `varInertialLyapunov` along
`varInertialAnchoredFRBSeq` for every $n \ge 2$ and $\widehat{w} \in \mathrm{zer}(S + T)$ under
nonnegative nondecreasing inertial weights $\vartheta_n \le \vartheta_{n+1}$. -/
theorem varInertialLyapunov_succ_le {S : H → Set H} {T : H → H}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    {ϑ : ℕ → ℝ} {rBar δ₀ δ₁ : ℝ} {σ c : ℕ → ℝ} (hr_nn : 0 ≤ rBar)
    (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hϑ_nonneg : ∀ n ≥ 1, 0 ≤ ϑ n) (hϑ_mono : ∀ n ≥ 1, ϑ n ≤ ϑ (n + 1))
    (vHat w₀ w₁ : H) {wHat : H} (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T)))
    (hδ_pos : ∀ n, 0 < varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
    {n : ℕ} (hn : 2 ≤ n) :
    let w := varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
    let δ := varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
    varInertialLyapunov T ϑ δ w wHat (n + 1) +
        ((1 - σ n) * (1 - ϑ n) - (δ (n - 1) / δ n) * rBar * (1 - σ n) - 1 / 2) *
          ‖w (n + 1) - w n‖ ^ 2 +
        (1 - σ n) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) *
          ‖w n - w (n - 1)‖ ^ 2 ≤
      (1 - σ n) * varInertialLyapunov T ϑ δ w wHat n +
        σ n * (‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2) := by
  intro w δ
  have hn1 : 1 ≤ n := by omega
  have h1σ_nn : 0 ≤ 1 - σ n := sub_nonneg.mpr (hσ_lt n hn1).le
  have hσ_nn : 0 ≤ σ n := (hσ_pos n hn1).le
  have hϑ_nn : 0 ≤ ϑ n := hϑ_nonneg n hn1
  have hstep_lip : δ n * ‖T (w n) - T (w (n - 1))‖ ≤ rBar * ‖w n - w (n - 1)‖ :=
    adaptiveFRBStep_mul_norm_sub_pred_le hr_nn
      (fun _ hk ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hk) hn
  let b : H := w n + ϑ n • (w n - w (n - 1))
  have hrec_w : w (n + 1) = resolvent S (δ n)
      ((σ n • vHat + (1 - σ n) • b) - δ n • T (w n) -
        (δ (n - 1) * (1 - σ n)) • (T (w n) - T (w (n - 1)))) :=
    varInertialAnchoredFRBSeq_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hn1
  have hstep := frb_one_step_norm_sq_le hS hT_mono (hδ_pos (n - 1)).le (hδ_pos n) h1σ_nn hr_nn
    hwHat hrec_w hstep_lip
  have hcombo := norm_combo_sub_sq_sub_norm_combo_sub_sq (σ n) vHat b wHat (w (n + 1))
  have hinert_eq : ‖b - wHat‖ ^ 2 =
      (1 + ϑ n) * ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
        ϑ n * (1 + ϑ n) * ‖w n - w (n - 1)‖ ^ 2 :=
    norm_inertial_sub_sq (ϑ n) (w n) (w (n - 1)) wHat
  have hinert_ge :
      (1 - σ n) * (1 - ϑ n) * ‖w (n + 1) - w n‖ ^ 2 +
        (1 - σ n) * (ϑ n ^ 2 - ϑ n) * ‖w n - w (n - 1)‖ ^ 2 ≤
      (1 - σ n) * ‖w (n + 1) - b‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (norm_sub_inertial_sq_ge hϑ_nn (w (n + 1)) (w n) (w (n - 1))) h1σ_nn
    dsimp only [b]; linarith
  have hcurr_sq : (1 - σ n) * (1 + ϑ n) * ‖w n - wHat‖ ^ 2 ≤
      ((1 - σ n) + ϑ (n + 1)) * ‖w n - wHat‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hϑ_mono n hn1, mul_nonneg hσ_nn hϑ_nn]
  have hcombo_exp :
      ‖(σ n • vHat + (1 - σ n) • b) - wHat‖ ^ 2 -
          ‖w (n + 1) - (σ n • vHat + (1 - σ n) • b)‖ ^ 2 =
        (1 - σ n) * (1 + ϑ n) * ‖w n - wHat‖ ^ 2 -
          (1 - σ n) * (ϑ n * ‖w (n - 1) - wHat‖ ^ 2) +
          (1 - σ n) * (ϑ n * (1 + ϑ n)) * ‖w n - w (n - 1)‖ ^ 2 -
          (1 - σ n) * ‖w (n + 1) - b‖ ^ 2 +
          σ n * (‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2) := by
    rw [hcombo, hinert_eq]; ring
  have hd_id :
      (1 - σ n) * (ϑ n * (1 + ϑ n)) * ‖w n - w (n - 1)‖ ^ 2 -
          (1 - σ n) * (ϑ n ^ 2 - ϑ n) * ‖w n - w (n - 1)‖ ^ 2 +
          (δ (n - 1) / δ n) * rBar * (1 - σ n) *
            (‖w n - w (n - 1)‖ ^ 2 + ‖w (n + 1) - w n‖ ^ 2) -
          (1 - σ n) * (1 - ϑ n) * ‖w (n + 1) - w n‖ ^ 2 =
        (1 - σ n) * ((1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2) -
          (1 - σ n) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) * ‖w n - w (n - 1)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖w (n + 1) - w n‖ ^ 2 -
          ((1 - σ n) * (1 - ϑ n) - (δ (n - 1) / δ n) * rBar * (1 - σ n) - 1 / 2) *
            ‖w (n + 1) - w n‖ ^ 2 := by ring
  rw [varInertialLyapunov_apply, varInertialLyapunov_apply, Nat.add_sub_cancel]
  linarith

/-- Uniform eventual coercivity and dissipation of `varInertialLyapunov` along
`varInertialAnchoredFRBSeq`: under $\bar{\beta} \in (0, 1/4)$,
$\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$,
$0 \le \vartheta_n \le \vartheta_{n+1} \le \bar{\vartheta} < \min\{\bar{\beta}/2,
(1/2 - \bar{r})/2\}$, summable nonnegative $(c_{k+1})_{k \in \mathbb{N}}$, and $\sigma_n \to 0$,
there exists $\bar{\gamma} > 0$ providing simultaneous eventual coercivity and dissipation. -/
theorem eventually_varInertial_dissipation
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hL : 0 < L) (hT_lip : LipschitzWith L T)
    {ϑ : ℕ → ℝ} {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : ∀ n ≥ 1, 0 ≤ ϑ n) (hϑ_mono : ∀ n ≥ 1, ϑ n ≤ ϑ (n + 1))
    (hϑ_le : ∀ n ≥ 1, ϑ n ≤ ϑBar) (hϑBar : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (vHat w₀ w₁ : H) {wHat : H} (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T))) :
    let w := varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
    let δ := varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
    ∃ γBar > 0, ∀ᶠ n in atTop,
      γBar * (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        varInertialLyapunov T ϑ δ w wHat n ∧
      varInertialLyapunov T ϑ δ w wHat (n + 1) +
          γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        (1 - σ n) * varInertialLyapunov T ϑ δ w wHat n +
          σ n * (‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2) := by
  intro w δ
  have hr_pos : 0 < rBar := hβ.1.trans hr.1
  have hϑBar_nn : 0 ≤ ϑBar := (hϑ_nonneg 1 le_rfl).trans (hϑ_le 1 le_rfl)
  have hϑ_lt_β : ϑBar < βBar / 2 := (lt_min_iff.mp hϑBar).1
  have hϑ_lt_r : ϑBar < (1 / 2 - rBar) / 2 := (lt_min_iff.mp hϑBar).2
  have hδ_pos : ∀ n, 0 < δ n :=
    varInertialAnchoredFRBStep_pos S ϑ σ hδ₀ hδ₁ hr_pos hL hT_lip hc_nonneg vHat w₀ w₁
  have hδ_ratio : Tendsto (fun n ↦ δ (n - 1) / δ n) atTop (𝓝 1) :=
    tendsto_div_adaptiveFRBStep_one
      (varInertialAnchoredFRBStep_one S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)
      (fun _ hk ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hk)
      hδ₁ hr_pos hL hT_lip hc_nonneg hc_sum
  have hr_lim : Tendsto (fun n ↦ (δ (n - 1) / δ n) * rBar) atTop (𝓝 rBar) := by
    simpa only [one_mul] using hδ_ratio.mul_const rBar
  let c₁ : ℝ := (βBar - 2 * ϑBar) / 2
  let c₂ : ℝ := (1 / 2 - rBar - 2 * ϑBar) / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; linarith
  let γBar : ℝ := min c₁ (c₂ / 2)
  have hγ_pos : 0 < γBar := lt_min hc₁_pos (half_pos hc₂_pos)
  have hd_lim : Tendsto
      (fun n ↦ (1 - σ n) * (1 - ϑBar - (δ (n - 1) / δ n) * rBar) - 1 / 2)
      atTop (𝓝 (1 / 2 - rBar - ϑBar)) := by
    have h1 : Tendsto (fun n ↦ 1 - σ n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hσ_zero
    have h2 : Tendsto (fun n ↦ 1 - ϑBar - (δ (n - 1) / δ n) * rBar) atTop
        (𝓝 (1 - ϑBar - rBar)) := (tendsto_const_nhds (x := 1 - ϑBar)).sub hr_lim
    have h3 := (h1.mul h2).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    convert h3 using 2; ring
  have hd_gt : c₂ < 1 / 2 - rBar - ϑBar := by dsimp only [c₂]; linarith
  refine ⟨γBar, hγ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_order.mp hr_lim).2 (1 / 2 - βBar) (by linarith [hr.2]),
    (tendsto_order.mp hr_lim).2 (rBar + c₂) (by linarith),
    (tendsto_order.mp hσ_zero).2 (1 / 2) one_half_pos,
    (tendsto_order.mp hd_lim).1 c₂ hd_gt] with n hn hr_β hr_c₂ hσ_half hd_c₂
  have hn1 : 1 ≤ n := by omega
  have hstep_lip : δ n * ‖T (w n) - T (w (n - 1))‖ ≤ rBar * ‖w n - w (n - 1)‖ :=
    adaptiveFRBStep_mul_norm_sub_pred_le hr_pos.le
      (fun _ hk ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hk) hn
  have hlb_raw := varInertialLyapunov_lower_bound wHat (hδ_pos (n - 1)).le (hδ_pos n)
    (hϑ_nonneg n hn1) (hϑ_le n hn1) hr_pos.le hstep_lip
  have hγ_le_coerc : γBar ≤ 1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑBar := by
    have : γBar ≤ c₂ / 2 := min_le_right _ _
    dsimp only [c₂] at hr_c₂ this; linarith
  have hcoerc : γBar * (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
      varInertialLyapunov T ϑ δ w wHat n :=
    (mul_le_mul_of_nonneg_right hγ_le_coerc (by positivity)).trans hlb_raw
  have hsucc := varInertialLyapunov_succ_le hS hT_mono hr_pos.le hσ_pos hσ_lt
    hϑ_nonneg hϑ_mono vHat w₀ w₁ hwHat hδ_pos hn
  have h1σ_pos : 0 < 1 - σ n := sub_pos.mpr (hσ_lt n hn1)
  have hϑn_le : ϑ n ≤ ϑBar := hϑ_le n hn1
  have hcoef_next : γBar ≤
      (1 - σ n) * (1 - ϑ n) - (δ (n - 1) / δ n) * rBar * (1 - σ n) - 1 / 2 := by
    have hmono_ϑ : (1 - σ n) * (1 - ϑBar) ≤ (1 - σ n) * (1 - ϑ n) :=
      mul_le_mul_of_nonneg_left (by linarith) h1σ_pos.le
    have hγ_c₂ : γBar ≤ c₂ := (min_le_right _ _).trans (by linarith)
    linarith
  have hcoef_curr : γBar ≤ (1 - σ n) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) := by
    have h1 : βBar - 2 * ϑBar ≤ 1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n := by linarith
    have h2 : (1 / 2 : ℝ) * (βBar - 2 * ϑBar) ≤
        (1 - σ n) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) := by nlinarith
    have hγ_c₁ : γBar ≤ c₁ := min_le_left _ _
    dsimp only [c₁] at hγ_c₁; linarith
  have hd1 := mul_le_mul_of_nonneg_right hcoef_next (sq_nonneg ‖w (n + 1) - w n‖)
  have hd2 := mul_le_mul_of_nonneg_right hcoef_curr (sq_nonneg ‖w n - w (n - 1)‖)
  exact ⟨hcoerc, by dsimp only [w, δ] at hsucc ⊢; linarith⟩

end LyapunovDissipation

end Papers.arxiv_2208_06871
