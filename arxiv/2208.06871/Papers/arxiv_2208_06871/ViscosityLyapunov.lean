module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v1, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06871.AdaptiveStep

/-!
# Viscosity and Inertial Viscosity Forward-Reflected-Backward Iterations and Lyapunov Estimates

Viscosity-type, constant-inertial viscosity-type, and variable-inertial viscosity-type
forward-reflected-backward (FRB) splitting iterations with self-adaptive step sizes, specialization
identities, contraction-extrapolation norm estimates, and unified eventual Lyapunov dissipation
under standard Lean axioms for $0 \in (S + T)(w)$ in Izuchukwu, Reich, Shehu, and Taiwo
(`arXiv:2208.06871v1`, `IRST.tex`):

1. **Viscosity, constant-inertial, and variable-inertial FRB iterations**: `viscosityFRB*`,
   `inertialViscosityFRB*`, and `varInertialViscosityFRB*`, `@[simp]` specializations at
   $\vartheta \equiv 0$ and $\vartheta \equiv \bar{\vartheta}$, step-size positivity, and
   $\delta_n \to \bar{\delta}$ with $\delta_{n-1} / \delta_n \to 1$.
2. **Contraction-extrapolation bounds and unified Lyapunov dissipation**: polarization identity and
   contraction bounds for $\|U w_n - \widehat{w}\|^2 - \|w_{n+1} - U w_n\|^2$, coercivity of
   `viscosityLyapunov`, and eventual dissipation at rate $\sigma_n(1 - 2\bar{\kappa})$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2208_06871`:
- Iterations, specializations & step sizes: `viscosityFRBState`, `viscosityFRBSeq`,
  `viscosityFRBStep`, `inertialViscosityFRBState`, `inertialViscosityFRBSeq`,
  `inertialViscosityFRBStep`, `varInertialViscosityFRBState`, `varInertialViscosityFRBSeq`,
  `varInertialViscosityFRBStep`, `varInertialViscosityFRBState_zero_inert`,
  `varInertialViscosityFRBSeq_zero_inert`, `varInertialViscosityFRBStep_zero_inert`,
  `varInertialViscosityFRBState_const`, `varInertialViscosityFRBSeq_const`,
  `varInertialViscosityFRBStep_const`, `varInertialViscosityFRBStep_pos`,
  `exists_tendsto_varInertialViscosityFRBStep`, `tendsto_div_varInertialViscosityFRBStep_one`,
  `viscosityFRBStep_pos`, `exists_tendsto_viscosityFRBStep`, `tendsto_div_viscosityFRBStep_one`,
  `inertialViscosityFRBStep_pos`, `exists_tendsto_inertialViscosityFRBStep`,
  `tendsto_div_inertialViscosityFRBStep_one`.
- Contraction-extrapolation & Lyapunov dissipation: `norm_apply_sub_sq_sub_norm_sub_apply_sq`,
  `norm_apply_sub_sq_sub_norm_sub_apply_sq_le_inner`,
  `norm_apply_sub_sq_sub_norm_sub_apply_sq_le_norm`, `viscosityLyapunov`, `viscosityLyapunov_def`,
  `viscosityLyapunov_apply`, `viscosityLyapunov_lower_bound`, `eventually_viscosity_dissipation`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v1`, lines 615–754):
- Algorithm 5.1 (`IRST.tex:619-626`): `viscosityFRBState`, `viscosityFRBSeq`, `viscosityFRBStep`,
  `viscosityFRBStep_pos`, `exists_tendsto_viscosityFRBStep`, `tendsto_div_viscosityFRBStep_one`.
- Algorithm 5.4 (`IRST.tex:730-737`): `inertialViscosityFRBState`, `inertialViscosityFRBSeq`,
  `inertialViscosityFRBStep`, `inertialViscosityFRBStep_pos`,
  `exists_tendsto_inertialViscosityFRBStep`, `tendsto_div_inertialViscosityFRBStep_one`.
- Remark 5.6 (`IRST.tex:745-747`): `varInertialViscosityFRBState`, `varInertialViscosityFRBSeq`,
  `varInertialViscosityFRBStep`, `varInertialViscosityFRB*_zero_inert`,
  `varInertialViscosityFRB*_const`, `varInertialViscosityFRBStep_pos`,
  `exists_tendsto_varInertialViscosityFRBStep`, `tendsto_div_varInertialViscosityFRBStep_one`.
- Eqs. (5.1)-(5.7) (`IRST.tex:635-680, 689-719`): `norm_apply_sub_sq_sub_norm_sub_apply_sq*`,
  `viscosityLyapunov*`, `eventually_viscosity_dissipation`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Viscosity, Constant-Inertial, and Variable-Inertial FRB Iterations and Step Sizes -/

section IterationDefs

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Two-step state sequence $(w_n, w_{n+1}, \delta_n, \delta_{n+1})$ for viscosity FRB. -/
noncomputable def viscosityFRBState (S : H → Set H) (T U : H → H) (κBar rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (w₀ w₁ : H) : ℕ → H × H × ℝ × ℝ
  | 0 => (w₀, w₁, δ₀, δ₁)
  | m + 1 =>
    let (wPrev, wCurr, δPrev, δCurr) := viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ m
    let wNext := resolvent S δCurr (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • wCurr -
      δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
    (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of the viscosity-type FRB splitting method. -/
noncomputable def viscosityFRBSeq (S : H → Set H) (T U : H → H) (κBar rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (w₀ w₁ : H) (n : ℕ) : H :=
  (viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n).1
/-- Self-adaptive step-size sequence $(\delta_n)_{n \in \mathbb{N}}$ for `viscosityFRBSeq`. -/
noncomputable def viscosityFRBStep (S : H → Set H) (T U : H → H) (κBar rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (w₀ w₁ : H) (n : ℕ) : ℝ :=
  (viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n).2.2.1

/-- Two-step state sequence $(w_n, w_{n+1}, \delta_n, \delta_{n+1})$ for constant-inertial
viscosity FRB splitting. -/
noncomputable def inertialViscosityFRBState (S : H → Set H) (T U : H → H)
    (ϑBar κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H) : ℕ → H × H × ℝ × ℝ
  | 0 => (w₀, w₁, δ₀, δ₁)
  | m + 1 =>
    let (wPrev, wCurr, δPrev, δCurr) :=
      inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ m
    let wNext := resolvent S δCurr
      (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • (wCurr + ϑBar • (wCurr - wPrev)) -
        δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
    (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of constant-inertial viscosity FRB splitting. -/
noncomputable def inertialViscosityFRBSeq (S : H → Set H) (T U : H → H)
    (ϑBar κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H) (n : ℕ) : H :=
  (inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n).1
/-- Step-size sequence $(\delta_n)_{n \in \mathbb{N}}$ for `inertialViscosityFRBSeq`. -/
noncomputable def inertialViscosityFRBStep (S : H → Set H) (T U : H → H)
    (ϑBar κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H) (n : ℕ) : ℝ :=
  (inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n).2.2.1

/-- Two-step state sequence $(w_n, w_{n+1}, \delta_n, \delta_{n+1})$ for variable-inertial
viscosity FRB splitting. -/
noncomputable def varInertialViscosityFRBState (S : H → Set H) (T U : H → H)
    (ϑ : ℕ → ℝ) (κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H) : ℕ → H × H × ℝ × ℝ
  | 0 => (w₀, w₁, δ₀, δ₁)
  | m + 1 =>
    let (wPrev, wCurr, δPrev, δCurr) :=
      varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ m
    let wNext := resolvent S δCurr
      (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • (wCurr + ϑ (m + 1) • (wCurr - wPrev)) -
        δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
    (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of variable-inertial viscosity FRB splitting. -/
noncomputable def varInertialViscosityFRBSeq (S : H → Set H) (T U : H → H)
    (ϑ : ℕ → ℝ) (κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H) (n : ℕ) : H :=
  (varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n).1
/-- Step-size sequence $(\delta_n)_{n \in \mathbb{N}}$ for `varInertialViscosityFRBSeq`. -/
noncomputable def varInertialViscosityFRBStep (S : H → Set H) (T U : H → H)
    (ϑ : ℕ → ℝ) (κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H) (n : ℕ) : ℝ :=
  (varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n).2.2.1

end IterationDefs

section VarInertialViscosityLemmas

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
variable (S : H → Set H) (T U : H → H) (ϑ : ℕ → ℝ) (κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H)

/-- Stepwise definitional equation for `varInertialViscosityFRBState`. -/
theorem varInertialViscosityFRBState_def :
    ∀ n : ℕ, varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁, δ₀, δ₁)
      | m + 1 =>
        let (wPrev, wCurr, δPrev, δCurr) :=
          varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ m
        let wNext := resolvent S δCurr
          (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • (wCurr + ϑ (m + 1) • (wCurr - wPrev)) -
            δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
        (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
  | 0 => by rfl | _ + 1 => by rfl
/-- Initial state of `varInertialViscosityFRBState` at index $0$. -/
@[simp, grind =] theorem varInertialViscosityFRBState_zero :
    varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = (w₀, w₁, δ₀, δ₁) := by rfl
/-- Successor state transition of `varInertialViscosityFRBState` at index $m + 1$. -/
@[simp, grind =] theorem varInertialViscosityFRBState_succ (m : ℕ) :
    varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1) =
      let (wPrev, wCurr, δPrev, δCurr) :=
        varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ m
      let wNext := resolvent S δCurr
        (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • (wCurr + ϑ (m + 1) • (wCurr - wPrev)) -
          δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
      (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))) := by rfl
/-- Definitional unfolding of `varInertialViscosityFRBSeq`. -/
theorem varInertialViscosityFRBSeq_def (n : ℕ) :
    varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      (varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n).1 := by rfl
/-- Definitional unfolding of `varInertialViscosityFRBStep`. -/
theorem varInertialViscosityFRBStep_def (n : ℕ) :
    varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      (varInertialViscosityFRBState S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n).2.2.1 := by rfl
/-- Initial iterate $w_0$ of `varInertialViscosityFRBSeq`. -/
@[simp, grind =] theorem varInertialViscosityFRBSeq_zero :
    varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = w₀ := by rfl
/-- Second initial iterate $w_1$ of `varInertialViscosityFRBSeq`. -/
@[simp, grind =] theorem varInertialViscosityFRBSeq_one :
    varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ 1 = w₁ := by rfl
/-- Two-step recurrence equation for `varInertialViscosityFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem varInertialViscosityFRBSeq_add_two (m : ℕ) :
    varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2) =
      let w := varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁
      let δ := varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁
      resolvent S (δ (m + 1)) (σ (m + 1) • U (w (m + 1)) +
        (1 - σ (m + 1)) • (w (m + 1) + ϑ (m + 1) • (w (m + 1) - w m)) - δ (m + 1) • T (w (m + 1)) -
        (δ m * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T (w (m + 1)) - T (w m))) := by rfl
/-- One-step recurrence for `varInertialViscosityFRBSeq` for every $n \ge 1$. -/
theorem varInertialViscosityFRBSeq_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1) =
      let w := varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁
      let δ := varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁
      resolvent S (δ n) (σ n • U (w n) + (1 - σ n) • (w n + ϑ n • (w n - w (n - 1))) -
        δ n • T (w n) - (δ (n - 1) * (1 - σ n * (1 - 2 * κBar))) • (T (w n) - T (w (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    varInertialViscosityFRBSeq_add_two S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ m
/-- Initial step size $\delta_0$ of `varInertialViscosityFRBStep`. -/
@[simp, grind =] theorem varInertialViscosityFRBStep_zero :
    varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = δ₀ := by rfl
/-- Second initial step size $\delta_1$ of `varInertialViscosityFRBStep`. -/
@[simp, grind =] theorem varInertialViscosityFRBStep_one :
    varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ 1 = δ₁ := by rfl
/-- Two-step recurrence equation for `varInertialViscosityFRBStep` at index $m + 2$. -/
@[simp, grind =] theorem varInertialViscosityFRBStep_add_two (m : ℕ) :
    varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2) =
      adaptiveFRBStepUpdate T rBar
        (varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1))
        (varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2))
        (varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1))
        (c (m + 1)) := by
  rfl
/-- One-step recurrence for `varInertialViscosityFRBStep` for every $n \ge 1$. -/
theorem varInertialViscosityFRBStep_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar
        (varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n)
        (varInertialViscosityFRBSeq S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1))
        (varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n) (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

end VarInertialViscosityLemmas

section ViscosityLemmas

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
variable (S : H → Set H) (T U : H → H) (κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H)

/-- Stepwise definitional equation for `viscosityFRBState`. -/
theorem viscosityFRBState_def :
    ∀ n : ℕ, viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁, δ₀, δ₁)
      | m + 1 =>
        let (wPrev, wCurr, δPrev, δCurr) := viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ m
        let wNext := resolvent S δCurr (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • wCurr -
          δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
        (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
  | 0 => by rfl | _ + 1 => by rfl
/-- Initial state of `viscosityFRBState` at index $0$. -/
@[simp, grind =] theorem viscosityFRBState_zero :
    viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = (w₀, w₁, δ₀, δ₁) := by rfl
/-- Successor state transition of `viscosityFRBState` at index $m + 1$. -/
@[simp, grind =] theorem viscosityFRBState_succ (m : ℕ) :
    viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1) =
      let (wPrev, wCurr, δPrev, δCurr) := viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ m
      let wNext := resolvent S δCurr (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • wCurr -
        δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
      (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))) := by rfl
/-- Definitional unfolding of `viscosityFRBSeq`. -/
theorem viscosityFRBSeq_def (n : ℕ) :
    viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      (viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n).1 := by rfl
/-- Definitional unfolding of `viscosityFRBStep`. -/
theorem viscosityFRBStep_def (n : ℕ) :
    viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      (viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n).2.2.1 := by rfl
/-- Initial iterate $w_0$ of `viscosityFRBSeq`. -/
@[simp, grind =] theorem viscosityFRBSeq_zero :
    viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = w₀ := by rfl
/-- Second initial iterate $w_1$ of `viscosityFRBSeq`. -/
@[simp, grind =] theorem viscosityFRBSeq_one :
    viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ 1 = w₁ := by rfl
/-- Two-step recurrence equation for `viscosityFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem viscosityFRBSeq_add_two (m : ℕ) :
    viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2) =
      let w := viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁
      let δ := viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁
      resolvent S (δ (m + 1)) (σ (m + 1) • U (w (m + 1)) + (1 - σ (m + 1)) • w (m + 1) -
        δ (m + 1) • T (w (m + 1)) -
        (δ m * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T (w (m + 1)) - T (w m))) := by rfl
/-- One-step recurrence for `viscosityFRBSeq` for every $n \ge 1$. -/
theorem viscosityFRBSeq_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1) =
      let w := viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁
      let δ := viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁
      resolvent S (δ n) (σ n • U (w n) + (1 - σ n) • w n - δ n • T (w n) -
        (δ (n - 1) * (1 - σ n * (1 - 2 * κBar))) • (T (w n) - T (w (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using viscosityFRBSeq_add_two S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ m
/-- Initial step size $\delta_0$ of `viscosityFRBStep`. -/
@[simp, grind =] theorem viscosityFRBStep_zero :
    viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = δ₀ := by rfl
/-- Second initial step size $\delta_1$ of `viscosityFRBStep`. -/
@[simp, grind =] theorem viscosityFRBStep_one :
    viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ 1 = δ₁ := by rfl
/-- Two-step recurrence equation for `viscosityFRBStep` at index $m + 2$. -/
@[simp, grind =] theorem viscosityFRBStep_add_two (m : ℕ) :
    viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2) =
      adaptiveFRBStepUpdate T rBar
        (viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1))
        (viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2))
        (viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1)) (c (m + 1)) := by rfl
/-- One-step recurrence for `viscosityFRBStep` for every $n \ge 1$. -/
theorem viscosityFRBStep_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar
        (viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n)
        (viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1))
        (viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n) (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
/-- Specializing `varInertialViscosityFRBState` to $\vartheta \equiv 0$. -/
@[simp] theorem varInertialViscosityFRBState_zero_inert :
    varInertialViscosityFRBState S T U (fun _ ↦ 0) κBar rBar δ₀ δ₁ σ c w₀ w₁ =
      viscosityFRBState S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ := by
  ext n : 1; induction n with
  | zero => simp only [varInertialViscosityFRBState_zero, viscosityFRBState_zero]
  | succ _ ih =>
    simp only [varInertialViscosityFRBState_succ, viscosityFRBState_succ, ih, zero_smul, add_zero]
/-- Specializing `varInertialViscosityFRBSeq` to $\vartheta \equiv 0$ gives `viscosityFRBSeq`. -/
@[simp] theorem varInertialViscosityFRBSeq_zero_inert :
    varInertialViscosityFRBSeq S T U (fun _ ↦ 0) κBar rBar δ₀ δ₁ σ c w₀ w₁ =
      viscosityFRBSeq S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ := by
  ext n; simp only [varInertialViscosityFRBSeq_def, viscosityFRBSeq_def,
    varInertialViscosityFRBState_zero_inert]
/-- Specializing `varInertialViscosityFRBStep` to $\vartheta \equiv 0$ gives `viscosityFRBStep`. -/
@[simp] theorem varInertialViscosityFRBStep_zero_inert :
    varInertialViscosityFRBStep S T U (fun _ ↦ 0) κBar rBar δ₀ δ₁ σ c w₀ w₁ =
      viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ := by
  ext n; simp only [varInertialViscosityFRBStep_def, viscosityFRBStep_def,
    varInertialViscosityFRBState_zero_inert]

end ViscosityLemmas

section InertialViscosityLemmas

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
variable (S : H → Set H) (T U : H → H) (ϑBar κBar rBar δ₀ δ₁ : ℝ) (σ c : ℕ → ℝ) (w₀ w₁ : H)

/-- Stepwise definitional equation for `inertialViscosityFRBState`. -/
theorem inertialViscosityFRBState_def :
    ∀ n : ℕ, inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁, δ₀, δ₁)
      | m + 1 =>
        let (wPrev, wCurr, δPrev, δCurr) :=
          inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ m
        let wNext := resolvent S δCurr
          (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • (wCurr + ϑBar • (wCurr - wPrev)) -
            δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
        (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1)))
  | 0 => by rfl | _ + 1 => by rfl
/-- Initial state of `inertialViscosityFRBState` at index $0$. -/
@[simp, grind =] theorem inertialViscosityFRBState_zero :
    inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = (w₀, w₁, δ₀, δ₁) := by rfl
/-- Successor state transition of `inertialViscosityFRBState` at index $m + 1$. -/
@[simp, grind =] theorem inertialViscosityFRBState_succ (m : ℕ) :
    inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1) =
      let (wPrev, wCurr, δPrev, δCurr) :=
        inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ m
      let wNext := resolvent S δCurr
        (σ (m + 1) • U wCurr + (1 - σ (m + 1)) • (wCurr + ϑBar • (wCurr - wPrev)) -
          δCurr • T wCurr - (δPrev * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T wCurr - T wPrev))
      (wCurr, wNext, δCurr, adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))) := by rfl
/-- Definitional unfolding of `inertialViscosityFRBSeq`. -/
theorem inertialViscosityFRBSeq_def (n : ℕ) :
    inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      (inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n).1 := by rfl
/-- Definitional unfolding of `inertialViscosityFRBStep`. -/
theorem inertialViscosityFRBStep_def (n : ℕ) :
    inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n =
      (inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n).2.2.1 := by rfl
/-- Initial iterate $w_0$ of `inertialViscosityFRBSeq`. -/
@[simp, grind =] theorem inertialViscosityFRBSeq_zero :
    inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = w₀ := by rfl
/-- Second initial iterate $w_1$ of `inertialViscosityFRBSeq`. -/
@[simp, grind =] theorem inertialViscosityFRBSeq_one :
    inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ 1 = w₁ := by rfl
/-- Two-step recurrence equation for `inertialViscosityFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem inertialViscosityFRBSeq_add_two (m : ℕ) :
    inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2) =
      let w := inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁
      let δ := inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁
      resolvent S (δ (m + 1)) (σ (m + 1) • U (w (m + 1)) +
        (1 - σ (m + 1)) • (w (m + 1) + ϑBar • (w (m + 1) - w m)) - δ (m + 1) • T (w (m + 1)) -
        (δ m * (1 - σ (m + 1) * (1 - 2 * κBar))) • (T (w (m + 1)) - T (w m))) := by rfl
/-- One-step recurrence for `inertialViscosityFRBSeq` for every $n \ge 1$. -/
theorem inertialViscosityFRBSeq_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1) =
      let w := inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁
      let δ := inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁
      resolvent S (δ n) (σ n • U (w n) + (1 - σ n) • (w n + ϑBar • (w n - w (n - 1))) -
        δ n • T (w n) - (δ (n - 1) * (1 - σ n * (1 - 2 * κBar))) • (T (w n) - T (w (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    inertialViscosityFRBSeq_add_two S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ m
/-- Initial step size $\delta_0$ of `inertialViscosityFRBStep`. -/
@[simp, grind =] theorem inertialViscosityFRBStep_zero :
    inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ 0 = δ₀ := by rfl
/-- Second initial step size $\delta_1$ of `inertialViscosityFRBStep`. -/
@[simp, grind =] theorem inertialViscosityFRBStep_one :
    inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ 1 = δ₁ := by rfl
/-- Two-step recurrence equation for `inertialViscosityFRBStep` at index $m + 2$. -/
@[simp, grind =] theorem inertialViscosityFRBStep_add_two (m : ℕ) :
    inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2) =
      adaptiveFRBStepUpdate T rBar
        (inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1))
        (inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 2))
        (inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (m + 1))
        (c (m + 1)) := by rfl
/-- One-step recurrence for `inertialViscosityFRBStep` for every $n \ge 1$. -/
theorem inertialViscosityFRBStep_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar
        (inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n)
        (inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (n + 1))
        (inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n) (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
/-- Specializing `varInertialViscosityFRBState` to $\vartheta \equiv \bar{\vartheta}$. -/
@[simp] theorem varInertialViscosityFRBState_const :
    varInertialViscosityFRBState S T U (fun _ ↦ ϑBar) κBar rBar δ₀ δ₁ σ c w₀ w₁ =
      inertialViscosityFRBState S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ := by
  ext n : 1; induction n with
  | zero => simp only [varInertialViscosityFRBState_zero, inertialViscosityFRBState_zero]
  | succ _ ih => simp only [varInertialViscosityFRBState_succ, inertialViscosityFRBState_succ, ih]
/-- Specializing `varInertialViscosityFRBSeq` to $\vartheta \equiv \bar{\vartheta}$. -/
@[simp] theorem varInertialViscosityFRBSeq_const :
    varInertialViscosityFRBSeq S T U (fun _ ↦ ϑBar) κBar rBar δ₀ δ₁ σ c w₀ w₁ =
      inertialViscosityFRBSeq S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ := by
  ext n; simp only [varInertialViscosityFRBSeq_def, inertialViscosityFRBSeq_def,
    varInertialViscosityFRBState_const]
/-- Specializing `varInertialViscosityFRBStep` to $\vartheta \equiv \bar{\vartheta}$. -/
@[simp] theorem varInertialViscosityFRBStep_const :
    varInertialViscosityFRBStep S T U (fun _ ↦ ϑBar) κBar rBar δ₀ δ₁ σ c w₀ w₁ =
      inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ := by
  ext n; simp only [varInertialViscosityFRBStep_def, inertialViscosityFRBStep_def,
    varInertialViscosityFRBState_const]

end InertialViscosityLemmas

section StepSizes

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (S : H → Set H) {T : H → H} (U : H → H)

/-- Strict positivity $\delta_n > 0$ for all $n \in \mathbb{N}$ of `varInertialViscosityFRBStep`. -/
theorem varInertialViscosityFRBStep_pos (ϑ : ℕ → ℝ) (κBar : ℝ) {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0}
    (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (w₀ w₁ : H) (n : ℕ) :
    0 < varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n := by
  exact adaptiveFRBStep_pos (varInertialViscosityFRBStep_zero S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁)
    (varInertialViscosityFRBStep_one S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁)
    (fun _ hk ↦ varInertialViscosityFRBStep_succ_of_one_le S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ hk)
    hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg n
/-- Convergence of `varInertialViscosityFRBStep` to a positive limit $\bar{\delta}$. -/
theorem exists_tendsto_varInertialViscosityFRBStep (ϑ : ℕ → ℝ) (κBar : ℝ) {rBar : ℝ} (δ₀ : ℝ)
    {δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (hc_sum : Summable (fun k ↦ c (k + 1))) (w₀ w₁ : H) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto (varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁) atTop (𝓝 δBar) := by
  exact exists_tendsto_adaptiveFRBStep
    (varInertialViscosityFRBStep_one S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁)
    (fun _ hk ↦ varInertialViscosityFRBStep_succ_of_one_le S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ hk)
    hδ₁ hrBar hL hT_lip hc_nonneg hc_sum
/-- Ratio convergence $\delta_{n-1} / \delta_n \to 1$ for `varInertialViscosityFRBStep`. -/
theorem tendsto_div_varInertialViscosityFRBStep_one (ϑ : ℕ → ℝ) (κBar : ℝ) {rBar : ℝ} (δ₀ : ℝ)
    {δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (hc_sum : Summable (fun k ↦ c (k + 1))) (w₀ w₁ : H) :
    Tendsto (fun n ↦ varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ (n - 1) /
      varInertialViscosityFRBStep S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ n) atTop (𝓝 1) := by
  exact tendsto_div_adaptiveFRBStep_one
    (varInertialViscosityFRBStep_one S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁)
    (fun _ hk ↦ varInertialViscosityFRBStep_succ_of_one_le S T U ϑ κBar rBar δ₀ δ₁ σ c w₀ w₁ hk)
    hδ₁ hrBar hL hT_lip hc_nonneg hc_sum
/-- Strict positivity $\delta_n > 0$ for all $n \in \mathbb{N}$ of `viscosityFRBStep`. -/
theorem viscosityFRBStep_pos (κBar : ℝ) {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ}
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (w₀ w₁ : H) (n : ℕ) :
    0 < viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n := by
  rw [← varInertialViscosityFRBStep_zero_inert]
  exact varInertialViscosityFRBStep_pos S U _ κBar σ hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg w₀ w₁ n
/-- Convergence of `viscosityFRBStep` to a positive limit $\bar{\delta}$. -/
theorem exists_tendsto_viscosityFRBStep (κBar : ℝ) {rBar : ℝ} (δ₀ : ℝ) {δ₁ : ℝ} {L : ℝ≥0}
    (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (hc_sum : Summable (fun k ↦ c (k + 1))) (w₀ w₁ : H) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto (viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁) atTop (𝓝 δBar) := by
  rw [← varInertialViscosityFRBStep_zero_inert]
  exact exists_tendsto_varInertialViscosityFRBStep S U _ κBar δ₀ σ hδ₁ hrBar hL hT_lip hc_nonneg
    hc_sum w₀ w₁
/-- Ratio convergence $\delta_{n-1} / \delta_n \to 1$ for `viscosityFRBStep`. -/
theorem tendsto_div_viscosityFRBStep_one (κBar : ℝ) {rBar : ℝ} (δ₀ : ℝ) {δ₁ : ℝ} {L : ℝ≥0}
    (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (hc_sum : Summable (fun k ↦ c (k + 1))) (w₀ w₁ : H) :
    Tendsto (fun n ↦ viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ (n - 1) /
      viscosityFRBStep S T U κBar rBar δ₀ δ₁ σ c w₀ w₁ n) atTop (𝓝 1) := by
  simp only [← varInertialViscosityFRBStep_zero_inert]
  exact tendsto_div_varInertialViscosityFRBStep_one S U _ κBar δ₀ σ hδ₁ hrBar hL hT_lip hc_nonneg
    hc_sum w₀ w₁
/-- Strict positivity $\delta_n > 0$ for all $n \in \mathbb{N}$ of `inertialViscosityFRBStep`. -/
theorem inertialViscosityFRBStep_pos (ϑBar κBar : ℝ) {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0} (σ : ℕ → ℝ)
    {c : ℕ → ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (w₀ w₁ : H) (n : ℕ) :
    0 < inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n := by
  rw [← varInertialViscosityFRBStep_const]
  exact varInertialViscosityFRBStep_pos S U _ κBar σ hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg w₀ w₁ n
/-- Convergence of `inertialViscosityFRBStep` to a positive limit $\bar{\delta}$. -/
theorem exists_tendsto_inertialViscosityFRBStep (ϑBar κBar : ℝ) {rBar : ℝ} (δ₀ : ℝ) {δ₁ : ℝ}
    {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (hc_sum : Summable (fun k ↦ c (k + 1))) (w₀ w₁ : H) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto (inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁) atTop (𝓝 δBar) := by
  rw [← varInertialViscosityFRBStep_const]
  exact exists_tendsto_varInertialViscosityFRBStep S U _ κBar δ₀ σ hδ₁ hrBar hL hT_lip hc_nonneg
    hc_sum w₀ w₁
/-- Ratio convergence $\delta_{n-1} / \delta_n \to 1$ for `inertialViscosityFRBStep`. -/
theorem tendsto_div_inertialViscosityFRBStep_one (ϑBar κBar : ℝ) {rBar : ℝ} (δ₀ : ℝ) {δ₁ : ℝ}
    {L : ℝ≥0} (σ : ℕ → ℝ) {c : ℕ → ℝ} (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (hc_sum : Summable (fun k ↦ c (k + 1))) (w₀ w₁ : H) :
    Tendsto (fun n ↦ inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ (n - 1) /
      inertialViscosityFRBStep S T U ϑBar κBar rBar δ₀ δ₁ σ c w₀ w₁ n) atTop (𝓝 1) := by
  simp only [← varInertialViscosityFRBStep_const]
  exact tendsto_div_varInertialViscosityFRBStep_one S U _ κBar δ₀ σ hδ₁ hrBar hL hT_lip hc_nonneg
    hc_sum w₀ w₁

end StepSizes

/-! ### Viscosity Contraction-Extrapolation Bounds and Unified Lyapunov Dissipation -/

section ContractionExtrapolation

private lemma norm_sub_sq_le_two_mul_add {H : Type*} [NormedAddCommGroup H] (x y z : H) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have htri : ‖x - z‖ ≤ ‖y - x‖ + ‖y - z‖ := by
    rw [norm_sub_rev y x]; simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖y - x‖ - ‖y - z‖)]

/-- Boundedness-form contraction upper bound for $\|U w_{\mathrm{curr}} - \widehat{w}\|^2 -
\|w_{\mathrm{next}} - U w_{\mathrm{curr}}\|^2$. -/
theorem norm_apply_sub_sq_sub_norm_sub_apply_sq_le_norm {H : Type*} [NormedAddCommGroup H]
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U) (wCurr wNext wHat : H) :
    ‖U wCurr - wHat‖ ^ 2 - ‖wNext - U wCurr‖ ^ 2 ≤
      2 * (κBar : ℝ) ^ 2 * ‖wCurr - wHat‖ ^ 2 + 2 * ‖U wHat - wHat‖ ^ 2 := by
  have h2 := norm_sub_sq_le_two_mul_add (U wCurr) (U wHat) wHat
  rw [norm_sub_rev (U wHat) (U wCurr)] at h2
  have hlip : ‖U wCurr - U wHat‖ ≤ (κBar : ℝ) * ‖wCurr - wHat‖ := by
    simpa only [dist_eq_norm] using hU.2.dist_le_mul wCurr wHat
  have hlip_sq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [mul_pow] at hlip_sq; nlinarith [sq_nonneg ‖wNext - U wCurr‖]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact polarization decomposition for $\|U w_{\mathrm{curr}} - \widehat{w}\|^2 -
\|w_{\mathrm{next}} - U w_{\mathrm{curr}}\|^2$. -/
theorem norm_apply_sub_sq_sub_norm_sub_apply_sq (U : H → H) (wCurr wNext wHat : H) :
    ‖U wCurr - wHat‖ ^ 2 - ‖wNext - U wCurr‖ ^ 2 = -‖wNext - wHat‖ ^ 2 +
      2 * ⟪U wCurr - U wHat, wNext - wHat⟫_ℝ + 2 * ⟪U wHat - wHat, wNext - wHat⟫_ℝ := by
  have hinner : ⟪wNext - wHat, U wCurr - wHat⟫_ℝ =
      ⟪U wCurr - U wHat, wNext - wHat⟫_ℝ + ⟪U wHat - wHat, wNext - wHat⟫_ℝ := by
    rw [real_inner_comm, show U wCurr - wHat = (U wCurr - U wHat) + (U wHat - wHat) by abel,
      inner_add_left]
  rw [show wNext - U wCurr = (wNext - wHat) - (U wCurr - wHat) by abel,
    norm_sub_sq_real (wNext - wHat) (U wCurr - wHat), hinner]; ring

/-- Polarization-contraction upper bound for a $\bar{\kappa}$-contraction $U : H \to H$. -/
theorem norm_apply_sub_sq_sub_norm_sub_apply_sq_le_inner {U : H → H} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) (wCurr wNext wHat : H) :
    ‖U wCurr - wHat‖ ^ 2 - ‖wNext - U wCurr‖ ^ 2 ≤
      (κBar : ℝ) ^ 2 * ‖wCurr - wHat‖ ^ 2 + 2 * ⟪U wHat - wHat, wNext - wHat⟫_ℝ := by
  rw [norm_apply_sub_sq_sub_norm_sub_apply_sq]
  have hlip : ‖U wCurr - U wHat‖ ≤ (κBar : ℝ) * ‖wCurr - wHat‖ := by
    simpa only [dist_eq_norm] using hU.2.dist_le_mul wCurr wHat
  have hprod := mul_le_mul_of_nonneg_right hlip (norm_nonneg (wNext - wHat))
  nlinarith [real_inner_le_norm (U wCurr - U wHat) (wNext - wHat),
    sq_nonneg ((κBar : ℝ) * ‖wCurr - wHat‖ - ‖wNext - wHat‖)]

/-- Viscosity-inertial Lyapunov functional $\hat{t}_n$ centered at $\widehat{w} \in H$. -/
noncomputable def viscosityLyapunov (T : H → H) (ϑ δ : ℕ → ℝ) (w : ℕ → H) (wHat : H) (n : ℕ) : ℝ :=
  ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
    2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ + (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2
/-- Unapplied definitional unfolding of `viscosityLyapunov`. -/
theorem viscosityLyapunov_def (T : H → H) (ϑ δ : ℕ → ℝ) (w : ℕ → H) (wHat : H) :
    viscosityLyapunov T ϑ δ w wHat = fun n ↦ ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
      2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
      (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2 := by rfl
/-- Pointwise evaluation of `viscosityLyapunov`. -/
@[simp, grind =] theorem viscosityLyapunov_apply (T : H → H) (ϑ δ : ℕ → ℝ) (w : ℕ → H)
    (wHat : H) (n : ℕ) :
    viscosityLyapunov T ϑ δ w wHat n = ‖w n - wHat‖ ^ 2 - ϑ n * ‖w (n - 1) - wHat‖ ^ 2 +
      2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
      (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2 := by rfl

/-- Coercivity lower bound on `viscosityLyapunov` under adaptive step-size control. -/
theorem viscosityLyapunov_lower_bound {T : H → H} {ϑ δ : ℕ → ℝ} {ϑBar rBar : ℝ}
    {w : ℕ → H} (wHat : H) {n : ℕ} (hδPrev_nn : 0 ≤ δ (n - 1)) (hδCurr_pos : 0 < δ n)
    (hϑ_nn : 0 ≤ ϑ n) (hϑ_le : ϑ n ≤ ϑBar) (hr_nn : 0 ≤ rBar)
    (hstep_lip : δ n * ‖T (w n) - T (w (n - 1))‖ ≤ rBar * ‖w n - w (n - 1)‖) :
    (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑBar) *
        (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤ viscosityLyapunov T ϑ δ w wHat n := by
  have hin : -⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      ‖T (w n) - T (w (n - 1))‖ * ‖w n - wHat‖ := by
    rw [← inner_neg_right, neg_sub]; exact real_inner_le_norm _ _
  have h2cs : 2 * δ n * (-⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ) ≤
      rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2) := by
    have h2 : 2 * (δ n * ‖T (w n) - T (w (n - 1))‖) * ‖w n - wHat‖ ≤
        2 * (rBar * ‖w n - w (n - 1)‖) * ‖w n - wHat‖ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * δ n),
      sq_nonneg (‖w n - w (n - 1)‖ - ‖w n - wHat‖)]
  have hmult := mul_le_mul_of_nonneg_left h2cs (div_nonneg hδPrev_nn hδCurr_pos.le)
  have hlhs : (δ (n - 1) / δ n) * (2 * δ n * (-⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ)) =
      -2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ := by field_simp [hδCurr_pos.ne']
  rw [hlhs] at hmult
  have hprev_sq : ϑ n * ‖w (n - 1) - wHat‖ ^ 2 ≤
      2 * ϑBar * ‖w n - w (n - 1)‖ ^ 2 + 2 * ϑBar * ‖w n - wHat‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_add (w (n - 1)) (w n) wHat) hϑ_nn,
      mul_le_mul_of_nonneg_right hϑ_le
        (by positivity : 0 ≤ 2 * ‖w n - w (n - 1)‖ ^ 2 + 2 * ‖w n - wHat‖ ^ 2)]
  rw [viscosityLyapunov_apply]; linarith [sq_nonneg ‖w n - wHat‖]

end ContractionExtrapolation

section Dissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma viscosityLyapunov_succ_le_of_bound {S : H → Set H} {T U : H → H}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) {ϑ : ℕ → ℝ} {κBar : ℝ≥0}
    {rBar δ₀ δ₁ : ℝ} {σ c : ℕ → ℝ} (hκ : (κBar : ℝ) < 1 / 2) (hr_nn : 0 ≤ rBar)
    (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1) (hϑ_nonneg : ∀ n ≥ 1, 0 ≤ ϑ n)
    (hϑ_mono : ∀ n ≥ 1, ϑ n ≤ ϑ (n + 1)) (hϑ_quarter : ∀ n ≥ 1, ϑ n ≤ 1 / 4)
    (w₀ w₁ : H) {wHat : H} (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T)))
    (hδ_pos : ∀ n, 0 < varInertialViscosityFRBStep S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁ n)
    {n : ℕ} (hn : 2 ≤ n) {E : ℝ} :
    let w := varInertialViscosityFRBSeq S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁
    let δ := varInertialViscosityFRBStep S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁
    let σTilde := σ n * (1 - 2 * (κBar : ℝ))
    ‖U (w n) - wHat‖ ^ 2 - ‖w (n + 1) - U (w n)‖ ^ 2 ≤
        2 * (κBar : ℝ) ^ 2 * ‖w n - wHat‖ ^ 2 + E →
      viscosityLyapunov T ϑ δ w wHat (n + 1) +
          ((1 - σ n) * (1 - ϑ n) - (δ (n - 1) / δ n) * rBar * (1 - σTilde) - 1 / 2) *
            ‖w (n + 1) - w n‖ ^ 2 +
          (1 - σTilde) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) * ‖w n - w (n - 1)‖ ^ 2 ≤
        (1 - σTilde) * viscosityLyapunov T ϑ δ w wHat n + σTilde * (E / (1 - 2 * (κBar : ℝ))) := by
  intro w δ σTilde hU_bound
  have hn1 : 1 ≤ n := (by omega); have h12κ_pos : 0 < 1 - 2 * (κBar : ℝ) := by linarith
  have hκ_nn : 0 ≤ (κBar : ℝ) := NNReal.coe_nonneg κBar
  have hσ_nn : 0 ≤ σ n := (hσ_pos n hn1).le; have hϑ_nn : 0 ≤ ϑ n := hϑ_nonneg n hn1
  have h1σ_nn : 0 ≤ 1 - σ n := sub_nonneg.mpr (hσ_lt n hn1).le
  have hτ_nn : 0 ≤ 1 - σTilde := by dsimp only [σTilde]; nlinarith [hσ_lt n hn1]
  have hstep_lip := adaptiveFRBStep_mul_norm_sub_pred_le hr_nn (fun _ hk ↦
    varInertialViscosityFRBStep_succ_of_one_le S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁ hk) hn
  let b : H := w n + ϑ n • (w n - w (n - 1))
  have hrec_w : w (n + 1) = resolvent S (δ n) ((σ n • U (w n) + (1 - σ n) • b) - δ n • T (w n) -
      (δ (n - 1) * (1 - σTilde)) • (T (w n) - T (w (n - 1)))) :=
    varInertialViscosityFRBSeq_succ_of_one_le S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁ hn1
  have hstep := frb_one_step_norm_sq_le hS hT_mono (hδ_pos (n - 1)).le (hδ_pos n) hτ_nn hr_nn
    hwHat hrec_w hstep_lip
  let A := ‖w n - wHat‖ ^ 2; let A0 := ‖w (n - 1) - wHat‖ ^ 2; let D := ‖w n - w (n - 1)‖ ^ 2
  let D1 := ‖w (n + 1) - w n‖ ^ 2; let I := ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ
  have hcombo_exp : ‖(σ n • U (w n) + (1 - σ n) • b) - wHat‖ ^ 2 -
        ‖w (n + 1) - (σ n • U (w n) + (1 - σ n) • b)‖ ^ 2 =
      (1 - σ n) * (1 + ϑ n) * A - (1 - σ n) * ϑ n * A0 + (1 - σ n) * (ϑ n * (1 + ϑ n)) * D -
        (1 - σ n) * ‖w (n + 1) - b‖ ^ 2 +
        σ n * (‖U (w n) - wHat‖ ^ 2 - ‖w (n + 1) - U (w n)‖ ^ 2) := by
    dsimp only [A, A0, D]
    rw [norm_combo_sub_sq_sub_norm_combo_sub_sq, norm_inertial_sub_sq (ϑ n) (w n) (w (n - 1)) wHat]
    ring
  have hinert_ge : (1 - σ n) * (1 - ϑ n) * D1 + (1 - σ n) * (ϑ n ^ 2 - ϑ n) * D ≤
      (1 - σ n) * ‖w (n + 1) - b‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (norm_sub_inertial_sq_ge hϑ_nn (w (n + 1)) (w n) (w (n - 1))) h1σ_nn
    dsimp only [b, D, D1] at hm ⊢; linarith
  have hprev_split : -(1 - σ n) * ϑ n * A0 ≤ -(1 - σTilde) * ϑ n * A0 +
      4 * σ n * (κBar : ℝ) * ϑ n * A + 4 * σ n * (κBar : ℝ) * ϑ n * D := by
    have hm := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_add (w (n - 1)) (w n) wHat)
      (by positivity : 0 ≤ 2 * σ n * (κBar : ℝ) * ϑ n)
    dsimp only [σTilde, A, A0, D] at hm ⊢; linarith
  have hcurr_coef : (1 - σ n) * (1 + ϑ n) + 2 * σ n * (κBar : ℝ) ^ 2 +
      4 * σ n * (κBar : ℝ) * ϑ n - ϑ (n + 1) ≤ 1 - σTilde := by
    have halg : 2 * (κBar : ℝ) ^ 2 - 2 * (κBar : ℝ) - ϑ n + 4 * (κBar : ℝ) * ϑ n ≤ 0 := by
      nlinarith [show (κBar : ℝ) - 1 + 2 * ϑ n ≤ 0 by linarith [hϑ_quarter n hn1]]
    dsimp only [σTilde]; linarith [mul_nonpos_of_nonneg_of_nonpos hσ_nn halg, hϑ_mono n hn1]
  have hcurr_sq : (1 - σ n) * (1 + ϑ n) * A + 2 * σ n * (κBar : ℝ) ^ 2 * A +
      4 * σ n * (κBar : ℝ) * ϑ n * A ≤ (1 - σTilde) * A + ϑ (n + 1) * A := by
    have hm := mul_le_mul_of_nonneg_right hcurr_coef (by dsimp only [A]; positivity : 0 ≤ A)
    linarith [show ((1 - σ n) * (1 + ϑ n) + 2 * σ n * (κBar : ℝ) ^ 2 +
        4 * σ n * (κBar : ℝ) * ϑ n - ϑ (n + 1)) * A =
      (1 - σ n) * (1 + ϑ n) * A + 2 * σ n * (κBar : ℝ) ^ 2 * A +
        4 * σ n * (κBar : ℝ) * ϑ n * A - ϑ (n + 1) * A by ring]
  have hσU : σ n * (‖U (w n) - wHat‖ ^ 2 - ‖w (n + 1) - U (w n)‖ ^ 2) ≤
      2 * σ n * (κBar : ℝ) ^ 2 * A + σTilde * (E / (1 - 2 * (κBar : ℝ))) := by
    have hm := mul_le_mul_of_nonneg_left hU_bound hσ_nn
    have hE : σ n * E = σTilde * (E / (1 - 2 * (κBar : ℝ))) := by
      dsimp only [σTilde]; field_simp [h12κ_pos.ne']
    dsimp only [w, A] at hm ⊢; linarith
  have hrearr : (1 - σTilde) * A + ϑ (n + 1) * A - (1 - σTilde) * ϑ n * A0 +
        2 * δ (n - 1) * (1 - σTilde) * I + (1 - σ n) * (ϑ n * (1 + ϑ n)) * D +
        4 * σ n * (κBar : ℝ) * ϑ n * D - (1 - σ n) * (ϑ n ^ 2 - ϑ n) * D +
        (δ (n - 1) / δ n) * rBar * (1 - σTilde) * (D + D1) - (1 - σ n) * (1 - ϑ n) * D1 =
      (1 - σTilde) * (A - ϑ n * A0 + 2 * δ (n - 1) * I + (1 / 2 : ℝ) * D) +
        ϑ (n + 1) * A - (1 / 2 : ℝ) * D1 -
        ((1 - σ n) * (1 - ϑ n) - (δ (n - 1) / δ n) * rBar * (1 - σTilde) - 1 / 2) * D1 -
        (1 - σTilde) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) * D := by
    dsimp only [σTilde]; ring
  rw [viscosityLyapunov_apply, viscosityLyapunov_apply, Nat.add_sub_cancel]
  change _ ≤ _ at hstep
  dsimp only [A, A0, D, D1, I] at hcombo_exp hinert_ge hprev_split hcurr_sq hσU hrearr; linarith

/-- Unified eventual coercivity and dissipation inequalities for variable-inertial viscosity FRB
splitting with $\bar{\kappa} \in [0, 1/2)$. -/
theorem eventually_viscosity_dissipation {S : H → Set H} {T U : H → H} {L κBar : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hU : ContractingWith κBar U) (hκ : (κBar : ℝ) < 1 / 2)
    {ϑ : ℕ → ℝ} {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : ∀ n ≥ 1, 0 ≤ ϑ n) (hϑ_mono : ∀ n ≥ 1, ϑ n ≤ ϑ (n + 1))
    (hϑ_le : ∀ n ≥ 1, ϑ n ≤ ϑBar) (hϑBar : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (w₀ w₁ : H) {wHat : H} (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T))) :
    let w := varInertialViscosityFRBSeq S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁
    let δ := varInertialViscosityFRBStep S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁
    let tHat := viscosityLyapunov T ϑ δ w wHat
    let σTilde := fun n ↦ σ n * (1 - 2 * (κBar : ℝ))
    ∃ γBar > 0, ∀ᶠ n in atTop,
      γBar * (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤ tHat n ∧
      tHat (n + 1) + γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        (1 - σTilde n) * tHat n + σTilde n * (2 * ‖U wHat - wHat‖ ^ 2 / (1 - 2 * (κBar : ℝ))) ∧
      tHat (n + 1) + γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        (1 - σTilde n) * tHat n +
          σTilde n * (2 * ⟪U wHat - wHat, w (n + 1) - wHat⟫_ℝ / (1 - 2 * (κBar : ℝ))) := by
  intro w δ tHat σTilde
  have hr_pos : 0 < rBar := hβ.1.trans hr.1
  have hϑBar_nn : 0 ≤ ϑBar := (hϑ_nonneg 1 le_rfl).trans (hϑ_le 1 le_rfl)
  obtain ⟨hϑ_lt_β, hϑ_lt_r⟩ := lt_min_iff.mp hϑBar
  have hϑ_quarter : ∀ n ≥ 1, ϑ n ≤ 1 / 4 := fun n hn ↦ by linarith [hϑ_le n hn, hβ.2]
  have hδ_pos :=
    varInertialViscosityFRBStep_pos S U ϑ (κBar : ℝ) σ hδ₀ hδ₁ hr_pos hL hT_lip hc_nonneg w₀ w₁
  have hr_lim : Tendsto (fun n ↦ (δ (n - 1) / δ n) * rBar) atTop (𝓝 rBar) := by
    simpa only [one_mul] using (tendsto_div_varInertialViscosityFRBStep_one S U ϑ (κBar : ℝ) δ₀ σ
      hδ₁ hr_pos hL hT_lip hc_nonneg hc_sum w₀ w₁).mul_const rBar
  have hσTilde_zero : Tendsto σTilde atTop (𝓝 0) := by
    simpa only [σTilde, zero_mul] using hσ_zero.mul_const (1 - 2 * (κBar : ℝ))
  let c₁ := (βBar - 2 * ϑBar) / 2; let c₂ := (1 / 2 - rBar - 2 * ϑBar) / 2
  let γBar := min c₁ (c₂ / 2)
  have hγ_pos : 0 < γBar := lt_min (by dsimp only [c₁]; linarith) (by dsimp only [c₂]; linarith)
  have hd_lim : Tendsto
      (fun n ↦ (1 - σ n) * (1 - ϑBar) - (δ (n - 1) / δ n) * rBar * (1 - σTilde n) - 1 / 2)
      atTop (𝓝 (1 / 2 - rBar - ϑBar)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ_zero).mul_const (1 - ϑBar)
    have h2 := hr_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσTilde_zero)
    convert (h1.sub h2).sub (tendsto_const_nhds (x := (1 / 2 : ℝ))) using 2; ring
  refine ⟨γBar, hγ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_order.mp hr_lim).2 (1 / 2 - βBar) (by linarith [hr.2]),
    (tendsto_order.mp hr_lim).2 (rBar + c₂) (by dsimp only [c₂]; linarith),
    (tendsto_order.mp hσTilde_zero).2 (1 / 2) one_half_pos,
    (tendsto_order.mp hd_lim).1 c₂ (by dsimp only [c₂]; linarith)] with
    n hn hr_β hr_c₂ hσ_half hd_c₂
  have hn1 : 1 ≤ n := by omega
  have hstep_lip := adaptiveFRBStep_mul_norm_sub_pred_le hr_pos.le (fun _ hk ↦
    varInertialViscosityFRBStep_succ_of_one_le S T U ϑ (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁ hk) hn
  have hlb_raw := viscosityLyapunov_lower_bound wHat (hδ_pos (n - 1)).le (hδ_pos n)
    (hϑ_nonneg n hn1) (hϑ_le n hn1) hr_pos.le hstep_lip
  have hγ_le_coerc : γBar ≤ 1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑBar := by
    have hγ_c₂ : γBar ≤ c₂ / 2 := min_le_right _ _; dsimp only [c₂] at hr_c₂ hγ_c₂; linarith
  have hcoerc : γBar * (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤ tHat n :=
    (mul_le_mul_of_nonneg_right hγ_le_coerc (by positivity)).trans hlb_raw
  have h1σ_pos : 0 < 1 - σ n := sub_pos.mpr (hσ_lt n hn1); have hϑn_le : ϑ n ≤ ϑBar := hϑ_le n hn1
  have hcoef_next : γBar ≤
      (1 - σ n) * (1 - ϑ n) - (δ (n - 1) / δ n) * rBar * (1 - σTilde n) - 1 / 2 := by
    have hmono_ϑ := mul_le_mul_of_nonneg_left (sub_le_sub_left hϑn_le 1) h1σ_pos.le
    linarith [(min_le_right c₁ (c₂ / 2)).trans (by dsimp only [c₂]; linarith : c₂ / 2 ≤ c₂)]
  have hcoef_curr : γBar ≤ (1 - σTilde n) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) := by
    have h2 : (1 / 2 : ℝ) * (βBar - 2 * ϑBar) ≤
        (1 - σTilde n) * (1 / 2 - (δ (n - 1) / δ n) * rBar - 2 * ϑ n) := by nlinarith
    have hγ_c₁ : γBar ≤ c₁ := min_le_left _ _; dsimp only [c₁] at hγ_c₁; linarith
  have hd1 := mul_le_mul_of_nonneg_right hcoef_next (sq_nonneg ‖w (n + 1) - w n‖)
  have hd2 := mul_le_mul_of_nonneg_right hcoef_curr (sq_nonneg ‖w n - w (n - 1)‖)
  have hsucc_bdd := viscosityLyapunov_succ_le_of_bound hS hT_mono hκ hr_pos.le hσ_pos hσ_lt
    hϑ_nonneg hϑ_mono hϑ_quarter w₀ w₁ hwHat hδ_pos hn
    (norm_apply_sub_sq_sub_norm_sub_apply_sq_le_norm hU (w n) (w (n + 1)) wHat)
  have hU_inner : ‖U (w n) - wHat‖ ^ 2 - ‖w (n + 1) - U (w n)‖ ^ 2 ≤
      2 * (κBar : ℝ) ^ 2 * ‖w n - wHat‖ ^ 2 + 2 * ⟪U wHat - wHat, w (n + 1) - wHat⟫_ℝ := by
    linarith [norm_apply_sub_sq_sub_norm_sub_apply_sq_le_inner hU (w n) (w (n + 1)) wHat,
      mul_nonneg (sq_nonneg (κBar : ℝ)) (sq_nonneg ‖w n - wHat‖)]
  have hsucc_conv := viscosityLyapunov_succ_le_of_bound hS hT_mono hκ hr_pos.le hσ_pos hσ_lt
    hϑ_nonneg hϑ_mono hϑ_quarter w₀ w₁ hwHat hδ_pos hn hU_inner
  exact ⟨hcoerc, by dsimp only [w, δ, tHat, σTilde] at hsucc_bdd ⊢; linarith,
    by dsimp only [w, δ, tHat, σTilde] at hsucc_conv ⊢; linarith⟩

end Dissipation

end Papers.arxiv_2208_06871
