module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Beier Chen and Hui Zhang,
"On proximal gradient mapping and its minimization in norm via potential function-based
acceleration", arXiv:2212.07149 (v1), https://arxiv.org/abs/2212.07149v1.
Original paper copyright (c) 2022 Beier Chen and Hui Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2212_07149.ProximalMapping

/-!
# Accelerated Norm Minimization of the Proximal Gradient Mapping

This module formalizes accelerated norm minimization of the proximal-gradient mapping from
Section 4.2 of Beier Chen and Hui Zhang, *On proximal gradient mapping and its minimization in
norm via potential function-based acceleration* (`arXiv:2212.07149v1`), together with an explicit
counterexample and sharp repair for the initial-step parameter regime $b_0 > 1$, and a joint
intended-domain benchmark on $\mathbb{R}^2$ verifying simultaneous inhabitation of the hypotheses
across the entire paper.

Working on a real Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H]
[CompleteSpace H]`), it develops:

1. **Accelerated proximal-gradient scheme `(APG)` and Lyapunov potential**: the coupled sequences
   $\{(x^k, v^k)\}_{k \ge 0}$ (`Papers.arxiv_2212_07149.apgState`,
   `Papers.arxiv_2212_07149.apgX`, `Papers.arxiv_2212_07149.apgV`)
   and proximal-gradient step sequence $y^k := x^k - \frac{1}{L}\mathcal{G}(x^k, \frac{1}{L})$
   (`Papers.arxiv_2212_07149.apgY`), effective-domain membership $y^k \in \mathrm{dom}(g)$ for
   all $k \ge 0$ from arbitrary $x^0 \in H$, the potential function
   $\mathcal{C}_k := \sum_{i=0}^k a_i \|\mathcal{G}(x^i, \frac{1}{L})\|^2 + B_k (\varphi(y^k) -
   \bar{\varphi})$ (`Papers.arxiv_2212_07149.apgPotential`), and the initial constant
   $\tilde{\mathcal{C}} := a_0 \|\mathcal{G}(x^0, \frac{1}{L})\|^2 + b_0 (\varphi(y^0) -
   \bar{\varphi}) + \frac{L}{2}\|x^* - v^0\|^2$ (`Papers.arxiv_2212_07149.apgInitConst`).
2. **One-step potential difference bound**: for $k \ge 1$ under $a_k \le \frac{B_k - b_k^2}{2L}$,
   $\mathcal{C}_k - \mathcal{C}_{k-1} \le \frac{L}{2}(\|x^* - v^k\|^2 - \|x^* - v^{k+1}\|^2)$
   (`Papers.arxiv_2212_07149.apgPotential_sub_le`).
3. **Accelerated suboptimality and gradient-mapping norm rates**:
   - Unconditional $v^1$-anchored telescoping bounds valid for arbitrary $b_0$
     (`Papers.arxiv_2212_07149.apgPotential_le_zero_add_norm_v1_sq`,
     `Papers.arxiv_2212_07149.apg_suboptimality_le_v1_div`,
     `Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_v1`).
   - Repaired $\tilde{\mathcal{C}}$ bounds for general parameter sequences satisfying $b_0 \le 1$
     (`Papers.arxiv_2212_07149.apgPotential_zero_add_norm_v1_sq_le_initConst`,
     `Papers.arxiv_2212_07149.apgPotential_le_initConst`,
     `Papers.arxiv_2212_07149.apg_suboptimality_le_initConst_div`,
     `Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_initConst`).
   - Concrete $O(1/k^2)$ objective suboptimality and $O(1/k^3)$ squared gradient-mapping norm
     bounds under $b_k = \frac{k+1}{4}$, $B_k = \frac{(k+1)(k+2)}{8}$, and
     $a_k = \frac{(k+1)^2}{32L}$ (`Papers.arxiv_2212_07149.apg_concrete_suboptimality_le`,
     `Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le`, and the tighter
     $(2k+3)$-denominator bound
     `Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le_two_mul_add_three`).
4. **Counterexample for large $b_0 > 1$**: on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), an
   explicit smooth strongly convex quadratic instance with $b_0 = B_0 = 100$ satisfying every
   hypothesis of the potential-difference lemma while violating both general $\tilde{\mathcal{C}}$
   bounds at $k = 1$ (`Papers.arxiv_2212_07149.exists_apg_large_b0_counterexample`).
5. **Joint intended-domain benchmark**: a constrained non-isotropic strongly convex quadratic
   minimization problem over the nonpositive orthant in `EuclideanSpace ℝ (Fin 2)` with active
   boundary subgradient constraint at the unique minimizer $x^* = 0$
   (`Papers.arxiv_2212_07149.orthantQuadObj`, `Papers.arxiv_2212_07149.orthantQuadGrad`,
   `Papers.arxiv_2212_07149.nonposOrthantFin2`,
   `Papers.arxiv_2212_07149.orthantQuad_joint_nonvacuity`).

## Main declarations

* `Papers.arxiv_2212_07149.apgState`, `Papers.arxiv_2212_07149.apgX`,
  `Papers.arxiv_2212_07149.apgV`, `Papers.arxiv_2212_07149.apgY`,
  `Papers.arxiv_2212_07149.apgPotential`, `Papers.arxiv_2212_07149.apgInitConst`:
  the `(APG)` iterate sequences, potential function $\mathcal{C}_k$, and initial constant
  $\tilde{\mathcal{C}}$.
* `Papers.arxiv_2212_07149.apgY_eq_proxGradStep`,
  `Papers.arxiv_2212_07149.apg_apply_apgY_ne_top`,
  `Papers.arxiv_2212_07149.apg_smul_apgX_sub_eq_zero`:
  proximal-gradient step representation, universal effective-domain membership of $y^k$, and the
  three-sequence linear coupling identity $B_k x^k - B_{k-1} y^{k-1} - b_k v^k = 0$.
* `Papers.arxiv_2212_07149.apgPotential_sub_le`: one-step potential difference inequality.
* `Papers.arxiv_2212_07149.apgPotential_le_zero_add_norm_v1_sq`,
  `Papers.arxiv_2212_07149.apg_suboptimality_le_v1_div`,
  `Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_v1`:
  unconditional $v^1$-anchored telescoping convergence bounds.
* `Papers.arxiv_2212_07149.apgPotential_zero_add_norm_v1_sq_le_initConst`,
  `Papers.arxiv_2212_07149.apgPotential_le_initConst`,
  `Papers.arxiv_2212_07149.apg_suboptimality_le_initConst_div`,
  `Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_initConst`:
  $\tilde{\mathcal{C}}$ convergence bounds under $b_0 \le 1$.
* `Papers.arxiv_2212_07149.apg_concrete_suboptimality_le`,
  `Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le_two_mul_add_three`:
  concrete $O(1/k^2)$ and $O(1/k^3)$ accelerated convergence rates.
* `Papers.arxiv_2212_07149.exists_apg_large_b0_counterexample`: counterexample on
  `EuclideanSpace ℝ (Fin n)` when $b_0 > 1$.
* `Papers.arxiv_2212_07149.orthantQuadObj`, `Papers.arxiv_2212_07149.orthantQuadGrad`,
  `Papers.arxiv_2212_07149.nonposOrthantFin2`,
  `Papers.arxiv_2212_07149.orthantQuad_joint_nonvacuity`:
  constrained non-isotropic quadratic benchmark on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `main.tex` (`arXiv:2212.07149v1`):

* `\label{eq:APG}`, `\label{eq:PFL}`:
  `Papers.arxiv_2212_07149.apgState`, `Papers.arxiv_2212_07149.apgState_def`,
  `Papers.arxiv_2212_07149.apgX`, `Papers.arxiv_2212_07149.apgX_def`,
  `Papers.arxiv_2212_07149.apgV`, `Papers.arxiv_2212_07149.apgV_def`,
  `Papers.arxiv_2212_07149.apgY`, `Papers.arxiv_2212_07149.apgY_def`,
  `Papers.arxiv_2212_07149.apgY_eq_proxGradStep`,
  `Papers.arxiv_2212_07149.apg_apply_apgY_ne_top`,
  `Papers.arxiv_2212_07149.apgPotential`, `Papers.arxiv_2212_07149.apgPotential_def`,
  `Papers.arxiv_2212_07149.apgInitConst`, `Papers.arxiv_2212_07149.apgInitConst_def`.
* `\label{lem:DIP}` (and proof equations `\label{eq:gap}`):
  `Papers.arxiv_2212_07149.apg_smul_apgX_sub_eq_zero`,
  `Papers.arxiv_2212_07149.apgPotential_sub_le`.
* `\label{th:CAPG}`, `\label{eq:2}`:
  `Papers.arxiv_2212_07149.apgPotential_le_zero_add_norm_v1_sq`,
  `Papers.arxiv_2212_07149.apg_suboptimality_le_v1_div`,
  `Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_v1`,
  `Papers.arxiv_2212_07149.apgPotential_zero_add_norm_v1_sq_le_initConst`,
  `Papers.arxiv_2212_07149.apgPotential_le_initConst`,
  `Papers.arxiv_2212_07149.apg_suboptimality_le_initConst_div`,
  `Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_initConst`,
  `Papers.arxiv_2212_07149.apg_concrete_suboptimality_le`,
  `Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le_two_mul_add_three`,
  `Papers.arxiv_2212_07149.exists_apg_large_b0_counterexample`.

## Formalization notes

In `arXiv:2212.07149v1`, the proof of the first part of `\label{th:CAPG}` sums the one-step
inequality `\label{lem:DIP}` over $1 \le j \le k$ and writes
$\mathcal{C}_k \le \mathcal{C}_0 + \frac{L}{2}\|x^* - v^0\|^2 - \frac{L}{2}\|x^* - v^{k+1}\|^2$.
Because `\label{lem:DIP}` begins at $j = 1$, the telescoping sum actually produces $\|x^* - v^1\|^2$
rather than $\|x^* - v^0\|^2$, where $v^1 = x^0 - \frac{b_0}{L}\mathcal{G}(x^0, \frac{1}{L})$.
Since `\label{lem:DIP}` imposes $a_k \le \frac{B_k - b_k^2}{2L}$ only for $k \ge 1$, $b_0 = B_0 > 0$
can exceed $1$, in which case $\mathcal{C}_0 + \frac{L}{2}\|x^* - v^1\|^2$ grows quadratically in
$b_0$ while $\tilde{\mathcal{C}}$ grows only linearly in $b_0$;
`Papers.arxiv_2212_07149.exists_apg_large_b0_counterexample` exhibits a smooth strongly convex
quadratic on `EuclideanSpace ℝ (Fin n)` with $b_0 = B_0 = 100$ for which both `\label{objvalue}`
and `\label{gradnorm}` fail at $k = 1$. Unconditional $v^1$-anchored bounds hold for all $b_0$
(`Papers.arxiv_2212_07149.apg_suboptimality_le_v1_div`,
`Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_v1`), the exact $\tilde{\mathcal{C}}$ bounds
hold whenever $b_0 \le 1$ (`Papers.arxiv_2212_07149.apg_suboptimality_le_initConst_div`,
`Papers.arxiv_2212_07149.apg_sum_gradMapping_sq_le_initConst`), and the concrete second part
`\label{eq:1}`–`\label{eq:2}` holds as stated without additional hypotheses because
$B_1 = \frac{3}{4}$ and $b_1 = \frac{1}{2} = B_1 - B_0$ force $b_0 = B_0 = \frac{1}{4} \le 1$
(`Papers.arxiv_2212_07149.apg_concrete_suboptimality_le`,
`Papers.arxiv_2212_07149.apg_concrete_min_gradMapping_sq_le`).
-/

@[expose] public section

namespace Papers.arxiv_2212_07149

open Set
open scoped BigOperators InnerProductSpace NNReal

/-! ### Accelerated proximal-gradient scheme, potential function, and initial constant -/

section ApgDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled iterate state `(x^k, v^k)` of the accelerated proximal-gradient algorithm `(APG)` at
step size `1 / L`, initialized at `(x₀, x₀)`. -/
noncomputable def apgState (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) :
    ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
      let xk := (apgState L gradf g b B x₀ k).1
      let vk := (apgState L gradf g b B x₀ k).2
      let gk := TauCeti.gradMapping gradf g (1 / L).toNNReal xk
      let yk := xk - (1 / L) • gk
      let vk1 := vk - (b k / L) • gk
      let xk1 := (B k / B (k + 1)) • yk + (b (k + 1) / B (k + 1)) • vk1
      (xk1, vk1)

/-- Recursive characterization of `Papers.arxiv_2212_07149.apgState`. -/
theorem apgState_def (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgState L gradf g b B x₀ k =
      Nat.casesOn k (x₀, x₀) (fun m ↦
        let xk := (apgState L gradf g b B x₀ m).1
        let vk := (apgState L gradf g b B x₀ m).2
        let gk := TauCeti.gradMapping gradf g (1 / L).toNNReal xk
        let yk := xk - (1 / L) • gk
        let vk1 := vk - (b m / L) • gk
        let xk1 := (B m / B (m + 1)) • yk + (b (m + 1) / B (m + 1)) • vk1
        (xk1, vk1)) := by
  cases k <;> rfl

@[simp, grind =]
theorem apgState_zero (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) :
    apgState L gradf g b B x₀ 0 = (x₀, x₀) := rfl

theorem apgState_succ (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgState L gradf g b B x₀ (k + 1) =
      let xk := (apgState L gradf g b B x₀ k).1
      let vk := (apgState L gradf g b B x₀ k).2
      let gk := TauCeti.gradMapping gradf g (1 / L).toNNReal xk
      let yk := xk - (1 / L) • gk
      let vk1 := vk - (b k / L) • gk
      let xk1 := (B k / B (k + 1)) • yk + (b (k + 1) / B (k + 1)) • vk1
      (xk1, vk1) := rfl

/-- Primary iterate sequence $x^k$ of the accelerated proximal-gradient scheme `(APG)`. -/
noncomputable def apgX (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    H :=
  (apgState L gradf g b B x₀ k).1

/-- Defining formula for `Papers.arxiv_2212_07149.apgX`. -/
theorem apgX_def (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgX L gradf g b B x₀ k = (apgState L gradf g b B x₀ k).1 := rfl

/-- Mirror/auxiliary iterate sequence $v^k$ of the accelerated proximal-gradient scheme `(APG)`. -/
noncomputable def apgV (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    H :=
  (apgState L gradf g b B x₀ k).2

/-- Defining formula for `Papers.arxiv_2212_07149.apgV`. -/
theorem apgV_def (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgV L gradf g b B x₀ k = (apgState L gradf g b B x₀ k).2 := rfl

/-- Proximal-gradient step sequence $y^k := x^k - \frac{1}{L}\mathcal{G}(x^k, \frac{1}{L})$
associated with the accelerated proximal-gradient scheme `(APG)`. -/
noncomputable def apgY (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    H :=
  apgX L gradf g b B x₀ k -
    (1 / L) • TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ k)

/-- Defining formula for `Papers.arxiv_2212_07149.apgY`. -/
theorem apgY_def (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgY L gradf g b B x₀ k =
      apgX L gradf g b B x₀ k -
        (1 / L) • TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ k) := rfl

@[simp, grind =]
theorem apgX_zero (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) :
    apgX L gradf g b B x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem apgV_zero (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) :
    apgV L gradf g b B x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem apgV_succ (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgV L gradf g b B x₀ (k + 1) =
      apgV L gradf g b B x₀ k -
        (b k / L) • TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ k) := rfl

@[simp, grind =]
theorem apgX_succ (L : ℝ) (gradf : H → H) (g : H → EReal) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgX L gradf g b B x₀ (k + 1) =
      (B k / B (k + 1)) • apgY L gradf g b B x₀ k +
        (b (k + 1) / B (k + 1)) • apgV L gradf g b B x₀ (k + 1) := rfl

/-- For `0 < L`, `apgY L gradf g b B x₀ k` coincides with the proximal-gradient operator
`TauCeti.proxGradStep gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ k)`. -/
theorem apgY_eq_proxGradStep {L : ℝ} (hL : 0 < L) (gradf : H → H) (g : H → EReal)
    (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgY L gradf g b B x₀ k =
      TauCeti.proxGradStep gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ k) := by
  have ht : 0 < 1 / L := one_div_pos.mpr hL
  have hτ : 0 < (1 / L).toNNReal := Real.toNNReal_pos.mpr ht
  rw [apgY_def, TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf g hτ,
    Real.coe_toNNReal (1 / L) ht.le]

/-- Exact linear coupling identity $B_k x^k - B_{k-1} y^{k-1} - b_k v^k = 0$ for `1 ≤ k` whenever
`B k ≠ 0`. -/
theorem apg_smul_apgX_sub_eq_zero {L : ℝ} (gradf : H → H) (g : H → EReal) {b B : ℕ → ℝ}
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) (hBk : B k ≠ 0) :
    B k • apgX L gradf g b B x₀ k -
        B (k - 1) • apgY L gradf g b B x₀ (k - 1) -
        b k • apgV L gradf g b B x₀ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  simp only [Nat.add_sub_cancel, apgX_succ, smul_add, smul_smul,
    mul_div_cancel₀ _ hBk]
  abel

/-- Lyapunov potential function
$\mathcal{C}_k := \sum_{i=0}^k a_i \|\mathcal{G}(x^i, \frac{1}{L})\|^2 +
B_k (\varphi(y^k) - \bar{\varphi})$ for the accelerated proximal-gradient scheme `(APG)`. -/
noncomputable def apgPotential (L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (a b B : ℕ → ℝ) (x₀ : H) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.Iic k,
      a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2) +
    B k * (TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g)

/-- Defining formula for `Papers.arxiv_2212_07149.apgPotential`. -/
theorem apgPotential_def (L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (a b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    apgPotential L f gradf g a b B x₀ k =
      (∑ i ∈ Finset.Iic k,
          a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2) +
        B k * (TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g) := rfl

@[simp, grind =]
theorem apgPotential_zero (L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (a b B : ℕ → ℝ) (x₀ : H) :
    apgPotential L f gradf g a b B x₀ 0 =
      a 0 * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal x₀‖ ^ 2 +
        B 0 * (TauCeti.compositeObj f g (apgY L gradf g b B x₀ 0) - compositeOptVal f g) := by
  have h0 : (Finset.Iic 0 : Finset ℕ) = {0} := rfl
  rw [apgPotential_def, h0, Finset.sum_singleton, apgX_zero]

/-- Initial constant
$\tilde{\mathcal{C}} := a_0 \|\mathcal{G}(x^0, \frac{1}{L})\|^2 +
b_0 (\varphi(y^0) - \bar{\varphi}) + \frac{L}{2}\|x^* - v^0\|^2$ for the accelerated
proximal-gradient convergence bounds. -/
noncomputable def apgInitConst (L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (a b B : ℕ → ℝ) (x₀ xStar : H) : ℝ :=
  a 0 * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ 0)‖ ^ 2 +
    b 0 * (TauCeti.compositeObj f g (apgY L gradf g b B x₀ 0) - compositeOptVal f g) +
    L / 2 * ‖xStar - apgV L gradf g b B x₀ 0‖ ^ 2

/-- Defining formula for `Papers.arxiv_2212_07149.apgInitConst`. -/
theorem apgInitConst_def (L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (a b B : ℕ → ℝ) (x₀ xStar : H) :
    apgInitConst L f gradf g a b B x₀ xStar =
      a 0 * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ 0)‖ ^ 2 +
        b 0 * (TauCeti.compositeObj f g (apgY L gradf g b B x₀ 0) - compositeOptVal f g) +
        L / 2 * ‖xStar - apgV L gradf g b B x₀ 0‖ ^ 2 := rfl

end ApgDefs

/-! ### Potential-difference lemma and accelerated convergence bounds -/

section ApgConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every iterate $y^k$ (`k : ℕ`, including $k = 0$ from an arbitrary $x^0 \in H$) lies in the
effective domain `g (apgY L gradf g b B x₀ k) ≠ ⊤` whenever `0 < L` and `g` belongs to
$\Gamma_0(H)$. -/
theorem apg_apply_apgY_ne_top {L : ℝ} (hL : 0 < L) (gradf : H → H) {g : H → EReal}
    (hg : IsProperClosedConvex g) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    g (apgY L gradf g b B x₀ k) ≠ ⊤ := by
  rw [apgY_eq_proxGradStep hL]
  exact TauCeti.apply_proxGradStep_ne_top gradf hg.isProper hg.lowerSemicontinuous
    hg.convex_epigraph (Real.toNNReal_pos.mpr (one_div_pos.mpr hL)) (apgX L gradf g b B x₀ k)

private lemma sum_Iic_succ_sub (u : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.Iic (m + 1), u i) - (∑ i ∈ Finset.Iic m, u i) = u (m + 1) := by
  have hmem : m + 1 ∉ Finset.Iic m := by simp
  have hins : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert hmem]
  ring

/-- One-step potential difference inequality for `(APG)`: for $f \in \mathcal{S}^{1,1}_{\mu, L}$,
$g \in \Gamma_0(H)$, $x^* \in X^*$, $B_k > 0$, $b_k = B_k - B_{k-1} \ge 0$, and
$a_k \le \frac{B_k - b_k^2}{2L}$ for all $k \ge 1$, the potential `apgPotential` satisfies
$\mathcal{C}_k - \mathcal{C}_{k-1} \le \frac{L}{2}(\|x^* - v^k\|^2 - \|x^* - v^{k+1}\|^2)$ for
every $k \ge 1$. -/
theorem apgPotential_sub_le
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    apgPotential L f gradf g a b B x₀ k - apgPotential L f gradf g a b B x₀ (k - 1) ≤
      L / 2 * (‖xStar - apgV L gradf g b B x₀ k‖ ^ 2 -
        ‖xStar - apgV L gradf g b B x₀ (k + 1)‖ ^ 2) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  set m := k - 1
  have hm_eq : m + 1 = k := Nat.sub_add_cancel hk
  set xk := apgX L gradf g b B x₀ k
  set yk := apgY L gradf g b B x₀ k
  set ym := apgY L gradf g b B x₀ m
  set vk := apgV L gradf g b B x₀ k
  set vk1 := apgV L gradf g b B x₀ (k + 1)
  set Gk := TauCeti.gradMapping gradf g (1 / L).toNNReal xk
  set φbar := compositeOptVal f g
  have hb_eq : b k = B k - B m := hb_succ k hk
  have hbk_nn : 0 ≤ b k := hb_nonneg k hk
  have hBm_nn : 0 ≤ B m := (hB_pos m).le
  -- Step 1: exact formula for `C_k - C_{k - 1}`.
  have hgap : apgPotential L f gradf g a b B x₀ k - apgPotential L f gradf g a b B x₀ m =
      a k * ‖Gk‖ ^ 2 + B k * TauCeti.compositeObj f g yk -
        B m * TauCeti.compositeObj f g ym - b k * φbar := by
    have hsum := sum_Iic_succ_sub (fun i ↦
      a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2) m
    rw [hm_eq] at hsum
    rw [apgPotential_def, apgPotential_def]
    dsimp only [Gk, xk, yk, ym, φbar] at hsum ⊢
    rw [hb_eq]
    linarith [hsum]
  -- Step 2: three-point proximal-gradient bounds at `(xStar, xk)` and `(ym, xk)`.
  have hxStar_top : g xStar ≠ ⊤ := apply_ne_top_of_mem_compositeOptSet hg.isProper hxStar
  have hφ_xStar : TauCeti.compositeObj f g xStar = φbar :=
    (compositeOptVal_eq_compositeObj hg.isProper hxStar).symm
  have hlow_opt : 1 / (2 * L) * ‖Gk‖ ^ 2 + ⟪Gk, xStar - xk⟫_ℝ ≤
      φbar - TauCeti.compositeObj f g yk := by
    have h := le_compositeObj_sub_proxGradStep_inv_lip hf.isSmoothConvex hg hxStar_top xk
    rwa [hφ_xStar, ← apgY_def L gradf g b B x₀ k] at h
  have hym_top : g ym ≠ ⊤ := apg_apply_apgY_ne_top hL gradf hg b B x₀ m
  have hlow_ym : 1 / (2 * L) * ‖Gk‖ ^ 2 + ⟪Gk, ym - xk⟫_ℝ ≤
      TauCeti.compositeObj f g ym - TauCeti.compositeObj f g yk := by
    have h := le_compositeObj_sub_proxGradStep_inv_lip hf.isSmoothConvex hg hym_top xk
    rwa [← apgY_def L gradf g b B x₀ k] at h
  have hmul_opt := mul_le_mul_of_nonneg_left hlow_opt hbk_nn
  have hmul_ym := mul_le_mul_of_nonneg_left hlow_ym hBm_nn
  have hin_opt : ⟪Gk, xStar - xk⟫_ℝ = -⟪Gk, xk - xStar⟫_ℝ := by
    rw [show xStar - xk = -(xk - xStar) by abel, inner_neg_right]
  have hin_ym : ⟪Gk, ym - xk⟫_ℝ = -⟪Gk, xk - ym⟫_ℝ := by
    rw [show ym - xk = -(xk - ym) by abel, inner_neg_right]
  rw [hin_opt] at hmul_opt
  rw [hin_ym] at hmul_ym
  have hupperb : apgPotential L f gradf g a b B x₀ k - apgPotential L f gradf g a b B x₀ m ≤
      (a k - B k / (2 * L)) * ‖Gk‖ ^ 2 + B m * ⟪Gk, xk - ym⟫_ℝ +
        b k * ⟪Gk, xk - xStar⟫_ℝ := by
    have hcoeff : b k * (1 / (2 * L) * ‖Gk‖ ^ 2) + B m * (1 / (2 * L) * ‖Gk‖ ^ 2) =
        B k / (2 * L) * ‖Gk‖ ^ 2 := by
      rw [hb_eq]
      ring
    have hφ_comb : B k * TauCeti.compositeObj f g yk - B m * TauCeti.compositeObj f g ym -
        b k * TauCeti.compositeObj f g yk =
        B m * (TauCeti.compositeObj f g yk - TauCeti.compositeObj f g ym) := by
      rw [hb_eq]
      ring
    linarith
  -- Step 3: mirror-descent identity for `b k * ⟪Gk, xk - xStar⟫`.
  have hv_diff : xStar - vk1 = (xStar - vk) + (b k / L) • Gk := by
    dsimp only [vk1, vk, Gk, xk]
    rw [apgV_succ]
    abel
  have hv_norm : ‖xStar - vk1‖ ^ 2 =
      ‖xStar - vk‖ ^ 2 - 2 * (b k / L) * ⟪Gk, vk - xStar⟫_ℝ +
        (b k / L) ^ 2 * ‖Gk‖ ^ 2 := by
    have hin : ⟪xStar - vk, Gk⟫_ℝ = -⟪Gk, vk - xStar⟫_ℝ := by
      rw [real_inner_comm Gk, show xStar - vk = -(vk - xStar) by abel, inner_neg_right]
    rw [hv_diff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hin]
    ring
  have hmirror : b k * ⟪Gk, xk - xStar⟫_ℝ =
      b k * ⟪Gk, xk - vk⟫_ℝ + b k ^ 2 / (2 * L) * ‖Gk‖ ^ 2 +
        L / 2 * (‖xStar - vk‖ ^ 2 - ‖xStar - vk1‖ ^ 2) := by
    have hsplit : ⟪Gk, xk - xStar⟫_ℝ = ⟪Gk, xk - vk⟫_ℝ + ⟪Gk, vk - xStar⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    rw [hsplit, hv_norm]
    field_simp
    ring
  -- Step 4: apply the linear coupling `B_k x^k - B_{k-1} y^{k-1} - b_k v^k = 0` and bound `a_k`.
  have hcouple_zero : B m * ⟪Gk, xk - ym⟫_ℝ + b k * ⟪Gk, xk - vk⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hvec : B m • (xk - ym) + b k • (xk - vk) =
        B k • xk - B m • ym - b k • vk := by
      rw [hb_eq]
      module
    rw [hvec, apg_smul_apgX_sub_eq_zero gradf g x₀ hk (hB_pos k).ne', inner_zero_right]
  have ha_nonpos : (a k - (B k - b k ^ 2) / (2 * L)) * ‖Gk‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha_le k hk)) (sq_nonneg _)
  have halg_coeff : (a k - B k / (2 * L)) * ‖Gk‖ ^ 2 + b k ^ 2 / (2 * L) * ‖Gk‖ ^ 2 =
      (a k - (B k - b k ^ 2) / (2 * L)) * ‖Gk‖ ^ 2 := by
    field_simp
    ring
  linarith

private lemma apgPotential_telescoping_le
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    apgPotential L f gradf g a b B x₀ k - apgPotential L f gradf g a b B x₀ 0 ≤
      L / 2 * (‖xStar - apgV L gradf g b B x₀ 1‖ ^ 2 -
        ‖xStar - apgV L gradf g b B x₀ (k + 1)‖ ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
      simpa using apgPotential_sub_le hf hg hxStar hB_pos hb_succ hb_nonneg ha_le x₀
        (le_rfl : 1 ≤ 1)
  | succ n ih =>
      have hn1 : 1 ≤ 1 + n := Nat.le_add_right 1 n
      have hn2 : 1 ≤ 1 + (n + 1) := Nat.le_add_right 1 (n + 1)
      have hstep := apgPotential_sub_le hf hg hxStar hB_pos hb_succ hb_nonneg ha_le x₀ hn2
      have hsub : 1 + (n + 1) - 1 = 1 + n := by omega
      have hassoc : 1 + (n + 1) = 1 + n + 1 := by omega
      rw [hsub, hassoc] at hstep
      rw [hassoc]
      linarith [ih hn1]

/-- Unconditional $v^1$-anchored potential upper bound for `(APG)`: for all $k \ge 1$ and arbitrary
$b_0$, $\mathcal{C}_k \le \mathcal{C}_0 + \frac{L}{2}\|x^* - v^1\|^2$. -/
theorem apgPotential_le_zero_add_norm_v1_sq
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    apgPotential L f gradf g a b B x₀ k ≤
      apgPotential L f gradf g a b B x₀ 0 +
        L / 2 * ‖xStar - apgV L gradf g b B x₀ 1‖ ^ 2 := by
  have htel := apgPotential_telescoping_le hf hg hxStar hB_pos hb_succ hb_nonneg ha_le x₀ hk
  have hnn : 0 ≤ L / 2 * ‖xStar - apgV L gradf g b B x₀ (k + 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg hf.pos_lip.le zero_le_two) (sq_nonneg _)
  linarith

/-- Unconditional $v^1$-anchored objective suboptimality bound for `(APG)` valid for arbitrary
$b_0$: for $a_i \ge 0$ and $k \ge 1$,
$\varphi(y^k) - \bar{\varphi} \le (\mathcal{C}_0 + \frac{L}{2}\|x^* - v^1\|^2) / B_k$. -/
theorem apg_suboptimality_le_v1_div
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g ≤
      (apgPotential L f gradf g a b B x₀ 0 +
        L / 2 * ‖xStar - apgV L gradf g b B x₀ 1‖ ^ 2) / B k := by
  have hpot := apgPotential_le_zero_add_norm_v1_sq hf hg hxStar hB_pos hb_succ hb_nonneg
    ha_le x₀ hk
  rw [apgPotential_def] at hpot
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Iic k,
      a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i) (sq_nonneg _)
  rw [le_div_iff₀ (hB_pos k)]
  linarith [mul_comm (B k)
    (TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g)]

/-- Unconditional $v^1$-anchored cumulative squared gradient-mapping bound for `(APG)` valid for
arbitrary $b_0$: for $k \ge 1$,
$\sum_{i=0}^k a_i \|\mathcal{G}(x^i, \frac{1}{L})\|^2 \le
\mathcal{C}_0 + \frac{L}{2}\|x^* - v^1\|^2$. -/
theorem apg_sum_gradMapping_sq_le_v1
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Iic k,
        a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 ≤
      apgPotential L f gradf g a b B x₀ 0 +
        L / 2 * ‖xStar - apgV L gradf g b B x₀ 1‖ ^ 2 := by
  have hpot := apgPotential_le_zero_add_norm_v1_sq hf hg hxStar hB_pos hb_succ hb_nonneg
    ha_le x₀ hk
  rw [apgPotential_def] at hpot
  have hsub_nn : 0 ≤ TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g :=
    sub_nonneg.mpr (compositeOptVal_le_compositeObj hg.isProper ⟨xStar, hxStar⟩
      (apg_apply_apgY_ne_top hf.pos_lip gradf hg b B x₀ k))
  have hterm_nn :
      0 ≤ B k * (TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g) :=
    mul_nonneg (hB_pos k).le hsub_nn
  linarith

/-- Sharp initial-step anchor comparison: when $b_0 = B_0$, $0 \le b_0$, and $b_0 \le 1$,
$\mathcal{C}_0 + \frac{L}{2}\|x^* - v^1\|^2 \le \tilde{\mathcal{C}}$. -/
theorem apgPotential_zero_add_norm_v1_sq_le_initConst
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hb0 : b 0 = B 0)
    (hb0_nonneg : 0 ≤ b 0)
    (hb0_le : b 0 ≤ 1)
    (x₀ : H) :
    apgPotential L f gradf g a b B x₀ 0 +
        L / 2 * ‖xStar - apgV L gradf g b B x₀ 1‖ ^ 2 ≤
      apgInitConst L f gradf g a b B x₀ xStar := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  set G₀ := TauCeti.gradMapping gradf g (1 / L).toNNReal x₀
  set y₀ := apgY L gradf g b B x₀ 0
  set φbar := compositeOptVal f g
  have hxStar_top : g xStar ≠ ⊤ := apply_ne_top_of_mem_compositeOptSet hg.isProper hxStar
  have hφ_xStar : TauCeti.compositeObj f g xStar = φbar :=
    (compositeOptVal_eq_compositeObj hg.isProper hxStar).symm
  have hlow0 : 1 / (2 * L) * ‖G₀‖ ^ 2 + ⟪G₀, xStar - x₀⟫_ℝ ≤
      φbar - TauCeti.compositeObj f g y₀ := by
    have h := le_compositeObj_sub_proxGradStep_inv_lip hf.isSmoothConvex hg hxStar_top x₀
    rwa [hφ_xStar, ← apgX_zero L gradf g b B x₀, ← apgY_def L gradf g b B x₀ 0] at h
  have hmul0 := mul_le_mul_of_nonneg_left hlow0 hb0_nonneg
  have hv1_eq : xStar - apgV L gradf g b B x₀ 1 = (xStar - x₀) + (b 0 / L) • G₀ := by
    rw [apgV_succ, apgV_zero, apgX_zero]
    abel
  have hv1_norm : L / 2 * ‖xStar - apgV L gradf g b B x₀ 1‖ ^ 2 =
      L / 2 * ‖xStar - x₀‖ ^ 2 + b 0 * ⟪G₀, xStar - x₀⟫_ℝ +
        b 0 ^ 2 / (2 * L) * ‖G₀‖ ^ 2 := by
    rw [hv1_eq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm G₀ (xStar - x₀)]
    field_simp
  have hquad_np : b 0 * (b 0 - 1) / (2 * L) * ‖G₀‖ ^ 2 ≤ 0 := by
    have h1 : b 0 * (b 0 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb0_nonneg (sub_nonpos.mpr hb0_le)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h1 (by positivity))
      (sq_nonneg _)
  have hy0_sub_nn : 0 ≤ b 0 * (TauCeti.compositeObj f g y₀ - φbar) :=
    mul_nonneg hb0_nonneg (sub_nonneg.mpr (compositeOptVal_le_compositeObj hg.isProper
      ⟨xStar, hxStar⟩ (apg_apply_apgY_ne_top hL gradf hg b B x₀ 0)))
  rw [apgPotential_zero, apgInitConst_def, apgX_zero, apgV_zero, ← hb0, hv1_norm]
  have halg : b 0 ^ 2 / (2 * L) * ‖G₀‖ ^ 2 - b 0 * (1 / (2 * L) * ‖G₀‖ ^ 2) =
      b 0 * (b 0 - 1) / (2 * L) * ‖G₀‖ ^ 2 := by
    field_simp
  linarith

/-- Potential upper bound $\mathcal{C}_k \le \tilde{\mathcal{C}}$ for `(APG)` for all $k \ge 1$
under $b_0 = B_0 \le 1$. -/
theorem apgPotential_le_initConst
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (hb0_le : b 0 ≤ 1)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    apgPotential L f gradf g a b B x₀ k ≤ apgInitConst L f gradf g a b B x₀ xStar :=
  (apgPotential_le_zero_add_norm_v1_sq hf hg hxStar hB_pos hb_succ hb_nonneg ha_le x₀ hk).trans
    (apgPotential_zero_add_norm_v1_sq_le_initConst hf hg hxStar hb0
      (hb0.symm ▸ (hB_pos 0).le) hb0_le x₀)

/-- Repaired objective suboptimality bound $\varphi(y^k) - \bar{\varphi} \le \tilde{\mathcal{C}} /
B_k$ for `(APG)` for all $k \ge 1$ under $a_i \ge 0$ and $b_0 = B_0 \le 1$. -/
theorem apg_suboptimality_le_initConst_div
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (hb0_le : b 0 ≤ 1)
    (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g ≤
      apgInitConst L f gradf g a b B x₀ xStar / B k :=
  (apg_suboptimality_le_v1_div hf hg hxStar hB_pos hb_succ hb_nonneg ha_nonneg ha_le x₀ hk).trans
    (div_le_div_of_nonneg_right
      (apgPotential_zero_add_norm_v1_sq_le_initConst hf hg hxStar hb0
        (hb0.symm ▸ (hB_pos 0).le) hb0_le x₀)
      (hB_pos k).le)

/-- Repaired cumulative squared gradient-mapping bound
$\sum_{i=0}^k a_i \|\mathcal{G}(x^i, \frac{1}{L})\|^2 \le \tilde{\mathcal{C}}$ for `(APG)` for all
$k \ge 1$ under $b_0 = B_0 \le 1$. -/
theorem apg_sum_gradMapping_sq_le_initConst
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hB_pos : ∀ k, 0 < B k)
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_nonneg : ∀ k ≥ 1, 0 ≤ b k)
    (hb0_le : b 0 ≤ 1)
    (ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Iic k,
        a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 ≤
      apgInitConst L f gradf g a b B x₀ xStar :=
  (apg_sum_gradMapping_sq_le_v1 hf hg hxStar hB_pos hb_succ hb_nonneg ha_le x₀ hk).trans
    (apgPotential_zero_add_norm_v1_sq_le_initConst hf hg hxStar hb0
      (hb0.symm ▸ (hB_pos 0).le) hb0_le x₀)

/-! ### Concrete $O(1/k^2)$ and $O(1/k^3)$ parameter schedule -/

private lemma apg_concrete_params_spec {L : ℝ} (hL : 0 < L) {a b B : ℕ → ℝ}
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_def : ∀ k ≥ 1, b k = ((k : ℝ) + 1) / 4)
    (hB_def : ∀ k ≥ 1, B k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8)
    (ha_def : ∀ k ≥ 1, a k = ((k : ℝ) + 1) ^ 2 / (32 * L)) :
    B 0 = 1 / 4 ∧ b 0 = 1 / 4 ∧ (∀ k, 0 < B k) ∧ b 0 ≤ 1 ∧
      (∀ k ≥ 1, 0 ≤ b k) ∧ (∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L)) := by
  have hB1 : B 1 = 3 / 4 := by
    have h := hB_def 1 le_rfl
    norm_num at h ⊢
    exact h
  have hb1 : b 1 = 1 / 2 := by
    have h := hb_def 1 le_rfl
    norm_num at h ⊢
    exact h
  have hb1_rel : b 1 = B 1 - B 0 := hb_succ 1 le_rfl
  have hB0 : B 0 = 1 / 4 := by linarith
  have hb0_val : b 0 = 1 / 4 := by linarith [hb0]
  have hB_pos : ∀ k, 0 < B k := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · linarith
    · rw [hB_def k (Nat.one_le_iff_ne_zero.mpr hk0)]
      positivity
  have hb_nn : ∀ k ≥ 1, 0 ≤ b k := fun k hk ↦ by
    rw [hb_def k hk]
    positivity
  have ha_le : ∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L) := fun k hk ↦ by
    rw [ha_def k hk, hB_def k hk, hb_def k hk]
    have hnum : (((k : ℝ) + 1) ^ 2 / 16) ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8 - (((k : ℝ) + 1) / 4) ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith [show ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8 - (((k : ℝ) + 1) / 4) ^ 2 -
        ((k : ℝ) + 1) ^ 2 / 16 = ((k : ℝ) + 1) / 8 by ring]
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * L)
    have hlhs : ((k : ℝ) + 1) ^ 2 / 16 / (2 * L) = ((k : ℝ) + 1) ^ 2 / (32 * L) := by
      have hL_ne : L ≠ 0 := hL.ne'
      field_simp
      ring
    rwa [hlhs] at hdiv
  exact ⟨hB0, hb0_val, hB_pos, by linarith, hb_nn, ha_le⟩

private lemma sum_Iic_add_one_sq (k : ℕ) :
    (∑ i ∈ Finset.Iic k, ((i : ℝ) + 1) ^ 2) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / 6 := by
  induction k with
  | zero =>
      have h0 : (Finset.Iic 0 : Finset ℕ) = {0} := rfl
      rw [h0, Finset.sum_singleton]
      norm_num
  | succ m ih =>
      have hsub := sum_Iic_succ_sub (fun i : ℕ ↦ ((i : ℝ) + 1) ^ 2) m
      have hsum : (∑ i ∈ Finset.Iic (m + 1), ((i : ℝ) + 1) ^ 2) =
          (∑ i ∈ Finset.Iic m, ((i : ℝ) + 1) ^ 2) + (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by linarith
      rw [hsum, ih]
      push_cast
      ring

/-- Concrete $O(1/k^2)$ accelerated objective suboptimality bound for `(APG)`: under
$b_0 = B_0$, $b_k = B_k - B_{k-1}$ for $k \ge 1$, $a_0 \ge 0$, $b_k = \frac{k+1}{4}$,
$B_k = \frac{(k+1)(k+2)}{8}$, and $a_k = \frac{(k+1)^2}{32L}$ for $k \ge 1$,
$\varphi(y^k) - \bar{\varphi} \le \frac{8 \tilde{\mathcal{C}}}{(k+1)(k+2)}$ holds for all
$k \ge 1$. -/
theorem apg_concrete_suboptimality_le
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (ha0 : 0 ≤ a 0)
    (hb_def : ∀ k ≥ 1, b k = ((k : ℝ) + 1) / 4)
    (hB_def : ∀ k ≥ 1, B k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8)
    (ha_def : ∀ k ≥ 1, a k = ((k : ℝ) + 1) ^ 2 / (32 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (apgY L gradf g b B x₀ k) - compositeOptVal f g ≤
      8 * apgInitConst L f gradf g a b B x₀ xStar / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hL : 0 < L := hf.pos_lip
  obtain ⟨_, _, hB_pos, hb0_le, hb_nn, ha_le⟩ :=
    apg_concrete_params_spec hL hb0 hb_succ hb_def hB_def ha_def
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · exact ha0
    · rw [ha_def i (Nat.one_le_iff_ne_zero.mpr hi0)]
      positivity
  have hsub := apg_suboptimality_le_initConst_div hf hg hxStar hB_pos hb0 hb_succ hb_nn hb0_le
    ha_nn ha_le x₀ hk
  rw [hB_def k hk] at hsub
  have hden_ne : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≠ 0 := by positivity
  have hrhs : apgInitConst L f gradf g a b B x₀ xStar / (((k : ℝ) + 1) * ((k : ℝ) + 2) / 8) =
      8 * apgInitConst L f gradf g a b B x₀ xStar / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp
  rwa [hrhs] at hsub

/-- Concrete $O(1/k^3)$ accelerated minimum squared gradient-mapping bound for `(APG)`: under
$b_0 = B_0$, $b_k = B_k - B_{k-1}$ for $k \ge 1$, $a_0 \ge 0$, $b_k = \frac{k+1}{4}$,
$B_k = \frac{(k+1)(k+2)}{8}$, and $a_k = \frac{(k+1)^2}{32L}$ for $k \ge 1$,
$\min_{0 \le i \le k} \|\mathcal{G}(x^i, \frac{1}{L})\|^2 \le
\frac{192 L \tilde{\mathcal{C}}}{(k+1)(k+2)(k+3)}$ holds for all $k \ge 1$. -/
theorem apg_concrete_min_gradMapping_sq_le
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (ha0 : 0 ≤ a 0)
    (hb_def : ∀ k ≥ 1, b k = ((k : ℝ) + 1) / 4)
    (hB_def : ∀ k ≥ 1, B k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8)
    (ha_def : ∀ k ≥ 1, a k = ((k : ℝ) + 1) ^ 2 / (32 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Iic k).inf' Finset.nonempty_Iic
        (fun i ↦ ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2) ≤
      192 * L * apgInitConst L f gradf g a b B x₀ xStar /
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  obtain ⟨_, _, hB_pos, hb0_le, hb_nn, ha_le⟩ :=
    apg_concrete_params_spec hL hb0 hb_succ hb_def hB_def ha_def
  have hsum_ub := apg_sum_gradMapping_sq_le_initConst hf hg hxStar hB_pos hb0 hb_succ hb_nn
    hb0_le ha_le x₀ hk
  set mMin := (Finset.Iic k).inf' Finset.nonempty_Iic
    (fun i ↦ ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2)
  have hmMin_nn : 0 ≤ mMin := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact sq_nonneg _
  -- Split off `i = 0` from `Finset.Iic k`: `Finset.Iic k = insert 0 (Finset.Icc 1 k)`.
  have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  have hIic_eq : Finset.Iic k = insert 0 (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  -- Sum of `a_i` for `1 ≤ i ≤ k`.
  have hsum_a_pos : ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / (192 * L) ≤
      ∑ i ∈ Finset.Icc 1 k, a i := by
    have hsplit_sq : (∑ i ∈ Finset.Iic k, ((i : ℝ) + 1) ^ 2) =
        1 + ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) + 1) ^ 2 := by
      rw [hIic_eq, Finset.sum_insert h0_notMem]
      norm_num
    have hsum_sq_Icc : ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) + 1) ^ 2 =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / 6 - 1 := by
      linarith [sum_Iic_add_one_sq k]
    have hsum_a_eq : ∑ i ∈ Finset.Icc 1 k, a i =
        (∑ i ∈ Finset.Icc 1 k, ((i : ℝ) + 1) ^ 2) / (32 * L) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact ha_def i (Finset.mem_Icc.mp hi).1
    rw [hsum_a_eq, hsum_sq_Icc]
    have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hpoly : ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6 ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / 6 - 1 := by
      have hdiff : (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / 6 - 1) -
          ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6 =
          ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) - 6) / 6 := by ring
      have hk2 : 2 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
      have hprod : 6 ≤ (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
      linarith
    have hdiv := div_le_div_of_nonneg_right hpoly (by positivity : 0 ≤ 32 * L)
    have hlhs : ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6 / (32 * L) =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / (192 * L) := by
      field_simp
      ring
    rwa [hlhs] at hdiv
  -- Lower bound the weighted sum by `mMin * ∑_{i=1}^k a_i`.
  have hprod_le : mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / (192 * L)) ≤
      apgInitConst L f gradf g a b B x₀ xStar := by
    calc mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / (192 * L))
        ≤ mMin * (∑ i ∈ Finset.Icc 1 k, a i) :=
          mul_le_mul_of_nonneg_left hsum_a_pos hmMin_nn
      _ = ∑ i ∈ Finset.Icc 1 k, a i * mMin := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 k,
            a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hai : 0 ≤ a i := by
            rw [ha_def i (Finset.mem_Icc.mp hi).1]
            positivity
          have hi_Iic : i ∈ Finset.Iic k := Finset.mem_Iic.mpr (Finset.mem_Icc.mp hi).2
          exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi_Iic) hai
      _ ≤ a 0 * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ 0)‖ ^ 2 +
            ∑ i ∈ Finset.Icc 1 k,
              a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 :=
          le_add_of_nonneg_left (mul_nonneg ha0 (sq_nonneg _))
      _ = ∑ i ∈ Finset.Iic k,
            a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 := by
          rw [hIic_eq, Finset.sum_insert h0_notMem]
      _ ≤ apgInitConst L f gradf g a b B x₀ xStar := hsum_ub
  have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 192 * L)
  have hlhs : 192 * L * (mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / (192 * L))) =
      mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
    field_simp
  linarith

/-- Tighter concrete $O(1/k^3)$ minimum squared gradient-mapping bound for `(APG)` when the formula
$a_k = \frac{(k+1)^2}{32L}$ holds for all $k \ge 0$ (including $k = 0$):
$\min_{0 \le i \le k} \|\mathcal{G}(x^i, \frac{1}{L})\|^2 \le
\frac{192 L \tilde{\mathcal{C}}}{(k+1)(k+2)(2k+3)}$ for all $k \ge 1$. -/
theorem apg_concrete_min_gradMapping_sq_le_two_mul_add_three
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {xStar : H}
    {a b B : ℕ → ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hg : IsProperClosedConvex g)
    (hxStar : xStar ∈ compositeOptSet f g)
    (hb0 : b 0 = B 0)
    (hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1))
    (hb_def : ∀ k ≥ 1, b k = ((k : ℝ) + 1) / 4)
    (hB_def : ∀ k ≥ 1, B k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8)
    (ha_all : ∀ k : ℕ, a k = ((k : ℝ) + 1) ^ 2 / (32 * L))
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Iic k).inf' Finset.nonempty_Iic
        (fun i ↦ ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2) ≤
      192 * L * apgInitConst L f gradf g a b B x₀ xStar /
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  obtain ⟨_, _, hB_pos, hb0_le, hb_nn, ha_le⟩ :=
    apg_concrete_params_spec hL hb0 hb_succ hb_def hB_def (fun i _ ↦ ha_all i)
  have hsum_ub := apg_sum_gradMapping_sq_le_initConst hf hg hxStar hB_pos hb0 hb_succ hb_nn
    hb0_le ha_le x₀ hk
  set mMin := (Finset.Iic k).inf' Finset.nonempty_Iic
    (fun i ↦ ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2)
  have hsum_a : ∑ i ∈ Finset.Iic k, a i =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / (192 * L) := by
    have heq : ∑ i ∈ Finset.Iic k, a i =
        (∑ i ∈ Finset.Iic k, ((i : ℝ) + 1) ^ 2) / (32 * L) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ ha_all i
    rw [heq, sum_Iic_add_one_sq k]
    field_simp
    ring
  have hprod_le : mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / (192 * L)) ≤
      apgInitConst L f gradf g a b B x₀ xStar := by
    rw [← hsum_a, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hsum_ub
    have hai : 0 ≤ a i := by rw [ha_all i]; positivity
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) hai
  have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 192 * L)
  have hlhs : 192 * L *
      (mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / (192 * L))) =
      mMin * (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by
    field_simp
  linarith

end ApgConvergence

/-! ### Counterexample to general $\tilde{\mathcal{C}}$ bounds when $b_0 > 1$ -/

section ApgCounterexample

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) demonstrating that when
$b_0 = B_0 > 1$ (here $b_0 = B_0 = 100$), every smooth strongly convex, proper closed convex, and
parameter-recurrence hypothesis of the potential-difference lemma holds (including strict
positivity of $a_k, b_k, B_k$ and strict monotonicity of $B_k$), yet at $k = 1$ both
$\varphi(y^1) - \bar{\varphi} \le \tilde{\mathcal{C}} / B_1$ and
$\sum_{i=0}^1 a_i \|\mathcal{G}(x^i, \frac{1}{L})\|^2 \le \tilde{\mathcal{C}}$ fail
simultaneously. -/
theorem exists_apg_large_b0_counterexample {n : ℕ} [NeZero n] :
    ∃ (μ L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (g : EuclideanSpace ℝ (Fin n) → EReal)
      (xStar x₀ : EuclideanSpace ℝ (Fin n)) (a b B : ℕ → ℝ),
      0 < μ ∧ μ < L ∧
      IsSmoothStronglyConvex μ L f gradf ∧
      IsProperClosedConvex g ∧
      xStar ∈ compositeOptSet f g ∧
      (∀ k, 0 < B k) ∧
      StrictMono B ∧
      b 0 = B 0 ∧
      (∀ k ≥ 1, b k = B k - B (k - 1)) ∧
      (∀ k, 0 < a k) ∧
      (∀ k, 0 < b k) ∧
      (∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L)) ∧
      apgInitConst L f gradf g a b B x₀ xStar / B 1 <
        TauCeti.compositeObj f g (apgY L gradf g b B x₀ 1) - compositeOptVal f g ∧
      apgInitConst L f gradf g a b B x₀ xStar <
        ∑ i ∈ Finset.Iic 1,
          a i * ‖TauCeti.gradMapping gradf g (1 / L).toNNReal (apgX L gradf g b B x₀ i)‖ ^ 2 := by
  let μ : ℝ := 1 / 2
  let L : ℝ := 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 4) * ‖x‖ ^ 2
  let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (1 / 2 : ℝ) • x
  let g : EuclideanSpace ℝ (Fin n) → EReal := 0
  let xStar : EuclideanSpace ℝ (Fin n) := 0
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let B : ℕ → ℝ
    | 0 => 100
    | 1 => 110
    | k + 2 => 111 + (k : ℝ)
  let b : ℕ → ℝ
    | 0 => 100
    | 1 => 10
    | _ + 2 => 1
  let a : ℕ → ℝ
    | 0 => 1
    | k + 1 => (B (k + 1) - b (k + 1) ^ 2) / (2 * L)
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have h0_mem : xStar ∈ compositeOptSet f g := by
    rw [mem_compositeOptSet_iff, isMinOn_univ_iff]
    intro z
    simp only [g, xStar, TauCeti.erealCompositeObj_zero_right, EReal.coe_le_coe_iff, f,
      norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hopt_val : compositeOptVal f g = 0 := by
    rw [compositeOptVal_eq_compositeObj isProperClosedConvex_zero.isProper h0_mem]
    simp [xStar, f]
  have hτ_pos : 0 < (1 / L).toNNReal := by
    dsimp only [L]
    exact Real.toNNReal_pos.mpr (by norm_num)
  have hG_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      TauCeti.gradMapping gradf g (1 / L).toNNReal z = (1 / 2 : ℝ) • z := fun z ↦
    TauCeti.gradMapping_zero_regularizer gradf hτ_pos z
  have hy₀ : apgY L gradf g b B x₀ 0 = (1 / 2 : ℝ) • x₀ := by
    rw [apgY_def, apgX_zero, hG_eq]
    dsimp only [L]
    module
  have hv₁ : apgV L gradf g b B x₀ 1 = (-49 : ℝ) • x₀ := by
    rw [apgV_succ, apgV_zero, apgX_zero, hG_eq]
    dsimp only [b, L]
    module
  have hx₁ : apgX L gradf g b B x₀ 1 = (-4 : ℝ) • x₀ := by
    rw [apgX_succ, hy₀, hv₁]
    dsimp only [B, b]
    module
  have hy₁ : apgY L gradf g b B x₀ 1 = (-2 : ℝ) • x₀ := by
    rw [apgY_def, hx₁, hG_eq]
    dsimp only [L]
    module
  have hinit : apgInitConst L f gradf g a b B x₀ xStar = 7 := by
    rw [apgInitConst_def, apgX_zero, apgV_zero, hG_eq, hy₀, hopt_val]
    simp only [g, xStar, a, b, L, f, TauCeti.compositeObj_zero_right, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one]
    norm_num
  refine ⟨μ, L, f, gradf, g, xStar, x₀, a, b, B, by norm_num [μ], by norm_num [μ, L],
    ?_, isProperClosedConvex_zero, h0_mem, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsSmoothStronglyConvex μ L f gradf`
    rw [isSmoothStronglyConvex_iff]
    refine ⟨by norm_num [μ], by norm_num [L], fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hc4 : 0 < 4 * c := by linarith
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc4] with v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hdiff : f (x + v) - f x - ⟪gradf x, v⟫_ℝ = (1 / 4) * ‖v‖ ^ 2 := by
        simp only [f, gradf, real_inner_smul_left, norm_add_sq_real]
        ring
      simp only [innerSL_apply_apply, hdiff, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) * ‖v‖ ^ 2)]
      nlinarith [norm_nonneg v]
    · have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
      simp only [f, gradf, μ, real_inner_smul_left]
      rw [hnsq]
      linarith [sq_nonneg ‖y - x‖]
    · have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
      simp only [f, gradf, L, real_inner_smul_left]
      rw [hnsq]
      linarith [sq_nonneg ‖y - x‖]
  · -- `∀ k, 0 < B k`
    intro k
    match k with
    | 0 => norm_num [B]
    | 1 => norm_num [B]
    | m + 2 =>
        dsimp only [B]
        positivity
  · -- `StrictMono B`
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    match k with
    | 0 => norm_num [B]
    | 1 => norm_num [B]
    | m + 2 =>
        dsimp only [B]
        push_cast
        linarith
  · -- `∀ k ≥ 1, b k = B k - B (k - 1)`
    intro k hk
    match k with
    | 0 => omega
    | 1 => norm_num [b, B]
    | 2 => norm_num [b, B]
    | m + 3 =>
        dsimp only [b, B]
        push_cast
        ring
  · -- `∀ k, 0 < a k`
    intro k
    match k with
    | 0 => norm_num [a]
    | 1 => norm_num [a, B, b, L]
    | m + 2 =>
        dsimp only [a, B, b, L]
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
  · -- `∀ k, 0 < b k`
    intro k
    match k with
    | 0 => norm_num [b]
    | 1 => norm_num [b]
    | m + 2 => norm_num [b]
  · -- `∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L)`
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
    exact le_rfl
  · -- Failure of `(4.8)` at `k = 1`: `apgInitConst / B 1 = 7 / 110 < 1 = φ(y^1) - φbar`
    rw [hinit, hy₁, hopt_val]
    simp only [g, B, f, TauCeti.compositeObj_zero_right, norm_smul, Real.norm_eq_abs, hx₀_norm,
      mul_one]
    norm_num
  · -- Failure of `(4.9)` at `k = 1`: `apgInitConst = 7 < 81 / 4 = ∑_{i=0}^1 a_i ‖G(x^i)‖^2`
    have hIic1 : (Finset.Iic 1 : Finset ℕ) = {0, 1} := rfl
    rw [hinit, hIic1, Finset.sum_pair zero_ne_one, apgX_zero, hx₁, hG_eq, hG_eq]
    simp only [a, B, b, L, smul_smul, norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one]
    norm_num

end ApgCounterexample

/-! ### Joint intended-domain benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section OrthantQuadBenchmark

/-- Non-isotropic smooth strongly convex quadratic objective
$f(x) := \frac{1}{2}(x_0 - 1)^2 + (x_1 - 1)^2$ on `EuclideanSpace ℝ (Fin 2)` with strong convexity
modulus $\mu = 1$ and smoothness constant $L = 2$. -/
noncomputable def orthantQuadObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2

/-- Defining formula for `Papers.arxiv_2212_07149.orthantQuadObj`. -/
theorem orthantQuadObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    orthantQuadObj x = (1 / 2) * (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 := rfl

/-- Gradient field $\nabla f(x) = (x_0 - 1, 2(x_1 - 1))$ of
`Papers.arxiv_2212_07149.orthantQuadObj` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def orthantQuadGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - 1, 2 * (x 1 - 1)]

/-- Defining formula for `Papers.arxiv_2212_07149.orthantQuadGrad`. -/
theorem orthantQuadGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    orthantQuadGrad x = WithLp.toLp 2 ![x 0 - 1, 2 * (x 1 - 1)] := rfl

/-- Closed convex nonpositive orthant $\{x \in \mathbb{R}^2 \mid x_0 \le 0 \land x_1 \le 0\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def nonposOrthantFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 0 ∧ x 1 ≤ 0}

/-- Defining formula for `Papers.arxiv_2212_07149.nonposOrthantFin2`. -/
theorem nonposOrthantFin2_def :
    nonposOrthantFin2 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} := rfl

@[simp, grind =]
theorem mem_nonposOrthantFin2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonposOrthantFin2 ↔ x 0 ≤ 0 ∧ x 1 ≤ 0 := Iff.rfl

private lemma euclideanSpace_fin2_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma orthantQuad_bregman_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    orthantQuadObj y - orthantQuadObj x - ⟪orthantQuadGrad x, y - x⟫_ℝ =
      (1 / 2) * (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  have hin : ⟪orthantQuadGrad x, y - x⟫_ℝ =
      (x 0 - 1) * (y 0 - x 0) + 2 * (x 1 - 1) * (y 1 - x 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [orthantQuadGrad_def, PiLp.toLp_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    ring
  rw [orthantQuadObj_def, orthantQuadObj_def, hin]
  ring

/-- `Papers.arxiv_2212_07149.orthantQuadObj` belongs to $\mathcal{S}^{1,1}_{1, 2}$
(`μ = 1`, `L = 2`) with gradient `Papers.arxiv_2212_07149.orthantQuadGrad`. -/
theorem orthantQuad_isSmoothStronglyConvex :
    IsSmoothStronglyConvex 1 2 orthantQuadObj orthantQuadGrad := by
  rw [isSmoothStronglyConvex_iff]
  refine ⟨zero_le_one, zero_lt_two, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hbreg := orthantQuad_bregman_eq x (x + h)
    simp only [add_sub_cancel_left, PiLp.add_apply] at hbreg
    have hnn : 0 ≤ orthantQuadObj (x + h) - orthantQuadObj x - ⟪orthantQuadGrad x, h⟫_ℝ := by
      rw [hbreg]
      positivity
    have hub : orthantQuadObj (x + h) - orthantQuadObj x - ⟪orthantQuadGrad x, h⟫_ℝ ≤
        ‖h‖ ^ 2 := by
      rw [hbreg, euclideanSpace_fin2_norm_sq h]
      linarith [sq_nonneg (h 0)]
    simp only [innerSL_apply_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg hnn]
    calc orthantQuadObj (x + h) - orthantQuadObj x - ⟪orthantQuadGrad x, h⟫_ℝ
        ≤ ‖h‖ ^ 2 := hub
      _ = ‖h‖ * ‖h‖ := sq ‖h‖
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · have hbreg := orthantQuad_bregman_eq x y
    have hnorm := euclideanSpace_fin2_norm_sq (y - x)
    simp only [PiLp.sub_apply] at hnorm
    linarith [sq_nonneg (y 1 - x 1)]
  · have hbreg := orthantQuad_bregman_eq x y
    have hnorm := euclideanSpace_fin2_norm_sq (y - x)
    simp only [PiLp.sub_apply] at hnorm
    linarith [sq_nonneg (y 0 - x 0)]

/-- `Papers.arxiv_2212_07149.nonposOrthantFin2` is nonempty, closed, and convex, and its
characteristic indicator belongs to $\Gamma_0$. -/
theorem orthantQuad_isProperClosedConvex_charIndicator :
    nonposOrthantFin2.Nonempty ∧ IsClosed nonposOrthantFin2 ∧ Convex ℝ nonposOrthantFin2 ∧
      IsProperClosedConvex (VariationalAnalysis.charIndicator nonposOrthantFin2) := by
  have hne : nonposOrthantFin2.Nonempty := ⟨0, by simp [nonposOrthantFin2_def]⟩
  have hcl : IsClosed nonposOrthantFin2 := by
    have heq : nonposOrthantFin2 = {x | x 0 ≤ 0} ∩ {x | x 1 ≤ 0} := by
      ext x
      simp [nonposOrthantFin2_def]
    rw [heq]
    exact (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hconv : Convex ℝ nonposOrthantFin2 := by
    intro x hx y hy u v hu hv _
    rw [mem_nonposOrthantFin2_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx.1)
        (mul_nonpos_of_nonneg_of_nonpos hv hy.1),
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx.2)
        (mul_nonpos_of_nonneg_of_nonpos hv hy.2)⟩
  exact ⟨hne, hcl, hconv, isProperClosedConvex_charIndicator hne hcl hconv⟩

/-- The origin `0` is the unique global minimizer of `orthantQuadObj` plus the indicator of
`nonposOrthantFin2`. -/
theorem orthantQuad_compositeOptSet_eq_singleton :
    compositeOptSet orthantQuadObj (VariationalAnalysis.charIndicator nonposOrthantFin2) =
      {0} := by
  set g := VariationalAnalysis.charIndicator nonposOrthantFin2
  have hg := orthantQuad_isProperClosedConvex_charIndicator.2.2.2
  have h0_mem_set : (0 : EuclideanSpace ℝ (Fin 2)) ∈ nonposOrthantFin2 := by
    simp [nonposOrthantFin2_def]
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ compositeOptSet orthantQuadObj g := by
    rw [mem_compositeOptSet_iff, isMinOn_univ_iff]
    intro z
    by_cases hz : z ∈ nonposOrthantFin2
    · rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
      dsimp only [g]
      rw [VariationalAnalysis.charIndicator_of_mem h0_mem_set,
        VariationalAnalysis.charIndicator_of_mem hz, add_zero, add_zero, EReal.coe_le_coe_iff,
        orthantQuadObj_def, orthantQuadObj_def]
      obtain ⟨hz0, hz1⟩ := mem_nonposOrthantFin2_iff.mp hz
      simp only [PiLp.zero_apply]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    · rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
      dsimp only [g]
      rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.coe_add_top]
      exact le_top
  ext y
  simp only [mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h0_opt⟩
  have hy_top : g y ≠ ⊤ := apply_ne_top_of_mem_compositeOptSet hg.isProper hy
  have hy_set : y ∈ nonposOrthantFin2 := by
    by_contra hnot
    exact hy_top (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hle := isMinOn_univ_iff.mp (mem_compositeOptSet_iff.mp hy) 0
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def] at hle
  dsimp only [g] at hle
  rw [VariationalAnalysis.charIndicator_of_mem hy_set,
    VariationalAnalysis.charIndicator_of_mem h0_mem_set, add_zero, add_zero,
    EReal.coe_le_coe_iff, orthantQuadObj_def, orthantQuadObj_def] at hle
  simp only [PiLp.zero_apply] at hle
  obtain ⟨hy0, hy1⟩ := mem_nonposOrthantFin2_iff.mp hy_set
  have hy0_eq : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hy1_eq : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  ext i
  fin_cases i
  · exact hy0_eq
  · exact hy1_eq

/-- Joint intended-domain non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`: the non-isotropic
strongly convex quadratic `orthantQuadObj` (`μ = 1`, `L = 2`, `0 < μ < L`), nonsmooth indicator
`g = VariationalAnalysis.charIndicator nonposOrthantFin2`, unique boundary minimizer `xStar = 0`,
initial point `x₀ = WithLp.toLp 2 ![-2, -2]`, and concrete schedule
`b k = ((k : ℝ) + 1) / 4`, `B k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8`, `a k = ((k : ℝ) + 1) ^ 2 / 64`
simultaneously satisfy all standing and theorem hypotheses of composite model regularity,
proximal-gradient norm monotonicity, refined descent, sublinear proximal-gradient norm
minimization, and accelerated proximal-gradient convergence, with active boundary constraint
`orthantQuadGrad 0 ≠ 0` and nontrivial initial gradient mapping
`TauCeti.gradMapping orthantQuadGrad g (1 / 2).toNNReal x₀ ≠ 0`. -/
theorem orthantQuad_joint_nonvacuity :
    let μ : ℝ := 1
    let L : ℝ := 2
    let g : EuclideanSpace ℝ (Fin 2) → EReal :=
      VariationalAnalysis.charIndicator nonposOrthantFin2
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / 4
    let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 8
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 / 64
    0 < μ ∧ μ < L ∧
      IsSmoothStronglyConvex μ L orthantQuadObj orthantQuadGrad ∧
      IsProperClosedConvex g ∧
      compositeOptSet orthantQuadObj g = {xStar} ∧
      xStar ∈ compositeOptSet orthantQuadObj g ∧
      x₀ ∈ nonposOrthantFin2 ∧
      g x₀ ≠ ⊤ ∧
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.erealCompositeObj orthantQuadObj g) x₀).Nonempty ∧
      orthantQuadGrad xStar ≠ 0 ∧
      TauCeti.gradMapping orthantQuadGrad g (1 / L).toNNReal x₀ ≠ 0 ∧
      (∀ k, 0 < B k) ∧
      StrictMono B ∧
      b 0 = B 0 ∧
      b 0 ≤ 1 ∧
      (∀ k ≥ 1, b k = B k - B (k - 1)) ∧
      (∀ k, 0 < b k) ∧
      (∀ k, 0 < a k) ∧
      (∀ k ≥ 1, a k ≤ (B k - b k ^ 2) / (2 * L)) ∧
      (∀ k ≥ 1,
        TauCeti.compositeObj orthantQuadObj g (apgY L orthantQuadGrad g b B x₀ k) -
            compositeOptVal orthantQuadObj g ≤
          8 * apgInitConst L orthantQuadObj orthantQuadGrad g a b B x₀ xStar /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) ∧
        (Finset.Iic k).inf' Finset.nonempty_Iic
            (fun i ↦ ‖TauCeti.gradMapping orthantQuadGrad g (1 / L).toNNReal
              (apgX L orthantQuadGrad g b B x₀ i)‖ ^ 2) ≤
          192 * L * apgInitConst L orthantQuadObj orthantQuadGrad g a b B x₀ xStar /
            (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by
  intro μ L g xStar x₀ b B a
  have hf : IsSmoothStronglyConvex μ L orthantQuadObj orthantQuadGrad :=
    orthantQuad_isSmoothStronglyConvex
  have hg : IsProperClosedConvex g := orthantQuad_isProperClosedConvex_charIndicator.2.2.2
  have hopt_eq : compositeOptSet orthantQuadObj g = {xStar} :=
    orthantQuad_compositeOptSet_eq_singleton
  have hxStar : xStar ∈ compositeOptSet orthantQuadObj g := by
    rw [hopt_eq]
    exact mem_singleton xStar
  have hx₀_mem : x₀ ∈ nonposOrthantFin2 := by
    rw [mem_nonposOrthantFin2_iff]
    simp [x₀]
  have hx₀_top : g x₀ ≠ ⊤ := by
    dsimp only [g]
    rw [VariationalAnalysis.charIndicator_of_mem hx₀_mem]
    exact EReal.coe_ne_top 0
  have hsub_ne : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.erealCompositeObj orthantQuadObj g) x₀).Nonempty := by
    refine ⟨orthantQuadGrad x₀, ?_⟩
    rw [mem_subdifferential_erealCompositeObj_iff hf.convexOn hf.hasFDerivAt
      hg.isProper hg.convex_epigraph, sub_self]
    dsimp only [g]
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨hx₀_mem, fun _ _ ↦ ?_⟩
    simp
  have hgrad0_ne : orthantQuadGrad xStar ≠ 0 := by
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xStar, orthantQuadGrad_def] at hc
  have hG0_ne : TauCeti.gradMapping orthantQuadGrad g (1 / L).toNNReal x₀ ≠ 0 := by
    intro hG0
    have hx₀_opt : x₀ ∈ compositeOptSet orthantQuadObj g :=
      (mem_compositeOptSet_iff_gradMapping_eq_zero hg (by norm_num [L])
        hf.convexOn hf.hasFDerivAt x₀).mpr hG0
    rw [hopt_eq, mem_singleton_iff] at hx₀_opt
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₀_opt
    simp [x₀, xStar] at hc
  have hb_succ : ∀ k ≥ 1, b k = B k - B (k - 1) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
    dsimp only [b, B]
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have hb0 : b 0 = B 0 := by norm_num [b, B]
  have ha_all : ∀ k : ℕ, a k = ((k : ℝ) + 1) ^ 2 / (32 * L) := fun k ↦ by
    dsimp only [a, L]
    ring
  obtain ⟨_, _, hB_pos, hb0_le, _, ha_le⟩ :=
    apg_concrete_params_spec (by norm_num [L] : 0 < L) hb0 hb_succ
      (fun k _ ↦ rfl) (fun k _ ↦ rfl) (fun k _ ↦ ha_all k)
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [B]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by dsimp only [b]; positivity
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
  refine ⟨by norm_num [μ], by norm_num [μ, L], hf, hg, hopt_eq, hxStar, hx₀_mem, hx₀_top,
    hsub_ne, hgrad0_ne, hG0_ne, hB_pos, hB_mono, hb0, hb0_le, hb_succ, hb_pos, ha_pos, ha_le,
    fun k hk ↦ ⟨?_, ?_⟩⟩
  · exact apg_concrete_suboptimality_le hf hg hxStar hb0 hb_succ (ha_pos 0).le
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i _ ↦ ha_all i) x₀ hk
  · exact apg_concrete_min_gradMapping_sq_le_two_mul_add_three hf hg hxStar hb0 hb_succ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_all x₀ hk

end OrthantQuadBenchmark

end Papers.arxiv_2212_07149
