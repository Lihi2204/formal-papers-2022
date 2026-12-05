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

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Potential-Based Sublinear Convergence of Proximal Gradient Descent

This module formalizes the constant-step proximal gradient descent potential analysis of Beier Chen
and Hui Zhang, *On proximal gradient mapping and its minimization in norm via potential
function-based acceleration* (`arXiv:2212.07149v1`), on real Hilbert spaces `H`. Combining the
norm monotonicity and refined two-point descent properties of the proximal-gradient mapping
established in `Papers.arxiv_2212_07149.ProximalMapping`, it proves:

1. **Monotonicity of the constant-step potential $\mathcal{C}_k$**: for step sizes
   $t_k \equiv \eta / L$ with $0 < \eta \le 1$, the potential sequence
   $\mathcal{C}_k := \frac{\eta}{L} k \|\mathcal{G}(x^k, \eta / L)\|^2 + \varphi(x^k) -
   \bar{\varphi}$ is nonincreasing in $\overline{\mathbb{R}}$ for all $k \ge 0$ from any initial
   point $x^0 \in H$, and nonincreasing in $\mathbb{R}$ for all $k \ge 1$ (and from $k = 0$
   whenever $x^0 \in \mathrm{dom}(g)$).
2. **Sublinear norm convergence of the proximal-gradient mapping**: when the optimal solution set
   $X^*$ is nonempty, $\frac{\eta k}{L} \|\mathcal{G}(x^k, \eta / L)\|^2 \le \varphi(x^0) -
   \bar{\varphi}$ holds for all $k \ge 0$ (yielding $\|\mathcal{G}(x^k, \eta / L)\|^2 \le
   \frac{L(\varphi(x^0) - \bar{\varphi})}{\eta k}$ and $\|\mathcal{G}(x^k, \eta / L)\| \le
   \sqrt{\frac{L(\varphi(x^0) - \bar{\varphi})}{\eta k}}$ for $k \ge 1$, together with the tighter
   all-$k$ bound $\|\mathcal{G}(x^k, \eta / L)\|^2 \le
   \frac{2L(\varphi(x^0) - \bar{\varphi})}{\eta(2k + 1)}$ when $g(x^0) \ne \top$).
3. **Counterexample to the unsquared rate display**: an explicit strongly convex smooth quadratic
   problem on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) satisfying all composite model and
   step-size assumptions for which $\frac{L(\varphi(x^0) - \bar{\varphi})}{\eta k} <
   \|\mathcal{G}(x^k, \eta / L)\|$ at $k = 1$.

## Main declarations

* `Papers.arxiv_2212_07149.pgdPotentialEReal`, `Papers.arxiv_2212_07149.pgdPotential`,
  `Papers.arxiv_2212_07149.pgdPotentialEReal_eq_coe_of_ne_top`,
  `Papers.arxiv_2212_07149.pgdPotentialEReal_eq_coe_of_one_le`:
  extended-real and real constant-step proximal-gradient potential functions $\mathcal{C}_k$ and
  their agreement on $\mathrm{dom}(g)$ and for $k \ge 1$.
* `Papers.arxiv_2212_07149.pgdPotentialEReal_succ_le`,
  `Papers.arxiv_2212_07149.pgdPotentialEReal_antitone`,
  `Papers.arxiv_2212_07149.pgdPotential_succ_le`,
  `Papers.arxiv_2212_07149.pgdPotential_succ_le_of_one_le`:
  single-step decrease and antitonicity of $\mathcal{C}_k$.
* `Papers.arxiv_2212_07149.pgd_ereal_mul_norm_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.pgd_antitone_and_ereal_rate`,
  `Papers.arxiv_2212_07149.pgd_mul_norm_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.pgd_norm_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.pgd_norm_gradMapping_le_sqrt`,
  `Papers.arxiv_2212_07149.pgd_norm_gradMapping_sq_le_two_mul_add_one`:
  repaired sublinear convergence bounds for $\|\mathcal{G}(x^k, \eta / L)\|^2$ and
  $\|\mathcal{G}(x^k, \eta / L)\|$.
* `Papers.arxiv_2212_07149.exists_pgd_unsquared_rate_counterexample`:
  concrete quadratic counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) refuting the
  unsquared rate inequality at $k = 1$.

## Source correspondence

Read against `main.tex` (`arXiv:2212.07149v1`):

* `\label{MNG}` (with `\label{assum1}` and `\label{eq:PGMM}`):
  `Papers.arxiv_2212_07149.pgdPotentialEReal`, `Papers.arxiv_2212_07149.pgdPotential`,
  `Papers.arxiv_2212_07149.pgdPotentialEReal_succ_le`,
  `Papers.arxiv_2212_07149.pgdPotentialEReal_antitone`,
  `Papers.arxiv_2212_07149.pgdPotential_succ_le`,
  `Papers.arxiv_2212_07149.pgdPotential_succ_le_of_one_le`,
  `Papers.arxiv_2212_07149.pgd_ereal_mul_norm_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.pgd_antitone_and_ereal_rate`,
  `Papers.arxiv_2212_07149.pgd_mul_norm_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.pgd_norm_gradMapping_sq_le`,
  `Papers.arxiv_2212_07149.pgd_norm_gradMapping_le_sqrt`,
  `Papers.arxiv_2212_07149.pgd_norm_gradMapping_sq_le_two_mul_add_one`,
  `Papers.arxiv_2212_07149.exists_pgd_unsquared_rate_counterexample`.

## Formalization notes

In `arXiv:2212.07149v1`, the displayed rate on line 407 of `\label{MNG}` writes
$\|\mathcal{G}(x^k, \eta / L)\| \le \frac{L(\varphi(x^0) - \bar{\varphi})}{\eta k}$ for all
$k \ge 0$, omitting the exponent $2$ on the left-hand side (or the square root on the right-hand
side) as well as division-by-zero protection at $k = 0$: the proof on lines 421–424 derives
$\frac{\eta k}{L} \|\mathcal{G}(x^k, \eta / L)\|^2 \le \varphi(x^0) - \bar{\varphi}$. For small
initial suboptimality $\varphi(x^0) - \bar{\varphi}$, the unsquared linear bound is strictly
smaller than $\|\mathcal{G}(x^k, \eta / L)\|$, as witnessed on `EuclideanSpace ℝ (Fin n)` at
$k = 1$ in `Papers.arxiv_2212_07149.exists_pgd_unsquared_rate_counterexample` ($0.01 < 0.05$). The
exact multiplicative inequality for all $k \ge 0$ (and arbitrary $x^0 \in H$) is formalized in
`Papers.arxiv_2212_07149.pgd_ereal_mul_norm_gradMapping_sq_le` and
`Papers.arxiv_2212_07149.pgd_mul_norm_gradMapping_sq_le`, the $k \ge 1$ squared and square-root
forms in `Papers.arxiv_2212_07149.pgd_norm_gradMapping_sq_le` and
`Papers.arxiv_2212_07149.pgd_norm_gradMapping_le_sqrt`, and the tighter all-$k$
$O(1 / (2k + 1))$ squared rate in
`Papers.arxiv_2212_07149.pgd_norm_gradMapping_sq_le_two_mul_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07149

open Set
open scoped InnerProductSpace NNReal

/-! ### Constant-step proximal-gradient potential function -/

section PotentialDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real constant-step proximal-gradient descent potential
$\mathcal{C}_k := \frac{\eta}{L} k \|\mathcal{G}(x^k, \eta / L)\|^2 + \varphi(x^k) -
\bar{\varphi}$ along the iterate sequence $x^{k+1} = x^k - (\eta / L) \mathcal{G}(x^k, \eta / L)$
starting from `x₀`. -/
noncomputable def pgdPotentialEReal (η L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (x₀ : H) (k : ℕ) : EReal :=
  (((η / L) * (k : ℝ) *
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 : ℝ) : EReal) +
    TauCeti.erealCompositeObj f g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) -
    (compositeOptVal f g : EReal)

/-- Defining formula for `Papers.arxiv_2212_07149.pgdPotentialEReal`. -/
theorem pgdPotentialEReal_def (η L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (x₀ : H) (k : ℕ) :
    pgdPotentialEReal η L f gradf g x₀ k =
      (((η / L) * (k : ℝ) *
          ‖TauCeti.gradMapping gradf g (η / L).toNNReal
            (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 : ℝ) : EReal) +
        TauCeti.erealCompositeObj f g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) -
        (compositeOptVal f g : EReal) := rfl

@[simp, grind =]
theorem pgdPotentialEReal_zero (η L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal) (x₀ : H) :
    pgdPotentialEReal η L f gradf g x₀ 0 =
      TauCeti.erealCompositeObj f g x₀ - (compositeOptVal f g : EReal) := by
  simp [pgdPotentialEReal_def]

/-- Real-valued constant-step proximal-gradient descent potential
$\mathcal{C}_k := \frac{\eta}{L} k \|\mathcal{G}(x^k, \eta / L)\|^2 + \varphi(x^k) -
\bar{\varphi}$ along $x^{k+1} = x^k - (\eta / L) \mathcal{G}(x^k, \eta / L)$. -/
noncomputable def pgdPotential (η L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (x₀ : H) (k : ℕ) : ℝ :=
  (η / L) * (k : ℝ) *
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 +
    TauCeti.compositeObj f g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) -
    compositeOptVal f g

/-- Defining formula for `Papers.arxiv_2212_07149.pgdPotential`. -/
theorem pgdPotential_def (η L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal)
    (x₀ : H) (k : ℕ) :
    pgdPotential η L f gradf g x₀ k =
      (η / L) * (k : ℝ) *
          ‖TauCeti.gradMapping gradf g (η / L).toNNReal
            (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 +
        TauCeti.compositeObj f g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) -
        compositeOptVal f g := rfl

@[simp, grind =]
theorem pgdPotential_zero (η L : ℝ) (f : H → ℝ) (gradf : H → H) (g : H → EReal) (x₀ : H) :
    pgdPotential η L f gradf g x₀ 0 =
      TauCeti.compositeObj f g x₀ - compositeOptVal f g := by
  simp [pgdPotential_def]

/-- When `g` is proper and the `k`-th proximal-gradient iterate lies in the effective domain
`g x_k ≠ ⊤`, `pgdPotentialEReal` coincides with the coercion of `pgdPotential` to `EReal`. -/
theorem pgdPotentialEReal_eq_coe_of_ne_top {η L : ℝ} {f : H → ℝ} {gradf : H → H}
    {g : H → EReal} {x₀ : H} {k : ℕ} (hg : TauCeti.IsProper g)
    (hk : g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) ≠ ⊤) :
    pgdPotentialEReal η L f gradf g x₀ k = (pgdPotential η L f gradf g x₀ k : EReal) := by
  rw [pgdPotentialEReal_def, pgdPotential_def,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.ne_bot _) hk,
    ← EReal.coe_add, ← EReal.coe_sub]

end PotentialDefs

/-! ### Potential monotonicity and repaired sublinear rate bounds -/

section PGDConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `g ∈ Γ₀(H)`, `0 < η`, `0 < L`, and every iterate index `1 ≤ k`, `pgdPotentialEReal`
coincides with `(pgdPotential η L f gradf g x₀ k : EReal)` from any initial point `x₀ : H`. -/
theorem pgdPotentialEReal_eq_coe_of_one_le {η L : ℝ} {f : H → ℝ} {gradf : H → H}
    {g : H → EReal} (hg : IsProperClosedConvex g) (hη0 : 0 < η) (hL : 0 < L)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    pgdPotentialEReal η L f gradf g x₀ k = (pgdPotential η L f gradf g x₀ k : EReal) := by
  have hγ : 0 < (η / L).toNNReal := Real.toNNReal_pos.mpr (div_pos hη0 hL)
  exact pgdPotentialEReal_eq_coe_of_ne_top hg.isProper
    (TauCeti.apply_proxGradIter_ne_top gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph hγ x₀ hk)

/-- Effective-domain preservation across all `k : ℕ` whenever `g x₀ ≠ ⊤`. -/
private lemma apply_proxGradIter_ne_top_of_ne_top {η L : ℝ} (gradf : H → H) {g : H → EReal}
    (hg : IsProperClosedConvex g) (hη0 : 0 < η) (hL : 0 < L) {x₀ : H} (hx₀ : g x₀ ≠ ⊤)
    (k : ℕ) :
    g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) ≠ ⊤ := by
  cases k with
  | zero => simpa using hx₀
  | succ m =>
    exact TauCeti.apply_proxGradIter_ne_top gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph (Real.toNNReal_pos.mpr (div_pos hη0 hL)) x₀ (Nat.succ_pos m)

/-- Real single-step decrease `pgdPotential ... (k + 1) ≤ pgdPotential ... k` whenever the `k`-th
iterate belongs to the effective domain `g x_k ≠ ⊤`. -/
private lemma pgdPotential_succ_le_of_iter_ne_top {μ L η : ℝ} {f : H → ℝ} {gradf : H → H}
    {g : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hη0 : 0 < η) (hη1 : η ≤ 1) {x₀ : H} {k : ℕ}
    (hxk : g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) ≠ ⊤) :
    pgdPotential η L f gradf g x₀ (k + 1) ≤ pgdPotential η L f gradf g x₀ k := by
  have hL : 0 < L := hf.pos_lip
  have ht : 0 < η / L := div_pos hη0 hL
  have ht1 : η / L ≤ 1 / L := div_le_div_of_nonneg_right hη1 hL.le
  have ht2 : η / L ≤ 2 / L := div_le_div_of_nonneg_right (by linarith) hL.le
  set xk := TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k
  set xk1 := TauCeti.proxGradStep gradf g (η / L).toNNReal xk
  have hdesc := refined_descent_compositeObj_of_isSmoothConvex hf.isSmoothConvex hg ht ht1 hxk
  have hmono := norm_gradMapping_proxGradStep_le_of_isSmoothConvex hf.isSmoothConvex hg ht ht2 xk
  have hsq : ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk1‖ ^ 2 ≤
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmono 2
  rw [pgdPotential_def, pgdPotential_def, TauCeti.proxGradIter_succ]
  change (η / L) * ((k + 1 : ℕ) : ℝ) *
        ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk1‖ ^ 2 +
      TauCeti.compositeObj f g xk1 - compositeOptVal f g ≤
    (η / L) * (k : ℝ) * ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 +
      TauCeti.compositeObj f g xk - compositeOptVal f g
  push_cast
  have hdiff_le : (η / L) * ((k : ℝ) + 1 / 2) *
      (‖TauCeti.gradMapping gradf g (η / L).toNNReal xk1‖ ^ 2 -
        ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsq)
  linarith

/-- Single-step monotonicity $\mathcal{C}_{k+1} \le \mathcal{C}_k$ of the extended-real
constant-step proximal-gradient potential for `f ∈ S^{1,1}_{μ, L}`, `g ∈ Γ₀(H)`, `0 < η ≤ 1`,
arbitrary initial point `x₀ : H`, and all `k : ℕ`. -/
theorem pgdPotentialEReal_succ_le {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (x₀ : H) (k : ℕ) :
    pgdPotentialEReal η L f gradf g x₀ (k + 1) ≤ pgdPotentialEReal η L f gradf g x₀ k := by
  rcases eq_or_ne (g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)) ⊤ with htop | hne_top
  · rw [pgdPotentialEReal_def η L f gradf g x₀ k, TauCeti.erealCompositeObj_eq_top_iff.mpr htop,
      EReal.coe_add_top, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
    exact le_top
  · rw [pgdPotentialEReal_eq_coe_of_one_le hg hη0 hf.pos_lip x₀ (Nat.succ_pos k),
      pgdPotentialEReal_eq_coe_of_ne_top hg.isProper hne_top, EReal.coe_le_coe_iff]
    exact pgdPotential_succ_le_of_iter_ne_top hf hg hη0 hη1 hne_top

/-- Antitonicity of `pgdPotentialEReal η L f gradf g x₀` on `ℕ` for `f ∈ S^{1,1}_{μ, L}`,
`g ∈ Γ₀(H)`, `0 < η ≤ 1`, and any initial point `x₀ : H`. -/
theorem pgdPotentialEReal_antitone {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (x₀ : H) :
    Antitone (pgdPotentialEReal η L f gradf g x₀) :=
  antitone_nat_of_succ_le (pgdPotentialEReal_succ_le hf hg hη0 hη1 x₀)

/-- Real-valued single-step potential decrease `pgdPotential ... (k + 1) ≤ pgdPotential ... k`
for all `k : ℕ` whenever `g x₀ ≠ ⊤`. -/
theorem pgdPotential_succ_le {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hη0 : 0 < η) (hη1 : η ≤ 1) {x₀ : H} (hx₀ : g x₀ ≠ ⊤) (k : ℕ) :
    pgdPotential η L f gradf g x₀ (k + 1) ≤ pgdPotential η L f gradf g x₀ k :=
  pgdPotential_succ_le_of_iter_ne_top hf hg hη0 hη1
    (apply_proxGradIter_ne_top_of_ne_top gradf hg hη0 hf.pos_lip hx₀ k)

/-- Real-valued single-step potential decrease `pgdPotential ... (k + 1) ≤ pgdPotential ... k`
from an arbitrary initial point `x₀ : H` for every `1 ≤ k`. -/
theorem pgdPotential_succ_le_of_one_le {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    pgdPotential η L f gradf g x₀ (k + 1) ≤ pgdPotential η L f gradf g x₀ k :=
  pgdPotential_succ_le_of_iter_ne_top hf hg hη0 hη1
    (TauCeti.apply_proxGradIter_ne_top gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph (Real.toNNReal_pos.mpr (div_pos hη0 hf.pos_lip)) x₀ hk)

/-- Real-valued multiplicative sublinear convergence bound
`((η * k) / L) * ‖G(x^k, η / L)‖^2 ≤ φ(x^0) - φ̄` for constant-step proximal gradient descent
from `x₀` with `g x₀ ≠ ⊤` and all `k : ℕ`. -/
theorem pgd_mul_norm_gradMapping_sq_le {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hX : (compositeOptSet f g).Nonempty) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {x₀ : H} (hx₀ : g x₀ ≠ ⊤) (k : ℕ) :
    (η * (k : ℝ) / L) *
        ‖TauCeti.gradMapping gradf g (η / L).toNNReal
          (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 ≤
      TauCeti.compositeObj f g x₀ - compositeOptVal f g := by
  have hpot : pgdPotential η L f gradf g x₀ k ≤ pgdPotential η L f gradf g x₀ 0 :=
    antitone_nat_of_succ_le (pgdPotential_succ_le hf hg hη0 hη1 hx₀) (Nat.zero_le k)
  rw [pgdPotential_def, pgdPotential_zero] at hpot
  have hxk : g (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k) ≠ ⊤ :=
    apply_proxGradIter_ne_top_of_ne_top gradf hg hη0 hf.pos_lip hx₀ k
  have hopt_le := compositeOptVal_le_compositeObj hg.isProper hX hxk
  have hcoeff : η * (k : ℝ) / L = (η / L) * (k : ℝ) := by ring
  rw [hcoeff]
  linarith

/-- Extended-real multiplicative sublinear convergence bound
`(((η * k / L) * ‖G(x^k, η / L)‖^2 : ℝ) : EReal) ≤ φ(x^0) - φ̄`, valid unconditionally for any
initial point `x₀ : H` and all `k : ℕ` under the composite model assumptions and `0 < η ≤ 1`. -/
theorem pgd_ereal_mul_norm_gradMapping_sq_le {μ L η : ℝ} {f : H → ℝ} {gradf : H → H}
    {g : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hX : (compositeOptSet f g).Nonempty) (hη0 : 0 < η) (hη1 : η ≤ 1) (x₀ : H) (k : ℕ) :
    (((η * (k : ℝ) / L) *
        ‖TauCeti.gradMapping gradf g (η / L).toNNReal
          (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 : ℝ) : EReal) ≤
      TauCeti.erealCompositeObj f g x₀ - (compositeOptVal f g : EReal) := by
  rcases eq_or_ne (g x₀) ⊤ with hx₀ | hx₀
  · rw [TauCeti.erealCompositeObj_eq_top_iff.mpr hx₀, sub_eq_add_neg, ← EReal.coe_neg,
      EReal.top_add_coe]
    exact le_top
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.isProper.ne_bot x₀) hx₀,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact pgd_mul_norm_gradMapping_sq_le hf hg hX hη0 hη1 hx₀ k

/-- Potential antitonicity and extended-real sublinear norm convergence of constant-step proximal
gradient descent (`0 < η ≤ 1`) from an arbitrary initial point `x₀ : H`. -/
theorem pgd_antitone_and_ereal_rate {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hX : (compositeOptSet f g).Nonempty) (hη0 : 0 < η) (hη1 : η ≤ 1) (x₀ : H) :
    Antitone (pgdPotentialEReal η L f gradf g x₀) ∧
      ∀ k : ℕ,
        (((η * (k : ℝ) / L) *
            ‖TauCeti.gradMapping gradf g (η / L).toNNReal
              (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 : ℝ) : EReal) ≤
          TauCeti.erealCompositeObj f g x₀ - (compositeOptVal f g : EReal) :=
  ⟨pgdPotentialEReal_antitone hf hg hη0 hη1 x₀,
    pgd_ereal_mul_norm_gradMapping_sq_le hf hg hX hη0 hη1 x₀⟩

/-- Repaired $O(1 / k)$ squared proximal-gradient mapping norm bound
`‖G(x^k, η / L)‖^2 ≤ L * (φ(x^0) - φ̄) / (η * k)` for `g x₀ ≠ ⊤` and `1 ≤ k`. -/
theorem pgd_norm_gradMapping_sq_le {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hX : (compositeOptSet f g).Nonempty) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {x₀ : H} (hx₀ : g x₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 ≤
      L * (TauCeti.compositeObj f g x₀ - compositeOptVal f g) / (η * (k : ℝ)) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
  have hbase := pgd_mul_norm_gradMapping_sq_le hf hg hX hη0 hη1 hx₀ k
  have hmul := mul_le_mul_of_nonneg_left hbase hL.le
  have hlhs : L * ((η * (k : ℝ) / L) *
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2) =
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 * (η * (k : ℝ)) := by
    field_simp
  rw [le_div_iff₀ (mul_pos hη0 hk_pos)]
  linarith

/-- Repaired $O(1 / \sqrt{k})$ proximal-gradient mapping norm bound
`‖G(x^k, η / L)‖ ≤ √(L * (φ(x^0) - φ̄) / (η * k))` for `g x₀ ≠ ⊤` and `1 ≤ k`. -/
theorem pgd_norm_gradMapping_le_sqrt {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hX : (compositeOptSet f g).Nonempty) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {x₀ : H} (hx₀ : g x₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ≤
      Real.sqrt (L * (TauCeti.compositeObj f g x₀ - compositeOptVal f g) / (η * (k : ℝ))) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (pgd_norm_gradMapping_sq_le hf hg hX hη0 hη1 hx₀ hk)

/-- Tighter $O(1 / (2k + 1))$ squared proximal-gradient mapping norm bound
`‖G(x^k, η / L)‖^2 ≤ 2 * L * (φ(x^0) - φ̄) / (η * (2 * k + 1))`, valid for every `k : ℕ`
(including `k = 0`) whenever `g x₀ ≠ ⊤`. -/
theorem pgd_norm_gradMapping_sq_le_two_mul_add_one {μ L η : ℝ} {f : H → ℝ} {gradf : H → H}
    {g : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hX : (compositeOptSet f g).Nonempty) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {x₀ : H} (hx₀ : g x₀ ≠ ⊤) (k : ℕ) :
    ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k)‖ ^ 2 ≤
      2 * L * (TauCeti.compositeObj f g x₀ - compositeOptVal f g) /
        (η * (2 * (k : ℝ) + 1)) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have ht : 0 < η / L := div_pos hη0 hL
  have ht1 : η / L ≤ 1 / L := div_le_div_of_nonneg_right hη1 hL.le
  set xk := TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ k
  have hxk : g xk ≠ ⊤ := apply_proxGradIter_ne_top_of_ne_top gradf hg hη0 hL hx₀ k
  have hxk1 : g (TauCeti.proxGradStep gradf g (η / L).toNNReal xk) ≠ ⊤ :=
    TauCeti.apply_proxGradStep_ne_top gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph (Real.toNNReal_pos.mpr ht) xk
  have hpot : pgdPotential η L f gradf g x₀ k ≤ pgdPotential η L f gradf g x₀ 0 :=
    antitone_nat_of_succ_le (pgdPotential_succ_le hf hg hη0 hη1 hx₀) (Nat.zero_le k)
  rw [pgdPotential_def, pgdPotential_zero] at hpot
  have hdesc := refined_descent_compositeObj_of_isSmoothConvex hf.isSmoothConvex hg ht ht1 hxk
  have hopt1 := compositeOptVal_le_compositeObj hg.isProper hX hxk1
  have hdrop : 0 ≤ (η / L) / 2 *
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal
        (TauCeti.proxGradStep gradf g (η / L).toNNReal xk)‖ ^ 2 := by positivity
  have hcomb : (η * (2 * (k : ℝ) + 1) / (2 * L)) *
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 ≤
      TauCeti.compositeObj f g x₀ - compositeOptVal f g := by
    have hid : (η / L) * (k : ℝ) * ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 +
        (η / L) / 2 * ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 =
        (η * (2 * (k : ℝ) + 1) / (2 * L)) *
          ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 := by
      field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * L)
  have hlhs : 2 * L * ((η * (2 * (k : ℝ) + 1) / (2 * L)) *
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2) =
      ‖TauCeti.gradMapping gradf g (η / L).toNNReal xk‖ ^ 2 *
        (η * (2 * (k : ℝ) + 1)) := by
    field_simp
  rw [le_div_iff₀ (mul_pos hη0 (by positivity))]
  linarith

end PGDConvergence

/-! ### Counterexample to the unsquared sublinear rate bound -/

section Counterexample

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) demonstrating that the
unsquared sublinear bound `‖G(x^k, η / L)‖ ≤ L * (φ(x^0) - φ̄) / (η * k)` fails under all
composite model and step-size hypotheses: for `μ = 1 / 2`, `L = 1`, `f(x) = (1 / 2) ‖x‖^2`,
`gradf = id`, `g = 0`, `η = 1 / 2`, `x₀ = (1 / 10) • e₀`, and `k = 1`, the unsquared bound
evaluates to `1 / 100` whereas `‖G(x^1, η / L)‖ = 1 / 20`. -/
theorem exists_pgd_unsquared_rate_counterexample (n : ℕ) [NeZero n] :
    let μ : ℝ := 1 / 2
    let L : ℝ := 1
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := id
    let g : EuclideanSpace ℝ (Fin n) → EReal := 0
    let η : ℝ := 1 / 2
    let x₀ : EuclideanSpace ℝ (Fin n) := (1 / 10 : ℝ) • EuclideanSpace.single 0 1
    IsSmoothStronglyConvex μ L f gradf ∧
      IsProperClosedConvex g ∧
      (compositeOptSet f g).Nonempty ∧
      0 < η ∧ η ≤ 1 ∧ g x₀ ≠ ⊤ ∧
      L * (TauCeti.compositeObj f g x₀ - compositeOptVal f g) / (η * (1 : ℝ)) <
        ‖TauCeti.gradMapping gradf g (η / L).toNNReal
          (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ 1)‖ := by
  intro μ L f gradf g η x₀
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ (gradf x)) x := fun x ↦ by
    have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine hq.congr_fderiv ?_
    ext v
    simp only [gradf, id_eq, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  have hf_sc : IsSmoothStronglyConvex μ L f gradf := by
    rw [isSmoothStronglyConvex_iff]
    refine ⟨by norm_num [μ], by norm_num [L], hd, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
      have hnn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
      dsimp only [f, gradf, id_eq, μ]
      linarith
    · have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
      dsimp only [f, gradf, id_eq, L]
      linarith
  have hg_pcc : IsProperClosedConvex g := isProperClosedConvex_zero
  have h0_opt : (0 : EuclideanSpace ℝ (Fin n)) ∈ compositeOptSet f g := by
    rw [mem_compositeOptSet_iff, isMinOn_univ_iff]
    intro z
    dsimp only [g]
    rw [TauCeti.erealCompositeObj_zero_right, TauCeti.erealCompositeObj_zero_right,
      EReal.coe_le_coe_iff]
    dsimp only [f]
    rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hopt_val : compositeOptVal f g = 0 := by
    rw [compositeOptVal_eq_compositeObj hg_pcc.isProper h0_opt]
    simp [g, f]
  have he₀ : ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ = 1 := by simp
  have hx₀_norm : ‖x₀‖ = 1 / 10 := by
    dsimp only [x₀]
    rw [norm_smul, he₀]
    norm_num
  have hγ_pos : 0 < (η / L).toNNReal := by
    rw [Real.toNNReal_pos]
    norm_num [η, L]
  have hγ_coe : ((η / L).toNNReal : ℝ) = 1 / 2 := by
    rw [Real.coe_toNNReal _ (by norm_num [η, L])]
    norm_num [η, L]
  have hx₁ : TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ 1 = (1 / 2 : ℝ) • x₀ := by
    dsimp only [g]
    rw [TauCeti.proxGradIter_zero_regularizer_succ gradf _ x₀ 0, TauCeti.proxGradIter_zero,
      hγ_coe]
    dsimp only [gradf, id_eq]
    module
  have hG₁ : ‖TauCeti.gradMapping gradf g (η / L).toNNReal
      (TauCeti.proxGradIter gradf g (η / L).toNNReal x₀ 1)‖ = 1 / 20 := by
    rw [hx₁]
    dsimp only [g]
    rw [TauCeti.gradMapping_zero_regularizer gradf hγ_pos]
    dsimp only [gradf, id_eq]
    rw [norm_smul, hx₀_norm]
    norm_num
  have hlhs_val : L * (TauCeti.compositeObj f g x₀ - compositeOptVal f g) / (η * (1 : ℝ)) =
      1 / 100 := by
    rw [hopt_val]
    dsimp only [g]
    rw [TauCeti.compositeObj_zero_right]
    dsimp only [f, L, η]
    rw [hx₀_norm]
    norm_num
  refine ⟨hf_sc, hg_pcc, ⟨0, h0_opt⟩, by norm_num [η], by norm_num [η], by simp [g], ?_⟩
  rw [hlhs_val, hG₁]
  norm_num

end Counterexample

end Papers.arxiv_2212_07149
