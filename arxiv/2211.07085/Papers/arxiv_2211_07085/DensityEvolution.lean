module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07085.Defs

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Density Evolution in Degree-Degree Correlated LDPC Codes (`arXiv:2211.07085v2`)

Correlated density evolution recursions, classical independent edge-degree reduction, iteration
and parameter monotonicity, and asymptotic fixed-point limit equations for Hsiao-Wen Yu, Cheng-En
Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree Correlated Low-density
Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v2`), formalized under
standard Lean axioms.

## Main declarations

- **Recursions & independent reduction**: `alpha`, `beta`, `alpha_zero`, `beta_zero`, `beta_succ`,
  `alpha_succ`, `alpha_succ_eq_nonlinear_rec`, `gammaDeg`, `gamma`, `gamma_eq_one_sub`,
  `varExcessPoly`, `checkExcessPoly`, `avgAlpha`, `avgAlpha_zero`,
  `avgAlpha_independentProduct_succ`.
- **Bounds, monotonicity & fixed-point limits**: `alpha_nonneg`, `alpha_le_delta`, `beta_nonneg`,
  `beta_le_one`, `gammaDeg_nonneg`, `gammaDeg_le_one`, `gamma_nonneg`, `gamma_le_one`,
  `antitone_alpha`, `antitone_beta`, `monotone_gammaDeg`, `monotone_gamma`, `alphaLimit`,
  `gammaDegLimit`, `gammaLimit`, `tendsto_alpha_alphaLimit`, `tendsto_gammaDeg_gammaDegLimit`,
  `tendsto_gamma_gammaLimit`, `alphaLimit_eq`, `alpha_mono_delta`, `beta_mono_delta`,
  `gammaDeg_anti_delta`, `gamma_anti_delta`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`), Section I
(lines 506, 519), Section III (`\label{sec:correlatedLDPC}`, `\label{eq:andor1111c}` through
`\label{eq:andor8888}`), and Appendix B.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators Topology
open Filter Finset

/-! ### 1. Correlated Density Evolution Recursions and Independent Reduction -/

private noncomputable def varLin (B : BivariateEdgeEnsemble) (β : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ y ∈ B.checkDegs, β y * B.condCheckGivenVar x y

private noncomputable def checkLin (B : BivariateEdgeEnsemble) (α : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ x ∈ B.varDegs, α x * B.condVarGivenCheck x y

private noncomputable def betaStep (B : BivariateEdgeEnsemble) (α : ℕ → ℝ) (y : ℕ) : ℝ :=
  1 - (1 - checkLin B α y) ^ (y - 1)

/-- Probability $\alpha_x^{(i)}$ that the variable end of a randomly selected degree-`x` edge
remains undecoded after iteration `i` over a BEC with erasure probability `δ`. -/
noncomputable def alpha (B : BivariateEdgeEnsemble) (δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => δ
  | i + 1, x => δ * (varLin B (betaStep B (alpha B δ i)) x) ^ (x - 1)

/-- Probability $\beta_y^{(i)}$ that the check end of a randomly selected degree-`y` edge
remains undecoded after iteration `i` (with initial convention $\beta_y^{(0)} = 1$). -/
noncomputable def beta (B : BivariateEdgeEnsemble) (δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | i + 1, y => betaStep B (alpha B δ i) y

/-- Initial condition $\alpha_x^{(0)} = \delta$. -/
@[simp, grind =] theorem alpha_zero (B : BivariateEdgeEnsemble) (δ : ℝ) (x : ℕ) :
    alpha B δ 0 x = δ := by rfl

/-- Initial convention $\beta_y^{(0)} = 1$. -/
@[simp, grind =] theorem beta_zero (B : BivariateEdgeEnsemble) (δ : ℝ) (y : ℕ) :
    beta B δ 0 y = 1 := by rfl

/-- Check-node message recursion for $\beta_y^{(i+1)}$. -/
@[simp, grind =] theorem beta_succ (B : BivariateEdgeEnsemble) (δ : ℝ) (i y : ℕ) :
    beta B δ (i + 1) y =
      1 - (1 - ∑ x ∈ B.varDegs, alpha B δ i x * B.condVarGivenCheck x y) ^ (y - 1) := by rfl

/-- Variable-node message recursion for $\alpha_x^{(i+1)}$. -/
@[simp, grind =] theorem alpha_succ (B : BivariateEdgeEnsemble) (δ : ℝ) (i x : ℕ) :
    alpha B δ (i + 1) x =
      δ * (∑ y ∈ B.checkDegs, beta B δ (i + 1) y * B.condCheckGivenVar x y) ^ (x - 1) := by rfl

/-- Combined single-step nonlinear density evolution recursion for $\alpha_x^{(i+1)}$. -/
theorem alpha_succ_eq_nonlinear_rec (B : BivariateEdgeEnsemble) (δ : ℝ) (i x : ℕ) :
    alpha B δ (i + 1) x = δ * (∑ y ∈ B.checkDegs,
      (1 - (1 - ∑ x' ∈ B.varDegs, alpha B δ i x' * B.condVarGivenCheck x' y) ^ (y - 1)) *
        B.condCheckGivenVar x y) ^ (x - 1) := by rfl

/-- Probability $\gamma_x^{(i)}$ that a degree-`x` variable node is decoded after iteration `i`. -/
noncomputable def gammaDeg (B : BivariateEdgeEnsemble) (δ : ℝ) (i x : ℕ) : ℝ :=
  1 - δ * (∑ y ∈ B.checkDegs, beta B δ i y * B.condCheckGivenVar x y) ^ x
lemma gammaDeg_def (B : BivariateEdgeEnsemble) (δ : ℝ) : gammaDeg B δ = fun i x : ℕ ↦
    1 - δ * (∑ y ∈ B.checkDegs, beta B δ i y * B.condCheckGivenVar x y) ^ x := by rfl
@[simp, grind =] theorem gammaDeg_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (i x : ℕ) :
    gammaDeg B δ i x =
      1 - δ * (∑ y ∈ B.checkDegs, beta B δ i y * B.condCheckGivenVar x y) ^ x := by rfl

/-- Overall probability $\gamma^{(i)} = \sum_x \gamma_x^{(i)} p_X(x)$ of variable-node decoding. -/
noncomputable def gamma (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) : ℝ :=
  ∑ x ∈ B.varDegs, gammaDeg B δ i x * B.varNodeDist x
lemma gamma_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    gamma B δ = fun i : ℕ ↦ ∑ x ∈ B.varDegs, gammaDeg B δ i x * B.varNodeDist x := by rfl
@[simp, grind =] theorem gamma_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) :
    gamma B δ i = ∑ x ∈ B.varDegs, gammaDeg B δ i x * B.varNodeDist x := by rfl

/-- Expanded node-decoding probability formula for $\gamma^{(i)}$. -/
theorem gamma_eq_one_sub (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) :
    gamma B δ i = 1 - δ * ∑ x ∈ B.varDegs,
      (∑ y ∈ B.checkDegs, beta B δ i y * B.condCheckGivenVar x y) ^ x * B.varNodeDist x := by
  rw [gamma_apply]; simp_rw [gammaDeg_apply, sub_mul, one_mul, Finset.sum_sub_distrib,
    B.sum_varNodeDist, mul_assoc, ← Finset.mul_sum]

/-- Variable-end excess degree polynomial $\lambda(z) = \sum_x z^{x-1} p_{X_e}(x)$. -/
noncomputable def varExcessPoly (E : BipartiteLDPCEnsemble) (z : ℝ) : ℝ :=
  ∑ x ∈ E.varDegs, z ^ (x - 1) * E.varEdgeDegDist x
lemma varExcessPoly_def (E : BipartiteLDPCEnsemble) :
    varExcessPoly E = fun z : ℝ ↦ ∑ x ∈ E.varDegs, z ^ (x - 1) * E.varEdgeDegDist x := by rfl
@[simp, grind =] theorem varExcessPoly_apply (E : BipartiteLDPCEnsemble) (z : ℝ) :
    varExcessPoly E z = ∑ x ∈ E.varDegs, z ^ (x - 1) * E.varEdgeDegDist x := by rfl

/-- Check-end excess degree polynomial $\rho(z) = \sum_y z^{y-1} p_{Y_e}(y)$. -/
noncomputable def checkExcessPoly (E : BipartiteLDPCEnsemble) (z : ℝ) : ℝ :=
  ∑ y ∈ E.checkDegs, z ^ (y - 1) * E.checkEdgeDegDist y
lemma checkExcessPoly_def (E : BipartiteLDPCEnsemble) :
    checkExcessPoly E = fun z : ℝ ↦ ∑ y ∈ E.checkDegs, z ^ (y - 1) * E.checkEdgeDegDist y := by rfl
@[simp, grind =] theorem checkExcessPoly_apply (E : BipartiteLDPCEnsemble) (z : ℝ) :
    checkExcessPoly E z = ∑ y ∈ E.checkDegs, z ^ (y - 1) * E.checkEdgeDegDist y := by rfl

/-- Edge-averaged undecoded variable-stub probability $\alpha^{(i)} = \sum_x \alpha_x^{(i)} p_x$. -/
noncomputable def avgAlpha (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) : ℝ :=
  ∑ x ∈ B.varDegs, alpha B δ i x * B.varEdgeMarginal x
lemma avgAlpha_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    avgAlpha B δ = fun i : ℕ ↦ ∑ x ∈ B.varDegs, alpha B δ i x * B.varEdgeMarginal x := by rfl
@[simp, grind =] theorem avgAlpha_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) :
    avgAlpha B δ i = ∑ x ∈ B.varDegs, alpha B δ i x * B.varEdgeMarginal x := by rfl
/-- Initial edge-averaged undecoded probability $\alpha^{(0)} = \delta$. -/
@[grind =] theorem avgAlpha_zero (B : BivariateEdgeEnsemble) (δ : ℝ) :
    avgAlpha B δ 0 = δ := by
  rw [avgAlpha_apply]; simp_rw [alpha_zero, ← Finset.mul_sum, B.sum_varEdgeMarginal, mul_one]

/-- Under `BivariateEdgeEnsemble.independentProduct E`, correlated density evolution reduces to
$\alpha^{(i+1)} = \delta\, \lambda(1 - \rho(1 - \alpha^{(i)}))$. -/
theorem avgAlpha_independentProduct_succ (E : BipartiteLDPCEnsemble) (δ : ℝ) (i : ℕ) :
    avgAlpha (BivariateEdgeEnsemble.independentProduct E) δ (i + 1) = δ * varExcessPoly E
      (1 - checkExcessPoly E (1 - avgAlpha (BivariateEdgeEnsemble.independentProduct E) δ i)) := by
  have hmargX : ∀ x, (BivariateEdgeEnsemble.independentProduct E).varEdgeMarginal x =
      E.varEdgeDegDist x := fun x ↦ by
    simp_rw [BivariateEdgeEnsemble.varEdgeMarginal_apply,
      BivariateEdgeEnsemble.independentProduct_checkDegs,
      BivariateEdgeEnsemble.independentProduct_jointProb, ← Finset.mul_sum,
      E.sum_checkEdgeDegDist, mul_one]
  have hmargY : ∀ y, (BivariateEdgeEnsemble.independentProduct E).checkEdgeMarginal y =
      E.checkEdgeDegDist y := fun y ↦ by
    simp_rw [BivariateEdgeEnsemble.checkEdgeMarginal_apply,
      BivariateEdgeEnsemble.independentProduct_varDegs,
      BivariateEdgeEnsemble.independentProduct_jointProb, ← Finset.sum_mul,
      E.sum_varEdgeDegDist, one_mul]
  have hcheck : ∑ y ∈ E.checkDegs,
      beta (BivariateEdgeEnsemble.independentProduct E) δ (i + 1) y * E.checkEdgeDegDist y =
      1 - checkExcessPoly E (1 - avgAlpha (BivariateEdgeEnsemble.independentProduct E) δ i) := by
    have hterm : ∀ y ∈ E.checkDegs,
        beta (BivariateEdgeEnsemble.independentProduct E) δ (i + 1) y * E.checkEdgeDegDist y =
        (1 - (1 - avgAlpha (BivariateEdgeEnsemble.independentProduct E) δ i) ^ (y - 1)) *
          E.checkEdgeDegDist y := fun y _ ↦ by
      rcases eq_or_ne (E.checkEdgeDegDist y) 0 with hy0 | hy0
      · rw [hy0, mul_zero, mul_zero]
      · congr 1; rw [beta_succ, avgAlpha_apply]; congr 3; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [BivariateEdgeEnsemble.condVarGivenCheck_apply, hmargY y, hmargX x,
          BivariateEdgeEnsemble.independentProduct_jointProb, mul_div_cancel_right₀ _ hy0]
    rw [Finset.sum_congr rfl hterm]; simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib,
      E.sum_checkEdgeDegDist, checkExcessPoly_apply]
  rw [avgAlpha_apply, BivariateEdgeEnsemble.independentProduct_varDegs, varExcessPoly_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hmargX x]
  rcases eq_or_ne (E.varEdgeDegDist x) 0 with hx0 | hx0
  · rw [hx0, mul_zero, mul_zero, mul_zero]
  · rw [alpha_succ, ← mul_assoc, ← hcheck]; congr 3
    rw [BivariateEdgeEnsemble.independentProduct_checkDegs]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [BivariateEdgeEnsemble.condCheckGivenVar_apply, hmargX x,
      BivariateEdgeEnsemble.independentProduct_jointProb, mul_div_cancel_left₀ _ hx0]

/-! ### 2. Bounds, Monotonicity, and Asymptotic Fixed-Point Equations -/

private lemma checkLin_bounds (B : BivariateEdgeEnsemble) {α : ℕ → ℝ}
    (h0 : ∀ x ∈ B.varDegs, 0 ≤ α x) (h1 : ∀ x ∈ B.varDegs, α x ≤ 1) (y : ℕ) :
    0 ≤ checkLin B α y ∧ checkLin B α y ≤ 1 :=
  ⟨Finset.sum_nonneg fun x hx ↦ mul_nonneg (h0 x hx) (B.condVarGivenCheck_nonneg x y),
    (Finset.sum_le_sum fun x hx ↦ mul_le_of_le_one_left (B.condVarGivenCheck_nonneg x y)
      (h1 x hx)).trans (B.sum_condVarGivenCheck_le_one y)⟩

private lemma varLin_bounds (B : BivariateEdgeEnsemble) {β : ℕ → ℝ}
    (h0 : ∀ y ∈ B.checkDegs, 0 ≤ β y) (h1 : ∀ y ∈ B.checkDegs, β y ≤ 1) (x : ℕ) :
    0 ≤ varLin B β x ∧ varLin B β x ≤ 1 :=
  ⟨Finset.sum_nonneg fun y hy ↦ mul_nonneg (h0 y hy) (B.condCheckGivenVar_nonneg x y),
    (Finset.sum_le_sum fun y hy ↦ mul_le_of_le_one_left (B.condCheckGivenVar_nonneg x y)
      (h1 y hy)).trans (B.sum_condCheckGivenVar_le_one x)⟩

private lemma varLin_nonneg (B : BivariateEdgeEnsemble) {β : ℕ → ℝ}
    (h0 : ∀ y ∈ B.checkDegs, 0 ≤ β y) (x : ℕ) : 0 ≤ varLin B β x :=
  Finset.sum_nonneg fun y hy ↦ mul_nonneg (h0 y hy) (B.condCheckGivenVar_nonneg x y)

private lemma varLin_mono (B : BivariateEdgeEnsemble) {β₁ β₂ : ℕ → ℝ}
    (h : ∀ y ∈ B.checkDegs, β₁ y ≤ β₂ y) (x : ℕ) : varLin B β₁ x ≤ varLin B β₂ x :=
  Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (h y hy) (B.condCheckGivenVar_nonneg x y)

private lemma alpha_beta_bounds_aux (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ i, (∀ x, 0 ≤ alpha B δ i x ∧ alpha B δ i x ≤ δ) ∧
      (∀ y, 0 ≤ beta B δ i y ∧ beta B δ i y ≤ 1)
  | 0 => ⟨fun _ ↦ ⟨hδ0, le_rfl⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  | i + 1 => by
    have ih := (alpha_beta_bounds_aux B hδ0 hδ1 i).1
    have hβ : ∀ y, 0 ≤ beta B δ (i + 1) y ∧ beta B δ (i + 1) y ≤ 1 := fun y ↦ by
      obtain ⟨hs0, hs1⟩ := checkLin_bounds B
        (fun x' _ ↦ (ih x').1) (fun x' _ ↦ (ih x').2.trans hδ1) y
      exact ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)),
        sub_le_self 1 (pow_nonneg (by linarith) _)⟩
    refine ⟨fun x ↦ ?_, hβ⟩
    obtain ⟨hu0, hu1⟩ := varLin_bounds B (fun y _ ↦ (hβ y).1) (fun y _ ↦ (hβ y).2) x
    exact ⟨mul_nonneg hδ0 (pow_nonneg hu0 _), mul_le_of_le_one_right hδ0 (pow_le_one₀ hu0 hu1)⟩

/-- Nonnegativity $0 \le \alpha_x^{(i)}$ for $\delta \in [0, 1]$. -/
theorem alpha_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i x : ℕ) :
    0 ≤ alpha B δ i x := ((alpha_beta_bounds_aux B hδ0 hδ1 i).1 x).1
/-- Upper bound $\alpha_x^{(i)} \le \delta$ for $\delta \in [0, 1]$. -/
theorem alpha_le_delta (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i x : ℕ) :
    alpha B δ i x ≤ δ := ((alpha_beta_bounds_aux B hδ0 hδ1 i).1 x).2
/-- Nonnegativity $0 \le \beta_y^{(i)}$ for $\delta \in [0, 1]$. -/
theorem beta_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i y : ℕ) :
    0 ≤ beta B δ i y := ((alpha_beta_bounds_aux B hδ0 hδ1 i).2 y).1
/-- Upper bound $\beta_y^{(i)} \le 1$ for $\delta \in [0, 1]$. -/
theorem beta_le_one (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i y : ℕ) :
    beta B δ i y ≤ 1 := ((alpha_beta_bounds_aux B hδ0 hδ1 i).2 y).2

/-- Nonnegativity $0 \le \gamma_x^{(i)}$ for $\delta \in [0, 1]$. -/
theorem gammaDeg_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i x : ℕ) : 0 ≤ gammaDeg B δ i x := by
  obtain ⟨hu0, hu1⟩ := varLin_bounds B
    (fun y _ ↦ beta_nonneg B hδ0 hδ1 i y) (fun y _ ↦ beta_le_one B hδ0 hδ1 i y) x
  exact sub_nonneg.mpr ((mul_le_of_le_one_right hδ0 (pow_le_one₀ hu0 hu1)).trans hδ1)
/-- Upper bound $\gamma_x^{(i)} \le 1$ for $\delta \in [0, 1]$. -/
theorem gammaDeg_le_one (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i x : ℕ) : gammaDeg B δ i x ≤ 1 :=
  sub_le_self 1 (mul_nonneg hδ0 (pow_nonneg (varLin_nonneg B (fun y _ ↦
    beta_nonneg B hδ0 hδ1 i y) x) x))
/-- Nonnegativity $0 \le \gamma^{(i)}$ for $\delta \in [0, 1]$. -/
theorem gamma_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    0 ≤ gamma B δ i :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (gammaDeg_nonneg B hδ0 hδ1 i x) (B.varNodeDist_nonneg x)
/-- Upper bound $\gamma^{(i)} \le 1$ for $\delta \in [0, 1]$. -/
theorem gamma_le_one (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    gamma B δ i ≤ 1 :=
  (Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_left (B.varNodeDist_nonneg x)
    (gammaDeg_le_one B hδ0 hδ1 i x)).trans_eq B.sum_varNodeDist

private lemma betaStep_mono (B : BivariateEdgeEnsemble) {α₁ α₂ : ℕ → ℝ}
    (h0 : ∀ x ∈ B.varDegs, 0 ≤ α₁ x) (hle : ∀ x ∈ B.varDegs, α₁ x ≤ α₂ x)
    (h1 : ∀ x ∈ B.varDegs, α₂ x ≤ 1) (y : ℕ) : betaStep B α₁ y ≤ betaStep B α₂ y := by
  have hs : checkLin B α₁ y ≤ checkLin B α₂ y := Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_right (hle x hx) (B.condVarGivenCheck_nonneg x y)
  obtain ⟨_, hs2_le⟩ := checkLin_bounds B (fun x hx ↦ (h0 x hx).trans (hle x hx)) h1 y
  exact sub_le_sub_left (pow_le_pow_left₀ (by linarith) (by linarith) _) 1

private lemma alpha_succ_le_self (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ i x : ℕ, alpha B δ (i + 1) x ≤ alpha B δ i x
  | 0, x => alpha_le_delta B hδ0 hδ1 1 x
  | i + 1, x => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (varLin_nonneg B (fun y _ ↦ beta_nonneg B hδ0 hδ1 (i + 2) y) x)
      (varLin_mono B (fun y _ ↦ betaStep_mono B
        (fun x' _ ↦ alpha_nonneg B hδ0 hδ1 (i + 1) x')
        (fun x' _ ↦ alpha_succ_le_self B hδ0 hδ1 i x')
        (fun x' _ ↦ (alpha_le_delta B hδ0 hδ1 i x').trans hδ1) y) x) _) hδ0

/-- Iteration monotonicity: $i \mapsto \alpha_x^{(i)}$ is antitone for $\delta \in [0, 1]$. -/
theorem antitone_alpha (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : ℕ) :
    Antitone (fun i ↦ alpha B δ i x) :=
  antitone_nat_of_succ_le fun i ↦ alpha_succ_le_self B hδ0 hδ1 i x
/-- Iteration monotonicity: $i \mapsto \beta_y^{(i)}$ is antitone on `ℕ` for $\delta \in [0, 1]$. -/
theorem antitone_beta (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (y : ℕ) :
    Antitone (fun i ↦ beta B δ i y) :=
  antitone_nat_of_succ_le fun i ↦ match i with
    | 0 => beta_le_one B hδ0 hδ1 1 y
    | i + 1 => betaStep_mono B (fun x _ ↦ alpha_nonneg B hδ0 hδ1 (i + 1) x)
        (fun x _ ↦ alpha_succ_le_self B hδ0 hδ1 i x)
        (fun x _ ↦ (alpha_le_delta B hδ0 hδ1 i x).trans hδ1) y
/-- Iteration monotonicity: $i \mapsto \gamma_x^{(i)}$ is monotone for $\delta \in [0, 1]$. -/
theorem monotone_gammaDeg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : ℕ) :
    Monotone (fun i ↦ gammaDeg B δ i x) := fun _ j hij ↦
  sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (varLin_nonneg B (fun y _ ↦ beta_nonneg B hδ0 hδ1 j y) x)
    (varLin_mono B (fun y _ ↦ antitone_beta B hδ0 hδ1 y hij) x) x) hδ0) 1
/-- Iteration monotonicity: $i \mapsto \gamma^{(i)}$ is monotone for $\delta \in [0, 1]$. -/
theorem monotone_gamma (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Monotone (gamma B δ) := fun _ _ hij ↦
  Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_right (monotone_gammaDeg B hδ0 hδ1 x hij) (B.varNodeDist_nonneg x)

/-- Asymptotic undecoded edge probability $\alpha_x^{(\infty)} = \inf_i \alpha_x^{(i)}$. -/
noncomputable def alphaLimit (B : BivariateEdgeEnsemble) (δ : ℝ) (x : ℕ) : ℝ :=
  ⨅ i : ℕ, alpha B δ i x
lemma alphaLimit_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    alphaLimit B δ = fun x : ℕ ↦ ⨅ i : ℕ, alpha B δ i x := by rfl
@[simp, grind =] theorem alphaLimit_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (x : ℕ) :
    alphaLimit B δ x = ⨅ i : ℕ, alpha B δ i x := by rfl

/-- Asymptotic degree-`x` decoding probability $\gamma_x^{(\infty)} = \sup_i \gamma_x^{(i)}$. -/
noncomputable def gammaDegLimit (B : BivariateEdgeEnsemble) (δ : ℝ) (x : ℕ) : ℝ :=
  ⨆ i : ℕ, gammaDeg B δ i x
lemma gammaDegLimit_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    gammaDegLimit B δ = fun x : ℕ ↦ ⨆ i : ℕ, gammaDeg B δ i x := by rfl
@[simp, grind =] theorem gammaDegLimit_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (x : ℕ) :
    gammaDegLimit B δ x = ⨆ i : ℕ, gammaDeg B δ i x := by rfl

/-- Asymptotic overall decoding probability $\gamma^{(\infty)} = \sup_i \gamma^{(i)}$. -/
noncomputable def gammaLimit (B : BivariateEdgeEnsemble) (δ : ℝ) : ℝ := ⨆ i : ℕ, gamma B δ i
lemma gammaLimit_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    gammaLimit B δ = ⨆ i : ℕ, gamma B δ i := by rfl

/-- Convergence of $\alpha_x^{(i)}$ to $\alpha_x^{(\infty)}$ for $\delta \in [0, 1]$. -/
theorem tendsto_alpha_alphaLimit (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x : ℕ) : Tendsto (fun i ↦ alpha B δ i x) atTop (𝓝 (alphaLimit B δ x)) :=
  tendsto_atTop_ciInf (antitone_alpha B hδ0 hδ1 x)
    ⟨0, Set.forall_mem_range.mpr fun i ↦ alpha_nonneg B hδ0 hδ1 i x⟩
/-- Convergence of $\gamma_x^{(i)}$ to $\gamma_x^{(\infty)}$ for $\delta \in [0, 1]$. -/
theorem tendsto_gammaDeg_gammaDegLimit (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (x : ℕ) : Tendsto (fun i ↦ gammaDeg B δ i x) atTop (𝓝 (gammaDegLimit B δ x)) :=
  tendsto_atTop_ciSup (monotone_gammaDeg B hδ0 hδ1 x)
    ⟨1, Set.forall_mem_range.mpr fun i ↦ gammaDeg_le_one B hδ0 hδ1 i x⟩
/-- Convergence of $\gamma^{(i)}$ to $\gamma^{(\infty)}$ for $\delta \in [0, 1]$. -/
theorem tendsto_gamma_gammaLimit (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Tendsto (gamma B δ) atTop (𝓝 (gammaLimit B δ)) :=
  tendsto_atTop_ciSup (monotone_gamma B hδ0 hδ1)
    ⟨1, Set.forall_mem_range.mpr fun i ↦ gamma_le_one B hδ0 hδ1 i⟩

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) atTop (𝓝 (∑ a ∈ s, g a)) :=
  s.cons_induction (by simp) (fun a s _ ih h ↦ by
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))) hf

/-- Fixed-point equation satisfied by $\alpha_x^{(\infty)}$ for $\delta \in [0, 1]$. -/
theorem alphaLimit_eq (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : ℕ) :
    alphaLimit B δ x = δ * (∑ y ∈ B.checkDegs,
      (1 - (1 - ∑ x' ∈ B.varDegs, alphaLimit B δ x' * B.condVarGivenCheck x' y) ^ (y - 1)) *
        B.condCheckGivenVar x y) ^ (x - 1) := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_alpha_alphaLimit B hδ0 hδ1 x))
    (((tendsto_sum_finset _ fun y _ ↦ ?_).pow _).const_mul _)
  exact (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_sum_finset _ fun x' _ ↦
    (tendsto_alpha_alphaLimit B hδ0 hδ1 x').mul_const _)).pow (y - 1) |>.const_sub 1).mul_const _

/-- Parameter monotonicity of $\alpha_x^{(i)}(\delta)$ on $[0, 1]$. -/
theorem alpha_mono_delta (B : BivariateEdgeEnsemble) {δ₁ δ₂ : ℝ}
    (h1 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) : ∀ i x : ℕ, alpha B δ₁ i x ≤ alpha B δ₂ i x
  | 0, _ => h12
  | i + 1, x => by
    have hu0 := varLin_nonneg B (fun y _ ↦ beta_nonneg B h1 (h12.trans h2) (i + 1) y) x
    exact mul_le_mul h12 (pow_le_pow_left₀ hu0 (varLin_mono B (fun y _ ↦ betaStep_mono B
      (fun x' _ ↦ alpha_nonneg B h1 (h12.trans h2) i x')
      (fun x' _ ↦ alpha_mono_delta B h1 h12 h2 i x')
      (fun x' _ ↦ (alpha_le_delta B (h1.trans h12) h2 i x').trans h2) y) x) _)
      (pow_nonneg hu0 _) (h1.trans h12)

/-- Parameter monotonicity of $\beta_y^{(i)}(\delta)$ on $[0, 1]$. -/
theorem beta_mono_delta (B : BivariateEdgeEnsemble) {δ₁ δ₂ : ℝ}
    (h1 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) : ∀ i y : ℕ, beta B δ₁ i y ≤ beta B δ₂ i y
  | 0, _ => le_rfl
  | i + 1, y => betaStep_mono B (fun x _ ↦ alpha_nonneg B h1 (h12.trans h2) i x)
      (fun x _ ↦ alpha_mono_delta B h1 h12 h2 i x)
      (fun x _ ↦ (alpha_le_delta B (h1.trans h12) h2 i x).trans h2) y

/-- Parameter antitonicity of $\gamma_x^{(i)}(\delta)$ on $[0, 1]$. -/
theorem gammaDeg_anti_delta (B : BivariateEdgeEnsemble) {δ₁ δ₂ : ℝ}
    (h1 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) (i x : ℕ) :
    gammaDeg B δ₂ i x ≤ gammaDeg B δ₁ i x := by
  have hu0 := varLin_nonneg B (fun y _ ↦ beta_nonneg B h1 (h12.trans h2) i y) x
  exact sub_le_sub_left (mul_le_mul h12
    (pow_le_pow_left₀ hu0 (varLin_mono B (fun y _ ↦ beta_mono_delta B h1 h12 h2 i y) x) x)
    (pow_nonneg hu0 x) (h1.trans h12)) 1
/-- Parameter antitonicity of $\gamma^{(i)}(\delta)$ on $[0, 1]$. -/
theorem gamma_anti_delta (B : BivariateEdgeEnsemble) {δ₁ δ₂ : ℝ}
    (h1 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) (i : ℕ) : gamma B δ₂ i ≤ gamma B δ₁ i :=
  Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_right (gammaDeg_anti_delta B h1 h12 h2 i x) (B.varNodeDist_nonneg x)

end Papers.arxiv_2211_07085

end
