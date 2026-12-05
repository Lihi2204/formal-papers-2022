module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Van Dung Nguyen and Nguyen The Vinh,
"A Tseng type stochastic forward-backward algorithm for monotone inclusions", arXiv:2202.09759 (v1),
https://arxiv.org/abs/2202.09759. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09759.AlgorithmConvergence
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Saddle Point Problem and Ergodic Primal-Dual Gap Convergence

Formalizes Section 4 of Nguyen and Vinh (`arXiv:2202.09759v1`, lines 820–1064): `Problem 4.1`
(, `SaddlePointProblem`), primal/dual objectives (`primalObjective`, `dualObjective`),
primal-dual gap (`primalDualGap`, `primalDualGap_convex_left`, `primalDualGap_concave_right`),
`Algorithm 4.2` (, `StochasticPrimalDual`) with product-space inertial parameter on
`WithLp 2 (H × G)`, and `Theorem 4.3` (, `ergodicPrimalAvg`, `ergodicDualAvg`,
`ergodic_primalDualGap_bound`, `ergodic_primalDualGap_saddle_bound`). `Remark 4.4(1)` and
counterexamples/non-vacuity checks live in `Papers/arxiv_2202_09759/Errata.lean`.

## Formalization Notes

* Eq. `(4.4)` (`\eqref{e:spd}`) defines $\alpha_n$ solely from $\|x_n - x_{n-1}\|$, permitting
  $\alpha_n = \theta = 1$ when $x_n = x_{n-1}$ and $v_n \neq v_{n-1}$, violating
  $\alpha_n \|(x_n, v_n) - (x_{n-1}, v_{n-1})\| \le \epsilon_n$ in `\eqref{inewx}`. Using the
  product-norm inertial parameter on `WithLp 2 (H × G)` repairs the recurrence.
* Eq. `(4.6)` (`\eqref{e:sumgam}`) omits $\sum_{n=0}^{+\infty}$ before the summand defining $C$
  and drops the inertial remainder $\sum_{n=0}^{+\infty} (\epsilon_n^2 + \epsilon_n)$ from
  `\eqref{inewx}` (included in `C_err`).
* Theorem 4.3 (`\eqref{ineEE}`–`(4.7)`) omits the expectation-nonnegativity condition
  $0 \le \mathsf{E}[G(y_n, v) - G(x, z_n)]$ used at `\eqref{ineEE}`+1 (automatically satisfied at
  a saddle point `(xStar, vStar)` as proved in `ergodic_primalDualGap_saddle_bound`).
* The display before Theorem 4.3 writes
  $\nabla \mathsf{h}(\mathsf{w}_n) = (\nabla h(w_n), \ell(u_n))$, omitting $\nabla$ on $\ell(u_n)$.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_09759

section ProblemAndGap

/-- **Structured composite saddle-point problem** (`Problem 4.1 `). -/
structure SaddlePointProblem (H G : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] where
  /-- Proper convex l.s.c. primal function `f`. -/ f : H → EReal
  /-- Proper convex l.s.c. dual function `g`. -/ g : G → EReal
  /-- Smooth convex primal function `h`. -/ h : H → ℝ
  /-- Smooth convex dual function `ℓ`. -/ ℓ : G → ℝ
  /-- Bounded linear coupling operator `K`. -/ K : H →L[ℝ] G
  /-- Lipschitz constant `L_h` of `∇h`. -/ Lh : ℝ≥0
  /-- Lipschitz constant `L_ℓ` of `∇ℓ`. -/ Lℓ : ℝ≥0
  f_gamma0 : VariationalAnalysis.InGamma0 f
  g_gamma0 : VariationalAnalysis.InGamma0 g
  h_convex : ConvexOn ℝ Set.univ h
  h_diff : Differentiable ℝ h
  h_grad_lip : LipschitzWith Lh (gradient h)
  ℓ_convex : ConvexOn ℝ Set.univ ℓ
  ℓ_diff : Differentiable ℝ ℓ
  ℓ_grad_lip : LipschitzWith Lℓ (gradient ℓ)
  /-- Primal saddle-point component `x⋆`. -/ xStar : H
  /-- Dual saddle-point component `v⋆`. -/ vStar : G
  /-- Saddle-point condition `\eqref{e:saddle}`: `G(x⋆, v) ≤ G(x⋆, v⋆) ≤ G(x, v⋆)`. -/
  saddle : ∀ (x : H) (v : G),
    ((h xStar : EReal) + f xStar + (⟪K xStar, v⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ G) g v - (ℓ v : EReal)) ≤
    ((h xStar : EReal) + f xStar + (⟪K xStar, vStar⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ G) g vStar - (ℓ vStar : EReal)) ∧
    ((h xStar : EReal) + f xStar + (⟪K xStar, vStar⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ G) g vStar - (ℓ vStar : EReal)) ≤
    ((h x : EReal) + f x + (⟪K x, vStar⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ G) g vStar - (ℓ vStar : EReal))

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Primal objective** (`\eqref{e:primalap}`): `h(x) + (ℓ^* □ g)(Kx) + f(x)`. -/
noncomputable def primalObjective (prob : SaddlePointProblem H G) (x : H) : EReal :=
  (prob.h x : EReal) + VariationalAnalysis.infConv
    (TauCeti.fenchelConjugate (innerₗ G) (fun v ↦ (prob.ℓ v : EReal))) prob.g (prob.K x) + prob.f x

/-- **Dual objective** (`\eqref{e:dualap}`): `(h + f)^*(-K^* v) + g^*(v) + ℓ(v)`. -/
noncomputable def dualObjective (prob : SaddlePointProblem H G) (v : G) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (prob.h x : EReal) + prob.f x) (-prob.K.adjoint v) +
    TauCeti.fenchelConjugate (innerₗ G) prob.g v + (prob.ℓ v : EReal)

/-- **Primal-dual gap function** (`\eqref{s}`):
`G(x, v) = h(x) + f(x) + ⟪Kx, v⟫_ℝ - g^*(v) - ℓ(v)`. -/
noncomputable def primalDualGap (prob : SaddlePointProblem H G) (p : H × G) : EReal :=
  (prob.h p.1 : EReal) + prob.f p.1 + (⟪prob.K p.1, p.2⟫_ℝ : EReal) -
    TauCeti.fenchelConjugate (innerₗ G) prob.g p.2 - (prob.ℓ p.2 : EReal)

theorem primalDualGap_def (prob : SaddlePointProblem H G) (p : H × G) :
    primalDualGap prob p = (prob.h p.1 : EReal) + prob.f p.1 + (⟪prob.K p.1, p.2⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ G) prob.g p.2 - (prob.ℓ p.2 : EReal) := by
  rw [primalDualGap]

theorem primalDualGap_mk (prob : SaddlePointProblem H G) (x : H) (v : G) :
    primalDualGap prob (x, v) = (prob.h x : EReal) + prob.f x + (⟪prob.K x, v⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ G) prob.g v - (prob.ℓ v : EReal) := by
  rw [primalDualGap]

/-- Saddle-point inequality (`\eqref{e:saddle}`) restated in terms of `primalDualGap`. -/
theorem SaddlePointProblem.saddle_primalDualGap (prob : SaddlePointProblem H G) (x : H) (v : G) :
    primalDualGap prob (prob.xStar, v) ≤ primalDualGap prob (prob.xStar, prob.vStar) ∧
      primalDualGap prob (prob.xStar, prob.vStar) ≤ primalDualGap prob (x, prob.vStar) :=
  prob.saddle x v

/-- Real-valued representation of `primalDualGap` when `f x ≠ ⊤` and `g^* v ≠ ⊤`. -/
theorem primalDualGap_eq_coe (prob : SaddlePointProblem H G) {x : H} {v : G}
    (hx : prob.f x ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤) :
    primalDualGap prob (x, v) = ((prob.h x + (prob.f x).toReal + ⟪prob.K x, v⟫_ℝ -
      (TauCeti.fenchelConjugate (innerₗ G) prob.g v).toReal - prob.ℓ v : ℝ) : EReal) := by
  rw [primalDualGap]; conv_lhs => rw [← EReal.coe_toReal hx (prob.f_gamma0.ne_bot x),
    ← EReal.coe_toReal hv (prob.g_gamma0.fenchelConjugate.ne_bot v)]
  simp only [← EReal.coe_add, ← EReal.coe_sub]
private lemma primalDualGap_eq_top_of_f_eq_top (prob : SaddlePointProblem H G) {x : H} {v : G}
    (hx : prob.f x = ⊤) (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤) :
    primalDualGap prob (x, v) = ⊤ := by
  simp only [primalDualGap, hx, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  rw [← EReal.coe_toReal hv (prob.g_gamma0.fenchelConjugate.ne_bot v),
    EReal.top_sub_coe, EReal.top_sub_coe]
private lemma primalDualGap_eq_bot_of_conj_eq_top (prob : SaddlePointProblem H G) {x : H} {v : G}
    (hx : prob.f x ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v = ⊤) :
    primalDualGap prob (x, v) = ⊥ := by
  rw [primalDualGap]; conv_lhs => rw [← EReal.coe_toReal hx (prob.f_gamma0.ne_bot x), hv]
  simp [← EReal.coe_add, sub_eq_add_neg]
private lemma SaddlePointProblem.conj_g_vStar_ne_top (prob : SaddlePointProblem H G) :
    TauCeti.fenchelConjugate (innerₗ G) prob.g prob.vStar ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := prob.f_gamma0.exists_ne_top
  obtain ⟨v₀, hv₀⟩ := prob.g_gamma0.fenchelConjugate.exists_ne_top; intro htop
  have hle := (prob.saddle_primalDualGap x₀ prob.vStar).2
  rw [primalDualGap_eq_bot_of_conj_eq_top prob hx₀ htop, le_bot_iff] at hle
  have hle0 := (prob.saddle_primalDualGap x₀ v₀).1; rw [hle, le_bot_iff] at hle0
  by_cases hxs : prob.f prob.xStar = ⊤
  · rw [primalDualGap_eq_top_of_f_eq_top prob hxs hv₀] at hle0; exact top_ne_bot hle0
  · rw [primalDualGap_eq_coe prob hxs hv₀] at hle0; exact EReal.coe_ne_bot _ hle0
private lemma SaddlePointProblem.f_xStar_ne_top (prob : SaddlePointProblem H G) :
    prob.f prob.xStar ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := prob.f_gamma0.exists_ne_top; intro htop
  have hle := (prob.saddle_primalDualGap x₀ prob.vStar).2
  rw [primalDualGap_eq_top_of_f_eq_top prob htop prob.conj_g_vStar_ne_top,
    primalDualGap_eq_coe prob hx₀ prob.conj_g_vStar_ne_top, top_le_iff] at hle
  exact EReal.coe_ne_top _ hle

/-- **Convexity of `primalDualGap` in the primal variable**: for fixed `v` with `g^*(v) ≠ ⊤`,
`x ↦ G(x, v)` is convex on `H`. -/
theorem primalDualGap_convex_left (prob : SaddlePointProblem H G) {v : G}
    (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤)
    (x₁ x₂ : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    primalDualGap prob (a • x₁ + b • x₂, v) ≤
      (a : EReal) * primalDualGap prob (x₁, v) + (b : EReal) * primalDualGap prob (x₂, v) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := (by linarith); simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := (by linarith); simp
  by_cases hx₁ : prob.f x₁ = ⊤
  · rw [primalDualGap_eq_top_of_f_eq_top prob hx₁ hv, EReal.coe_mul_top_of_pos ha_pos,
      EReal.top_add_of_ne_bot (by
        rcases eq_or_ne (prob.f x₂) ⊤ with hx₂ | hx₂
        · rw [primalDualGap_eq_top_of_f_eq_top prob hx₂ hv, EReal.coe_mul_top_of_pos hb_pos]
          exact top_ne_bot
        · rw [primalDualGap_eq_coe prob hx₂ hv, ← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
    exact le_top
  by_cases hx₂ : prob.f x₂ = ⊤
  · rw [primalDualGap_eq_top_of_f_eq_top prob hx₂ hv, EReal.coe_mul_top_of_pos hb_pos,
      EReal.add_top_of_ne_bot (by
        rw [primalDualGap_eq_coe prob hx₁ hv, ← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
    exact le_top
  have hf_epi := TauCeti.le_coe_of_convex_epigraph prob.f_gamma0.convex_epigraph hx₁ hx₂ ha hb hab
  have hfx : prob.f (a • x₁ + b • x₂) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hf_epi
  have hfx_le : (prob.f (a • x₁ + b • x₂)).toReal ≤
      a * (prob.f x₁).toReal + b * (prob.f x₂).toReal := by
    rwa [← EReal.coe_toReal hfx (prob.f_gamma0.ne_bot _), EReal.coe_le_coe_iff] at hf_epi
  have hh_le := prob.h_convex.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hh_le
  have hK : ⟪prob.K (a • x₁ + b • x₂), v⟫_ℝ = a * ⟪prob.K x₁, v⟫_ℝ + b * ⟪prob.K x₂, v⟫_ℝ := by
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [primalDualGap_eq_coe prob hfx hv, primalDualGap_eq_coe prob hx₁ hv,
    primalDualGap_eq_coe prob hx₂ hv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ G) prob.g v).toReal + prob.ℓ v
  have hc : a * c + b * c = c := (by linear_combination c * hab); nlinarith

/-- **Concavity of `primalDualGap` in the dual variable**: for fixed `x` with `f(x) ≠ ⊤`,
`v ↦ G(x, v)` is concave on `G`. -/
theorem primalDualGap_concave_right (prob : SaddlePointProblem H G) {x : H}
    (hx : prob.f x ≠ ⊤) (v₁ v₂ : G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * primalDualGap prob (x, v₁) + (b : EReal) * primalDualGap prob (x, v₂) ≤
      primalDualGap prob (x, a • v₁ + b • v₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := (by linarith); simp [EReal.coe_zero, EReal.coe_one]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := (by linarith); simp [EReal.coe_zero, EReal.coe_one]
  set gs := TauCeti.fenchelConjugate (innerₗ G) prob.g
  by_cases hv₁ : gs v₁ = ⊤
  · rw [primalDualGap_eq_bot_of_conj_eq_top prob hx hv₁, EReal.coe_mul_bot_of_pos ha_pos,
      EReal.bot_add]; exact bot_le
  by_cases hv₂ : gs v₂ = ⊤
  · rw [primalDualGap_eq_bot_of_conj_eq_top prob hx hv₂, EReal.coe_mul_bot_of_pos hb_pos,
      EReal.add_bot]; exact bot_le
  have hg_epi : gs (a • v₁ + b • v₂) ≤
      ((a * (gs v₁).toReal + b * (gs v₂).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) prob.g) hv₁ hv₂ ha hb hab
  have hgv : gs (a • v₁ + b • v₂) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hg_epi
  have hgv_le : (gs (a • v₁ + b • v₂)).toReal ≤ a * (gs v₁).toReal + b * (gs v₂).toReal := by
    rwa [← EReal.coe_toReal hgv (prob.g_gamma0.fenchelConjugate.ne_bot _),
      EReal.coe_le_coe_iff] at hg_epi
  have hℓ_le := prob.ℓ_convex.2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
  simp only [smul_eq_mul] at hℓ_le
  have hK : ⟪prob.K x, a • v₁ + b • v₂⟫_ℝ = a * ⟪prob.K x, v₁⟫_ℝ + b * ⟪prob.K x, v₂⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [primalDualGap_eq_coe prob hx hgv, primalDualGap_eq_coe prob hx hv₁,
    primalDualGap_eq_coe prob hx hv₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  set c : ℝ := prob.h x + (prob.f x).toReal
  have hc : a * c + b * c = c := (by linear_combination c * hab); nlinarith
private lemma toReal_sum_smul_le_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ z, φ z ≠ ⊥) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (y : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, φ (y i) ≠ ⊤) :
    φ (∑ i ∈ s, w i • y i) ≠ ⊤ ∧
      (φ (∑ i ∈ s, w i • y i)).toReal ≤ ∑ i ∈ s, w i * (φ (y i)).toReal := by
  have hmem := hconv.sum_mem hw hw1 (z := fun i ↦ (y i, (φ (y i)).toReal)) fun i hi ↦ by
    change φ (y i) ≤ ((φ (y i)).toReal : EReal); rw [EReal.coe_toReal (hy i hi) (hbot (y i))]
  change φ (∑ i ∈ s, w i • (y i, (φ (y i)).toReal)).1 ≤
      ((∑ i ∈ s, w i • (y i, (φ (y i)).toReal)).2 : EReal) at hmem
  rw [Prod.fst_sum, Prod.snd_sum] at hmem
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmem
  have hne : φ (∑ i ∈ s, w i • y i) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hmem
  refine ⟨hne, ?_⟩; rwa [← EReal.coe_toReal hne (hbot _), EReal.coe_le_coe_iff] at hmem

/-- Finite positive-weight Jensen combination inequality for `primalDualGap`. -/
theorem toReal_primalDualGap_sum_smul_sub_le (prob : SaddlePointProblem H G)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (y : ι → H) (z : ι → G)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hy : ∀ i ∈ s, prob.f (y i) ≠ ⊤)
    (hz : ∀ i ∈ s, TauCeti.fenchelConjugate (innerₗ G) prob.g (z i) ≠ ⊤)
    {x : H} {v : G} (hx : prob.f x ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤) :
    (primalDualGap prob (∑ i ∈ s, w i • y i, v) -
        primalDualGap prob (x, ∑ i ∈ s, w i • z i)).toReal ≤
      ∑ i ∈ s, w i * (primalDualGap prob (y i, v) - primalDualGap prob (x, z i)).toReal := by
  obtain ⟨hf_sum, hf_le⟩ := toReal_sum_smul_le_of_convex
    prob.f_gamma0.convex_epigraph prob.f_gamma0.ne_bot s w y hw hw1 hy
  obtain ⟨hg_sum, hg_le⟩ := toReal_sum_smul_le_of_convex
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) prob.g)
    prob.g_gamma0.fenchelConjugate.ne_bot s w z hw hw1 hz
  have hh_le := prob.h_convex.map_sum_le hw hw1 (fun i _ ↦ Set.mem_univ (y i))
  have hℓ_le := prob.ℓ_convex.map_sum_le hw hw1 (fun i _ ↦ Set.mem_univ (z i))
  simp only [smul_eq_mul] at hh_le hℓ_le
  have hKy : ⟪prob.K (∑ i ∈ s, w i • y i), v⟫_ℝ = ∑ i ∈ s, w i * ⟪prob.K (y i), v⟫_ℝ := by
    rw [map_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
  have hKz : ⟪prob.K x, ∑ i ∈ s, w i • z i⟫_ℝ = ∑ i ∈ s, w i * ⟪prob.K x, z i⟫_ℝ := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  rw [primalDualGap_eq_coe prob hf_sum hv, primalDualGap_eq_coe prob hx hg_sum,
    ← EReal.coe_sub, EReal.toReal_coe]
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ G) prob.g v).toReal + prob.ℓ v +
    prob.h x + (prob.f x).toReal
  have hc : ∑ i ∈ s, w i * c = c := by rw [← Finset.sum_mul, hw1, one_mul]
  have hsum_eq : ∑ i ∈ s, w i * (prob.h (y i) + (prob.f (y i)).toReal + ⟪prob.K (y i), v⟫_ℝ - c -
      ⟪prob.K x, z i⟫_ℝ + (TauCeti.fenchelConjugate (innerₗ G) prob.g (z i)).toReal +
      prob.ℓ (z i)) =
      ∑ i ∈ s, w i * (primalDualGap prob (y i, v) - primalDualGap prob (x, z i)).toReal :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [primalDualGap_eq_coe prob (hy i hi) hv, primalDualGap_eq_coe prob hx (hz i hi),
        ← EReal.coe_sub, EReal.toReal_coe]; dsimp only [c]; ring
  rw [← hsum_eq]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hc]; linarith

end ProblemAndGap

section AlgorithmAndErgodic

variable {H G Ω : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace G] [BorelSpace G]
  {mΩ : MeasurableSpace Ω}

/-- **Stochastic primal-dual splitting algorithm** (`Algorithm 4.2 `) with
product-space inertial extrapolation on `WithLp 2 (H × G)` and conditional unbiasedness of
`sH_n` and `sL_n`. -/
structure StochasticPrimalDual (prob : SaddlePointProblem H G)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) where
  /-- Inertial extrapolation bound `θ ∈ [0, 1]`. -/ θ : ℝ
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1
  /-- Positive step-size sequence `(λ_n)`. -/ lam : ℕ → ℝ
  lam_pos : ∀ n, 0 < lam n
  /-- Summable nonnegative tolerance sequence `(ε_n)`. -/ eps : ℕ → ℝ
  eps_nonneg : ∀ n, 0 ≤ eps n
  eps_summable : Summable eps
  /-- Initial previous primal iterate `x_{-1}`. -/ xNeg1 : Ω → H
  /-- Initial previous dual iterate `v_{-1}`. -/ vNeg1 : Ω → G
  /-- Primal iterate sequence `(x_n)`. -/ x : ℕ → Ω → H
  /-- Dual iterate sequence `(v_n)`. -/ v : ℕ → Ω → G
  /-- Primal extrapolated iterate `(w_n)`. -/ w : ℕ → Ω → H
  /-- Dual extrapolated iterate `(u_n)`. -/ u : ℕ → Ω → G
  /-- Primal proximal iterate `(y_n)`. -/ y : ℕ → Ω → H
  /-- Dual proximal iterate `(z_n)`. -/ z : ℕ → Ω → G
  /-- First stochastic gradient estimator of `h` at `w_n`. -/ rH : ℕ → Ω → H
  /-- Second stochastic gradient estimator of `h` at `y_n`. -/ sH : ℕ → Ω → H
  /-- First stochastic gradient estimator of `ℓ` at `u_n`. -/ rL : ℕ → Ω → G
  /-- Second stochastic gradient estimator of `ℓ` at `z_n`. -/ sL : ℕ → Ω → G
  /-- Primal inertial extrapolation step using the product-norm inertial parameter. -/
  w_eq : ∀ n ω, w n ω = x n ω +
    inertialParam θ (eps n) (WithLp.toLp 2 (x n ω, v n ω))
      (WithLp.toLp 2 (if n = 0 then xNeg1 ω else x (n - 1) ω,
        if n = 0 then vNeg1 ω else v (n - 1) ω)) •
      (x n ω - (if n = 0 then xNeg1 ω else x (n - 1) ω))
  /-- Dual inertial extrapolation step using the product-norm inertial parameter. -/
  u_eq : ∀ n ω, u n ω = v n ω +
    inertialParam θ (eps n) (WithLp.toLp 2 (x n ω, v n ω))
      (WithLp.toLp 2 (if n = 0 then xNeg1 ω else x (n - 1) ω,
        if n = 0 then vNeg1 ω else v (n - 1) ω)) •
      (v n ω - (if n = 0 then vNeg1 ω else v (n - 1) ω))
  /-- Primal proximal forward-backward step `y_n = prox_{λ_n f}(w_n - λ_n rH_n - λ_n K^* u_n)`. -/
  y_eq : ∀ n ω, y n ω = VariationalAnalysis.proximalOp prob.f ⟨lam n, (lam_pos n).le⟩
    (w n ω - lam n • rH n ω - lam n • prob.K.adjoint (u n ω))
  /-- Dual proximal forward-backward step `z_n = prox_{λ_n g^*}(u_n - λ_n rL_n + λ_n K w_n)`. -/
  z_eq : ∀ n ω, z n ω =
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ G) prob.g)
      ⟨lam n, (lam_pos n).le⟩ (u n ω - lam n • rL n ω + lam n • prob.K (w n ω))
  /-- Dual forward-backward-forward update `v_{n+1}`. -/
  v_succ_eq : ∀ n ω, v (n + 1) ω =
    z n ω - lam n • (sL n ω - rL n ω) + lam n • prob.K (y n ω - w n ω)
  /-- Primal forward-backward-forward update `x_{n+1}`. -/
  x_succ_eq : ∀ n ω, x (n + 1) ω =
    y n ω - lam n • (sH n ω - rH n ω) - lam n • prob.K.adjoint (z n ω - u n ω)
  x_adapted : StronglyAdapted ℱ x
  v_adapted : StronglyAdapted ℱ v
  w_adapted : StronglyAdapted ℱ w
  u_adapted : StronglyAdapted ℱ u
  y_adapted : StronglyAdapted ℱ y
  z_adapted : StronglyAdapted ℱ z
  rH_adapted : StronglyAdapted ℱ rH
  rL_adapted : StronglyAdapted ℱ rL
  sH_measurable : ∀ n, Measurable (sH n)
  sL_measurable : ∀ n, Measurable (sL n)
  x_memLp : ∀ n, MemLp (x n) 2 P
  v_memLp : ∀ n, MemLp (v n) 2 P
  w_memLp : ∀ n, MemLp (w n) 2 P
  u_memLp : ∀ n, MemLp (u n) 2 P
  y_memLp : ∀ n, MemLp (y n) 2 P
  z_memLp : ∀ n, MemLp (z n) 2 P
  rH_memLp : ∀ n, MemLp (rH n) 2 P
  rL_memLp : ∀ n, MemLp (rL n) 2 P
  sH_memLp : ∀ n, MemLp (sH n) 2 P
  sL_memLp : ∀ n, MemLp (sL n) 2 P
  /-- Unbiasedness `E[sH_n | ℱ_n] = ∇h(y_n)` almost surely. -/
  sH_unbiased : ∀ n, P[sH n | ℱ n] =ᵐ[P] fun ω ↦ gradient prob.h (y n ω)
  /-- Unbiasedness `E[sL_n | ℱ_n] = ∇ℓ(z_n)` almost surely. -/
  sL_unbiased : ∀ n, P[sL n | ℱ n] =ᵐ[P] fun ω ↦ gradient prob.ℓ (z n ω)

/-- **Ergodic primal average** `\hat{y}_N = (\sum_{n=0}^N \lambda_n y_n) / (\sum_{n=0}^N \lambda_n)`
(`Theorem 4.3 `). -/
noncomputable def ergodicPrimalAvg {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (N : ℕ) (ω : Ω) : H :=
  (∑ n ∈ Finset.range (N + 1), alg.lam n)⁻¹ •
    (∑ n ∈ Finset.range (N + 1), alg.lam n • alg.y n ω)

/-- **Ergodic dual average** `\hat{z}_N = (\sum_{n=0}^N \lambda_n z_n) / (\sum_{n=0}^N \lambda_n)`
(`Theorem 4.3 `). -/
noncomputable def ergodicDualAvg {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (N : ℕ) (ω : Ω) : G :=
  (∑ n ∈ Finset.range (N + 1), alg.lam n)⁻¹ •
    (∑ n ∈ Finset.range (N + 1), alg.lam n • alg.z n ω)

omit [BorelSpace H] [BorelSpace G] in
theorem ergodicPrimalAvg_def {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (N : ℕ) (ω : Ω) :
    ergodicPrimalAvg alg N ω =
      (∑ n ∈ Finset.range (N + 1), alg.lam n)⁻¹ •
        (∑ n ∈ Finset.range (N + 1), alg.lam n • alg.y n ω) := by
  rw [ergodicPrimalAvg]

omit [BorelSpace H] [BorelSpace G] in
@[simp] theorem ergodicPrimalAvg_zero {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (ω : Ω) :
    ergodicPrimalAvg alg 0 ω = alg.y 0 ω := by
  rw [ergodicPrimalAvg_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
    smul_smul, inv_mul_cancel₀ (alg.lam_pos 0).ne', one_smul]

omit [BorelSpace H] [BorelSpace G] in
theorem ergodicDualAvg_def {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (N : ℕ) (ω : Ω) :
    ergodicDualAvg alg N ω =
      (∑ n ∈ Finset.range (N + 1), alg.lam n)⁻¹ •
        (∑ n ∈ Finset.range (N + 1), alg.lam n • alg.z n ω) := by
  rw [ergodicDualAvg]

omit [BorelSpace H] [BorelSpace G] in
@[simp] theorem ergodicDualAvg_zero {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (ω : Ω) :
    ergodicDualAvg alg 0 ω = alg.z 0 ω := by
  rw [ergodicDualAvg_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
    smul_smul, inv_mul_cancel₀ (alg.lam_pos 0).ne', one_smul]

omit [BorelSpace H] [BorelSpace G] in
private noncomputable abbrev gradVarTerm {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P)
    (ε : ℝ) (n : ℕ) : ℝ :=
  (alg.lam n) ^ 2 * (∫ ω, (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
      ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) ∂P) +
    (1 + 1 / ε) * (alg.lam n) ^ 2 * (∫ ω, (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
      ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) ∂P)

omit [BorelSpace H] [BorelSpace G] in
private noncomputable def stepNoiseBound {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P)
    (ε : ℝ) (n : ℕ) : ℝ :=
  gradVarTerm alg ε n + ((alg.eps n) ^ 2 + alg.eps n)

omit [BorelSpace H] [BorelSpace G] in
private lemma y_f_ne_top {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (alg : StochasticPrimalDual prob ℱ P) (n : ℕ) (ω : Ω) : prob.f (alg.y n ω) ≠ ⊤ := by
  rw [alg.y_eq n ω]; exact VariationalAnalysis.apply_proximalOp_ne_top
    prob.f_gamma0.isProperPotential prob.f_gamma0.convex_epigraph prob.f_gamma0.lowerSemicontinuous
    (show (0 : ℝ≥0) < ⟨alg.lam n, (alg.lam_pos n).le⟩ from alg.lam_pos n) _

omit [BorelSpace H] [BorelSpace G] in
private lemma z_conj_ne_top {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (alg : StochasticPrimalDual prob ℱ P) (n : ℕ) (ω : Ω) :
    TauCeti.fenchelConjugate (innerₗ G) prob.g (alg.z n ω) ≠ ⊤ := by
  rw [alg.z_eq n ω]; exact VariationalAnalysis.apply_proximalOp_ne_top
    prob.g_gamma0.fenchelConjugate.isProperPotential prob.g_gamma0.fenchelConjugate.convex_epigraph
    prob.g_gamma0.fenchelConjugate.lowerSemicontinuous
    (show (0 : ℝ≥0) < ⟨alg.lam n, (alg.lam_pos n).le⟩ from alg.lam_pos n) _

omit [MeasurableSpace H] [BorelSpace H] [MeasurableSpace G] [BorelSpace G] in
private lemma three_point_inner_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) : 2 * (⟪a - b, b - c⟫_ℝ + ⟪a - b, d - b⟫_ℝ) =
      ‖c - a‖ ^ 2 - ‖d - a‖ ^ 2 - ‖b - c‖ ^ 2 + ‖d - b‖ ^ 2 := by
  have h1 : ‖c - a‖ ^ 2 = ‖b - a‖ ^ 2 + ‖b - c‖ ^ 2 + 2 * ⟪a - b, b - c⟫_ℝ := by
    rw [show c - a = (b - a) - (b - c) by abel, norm_sub_sq_real, show ⟪b - a, b - c⟫_ℝ =
      -⟪a - b, b - c⟫_ℝ by rw [show b - a = -(a - b) by abel, inner_neg_left]]; ring
  have h2 : ‖d - a‖ ^ 2 = ‖b - a‖ ^ 2 + ‖d - b‖ ^ 2 - 2 * ⟪a - b, d - b⟫_ℝ := by
    rw [show d - a = (d - b) - (a - b) by abel, norm_sub_sq_real,
      real_inner_comm (d - b) (a - b), norm_sub_rev a b]; ring
  linarith

omit [BorelSpace H] [BorelSpace G] in
private lemma pointwise_gap_descent {prob : SaddlePointProblem H G} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P) (n : ℕ) (ω : Ω)
    {x : H} {v : G} (hx : prob.f x ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤) :
    2 * alg.lam n * ((primalDualGap prob (alg.y n ω, v)).toReal -
        (primalDualGap prob (x, alg.z n ω)).toReal) ≤
      (‖alg.w n ω - x‖ ^ 2 + ‖alg.u n ω - v‖ ^ 2) -
        (‖alg.x (n + 1) ω - x‖ ^ 2 + ‖alg.v (n + 1) ω - v‖ ^ 2) -
        (‖alg.y n ω - alg.w n ω‖ ^ 2 + ‖alg.z n ω - alg.u n ω‖ ^ 2) +
        (‖alg.x (n + 1) ω - alg.y n ω‖ ^ 2 + ‖alg.v (n + 1) ω - alg.z n ω‖ ^ 2) +
        2 * alg.lam n * (⟪gradient prob.h (alg.y n ω) - alg.sH n ω, alg.y n ω - x⟫_ℝ +
          ⟪gradient prob.ℓ (alg.z n ω) - alg.sL n ω, alg.z n ω - v⟫_ℝ) := by
  have hlam : 0 < alg.lam n := alg.lam_pos n; set gs := TauCeti.fenchelConjugate (innerₗ G) prob.g
  have hz_sub : (alg.lam n)⁻¹ •
      ((alg.u n ω - alg.lam n • alg.rL n ω + alg.lam n • prob.K (alg.w n ω)) - alg.z n ω) ∈
        TauCeti.subdifferential (innerₗ G) gs (alg.z n ω) := by
    rw [alg.z_eq n ω]; exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      prob.g_gamma0.fenchelConjugate.isProperPotential
      prob.g_gamma0.fenchelConjugate.convex_epigraph
      prob.g_gamma0.fenchelConjugate.lowerSemicontinuous (alg.lam_pos n) _
  have hg_ineq : (gs (alg.z n ω)).toReal - (gs v).toReal ≤ (alg.lam n)⁻¹ * ⟪v - alg.z n ω,
      alg.z n ω - alg.u n ω + alg.lam n • alg.rL n ω - alg.lam n • prob.K (alg.w n ω)⟫_ℝ := by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hz_sub hv
    rw [innerₗ_apply_apply, real_inner_smul_right, show (alg.u n ω - alg.lam n • alg.rL n ω +
      alg.lam n • prob.K (alg.w n ω)) - alg.z n ω = -(alg.z n ω - alg.u n ω +
      alg.lam n • alg.rL n ω - alg.lam n • prob.K (alg.w n ω)) by abel, inner_neg_right] at h1
    linarith
  have hℓ_ineq :
      prob.ℓ (alg.z n ω) - prob.ℓ v ≤ ⟪gradient prob.ℓ (alg.z n ω), alg.z n ω - v⟫_ℝ := by
    have h1 := prob.ℓ_convex.inner_gradient_sub_le (prob.ℓ_diff (alg.z n ω)) v
    rw [show v - alg.z n ω = -(alg.z n ω - v) by abel, inner_neg_right] at h1; linarith
  have hy_sub : (alg.lam n)⁻¹ • ((alg.w n ω - alg.lam n • alg.rH n ω -
        alg.lam n • prob.K.adjoint (alg.u n ω)) - alg.y n ω) ∈
      TauCeti.subdifferential (innerₗ H) prob.f (alg.y n ω) := by
    rw [alg.y_eq n ω]; exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      prob.f_gamma0.isProperPotential prob.f_gamma0.convex_epigraph
      prob.f_gamma0.lowerSemicontinuous (alg.lam_pos n) _
  have hf_ineq : (prob.f (alg.y n ω)).toReal - (prob.f x).toReal ≤ (alg.lam n)⁻¹ *
      ⟪x - alg.y n ω, alg.y n ω - alg.w n ω + alg.lam n • alg.rH n ω +
        alg.lam n • prob.K.adjoint (alg.u n ω)⟫_ℝ := by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy_sub hx
    rw [innerₗ_apply_apply, real_inner_smul_right, show (alg.w n ω - alg.lam n • alg.rH n ω -
      alg.lam n • prob.K.adjoint (alg.u n ω)) - alg.y n ω = -(alg.y n ω - alg.w n ω +
      alg.lam n • alg.rH n ω + alg.lam n • prob.K.adjoint (alg.u n ω)) by abel,
      inner_neg_right] at h1; linarith
  have hh_ineq : prob.h (alg.y n ω) - prob.h x ≤
      ⟪gradient prob.h (alg.y n ω), alg.y n ω - x⟫_ℝ := by
    have h1 := prob.h_convex.inner_gradient_sub_le (prob.h_diff (alg.y n ω)) x
    rw [show x - alg.y n ω = -(alg.y n ω - x) by abel, inner_neg_right] at h1; linarith
  have hgap_eq : (primalDualGap prob (alg.y n ω, v)).toReal -
      (primalDualGap prob (x, alg.z n ω)).toReal =
      (prob.h (alg.y n ω) - prob.h x) + ((prob.f (alg.y n ω)).toReal - (prob.f x).toReal) +
        ⟪prob.K (alg.y n ω), v⟫_ℝ - ⟪prob.K x, alg.z n ω⟫_ℝ +
        ((gs (alg.z n ω)).toReal - (gs v).toReal) + (prob.ℓ (alg.z n ω) - prob.ℓ v) := by
    rw [primalDualGap_eq_coe prob (y_f_ne_top alg n ω) hv,
      primalDualGap_eq_coe prob hx (z_conj_ne_top alg n ω)]
    simp only [EReal.toReal_coe]; ring
  have hdual_alg : ⟪prob.K (alg.y n ω), v⟫_ℝ - ⟪prob.K (alg.y n ω), alg.z n ω⟫_ℝ +
      (alg.lam n)⁻¹ * ⟪v - alg.z n ω,
        alg.z n ω - alg.u n ω + alg.lam n • alg.rL n ω - alg.lam n • prob.K (alg.w n ω)⟫_ℝ +
      ⟪gradient prob.ℓ (alg.z n ω), alg.z n ω - v⟫_ℝ =
      (alg.lam n)⁻¹ * (⟪v - alg.z n ω, alg.z n ω - alg.u n ω⟫_ℝ +
        ⟪v - alg.z n ω, alg.v (n + 1) ω - alg.z n ω⟫_ℝ) +
      ⟪gradient prob.ℓ (alg.z n ω) - alg.sL n ω, alg.z n ω - v⟫_ℝ := by
    rw [show alg.v (n + 1) ω - alg.z n ω = -(alg.lam n • (alg.sL n ω - alg.rL n ω)) +
        alg.lam n • prob.K (alg.y n ω - alg.w n ω) by rw [alg.v_succ_eq n ω]; abel]
    simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      inner_sub_left, map_sub]
    rw [real_inner_comm (prob.K (alg.y n ω)) v, real_inner_comm (prob.K (alg.y n ω)) (alg.z n ω),
      real_inner_comm (alg.sL n ω) v, real_inner_comm (alg.sL n ω) (alg.z n ω)]
    field_simp [hlam.ne']; ring
  have hprim_alg : ⟪prob.K (alg.y n ω), alg.z n ω⟫_ℝ - ⟪prob.K x, alg.z n ω⟫_ℝ +
      (alg.lam n)⁻¹ * ⟪x - alg.y n ω, alg.y n ω - alg.w n ω + alg.lam n • alg.rH n ω +
        alg.lam n • prob.K.adjoint (alg.u n ω)⟫_ℝ +
      ⟪gradient prob.h (alg.y n ω), alg.y n ω - x⟫_ℝ =
      (alg.lam n)⁻¹ * (⟪x - alg.y n ω, alg.y n ω - alg.w n ω⟫_ℝ +
        ⟪x - alg.y n ω, alg.x (n + 1) ω - alg.y n ω⟫_ℝ) +
      ⟪gradient prob.h (alg.y n ω) - alg.sH n ω, alg.y n ω - x⟫_ℝ := by
    have hadj : ⟪prob.K (alg.y n ω), alg.z n ω⟫_ℝ - ⟪prob.K x, alg.z n ω⟫_ℝ =
        -⟪x - alg.y n ω, prob.K.adjoint (alg.z n ω)⟫_ℝ := by
      rw [← inner_sub_left, ← map_sub, show alg.y n ω - x = -(x - alg.y n ω) by abel,
        map_neg, inner_neg_left, prob.K.adjoint_inner_right]
    rw [hadj, show alg.x (n + 1) ω - alg.y n ω = -(alg.lam n • (alg.sH n ω - alg.rH n ω)) -
        alg.lam n • prob.K.adjoint (alg.z n ω - alg.u n ω) by rw [alg.x_succ_eq n ω]; abel]
    simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      inner_sub_left, map_sub]
    rw [real_inner_comm (alg.sH n ω) x, real_inner_comm (alg.sH n ω) (alg.y n ω)]
    field_simp [hlam.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left (show (primalDualGap prob (alg.y n ω, v)).toReal -
      (primalDualGap prob (x, alg.z n ω)).toReal ≤
      (alg.lam n)⁻¹ * ((⟪x - alg.y n ω, alg.y n ω - alg.w n ω⟫_ℝ +
          ⟪x - alg.y n ω, alg.x (n + 1) ω - alg.y n ω⟫_ℝ) +
        (⟪v - alg.z n ω, alg.z n ω - alg.u n ω⟫_ℝ +
          ⟪v - alg.z n ω, alg.v (n + 1) ω - alg.z n ω⟫_ℝ)) +
      (⟪gradient prob.h (alg.y n ω) - alg.sH n ω, alg.y n ω - x⟫_ℝ +
        ⟪gradient prob.ℓ (alg.z n ω) - alg.sL n ω, alg.z n ω - v⟫_ℝ) by
      linarith [hgap_eq, hh_ineq, hf_ineq, hg_ineq, hℓ_ineq, hdual_alg, hprim_alg])
    (show (0 : ℝ) ≤ 2 * alg.lam n by positivity)
  rw [mul_add, ← mul_assoc (2 * alg.lam n) (alg.lam n)⁻¹, mul_assoc 2 (alg.lam n) (alg.lam n)⁻¹,
    mul_inv_cancel₀ hlam.ne', mul_one, mul_add,
    three_point_inner_identity x (alg.y n ω) (alg.w n ω) (alg.x (n + 1) ω),
    three_point_inner_identity v (alg.z n ω) (alg.u n ω) (alg.v (n + 1) ω)] at hmul; linarith

omit [BorelSpace H] [BorelSpace G] in
private lemma product_extrapolated_sub_sq_le {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P)
    (n : ℕ) (ω : Ω) (x : H) (v : G) :
    ‖alg.w n ω - x‖ ^ 2 + ‖alg.u n ω - v‖ ^ 2 ≤
      (1 + alg.eps n) * (‖alg.x n ω - x‖ ^ 2 + ‖alg.v n ω - v‖ ^ 2) +
        ((alg.eps n) ^ 2 + alg.eps n) := by
  let xPrev := if n = 0 then alg.xNeg1 ω else alg.x (n - 1) ω
  let vPrev := if n = 0 then alg.vNeg1 ω else alg.v (n - 1) ω
  let pCurr := WithLp.toLp 2 (alg.x n ω, alg.v n ω)
  let pPrev := WithLp.toLp 2 (xPrev, vPrev); let pTarg := WithLp.toLp 2 (x, v)
  set α := inertialParam alg.θ (alg.eps n) pCurr pPrev
  have hα_nn := inertialParam_nonneg alg.θ_nonneg (alg.eps_nonneg n) pCurr pPrev
  have hα_bd : α * ‖pCurr - pPrev‖ ≤ alg.eps n := inertialParam_mul_norm_le (alg.eps_nonneg n) _ _
  have hwu_eq : WithLp.toLp 2 (alg.w n ω, alg.u n ω) - pTarg =
      (pCurr - pTarg) + α • (pCurr - pPrev) := by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · exact show alg.w n ω - x = (alg.x n ω - x) + α • (alg.x n ω - xPrev) by
        rw [alg.w_eq n ω]; simp [α, pCurr, pPrev, xPrev, vPrev]; module
    · exact show alg.u n ω - v = (alg.v n ω - v) + α • (alg.v n ω - vPrev) by
        rw [alg.u_eq n ω]; simp [α, pCurr, pPrev, xPrev, vPrev]; module
  have hcs : ⟪pCurr - pTarg, α • (pCurr - pPrev)⟫_ℝ ≤ alg.eps n * ‖pCurr - pTarg‖ := by
    rw [inner_smul_right]
    calc α * ⟪pCurr - pTarg, pCurr - pPrev⟫_ℝ ≤ α * (‖pCurr - pTarg‖ * ‖pCurr - pPrev‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hα_nn
      _ = (α * ‖pCurr - pPrev‖) * ‖pCurr - pTarg‖ := by ring
      _ ≤ alg.eps n * ‖pCurr - pTarg‖ := mul_le_mul_of_nonneg_right hα_bd (norm_nonneg _)
  have hsq_bd : ‖α • (pCurr - pPrev)‖ ^ 2 ≤ (alg.eps n) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    exact pow_le_pow_left₀ (mul_nonneg hα_nn (norm_nonneg _)) hα_bd 2
  have h2norm : 2 * ‖pCurr - pTarg‖ ≤ ‖pCurr - pTarg‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖pCurr - pTarg‖ - 1)]
  have hprod_bound : ‖WithLp.toLp 2 (alg.w n ω - x, alg.u n ω - v)‖ ^ 2 ≤
      (1 + alg.eps n) * ‖WithLp.toLp 2 (alg.x n ω - x, alg.v n ω - v)‖ ^ 2 +
        ((alg.eps n) ^ 2 + alg.eps n) := by
    change ‖WithLp.toLp 2 (alg.w n ω, alg.u n ω) - pTarg‖ ^ 2 ≤
      (1 + alg.eps n) * ‖pCurr - pTarg‖ ^ 2 + ((alg.eps n) ^ 2 + alg.eps n)
    rw [hwu_eq, norm_add_sq_real]; nlinarith [mul_le_mul_of_nonneg_left h2norm (alg.eps_nonneg n)]
  rwa [WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (alg.w n ω - x, alg.u n ω - v)),
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (alg.x n ω - x, alg.v n ω - v))] at hprod_bound

omit [MeasurableSpace H] [BorelSpace H] [MeasurableSpace G] [BorelSpace G] in
private lemma young_add_sq_le {E : Type*} [NormedAddCommGroup E]
    {ε : ℝ} (hε : 0 < ε) (a b : E) : ‖a + b‖ ^ 2 ≤ (1 + 1 / ε) * ‖a‖ ^ 2 + (1 + ε) * ‖b‖ ^ 2 := by
  have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hsq : 0 ≤ (‖a‖ / Real.sqrt ε - Real.sqrt ε * ‖b‖) ^ 2 := sq_nonneg _
  have hsq_expand : (‖a‖ / Real.sqrt ε - Real.sqrt ε * ‖b‖) ^ 2 =
      (1 / ε) * ‖a‖ ^ 2 + ε * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ := by
    rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hε.le]
    have h3 : 2 * (‖a‖ / Real.sqrt ε) * (Real.sqrt ε * ‖b‖) = 2 * ‖a‖ * ‖b‖ := by
      field_simp [(Real.sqrt_pos.2 hε).ne']
    linarith [show ‖a‖ ^ 2 / ε = (1 / ε) * ‖a‖ ^ 2 by ring]
  nlinarith

omit [BorelSpace H] [BorelSpace G] in
private lemma step_residual_pointwise_bound (prob : SaddlePointProblem H G)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (alg : StochasticPrimalDual prob ℱ P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (ω : Ω) :
    let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
    ‖alg.x (n + 1) ω - alg.y n ω‖ ^ 2 + ‖alg.v (n + 1) ω - alg.z n ω‖ ^ 2 ≤
      (alg.lam n) ^ 2 * ((‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
          ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) +
        (1 + 1 / ε) * (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
          ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) +
        (1 + ε) * (μ + ‖prob.K‖) ^ 2 *
          (‖alg.y n ω - alg.w n ω‖ ^ 2 + ‖alg.z n ω - alg.u n ω‖ ^ 2)) +
      2 * (alg.lam n) ^ 2 * (⟪alg.sH n ω - gradient prob.h (alg.y n ω),
          gradient prob.h (alg.y n ω) - alg.rH n ω + prob.K.adjoint (alg.z n ω - alg.u n ω)⟫_ℝ +
        ⟪alg.sL n ω - gradient prob.ℓ (alg.z n ω),
          gradient prob.ℓ (alg.z n ω) - alg.rL n ω - prob.K (alg.y n ω - alg.w n ω)⟫_ℝ) := by
  intro μ
  set dH := gradient prob.h (alg.y n ω) - alg.rH n ω + prob.K.adjoint (alg.z n ω - alg.u n ω)
  set dL := gradient prob.ℓ (alg.z n ω) - alg.rL n ω - prob.K (alg.y n ω - alg.w n ω)
  have hnorm_x : ‖alg.x (n + 1) ω - alg.y n ω‖ ^ 2 = (alg.lam n) ^ 2 *
      (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 + ‖dH‖ ^ 2 +
        2 * ⟪alg.sH n ω - gradient prob.h (alg.y n ω), dH⟫_ℝ) := by
    rw [show alg.x (n + 1) ω - alg.y n ω =
        -(alg.lam n • ((alg.sH n ω - gradient prob.h (alg.y n ω)) + dH)) by
          rw [alg.x_succ_eq n ω]; dsimp only [dH]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (alg.lam_pos n).le, mul_pow, norm_add_sq_real]; ring
  have hnorm_v : ‖alg.v (n + 1) ω - alg.z n ω‖ ^ 2 = (alg.lam n) ^ 2 *
      (‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2 + ‖dL‖ ^ 2 +
        2 * ⟪alg.sL n ω - gradient prob.ℓ (alg.z n ω), dL⟫_ℝ) := by
    rw [show alg.v (n + 1) ω - alg.z n ω =
        -(alg.lam n • ((alg.sL n ω - gradient prob.ℓ (alg.z n ω)) + dL)) by
          rw [alg.v_succ_eq n ω]; dsimp only [dL]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (alg.lam_pos n).le, mul_pow, norm_add_sq_real]; ring
  have hdH_bd : ‖dH‖ ^ 2 ≤ (1 + 1 / ε) * ‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
      (1 + ε) * (μ * ‖alg.y n ω - alg.w n ω‖ + ‖prob.K‖ * ‖alg.z n ω - alg.u n ω‖) ^ 2 := by
    rw [show dH = (gradient prob.h (alg.w n ω) - alg.rH n ω) + ((gradient prob.h (alg.y n ω) -
      gradient prob.h (alg.w n ω)) + prob.K.adjoint (alg.z n ω - alg.u n ω)) by
        dsimp only [dH]; abel]
    have hy := young_add_sq_le hε (gradient prob.h (alg.w n ω) - alg.rH n ω)
      ((gradient prob.h (alg.y n ω) - gradient prob.h (alg.w n ω)) +
        prob.K.adjoint (alg.z n ω - alg.u n ω))
    rw [norm_sub_rev (gradient prob.h (alg.w n ω)) (alg.rH n ω)] at hy
    have hlip : ‖(gradient prob.h (alg.y n ω) - gradient prob.h (alg.w n ω)) +
        prob.K.adjoint (alg.z n ω - alg.u n ω)‖ ≤
        μ * ‖alg.y n ω - alg.w n ω‖ + ‖prob.K‖ * ‖alg.z n ω - alg.u n ω‖ := by
      calc _ ≤ ‖gradient prob.h (alg.y n ω) - gradient prob.h (alg.w n ω)‖ +
              ‖prob.K.adjoint (alg.z n ω - alg.u n ω)‖ := norm_add_le _ _
        _ ≤ (prob.Lh : ℝ) * ‖alg.y n ω - alg.w n ω‖ + ‖prob.K.adjoint‖ * ‖alg.z n ω - alg.u n ω‖ :=
            add_le_add (prob.h_grad_lip.norm_sub_le _ _) (prob.K.adjoint.le_opNorm _)
        _ ≤ μ * ‖alg.y n ω - alg.w n ω‖ + ‖prob.K‖ * ‖alg.z n ω - alg.u n ω‖ := by
            rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint prob.K]
            exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    nlinarith [show (0 : ℝ) < 1 + ε by linarith]
  have hdL_bd : ‖dL‖ ^ 2 ≤ (1 + 1 / ε) * ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2 +
      (1 + ε) * (μ * ‖alg.z n ω - alg.u n ω‖ + ‖prob.K‖ * ‖alg.y n ω - alg.w n ω‖) ^ 2 := by
    rw [show dL = (gradient prob.ℓ (alg.u n ω) - alg.rL n ω) + ((gradient prob.ℓ (alg.z n ω) -
      gradient prob.ℓ (alg.u n ω)) - prob.K (alg.y n ω - alg.w n ω)) by dsimp only [dL]; abel]
    have hy := young_add_sq_le hε (gradient prob.ℓ (alg.u n ω) - alg.rL n ω)
      ((gradient prob.ℓ (alg.z n ω) - gradient prob.ℓ (alg.u n ω)) -
        prob.K (alg.y n ω - alg.w n ω))
    rw [norm_sub_rev (gradient prob.ℓ (alg.u n ω)) (alg.rL n ω)] at hy
    have hlip : ‖(gradient prob.ℓ (alg.z n ω) - gradient prob.ℓ (alg.u n ω)) -
        prob.K (alg.y n ω - alg.w n ω)‖ ≤
        μ * ‖alg.z n ω - alg.u n ω‖ + ‖prob.K‖ * ‖alg.y n ω - alg.w n ω‖ := by
      calc _ ≤ ‖gradient prob.ℓ (alg.z n ω) - gradient prob.ℓ (alg.u n ω)‖ +
              ‖prob.K (alg.y n ω - alg.w n ω)‖ := norm_sub_le _ _
        _ ≤ (prob.Lℓ : ℝ) * ‖alg.z n ω - alg.u n ω‖ + ‖prob.K‖ * ‖alg.y n ω - alg.w n ω‖ :=
            add_le_add (prob.ℓ_grad_lip.norm_sub_le _ _) (prob.K.le_opNorm _)
        _ ≤ μ * ‖alg.z n ω - alg.u n ω‖ + ‖prob.K‖ * ‖alg.y n ω - alg.w n ω‖ :=
            add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    nlinarith [show (0 : ℝ) < 1 + ε by linarith]
  set a : ℝ := ‖alg.y n ω - alg.w n ω‖; set b : ℝ := ‖alg.z n ω - alg.u n ω‖
  have hcross : (μ * a + ‖prob.K‖ * b) ^ 2 + (μ * b + ‖prob.K‖ * a) ^ 2 ≤
      (μ + ‖prob.K‖) ^ 2 * (a ^ 2 + b ^ 2) := by
    have hid : (μ + ‖prob.K‖) ^ 2 * (a ^ 2 + b ^ 2) -
        ((μ * a + ‖prob.K‖ * b) ^ 2 + (μ * b + ‖prob.K‖ * a) ^ 2) =
        2 * μ * ‖prob.K‖ * (a - b) ^ 2 := by ring
    nlinarith [sq_nonneg (a - b), mul_nonneg (le_trans prob.Lh.coe_nonneg (le_max_left (prob.Lh : ℝ)
      (prob.Lℓ : ℝ))) (norm_nonneg prob.K)]
  have hmul_le : (alg.lam n) ^ 2 * (‖dH‖ ^ 2 + ‖dL‖ ^ 2) ≤ (alg.lam n) ^ 2 * ((1 + 1 / ε) *
      (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) +
      (1 + ε) * (μ + ‖prob.K‖) ^ 2 * (a ^ 2 + b ^ 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [show (0 : ℝ) < 1 + ε by linarith]) (sq_nonneg _)
  rw [hnorm_x, hnorm_v]; linarith
private lemma memLp_lipschitz {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {P : Measure Ω} [IsFiniteMeasure P]
    {B : E₁ → E₂} {L : ℝ≥0} (hB_lip : LipschitzWith L B) {f : Ω → E₁} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ B (f ω)) 2 P := by
  have hmeas := hB_lip.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hdiff : MemLp (fun ω ↦ B (f ω) - B 0) 2 P := by
    refine MemLp.of_le_mul (c := (L : ℝ)) hf.norm (hmeas.sub aestronglyMeasurable_const) ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg] using hB_lip.norm_sub_le (f ω) 0
  convert hdiff.add (memLp_const (B 0)) using 1; ext ω; simp
private lemma integrable_inner_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hmeas := (continuous_inner (𝕜 := ℝ) (E := E)).comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine (hf.norm.integrable_mul hg.norm).mono' hmeas ?_
  filter_upwards with ω; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f ω) (g ω)
private lemma integrable_norm_sq_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa [real_inner_self_eq_norm_sq] using integrable_inner_L2 hf hf
private lemma integral_inner_unbiased_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {s μ Y : Ω → E} (hs_L2 : MemLp s 2 P) (hμ_meas : StronglyMeasurable[𝒢] μ)
    (hμ_L2 : MemLp μ 2 P) (hY_meas : StronglyMeasurable[𝒢] Y) (hY_L2 : MemLp Y 2 P)
    (hunb : P[s | 𝒢] =ᵐ[P] μ) : ∫ ω, ⟪s ω - μ ω, Y ω⟫_ℝ ∂P = 0 := by
  have hdiff_L2 := hs_L2.sub hμ_L2
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hY_meas
    (integrable_inner_L2 hY_L2 hdiff_L2) (hdiff_L2.integrable one_le_two)
  have hsub := condExp_sub (hs_L2.integrable one_le_two) (hμ_L2.integrable one_le_two) 𝒢
  have hself := condExp_of_stronglyMeasurable h𝒢 hμ_meas (hμ_L2.integrable one_le_two)
  have hce0 : P[fun ω ↦ ⟪Y ω, s ω - μ ω⟫_ℝ | 𝒢] =ᵐ[P] 0 := by
    filter_upwards [hpull, hsub, hunb] with ω hp hs1 hs2
    change P[fun ω' ↦ ((innerSL ℝ) (Y ω')) ((s - μ) ω') | 𝒢] ω = 0
    rw [hp, hs1, Pi.sub_apply, hself, hs2, sub_self, map_zero]
  rw [show (fun ω ↦ ⟪s ω - μ ω, Y ω⟫_ℝ) = fun ω ↦ ⟪Y ω, s ω - μ ω⟫_ℝ from
    funext fun _ ↦ real_inner_comm _ _, ← integral_condExp h𝒢]
  exact (integral_congr_ae hce0).trans (integral_zero (α := Ω) (G := ℝ))
private lemma exists_affine_minorant_toReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal}
    (hφ : VariationalAnalysis.InGamma0 φ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ z : E, φ z ≠ ⊤ → ℓ z + c ≤ (φ z).toReal := by
  let x₀ : E := VariationalAnalysis.proximalOp φ 1 0
  have hsub : (1 : ℝ)⁻¹ • (0 - x₀) ∈ TauCeti.subdifferential (innerₗ E) φ x₀ :=
    VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous zero_lt_one 0
  refine ⟨innerSL ℝ (-x₀), (φ x₀).toReal + ⟪x₀, x₀⟫_ℝ, fun z hz ↦ ?_⟩
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hz
  simp only [innerₗ_apply_apply, inv_one, one_smul, zero_sub, inner_neg_right, inner_sub_left,
    innerSL_apply_apply, inner_neg_left, real_inner_comm z x₀] at h1 ⊢; linarith
private lemma integrable_toReal_gap_diff_of_upper {prob : SaddlePointProblem H G}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → H} {Z : Ω → G}
    (hY_meas : Measurable Y) (hZ_meas : Measurable Z) (hY_L2 : MemLp Y 2 P) (hZ_L2 : MemLp Z 2 P)
    (hY_f : ∀ ω, prob.f (Y ω) ≠ ⊤)
    (hZ_g : ∀ ω, TauCeti.fenchelConjugate (innerₗ G) prob.g (Z ω) ≠ ⊤)
    {x : H} {v : G} (hx : prob.f x ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤)
    {U : Ω → ℝ} (hU_int : Integrable U P)
    (hU_le : ∀ ω, (primalDualGap prob (Y ω, v)).toReal -
      (primalDualGap prob (x, Z ω)).toReal ≤ U ω) :
    Integrable (fun ω ↦
      (primalDualGap prob (Y ω, v)).toReal - (primalDualGap prob (x, Z ω)).toReal) P := by
  have hfy_meas := measurable_ereal_toReal.comp
    (prob.f_gamma0.lowerSemicontinuous.measurable.comp hY_meas)
  have hgz_meas := measurable_ereal_toReal.comp
    ((TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ prob.g).measurable.comp hZ_meas)
  let c₀ : ℝ := (TauCeti.fenchelConjugate (innerₗ G) prob.g v).toReal + prob.ℓ v +
    prob.h x + (prob.f x).toReal
  have hmeas : AEStronglyMeasurable (fun ω ↦
      (primalDualGap prob (Y ω, v)).toReal - (primalDualGap prob (x, Z ω)).toReal) P := by
    have heq : (fun ω ↦
        (primalDualGap prob (Y ω, v)).toReal - (primalDualGap prob (x, Z ω)).toReal) =
        fun ω ↦ (prob.h (Y ω) + ⟪prob.K (Y ω), v⟫_ℝ - c₀) + (prob.f (Y ω)).toReal +
          ((TauCeti.fenchelConjugate (innerₗ G) prob.g (Z ω)).toReal +
            (prob.ℓ (Z ω) - ⟪prob.K x, Z ω⟫_ℝ)) := funext fun ω ↦ by
      rw [primalDualGap_eq_coe prob (hY_f ω) hv, primalDualGap_eq_coe prob hx (hZ_g ω),
        EReal.toReal_coe, EReal.toReal_coe]; dsimp only [c₀]; ring
    rw [heq]
    have hc1 : Continuous (fun y : H ↦ prob.h y + ⟪prob.K y, v⟫_ℝ - c₀) := by
      have := prob.h_diff.continuous; fun_prop
    have hc2 : Continuous (fun z : G ↦ prob.ℓ z - ⟪prob.K x, z⟫_ℝ) := by
      have := prob.ℓ_diff.continuous; fun_prop
    exact (((hc1.measurable.comp hY_meas).fun_add hfy_meas).fun_add
      (hgz_meas.fun_add (hc2.measurable.comp hZ_meas))).aestronglyMeasurable
  obtain ⟨ℓf, cf, hmin_f⟩ := exists_affine_minorant_toReal prob.f_gamma0
  obtain ⟨ℓg, cg, hmin_g⟩ := exists_affine_minorant_toReal prob.g_gamma0.fenchelConjugate
  have hL_int : Integrable (fun ω ↦
      (⟪gradient prob.h x, Y ω - x⟫_ℝ + ℓf (Y ω) + ⟪prob.K (Y ω), v⟫_ℝ) +
        (ℓg (Z ω) + ⟪gradient prob.ℓ v, Z ω - v⟫_ℝ - ⟪prob.K x, Z ω⟫_ℝ) +
        (cf + cg - ((TauCeti.fenchelConjugate (innerₗ G) prob.g v).toReal +
          (prob.f x).toReal))) P :=
    ((((integrable_inner_L2 (memLp_const (gradient prob.h x)) (hY_L2.sub (memLp_const x))).add
        (ℓf.integrable_comp (hY_L2.integrable one_le_two))).add
      (integrable_inner_L2 (memLp_lipschitz prob.K.lipschitzWith hY_L2) (memLp_const v))).add
      (((ℓg.integrable_comp (hZ_L2.integrable one_le_two)).add
        (integrable_inner_L2 (memLp_const (gradient prob.ℓ v)) (hZ_L2.sub (memLp_const v)))).sub
        (integrable_inner_L2 (memLp_const (prob.K x)) hZ_L2))).add (integrable_const _)
  refine integrable_of_le_of_le hmeas (Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall hU_le) hL_int hU_int
  dsimp only; rw [primalDualGap_eq_coe prob (hY_f ω) hv, primalDualGap_eq_coe prob hx (hZ_g ω),
    EReal.toReal_coe, EReal.toReal_coe]
  have hh := prob.h_convex.inner_gradient_sub_le (prob.h_diff x) (Y ω)
  have hℓ := prob.ℓ_convex.inner_gradient_sub_le (prob.ℓ_diff v) (Z ω)
  have hf := hmin_f (Y ω) (hY_f ω); have hg := hmin_g (Z ω) (hZ_g ω)
  change ⟪gradient prob.h x, Y ω - x⟫_ℝ ≤ prob.h (Y ω) - prob.h x at hh
  change ⟪gradient prob.ℓ v, Z ω - v⟫_ℝ ≤ prob.ℓ (Z ω) - prob.ℓ v at hℓ; linarith
private lemma integrable_toReal_gap_diff {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] (alg : StochasticPrimalDual prob ℱ P)
    {x : H} {v : G} (hx : prob.f x ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤) (n : ℕ) :
    Integrable (fun ω ↦ (primalDualGap prob (alg.y n ω, v)).toReal -
      (primalDualGap prob (x, alg.z n ω)).toReal) P := by
  have hU_int := (((((integrable_norm_sq_L2 ((alg.w_memLp n).sub (memLp_const x))).add
      (integrable_norm_sq_L2 ((alg.u_memLp n).sub (memLp_const v)))).sub
    ((integrable_norm_sq_L2 ((alg.x_memLp (n + 1)).sub (memLp_const x))).add
      (integrable_norm_sq_L2 ((alg.v_memLp (n + 1)).sub (memLp_const v))))).sub
    ((integrable_norm_sq_L2 ((alg.y_memLp n).sub (alg.w_memLp n))).add
      (integrable_norm_sq_L2 ((alg.z_memLp n).sub (alg.u_memLp n))))).add
    ((integrable_norm_sq_L2 ((alg.x_memLp (n + 1)).sub (alg.y_memLp n))).add
      (integrable_norm_sq_L2 ((alg.v_memLp (n + 1)).sub (alg.z_memLp n))))).add
    (((integrable_inner_L2 ((memLp_lipschitz prob.h_grad_lip (alg.y_memLp n)).sub (alg.sH_memLp n))
        ((alg.y_memLp n).sub (memLp_const x))).add
      (integrable_inner_L2 ((memLp_lipschitz prob.ℓ_grad_lip (alg.z_memLp n)).sub (alg.sL_memLp n))
        ((alg.z_memLp n).sub (memLp_const v)))).const_mul (2 * alg.lam n))
  refine integrable_toReal_gap_diff_of_upper ((alg.y_adapted n).measurable.mono (ℱ.le n) le_rfl)
    ((alg.z_adapted n).measurable.mono (ℱ.le n) le_rfl)
    (alg.y_memLp n) (alg.z_memLp n) (y_f_ne_top alg n) (z_conj_ne_top alg n) hx hv
    (hU_int.div_const (2 * alg.lam n))
    fun ω ↦ (le_div_iff₀ (mul_pos zero_lt_two (alg.lam_pos n))).2 ?_
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pointwise_gap_descent alg n ω hx hv]
private lemma integral_inner_unbiased_symm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {s μ Y : Ω → E} (hs_L2 : MemLp s 2 P) (hμ_meas : StronglyMeasurable[𝒢] μ)
    (hμ_L2 : MemLp μ 2 P) (hY_meas : StronglyMeasurable[𝒢] Y) (hY_L2 : MemLp Y 2 P)
    (hunb : P[s | 𝒢] =ᵐ[P] μ) : ∫ ω, ⟪μ ω - s ω, Y ω⟫_ℝ ∂P = 0 := by
  have h1 := integral_inner_unbiased_eq_zero h𝒢 hs_L2 hμ_meas hμ_L2 hY_meas hY_L2 hunb
  rw [show (fun ω ↦ ⟪μ ω - s ω, Y ω⟫_ℝ) = fun ω ↦ -⟪s ω - μ ω, Y ω⟫_ℝ from
    funext fun _ ↦ by rw [← inner_neg_left]; congr 1; abel, integral_neg, h1, neg_zero]
private lemma integral_linear_step_bound {P : Measure Ω} [IsProbabilityMeasure P]
    (g x0 x1 s r b11 b12 b21 b22 : Ω → ℝ) (c_lam c_eps c_s c_r c_b1 c_b2 c_const : ℝ)
    (hg : Integrable g P) (hx0 : Integrable x0 P) (hx1 : Integrable x1 P)
    (hs : Integrable s P) (hr : Integrable r P) (hb11 : Integrable b11 P)
    (hb12 : Integrable b12 P) (hb21 : Integrable b21 P) (hb22 : Integrable b22 P)
    (h0_11 : ∫ ω, b11 ω ∂P = 0) (h0_12 : ∫ ω, b12 ω ∂P = 0)
    (h0_21 : ∫ ω, b21 ω ∂P = 0) (h0_22 : ∫ ω, b22 ω ∂P = 0)
    (hpt : ∀ ω, c_lam * g ω ≤ (c_eps * x0 ω - x1 ω) + c_s * s ω + c_r * r ω + c_const +
      (c_b1 * (b11 ω + b12 ω) + c_b2 * (b21 ω + b22 ω))) :
    c_lam * ∫ ω, g ω ∂P ≤ (c_eps * ∫ ω, x0 ω ∂P - ∫ ω, x1 ω ∂P) +
      c_s * ∫ ω, s ω ∂P + c_r * ∫ ω, r ω ∂P + c_const := by
  let fA : Ω → ℝ := fun ω ↦ (c_eps * x0 ω - x1 ω) + c_s * s ω + c_r * r ω + c_const
  let fB : Ω → ℝ := fun ω ↦ c_b1 * (b11 ω + b12 ω) + c_b2 * (b21 ω + b22 ω)
  have hA1 : Integrable (fun ω ↦ c_eps * x0 ω - x1 ω) P := (hx0.const_mul c_eps).sub hx1
  have hA12 : Integrable (fun ω ↦ (c_eps * x0 ω - x1 ω) + c_s * s ω) P := hA1.add (hs.const_mul c_s)
  have hA123 : Integrable (fun ω ↦ (c_eps * x0 ω - x1 ω) + c_s * s ω + c_r * r ω) P :=
    hA12.add (hr.const_mul c_r)
  have hA : Integrable fA P := hA123.add (integrable_const c_const)
  have hB1 : Integrable (fun ω ↦ c_b1 * (b11 ω + b12 ω)) P := (hb11.add hb12).const_mul c_b1
  have hB2 : Integrable (fun ω ↦ c_b2 * (b21 ω + b22 ω)) P := (hb21.add hb22).const_mul c_b2
  have hB : Integrable fB P := hB1.add hB2
  have hmono : c_lam * ∫ ω, g ω ∂P ≤ ∫ ω, (fA ω + fB ω) ∂P := by
    rw [← integral_const_mul]; exact integral_mono (hg.const_mul c_lam) (hA.add hB) hpt
  have hAB : ∫ ω, (fA ω + fB ω) ∂P = (∫ ω, fA ω ∂P) + ∫ ω, fB ω ∂P := integral_add hA hB
  have hB0 : ∫ ω, fB ω ∂P = 0 := by
    have h1 : ∫ ω, c_b1 * (b11 ω + b12 ω) ∂P = 0 := by
      rw [integral_const_mul, integral_add hb11 hb12, h0_11, h0_12, add_zero, mul_zero]
    have h2 : ∫ ω, c_b2 * (b21 ω + b22 ω) ∂P = 0 := by
      rw [integral_const_mul, integral_add hb21 hb22, h0_21, h0_22, add_zero, mul_zero]
    exact (integral_add hB1 hB2).trans (by rw [h1, h2, add_zero])
  have hAeq : ∫ ω, fA ω ∂P = (c_eps * ∫ ω, x0 ω ∂P - ∫ ω, x1 ω ∂P) +
      c_s * ∫ ω, s ω ∂P + c_r * ∫ ω, r ω ∂P + c_const := by
    have h1 := (integral_sub (hx0.const_mul c_eps) hx1).trans (by rw [integral_const_mul])
    have h2 := (integral_add hA1 (hs.const_mul c_s)).trans (by rw [integral_const_mul])
    have h3 := (integral_add hA12 (hr.const_mul c_r)).trans (by rw [integral_const_mul])
    have h4 := (integral_add hA123 (integrable_const c_const)).trans
      (by rw [integral_const, probReal_univ, one_smul])
    linarith [show ∫ ω, fA ω ∂P =
      ∫ ω, ((c_eps * x0 ω - x1 ω) + c_s * s ω + c_r * r ω + c_const) ∂P from rfl]
  linarith
private lemma expected_gap_descent_step {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (alg : StochasticPrimalDual prob ℱ P) {ε : ℝ} (hε : 0 < ε)
    (hlam : let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
      ∀ n, alg.lam n * (Real.sqrt (1 + ε) * (μ + ‖prob.K‖)) < 1)
    {x : H} {v : G} (hx : prob.f x ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤) (n : ℕ) :
    2 * alg.lam n * (∫ ω, ((primalDualGap prob (alg.y n ω, v)).toReal -
          (primalDualGap prob (x, alg.z n ω)).toReal) ∂P) ≤
      (1 + alg.eps n) * (∫ ω, (‖alg.x n ω - x‖ ^ 2 + ‖alg.v n ω - v‖ ^ 2) ∂P) -
        (∫ ω, (‖alg.x (n + 1) ω - x‖ ^ 2 + ‖alg.v (n + 1) ω - v‖ ^ 2) ∂P) +
        stepNoiseBound alg ε n := by
  let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
  have hgh_y_L2 := memLp_lipschitz prob.h_grad_lip (alg.y_memLp n)
  have hgl_z_L2 := memLp_lipschitz prob.ℓ_grad_lip (alg.z_memLp n)
  have hgh_w_L2 := memLp_lipschitz prob.h_grad_lip (alg.w_memLp n)
  have hgl_u_L2 := memLp_lipschitz prob.ℓ_grad_lip (alg.u_memLp n)
  have hgh_y_meas := prob.h_grad_lip.continuous.comp_stronglyMeasurable (alg.y_adapted n)
  have hgl_z_meas := prob.ℓ_grad_lip.continuous.comp_stronglyMeasurable (alg.z_adapted n)
  have hKadj_L2 :=
    memLp_lipschitz prob.K.adjoint.lipschitzWith ((alg.z_memLp n).sub (alg.u_memLp n))
  have hK_L2 := memLp_lipschitz prob.K.lipschitzWith ((alg.y_memLp n).sub (alg.w_memLp n))
  have hstep_coeff : (1 + ε) * (μ + ‖prob.K‖) ^ 2 * (alg.lam n) ^ 2 ≤ 1 := by
    have h1e : 0 < 1 + ε := by linarith
    have hμK_nn : 0 ≤ μ + ‖prob.K‖ :=
      add_nonneg (le_trans prob.Lh.coe_nonneg (le_max_left _ _)) (norm_nonneg _)
    have hsq := pow_le_pow_left₀
      (mul_nonneg (alg.lam_pos n).le (mul_nonneg (Real.sqrt_nonneg _) hμK_nn))
      (hlam n).le 2
    have hsq_eq : (alg.lam n * (Real.sqrt (1 + ε) * (μ + ‖prob.K‖))) ^ 2 =
        (1 + ε) * (μ + ‖prob.K‖) ^ 2 * (alg.lam n) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1e.le]; ring
    linarith
  have hpt : ∀ ω, 2 * alg.lam n * ((primalDualGap prob (alg.y n ω, v)).toReal -
      (primalDualGap prob (x, alg.z n ω)).toReal) ≤
      ((1 + alg.eps n) * (‖alg.x n ω - x‖ ^ 2 + ‖alg.v n ω - v‖ ^ 2) -
        (‖alg.x (n + 1) ω - x‖ ^ 2 + ‖alg.v (n + 1) ω - v‖ ^ 2)) +
      (alg.lam n) ^ 2 * (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
        ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) +
      ((1 + 1 / ε) * (alg.lam n) ^ 2) * (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) + ((alg.eps n) ^ 2 + alg.eps n) +
      ((2 * alg.lam n) * (⟪gradient prob.h (alg.y n ω) - alg.sH n ω, alg.y n ω - x⟫_ℝ +
          ⟪gradient prob.ℓ (alg.z n ω) - alg.sL n ω, alg.z n ω - v⟫_ℝ) +
        (2 * (alg.lam n) ^ 2) * (⟪alg.sH n ω - gradient prob.h (alg.y n ω),
            gradient prob.h (alg.y n ω) - alg.rH n ω + prob.K.adjoint (alg.z n ω - alg.u n ω)⟫_ℝ +
          ⟪alg.sL n ω - gradient prob.ℓ (alg.z n ω),
            gradient prob.ℓ (alg.z n ω) - alg.rL n ω - prob.K (alg.y n ω - alg.w n ω)⟫_ℝ)) := by
    intro ω; have h1 := pointwise_gap_descent alg n ω hx hv
    have h2 := product_extrapolated_sub_sq_le alg n ω x v
    have h3 := step_residual_pointwise_bound prob alg hε n ω; dsimp only at h3
    have hm := mul_le_mul_of_nonneg_right hstep_coeff
      (show 0 ≤ ‖alg.y n ω - alg.w n ω‖ ^ 2 + ‖alg.z n ω - alg.u n ω‖ ^ 2 by positivity)
    rw [one_mul] at hm; linarith [show (alg.lam n) ^ 2 * ((1 + ε) * (μ + ‖prob.K‖) ^ 2 *
      (‖alg.y n ω - alg.w n ω‖ ^ 2 + ‖alg.z n ω - alg.u n ω‖ ^ 2)) =
      ((1 + ε) * (μ + ‖prob.K‖) ^ 2 * (alg.lam n) ^ 2) *
        (‖alg.y n ω - alg.w n ω‖ ^ 2 + ‖alg.z n ω - alg.u n ω‖ ^ 2) by ring]
  have hx0_int : Integrable (fun ω ↦ ‖alg.x n ω - x‖ ^ 2 + ‖alg.v n ω - v‖ ^ 2) P :=
    (integrable_norm_sq_L2 ((alg.x_memLp n).sub (memLp_const x))).add
      (integrable_norm_sq_L2 ((alg.v_memLp n).sub (memLp_const v)))
  have hx1_int : Integrable (fun ω ↦ ‖alg.x (n + 1) ω - x‖ ^ 2 + ‖alg.v (n + 1) ω - v‖ ^ 2) P :=
    (integrable_norm_sq_L2 ((alg.x_memLp (n + 1)).sub (memLp_const x))).add
      (integrable_norm_sq_L2 ((alg.v_memLp (n + 1)).sub (memLp_const v)))
  have hs_int : Integrable (fun ω ↦ ‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
      ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) P :=
    (integrable_norm_sq_L2 ((alg.sH_memLp n).sub hgh_y_L2)).add
      (integrable_norm_sq_L2 ((alg.sL_memLp n).sub hgl_z_L2))
  have hr_int : Integrable (fun ω ↦ ‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
      ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) P :=
    (integrable_norm_sq_L2 ((alg.rH_memLp n).sub hgh_w_L2)).add
      (integrable_norm_sq_L2 ((alg.rL_memLp n).sub hgl_u_L2))
  have hb11_int :
      Integrable (fun ω ↦ ⟪gradient prob.h (alg.y n ω) - alg.sH n ω, alg.y n ω - x⟫_ℝ) P :=
    integrable_inner_L2 (hgh_y_L2.sub (alg.sH_memLp n)) ((alg.y_memLp n).sub (memLp_const x))
  have hb12_int :
      Integrable (fun ω ↦ ⟪gradient prob.ℓ (alg.z n ω) - alg.sL n ω, alg.z n ω - v⟫_ℝ) P :=
    integrable_inner_L2 (hgl_z_L2.sub (alg.sL_memLp n)) ((alg.z_memLp n).sub (memLp_const v))
  have hb21_int : Integrable (fun ω ↦ ⟪alg.sH n ω - gradient prob.h (alg.y n ω),
      gradient prob.h (alg.y n ω) - alg.rH n ω + prob.K.adjoint (alg.z n ω - alg.u n ω)⟫_ℝ) P :=
    integrable_inner_L2 ((alg.sH_memLp n).sub hgh_y_L2)
      ((hgh_y_L2.sub (alg.rH_memLp n)).add hKadj_L2)
  have hb22_int : Integrable (fun ω ↦ ⟪alg.sL n ω - gradient prob.ℓ (alg.z n ω),
      gradient prob.ℓ (alg.z n ω) - alg.rL n ω - prob.K (alg.y n ω - alg.w n ω)⟫_ℝ) P :=
    integrable_inner_L2 ((alg.sL_memLp n).sub hgl_z_L2)
      ((hgl_z_L2.sub (alg.rL_memLp n)).sub hK_L2)
  have h0_11 : ∫ ω, ⟪gradient prob.h (alg.y n ω) - alg.sH n ω, alg.y n ω - x⟫_ℝ ∂P = 0 :=
    integral_inner_unbiased_symm_eq_zero (ℱ.le n) (alg.sH_memLp n) hgh_y_meas hgh_y_L2
      ((alg.y_adapted n).sub stronglyMeasurable_const) ((alg.y_memLp n).sub (memLp_const x))
      (alg.sH_unbiased n)
  have h0_12 : ∫ ω, ⟪gradient prob.ℓ (alg.z n ω) - alg.sL n ω, alg.z n ω - v⟫_ℝ ∂P = 0 :=
    integral_inner_unbiased_symm_eq_zero (ℱ.le n) (alg.sL_memLp n) hgl_z_meas hgl_z_L2
      ((alg.z_adapted n).sub stronglyMeasurable_const) ((alg.z_memLp n).sub (memLp_const v))
      (alg.sL_unbiased n)
  have h0_21 : ∫ ω, ⟪alg.sH n ω - gradient prob.h (alg.y n ω),
      gradient prob.h (alg.y n ω) - alg.rH n ω + prob.K.adjoint (alg.z n ω - alg.u n ω)⟫_ℝ ∂P =
      0 := integral_inner_unbiased_eq_zero (ℱ.le n) (alg.sH_memLp n) hgh_y_meas hgh_y_L2
    ((hgh_y_meas.sub (alg.rH_adapted n)).add (prob.K.adjoint.continuous.comp_stronglyMeasurable
      ((alg.z_adapted n).sub (alg.u_adapted n))))
    ((hgh_y_L2.sub (alg.rH_memLp n)).add hKadj_L2) (alg.sH_unbiased n)
  have h0_22 : ∫ ω, ⟪alg.sL n ω - gradient prob.ℓ (alg.z n ω),
      gradient prob.ℓ (alg.z n ω) - alg.rL n ω - prob.K (alg.y n ω - alg.w n ω)⟫_ℝ ∂P = 0 :=
    integral_inner_unbiased_eq_zero (ℱ.le n) (alg.sL_memLp n) hgl_z_meas hgl_z_L2
      ((hgl_z_meas.sub (alg.rL_adapted n)).sub (prob.K.continuous.comp_stronglyMeasurable
        ((alg.y_adapted n).sub (alg.w_adapted n))))
      ((hgl_z_L2.sub (alg.rL_memLp n)).sub hK_L2) (alg.sL_unbiased n)
  have hres := integral_linear_step_bound _ _ _ _ _ _ _ _ _ (2 * alg.lam n) (1 + alg.eps n)
    ((alg.lam n) ^ 2) ((1 + 1 / ε) * (alg.lam n) ^ 2) (2 * alg.lam n) (2 * (alg.lam n) ^ 2)
    ((alg.eps n) ^ 2 + alg.eps n) (integrable_toReal_gap_diff alg hx hv n)
    hx0_int hx1_int hs_int hr_int hb11_int hb12_int hb21_int hb22_int h0_11 h0_12 h0_21 h0_22 hpt
  dsimp only [stepNoiseBound, gradVarTerm]; linarith
private lemma summable_sq_add_self_of_nonneg {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hu_sum : Summable u) : Summable (fun n ↦ (u n) ^ 2 + u n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hu_sum.tendsto_atTop_zero).2 1 zero_lt_one)
  have hsq : Summable (fun n ↦ (u n) ^ 2) := by
    rw [← summable_nat_add_iff N] at hu_sum ⊢
    refine hu_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hlt := (hN (n + N) (Nat.le_add_left N n)).le; have hnn := hu_nn (n + N); nlinarith
  exact hsq.add hu_sum
private lemma telescoping_ergodic_recurrence {lam eps E Gseq d : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n) (heps_nn : ∀ n, 0 ≤ eps n) (heps_sum : Summable eps)
    (hE_nn : ∀ n, 0 ≤ E n) (hG_nn : ∀ n, 0 ≤ Gseq n) (hd_nn : ∀ n, 0 ≤ d n) (hd_sum : Summable d)
    (hstep : ∀ n, 2 * lam n * Gseq n ≤ (1 + eps n) * E n - E (n + 1) + d n) (N : ℕ) :
    2 * ∑ n ∈ Finset.range (N + 1), lam n * Gseq n ≤
      (1 + (∑' n, eps n) * (∏' n, (1 + eps n))) * (E 0 + ∑' n, d n) := by
  set S := ∑' n, eps n; set T := ∏' n, (1 + eps n); set C := ∑' n, d n
  have hmult : Multipliable (fun n ↦ 1 + eps n) := Real.multipliable_one_add_of_summable heps_sum
  have hP_ge1 : ∀ k : ℕ, 1 ≤ ∏ i ∈ Finset.range k, (1 + eps i) := fun k ↦ by
    induction k with | zero => simp | succ m ihm =>
      rw [Finset.prod_range_succ]; nlinarith [heps_nn m]
  have hP_le : ∀ k : ℕ, ∏ i ∈ Finset.range k, (1 + eps i) ≤ T := fun k ↦ by
    refine ge_of_tendsto hmult.hasProd.tendsto_prod_nat (eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.prod_range_succ]
      have h0 : 0 ≤ ∏ i ∈ Finset.range (k + d), (1 + eps i) := zero_le_one.trans (hP_ge1 (k + d))
      nlinarith [heps_nn (k + d), ih (Nat.le_add_right k d)]
  have hT_ge1 : 1 ≤ T := by simpa using hP_le 0
  have hE_unif : ∀ n : ℕ, E n ≤ T * (E 0 + C) := by
    have hE_fin : ∀ n : ℕ, E n ≤
        (∏ i ∈ Finset.range n, (1 + eps i)) * (E 0 + ∑ i ∈ Finset.range n, d i) := fun n ↦ by
      induction n with | zero => simp | succ m ihm =>
        have hrec : E (m + 1) ≤ (1 + eps m) * E m + d m := by
          linarith [hstep m, mul_nonneg (mul_nonneg zero_le_two (hlam_nn m)) (hG_nn m)]
        have h1e_ihm :=
          mul_le_mul_of_nonneg_left ihm (by linarith [heps_nn m] : (0 : ℝ) ≤ 1 + eps m)
        have hmul_ge1 : 1 ≤ (∏ i ∈ Finset.range m, (1 + eps i)) * (1 + eps m) := by
          nlinarith [hP_ge1 m, heps_nn m]
        rw [Finset.prod_range_succ, Finset.sum_range_succ]; nlinarith [hd_nn m]
    intro n; have hD_le := hd_sum.sum_le_tsum (Finset.range n) fun i _ ↦ hd_nn i
    exact (hE_fin n).trans (mul_le_mul (hP_le n) (by linarith)
      (add_nonneg (hE_nn 0) (Finset.sum_nonneg fun i _ ↦ hd_nn i)) (zero_le_one.trans hT_ge1))
  have h1 : 2 * ∑ n ∈ Finset.range (N + 1), lam n * Gseq n =
      ∑ n ∈ Finset.range (N + 1), 2 * lam n * Gseq n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ n ∈ Finset.range (N + 1), ((1 + eps n) * E n - E (n + 1) + d n) =
      (∑ n ∈ Finset.range (N + 1), (E n - E (n + 1))) +
        (∑ n ∈ Finset.range (N + 1), eps n * E n) + (∑ n ∈ Finset.range (N + 1), d n) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have heps_sum_le := heps_sum.sum_le_tsum (Finset.range (N + 1)) fun i _ ↦ heps_nn i
  have hTC_nn : 0 ≤ T * (E 0 + C) :=
    mul_nonneg (zero_le_one.trans hT_ge1) (add_nonneg (hE_nn 0) (tsum_nonneg hd_nn))
  have heps_bd : ∑ n ∈ Finset.range (N + 1), eps n * E n ≤ S * (T * (E 0 + C)) :=
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hE_unif n) (heps_nn n)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right heps_sum_le hTC_nn)
  have hsum_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.range (N + 1)) ↦ hstep n
  rw [Finset.sum_range_sub' E (N + 1)] at h2
  have hd_bd := hd_sum.sum_le_tsum (Finset.range (N + 1)) fun i _ ↦ hd_nn i
  have hST : S * (T * (E 0 + C)) = S * T * (E 0 + C) := by ring
  linarith [hE_nn (N + 1)]

omit [MeasurableSpace H] [BorelSpace H] [MeasurableSpace G] [BorelSpace G] in
private lemma memLp_range_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} (lam : ℕ → ℝ) (f : ℕ → Ω → E) (hf : ∀ n, MemLp (f n) 2 P) (M : ℕ) :
    MemLp (fun ω ↦ ∑ n ∈ Finset.range (M + 1), lam n • f n ω) 2 P := by
  induction M with
  | zero => convert (hf 0).const_smul (lam 0) using 1; ext ω; simp
  | succ m ihm =>
    convert ihm.add ((hf (m + 1)).const_smul (lam (m + 1))) using 1; ext ω
    simp [Finset.sum_range_succ]

/-- **Ergodic primal-dual gap convergence rate** (`Theorem 4.3 `): under step-size
condition `λ_n * √(1 + ε) (μ + ‖K‖) < 1`, summable stochastic gradient variance, and
expectation nonnegativity `0 ≤ E[G(y_n, v) - G(x, z_n)]`, the expected ergodic primal-dual gap
satisfies the `O(1 / ∑_{n=0}^N λ_n)` bound `(4.7)` with the inertial remainder included in
`C_err`. -/
theorem ergodic_primalDualGap_bound {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (alg : StochasticPrimalDual prob ℱ P) {ε : ℝ} (hε : 0 < ε)
    (hlam : let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
      ∀ n, alg.lam n * (Real.sqrt (1 + ε) * (μ + ‖prob.K‖)) < 1)
    (hc_sum : Summable (fun n ↦ (alg.lam n) ^ 2 *
        (∫ ω, (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
          ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) ∂P) +
      (1 + 1 / ε) * (alg.lam n) ^ 2 * (∫ ω, (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) ∂P)))
    {x₀ : H} {v₀ : G} (hx0 : alg.x 0 = fun _ ↦ x₀) (hv0 : alg.v 0 = fun _ ↦ v₀)
    {x : H} {v : G}
    (hgap_nn : ∀ n, 0 ≤ ∫ ω,
      (primalDualGap prob (alg.y n ω, v) - primalDualGap prob (x, alg.z n ω)).toReal ∂P)
    (N : ℕ) :
    let C_err : ℝ := ∑' n, ((alg.lam n) ^ 2 *
        (∫ ω, (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
          ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) ∂P) +
      (1 + 1 / ε) * (alg.lam n) ^ 2 * (∫ ω, (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) ∂P) + ((alg.eps n) ^ 2 + alg.eps n))
    let S : ℝ := ∑' n, alg.eps n; let T : ℝ := ∏' n, (1 + alg.eps n)
    ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg N ω, v) -
        primalDualGap prob (x, ergodicDualAvg alg N ω)).toReal ∂P ≤
      ((1 / 2 : ℝ) * (1 + S * T) * (‖x₀ - x‖ ^ 2 + ‖v₀ - v‖ ^ 2 + C_err)) /
        (∑ n ∈ Finset.range (N + 1), alg.lam n) := by
  intro C_err S T
  set Λ : ℝ := ∑ n ∈ Finset.range (N + 1), alg.lam n; let w : ℕ → ℝ := fun n ↦ alg.lam n / Λ
  have hΛ_pos : 0 < Λ :=
    Finset.sum_pos (fun n _ ↦ alg.lam_pos n) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
  have hw : ∀ n ∈ Finset.range (N + 1), 0 ≤ w n := fun n _ ↦ div_nonneg (alg.lam_pos n).le hΛ_pos.le
  have hw1 : ∑ n ∈ Finset.range (N + 1), w n = 1 := by
    simp only [w, ← Finset.sum_div]; exact div_self hΛ_pos.ne'
  have hy_avg (ω : Ω) : ∑ n ∈ Finset.range (N + 1), w n • alg.y n ω = ergodicPrimalAvg alg N ω := by
    dsimp only [ergodicPrimalAvg, w, Λ]; simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  have hz_avg (ω : Ω) : ∑ n ∈ Finset.range (N + 1), w n • alg.z n ω = ergodicDualAvg alg N ω := by
    dsimp only [ergodicDualAvg, w, Λ]; simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  have hfy_avg (ω : Ω) : prob.f (ergodicPrimalAvg alg N ω) ≠ ⊤ := by
    rw [← hy_avg]; exact (toReal_sum_smul_le_of_convex prob.f_gamma0.convex_epigraph
      prob.f_gamma0.ne_bot _ w (fun n ↦ alg.y n ω) hw hw1 (fun n _ ↦ y_f_ne_top alg n ω)).1
  have hgz_avg (ω : Ω) :
      TauCeti.fenchelConjugate (innerₗ G) prob.g (ergodicDualAvg alg N ω) ≠ ⊤ := by
    rw [← hz_avg]; exact (toReal_sum_smul_le_of_convex
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) prob.g)
      prob.g_gamma0.fenchelConjugate.ne_bot _ w (fun n ↦ alg.z n ω) hw hw1
      (fun n _ ↦ z_conj_ne_top alg n ω)).1
  have hd_nn : ∀ n, 0 ≤ stepNoiseBound alg ε n := fun n ↦ by
    dsimp only [stepNoiseBound]
    have h1 : 0 ≤ ∫ ω, (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
        ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) ∂P := integral_nonneg fun _ ↦ by positivity
    have h2 : 0 ≤ ∫ ω, (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) ∂P := integral_nonneg fun _ ↦ by positivity
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h1)
      (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (one_div_nonneg.2 hε.le)) (sq_nonneg _)) h2))
      (add_nonneg (sq_nonneg _) (alg.eps_nonneg n))
  by_cases hdom : prob.f x ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ G) prob.g v ≠ ⊤
  · obtain ⟨hx, hv⟩ := hdom
    let E : ℕ → ℝ := fun n ↦ ∫ ω, (‖alg.x n ω - x‖ ^ 2 + ‖alg.v n ω - v‖ ^ 2) ∂P
    let Gseq : ℕ → ℝ := fun n ↦
      ∫ ω, ((primalDualGap prob (alg.y n ω, v)).toReal -
        (primalDualGap prob (x, alg.z n ω)).toReal) ∂P
    have hsplit_step (n : ℕ) (ω : Ω) : (primalDualGap prob (alg.y n ω, v) -
        primalDualGap prob (x, alg.z n ω)).toReal =
        (primalDualGap prob (alg.y n ω, v)).toReal -
          (primalDualGap prob (x, alg.z n ω)).toReal := by
      rw [primalDualGap_eq_coe prob (y_f_ne_top alg n ω) hv,
        primalDualGap_eq_coe prob hx (z_conj_ne_top alg n ω),
        ← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
    have hG_nn : ∀ n, 0 ≤ Gseq n := fun n ↦ by
      simpa only [Gseq, hsplit_step n] using hgap_nn n
    have hsum_rec := telescoping_ergodic_recurrence (lam := alg.lam) (eps := alg.eps) (E := E)
      (Gseq := Gseq) (d := stepNoiseBound alg ε) (fun n ↦ (alg.lam_pos n).le) alg.eps_nonneg
      alg.eps_summable (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hG_nn
      hd_nn (hc_sum.add (summable_sq_add_self_of_nonneg alg.eps_nonneg alg.eps_summable))
      (fun n ↦ expected_gap_descent_step alg hε hlam hx hv n) N
    have hE0 : E 0 = ‖x₀ - x‖ ^ 2 + ‖v₀ - v‖ ^ 2 := by simp [E, hx0, hv0]
    have hsplit_avg (ω : Ω) : (primalDualGap prob (ergodicPrimalAvg alg N ω, v) -
          primalDualGap prob (x, ergodicDualAvg alg N ω)).toReal =
        (primalDualGap prob (ergodicPrimalAvg alg N ω, v)).toReal -
          (primalDualGap prob (x, ergodicDualAvg alg N ω)).toReal := by
      rw [primalDualGap_eq_coe prob (hfy_avg ω) hv, primalDualGap_eq_coe prob hx (hgz_avg ω),
        ← EReal.coe_sub]; simp only [EReal.toReal_coe]
    have hjensen (ω : Ω) : (primalDualGap prob (ergodicPrimalAvg alg N ω, v)).toReal -
          (primalDualGap prob (x, ergodicDualAvg alg N ω)).toReal ≤
        Λ⁻¹ * ∑ n ∈ Finset.range (N + 1), alg.lam n * ((primalDualGap prob (alg.y n ω, v)).toReal -
          (primalDualGap prob (x, alg.z n ω)).toReal) := by
      rw [← hsplit_avg ω]
      have hj := toReal_primalDualGap_sum_smul_sub_le prob (Finset.range (N + 1)) w
        (fun n ↦ alg.y n ω) (fun n ↦ alg.z n ω) hw hw1
        (fun n _ ↦ y_f_ne_top alg n ω) (fun n _ ↦ z_conj_ne_top alg n ω) hx hv
      rw [hy_avg, hz_avg] at hj; refine hj.trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [primalDualGap_eq_coe prob (y_f_ne_top alg n ω) hv,
        primalDualGap_eq_coe prob hx (z_conj_ne_top alg n ω), ← EReal.coe_sub]
      simp only [EReal.toReal_coe, w]; ring
    have hy_avg_meas : Measurable (ergodicPrimalAvg alg N) :=
      ((Finset.stronglyMeasurable_fun_sum (Finset.range (N + 1)) fun n _ ↦
        ((alg.y_adapted n).mono (ℱ.le n)).const_smul (alg.lam n)).const_smul _).measurable
    have hz_avg_meas : Measurable (ergodicDualAvg alg N) :=
      ((Finset.stronglyMeasurable_fun_sum (Finset.range (N + 1)) fun n _ ↦
        ((alg.z_adapted n).mono (ℱ.le n)).const_smul (alg.lam n)).const_smul _).measurable
    have hterm_int (n : ℕ) : Integrable (fun ω ↦ alg.lam n *
        ((primalDualGap prob (alg.y n ω, v)).toReal - (primalDualGap prob (x, alg.z n ω)).toReal))
        P := (integrable_toReal_gap_diff alg hx hv n).const_mul (alg.lam n)
    have hhi_int :=
      (integrable_finsetSum (Finset.range (N + 1)) fun n _ ↦ hterm_int n).const_mul Λ⁻¹
    have hint_mono := integral_mono (integrable_toReal_gap_diff_of_upper hy_avg_meas hz_avg_meas
      ((memLp_range_sum_smul alg.lam alg.y alg.y_memLp N).const_smul Λ⁻¹)
      ((memLp_range_sum_smul alg.lam alg.z alg.z_memLp N).const_smul Λ⁻¹)
      hfy_avg hgz_avg hx hv hhi_int hjensen) hhi_int hjensen
    have hsum_int_eq : ∫ ω, (∑ n ∈ Finset.range (N + 1), alg.lam n *
        ((primalDualGap prob (alg.y n ω, v)).toReal -
          (primalDualGap prob (x, alg.z n ω)).toReal)) ∂P =
        ∑ n ∈ Finset.range (N + 1), alg.lam n * Gseq n := by
      rw [integral_finsetSum _ fun n _ ↦ hterm_int n]
      exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul (alg.lam n) _
    rw [integral_const_mul, hsum_int_eq] at hint_mono
    rw [integral_congr_ae (Eventually.of_forall hsplit_avg)]
    change 2 * ∑ n ∈ Finset.range (N + 1), alg.lam n * Gseq n ≤
      (1 + S * T) * (E 0 + C_err) at hsum_rec
    calc _ ≤ Λ⁻¹ * ∑ n ∈ Finset.range (N + 1), alg.lam n * Gseq n := hint_mono
      _ ≤ Λ⁻¹ * ((1 / 2 : ℝ) * (1 + S * T) * (E 0 + C_err)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hΛ_pos.le)
      _ = ((1 / 2 : ℝ) * (1 + S * T) * (‖x₀ - x‖ ^ 2 + ‖v₀ - v‖ ^ 2 + C_err)) / Λ := by
          rw [hE0, div_eq_inv_mul]; ring
  · have hbot : ∀ ω, primalDualGap prob (ergodicPrimalAvg alg N ω, v) -
        primalDualGap prob (x, ergodicDualAvg alg N ω) = ⊥ := fun ω ↦ by
      rcases not_and_or.1 hdom with hx | hv
      · push Not at hx
        by_cases hv' : TauCeti.fenchelConjugate (innerₗ G) prob.g v = ⊤
        · rw [primalDualGap_eq_bot_of_conj_eq_top prob (hfy_avg ω) hv', EReal.bot_sub]
        · rw [primalDualGap_eq_top_of_f_eq_top prob hx (hgz_avg ω), EReal.sub_top]
      · push Not at hv
        rw [primalDualGap_eq_bot_of_conj_eq_top prob (hfy_avg ω) hv, EReal.bot_sub]
    have hint0 : ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg N ω, v) -
        primalDualGap prob (x, ergodicDualAvg alg N ω)).toReal ∂P = 0 := by
      simp [hbot]
    have hS_nn : 0 ≤ S := tsum_nonneg alg.eps_nonneg
    have hT_nn : 0 ≤ T := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (Real.multipliable_one_add_of_summable alg.eps_summable).hasProd.tendsto_prod_nat
      fun k ↦ Finset.prod_nonneg fun i _ ↦ by linarith [alg.eps_nonneg i]
    have hC_nn : 0 ≤ C_err := tsum_nonneg fun n ↦ hd_nn n
    rw [hint0]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith))
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hC_nn)) hΛ_pos.le

/-- **Saddle-point specialization of Theorem 4.3**: at `(x, v) = (prob.xStar, prob.vStar)`,
nonnegativity of the gap difference holds automatically from `prob.saddle`. -/
theorem ergodic_primalDualGap_saddle_bound {prob : SaddlePointProblem H G}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (alg : StochasticPrimalDual prob ℱ P) {ε : ℝ} (hε : 0 < ε)
    (hlam : let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
      ∀ n, alg.lam n * (Real.sqrt (1 + ε) * (μ + ‖prob.K‖)) < 1)
    (hc_sum : Summable (fun n ↦ (alg.lam n) ^ 2 *
        (∫ ω, (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
          ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) ∂P) +
      (1 + 1 / ε) * (alg.lam n) ^ 2 * (∫ ω, (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) ∂P)))
    {x₀ : H} {v₀ : G} (hx0 : alg.x 0 = fun _ ↦ x₀) (hv0 : alg.v 0 = fun _ ↦ v₀) (N : ℕ) :
    let C_err : ℝ := ∑' n, ((alg.lam n) ^ 2 *
        (∫ ω, (‖alg.sH n ω - gradient prob.h (alg.y n ω)‖ ^ 2 +
          ‖alg.sL n ω - gradient prob.ℓ (alg.z n ω)‖ ^ 2) ∂P) +
      (1 + 1 / ε) * (alg.lam n) ^ 2 * (∫ ω, (‖alg.rH n ω - gradient prob.h (alg.w n ω)‖ ^ 2 +
        ‖alg.rL n ω - gradient prob.ℓ (alg.u n ω)‖ ^ 2) ∂P) + ((alg.eps n) ^ 2 + alg.eps n))
    let S : ℝ := ∑' n, alg.eps n; let T : ℝ := ∏' n, (1 + alg.eps n)
    ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg N ω, prob.vStar) -
        primalDualGap prob (prob.xStar, ergodicDualAvg alg N ω)).toReal ∂P ≤
      ((1 / 2 : ℝ) * (1 + S * T) * (‖x₀ - prob.xStar‖ ^ 2 + ‖v₀ - prob.vStar‖ ^ 2 + C_err)) /
        (∑ n ∈ Finset.range (N + 1), alg.lam n) := by
  refine ergodic_primalDualGap_bound alg hε hlam hc_sum hx0 hv0
    (fun n ↦ integral_nonneg fun ω ↦ ?_) N
  obtain ⟨h1, h2⟩ := prob.saddle_primalDualGap (alg.y n ω) (alg.z n ω); have hle := h1.trans h2
  rw [primalDualGap_eq_coe prob prob.f_xStar_ne_top (z_conj_ne_top alg n ω),
    primalDualGap_eq_coe prob (y_f_ne_top alg n ω) prob.conj_g_vStar_ne_top,
    EReal.coe_le_coe_iff] at hle
  rw [primalDualGap_eq_coe prob (y_f_ne_top alg n ω) prob.conj_g_vStar_ne_top,
    primalDualGap_eq_coe prob prob.f_xStar_ne_top (z_conj_ne_top alg n ω),
    ← EReal.coe_sub, EReal.toReal_coe]
  exact sub_nonneg.2 hle

end AlgorithmAndErgodic

end Papers.arxiv_2202_09759
