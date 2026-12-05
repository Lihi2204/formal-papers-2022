module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Aragon, Julian Fernandez Bonder,
   Diana Rubio, "Effective numerical computation of $p(x)-$Laplace equations in 2D",
   arXiv:2204.08054v1, https://arxiv.org/abs/2204.08054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08054.ScalarAlgorithm
public import Papers.arxiv_2204_08054.VariationalSaddle
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# Convergence of the Decomposition–Coordination Algorithm

Formalizes Section 4.2 (lines 305–381) of Adriana Aragón, Julián Fernández Bonder, and Diana Rubio,
*Effective numerical computation of $p(x)$-Laplace equations in 2D* (`arXiv:2204.08054v1`, dated
`2022-04-17`), under standard Lean axioms:

- **Variational sequence**: `IsVariationalDecompSeq` (`step_a`, `step_b`, `step_c`, `step_a_eq`).
- **Glowinski convergence**: `glowinski_convergence`, `glowinski_convergence_lp` ($u_k \to u^*$ in
  $H_0^1(\Omega)$, $\nu_k \to \nu^*$ in $L^2$, $\eta_{k+1}-\eta_k \to 0$ in $L^2$, $(\eta_k)$
  bounded in $L^2$, for $p \in \mathscr{P}(\mathbb{R}^{n+1})$ with $p_- \ge 2$, bounded open
  $\Omega$, $r > 0$, $(u^*, \nu^*, \eta^*)$ a saddle point with $\eta^* \in L^2$, $\eta_1 \in L^2$).
- **Algorithm equivalence**: `decompCoordIter_iff_variationalDecompSeq` at $r = 1$.
- **Witness & erratum**: `witness_glowinski_convergence` ($p \equiv 4$ on `witnessBall`) and
  `erratum_glowinski_r_zero_counterexample` ($r = 0$).

## Main declarations

* `Papers.arxiv_2204_08054.IsVariationalDecompSeq`, `IsVariationalDecompSeq.step_a_eq`.
* `Papers.arxiv_2204_08054.glowinski_convergence`, `glowinski_convergence_lp`.
* `Papers.arxiv_2204_08054.decompCoordIter_iff_variationalDecompSeq`.
* `Papers.arxiv_2204_08054.witness_glowinski_convergence`,
  `Papers.arxiv_2204_08054.erratum_glowinski_r_zero_counterexample`.

## Source correspondence

* Section 4.2 (lines 305–329): `IsVariationalDecompSeq`.
* Section 4.2 (lines 332–344): `glowinski_convergence`, `glowinski_convergence_lp`.
* Section 4.2 (lines 349–377): `decompCoordIter_iff_variationalDecompSeq`.

## Formalization Notes

* Section 4.2 (lines 332–340 of `aragon-bonder-rubio.tex`, `arXiv:2204.08054v1`): the convergence
  theorem omits $r > 0$ (having introduced $\mathcal{L}_r$ for $r \ge 0$) and $(L^2(\Omega))^N$
  initial multiplier regularity (permitting $\eta_1 \in (L^{p'(x)}(\Omega))^N$ at line 307).
  At $r = 0$ with $p \equiv 2$, $f = 0$, and $(0, 0, 0)$ on `witnessBall`, $u_n = n u_0$
  ($u_0 \ne 0$) with $\nu_n = 0$, $\eta_n = 0$ satisfies the step equations while
  $\|u_n\|_{H_0^1} \to \infty$ (`erratum_glowinski_r_zero_counterexample`); see
  `GlowinskiErrata` for the $r > 0$, $\eta_1 \notin L^2$ counterexample and non-constant witness.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.VariableLebesgue Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2204_08054

/-! ### Variational decomposition–coordination sequence -/

section VariationalSequence

variable {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
  (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) [Fact (MemP1 p)]
  (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
  (f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d))) ℝ) (r : ℝ)

/-- Variational decomposition–coordination sequence `(u_n, ν_n, η_{n+1})` for the augmented
Lagrangian `augLagrangian p Ω hΩ f r`: for every `n ≥ 1`, `u_n` solves the linear variational
inequality `(a)`, `ν_n` solves the nonlinear variational inequality `(b)`, and `η_{n+1}` updates
via `η_{n+1} = η_n + r • (∇u_n - ν_n)` almost everywhere on `Ω`. -/
def IsVariationalDecompSeq (u : ℕ → W1px0 p Ω hΩ)
    (ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ v : W1px0 p Ω hΩ,
      0 ≤ (∫ x in Ω, f x * (W1px0.value (u n) x - W1px0.value v x)) +
        ∫ x in Ω, ⟪η n x + r • (W1px0.gradient (u n) x - ν (n - 1) x),
          W1px0.gradient v x - W1px0.gradient (u n) x⟫_ℝ) ∧
    (∀ ν' : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)),
      0 ≤ ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν n x) - η n x +
        r • (ν n x - W1px0.gradient (u n) x), ν' x - ν n x⟫_ℝ) ∧
    ((η (n + 1) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ η n x + r • (W1px0.gradient (u n) x - ν n x))

/-- Definitional unfolding of `IsVariationalDecompSeq`. -/
theorem isVariationalDecompSeq_def (u : ℕ → W1px0 p Ω hΩ)
    (ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))) : IsVariationalDecompSeq p Ω hΩ f r u ν η ↔ ∀ n : ℕ, 1 ≤ n →
    (∀ v : W1px0 p Ω hΩ, 0 ≤ (∫ x in Ω, f x * (W1px0.value (u n) x - W1px0.value v x)) +
      ∫ x in Ω, ⟪η n x + r • (W1px0.gradient (u n) x - ν (n - 1) x),
        W1px0.gradient v x - W1px0.gradient (u n) x⟫_ℝ) ∧
    (∀ ν' : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)),
      0 ≤ ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν n x) - η n x +
        r • (ν n x - W1px0.gradient (u n) x), ν' x - ν n x⟫_ℝ) ∧
    ((η (n + 1) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ η n x + r • (W1px0.gradient (u n) x - ν n x)) := Iff.rfl

variable {p Ω hΩ f r}
  {u : ℕ → W1px0 p Ω hΩ}
  {ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
  {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d))}

/-- Projection to the primal variational inequality `(a)` at step `n ≥ 1`. -/
theorem IsVariationalDecompSeq.step_a (h : IsVariationalDecompSeq p Ω hΩ f r u ν η)
    {n : ℕ} (hn : 1 ≤ n) (v : W1px0 p Ω hΩ) :
    0 ≤ (∫ x in Ω, f x * (W1px0.value (u n) x - W1px0.value v x)) +
      ∫ x in Ω, ⟪η n x + r • (W1px0.gradient (u n) x - ν (n - 1) x),
        W1px0.gradient v x - W1px0.gradient (u n) x⟫_ℝ := (h n hn).1 v

/-- Projection to the dual variational inequality `(b)` at step `n ≥ 1`. -/
theorem IsVariationalDecompSeq.step_b (h : IsVariationalDecompSeq p Ω hΩ f r u ν η)
    {n : ℕ} (hn : 1 ≤ n)
    (ν' : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))) :
    0 ≤ ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν n x) - η n x +
      r • (ν n x - W1px0.gradient (u n) x), ν' x - ν n x⟫_ℝ := (h n hn).2.1 ν'

/-- Projection to the multiplier update `(c)` at step `n ≥ 1`. -/
theorem IsVariationalDecompSeq.step_c (h : IsVariationalDecompSeq p Ω hΩ f r u ν η)
    {n : ℕ} (hn : 1 ≤ n) :
    (η (n + 1) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ η n x + r • (W1px0.gradient (u n) x - ν n x) := (h n hn).2.2

private lemma w1px0_value_add_ae' (a b : W1px0 p Ω hΩ) :
    W1px0.value (a + b) =ᵐ[volume.restrict Ω] fun x ↦ W1px0.value a x + W1px0.value b x :=
  TauCeti.W1p.value_add_ae a.1.1 b.1.1

private lemma w1px0_value_sub_ae' (a b : W1px0 p Ω hΩ) :
    W1px0.value (a - b) =ᵐ[volume.restrict Ω] fun x ↦ W1px0.value a x - W1px0.value b x :=
  TauCeti.W1p.value_sub_ae a.1.1 b.1.1

private lemma w1px0_gradient_add_ae' (a b : W1px0 p Ω hΩ) :
    W1px0.gradient (a + b) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient a x + W1px0.gradient b x := by
  rw [W1px0.gradient_def, W1px0.gradient_def]
  change (TauCeti.W1p.gradient (a.1.1 + b.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _

private lemma w1px0_gradient_sub_ae' (a b : W1px0 p Ω hΩ) :
    W1px0.gradient (a - b) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient a x - W1px0.gradient b x := by
  rw [W1px0.gradient_def, W1px0.gradient_def]
  change (TauCeti.W1p.gradient (a.1.1 - b.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _

private lemma w1px0_value_zero_ae : W1px0.value (0 : W1px0 p Ω hΩ) =ᵐ[volume.restrict Ω] 0 := by
  change (TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 1) : _ → ℝ) =ᵐ[volume.restrict Ω] 0
  rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _

private lemma w1px0_gradient_zero_ae :
    W1px0.gradient (0 : W1px0 p Ω hΩ) =ᵐ[volume.restrict Ω] 0 := by
  change (TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 1) : _ → _) =ᵐ[volume.restrict Ω] 0
  rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _

private lemma memLp_two_grad_sub_nu (hp : MemP p) (hp2 : 2 ≤ expInfUniv p) (a : W1px0 p Ω hΩ)
    (b : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))) :
    MemLp (fun x ↦ W1px0.gradient a x - b x) 2 (volume.restrict Ω) :=
  (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient a)).sub
    (memLp_two_of_memVarLpVec hp hp2 hΩ b.memVarLpVec)

private lemma integrable_inner_of_memLp_two {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) : Integrable (fun x ↦ ⟪g₁ x, g₂ x⟫_ℝ) μ :=
  (hg₁.norm.integrable_mul hg₂.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hg₁.aestronglyMeasurable.prodMk hg₂.aestronglyMeasurable))
    (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)

private lemma step_a_single_eq {u_n : W1px0 p Ω hΩ}
    {ν_prev : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
    {η_n : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    (ha : ∀ v : W1px0 p Ω hΩ,
      0 ≤ (∫ x in Ω, f x * (W1px0.value u_n x - W1px0.value v x)) +
        ∫ x in Ω, ⟪η_n x + r • (W1px0.gradient u_n x - ν_prev x),
          W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ)
    (w : W1px0 p Ω hΩ) :
    ∫ x in Ω, f x * W1px0.value w x =
      ∫ x in Ω, ⟪η_n x + r • (W1px0.gradient u_n x - ν_prev x), W1px0.gradient w x⟫_ℝ := by
  have hpos := ha (u_n + w); have hneg := ha (u_n - w)
  have hvp : (fun x ↦ f x * (W1px0.value u_n x - W1px0.value (u_n + w) x)) =ᵐ[volume.restrict Ω]
      fun x ↦ -(f x * W1px0.value w x) :=
    (w1px0_value_add_ae' u_n w).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]; ring
  have hgp : (fun x ↦ ⟪η_n x + r • (W1px0.gradient u_n x - ν_prev x),
      W1px0.gradient (u_n + w) x - W1px0.gradient u_n x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪η_n x + r • (W1px0.gradient u_n x - ν_prev x), W1px0.gradient w x⟫_ℝ :=
    (w1px0_gradient_add_ae' u_n w).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, add_sub_cancel_left]
  have hvn : (fun x ↦ f x * (W1px0.value u_n x - W1px0.value (u_n - w) x)) =ᵐ[volume.restrict Ω]
      fun x ↦ f x * W1px0.value w x :=
    (w1px0_value_sub_ae' u_n w).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]; ring
  have hgn : (fun x ↦ ⟪η_n x + r • (W1px0.gradient u_n x - ν_prev x),
      W1px0.gradient (u_n - w) x - W1px0.gradient u_n x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ -⟪η_n x + r • (W1px0.gradient u_n x - ν_prev x), W1px0.gradient w x⟫_ℝ :=
    (w1px0_gradient_sub_ae' u_n w).mono fun _ hx ↦ by
      dsimp at hx ⊢; rw [hx, sub_sub_cancel_left, inner_neg_right]
  rw [integral_congr_ae hvp, integral_neg, integral_congr_ae hgp] at hpos
  rw [integral_congr_ae hvn, integral_congr_ae hgn, integral_neg] at hneg
  linarith

/-- Euler–Lagrange variational equation deduced from `(a)` at `n ≥ 1` by testing with `u n ± w`:
`∫_Ω f * w = ∫_Ω ⟪η_n + r • (∇u_n - ν_{n-1}), ∇w⟫`. -/
theorem IsVariationalDecompSeq.step_a_eq (h : IsVariationalDecompSeq p Ω hΩ f r u ν η)
    {n : ℕ} (hn : 1 ≤ n) (w : W1px0 p Ω hΩ) :
    ∫ x in Ω, f x * W1px0.value w x =
      ∫ x in Ω, ⟪η n x + r • (W1px0.gradient (u n) x - ν (n - 1) x), W1px0.gradient w x⟫_ℝ :=
  step_a_single_eq (h.step_a hn) w

/-- Inductive `L²(Ω)` regularity of the multiplier sequence `(η k)_{k ≥ 1}` whenever `η 1 ∈ L²(Ω)`
and `p ∈ 𝒫(ℝ^d)` with `2 ≤ p_-`. -/
theorem IsVariationalDecompSeq.memLp_two_eta
    (h : IsVariationalDecompSeq p Ω hΩ f r u ν η) (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    (hη1 : MemLp (η 1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict Ω)) :
    ∀ k : ℕ, 1 ≤ k →
      MemLp (η k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hη1
  | succ m hm ih =>
    exact (ih.add ((memLp_two_grad_sub_nu hp hp2 (u m) (ν m)).const_smul r)).ae_eq
      (h.step_c hm).symm

end VariationalSequence

/-! ### Theorem 4.3: Glowinski convergence theorem -/

section GlowinskiTheorem

private lemma hilbert_step_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℝ} (hr : r ≠ 0) (dη dν_prev dν dg : H) :
    2 * (⟪dη + r • (dg - dν_prev), dg⟫_ℝ + ⟪-dη + r • (dν - dg), dν⟫_ℝ) =
      (r⁻¹ * ‖dη + r • (dg - dν)‖ ^ 2 - r⁻¹ * ‖dη‖ ^ 2) +
        (r * ‖dν‖ ^ 2 - r * ‖dν_prev‖ ^ 2) + r * ‖dg - dν_prev‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left]
  rw [real_inner_comm dg dη, real_inner_comm dν_prev dg, real_inner_comm dν dg,
    real_inner_comm dν dη]; field_simp [hr]; ring

private lemma nonneg_descent_summable {a b : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    (hstep : ∀ m, a (m + 1) + b m ≤ a m) : (∀ m, a m ≤ a 0) ∧ Tendsto b atTop (𝓝 0) := by
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun m ↦ by linarith [hb m, hstep m]
  refine ⟨fun m ↦ ha_anti (Nat.zero_le m), Summable.tendsto_atTop_zero
    (summable_of_sum_range_le (c := a 0) hb fun N ↦ ?_)⟩
  calc ∑ m ∈ Finset.range N, b m ≤ ∑ m ∈ Finset.range N, (a m - a (m + 1)) :=
        Finset.sum_le_sum fun m _ ↦ by linarith [hstep m]
    _ = a 0 - a N := Finset.sum_range_sub' a N
    _ ≤ a 0 := sub_le_self _ (ha N)

private lemma lp_inner_eq_integral_ae {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))} {a b : Lp E 2 μ}
    {a₀ b₀ : EuclideanSpace ℝ (Fin d) → E} (ha : (a : _ → E) =ᵐ[μ] a₀)
    (hb : (b : _ → E) =ᵐ[μ] b₀) : ⟪a, b⟫_ℝ = ∫ x, ⟪a₀ x, b₀ x⟫_ℝ ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hax hbx; rw [hax, hbx, real_inner_comm]

private lemma lp_norm_sq_eq_integral_ae {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))} {a : Lp E 2 μ}
    {a₀ : EuclideanSpace ℝ (Fin d) → E} (ha : (a : _ → E) =ᵐ[μ] a₀) :
    ‖a‖ ^ 2 = ∫ x, ‖a₀ x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, lp_inner_eq_integral_ae ha ha]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma tendsto_zero_of_norm_sq_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    {f : ℕ → H} (hf : Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hf

private lemma memVarLpVec_sub_fun' {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (MemP1 q)]
    {S : Set (EuclideanSpace ℝ (Fin d))} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : EuclideanSpace ℝ (Fin d) → F} (ha : MemVarLpVec q S a) (hb : MemVarLpVec q S b) :
    MemVarLpVec q S (fun x ↦ a x - b x) :=
  (VarLpVec.mk a ha - VarLpVec.mk b hb).memVarLpVec.congr_ae
    ((VarLpVec.coeFn_sub _ _).trans ((VarLpVec.coeFn_mk _ _).sub (VarLpVec.coeFn_mk _ _)))

private def etaL2Seq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    (hη_mem : ∀ k : ℕ, 1 ≤ k → MemLp (η k : _ → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω))
    (k : ℕ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  if hk : 1 ≤ k then (hη_mem k hk).toLp (η k) else 0

private lemma etaL2Seq_ae {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    (hη_mem : ∀ k : ℕ, 1 ≤ k → MemLp (η k : _ → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω))
    {k : ℕ} (hk : 1 ≤ k) :
    (etaL2Seq hη_mem k : _ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω] η k := by
  dsimp [etaL2Seq]; split_ifs; exact (hη_mem k hk).coeFn_toLp

private def dEtaSeq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    {ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    (hη_mem : ∀ k : ℕ, 1 ≤ k → MemLp (η k : _ → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω))
    (hηStar : MemLp (ηStar : _ → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) (k : ℕ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  etaL2Seq hη_mem k - hηStar.toLp (ηStar : _ → _)

private def dNuSeq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} [Fact (MemP1 p)]
    (hp2 : 2 ≤ expInfUniv p) (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))
    (νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  VarLpVec.toLpTwoL hp2 hΩ (ν k) - VarLpVec.toLpTwoL hp2 hΩ νStar

private def dGSeq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} [Fact (MemP1 p)]
    (hp2 : 2 ≤ expInfUniv p) {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (u : ℕ → W1px0 p Ω hΩ) (uStar : W1px0 p Ω hΩ) (k : ℕ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.W1p.gradient ((W1px0.toH10L hp2 (u k) : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p volume Ω 2) - TauCeti.W1p.gradient ((W1px0.toH10L hp2 uStar :
    TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)

private lemma mod_tendsto_zero_of_pLaplace_tendsto {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (MemP1 p)] {Ω : Set (EuclideanSpace ℝ (Fin d))} (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    {ν : ℕ → VarLpVec p Ω (EuclideanSpace ℝ (Fin d))}
    {νStar : VarLpVec p Ω (EuclideanSpace ℝ (Fin d))}
    (hM_tend : Tendsto (fun k ↦ ∫ x in Ω,
      ⟪TauCeti.PDE.pLaplaceVec (p x) (ν k x) - TauCeti.PDE.pLaplaceVec (p x) (νStar x),
        ν k x - νStar x⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in Ω, ENNReal.ofReal ‖ν k x - νStar x‖ ^ p x) atTop (𝓝 0) := by
  let c₀ : ℝ := (2 : ℝ) ^ (1 - expSupUniv p)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos zero_lt_two _
  have hcM_tend : Tendsto (fun k ↦ ENNReal.ofReal (c₀⁻¹ * ∫ x in Ω,
      ⟪TauCeti.PDE.pLaplaceVec (p x) (ν k x) - TauCeti.PDE.pLaplaceVec (p x) (νStar x),
        ν k x - νStar x⟫_ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
      (by simpa using hM_tend.const_mul c₀⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcM_tend
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hFactConj : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  have hdiff_ν : MemVarLpVec p Ω (fun x ↦ ν k x - νStar x) :=
    memVarLpVec_sub_fun' (ν k).memVarLpVec νStar.memVarLpVec
  have hInt_pow : Integrable (fun x ↦ ‖ν k x - νStar x‖ ^ p x) (volume.restrict Ω) :=
    integrable_norm_rpow_of_memVarLpVec hp hdiff_ν
  have hInt_M : Integrable (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν k x) -
      TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν k x - νStar x⟫_ℝ) (volume.restrict Ω) :=
    integrable_inner_of_memVarLpVec hp (memVarLpVec_sub_fun'
      (memVarLpVec_conjExponent_pLaplaceVec hp (ν k).memVarLpVec)
      (memVarLpVec_conjExponent_pLaplaceVec hp νStar.memVarLpVec)) hdiff_ν
  have hint_le : c₀ * ∫ x in Ω, ‖ν k x - νStar x‖ ^ p x ≤
      ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν k x) -
        TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν k x - νStar x⟫_ℝ := by
    rw [← integral_const_mul]; refine integral_mono (hInt_pow.const_mul c₀) hInt_M fun x ↦ ?_
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (sub_le_sub_left (hp.memP1.memP0.le_expSupUniv x) 1))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (TauCeti.PDE.two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub
        (hp2.trans (hp.memP1.memP0.expInfUniv_le x)) _ _)
  have hfin : (∫⁻ x in Ω, ENNReal.ofReal ‖ν k x - νStar x‖ ^ p x) ≠ ⊤ := by
    have hlt := hInt_pow.hasFiniteIntegral
    rw [HasFiniteIntegral, show (fun x ↦ ‖‖ν k x - νStar x‖ ^ p x‖ₑ) =
        fun x ↦ ENNReal.ofReal ‖ν k x - νStar x‖ ^ p x from funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (hp.memP1.memP0.pos x).le]] at hlt
    exact hlt.ne
  rw [show ∫⁻ x in Ω, ENNReal.ofReal ‖ν k x - νStar x‖ ^ p x =
      ENNReal.ofReal (∫ x in Ω, ‖ν k x - νStar x‖ ^ p x) by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hInt_pow.aestronglyMeasurable,
      lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (hp.memP1.memP0.pos x).le).symm, ENNReal.ofReal_toReal hfin]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← le_div_iff₀' hc₀, div_eq_inv_mul] at hint_le; exact hint_le

section GlowinskiSteps

variable {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} [Fact (MemP1 p)]
  (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
  {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d))) ℝ} {r : ℝ} (hr : 0 ≤ r)
  {uStar : W1px0 p Ω hΩ}
  {νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
  {ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d))}
  (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar)

include hp hr hsaddle in
private lemma gStar_eq_nuStar :
    TauCeti.W1p.gradient ((W1px0.toH10L hp2 uStar : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) = VarLpVec.toLpTwoL hp2 hΩ νStar := Lp.ext <|
  (W1px0.gradient_toH10L_ae hp2 uStar).trans
    ((hsaddle.nu_ae_eq_gradient hp hr).trans (VarLpVec.coeFn_toLpTwoL hp2 hΩ νStar).symm)

variable {u : ℕ → W1px0 p Ω hΩ}
  {ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
  {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d))}
  (hseq : IsVariationalDecompSeq p Ω hΩ f r u ν η)
  (hη_mem : ∀ k : ℕ, 1 ≤ k → MemLp (η k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hηStar : MemLp (ηStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

include hp hr hsaddle hseq in
private lemma step_a_inner_eq_zero (k : ℕ) :
    ⟪dEtaSeq hη_mem hηStar (k + 1) + r • (dGSeq hp2 u uStar (k + 1) - dNuSeq hp2 hΩ ν νStar k),
      dGSeq hp2 u uStar (k + 1)⟫_ℝ = 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let g_k := TauCeti.W1p.gradient ((W1px0.toH10L hp2 (u (k + 1)) : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p volume Ω 2)
  let gStar := TauCeti.W1p.gradient ((W1px0.toH10L hp2 uStar : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p volume Ω 2)
  have hk1 : 1 ≤ k + 1 := by omega
  have ha := hseq.step_a_eq hk1 (u (k + 1) - uStar); rw [Nat.add_sub_cancel] at ha
  have h1 : Integrable (fun x ↦ ⟪η (k + 1) x, W1px0.gradient (u (k + 1) - uStar) x⟫_ℝ) μ :=
    integrable_inner_of_memVarLpVec hp (η (k + 1)).memVarLpVec (W1px0.memVarLpVec_gradient _)
  have h2 : Integrable (fun x ↦ ⟪r • (W1px0.gradient (u (k + 1)) x - ν k x),
      W1px0.gradient (u (k + 1) - uStar) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_two ((memLp_two_grad_sub_nu hp hp2 (u (k + 1)) (ν k)).const_smul r)
      (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient _))
  have h3 : Integrable (fun x ↦ ⟪ηStar x, W1px0.gradient (u (k + 1) - uStar) x⟫_ℝ) μ :=
    integrable_inner_of_memVarLpVec hp ηStar.memVarLpVec (W1px0.memVarLpVec_gradient _)
  have hsub_eq : ∫ x in Ω, (⟪η (k + 1) x, W1px0.gradient (u (k + 1) - uStar) x⟫_ℝ +
      ⟪r • (W1px0.gradient (u (k + 1)) x - ν k x), W1px0.gradient (u (k + 1) - uStar) x⟫_ℝ) -
      ⟪ηStar x, W1px0.gradient (u (k + 1) - uStar) x⟫_ℝ = 0 := by
    have hsplit := integral_sub (h1.add h2) h3; dsimp only [Pi.add_apply, Pi.sub_apply] at hsplit
    rw [hsplit, integral_congr_ae (Eventually.of_forall fun _ ↦ (inner_add_left _ _ _).symm),
      ← ha, hsaddle.primal_weak_eq hp hr (u (k + 1) - uStar), sub_self]
  have hae_lhs : (dEtaSeq hη_mem hηStar (k + 1) +
      r • (g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k)) : _ → _) =ᵐ[μ]
      fun x ↦ (η (k + 1) x - ηStar x) + r • (W1px0.gradient (u (k + 1)) x - ν k x) := by
    filter_upwards [Lp.coeFn_add (dEtaSeq hη_mem hηStar (k + 1))
        (r • (g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k))),
      Lp.coeFn_sub (etaL2Seq hη_mem (k + 1)) (hηStar.toLp (ηStar : _ → _)), etaL2Seq_ae hη_mem hk1,
      hηStar.coeFn_toLp, Lp.coeFn_smul r (g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k)),
      Lp.coeFn_sub g_k (VarLpVec.toLpTwoL hp2 hΩ (ν k)),
      W1px0.gradient_toH10L_ae hp2 (u (k + 1)), VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν k)] with
        x hadd hsub1 heta1 hetaS hsmul hsub2 hg hnu
    rw [hadd, Pi.add_apply]
    change (etaL2Seq hη_mem (k + 1) - hηStar.toLp (ηStar : _ → _)) x + _ = _
    rw [hsub1, Pi.sub_apply, heta1, hetaS, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply, hg, hnu]
  have hae_rhs : (dGSeq hp2 u uStar (k + 1) : _ → _) =ᵐ[μ]
      fun x ↦ W1px0.gradient (u (k + 1)) x - W1px0.gradient uStar x := by
    filter_upwards [Lp.coeFn_sub g_k gStar, W1px0.gradient_toH10L_ae hp2 (u (k + 1)),
      W1px0.gradient_toH10L_ae hp2 uStar] with x hsub hg1 hg2
    change (g_k - gStar) x = _; rw [hsub, Pi.sub_apply, hg1, hg2]
  rw [show dGSeq hp2 u uStar (k + 1) - dNuSeq hp2 hΩ ν νStar k =
    g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k) by
      dsimp [dGSeq, dNuSeq, g_k]; rw [← gStar_eq_nuStar hp hp2 hr hsaddle]; abel,
    lp_inner_eq_integral_ae hae_lhs hae_rhs]
  refine (integral_congr_ae ?_).trans hsub_eq
  filter_upwards [w1px0_gradient_sub_ae' (u (k + 1)) uStar] with x hx
  rw [hx, inner_add_left, inner_sub_left]; ring

include hp hr hsaddle hseq in
private lemma step_b_inner_le_zero (k : ℕ) :
    (∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν (k + 1) x) -
      TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν (k + 1) x - νStar x⟫_ℝ) +
      ⟪-dEtaSeq hη_mem hηStar (k + 1) + r • (dNuSeq hp2 hΩ ν νStar (k + 1) -
        dGSeq hp2 u uStar (k + 1)), dNuSeq hp2 hΩ ν νStar (k + 1)⟫_ℝ ≤ 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let g_k := TauCeti.W1p.gradient ((W1px0.toH10L hp2 (u (k + 1)) : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p volume Ω 2)
  have hk1 : 1 ≤ k + 1 := by omega
  have hb := hseq.step_b hk1 νStar
  have hFactConj : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  have hInt1 : Integrable (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν (k + 1) x) -
      TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν (k + 1) x - νStar x⟫_ℝ) μ :=
    integrable_inner_of_memVarLpVec hp (memVarLpVec_sub_fun'
      (memVarLpVec_conjExponent_pLaplaceVec hp (ν (k + 1)).memVarLpVec)
      (memVarLpVec_conjExponent_pLaplaceVec hp νStar.memVarLpVec))
      (memVarLpVec_sub_fun' (ν (k + 1)).memVarLpVec νStar.memVarLpVec)
  have hInt2 : Integrable (fun x ↦ ⟪-(η (k + 1) x - ηStar x) +
      r • (ν (k + 1) x - W1px0.gradient (u (k + 1)) x), ν (k + 1) x - νStar x⟫_ℝ) μ :=
    integrable_inner_of_memLp_two (((hη_mem (k + 1) hk1).sub hηStar).neg.add
      (((memLp_two_of_memVarLpVec hp hp2 hΩ (ν (k + 1)).memVarLpVec).sub
        (memLp_two_of_memVarLpVec hp hp2 hΩ
          (W1px0.memVarLpVec_gradient (u (k + 1))))).const_smul r))
      ((memLp_two_of_memVarLpVec hp hp2 hΩ (ν (k + 1)).memVarLpVec).sub
        (memLp_two_of_memVarLpVec hp hp2 hΩ νStar.memVarLpVec))
  have hae_lhs : (-dEtaSeq hη_mem hηStar (k + 1) +
      r • (VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1)) - g_k) : _ → _) =ᵐ[μ]
      fun x ↦ -(η (k + 1) x - ηStar x) + r • (ν (k + 1) x - W1px0.gradient (u (k + 1)) x) := by
    filter_upwards [Lp.coeFn_add (-dEtaSeq hη_mem hηStar (k + 1))
        (r • (VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1)) - g_k)),
      Lp.coeFn_neg (dEtaSeq hη_mem hηStar (k + 1)),
      Lp.coeFn_sub (etaL2Seq hη_mem (k + 1)) (hηStar.toLp (ηStar : _ → _)), etaL2Seq_ae hη_mem hk1,
      hηStar.coeFn_toLp, Lp.coeFn_smul r (VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1)) - g_k),
      Lp.coeFn_sub (VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1))) g_k,
      VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν (k + 1)), W1px0.gradient_toH10L_ae hp2 (u (k + 1))] with x
        hadd hneg hsub1 heta1 hetaS hsmul hsub2 hnu hg
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply]
    change -(etaL2Seq hη_mem (k + 1) - hηStar.toLp (ηStar : _ → _)) x + _ = _
    rw [hsub1, Pi.sub_apply, heta1, hetaS, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply, hnu, hg]
  have hae_rhs : (dNuSeq hp2 hΩ ν νStar (k + 1) : _ → _) =ᵐ[μ]
      fun x ↦ ν (k + 1) x - νStar x := by
    filter_upwards [Lp.coeFn_sub (VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1)))
      (VarLpVec.toLpTwoL hp2 hΩ νStar), VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν (k + 1)),
      VarLpVec.coeFn_toLpTwoL hp2 hΩ νStar] with x hsub' h1 h2
    change (VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1)) - VarLpVec.toLpTwoL hp2 hΩ νStar) x = _
    rw [hsub', Pi.sub_apply, h1, h2]
  have hae_b : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν (k + 1) x) - η (k + 1) x +
      r • (ν (k + 1) x - W1px0.gradient (u (k + 1)) x), νStar x - ν (k + 1) x⟫_ℝ) =ᵐ[μ]
      fun x ↦ -(⟪TauCeti.PDE.pLaplaceVec (p x) (ν (k + 1) x) -
          TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν (k + 1) x - νStar x⟫_ℝ +
        ⟪-(η (k + 1) x - ηStar x) + r • (ν (k + 1) x - W1px0.gradient (u (k + 1)) x),
          ν (k + 1) x - νStar x⟫_ℝ) :=
    (hsaddle.eta_ae_eq_pLaplaceVec_nu hp hr).mono fun x hx ↦ by
      dsimp at hx ⊢
      rw [show TauCeti.PDE.pLaplaceVec (p x) (ν (k + 1) x) - η (k + 1) x +
          r • (ν (k + 1) x - W1px0.gradient (u (k + 1)) x) = (TauCeti.PDE.pLaplaceVec (p x)
          (ν (k + 1) x) - TauCeti.PDE.pLaplaceVec (p x) (νStar x)) +
          (-(η (k + 1) x - ηStar x) + r • (ν (k + 1) x - W1px0.gradient (u (k + 1)) x)) by
          rw [← hx]; abel, ← neg_sub (ν (k + 1) x) (νStar x), inner_neg_right, inner_add_left]
  rw [integral_congr_ae hae_b, integral_neg, integral_add hInt1 hInt2] at hb
  rw [show dNuSeq hp2 hΩ ν νStar (k + 1) - dGSeq hp2 u uStar (k + 1) =
    VarLpVec.toLpTwoL hp2 hΩ (ν (k + 1)) - g_k by
      dsimp [dGSeq, dNuSeq, g_k]; rw [← gStar_eq_nuStar hp hp2 hr hsaddle]; abel,
    lp_inner_eq_integral_ae hae_lhs hae_rhs]; linarith

include hp hr hsaddle hseq in
private lemma dη_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    dEtaSeq hη_mem hηStar (k + 1) =
      dEtaSeq hη_mem hηStar k + r • (dGSeq hp2 u uStar k - dNuSeq hp2 hΩ ν νStar k) := by
  let g_k := TauCeti.W1p.gradient ((W1px0.toH10L hp2 (u k) : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p volume Ω 2)
  rw [show dGSeq hp2 u uStar k - dNuSeq hp2 hΩ ν νStar k =
    g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k) by
      dsimp [dGSeq, dNuSeq, g_k]; rw [← gStar_eq_nuStar hp hp2 hr hsaddle]; abel]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (etaL2Seq hη_mem (k + 1)) (hηStar.toLp (ηStar : _ → _)),
    etaL2Seq_ae hη_mem (k := k + 1) (by omega), hseq.step_c hk,
    Lp.coeFn_add (dEtaSeq hη_mem hηStar k) (r • (g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k))),
    Lp.coeFn_sub (etaL2Seq hη_mem k) (hηStar.toLp (ηStar : _ → _)),
    Lp.coeFn_smul r (g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k)),
    Lp.coeFn_sub g_k (VarLpVec.toLpTwoL hp2 hΩ (ν k)), etaL2Seq_ae hη_mem hk,
    hηStar.coeFn_toLp, W1px0.gradient_toH10L_ae hp2 (u k),
    VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν k)] with x h1 h2 h3 h4 h5 h6 h7 h8 hS h9 h10
  change (etaL2Seq hη_mem (k + 1) - hηStar.toLp (ηStar : _ → _)) x =
    (dEtaSeq hη_mem hηStar k + r • (g_k - VarLpVec.toLpTwoL hp2 hΩ (ν k))) x
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply]
  change _ = (etaL2Seq hη_mem k - hηStar.toLp (ηStar : _ → _)) x + _
  rw [h5, Pi.sub_apply, h8, hS, h6, Pi.smul_apply, h7, Pi.sub_apply, h9, h10]; abel

end GlowinskiSteps

private lemma hilbert_descent_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℝ} (hr : 0 < r) {dη dη_next dν_prev dν dg : H} {M : ℝ}
    (h1 : ⟪dη + r • (dg - dν_prev), dg⟫_ℝ = 0)
    (h2 : M + ⟪-dη + r • (dν - dg), dν⟫_ℝ ≤ 0)
    (hsuc : dη_next = dη + r • (dg - dν)) :
    (r⁻¹ * ‖dη_next‖ ^ 2 + r * ‖dν‖ ^ 2) + (2 * M + r * ‖dg - dν_prev‖ ^ 2) ≤
      r⁻¹ * ‖dη‖ ^ 2 + r * ‖dν_prev‖ ^ 2 := by
  have hid := hilbert_step_identity hr.ne' dη dν_prev dν dg; rw [← hsuc] at hid; linarith

private lemma w1p0_tendsto_of_gradient_tendsto {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {u_seq : ℕ → TauCeti.W1p0 volume Ω 2} {u_lim : TauCeti.W1p0 volume Ω 2}
    (hg_tend : Tendsto (fun k ↦ TauCeti.W1p.gradient (u_seq k : TauCeti.W1p volume Ω 2))
      atTop (𝓝 (TauCeti.W1p.gradient (u_lim : TauCeti.W1p volume Ω 2)))) :
    Tendsto u_seq atTop (𝓝 u_lim) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend).const_mul (2 * R + 1))
  let w : TauCeti.W1p0 volume Ω 2 := u_seq k - u_lim
  have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w : TauCeti.W1p volume Ω 2)
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball w.2
  have hgrad : TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (u_seq k : TauCeti.W1p volume Ω 2) -
        TauCeti.W1p.gradient (u_lim : TauCeti.W1p volume Ω 2) := by
    simp [w, ← TauCeti.W1p.gradientL_apply]
  change ‖w‖ ≤ _; rw [show ‖w‖ = ‖(w : TauCeti.W1p volume Ω 2)‖ from rfl, ← hgrad]; linarith

/-- **Strong convergence of the decomposition–coordination algorithm**: under
`p ∈ 𝒫(ℝ^{n+1})` with `2 ≤ p_-`, bounded open domain `Ω ⊆ ball c R`, positive penalty `r > 0`, a
saddle point `(u*, ν*, η*)` with `η* ∈ L²`, and a variational decomposition–coordination sequence
`(u_k, ν_k, η_k)` with `η_1 ∈ L²`:
1. `u_k → u*` strongly in `H_0^1(Ω)` (`TauCeti.W1p0 volume Ω 2`);
2. `ν_k → ν*` strongly in `L²(Ω; ℝ^{n+1})`;
3. `η_{k+1} - η_k → 0` strongly in `L²(Ω; ℝ^{n+1})`;
4. `(η_k)_{k ≥ 1}` lies in and is bounded in `L²(Ω; ℝ^{n+1})`. -/
theorem glowinski_convergence {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fact (MemP1 p)]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ℝ}
    {r : ℝ} (hr : 0 < r)
    {uStar : W1px0 p Ω hΩ}
    {νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    {ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar)
    {u : ℕ → W1px0 p Ω hΩ}
    {ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    (hseq : IsVariationalDecompSeq p Ω hΩ f r u ν η)
    (hη1 : MemLp (η 1 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict Ω))
    (hηStar : MemLp (ηStar : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict Ω)) :
    Tendsto (fun k ↦ W1px0.toH10L hp2 (u k)) atTop (𝓝 (W1px0.toH10L hp2 uStar)) ∧
    Tendsto (fun k ↦ VarLpVec.toLpTwoL hp2 hΩ (ν k)) atTop
      (𝓝 (VarLpVec.toLpTwoL hp2 hΩ νStar)) ∧
    Tendsto (fun k ↦ eLpNorm (fun x ↦ η (k + 1) x - η k x) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      MemLp (η k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict Ω) ∧
      eLpNorm (η k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal C) := by
  have hη_mem := hseq.memLp_two_eta hp hp2 hη1
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hdη_ae : ∀ k, 1 ≤ k →
      (dEtaSeq hη_mem hηStar k : _ → _) =ᵐ[μ] fun x ↦ η k x - ηStar x := fun k hk ↦ by
    filter_upwards [Lp.coeFn_sub (etaL2Seq hη_mem k) (hηStar.toLp (ηStar : _ → _)),
      etaL2Seq_ae hη_mem hk, hηStar.coeFn_toLp] with x h1 h2 h3
    change (etaL2Seq hη_mem k - hηStar.toLp (ηStar : _ → _)) x = _; rw [h1, Pi.sub_apply, h2, h3]
  have hdν_ae : ∀ k, (dNuSeq hp2 hΩ ν νStar k : _ → _) =ᵐ[μ] fun x ↦ ν k x - νStar x := fun k ↦ by
    filter_upwards [Lp.coeFn_sub (VarLpVec.toLpTwoL hp2 hΩ (ν k)) (VarLpVec.toLpTwoL hp2 hΩ νStar),
      VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν k), VarLpVec.coeFn_toLpTwoL hp2 hΩ νStar] with x h1 h2 h3
    change (VarLpVec.toLpTwoL hp2 hΩ (ν k) - VarLpVec.toLpTwoL hp2 hΩ νStar) x = _
    rw [h1, Pi.sub_apply, h2, h3]
  let M : ℕ → ℝ := fun k ↦ ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν k x) -
    TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν k x - νStar x⟫_ℝ
  have hM_nonneg : ∀ k, 0 ≤ M k := fun _ ↦
    integral_nonneg fun x ↦ TauCeti.PDE.inner_pLaplaceVec_sub_nonneg (hp.one_lt x) _ _
  let Φ : ℕ → ℝ := fun k ↦
    r⁻¹ * ‖dEtaSeq hη_mem hηStar (k + 1)‖ ^ 2 + r * ‖dNuSeq hp2 hΩ ν νStar k‖ ^ 2
  let B : ℕ → ℝ := fun k ↦
    2 * M (k + 1) + r * ‖dGSeq hp2 u uStar (k + 1) - dNuSeq hp2 hΩ ν νStar k‖ ^ 2
  have hdesc_res := nonneg_descent_summable (a := Φ) (b := B) (fun _ ↦ by positivity)
    (fun k ↦ add_nonneg (mul_nonneg zero_le_two (hM_nonneg _)) (by positivity)) fun k ↦
    hilbert_descent_ineq hr (step_a_inner_eq_zero hp hp2 hr.le hsaddle hseq hη_mem hηStar k)
      (step_b_inner_le_zero hp hp2 hr.le hsaddle hseq hη_mem hηStar k)
      (dη_succ_eq hp hp2 hr.le hsaddle hseq hη_mem hηStar (k := k + 1) (by omega))
  have hM_tend : Tendsto M atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun k ↦ hM_nonneg (k + 1)) (fun k ↦ ?_)
      (by simpa using hdesc_res.2.const_mul (2 : ℝ)⁻¹)
    have : 0 ≤ r * ‖dGSeq hp2 u uStar (k + 1) - dNuSeq hp2 hΩ ν νStar k‖ ^ 2 := by positivity
    dsimp [B]; linarith
  have hdiff_tend : Tendsto (fun k ↦ dGSeq hp2 u uStar (k + 1) - dNuSeq hp2 hΩ ν νStar k)
      atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hm := hM_nonneg (k + 1)
      have hle : r * ‖dGSeq hp2 u uStar (k + 1) - dNuSeq hp2 hΩ ν νStar k‖ ^ 2 ≤ B k := by
        dsimp [B]; linarith
      simpa [hr.ne'] using mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le))
      (by simpa using hdesc_res.2.const_mul r⁻¹))
  have hdν_tend : Tendsto (dNuSeq hp2 hΩ ν νStar) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero <| by
      simp_rw [fun k ↦ lp_norm_sq_eq_integral_ae (hdν_ae k)]
      exact tendsto_lintegral_sq_of_tendsto_varVecModular hΩ hp hp2
        (mod_tendsto_zero_of_pLaplace_tendsto hp hp2 hM_tend)
  have hdg_tend : Tendsto (dGSeq hp2 u uStar) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa using hdiff_tend.add hdν_tend
  have hη_diff_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ η (k + 1) x - η k x) 2 μ) atTop (𝓝 0) := by
    have hn : Tendsto (fun k ↦ ‖r • (dGSeq hp2 u uStar k - dNuSeq hp2 hΩ ν νStar k)‖)
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using (hdg_tend.sub hdν_tend).const_smul r)
    refine (by simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hn :
      Tendsto (fun k ↦ ENNReal.ofReal ‖r • (dGSeq hp2 u uStar k - dNuSeq hp2 hΩ ν νStar k)‖)
        atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hae : (fun x ↦ η (k + 1) x - η k x) =ᵐ[μ] ((r • (dGSeq hp2 u uStar k -
        dNuSeq hp2 hΩ ν νStar k) : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 μ) : _ → _) := by
      rw [← show dEtaSeq hη_mem hηStar (k + 1) - dEtaSeq hη_mem hηStar k =
          r • (dGSeq hp2 u uStar k - dNuSeq hp2 hΩ ν νStar k) by
        rw [dη_succ_eq hp hp2 hr.le hsaddle hseq hη_mem hηStar hk, add_sub_cancel_left]]
      filter_upwards [hdη_ae (k + 1) (by omega), hdη_ae k hk,
        Lp.coeFn_sub (dEtaSeq hη_mem hηStar (k + 1)) (dEtaSeq hη_mem hηStar k)] with x h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]; abel
    rw [eLpNorm_congr_ae hae]; exact (ofReal_norm _).trans (Lp.eNorm_def _)
  refine ⟨w1p0_tendsto_of_gradient_tendsto hball (tendsto_sub_nhds_zero_iff.mp hdg_tend),
    tendsto_sub_nhds_zero_iff.mp hdν_tend, hη_diff_tend,
    Real.sqrt (r * Φ 0) + ‖hηStar.toLp (ηStar : _ → _)‖, fun k hk ↦ ⟨hη_mem k hk, ?_⟩⟩
  have hΦ_k : r⁻¹ * ‖dEtaSeq hη_mem hηStar k‖ ^ 2 ≤ Φ 0 := by
    have hle := hdesc_res.1 (k - 1)
    have : 0 ≤ r * ‖dNuSeq hp2 hΩ ν νStar (k - 1)‖ ^ 2 := by positivity
    dsimp [Φ] at hle; rw [Nat.sub_add_cancel hk] at hle; linarith
  have hη_bound : ‖etaL2Seq hη_mem k‖ ≤ Real.sqrt (r * Φ 0) + ‖hηStar.toLp (ηStar : _ → _)‖ := by
    rw [show etaL2Seq hη_mem k = dEtaSeq hη_mem hηStar k + hηStar.toLp (ηStar : _ → _) by
      dsimp [dEtaSeq]; abel]
    exact (norm_add_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le (by
      have := mul_le_mul_of_nonneg_left hΦ_k hr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this)) le_rfl)
  calc eLpNorm (η k : _ → _) 2 μ = eLpNorm (etaL2Seq hη_mem k : _ → _) 2 μ :=
        eLpNorm_congr_ae (etaL2Seq_ae hη_mem hk).symm
    _ = ENNReal.ofReal ‖etaL2Seq hη_mem k‖ := ((ofReal_norm _).trans (Lp.eNorm_def _)).symm
    _ ≤ ENNReal.ofReal (Real.sqrt (r * Φ 0) + ‖hηStar.toLp (ηStar : _ → _)‖) :=
        ENNReal.ofReal_le_ofReal hη_bound

/-- `Lp`-valued form of the strong convergence theorem: for any sequence `(ηL2 k)` in
`L²(Ω; ℝ^{n+1})` representing `(η k)_{k ≥ 1}` almost everywhere, `ηL2 (k + 1) - ηL2 k → 0`
strongly in `L²` and `(ηL2 k)_{k ≥ 1}` is norm-bounded. -/
theorem glowinski_convergence_lp {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fact (MemP1 p)]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ℝ}
    {r : ℝ} (hr : 0 < r) {uStar : W1px0 p Ω hΩ}
    {νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    {ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) {u : ℕ → W1px0 p Ω hΩ}
    {ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace ℝ (Fin (n + 1)))}
    (hseq : IsVariationalDecompSeq p Ω hΩ f r u ν η)
    (ηL2 : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hη_eq : ∀ k : ℕ, 1 ≤ k →
      (ηL2 k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] η k)
    (hηStar : MemLp (ηStar : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict Ω)) :
    Tendsto (fun k ↦ W1px0.toH10L hp2 (u k)) atTop (𝓝 (W1px0.toH10L hp2 uStar)) ∧
    Tendsto (fun k ↦ VarLpVec.toLpTwoL hp2 hΩ (ν k)) atTop
      (𝓝 (VarLpVec.toLpTwoL hp2 hΩ νStar)) ∧
    Tendsto (fun k ↦ ηL2 (k + 1) - ηL2 k) atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ‖ηL2 k‖ ≤ C) := by
  have hres := glowinski_convergence hp hp2 hball hr hsaddle hseq
    ((Lp.memLp (ηL2 1)).ae_eq (hη_eq 1 le_rfl)) hηStar
  let C : ℝ := hres.2.2.2.choose; have hC := hres.2.2.2.choose_spec
  refine ⟨hres.1, hres.2.1, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, max C 0, fun k hk ↦ ?_⟩
  · refine (by simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hres.2.2.1 :
      Tendsto (fun k ↦ (eLpNorm (fun x ↦ η (k + 1) x - η k x) 2 (volume.restrict Ω)).toReal)
        atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hae : ((ηL2 (k + 1) - ηL2 k : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict Ω)) : _ → _) =ᵐ[volume.restrict Ω] fun x ↦ η (k + 1) x - η k x := by
      filter_upwards [Lp.coeFn_sub (ηL2 (k + 1)) (ηL2 k), hη_eq (k + 1) (by omega),
        hη_eq k hk] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    change (eLpNorm (fun x ↦ η (k + 1) x - η k x) 2 (volume.restrict Ω)).toReal =
      ‖ηL2 (k + 1) - ηL2 k‖
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
  · rw [Lp.norm_def, eLpNorm_congr_ae (hη_eq k hk)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hC k hk).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).trans_eq
      (ENNReal.toReal_ofReal (le_max_right _ _))

end GlowinskiTheorem

/-! ### Equivalence of the variational algorithm at `r = 1` and `IsDecompCoordIter` -/

section AlgorithmEquivalence

private lemma lp_inner_real_eq_integral_ae {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {a b : Lp ℝ 2 μ} {a₀ b₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : (a : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] a₀)
    (hb : (b : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] b₀) :
    ⟪a, b⟫_ℝ = ∫ x, a₀ x * b₀ x ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hax hbx; rw [hax, hbx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma step_a_iff_weakPoissonStep {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} [Fact (MemP1 p)]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d))) ℝ}
    {fL2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_eq : (fL2 : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {u_n : W1px0 p Ω hΩ}
    {ν_prev : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
    {η_n : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    {η_nL2 : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hη_eq : (η_nL2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] η_n) :
    IsWeakPoissonStep fL2 η_nL2 (VarLpVec.toLpTwoL hp2 hΩ ν_prev) (W1px0.toH10L hp2 u_n) ↔
      ∀ v : W1px0 p Ω hΩ,
        0 ≤ (∫ x in Ω, f x * (W1px0.value u_n x - W1px0.value v x)) +
          ∫ x in Ω, ⟪η_n x + (1 : ℝ) • (W1px0.gradient u_n x - ν_prev x),
            W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ := by
  have hη_mem2 : MemLp (η_n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict Ω) := (Lp.memLp η_nL2).ae_eq hη_eq
  have hae_diff : (η_nL2 - VarLpVec.toLpTwoL hp2 hΩ ν_prev : _ → _) =ᵐ[volume.restrict Ω]
      fun x ↦ η_n x - ν_prev x := by
    filter_upwards [Lp.coeFn_sub η_nL2 (VarLpVec.toLpTwoL hp2 hΩ ν_prev), hη_eq,
      VarLpVec.coeFn_toLpTwoL hp2 hΩ ν_prev] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
  constructor
  · intro hw v; rw [isWeakPoissonStep_iff_inner] at hw
    have hspec := hw (W1px0.toH10L hp2 (v - u_n))
    rw [lp_inner_eq_integral_ae (W1px0.gradient_toH10L_ae hp2 u_n)
        ((W1px0.gradient_toH10L_ae hp2 (v - u_n)).trans (w1px0_gradient_sub_ae' v u_n)),
      lp_inner_real_eq_integral_ae hf_eq
        ((W1px0.value_toH10L_ae hp2 (v - u_n)).trans (w1px0_value_sub_ae' v u_n)),
      lp_inner_eq_integral_ae hae_diff
        ((W1px0.gradient_toH10L_ae hp2 (v - u_n)).trans (w1px0_gradient_sub_ae' v u_n))] at hspec
    have hInt_gu : Integrable (fun x ↦ ⟪W1px0.gradient u_n x,
        W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ) (volume.restrict Ω) :=
      integrable_inner_of_memLp_two
        (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient u_n))
        ((memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient v)).sub
          (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient u_n)))
    have hInt_ην : Integrable (fun x ↦ ⟪η_n x - ν_prev x,
        W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ) (volume.restrict Ω) :=
      integrable_inner_of_memLp_two
        (hη_mem2.sub (memLp_two_of_memVarLpVec hp hp2 hΩ ν_prev.memVarLpVec))
        ((memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient v)).sub
          (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient u_n)))
    rw [show ∫ x in Ω, f x * (W1px0.value u_n x - W1px0.value v x) =
        -∫ x in Ω, f x * (W1px0.value v x - W1px0.value u_n x) by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
      show ∫ x in Ω, ⟪η_n x + (1 : ℝ) • (W1px0.gradient u_n x - ν_prev x),
        W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ = (∫ x in Ω, ⟪η_n x - ν_prev x,
        W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ) + ∫ x in Ω, ⟪W1px0.gradient u_n x,
        W1px0.gradient v x - W1px0.gradient u_n x⟫_ℝ by
      rw [← integral_add hInt_ην hInt_gu]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [one_smul, ← inner_add_left]; congr 1; abel)]
    linarith
  · intro ha; rw [isWeakPoissonStep_iff_inner]
    let g_u := TauCeti.W1p.gradient ((W1px0.toH10L hp2 u_n : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2)
    let νL2_prev := VarLpVec.toLpTwoL hp2 hΩ ν_prev
    let s : Set (TauCeti.W1p volume Ω 2) :=
      {w | ⟪g_u, TauCeti.W1p.gradient w⟫_ℝ =
        ⟪fL2, TauCeti.W1p.value w⟫_ℝ - ⟪η_nL2 - νL2_prev, TauCeti.W1p.gradient w⟫_ℝ}
    have hs : IsClosed s := by
      simpa only [s, Pi.sub_apply, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply] using
        isClosed_eq (continuous_const.inner
            (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous)
          ((continuous_const.inner (TauCeti.W1p.valueL (mu := volume) (Omega := Ω)
            (p := 2)).continuous).sub (continuous_const.inner
              (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous))
    have hφ : ∀ φ : 𝓓(Ω, ℝ), TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ ∈ s := fun φ ↦ by
      dsimp only [s, Set.mem_ofPred_eq]; let w := W1px0.ofTestFunctionₗ p Ω hΩ φ
      have h_val_φ : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) : _ → ℝ)
          =ᵐ[volume.restrict Ω] W1px0.value w :=
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ).trans
          (W1px0.value_ofTestFunctionₗ_ae (p := p) (hΩ := hΩ) φ).symm
      have h_grad_φ : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
          _ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω] W1px0.gradient w := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact Filter.EventuallyEq.trans
          (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ)
          (W1px0.gradient_ofTestFunctionₗ_ae (p := p) (hΩ := hΩ) φ).symm
      have hInt_gu : Integrable (fun x ↦ ⟪W1px0.gradient u_n x, W1px0.gradient w x⟫_ℝ)
          (volume.restrict Ω) := integrable_inner_of_memLp_two
        (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient u_n))
        (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient w))
      have hInt_ην : Integrable (fun x ↦ ⟪η_n x - ν_prev x, W1px0.gradient w x⟫_ℝ)
          (volume.restrict Ω) := integrable_inner_of_memLp_two
        (hη_mem2.sub (memLp_two_of_memVarLpVec hp hp2 hΩ ν_prev.memVarLpVec))
        (memLp_two_of_memVarLpVec hp hp2 hΩ (W1px0.memVarLpVec_gradient w))
      rw [lp_inner_eq_integral_ae (W1px0.gradient_toH10L_ae hp2 u_n) h_grad_φ,
        lp_inner_real_eq_integral_ae hf_eq h_val_φ,
        lp_inner_eq_integral_ae hae_diff h_grad_φ]
      exact eq_sub_of_add_eq ((show (∫ x in Ω, ⟪W1px0.gradient u_n x, W1px0.gradient w x⟫_ℝ) +
          ∫ x in Ω, ⟪η_n x - ν_prev x, W1px0.gradient w x⟫_ℝ =
          ∫ x in Ω, ⟪η_n x + (1 : ℝ) • (W1px0.gradient u_n x - ν_prev x),
            W1px0.gradient w x⟫_ℝ by
        rw [← integral_add hInt_gu hInt_ην]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [one_smul, ← inner_add_left]; congr 1; abel)).trans
        (step_a_single_eq ha w).symm)
    intro w; exact TauCeti.w1p0Submodule_subset_of_isClosed hs hφ w.2

private lemma step_b_iff_nu_ae {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} [Fact (MemP1 p)]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    {u_n : W1px0 p Ω hΩ}
    {ν_n : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
    {η_n : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    {η_nL2 : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hη_eq : (η_nL2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] η_n) :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖VarLpVec.toLpTwoL hp2 hΩ ν_n x‖ ^ (p x - 2) • VarLpVec.toLpTwoL hp2 hΩ ν_n x +
          VarLpVec.toLpTwoL hp2 hΩ ν_n x =
        η_nL2 x + TauCeti.W1p.gradient ((W1px0.toH10L hp2 u_n : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x) ↔
      ∀ ν' : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)),
        0 ≤ ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν_n x) - η_n x +
          (1 : ℝ) • (ν_n x - W1px0.gradient u_n x), ν' x - ν_n x⟫_ℝ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hFactConj : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  constructor
  · intro hnu ν'
    have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν_n x) - η_n x +
        (1 : ℝ) • (ν_n x - W1px0.gradient u_n x), ν' x - ν_n x⟫_ℝ) =ᵐ[μ] 0 := by
      filter_upwards [hnu, VarLpVec.coeFn_toLpTwoL hp2 hΩ ν_n, hη_eq,
        W1px0.gradient_toH10L_ae hp2 u_n] with x hx h1 h2 h3
      rw [h1, h2, h3] at hx; dsimp
      rw [TauCeti.PDE.pLaplaceVec_def, one_smul, show ‖ν_n x‖ ^ (p x - 2) • ν_n x - η_n x +
        (ν_n x - W1px0.gradient u_n x) = (‖ν_n x‖ ^ (p x - 2) • ν_n x + ν_n x) -
        (η_n x + W1px0.gradient u_n x) by abel, hx, sub_self, inner_zero_left]
    rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero, le_refl]
  · intro hb
    let diffVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
      TauCeti.PDE.pLaplaceVec (p x) (ν_n x) - η_n x + (ν_n x - W1px0.gradient u_n x)
    let cap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ (max (1 : ℝ) ‖y‖)⁻¹ • y
    have hcap_cont : Continuous cap := Continuous.smul (Continuous.inv₀
      (continuous_const.max continuous_norm) fun y ↦
        (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖y‖)).ne') continuous_id
    let μ_test : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ cap (diffVec x)
    have hμ_top : MemLp μ_test ⊤ μ := memLp_top_of_bound
      (hcap_cont.comp_aestronglyMeasurable ((memVarLpVec_sub_fun'
        (memVarLpVec_conjExponent_pLaplaceVec hp ν_n.memVarLpVec) η_n.memVarLpVec).1.add
        (memVarLpVec_sub_fun' ν_n.memVarLpVec (W1px0.memVarLpVec_gradient u_n)).1)) 1
      (Eventually.of_forall fun x ↦ by
        dsimp [μ_test, cap]
        have hpos : 0 < max (1 : ℝ) ‖diffVec x‖ := zero_lt_one.trans_le (le_max_left _ _)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div,
          div_le_one hpos]; exact le_max_right _ _)
    have hμ_2 : MemLp μ_test 2 μ := by
      have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ⟩; exact hμ_top.mono_exponent (by simp)
    let ν_test := VarLpVec.ofMemLpTop hp.memP1.memP0 hΩ μ_test hμ_top
    have hν_test_ae := VarLpVec.coeFn_ofMemLpTop hp.memP1.memP0 hΩ μ_test hμ_top
    have hInt_dμ : Integrable (fun x ↦ ⟪diffVec x, μ_test x⟫_ℝ) μ :=
      ((integrable_inner_of_memVarLpVec hp (memVarLpVec_sub_fun'
          (memVarLpVec_conjExponent_pLaplaceVec hp ν_n.memVarLpVec) η_n.memVarLpVec)
          (memVarLpVec_of_memLp_top hp.memP1.memP0 hΩ hμ_top)).add
        (integrable_inner_of_memLp_two (memLp_two_of_memVarLpVec hp hp2 hΩ
          (memVarLpVec_sub_fun' ν_n.memVarLpVec (W1px0.memVarLpVec_gradient u_n))) hμ_2)).congr
        (Eventually.of_forall fun _ ↦ by dsimp [diffVec]; rw [← inner_add_left])
    have hpos := hb (ν_n + ν_test); have hneg := hb (ν_n - ν_test)
    simp only [one_smul] at hpos hneg
    have hae_pos : (fun x ↦ ⟪diffVec x, (ν_n + ν_test) x - ν_n x⟫_ℝ) =ᵐ[μ]
        fun x ↦ ⟪diffVec x, μ_test x⟫_ℝ := by
      filter_upwards [VarLpVec.coeFn_add ν_n ν_test, hν_test_ae] with x hadd ht
      dsimp at hadd ht ⊢; rw [hadd, add_sub_cancel_left, ht]
    have hae_neg : (fun x ↦ ⟪diffVec x, (ν_n - ν_test) x - ν_n x⟫_ℝ) =ᵐ[μ]
        fun x ↦ -⟪diffVec x, μ_test x⟫_ℝ := by
      filter_upwards [VarLpVec.coeFn_sub ν_n ν_test, hν_test_ae] with x hsub ht
      dsimp at hsub ht ⊢; rw [hsub, sub_sub_cancel_left, inner_neg_right, ht]
    change 0 ≤ ∫ x in Ω, ⟪diffVec x, (ν_n + ν_test) x - ν_n x⟫_ℝ at hpos
    change 0 ≤ ∫ x in Ω, ⟪diffVec x, (ν_n - ν_test) x - ν_n x⟫_ℝ at hneg
    rw [integral_congr_ae hae_pos] at hpos; rw [integral_congr_ae hae_neg, integral_neg] at hneg
    have hd_ae0 : ∀ᵐ x ∂μ, diffVec x = 0 := by
      refine ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
          dsimp [μ_test, cap]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; positivity)
        hInt_dμ).mp (by linarith)).mono fun x hx ↦ ?_
      dsimp [μ_test, cap] at hx; rw [inner_smul_right, real_inner_self_eq_norm_sq] at hx
      rcases mul_eq_zero.mp hx with hinv | hsq
      · exact absurd hinv (inv_ne_zero (zero_lt_one.trans_le (le_max_left 1 ‖diffVec x‖)).ne')
      · exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    filter_upwards [hd_ae0, VarLpVec.coeFn_toLpTwoL hp2 hΩ ν_n, hη_eq,
      W1px0.gradient_toH10L_ae hp2 u_n] with x hdx h1 h2 h3
    rw [h1, h2, h3]; dsimp [diffVec] at hdx; rw [TauCeti.PDE.pLaplaceVec_def] at hdx
    exact sub_eq_zero.mp (by
      rw [show (‖ν_n x‖ ^ (p x - 2) • ν_n x + ν_n x) - (η_n x + W1px0.gradient u_n x) =
        ‖ν_n x‖ ^ (p x - 2) • ν_n x - η_n x + (ν_n x - W1px0.gradient u_n x) by abel, hdx])

/-- **Algorithm equivalence**: under `p ∈ 𝒫(ℝ^d)` with `2 ≤ p_-` on a finite-measure open
domain `Ω`, and `L²(Ω)` representatives `fL2` of `f` and `(ηL2 k)_{k ≥ 1}` of `(η k)_{k ≥ 1}`,
the continuous decomposition–coordination iteration `IsDecompCoordIter` coincides with the
variational sequence `IsVariationalDecompSeq` at penalty `r = 1`. -/
theorem decompCoordIter_iff_variationalDecompSeq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} [Fact (MemP1 p)]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d))) ℝ}
    (fL2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hf_eq : (fL2 : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {u : ℕ → W1px0 p Ω hΩ}
    {ν : ℕ → VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d))}
    (ηL2 : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hη_eq : ∀ k : ℕ, 1 ≤ k →
      (ηL2 k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] η k) :
    IsDecompCoordIter p fL2 (fun k ↦ W1px0.toH10L hp2 (u k))
        (fun k ↦ VarLpVec.toLpTwoL hp2 hΩ (ν k)) ηL2 ↔
      IsVariationalDecompSeq p Ω hΩ f 1 u ν η := by
  rw [isDecompCoordIter_def, isVariationalDecompSeq_def]
  refine forall_congr' fun n ↦ imp_congr_right fun hn ↦ and_congr
    (step_a_iff_weakPoissonStep hp hp2 hf_eq (hη_eq n hn))
    (and_congr (step_b_iff_nu_ae hp hp2 (hη_eq n hn)) ?_)
  let g_n := TauCeti.W1p.gradient ((W1px0.toH10L hp2 (u n) : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p volume Ω 2)
  let νL2_n := VarLpVec.toLpTwoL hp2 hΩ (ν n)
  constructor
  · intro heq; change ηL2 (n + 1) = ηL2 n + g_n - νL2_n at heq
    filter_upwards [hη_eq (n + 1) (by omega), hη_eq n hn, Lp.coeFn_sub (ηL2 n + g_n) νL2_n,
      Lp.coeFn_add (ηL2 n) g_n, W1px0.gradient_toH10L_ae hp2 (u n),
      VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν n)] with x hS hn0 hsub hadd hg hν
    rw [← hS, heq, hsub, Pi.sub_apply, hadd, Pi.add_apply, hn0, hg, hν, one_smul]; abel
  · intro hae; change ηL2 (n + 1) = ηL2 n + g_n - νL2_n; apply Lp.ext
    filter_upwards [hη_eq (n + 1) (by omega), hη_eq n hn, hae, Lp.coeFn_sub (ηL2 n + g_n) νL2_n,
      Lp.coeFn_add (ηL2 n) g_n, W1px0.gradient_toH10L_ae hp2 (u n),
      VarLpVec.coeFn_toLpTwoL hp2 hΩ (ν n)] with x hS hn0 hstep hsub hadd hg hν
    rw [hS, hstep, one_smul, hsub, Pi.sub_apply, hadd, Pi.add_apply, hn0, hg, hν]; abel

end AlgorithmEquivalence

/-! ### Non-vacuity witness and $r = 0$ erratum counterexample -/

section NonVacuityAndErratum

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev e2 (i : Fin 2) : R2 := EuclideanSpace.basisFun (Fin 2) ℝ i

private lemma witnessBall_lt_top : volume (witnessBall : Set R2) < ⊤ := by
  simpa [witnessBall] using (measure_ball_lt_top : volume (Metric.ball (0 : R2) 1) < ⊤)

private lemma memP_const_of_one_lt (c : ℝ) (hc : 1 < c) : MemP (fun _ : R2 ↦ c) :=
  ⟨measurable_const, by simpa using hc, ⟨c, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩⟩

private def w4Grad (x : R2) : R2 := _root_.gradient (witnessTestFunction : R2 → ℝ) x
private def w4Flux (x : R2) : R2 := ‖w4Grad x‖ ^ 2 • w4Grad x

private lemma w4Grad_contDiff : ContDiff ℝ 1 w4Grad :=
  (InnerProductSpace.toDual ℝ R2).symm.contDiff.comp
    (witnessTestFunction.contDiff.fderiv_right (by simp))

private lemma w4Flux_contDiff : ContDiff ℝ 1 w4Flux := by
  rw [show w4Flux = fun x ↦ ⟪w4Grad x, w4Grad x⟫_ℝ • w4Grad x from funext fun _ ↦ by simp [w4Flux]]
  exact (w4Grad_contDiff.inner ℝ w4Grad_contDiff).smul w4Grad_contDiff

private lemma w4Flux_supp_sub :
    Function.support w4Flux ⊆ tsupport (witnessTestFunction : R2 → ℝ) := by
  intro x hx; by_contra hnot
  have h0 : ∀ᶠ y in 𝓝 x, (witnessTestFunction : R2 → ℝ) y = 0 :=
    Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact hx (by simp [w4Flux, show w4Grad x = 0 by
    simp [w4Grad, _root_.gradient,
      (Filter.EventuallyEq.fderiv_eq h0).trans (fderiv_const_apply 0)]])

private lemma w4Flux_notMem_tsupport {x : R2}
    (hx : x ∉ tsupport (witnessTestFunction : R2 → ℝ)) : w4Flux x = 0 :=
  by_contra fun hne ↦ hx (w4Flux_supp_sub hne)

private def w4Div (x : R2) : ℝ :=
  - ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i)

private lemma w4Comp_contDiff (i : Fin 2) : ContDiff ℝ 1 (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) := by
  rw [show (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) = fun y ↦ innerSL ℝ (e2 i) (w4Flux y) from
    funext fun _ ↦ by simp [innerSL_apply_apply, real_inner_comm]]
  exact (innerSL ℝ (e2 i)).contDiff.comp w4Flux_contDiff

private lemma w4Comp_supp (i : Fin 2) : HasCompactSupport (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact witnessTestFunction.hasCompactSupport fun _ hx ↦
    w4Flux_supp_sub (Function.mem_support.mpr fun h0 ↦ Function.mem_support.mp hx (by simp [h0]))

private lemma w4Div_continuous : Continuous w4Div := continuous_neg.comp <| by
  change Continuous (fun x ↦ ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i))
  rw [show (fun x ↦ ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i)) =
    fun x ↦ fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 0⟫_ℝ) x (e2 0) +
      fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 1⟫_ℝ) x (e2 1) from funext fun _ ↦ Fin.sum_univ_two _]
  exact (((w4Comp_contDiff 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (((w4Comp_contDiff 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma w4Div_hasCompactSupport : HasCompactSupport w4Div :=
  HasCompactSupport.of_support_subset_isCompact witnessTestFunction.hasCompactSupport fun x hx ↦ by
    by_contra hnot
    have h0 : ∀ i : Fin 2, ∀ᶠ y in 𝓝 x, ⟪w4Flux y, e2 i⟫_ℝ = 0 := fun i ↦
      Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
        fun _ hy ↦ by simp [w4Flux_notMem_tsupport hy]
    exact Function.mem_support.mp hx (by
      rw [w4Div, Finset.sum_eq_zero fun i _ ↦ by
        rw [(Filter.EventuallyEq.fderiv_eq (h0 i)).trans (fderiv_const_apply 0)]; rfl, neg_zero])

private lemma w4_ibp_pair {p : R2 → ℝ} (_ : Fact (MemP1 p)) (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (witnessBall : Set R2) < ⊤} (v : W1px0 p witnessBall hΩ) :
    ∫ x in witnessBall, ⟪w4Flux x, W1px0.gradient v x⟫_ℝ =
      ∫ x in witnessBall, w4Div x * W1px0.value v x := by
  let vH : TauCeti.W1p volume witnessBall 2 :=
    ((W1px0.toH10L hp2 v : TauCeti.W1p0 volume witnessBall 2) : TauCeti.W1p volume witnessBall 2)
  have hcomp_lip : ∀ i : Fin 2, ∃ L : NNReal, LipschitzWith L (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) :=
    fun i ↦ by
      obtain ⟨C, hC⟩ := witnessTestFunction.hasCompactSupport.exists_bound_of_continuousOn
        ((w4Comp_contDiff i).continuous_fderiv one_ne_zero).continuousOn
      refine ⟨⟨max C 0, le_max_right C 0⟩, lipschitzWith_of_nnNorm_fderiv_le
        ((w4Comp_contDiff i).differentiable one_ne_zero) fun x ↦ ?_⟩
      change ‖fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x‖ ≤ max C 0
      by_cases hx : x ∈ tsupport (witnessTestFunction : R2 → ℝ)
      · exact (hC x hx).trans (le_max_left C 0)
      · rw [(Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono
          ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hx)
          fun _ hy ↦ by simp [w4Flux_notMem_tsupport hy])).trans (fderiv_const_apply 0), norm_zero]
        exact le_max_right C 0
  have h1 : ∫ x in witnessBall, ⟪w4Flux x, TauCeti.W1p.gradient vH x⟫_ℝ =
      ∫ x in witnessBall, w4Div x * TauCeti.W1p.value vH x := by
    rw [show (fun x ↦ ⟪w4Flux x, TauCeti.W1p.gradient vH x⟫_ℝ) =
        fun x ↦ ∑ i : Fin 2, ⟪w4Flux x, e2 i⟫_ℝ * ⟪TauCeti.W1p.gradient vH x, e2 i⟫_ℝ from
      funext fun x ↦ by
        rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (w4Flux x)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hb : ⟪e2 i, TauCeti.W1p.gradient vH x⟫_ℝ = ⟪TauCeti.W1p.gradient vH x, e2 i⟫_ℝ :=
            real_inner_comm _ _
          dsimp [e2] at hb ⊢; rw [hb],
      show (fun x ↦ w4Div x * TauCeti.W1p.value vH x) = fun x ↦ ∑ i : Fin 2,
        -(fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i)) * TauCeti.W1p.value vH x from
      funext fun x ↦ by
        dsimp [w4Div]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum _ fun i _ ↦ TauCeti.W1p.integrable_mul_inner_gradient vH
        (w4Comp_contDiff i).continuous (w4Comp_supp i) (e2 i),
      integral_finsetSum _ fun i _ ↦ by
        obtain ⟨L, hlip⟩ := hcomp_lip i
        rw [show (fun x ↦ -(fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i)) *
            TauCeti.W1p.value vH x) = fun x ↦ -(lineDeriv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i) *
              TauCeti.W1p.value vH x) from funext fun x ↦ by
            rw [((w4Comp_contDiff i).differentiable one_ne_zero x).lineDeriv_eq_fderiv, neg_mul]]
        exact (TauCeti.W1p.integrable_lineDeriv_mul_value vH hlip (w4Comp_supp i) (e2 i)).neg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨L, hlip⟩ := hcomp_lip i
    have hts : tsupport (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) ⊆ witnessBall :=
      (closure_minimal (fun _ hx ↦ w4Flux_supp_sub (Function.mem_support.mpr fun h0 ↦
        Function.mem_support.mp hx (by simp [h0]))) (isClosed_tsupport _)).trans
        witnessTestFunction.tsupport_subset
    have h1' := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg ENNReal.ofNat_ne_top
      vH hlip (w4Comp_supp i) hts (e2 i)
    have hld : ∀ x, lineDeriv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i) =
        fderiv ℝ (fun y ↦ ⟪w4Flux y, e2 i⟫_ℝ) x (e2 i) :=
      fun x ↦ ((w4Comp_contDiff i).differentiable one_ne_zero x).lineDeriv_eq_fderiv
    simp_rw [hld] at h1'
    have h2 := congrArg Neg.neg h1'; rw [neg_neg] at h2; rw [← h2, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.neg_apply]; ring)
  exact (integral_congr_ae (show (fun x ↦ ⟪w4Flux x, W1px0.gradient v x⟫_ℝ) =ᵐ[
      volume.restrict witnessBall] fun x ↦ ⟪w4Flux x, TauCeti.W1p.gradient vH x⟫_ℝ from
    (W1px0.gradient_toH10L_ae hp2 v).symm.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx])).trans
    (h1.trans (integral_congr_ae (show (fun x ↦ w4Div x * TauCeti.W1p.value vH x) =ᵐ[
      volume.restrict witnessBall] fun x ↦ w4Div x * W1px0.value v x from
    (W1px0.value_toH10L_ae hp2 v).symm.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx])))

private lemma w4Grad_pos_integral : 0 < ∫ x in witnessBall, ‖w4Grad x‖ ^ 4 := by
  let μB : Measure R2 := volume.restrict witnessBall
  have hInt : Integrable (fun x ↦ ‖w4Grad x‖ ^ 4) μB :=
    ((w4Grad_contDiff.continuous.norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact witnessTestFunction.hasCompactSupport
        fun y hx ↦ w4Flux_supp_sub (Function.mem_support.mpr fun h0 ↦ by
          rcases mul_eq_zero.mp (by simpa [w4Flux, norm_smul] using congrArg norm h0 :
              ‖w4Grad y‖ ^ 2 * ‖w4Grad y‖ = 0) with h2 | h1
          · exact Function.mem_support.mp hx (by simp [sq_eq_zero_iff.mp h2])
          · exact Function.mem_support.mp hx (by simp [h1])))).restrict
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity) fun hzero ↦ ?_
  have hg0 : ∀ᵐ x ∂μB, w4Grad x = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hInt).mp hzero.symm).mono fun _ hx ↦ norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  have hopen : IsOpen {x ∈ (witnessBall : Set R2) | w4Grad x ≠ 0} :=
    witnessBall.isOpen.inter (isOpen_ne.preimage w4Grad_contDiff.continuous)
  have hfd0 : ∀ x : R2, fderiv ℝ (witnessTestFunction : R2 → ℝ) x = 0 := fun x ↦ by
    by_cases hxB : x ∈ (witnessBall : Set R2)
    · have hgx : w4Grad x = 0 := by_contra fun hx ↦
        (show 0 < μB {y ∈ (witnessBall : Set R2) | w4Grad y ≠ 0} by
          rw [Measure.restrict_apply hopen.measurableSet,
            Set.inter_eq_left.mpr (Set.sep_subset _ _)]
          exact hopen.measure_pos volume ⟨x, hxB, hx⟩).ne'
          (measure_mono_null (fun _ ⟨_, hy⟩ ↦ hy) (ae_iff.mp hg0))
      exact (InnerProductSpace.toDual ℝ R2).symm.injective
        (by simpa [w4Grad, _root_.gradient] using hgx)
    · have h0 : ∀ᶠ y in 𝓝 x, (witnessTestFunction : R2 → ℝ) y = 0 :=
        Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds
          fun ht ↦ hxB (witnessTestFunction.tsupport_subset ht))
          fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact (Filter.EventuallyEq.fderiv_eq h0).trans (fderiv_const_apply 0)
  have heq := is_const_of_fderiv_eq_zero (witnessTestFunction.contDiff.differentiable (by simp))
    hfd0 0 (!₂[1, 0])
  have hv0 : (witnessTestFunction : R2 → ℝ) 0 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hv1 : (witnessTestFunction : R2 → ℝ) (!₂[1, 0]) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun ht ↦ ?_
    have hmem : (!₂[(1 : ℝ), 0] : R2) ∈ Metric.ball 0 1 := witnessTestFunction.tsupport_subset ht
    have hnorm1 : ‖(!₂[(1 : ℝ), 0] : R2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [mem_ball_zero_iff, hnorm1] at hmem; exact (lt_irrefl (1 : ℝ) hmem).elim
  rw [hv0, hv1] at heq; exact one_ne_zero heq

private lemma witness_aux {p : R2 → ℝ} [hF1 : Fact (MemP1 p)] [Fact (MemP1 (conjExponent p))]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p) (hp4 : ∀ x, p x = 4)
    (hΩ : volume (witnessBall : Set R2) < ⊤) :
    ∃ (f : VarLpVec (conjExponent p) (witnessBall : Set R2) ℝ) (uStar : W1px0 p witnessBall hΩ)
      (νStar : VarLpVec p (witnessBall : Set R2) R2)
      (ηStar : VarLpVec (conjExponent p) (witnessBall : Set R2) R2),
      f ≠ 0 ∧ uStar ≠ 0 ∧ νStar ≠ 0 ∧ ηStar ≠ 0 ∧
      IsSaddlePoint p witnessBall hΩ f 1 uStar νStar ηStar ∧
      IsVariationalDecompSeq p witnessBall hΩ f 1 (fun _ ↦ uStar) (fun _ ↦ νStar)
        (fun _ ↦ ηStar) ∧
      MemLp (ηStar : R2 → R2) 2 (volume.restrict witnessBall) ∧
      Tendsto (fun _ : ℕ ↦ W1px0.toH10L hp2 uStar) atTop (𝓝 (W1px0.toH10L hp2 uStar)) := by
  let μB := volume.restrict (witnessBall : Set R2)
  have hdiv_top : MemLp w4Div ⊤ μB :=
    w4Div_continuous.memLp_top_of_hasCompactSupport w4Div_hasCompactSupport _
  let f := VarLpVec.ofMemLpTop hp.conjExponent.memP1.memP0 hΩ w4Div hdiv_top
  let uStar := W1px0.ofTestFunctionₗ p witnessBall hΩ witnessTestFunction
  let νStar := VarLpVec.mk (W1px0.gradient uStar) (W1px0.memVarLpVec_gradient uStar)
  let ηStar := VarLpVec.mk (fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x))
    (memVarLpVec_conjExponent_pLaplaceVec hp (W1px0.memVarLpVec_gradient uStar))
  have hgrad_ae : W1px0.gradient uStar =ᵐ[μB] w4Grad :=
    W1px0.gradient_ofTestFunctionₗ_ae (p := p) (hΩ := hΩ) witnessTestFunction
  have hweak : ∀ v : W1px0 p witnessBall hΩ,
      ∫ x in witnessBall, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient v x⟫_ℝ = ∫ x in witnessBall, f x * W1px0.value v x := fun v ↦ by
    have h1 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient v x⟫_ℝ) =ᵐ[μB] fun x ↦ ⟪w4Flux x, W1px0.gradient v x⟫_ℝ :=
      hgrad_ae.mono fun x hx ↦ by
        dsimp at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_def, w4Flux,
          show p x - 2 = 2 by rw [hp4 x]; norm_num, Real.rpow_two]
    have h2 : (fun x ↦ f x * W1px0.value v x) =ᵐ[μB] fun x ↦ w4Div x * W1px0.value v x :=
      (VarLpVec.coeFn_ofMemLpTop hp.conjExponent.memP1.memP0 hΩ w4Div hdiv_top).mono fun _ hx ↦ by
        dsimp at hx ⊢; rw [hx]
    rw [integral_congr_ae h1, integral_congr_ae h2, w4_ibp_pair hF1 hp2 v]
  have hsaddle : IsSaddlePoint p witnessBall hΩ f 1 uStar νStar ηStar :=
    isSaddlePoint_backward hp zero_le_one ((isPrimalMin_iff_weakEq hp).mpr hweak)
      (VarLpVec.coeFn_mk _ _).symm (VarLpVec.coeFn_mk _ _)
  have hseq : IsVariationalDecompSeq p witnessBall hΩ f 1 (fun _ ↦ uStar) (fun _ ↦ νStar)
      (fun _ ↦ ηStar) := fun _ _ ↦ ⟨fun v ↦ by
    have hae2 : (fun x ↦ ⟪ηStar x + (1 : ℝ) • (W1px0.gradient uStar x - νStar x),
        W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ) =ᵐ[μB]
        fun x ↦ ⟪ηStar x, W1px0.gradient (v - uStar) x⟫_ℝ := by
      filter_upwards [VarLpVec.coeFn_mk (W1px0.gradient uStar)
        (W1px0.memVarLpVec_gradient uStar), w1px0_gradient_sub_ae' v uStar] with x hν hg
      change νStar x = _ at hν; change W1px0.gradient (v - uStar) x = _ at hg
      rw [hν, sub_self, smul_zero, add_zero, hg]
    rw [integral_congr_ae (show (fun x ↦ f x * (W1px0.value uStar x - W1px0.value v x)) =ᵐ[μB]
          fun x ↦ -(f x * W1px0.value (v - uStar) x) from
        (w1px0_value_sub_ae' v uStar).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]; ring),
      integral_neg, integral_congr_ae hae2, hsaddle.primal_weak_eq hp zero_le_one (v - uStar),
      neg_add_cancel],
    fun ν' ↦ by
      have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (νStar x) - ηStar x +
          (1 : ℝ) • (νStar x - W1px0.gradient uStar x), ν' x - νStar x⟫_ℝ) =ᵐ[μB] 0 := by
        filter_upwards [hsaddle.eta_ae_eq_pLaplaceVec_nu hp zero_le_one,
          hsaddle.nu_ae_eq_gradient hp zero_le_one] with x hη hν
        change ηStar x = _ at hη; change W1px0.gradient uStar x = _ at hν
        dsimp; rw [hη, hν, sub_self, sub_self, smul_zero, add_zero, inner_zero_left]
      rw [integral_congr_ae hae0]; simp,
    by
      filter_upwards [hsaddle.nu_ae_eq_gradient hp zero_le_one] with x hν
      change W1px0.gradient uStar x = _ at hν; rw [hν, sub_self, smul_zero, add_zero]⟩
  have hηStar_mem2 : MemLp (ηStar : R2 → R2) 2 μB :=
    ((w4Flux_contDiff.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact witnessTestFunction.hasCompactSupport
        w4Flux_supp_sub) : MemLp w4Flux 2 volume).restrict _).ae_eq (by
      filter_upwards [VarLpVec.coeFn_mk (fun x ↦ TauCeti.PDE.pLaplaceVec (p x)
        (W1px0.gradient uStar x)) (memVarLpVec_conjExponent_pLaplaceVec hp
        (W1px0.memVarLpVec_gradient uStar)), hgrad_ae] with x h1 h2
      change ηStar x = _ at h1; change W1px0.gradient uStar x = _ at h2
      rw [h1, h2, TauCeti.PDE.pLaplaceVec_def, w4Flux, show p x - 2 = 2 by rw [hp4 x]; norm_num,
        Real.rpow_two])
  have hconv := glowinski_convergence hp hp2 (Subset.rfl :
    (witnessBall : Set R2) ⊆ Metric.ball 0 1) zero_lt_one hsaddle hseq hηStar_mem2 hηStar_mem2
  have hint_pos : 0 < ∫ x in witnessBall, f x * W1px0.value uStar x := by
    rw [← hweak uStar, integral_congr_ae (show (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x)
        (W1px0.gradient uStar x), W1px0.gradient uStar x⟫_ℝ) =ᵐ[μB] fun x ↦ ‖w4Grad x‖ ^ 4 from
      hgrad_ae.mono fun x hx ↦ by
        dsimp at hx ⊢; rw [hx, TauCeti.PDE.inner_pLaplaceVec_self (hp.one_lt x),
          show p x = ((4 : ℕ) : ℝ) by rw [hp4 x]; norm_num, Real.rpow_natCast])]
    exact w4Grad_pos_integral
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    rw [integral_congr_ae (show (fun x ↦ f x * W1px0.value uStar x) =ᵐ[μB] 0 from
      (hf0 ▸ VarLpVec.coeFn_zero (q := conjExponent p) (Ω := (witnessBall : Set R2))
        (F := ℝ)).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul])] at hint_pos
    simp at hint_pos
  have hu_ne : uStar ≠ 0 := fun hu0 ↦ by
    rw [integral_congr_ae (show (fun x ↦ f x * W1px0.value uStar x) =ᵐ[μB] 0 from
      (hu0 ▸ w1px0_value_zero_ae (p := p) (Ω := witnessBall) (hΩ := hΩ)).mono fun _ hx ↦ by
        dsimp at hx ⊢; rw [hx, mul_zero])] at hint_pos
    simp at hint_pos
  have hν_ne : νStar ≠ 0 := fun hν0 ↦ by
    have hgrad0 : W1px0.gradient uStar =ᵐ[μB] 0 := by
      filter_upwards [VarLpVec.coeFn_mk (W1px0.gradient uStar)
        (W1px0.memVarLpVec_gradient uStar), hν0 ▸ VarLpVec.coeFn_zero (q := p)
        (Ω := (witnessBall : Set R2)) (F := R2)] with x h1 h2; rw [← h1, h2]
    rw [← hweak uStar, integral_congr_ae (show (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x)
        (W1px0.gradient uStar x), W1px0.gradient uStar x⟫_ℝ) =ᵐ[μB] 0 from
      hgrad0.mono fun _ hx ↦ by
        dsimp at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left])] at hint_pos
    simp at hint_pos
  have hη_ne : ηStar ≠ 0 := fun hη0 ↦ by
    have hae : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient uStar x⟫_ℝ) =ᵐ[μB] 0 := by
      filter_upwards [VarLpVec.coeFn_mk (fun x ↦ TauCeti.PDE.pLaplaceVec (p x)
        (W1px0.gradient uStar x)) (memVarLpVec_conjExponent_pLaplaceVec hp
        (W1px0.memVarLpVec_gradient uStar)), hη0 ▸ VarLpVec.coeFn_zero (q := conjExponent p)
        (Ω := (witnessBall : Set R2)) (F := R2)] with x h1 h2
      have hx0 : TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x) = 0 := by
        rw [← h1, h2]; rfl
      dsimp; rw [hx0, inner_zero_left]
    rw [← hweak uStar, integral_congr_ae hae] at hint_pos; simp at hint_pos
  exact ⟨f, uStar, νStar, ηStar, hf_ne, hu_ne, hν_ne, hη_ne, hsaddle, hseq, hηStar_mem2, hconv.1⟩

/-- **Non-vacuity witness for `glowinski_convergence`**: on `witnessBall` with `p ≡ 4`, nonzero
`(f, uStar, νStar, ηStar)` (`ηStar ∈ L²`) form a stationary `IsVariationalDecompSeq` /
`IsSaddlePoint` satisfying the convergence conclusions at `r = 1`. -/
theorem witness_glowinski_convergence :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (4 : ℝ)
    ∃ (hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 p)) (_ : Fact (MemP1 (conjExponent p)))
      (_ : MemP p) (hp2 : 2 ≤ expInfUniv p)
      (f : VarLpVec (conjExponent p) (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) ℝ)
      (uStar : W1px0 p witnessBall hΩ)
      (νStar : VarLpVec p (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2)))
      (ηStar : VarLpVec (conjExponent p) (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2))),
      f ≠ 0 ∧ uStar ≠ 0 ∧ νStar ≠ 0 ∧ ηStar ≠ 0 ∧
      IsSaddlePoint p witnessBall hΩ f 1 uStar νStar ηStar ∧
      IsVariationalDecompSeq p witnessBall hΩ f 1 (fun _ ↦ uStar) (fun _ ↦ νStar)
        (fun _ ↦ ηStar) ∧
      MemLp (ηStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict witnessBall) ∧
      Tendsto (fun _ : ℕ ↦ W1px0.toH10L hp2 uStar) atTop (𝓝 (W1px0.toH10L hp2 uStar)) := by
  let p : R2 → ℝ := fun _ ↦ (4 : ℝ)
  have hp : MemP p := memP_const_of_one_lt 4 (by norm_num)
  have hF1 : Fact (MemP1 p) := ⟨hp.memP1⟩
  have hF2 : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  exact ⟨witnessBall_lt_top, hF1, hF2, hp, by simp; norm_num,
    witness_aux hp (by simp [p]; norm_num) (fun _ ↦ rfl) witnessBall_lt_top⟩

private lemma erratum_aux {p : R2 → ℝ} [Fact (MemP1 p)] [Fact (MemP1 (conjExponent p))]
    (hp : MemP p) (hp2 : 2 ≤ expInfUniv p) (hΩ : volume (witnessBall : Set R2) < ⊤) :
    ∃ (u : ℕ → W1px0 p witnessBall hΩ) (ν : ℕ → VarLpVec p (witnessBall : Set R2) R2)
      (η : ℕ → VarLpVec (conjExponent p) (witnessBall : Set R2) R2),
      IsSaddlePoint p witnessBall hΩ 0 0 (0 : W1px0 p witnessBall hΩ) 0 0 ∧
      IsVariationalDecompSeq p witnessBall hΩ 0 0 u ν η ∧
      MemLp ((η 1 : R2 → R2)) 2 (volume.restrict witnessBall) ∧
      MemLp ((0 : VarLpVec (conjExponent p) (witnessBall : Set R2) R2) : R2 → R2) 2
        (volume.restrict witnessBall) ∧
      ¬ Tendsto (fun k ↦ W1px0.toH10L hp2 (u k)) atTop
        (𝓝 (W1px0.toH10L hp2 (0 : W1px0 p witnessBall hΩ))) := by
  let μB := volume.restrict (witnessBall : Set R2)
  have hmin0 : IsPrimalMin p witnessBall hΩ 0 (0 : W1px0 p witnessBall hΩ) :=
    (isPrimalMin_iff_weakEq hp).mpr fun v ↦ by
      rw [integral_congr_ae (show (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x)
            (W1px0.gradient (0 : W1px0 p witnessBall hΩ) x), W1px0.gradient v x⟫_ℝ) =ᵐ[μB] 0 from
          (w1px0_gradient_zero_ae (p := p) (Ω := witnessBall) (hΩ := hΩ)).mono fun _ hx ↦ by
            dsimp at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left]),
        integral_congr_ae (show (fun x ↦ (0 : VarLpVec (conjExponent p)
            (witnessBall : Set R2) ℝ) x * W1px0.value v x) =ᵐ[μB] 0 from
          VarLpVec.coeFn_zero.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul])]
  have hsaddle : IsSaddlePoint p witnessBall hΩ 0 0 (0 : W1px0 p witnessBall hΩ) 0 0 :=
    isSaddlePoint_backward hp le_rfl hmin0 (by
      filter_upwards [w1px0_gradient_zero_ae (p := p) (Ω := witnessBall) (hΩ := hΩ),
        VarLpVec.coeFn_zero (q := p) (Ω := (witnessBall : Set R2)) (F := R2)] with x h1 h2
      have h1' : W1px0.gradient (0 : W1px0 p witnessBall hΩ) x = 0 := h1
      have h2' : (0 : VarLpVec p (witnessBall : Set R2) R2) x = 0 := h2; rw [h1', h2']) (by
      filter_upwards [w1px0_gradient_zero_ae (p := p) (Ω := witnessBall) (hΩ := hΩ),
        VarLpVec.coeFn_zero (q := conjExponent p) (Ω := (witnessBall : Set R2)) (F := R2)] with
        x h1 h2
      have h1' : W1px0.gradient (0 : W1px0 p witnessBall hΩ) x = 0 := h1
      have h2' : (0 : VarLpVec (conjExponent p) (witnessBall : Set R2) R2) x = 0 := h2
      rw [h2', h1', TauCeti.PDE.pLaplaceVec_zero])
  let u₀ : W1px0 p witnessBall hΩ := W1px0.ofTestFunctionₗ p witnessBall hΩ witnessTestFunction
  let u : ℕ → W1px0 p witnessBall hΩ := fun k ↦ (k : ℝ) • u₀
  let ν₀ : ℕ → VarLpVec p (witnessBall : Set R2) R2 := fun _ ↦ 0
  let η₀ : ℕ → VarLpVec (conjExponent p) (witnessBall : Set R2) R2 := fun _ ↦ 0
  have hseq : IsVariationalDecompSeq p witnessBall hΩ 0 0 u ν₀ η₀ := fun n _ ↦ ⟨fun v ↦ by
    rw [integral_congr_ae (show (fun x ↦ (0 : VarLpVec (conjExponent p)
          (witnessBall : Set R2) ℝ) x * (W1px0.value (u n) x - W1px0.value v x)) =ᵐ[μB] 0 from
        VarLpVec.coeFn_zero.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul]),
      integral_congr_ae (show (fun x ↦ ⟪η₀ n x + (0 : ℝ) • (W1px0.gradient (u n) x -
          ν₀ (n - 1) x), W1px0.gradient v x - W1px0.gradient (u n) x⟫_ℝ) =ᵐ[μB] 0 from
        (VarLpVec.coeFn_zero (q := conjExponent p) (Ω := (witnessBall : Set R2)) (F := R2)).mono
          fun _ hx ↦ by
            have hx' : η₀ n _ = 0 := hx; dsimp; rw [hx', zero_smul, add_zero, inner_zero_left])]
    simp, fun ν' ↦ by
      have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν₀ n x) - η₀ n x +
          (0 : ℝ) • (ν₀ n x - W1px0.gradient (u n) x), ν' x - ν₀ n x⟫_ℝ) =ᵐ[μB] 0 := by
        filter_upwards [VarLpVec.coeFn_zero (q := p) (Ω := (witnessBall : Set R2)) (F := R2),
          VarLpVec.coeFn_zero (q := conjExponent p) (Ω := (witnessBall : Set R2)) (F := R2)] with
          x h1 h2
        have h1' : ν₀ n x = 0 := h1; have h2' : η₀ n x = 0 := h2
        dsimp; rw [h1', h2', TauCeti.PDE.pLaplaceVec_zero, sub_self, zero_smul, add_zero,
          inner_zero_left]
      rw [integral_congr_ae hae0]; simp,
    by
      filter_upwards [VarLpVec.coeFn_zero (q := conjExponent p) (Ω := (witnessBall : Set R2))
        (F := R2)] with x hx
      have hx' : (0 : VarLpVec (conjExponent p) (witnessBall : Set R2) R2) x = 0 := hx
      dsimp [η₀]; rw [hx', zero_smul, add_zero]⟩
  have hη0_mem2 : MemLp ((0 : VarLpVec (conjExponent p) (witnessBall : Set R2) R2) : R2 → R2)
      2 μB := (MemLp.zero (α := R2) (p := 2) (μ := μB) : MemLp (0 : R2 → R2) 2 _).ae_eq
      VarLpVec.coeFn_zero.symm
  refine ⟨u, ν₀, η₀, hsaddle, hseq, hη0_mem2, hη0_mem2, fun htend ↦ ?_⟩
  let gradH : TauCeti.W1p0 volume witnessBall 2 →L[ℝ] Lp R2 2 μB :=
    (TauCeti.W1p.gradientL (mu := volume) (Omega := witnessBall) (p := 2)).comp
      (TauCeti.w1p0Submodule volume witnessBall 2).subtypeL
  have hgradH (w : TauCeti.W1p0 volume witnessBall 2) :
      gradH w = TauCeti.W1p.gradient (w : TauCeti.W1p volume witnessBall 2) :=
    TauCeti.W1p.gradientL_apply _
  let g₀ : Lp R2 2 μB := gradH (W1px0.toH10L hp2 u₀)
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    have hg0 : (TauCeti.W1p.gradient ((W1px0.toH10L hp2 u₀ : TauCeti.W1p0 volume witnessBall 2) :
        TauCeti.W1p volume witnessBall 2) : R2 → R2) =ᵐ[μB] 0 := by
      rw [← hgradH]; change (g₀ : _ → _) =ᵐ[μB] 0; rw [h0]; exact Lp.coeFn_zero _ _ _
    exact w4Grad_pos_integral.ne' (integral_eq_zero_of_ae
      (((W1px0.gradient_ofTestFunctionₗ_ae (p := p) (hΩ := hΩ) witnessTestFunction).symm.trans
        ((W1px0.gradient_toH10L_ae hp2 u₀).symm.trans hg0)).mono fun _ hx ↦ by
          dsimp [w4Grad]; rw [hx]; simp))
  have h0_grad : gradH (W1px0.toH10L hp2 (0 : W1px0 p witnessBall hΩ)) = 0 := by
    rw [hgradH]; exact Lp.ext ((W1px0.gradient_toH10L_ae hp2 0).trans
      ((w1px0_gradient_zero_ae (p := p) (Ω := witnessBall) (hΩ := hΩ)).trans
        (Lp.coeFn_zero _ _ _).symm))
  have hgk : ∀ k : ℕ, gradH (W1px0.toH10L hp2 (u k)) = (k : ℝ) • g₀ := fun k ↦ by
    rw [hgradH]; apply Lp.ext
    have hgrad_u : W1px0.gradient (u k) =ᵐ[μB] (k : ℝ) • W1px0.gradient u₀ := by
      change (TauCeti.W1p.gradient ((k : ℝ) • u₀.1.1) : _ → _) =ᵐ[μB] _
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
      exact Lp.coeFn_smul _ _
    exact (W1px0.gradient_toH10L_ae hp2 (u k)).trans (hgrad_u.trans
      (((W1px0.gradient_toH10L_ae hp2 u₀).symm.trans (by rw [← hgradH])).const_smul (k : ℝ) |>.trans
        (Lp.coeFn_smul (k : ℝ) g₀).symm))
  have htend_g : Tendsto (fun k : ℕ ↦ ‖(k : ℝ) • g₀‖) atTop (𝓝 0) := by
    have hg := (continuous_norm.tendsto 0).comp (h0_grad ▸ (gradH.continuous.tendsto _).comp htend)
    simpa [Function.comp_def, hgk, norm_zero] using hg
  have hpos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_g.eventually (Iio_mem_nhds hpos))
  have hlt := hK (max K 1) (le_max_left K 1)
  have hge : ‖g₀‖ ≤ ‖((max K 1 : ℕ) : ℝ) • g₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_left hpos.le (by exact_mod_cast le_max_right K 1)
  linarith

/-- **Counterexample for `r = 0`**: omitting `r > 0` makes Glowinski convergence fail: at `r = 0`,
`p ≡ 2`, `f = 0` on `witnessBall`, `(0, 0, 0)` is a saddle point (`0 ∈ L²`), and `u k = k • u₀`
(`u₀ ≠ 0`), `ν k = 0`, `η k = 0` solves `IsVariationalDecompSeq` (`η_1 ∈ L²`) while
`W1px0.toH10L hp2 (u k)` diverges in `H_0^1(Ω)`. -/
theorem erratum_glowinski_r_zero_counterexample :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (2 : ℝ)
    ∃ (hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 p)) (_ : Fact (MemP1 (conjExponent p)))
      (_ : MemP p) (hp2 : 2 ≤ expInfUniv p)
      (u : ℕ → W1px0 p witnessBall hΩ)
      (ν : ℕ → VarLpVec p (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2)))
      (η : ℕ → VarLpVec (conjExponent p) (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2))),
      IsSaddlePoint p witnessBall hΩ 0 0 (0 : W1px0 p witnessBall hΩ) 0 0 ∧
      IsVariationalDecompSeq p witnessBall hΩ 0 0 u ν η ∧
      MemLp ((η 1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) 2
        (volume.restrict witnessBall) ∧
      MemLp ((0 : VarLpVec (conjExponent p) (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict witnessBall) ∧
      ¬ Tendsto (fun k ↦ W1px0.toH10L hp2 (u k)) atTop
        (𝓝 (W1px0.toH10L hp2 (0 : W1px0 p witnessBall hΩ))) := by
  let p : R2 → ℝ := fun _ ↦ (2 : ℝ)
  have hp : MemP p := memP_const_of_one_lt 2 (by norm_num)
  have hF1 : Fact (MemP1 p) := ⟨hp.memP1⟩
  have hF2 : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  exact ⟨witnessBall_lt_top, hF1, hF2, hp, by simp,
    erratum_aux hp (by simp [p]) witnessBall_lt_top⟩

end NonVacuityAndErratum

end Papers.arxiv_2204_08054
