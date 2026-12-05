module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Mikhail A. Karapetyants, "A
   fast continuous time approach with time scaling for nonsmooth convex optimization",
   arXiv:2203.00711, https://arxiv.org/abs/2203.00711. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00711.Prelims

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Existence and Uniqueness of Strong Global Solutions

Formulation of $W^{2,1}_{\mathrm{loc}}([t_0, \infty); H)$ strong global solutions for the
time-scaled inertial Moreau-envelope evolution equation, first-order product-space ODE
reformulations in $(x, z)$ and $(x, y)$ variables, and global Cauchy–Lipschitz well-posedness
in an arbitrary real Hilbert space $H$.

## Main declarations

- **Strong global solution predicate and API**: `Papers.arxiv_2203_00711.IsStrongGlobalSolution`,
  `Papers.arxiv_2203_00711.isStrongGlobalSolution_def`,
  `Papers.arxiv_2203_00711.isStrongGlobalSolution_iff`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.continuousOn_derivWithin`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.continuousOn`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.apply_init`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.derivWithin_init`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.hasDerivWithinAt`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.hasDerivAt`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.deriv_eq_derivWithin`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.intervalIntegrable_deriv_derivWithin`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.derivWithin_eq_add_intervalIntegral`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.absolutelyContinuousOnInterval_derivWithin`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.ae_hasDerivAt_derivWithin`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.ae_eq_zero`,
  `Papers.arxiv_2203_00711.IsStrongGlobalSolution.eq_add_intervalIntegral`.
- **First-order $(x, z)$ reformulation**: `Papers.arxiv_2203_00711.xzField`,
  `Papers.arxiv_2203_00711.xzField_def`, `Papers.arxiv_2203_00711.xzInit`,
  `Papers.arxiv_2203_00711.xzInit_def`,
  `Papers.arxiv_2203_00711.existsUnique_xz_ode`,
  `Papers.arxiv_2203_00711.isStrongGlobalSolution_iff_exists_xz`.
- **First-order $(x, y)$ reformulations ($\beta > 0$ and $\beta \equiv 0$)**:
  `Papers.arxiv_2203_00711.xyPosField`, `Papers.arxiv_2203_00711.xyPosField_def`,
  `Papers.arxiv_2203_00711.xyPosInit`,
  `Papers.arxiv_2203_00711.xyPosInit_def`,
  `Papers.arxiv_2203_00711.isGlobalODESolutionIciOn_xzField_iff_xyPosField`,
  `Papers.arxiv_2203_00711.existsUnique_xyPos_ode`,
  `Papers.arxiv_2203_00711.isStrongGlobalSolution_iff_exists_xyPos`,
  `Papers.arxiv_2203_00711.xyZeroField`,
  `Papers.arxiv_2203_00711.xyZeroField_def`,
  `Papers.arxiv_2203_00711.isGlobalODESolutionIciOn_xzField_iff_xyZeroField`,
  `Papers.arxiv_2203_00711.existsUnique_xyZero_ode`,
  `Papers.arxiv_2203_00711.isStrongGlobalSolution_iff_exists_xyZero`.
- **Global existence and uniqueness**:
`Papers.arxiv_2203_00711.existsUnique_strongSolution_of_ac`,
  `Papers.arxiv_2203_00711.existsUnique_strongSolution_of_beta_eq_zero`,
  `Papers.arxiv_2203_00711.existsUnique_strongSolution_of_contDiffOn`,
  `Papers.arxiv_2203_00711.existsUnique_strongSolution_of_monotoneOn`.

## Source correspondence

Anchored to `timescalingnonsmooth20220227.tex`
(`arXiv:2203.00711v1`):
- Section 1: `IsStrongGlobalSolution`.
- Section 1.4 (`lines 209–258`): `xzField`, `xzInit`, `existsUnique_xz_ode`,
  `isStrongGlobalSolution_iff_exists_xz`, `xyPosField`, `xyPosInit`,
  `isStrongGlobalSolution_iff_exists_xyPos`, `xyZeroField`,
  `isStrongGlobalSolution_iff_exists_xyZero`, and the global well-posedness theorems
  `existsUnique_strongSolution_of_ac`, `existsUnique_strongSolution_of_beta_eq_zero`,
  `existsUnique_strongSolution_of_contDiffOn`, `existsUnique_strongSolution_of_monotoneOn`.

## Formalization Notes

In `arXiv:2203.00711v1`, Section 1 (line 87) states only differentiability of $\beta, b, \lambda$,
and the existence-uniqueness theorem in Section 1.4 (lines 255–257) states $\beta \in C^2$ and
$\lambda(t) \ge \lambda_0 > 0$ without explicitly stating $b \in C^1$ (used by the $\dot b(t)$ term
in the $(x, y)$ system for $\beta > 0$, lines 236–242) or local absolute continuity of $\lambda$
(needed when $\beta > 0$ so that $t \mapsto \nabla \Phi_{\lambda(t)}(x(t))$ and hence $\dot x$
belong to $W^{1,1}_{\mathrm{loc}}([t_0, \infty); H)$). Using the $(x, z)$ reformulation gives
global well-posedness under $\beta \in C^1$, $b \in C^0$, $0 < \lambda$, and either $\beta \equiv 0$
or local absolute continuity of $\lambda$ (covering $\lambda \in C^1$ and differentiable monotone
$\lambda$), while the $\beta \equiv 0$ case needs only continuity and positivity of $\lambda$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2203_00711

/-! ### 1. Strong Global Solutions -/

section StrongGlobalSolution

/-- A curve $x : \mathbb{R} \to H$ is a $W^{2,1}_{\mathrm{loc}}([t_0, \infty); H)$ strong global
solution of the time-scaled Moreau-envelope dynamical system with viscous parameter $\alpha$,
Hessian damping $\beta$, time scaling $b$, Moreau parameter $\lambda$, and Cauchy data
$(x_0, u_0)$ at $t_0$ if its within-$[t_0, \infty)$ derivative $v$ is continuous on $[t_0, \infty)$
and locally absolutely continuous with Bochner-integrable derivative, $x(t_0) = x_0$,
$v(t_0) = u_0$, and the second-order differential equation holds almost everywhere on
$[t_0, \infty)$. -/
def IsStrongGlobalSolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ u₀ : H) (x : ℝ → H) : Prop :=
  let v : ℝ → H := derivWithin x (Set.Ici t₀)
  ContinuousOn v (Set.Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = u₀ ∧
    (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t) (Set.Ici t₀) t) ∧
    (∀ a b', t₀ ≤ a → a ≤ b' →
      IntervalIntegrable (deriv v) volume a b' ∧
      ∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, deriv v s) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      DifferentiableAt ℝ v t ∧
      (β t = 0 ∨ DifferentiableAt ℝ (fun s ↦ gradMoreau Φ (lam s) (x s)) t) ∧
      deriv v t + (α / t) • v t +
        β t • deriv (fun s ↦ gradMoreau Φ (lam s) (x s)) t +
        b t • gradMoreau Φ (lam t) (x t) = 0

/-- Definitional unfolding of `Papers.arxiv_2203_00711.IsStrongGlobalSolution`. -/
theorem isStrongGlobalSolution_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ u₀ : H) (x : ℝ → H) :
    IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x =
      (let v : ℝ → H := derivWithin x (Set.Ici t₀)
      ContinuousOn v (Set.Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = u₀ ∧
        (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t) (Set.Ici t₀) t) ∧
        (∀ a b', t₀ ≤ a → a ≤ b' →
          IntervalIntegrable (deriv v) volume a b' ∧
          ∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, deriv v s) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
          DifferentiableAt ℝ v t ∧
          (β t = 0 ∨ DifferentiableAt ℝ (fun s ↦ gradMoreau Φ (lam s) (x s)) t) ∧
          deriv v t + (α / t) • v t +
            β t • deriv (fun s ↦ gradMoreau Φ (lam s) (x s)) t +
            b t • gradMoreau Φ (lam t) (x t) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_00711.IsStrongGlobalSolution`. -/
@[grind =]
theorem isStrongGlobalSolution_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : H → EReal} {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    {x₀ u₀ : H} {x : ℝ → H} :
    IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ↔
      (let v : ℝ → H := derivWithin x (Set.Ici t₀)
      ContinuousOn v (Set.Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = u₀ ∧
        (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t) (Set.Ici t₀) t) ∧
        (∀ a b', t₀ ≤ a → a ≤ b' →
          IntervalIntegrable (deriv v) volume a b' ∧
          ∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, deriv v s) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
          DifferentiableAt ℝ v t ∧
          (β t = 0 ∨ DifferentiableAt ℝ (fun s ↦ gradMoreau Φ (lam s) (x s)) t) ∧
          deriv v t + (α / t) • v t +
            β t • deriv (fun s ↦ gradMoreau Φ (lam s) (x s)) t +
            b t • gradMoreau Φ (lam t) (x t) = 0) :=
  Iff.rfl

section StrongSolutionAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal} {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}

/-- The velocity `derivWithin x (Set.Ici t₀)` of a strong global solution is continuous on
`[t₀, ∞)`. -/
theorem IsStrongGlobalSolution.continuousOn_derivWithin
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ContinuousOn (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) :=
  (isStrongGlobalSolution_iff.mp hx).1

/-- A strong global solution is continuous on `[t₀, ∞)`. -/
theorem IsStrongGlobalSolution.continuousOn
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ContinuousOn x (Set.Ici t₀) :=
  fun t ht ↦ ((isStrongGlobalSolution_iff.mp hx).2.2.2.1 t ht).continuousWithinAt

/-- A strong global solution satisfies the initial position condition `x t₀ = x₀`. -/
theorem IsStrongGlobalSolution.apply_init
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    x t₀ = x₀ :=
  (isStrongGlobalSolution_iff.mp hx).2.1

/-- A strong global solution satisfies the initial velocity condition
`derivWithin x (Set.Ici t₀) t₀ = u₀`. -/
theorem IsStrongGlobalSolution.derivWithin_init
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    derivWithin x (Set.Ici t₀) t₀ = u₀ :=
  (isStrongGlobalSolution_iff.mp hx).2.2.1

/-- At every `t ∈ Set.Ici t₀`, a strong global solution has within-`[t₀, ∞)` derivative
`derivWithin x (Set.Ici t₀) t`. -/
theorem IsStrongGlobalSolution.hasDerivWithinAt
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt x (derivWithin x (Set.Ici t₀) t) (Set.Ici t₀) t :=
  (isStrongGlobalSolution_iff.mp hx).2.2.2.1 t ht

/-- At every interior time `t₀ < t`, a strong global solution has two-sided derivative
`derivWithin x (Set.Ici t₀) t`. -/
theorem IsStrongGlobalSolution.hasDerivAt
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (derivWithin x (Set.Ici t₀) t) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At every interior time `t₀ < t`, `deriv x t = derivWithin x (Set.Ici t₀) t`. -/
theorem IsStrongGlobalSolution.deriv_eq_derivWithin
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv x t = derivWithin x (Set.Ici t₀) t :=
  (hx.hasDerivAt ht).deriv

/-- On every compact subinterval `[a, b'] ⊆ [t₀, ∞)`, the derivative of the velocity of a strong
global solution is interval integrable. -/
theorem IsStrongGlobalSolution.intervalIntegrable_deriv_derivWithin
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x)
    {a b' : ℝ} (ha : t₀ ≤ a) (hab' : a ≤ b') :
    IntervalIntegrable (deriv (derivWithin x (Set.Ici t₀))) volume a b' :=
  ((isStrongGlobalSolution_iff.mp hx).2.2.2.2.1 a b' ha hab').1

/-- On every compact subinterval `[a, b'] ⊆ [t₀, ∞)`, the velocity of a strong global solution is
recovered by integrating its derivative. -/
theorem IsStrongGlobalSolution.derivWithin_eq_add_intervalIntegral
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x)
    {a b' : ℝ} (ha : t₀ ≤ a) (hab' : a ≤ b') {t : ℝ} (ht : t ∈ Set.Icc a b') :
    derivWithin x (Set.Ici t₀) t =
      derivWithin x (Set.Ici t₀) a + ∫ s in a..t, deriv (derivWithin x (Set.Ici t₀)) s :=
  ((isStrongGlobalSolution_iff.mp hx).2.2.2.2.1 a b' ha hab').2 t ht

/-- On every compact subinterval `[a, b'] ⊆ [t₀, ∞)`, the velocity of a strong global solution is
absolutely continuous. -/
theorem IsStrongGlobalSolution.absolutelyContinuousOnInterval_derivWithin
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x)
    {a b' : ℝ} (ha : t₀ ≤ a) (hab' : a ≤ b') :
    AbsolutelyContinuousOnInterval (derivWithin x (Set.Ici t₀)) a b' :=
  absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab'
    (hx.intervalIntegrable_deriv_derivWithin ha hab')
    (fun _ ht ↦ hx.derivWithin_eq_add_intervalIntegral ha hab' ht)

/-- Almost everywhere on `[t₀, ∞)`, the velocity `derivWithin x (Set.Ici t₀)` has two-sided
derivative `deriv (derivWithin x (Set.Ici t₀)) t`. -/
theorem IsStrongGlobalSolution.ae_hasDerivAt_derivWithin
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      HasDerivAt (derivWithin x (Set.Ici t₀)) (deriv (derivWithin x (Set.Ici t₀)) t) t :=
  (isStrongGlobalSolution_iff.mp hx).2.2.2.2.2.mono fun _ ht ↦ ht.1.hasDerivAt

/-- Almost everywhere on `[t₀, ∞)`, a strong global solution satisfies the second-order evolution
equation. -/
theorem IsStrongGlobalSolution.ae_eq_zero
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (derivWithin x (Set.Ici t₀)) t + (α / t) • derivWithin x (Set.Ici t₀) t +
        β t • deriv (fun s ↦ gradMoreau Φ (lam s) (x s)) t +
        b t • gradMoreau Φ (lam t) (x t) = 0 :=
  (isStrongGlobalSolution_iff.mp hx).2.2.2.2.2.mono fun _ ht ↦ ht.2.2

/-- On every compact subinterval `[a, b'] ⊆ [t₀, ∞)`, a strong global solution is recovered by
integrating its velocity `derivWithin x (Set.Ici t₀)`. -/
theorem IsStrongGlobalSolution.eq_add_intervalIntegral
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x)
    {a b' : ℝ} (ha : t₀ ≤ a) (hab' : a ≤ b') {t : ℝ} (ht : t ∈ Set.Icc a b') :
    x t = x a + ∫ s in a..t, derivWithin x (Set.Ici t₀) s := by
  have hsub : Set.Icc a b' ⊆ Set.Ici t₀ := fun _ hs ↦ ha.trans hs.1
  have hderiv : ∀ s ∈ Set.Icc a b',
      HasDerivWithinAt x (derivWithin x (Set.Ici t₀) s) (Set.Icc a b') s :=
    fun s hs ↦ (hx.hasDerivWithinAt (hsub hs)).mono hsub
  have hint : IntervalIntegrable (derivWithin x (Set.Ici t₀)) volume a b' :=
    (hx.continuousOn_derivWithin.mono (by rwa [Set.uIcc_of_le hab'])).intervalIntegrable
  exact eq_add_intervalIntegral_of_hasDerivWithinAt_Icc hab' hderiv hint t ht

end StrongSolutionAPI

end StrongGlobalSolution

/-! ### 2. Private Calculus Helpers -/

section PrivateHelpers

private lemma continuousOn_gradMoreau_comp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {S : Set ℝ} {lam : ℝ → ℝ} {x : ℝ → H}
    (hlam_cont : ContinuousOn lam S) (hlam_pos : ∀ t ∈ S, 0 < lam t)
    (hx_cont : ContinuousOn x S) :
    ContinuousOn (fun t ↦ gradMoreau Φ (lam t) (x t)) S :=
  (continuousOn_gradMoreau_prod hΦ hconv hlsc).comp
    (hlam_cont.prodMk hx_cont) fun t ht ↦ ⟨hlam_pos t ht, Set.mem_univ _⟩

private lemma hasDerivWithinAt_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℝ → E} {v : E × E} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt (fun s ↦ (x s, y s)) v S t) :
    HasDerivWithinAt x v.1 S t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℝ → E} {v : E × E} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt (fun s ↦ (x s, y s)) v S t) :
    HasDerivWithinAt y v.2 S t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma existsUnique_moreau_prod_ode
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ : ℝ} {f : ℝ → H × H → H × H}
    {a₁ b₁ c₁ a₂ b₂ c₂ lam : ℝ → ℝ}
    (ha₁ : ContinuousOn a₁ (Set.Ici t₀)) (hb₁ : ContinuousOn b₁ (Set.Ici t₀))
    (hc₁ : ContinuousOn c₁ (Set.Ici t₀)) (ha₂ : ContinuousOn a₂ (Set.Ici t₀))
    (hb₂ : ContinuousOn b₂ (Set.Ici t₀)) (hc₂ : ContinuousOn c₂ (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hf_eq : ∀ t ∈ Set.Ici t₀, ∀ p : H × H, f t p =
      (a₁ t • gradMoreau Φ (lam t) p.1 + b₁ t • p.1 + c₁ t • p.2,
       a₂ t • gradMoreau Φ (lam t) p.1 + b₂ t • p.1 + c₂ t • p.2))
    (init : H × H) :
    ∃ p : ℝ → H × H,
      ODE.IsGlobalODESolutionIciOn t₀ f init p ∧
      ∀ q : ℝ → H × H, ODE.IsGlobalODESolutionIciOn t₀ f init q → Set.EqOn q p (Set.Ici t₀) := by
  have hlam_ne : ∀ t ∈ Set.Ici t₀, lam t ≠ 0 := fun t ht ↦ (hlam_pos t ht).ne'
  let L : ℝ → ℝ := fun t ↦
    (|a₁ t| + |a₂ t|) / lam t + (|b₁ t| + |c₁ t| + |b₂ t| + |c₂ t|)
  have hL_cont : ContinuousOn L (Set.Ici t₀) :=
    ((((continuous_abs.comp_continuousOn ha₁).add
      (continuous_abs.comp_continuousOn ha₂)).div hlam_cont hlam_ne).add
      ((((continuous_abs.comp_continuousOn hb₁).add
        (continuous_abs.comp_continuousOn hc₁)).add
        (continuous_abs.comp_continuousOn hb₂)).add
        (continuous_abs.comp_continuousOn hc₂)))
  have hf_cont : ∀ p : H × H, ContinuousOn (fun t ↦ f t p) (Set.Ici t₀) := by
    intro p
    have hg_cont := continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_cont hlam_pos
      (x := fun _ ↦ p.1) continuousOn_const
    have h1 := ((ha₁.smul hg_cont).add (hb₁.smul (continuousOn_const (c := p.1)))).add
      (hc₁.smul (continuousOn_const (c := p.2)))
    have h2 := ((ha₂.smul hg_cont).add (hb₂.smul (continuousOn_const (c := p.1)))).add
      (hc₂.smul (continuousOn_const (c := p.2)))
    exact (h1.prodMk h2).congr fun t ht ↦ hf_eq t ht p
  have hcomp_bound : ∀ {a b c : ℝ} {dg dx dy r N : ℝ} {vg vx vy : H},
      ‖vg‖ ≤ r * N → ‖vx‖ ≤ N → ‖vy‖ ≤ N →
      0 ≤ dg → 0 ≤ dx → 0 ≤ dy →
      |a| * r ≤ dg → |b| ≤ dx → |c| ≤ dy →
      ‖a • vg + b • vx + c • vy‖ ≤ (dg + dx + dy) * N := by
    intro a b c dg dx dy r N vg vx vy hvg hvx hvy _ _ _ ha hb hc
    have hN : 0 ≤ N := (norm_nonneg vx).trans hvx
    calc ‖a • vg + b • vx + c • vy‖
      _ ≤ ‖a • vg + b • vx‖ + ‖c • vy‖ := norm_add_le _ _
      _ ≤ ‖a • vg‖ + ‖b • vx‖ + ‖c • vy‖ := by gcongr; exact norm_add_le _ _
      _ = |a| * ‖vg‖ + |b| * ‖vx‖ + |c| * ‖vy‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ |a| * (r * N) + |b| * N + |c| * N := by gcongr
      _ = (|a| * r + |b| + |c|) * N := by ring
      _ ≤ (dg + dx + dy) * N := by gcongr
  have hf_lip : ∀ t ∈ Set.Ici t₀, ∀ p q : H × H, ‖f t p - f t q‖ ≤ L t * ‖p - q‖ := by
    intro t ht p q
    have hinv_nn : 0 ≤ (lam t)⁻¹ := inv_nonneg.2 (hlam_pos t ht).le
    have hg_le : ‖gradMoreau Φ (lam t) p.1 - gradMoreau Φ (lam t) q.1‖ ≤
        (lam t)⁻¹ * ‖p - q‖ :=
      (norm_gradMoreau_sub_gradMoreau_le hΦ hconv hlsc (hlam_pos t ht) p.1 q.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hinv_nn)
    rw [hf_eq t ht p, hf_eq t ht q]
    have h1 : ‖(a₁ t • gradMoreau Φ (lam t) p.1 + b₁ t • p.1 + c₁ t • p.2) -
        (a₁ t • gradMoreau Φ (lam t) q.1 + b₁ t • q.1 + c₁ t • q.2)‖ ≤ L t * ‖p - q‖ := by
      have hrew : (a₁ t • gradMoreau Φ (lam t) p.1 + b₁ t • p.1 + c₁ t • p.2) -
          (a₁ t • gradMoreau Φ (lam t) q.1 + b₁ t • q.1 + c₁ t • q.2) =
          a₁ t • (gradMoreau Φ (lam t) p.1 - gradMoreau Φ (lam t) q.1) +
            b₁ t • (p.1 - q.1) + c₁ t • (p.2 - q.2) := by module
      rw [hrew]
      refine (hcomp_bound hg_le (le_max_left _ _) (le_max_right _ _)
        (div_nonneg (add_nonneg (abs_nonneg (a₁ t)) (abs_nonneg (a₂ t))) (hlam_pos t ht).le)
        (add_nonneg (abs_nonneg (b₁ t)) (abs_nonneg (b₂ t)))
        (add_nonneg (abs_nonneg (c₁ t)) (abs_nonneg (c₂ t))) ?_ ?_ ?_).trans_eq ?_
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hinv_nn
      · linarith [abs_nonneg (b₂ t)]
      · linarith [abs_nonneg (c₂ t)]
      · dsimp only [L]; ring_nf
    have h2 : ‖(a₂ t • gradMoreau Φ (lam t) p.1 + b₂ t • p.1 + c₂ t • p.2) -
        (a₂ t • gradMoreau Φ (lam t) q.1 + b₂ t • q.1 + c₂ t • q.2)‖ ≤ L t * ‖p - q‖ := by
      have hrew : (a₂ t • gradMoreau Φ (lam t) p.1 + b₂ t • p.1 + c₂ t • p.2) -
          (a₂ t • gradMoreau Φ (lam t) q.1 + b₂ t • q.1 + c₂ t • q.2) =
          a₂ t • (gradMoreau Φ (lam t) p.1 - gradMoreau Φ (lam t) q.1) +
            b₂ t • (p.1 - q.1) + c₂ t • (p.2 - q.2) := by module
      rw [hrew]
      refine (hcomp_bound hg_le (le_max_left _ _) (le_max_right _ _)
        (div_nonneg (add_nonneg (abs_nonneg (a₁ t)) (abs_nonneg (a₂ t))) (hlam_pos t ht).le)
        (add_nonneg (abs_nonneg (b₁ t)) (abs_nonneg (b₂ t)))
        (add_nonneg (abs_nonneg (c₁ t)) (abs_nonneg (c₂ t))) ?_ ?_ ?_).trans_eq ?_
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hinv_nn
      · linarith [abs_nonneg (b₁ t)]
      · linarith [abs_nonneg (c₁ t)]
      · dsimp only [L]; ring_nf
    exact max_le h1 h2
  exact ODE.existsUnique_isGlobalODESolutionIciOn hL_cont hf_cont hf_lip init

private lemma hasDerivWithinAt_of_eq_init_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z z' : ℝ → E} {t₀ : ℝ}
    (hz'_cont : ContinuousOn z' (Set.Ici t₀))
    (hz_rep : ∀ t ∈ Set.Ici t₀, z t = z t₀ + ∫ s in t₀..t, z' s)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt z (z' t) (Set.Ici t₀) t := by
  let T : ℝ := t + 1
  have ht_mem : t ∈ Set.Icc t₀ T := ⟨ht, by linarith⟩
  have hfact : Fact (t ∈ Set.Icc t₀ T) := ⟨ht_mem⟩
  have hsub_uIcc : Set.uIcc t₀ t ⊆ Set.Ici t₀ := by
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  have hsub_Icc : Set.Icc t₀ T ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hprim : HasDerivWithinAt (fun τ ↦ z t₀ + ∫ s in t₀..τ, z' s) (z' t) (Set.Icc t₀ T) t := by
    apply HasDerivWithinAt.const_add
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hz'_cont.mono hsub_uIcc).intervalIntegrable
      ((hz'_cont.mono hsub_Icc).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hz'_cont.mono hsub_Icc) t ht_mem)
  have hnhds : Set.Icc t₀ T ∈ 𝓝[Set.Ici t₀] t :=
    mem_of_superset (inter_mem_nhdsWithin (Set.Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact (hprim.congr (fun s hs ↦ hz_rep s hs.1) (hz_rep t ht)).mono_of_mem_nhdsWithin hnhds

private lemma differentiableOn_and_derivWithin_eq_zero_of_eq_zero
    {β : ℝ → ℝ} {t₀ : ℝ} (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0) :
    DifferentiableOn ℝ β (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, derivWithin β (Set.Ici t₀) t = 0) ∧
      ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) := by
  have hderiv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt β 0 (Set.Ici t₀) t := fun t ht ↦
    (hasDerivWithinAt_const t (Set.Ici t₀) (0 : ℝ)).congr hβ_zero (hβ_zero t ht)
  have hdw : ∀ t ∈ Set.Ici t₀, derivWithin β (Set.Ici t₀) t = 0 := fun t ht ↦
    (hderiv t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, hdw,
    continuousOn_const.congr fun t ht ↦ hdw t ht⟩

private lemma ac_of_differentiableOn_continuousOn_derivWithin
    {f : ℝ → ℝ} {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hf_diff : DifferentiableOn ℝ f (Set.Ici t₀))
    (hf'_cont : ContinuousOn (derivWithin f (Set.Ici t₀)) (Set.Ici t₀)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hsub : Set.Icc a b ⊆ Set.Ici t₀ := fun _ ht ↦ ha.trans ht.1
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt f (derivWithin f (Set.Ici t₀) t) (Set.Icc a b) t :=
    fun t ht ↦ (hf_diff t (hsub ht)).hasDerivWithinAt.mono hsub
  have hint : IntervalIntegrable (derivWithin f (Set.Ici t₀)) volume a b :=
    (hf'_cont.mono (by rwa [Set.uIcc_of_le hab])).intervalIntegrable
  exact absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hint
    (eq_add_intervalIntegral_of_hasDerivWithinAt_Icc hab hderiv hint)

private lemma continuousOn_of_locally_ac
    {lam : ℝ → ℝ} {t₀ : ℝ}
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b') :
    ContinuousOn lam (Set.Ici t₀) := by
  intro t ht
  have ht_le : t₀ ≤ t := ht
  have hle : t₀ ≤ t + 1 := by linarith
  have hcont_Icc : ContinuousOn lam (Set.Icc t₀ (t + 1)) := by
    simpa only [Set.uIcc_of_le hle] using (hlam_ac t₀ (t + 1) le_rfl hle).continuousOn
  have hnhds : Set.Icc t₀ (t + 1) ∈ 𝓝[Set.Ici t₀] t :=
    mem_of_superset (inter_mem_nhdsWithin (Set.Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact (hcont_Icc t ⟨ht_le, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma intervalIntegrable_deriv_and_eq_add_intervalIntegral_of_rep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v v' : ℝ → E} {a b' : ℝ} (hab' : a ≤ b')
    (hv' : IntervalIntegrable v' volume a b')
    (hrep : ∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, v' s) :
    IntervalIntegrable (deriv v) volume a b' ∧
      ∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, deriv v s := by
  have hae_d : ∀ᵐ t ∂volume.restrict (Set.Icc a b'), HasDerivAt v (v' t) t :=
    ae_hasDerivAt_of_eq_add_intervalIntegral hab' hv' hrep
  have hae_eq : ∀ᵐ t ∂volume.restrict (Set.Icc a b'), deriv v t = v' t :=
    hae_d.mono fun _ ht ↦ ht.deriv
  have hae_Ioc : ∀ᵐ t ∂volume.restrict (Set.Ioc a b'), deriv v t = v' t :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_eq
  have hint_dv : IntervalIntegrable (deriv v) volume a b' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab']
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab').1 hv').congr_fun_ae
      (hae_Ioc.mono fun _ h ↦ h.symm)
  refine ⟨hint_dv, fun t ht ↦ ?_⟩
  have hae_uIoc : ∀ᵐ s, s ∈ Set.uIoc a t → deriv v s = v' s := by
    have hsub : Set.uIoc a t ⊆ Set.Icc a b' := by
      rw [Set.uIoc_of_le ht.1]
      exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae_eq
    exact hae_eq.mono fun s hs hmem ↦ hs (hsub hmem)
  rw [hrep t ht, intervalIntegral.integral_congr_ae hae_uIoc]

private lemma ae_Ici_of_ae_Icc
    {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc t₀ (t₀ + (n : ℝ))), P t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), P t := by
  have hae_all : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Set.Icc t₀ (t₀ + (n : ℝ)) → P t := by
    rw [MeasureTheory.ae_all_iff]
    intro n
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).1 (h n)
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hae_all] with t ht ht_Ici
  obtain ⟨n, hn⟩ := exists_nat_ge (t - t₀)
  exact ht n ⟨ht_Ici, by linarith⟩

private lemma ae_gt_of_restrict_Ici (t₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), t₀ < t := by
  have hae_ne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici,
    MeasureTheory.ae_restrict_of_ae hae_ne] with t ht hne
  exact lt_of_le_of_ne ht hne.symm

end PrivateHelpers

/-! ### 3. First-Order `(x, z)` Reformulation -/

section XZReformulation

/-- Non-autonomous vector field on $H \times H$ for the $(x, z)$ first-order reformulation of the
time-scaled Moreau-envelope system (valid for all $\beta \in C^1([t_0, \infty))$ without dividing
by $\beta$). -/
noncomputable def xzField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (t : ℝ) (p : H × H) : H × H :=
  (-(β t • gradMoreau Φ (lam t) p.1 + p.2),
   (b t - derivWithin β (Set.Ici t₀) t - α * β t / t) • gradMoreau Φ (lam t) p.1 -
     (α / t) • p.2)

/-- Definitional unfolding of `Papers.arxiv_2203_00711.xzField`. -/
theorem xzField_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (t : ℝ) (p : H × H) :
    xzField Φ α β b lam t₀ t p =
      (-(β t • gradMoreau Φ (lam t) p.1 + p.2),
       (b t - derivWithin β (Set.Ici t₀) t - α * β t / t) • gradMoreau Φ (lam t) p.1 -
         (α / t) • p.2) :=
  rfl

/-- Initial state in $H \times H$ for the $(x, z)$ first-order ODE system. -/
noncomputable def xzInit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (β lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ u₀ : H) : H × H :=
  (x₀, -(u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀))

/-- Definitional unfolding of `Papers.arxiv_2203_00711.xzInit`. -/
theorem xzInit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (β lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ u₀ : H) :
    xzInit Φ β lam t₀ x₀ u₀ = (x₀, -(u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀)) :=
  rfl

/-- Global existence and uniqueness on `[t₀, ∞)` for the `(x, z)` first-order ODE system via
shifted global Cauchy–Lipschitz (`ODE.existsUnique_isGlobalODESolutionIciOn`). -/
theorem existsUnique_xz_ode
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_cont : ContinuousOn β (Set.Ici t₀))
    (hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀))
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) :
    ∃ p : ℝ → H × H,
      ODE.IsGlobalODESolutionIciOn t₀ (xzField Φ α β b lam t₀) (xzInit Φ β lam t₀ x₀ u₀) p ∧
      ∀ q : ℝ → H × H,
        ODE.IsGlobalODESolutionIciOn t₀ (xzField Φ α β b lam t₀) (xzInit Φ β lam t₀ x₀ u₀) q →
        Set.EqOn q p (Set.Ici t₀) := by
  have hne : ∀ t ∈ Set.Ici t₀, t ≠ 0 := fun t ht ↦ (ht₀.trans_le ht).ne'
  have hdiv_t : ContinuousOn (fun t : ℝ ↦ α / t) (Set.Ici t₀) :=
    continuousOn_const.div continuousOn_id hne
  have hcoeff : ContinuousOn (fun t ↦ b t - derivWithin β (Set.Ici t₀) t - α * β t / t)
      (Set.Ici t₀) :=
    (hb_cont.sub hβ'_cont).sub ((continuousOn_const.mul hβ_cont).div continuousOn_id hne)
  exact existsUnique_moreau_prod_ode hΦ hconv hlsc
    hβ_cont.neg (continuousOn_const (c := (0 : ℝ))) (continuousOn_const (c := (-1 : ℝ)))
    hcoeff (continuousOn_const (c := (0 : ℝ))) hdiv_t.neg hlam_cont hlam_pos
    (fun _ _ _ ↦ by rw [xzField_def]; ext <;> simp only [Pi.neg_apply] <;> module)
    (xzInit Φ β lam t₀ x₀ u₀)

/-- Equivalence between strong global solutions of the second-order system and first-order
global ODE solutions in `(x, z)` coordinates, holding both when `β ≡ 0` on `[t₀, ∞)` and when
`lam` is locally absolutely continuous on `[t₀, ∞)`. -/
theorem isStrongGlobalSolution_iff_exists_xz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀))
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : (∀ t ∈ Set.Ici t₀, β t = 0) ∨
      (∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b'))
    (x₀ u₀ : H) (x : ℝ → H) :
    IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ↔
      ∃ z : ℝ → H,
        ODE.IsGlobalODESolutionIciOn t₀ (xzField Φ α β b lam t₀)
          (xzInit Φ β lam t₀ x₀ u₀) (fun t ↦ (x t, z t)) := by
  let g : ℝ → H := fun t ↦ gradMoreau Φ (lam t) (x t)
  constructor
  · intro hx
    let v : ℝ → H := derivWithin x (Set.Ici t₀)
    let z : ℝ → H := fun t ↦ -(v t + β t • g t)
    refine ⟨z, ODE.isGlobalODESolutionIciOn_iff.mpr ?_⟩
    have hx_cont : ContinuousOn x (Set.Ici t₀) := hx.continuousOn
    have hv_cont : ContinuousOn v (Set.Ici t₀) := hx.continuousOn_derivWithin
    have hβ_cont : ContinuousOn β (Set.Ici t₀) := hβ_diff.continuousOn
    have hg_cont : ContinuousOn g (Set.Ici t₀) :=
      continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_cont hlam_pos hx_cont
    have hz_cont : ContinuousOn z (Set.Ici t₀) := (hv_cont.add (hβ_cont.smul hg_cont)).neg
    have hinit : (x t₀, z t₀) = xzInit Φ β lam t₀ x₀ u₀ := by
      dsimp only [z, g, v]
      rw [xzInit_def, hx.apply_init, hx.derivWithin_init]
    have hne : ∀ s ∈ Set.Ici t₀, s ≠ 0 := fun s hs ↦ (ht₀.trans_le hs).ne'
    let z' : ℝ → H := fun s ↦ (α / s) • v s + (b s - derivWithin β (Set.Ici t₀) s) • g s
    have hz'_cont : ContinuousOn z' (Set.Ici t₀) :=
      ((continuousOn_const.div continuousOn_id hne).smul hv_cont).add
        ((hb_cont.sub hβ'_cont).smul hg_cont)
    have hz_rep : ∀ t ∈ Set.Ici t₀, z t = z t₀ + ∫ s in t₀..t, z' s := by
      intro t ht
      have hsub_uIcc : Set.uIcc t₀ t ⊆ Set.Ici t₀ := by
        rw [Set.uIcc_of_le ht]
        exact Set.Icc_subset_Ici_self
      have hv_int : IntervalIntegrable (deriv v) volume t₀ t :=
        hx.intervalIntegrable_deriv_derivWithin le_rfl ht
      have hv_rep : v t = v t₀ + ∫ s in t₀..t, deriv v s :=
        hx.derivWithin_eq_add_intervalIntegral le_rfl ht ⟨ht, le_rfl⟩
      have hae_uIoc : ∀ᵐ s, s ∈ Set.uIoc t₀ t →
          deriv v s + (α / s) • v s + β s • deriv g s + b s • g s = 0 := by
        have hae := (MeasureTheory.ae_restrict_iff' measurableSet_Ici).1 hx.ae_eq_zero
        exact hae.mono fun s hs hmem ↦ hs (Set.uIoc_subset_uIcc.trans hsub_uIcc hmem)
      rcases hlam_ac with hβ_zero | hlam_ac_loc
      · obtain ⟨_, hβ'_zero, _⟩ := differentiableOn_and_derivWithin_eq_zero_of_eq_zero hβ_zero
        have hint_congr : ∫ s in t₀..t, deriv v s = ∫ s in t₀..t, -z' s := by
          refine intervalIntegral.integral_congr_ae (hae_uIoc.mono fun s hs hmem ↦ ?_)
          have hs_mem : s ∈ Set.Ici t₀ := hsub_uIcc (Set.uIoc_subset_uIcc hmem)
          have hode := hs hmem
          rw [hβ_zero s hs_mem, zero_smul, add_zero] at hode
          dsimp only [z']
          rw [hβ'_zero s hs_mem, sub_zero]
          exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hode)
        have hvt : v t - v t₀ = -∫ s in t₀..t, z' s := by
          rw [hv_rep, add_sub_cancel_left, hint_congr, intervalIntegral.integral_neg]
        dsimp only [z]
        rw [hβ_zero t ht, hβ_zero t₀ le_rfl, zero_smul, zero_smul, add_zero, add_zero]
        have hneg : -(v t) - -(v t₀) = ∫ s in t₀..t, z' s := by
          calc -(v t) - -(v t₀) = -(v t - v t₀) := by abel
            _ = ∫ s in t₀..t, z' s := by rw [hvt, neg_neg]
        exact eq_add_of_sub_eq' hneg
      · obtain ⟨_, g', hg'_int, hg_rep, hg_deriv⟩ :=
          gradMoreau_comp_ac_and_ae_hasDerivAt_of_hasDerivWithinAt hΦ hconv hlsc ht
            (hlam_ac_loc t₀ t le_rfl ht) (fun s hs ↦ hlam_pos s hs.1)
            (fun s hs ↦ (hx.hasDerivWithinAt hs.1).mono Set.Icc_subset_Ici_self)
            (hv_cont.mono Set.Icc_subset_Ici_self)
        have hβ_ac : AbsolutelyContinuousOnInterval β t₀ t :=
          ac_of_differentiableOn_continuousOn_derivWithin le_rfl ht hβ_diff hβ'_cont
        obtain ⟨hsmul_int, hsmul_rep⟩ := bochner_smul_integral_eq_sub ht hβ_ac hg'_int hg_rep
        have hβg_rep : β t • g t =
            β t₀ • g t₀ + ∫ s in t₀..t, (deriv β s • g s + β s • g' s) :=
          hsmul_rep t ⟨ht, le_rfl⟩
        have hae_sum : ∀ᵐ s, s ∈ Set.uIoc t₀ t →
            deriv v s + (deriv β s • g s + β s • g' s) = -z' s := by
          have hae_g := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).1 hg_deriv
          filter_upwards [hae_uIoc, hae_g] with s hode hg_d hmem
          have hs_Ioc : s ∈ Set.Ioc t₀ t := by rwa [← Set.uIoc_of_le ht]
          have hs_gt : t₀ < s := hs_Ioc.1
          have hβ_d : deriv β s = derivWithin β (Set.Ici t₀) s :=
            ((hβ_diff s hs_gt.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs_gt)).deriv
          have hg'_eq : g' s = deriv g s := (hg_d (Set.Ioc_subset_Icc_self hs_Ioc)).deriv.symm
          have hode_s := hode hmem
          dsimp only [z']
          rw [hβ_d, hg'_eq]
          have hzero : deriv v s + (derivWithin β (Set.Ici t₀) s • g s + β s • deriv g s) +
              ((α / s) • v s + (b s - derivWithin β (Set.Ici t₀) s) • g s) = 0 := by
            calc deriv v s + (derivWithin β (Set.Ici t₀) s • g s + β s • deriv g s) +
                  ((α / s) • v s + (b s - derivWithin β (Set.Ici t₀) s) • g s)
              _ = deriv v s + (α / s) • v s + β s • deriv g s + b s • g s := by module
              _ = 0 := hode_s
          exact eq_neg_of_add_eq_zero_left hzero
        have hsum_int : ∫ s in t₀..t, (deriv v s + (deriv β s • g s + β s • g' s)) =
            -∫ s in t₀..t, z' s := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr_ae hae_sum
        have hsum_eq : (v t + β t • g t) - (v t₀ + β t₀ • g t₀) = -∫ s in t₀..t, z' s := by
          calc (v t + β t • g t) - (v t₀ + β t₀ • g t₀)
            _ = (v t - v t₀) + (β t • g t - β t₀ • g t₀) := by abel
            _ = (∫ s in t₀..t, deriv v s) +
                  ∫ s in t₀..t, (deriv β s • g s + β s • g' s) := by
                rw [hv_rep, add_sub_cancel_left, hβg_rep, add_sub_cancel_left]
            _ = ∫ s in t₀..t, (deriv v s + (deriv β s • g s + β s • g' s)) :=
                (intervalIntegral.integral_add hv_int hsmul_int).symm
            _ = -∫ s in t₀..t, z' s := hsum_int
        have hz_sub : z t - z t₀ = ∫ s in t₀..t, z' s := by
          dsimp only [z]
          calc -(v t + β t • g t) - -(v t₀ + β t₀ • g t₀)
            _ = -((v t + β t • g t) - (v t₀ + β t₀ • g t₀)) := by abel
            _ = ∫ s in t₀..t, z' s := by rw [hsum_eq, neg_neg]
        exact eq_add_of_sub_eq' hz_sub
    refine ⟨hx_cont.prodMk hz_cont, hinit, fun t ht ↦ ?_⟩
    have hdx : HasDerivWithinAt x (v t) (Set.Ici t₀) t := hx.hasDerivWithinAt ht
    have hdx_eq : v t = (xzField Φ α β b lam t₀ t (x t, z t)).1 := by
      rw [xzField_def]; dsimp only [z, g]; abel
    have hdz : HasDerivWithinAt z (z' t) (Set.Ici t₀) t :=
      hasDerivWithinAt_of_eq_init_add_intervalIntegral hz'_cont hz_rep ht
    have hdz_eq : z' t = (xzField Φ α β b lam t₀ t (x t, z t)).2 := by
      rw [xzField_def]
      dsimp only [z, z', g]
      have hmul : (α / t) * β t = α * β t / t := by ring
      calc (α / t) • v t + (b t - derivWithin β (Set.Ici t₀) t) • gradMoreau Φ (lam t) (x t)
        _ = (b t - derivWithin β (Set.Ici t₀) t - (α / t) * β t) • gradMoreau Φ (lam t) (x t) -
              (α / t) • (-(v t + β t • gradMoreau Φ (lam t) (x t))) := by module
        _ = (b t - derivWithin β (Set.Ici t₀) t - α * β t / t) • gradMoreau Φ (lam t) (x t) -
              (α / t) • (-(v t + β t • gradMoreau Φ (lam t) (x t))) := by rw [hmul]
    rw [hdx_eq] at hdx
    rw [hdz_eq] at hdz
    exact hdx.prodMk hdz
  · rintro ⟨z, hp⟩
    rw [isStrongGlobalSolution_iff]
    let v : ℝ → H := derivWithin x (Set.Ici t₀)
    have hx_cont : ContinuousOn x (Set.Ici t₀) :=
      continuous_fst.comp_continuousOn hp.continuousOn
    have hz_cont : ContinuousOn z (Set.Ici t₀) :=
      continuous_snd.comp_continuousOn hp.continuousOn
    have hβ_cont : ContinuousOn β (Set.Ici t₀) := hβ_diff.continuousOn
    have hg_cont : ContinuousOn g (Set.Ici t₀) :=
      continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_cont hlam_pos hx_cont
    have hdx : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (-(β t • g t + z t)) (Set.Ici t₀) t :=
      fun t ht ↦ by
        have h := hasDerivWithinAt_fst (hp.hasDerivWithinAt ht)
        rwa [xzField_def] at h
    have hv_eq : ∀ t ∈ Set.Ici t₀, v t = -(β t • g t + z t) := fun t ht ↦
      (hdx t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
    have hv_w : ContinuousOn (fun t ↦ -(β t • g t + z t)) (Set.Ici t₀) :=
      ((hβ_cont.smul hg_cont).add hz_cont).neg
    have hv_cont : ContinuousOn v (Set.Ici t₀) :=
      hv_w.congr fun t ht ↦ hv_eq t ht
    have hx_init : x t₀ = x₀ := by
      simpa only [xzInit_def] using congrArg Prod.fst hp.apply_init
    have hz_init : z t₀ = -(u₀ + β t₀ • g t₀) := by
      have h0 := congrArg Prod.snd hp.apply_init
      rw [xzInit_def] at h0
      dsimp only [g]
      rwa [hx_init]
    have hv_init : v t₀ = u₀ := by
      rw [hv_eq t₀ le_rfl, hz_init]
      abel
    have hv_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t) (Set.Ici t₀) t := fun t ht ↦ by
      rw [hv_eq t ht]
      exact hdx t ht
    let z' : ℝ → H := fun t ↦
      (b t - derivWithin β (Set.Ici t₀) t - α * β t / t) • g t - (α / t) • z t
    have hdz : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt z (z' t) (Set.Ici t₀) t := fun t ht ↦ by
      have h := hasDerivWithinAt_snd (hp.hasDerivWithinAt ht)
      rwa [xzField_def] at h
    have hne : ∀ t ∈ Set.Ici t₀, t ≠ 0 := fun t ht ↦ (ht₀.trans_le ht).ne'
    have hz'_cont : ContinuousOn z' (Set.Ici t₀) :=
      (((hb_cont.sub hβ'_cont).sub
        ((continuousOn_const.mul hβ_cont).div continuousOn_id hne)).smul hg_cont).sub
        ((continuousOn_const.div continuousOn_id hne).smul hz_cont)
    have hz_rep_Icc : ∀ {a b' : ℝ}, t₀ ≤ a → a ≤ b' →
        IntervalIntegrable z' volume a b' ∧ ∀ t ∈ Set.Icc a b', z t = z a + ∫ s in a..t, z' s :=
      fun {a b'} ha hab' ↦ by
        have hsub : Set.Icc a b' ⊆ Set.Ici t₀ := fun _ hs ↦ ha.trans hs.1
        have hint : IntervalIntegrable z' volume a b' :=
          (hz'_cont.mono (by rwa [Set.uIcc_of_le hab'])).intervalIntegrable
        refine ⟨hint, eq_add_intervalIntegral_of_hasDerivWithinAt_Icc hab'
          (fun t ht ↦ (hdz t (hsub ht)).mono hsub) hint⟩
    have hv_ac_rep_of_lam :
        ∀ {a b' : ℝ}, t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b' →
          ∃ g' v' : ℝ → H,
            IntervalIntegrable v' volume a b' ∧
            (∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, v' s) ∧
            (∀ s ∈ Set.Icc a b', v' s = -(deriv β s • g s + β s • g' s + z' s)) ∧
            ∀ᵐ t ∂volume.restrict (Set.Icc a b'), HasDerivAt g (g' t) t := by
      intro a b' ha hab' hlam_ab'
      obtain ⟨hz'_int, hz_rep⟩ := hz_rep_Icc ha hab'
      obtain ⟨_, g', hg'_int, hg_rep, hg_deriv⟩ :=
        gradMoreau_comp_ac_and_ae_hasDerivAt_of_hasDerivWithinAt hΦ hconv hlsc hab'
          hlam_ab' (fun s hs ↦ hlam_pos s (ha.trans hs.1))
          (fun s hs ↦ (hv_deriv s (ha.trans hs.1)).mono fun _ h ↦ ha.trans h.1)
          (hv_cont.mono fun _ h ↦ ha.trans h.1)
      have hβ_ac : AbsolutelyContinuousOnInterval β a b' :=
        ac_of_differentiableOn_continuousOn_derivWithin ha hab' hβ_diff hβ'_cont
      obtain ⟨hsmul_int, hsmul_rep⟩ := bochner_smul_integral_eq_sub hab' hβ_ac hg'_int hg_rep
      let v' : ℝ → H := fun s ↦ -(deriv β s • g s + β s • g' s + z' s)
      refine ⟨g', v', (hsmul_int.add hz'_int).neg, ?_, fun _ _ ↦ rfl, hg_deriv⟩
      intro t ht
      have hsub_uIcc : Set.uIcc a t ⊆ Set.uIcc a b' :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab'])
      have hadd_int : ∫ s in a..t, (deriv β s • g s + β s • g' s + z' s) =
          (∫ s in a..t, (deriv β s • g s + β s • g' s)) + ∫ s in a..t, z' s :=
        intervalIntegral.integral_add (hsmul_int.mono_set hsub_uIcc)
          (hz'_int.mono_set hsub_uIcc)
      rw [hv_eq t (ha.trans ht.1), hv_eq a ha, hsmul_rep t ht, hz_rep t ht]
      dsimp only [v']
      rw [intervalIntegral.integral_neg, hadd_int]
      abel
    refine ⟨hv_cont, hx_init, hv_init, hv_deriv, ?_, ?_⟩
    · intro a b' ha hab'
      rcases hlam_ac with hβ_zero | hlam_ac_loc
      · obtain ⟨hz'_int, hz_rep⟩ := hz_rep_Icc ha hab'
        have hv_rep : ∀ t ∈ Set.Icc a b', v t = v a + ∫ s in a..t, -z' s := by
          intro t ht
          rw [hv_eq t (ha.trans ht.1), hv_eq a ha, hβ_zero t (ha.trans ht.1), hβ_zero a ha,
            zero_smul, zero_smul, zero_add, zero_add, hz_rep t ht, intervalIntegral.integral_neg]
          abel
        exact intervalIntegrable_deriv_and_eq_add_intervalIntegral_of_rep hab' hz'_int.neg hv_rep
      · obtain ⟨_, v', hv'_int, hv_rep, _, _⟩ :=
          hv_ac_rep_of_lam ha hab' (hlam_ac_loc a b' ha hab')
        exact intervalIntegrable_deriv_and_eq_add_intervalIntegral_of_rep hab' hv'_int hv_rep
    · rcases hlam_ac with hβ_zero | hlam_ac_loc
      · obtain ⟨_, hβ'_zero, _⟩ := differentiableOn_and_derivWithin_eq_zero_of_eq_zero hβ_zero
        filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht
        have hIci_nhds : Set.Ici t₀ ∈ 𝓝 t := Ici_mem_nhds ht
        have hv_ev : v =ᶠ[𝓝 t] fun s ↦ -z s := by
          refine Filter.mem_of_superset hIci_nhds ?_
          intro s hs
          change v s = -z s
          rw [hv_eq s hs, hβ_zero s hs, zero_smul, zero_add]
        have hdv_at : HasDerivAt v (-z' t) t :=
          ((hdz t ht.le).hasDerivAt hIci_nhds).neg.congr_of_eventuallyEq hv_ev
        refine ⟨hdv_at.differentiableAt, Or.inl (hβ_zero t ht.le), ?_⟩
        change deriv v t + (α / t) • v t + β t • deriv g t + b t • g t = 0
        rw [hdv_at.deriv, hβ_zero t ht.le, zero_smul, add_zero, hv_eq t ht.le, hβ_zero t ht.le,
          zero_smul, zero_add]
        dsimp only [z']
        rw [hβ_zero t ht.le, hβ'_zero t ht.le, mul_zero, zero_div, sub_zero, sub_zero]
        module
      · refine ae_Ici_of_ae_Icc fun n ↦ ?_
        have hab' : t₀ ≤ t₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        obtain ⟨g', v', hv'_int, hv_rep, hv'_eq, hg_deriv⟩ :=
          hv_ac_rep_of_lam le_rfl hab' (hlam_ac_loc t₀ (t₀ + n) le_rfl hab')
        have hv_deriv_ae := ae_hasDerivAt_of_eq_add_intervalIntegral hab' hv'_int hv_rep
        have hae_gt_Icc : ∀ᵐ t ∂volume.restrict (Set.Icc t₀ (t₀ + (n : ℝ))), t₀ < t :=
          ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self (ae_gt_of_restrict_Ici t₀)
        filter_upwards [hv_deriv_ae, hg_deriv, hae_gt_Icc,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hdv hdg ht_gt ht_Icc
        have hβ_d : deriv β t = derivWithin β (Set.Ici t₀) t :=
          ((hβ_diff t ht_gt.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht_gt)).deriv
        refine ⟨hdv.differentiableAt, Or.inr hdg.differentiableAt, ?_⟩
        change deriv v t + (α / t) • v t + β t • deriv g t + b t • g t = 0
        rw [hdv.deriv, hdg.deriv, hv'_eq t ht_Icc, hβ_d, hv_eq t ht_gt.le]
        dsimp only [z']
        have hmul : (α / t) * β t = α * β t / t := by ring
        calc -(derivWithin β (Set.Ici t₀) t • g t + β t • g' t +
                ((b t - derivWithin β (Set.Ici t₀) t - α * β t / t) • g t - (α / t) • z t)) +
              (α / t) • -(β t • g t + z t) + β t • g' t + b t • g t
          _ = (α * β t / t - (α / t) * β t) • g t := by module
          _ = 0 := by rw [hmul, sub_self, zero_smul]

end XZReformulation

/-! ### 4. First-Order `(x, y)` Reformulations ($\beta > 0$ and $\beta \equiv 0$) -/

section XYReformulations

/-- Non-autonomous vector field on $H \times H$ for the $(x, y)$ first-order reformulation when
$\beta > 0$ and $\beta \in C^2([t_0, \infty))$, $b \in C^1([t_0, \infty))$. -/
noncomputable def xyPosField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (t : ℝ) (p : H × H) : H × H :=
  let β' := derivWithin β (Set.Ici t₀) t
  let β'' := derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) t
  let b' := derivWithin b (Set.Ici t₀) t
  (-(β t • gradMoreau Φ (lam t) p.1 + ((β' - b t) / β t + α / t) • p.1 + (β t)⁻¹ • p.2),
   -((β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
       (α / t) * (b t - β' - β t / t) - b') • p.1 +
     ((b t - 2 * β') / β t) • p.2))

/-- Definitional unfolding of `Papers.arxiv_2203_00711.xyPosField`. -/
theorem xyPosField_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (t : ℝ) (p : H × H) :
    xyPosField Φ α β b lam t₀ t p =
      (let β' := derivWithin β (Set.Ici t₀) t
      let β'' := derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) t
      let b' := derivWithin b (Set.Ici t₀) t
      (-(β t • gradMoreau Φ (lam t) p.1 + ((β' - b t) / β t + α / t) • p.1 + (β t)⁻¹ • p.2),
       -((β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
           (α / t) * (b t - β' - β t / t) - b') • p.1 +
         ((b t - 2 * β') / β t) • p.2))) :=
  rfl

/-- Initial state in $H \times H$ for the $(x, y)$ first-order ODE system when $\beta > 0$. -/
noncomputable def xyPosInit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ u₀ : H) : H × H :=
  (x₀, -β t₀ • (u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀) +
    (b t₀ - derivWithin β (Set.Ici t₀) t₀ - α * β t₀ / t₀) • x₀)

/-- Definitional unfolding of `Papers.arxiv_2203_00711.xyPosInit`. -/
theorem xyPosInit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ u₀ : H) :
    xyPosInit Φ α β b lam t₀ x₀ u₀ =
      (x₀, -β t₀ • (u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀) +
        (b t₀ - derivWithin β (Set.Ici t₀) t₀ - α * β t₀ / t₀) • x₀) :=
  rfl

/-- Equivalence between first-order `(x, z)` and `(x, y)` ODE solutions when $\beta > 0$,
$\beta \in C^2([t_0, \infty))$, and $b$ is differentiable on $[t_0, \infty)$. -/
theorem isGlobalODESolutionIciOn_xzField_iff_xyPosField
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_c2 : ContDiffOn ℝ 2 β (Set.Ici t₀))
    (hβ_pos : ∀ t ∈ Set.Ici t₀, 0 < β t)
    (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀))
    (x₀ u₀ : H) (x : ℝ → H) :
    (∃ z : ℝ → H,
      ODE.IsGlobalODESolutionIciOn t₀ (xzField Φ α β b lam t₀)
        (xzInit Φ β lam t₀ x₀ u₀) (fun t ↦ (x t, z t))) ↔
      ∃ y : ℝ → H,
        ODE.IsGlobalODESolutionIciOn t₀ (xyPosField Φ α β b lam t₀)
          (xyPosInit Φ α β b lam t₀ x₀ u₀) (fun t ↦ (x t, y t)) := by
  have hβ_c1 : ContDiffOn ℝ 1 β (Set.Ici t₀) := hβ_c2.of_le (by norm_num)
  have hβ_diff_pair := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).mp hβ_c1
  have hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀) := hβ_diff_pair.1
  have hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) := hβ_diff_pair.2
  have hβ'_c1 : ContDiffOn ℝ 1 (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) :=
    hβ_c2.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hβ'_diff : DifferentiableOn ℝ (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).mp hβ'_c1).1
  have hβ_cont : ContinuousOn β (Set.Ici t₀) := hβ_diff.continuousOn
  have hb_cont : ContinuousOn b (Set.Ici t₀) := hb_diff.continuousOn
  let A : ℝ → ℝ := fun t ↦ b t - derivWithin β (Set.Ici t₀) t - α * β t / t
  let A' : ℝ → ℝ := fun t ↦
    derivWithin b (Set.Ici t₀) t -
      derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) t -
      (α / t) * (derivWithin β (Set.Ici t₀) t - β t / t)
  have hne : ∀ t ∈ Set.Ici t₀, t ≠ 0 := fun t ht ↦ (ht₀.trans_le ht).ne'
  have hA_cont : ContinuousOn A (Set.Ici t₀) :=
    (hb_cont.sub hβ'_cont).sub ((continuousOn_const.mul hβ_cont).div continuousOn_id hne)
  have hA_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt A (A' t) (Set.Ici t₀) t := by
    intro t ht
    have ht_ne : t ≠ 0 := hne t ht
    have h3 : HasDerivWithinAt (fun s : ℝ ↦ α * β s / s)
        ((α * derivWithin β (Set.Ici t₀) t * t - α * β t * 1) / t ^ 2) (Set.Ici t₀) t :=
      (((hβ_diff t ht).hasDerivWithinAt.const_mul α).div
        (hasDerivWithinAt_id t (Set.Ici t₀)) ht_ne)
    refine ((((hb_diff t ht).hasDerivWithinAt).sub (hβ'_diff t ht).hasDerivWithinAt).sub
      h3).congr_deriv ?_
    dsimp only [A']
    field_simp [ht_ne]
  have hdx_bridge : ∀ t ∈ Set.Ici t₀, ∀ z y : H, y = β t • z + A t • x t →
      (xzField Φ α β b lam t₀ t (x t, z)).1 = (xyPosField Φ α β b lam t₀ t (x t, y)).1 := by
    intro t ht z y hy
    have hβ_ne : β t ≠ 0 := (hβ_pos t ht).ne'
    have ht_ne : t ≠ 0 := hne t ht
    rw [xzField_def, xyPosField_def, hy]
    dsimp only [A]
    have hc_x : (derivWithin β (Set.Ici t₀) t - b t) / β t + α / t +
        (β t)⁻¹ * (b t - derivWithin β (Set.Ici t₀) t - α * β t / t) = 0 := by
      field_simp [hβ_ne, ht_ne]; ring
    have hc_z : (β t)⁻¹ * β t = 1 := inv_mul_cancel₀ hβ_ne
    rw [← sub_eq_zero]
    calc -(β t • gradMoreau Φ (lam t) (x t) + z) -
          -(β t • gradMoreau Φ (lam t) (x t) +
            ((derivWithin β (Set.Ici t₀) t - b t) / β t + α / t) • x t +
            (β t)⁻¹ • (β t • z + (b t - derivWithin β (Set.Ici t₀) t - α * β t / t) • x t))
      _ = ((derivWithin β (Set.Ici t₀) t - b t) / β t + α / t +
              (β t)⁻¹ * (b t - derivWithin β (Set.Ici t₀) t - α * β t / t)) • x t +
            ((β t)⁻¹ * β t - 1) • z := by module
      _ = 0 := by rw [hc_x, hc_z, sub_self, zero_smul, zero_smul, add_zero]
  constructor
  · rintro ⟨z, hp⟩
    let y : ℝ → H := fun t ↦ β t • z t + A t • x t
    refine ⟨y, ODE.isGlobalODESolutionIciOn_iff.mpr ?_⟩
    have hx_cont : ContinuousOn x (Set.Ici t₀) :=
      continuous_fst.comp_continuousOn hp.continuousOn
    have hz_cont : ContinuousOn z (Set.Ici t₀) :=
      continuous_snd.comp_continuousOn hp.continuousOn
    have hy_cont : ContinuousOn y (Set.Ici t₀) :=
      (hβ_cont.smul hz_cont).add (hA_cont.smul hx_cont)
    have hinit : (x t₀, y t₀) = xyPosInit Φ α β b lam t₀ x₀ u₀ := by
      have hx0 : x t₀ = x₀ := by simpa only [xzInit_def] using congrArg Prod.fst hp.apply_init
      have hz0 : z t₀ = -(u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀) := by
        simpa only [xzInit_def] using congrArg Prod.snd hp.apply_init
      rw [xyPosInit_def, hx0]
      congr 1
      dsimp only [y, A]
      rw [hz0, hx0, smul_neg, neg_smul]
    refine ⟨hx_cont.prodMk hy_cont, hinit, fun t ht ↦ ?_⟩
    have hβ_ne : β t ≠ 0 := (hβ_pos t ht).ne'
    have ht_ne : t ≠ 0 := hne t ht
    have hdx := hasDerivWithinAt_fst (hp.hasDerivWithinAt ht)
    have hdz := hasDerivWithinAt_snd (hp.hasDerivWithinAt ht)
    have hdy_raw := (((hβ_diff t ht).hasDerivWithinAt.smul hdz).add ((hA_deriv t ht).smul hdx))
    have hdx_eq := hdx_bridge t ht (z t) (y t) rfl
    have hdy_eq : β t • (xzField Φ α β b lam t₀ t (x t, z t)).2 +
          derivWithin β (Set.Ici t₀) t • z t +
          (A t • (xzField Φ α β b lam t₀ t (x t, z t)).1 + A' t • x t) =
        (xyPosField Φ α β b lam t₀ t (x t, y t)).2 := by
      rw [xzField_def, xyPosField_def]
      dsimp only [y, A, A']
      set β' := derivWithin β (Set.Ici t₀) t
      set β'' := derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) t
      set b' := derivWithin b (Set.Ici t₀) t
      set gt := gradMoreau Φ (lam t) (x t)
      have hc_z : β' - β t * (α / t) - (b t - β' - α * β t / t) +
          (b t - 2 * β') / β t * β t = 0 := by field_simp [hβ_ne, ht_ne]; ring
      have hc_x : b' - β'' - α / t * (β' - β t / t) +
          (β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
            α / t * (b t - β' - β t / t) - b') +
          (b t - 2 * β') / β t * (b t - β' - α * β t / t) = 0 := by
        field_simp [hβ_ne, ht_ne]; ring
      have hc_g : β t * (b t - β' - α * β t / t) - (b t - β' - α * β t / t) * β t = 0 := by
        ring
      rw [← sub_eq_zero]
      calc β t • ((b t - β' - α * β t / t) • gt - (α / t) • z t) + β' • z t +
            ((b t - β' - α * β t / t) • -(β t • gt + z t) +
              (b' - β'' - α / t * (β' - β t / t)) • x t) -
            -((β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
                α / t * (b t - β' - β t / t) - b') • x t +
              ((b t - 2 * β') / β t) • (β t • z t + (b t - β' - α * β t / t) • x t))
        _ = (β' - β t * (α / t) - (b t - β' - α * β t / t) +
                (b t - 2 * β') / β t * β t) • z t +
              (b' - β'' - α / t * (β' - β t / t) +
                (β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
                  α / t * (b t - β' - β t / t) - b') +
                (b t - 2 * β') / β t * (b t - β' - α * β t / t)) • x t +
              (β t * (b t - β' - α * β t / t) - (b t - β' - α * β t / t) * β t) • gt := by
            module
        _ = 0 := by rw [hc_z, hc_x, hc_g, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    rw [hdx_eq] at hdx
    rw [hdy_eq] at hdy_raw
    exact hdx.prodMk hdy_raw
  · rintro ⟨y, hp⟩
    let z : ℝ → H := fun t ↦ (β t)⁻¹ • (y t - A t • x t)
    refine ⟨z, ODE.isGlobalODESolutionIciOn_iff.mpr ?_⟩
    have hx_cont : ContinuousOn x (Set.Ici t₀) :=
      continuous_fst.comp_continuousOn hp.continuousOn
    have hy_cont : ContinuousOn y (Set.Ici t₀) :=
      continuous_snd.comp_continuousOn hp.continuousOn
    have hβ_inv_cont : ContinuousOn (fun t ↦ (β t)⁻¹) (Set.Ici t₀) :=
      hβ_cont.inv₀ fun t ht ↦ (hβ_pos t ht).ne'
    have hz_cont : ContinuousOn z (Set.Ici t₀) :=
      hβ_inv_cont.smul (hy_cont.sub (hA_cont.smul hx_cont))
    have hinit : (x t₀, z t₀) = xzInit Φ β lam t₀ x₀ u₀ := by
      have hx0 : x t₀ = x₀ := by simpa only [xyPosInit_def] using congrArg Prod.fst hp.apply_init
      have hy0 : y t₀ = -β t₀ • (u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀) +
          (b t₀ - derivWithin β (Set.Ici t₀) t₀ - α * β t₀ / t₀) • x₀ := by
        simpa only [xyPosInit_def] using congrArg Prod.snd hp.apply_init
      have hβ0_ne : β t₀ ≠ 0 := (hβ_pos t₀ le_rfl).ne'
      rw [xzInit_def, hx0]
      congr 1
      dsimp only [z, A]
      rw [hy0, hx0, add_sub_cancel_right, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hβ0_ne,
        one_smul]
    refine ⟨hx_cont.prodMk hz_cont, hinit, fun t ht ↦ ?_⟩
    have hβ_ne : β t ≠ 0 := (hβ_pos t ht).ne'
    have ht_ne : t ≠ 0 := hne t ht
    have hdx := hasDerivWithinAt_fst (hp.hasDerivWithinAt ht)
    have hdy := hasDerivWithinAt_snd (hp.hasDerivWithinAt ht)
    have hy_eq : y t = β t • z t + A t • x t := by
      dsimp only [z]
      rw [smul_smul, mul_inv_cancel₀ hβ_ne, one_smul, sub_add_cancel]
    have hdx_eq : (xyPosField Φ α β b lam t₀ t (x t, y t)).1 =
        (xzField Φ α β b lam t₀ t (x t, z t)).1 := (hdx_bridge t ht (z t) (y t) hy_eq).symm
    have hβ_inv_d : HasDerivWithinAt (fun s ↦ (β s)⁻¹)
        (-derivWithin β (Set.Ici t₀) t / β t ^ 2) (Set.Ici t₀) t :=
      (hβ_diff t ht).hasDerivWithinAt.inv hβ_ne
    have hdz_raw : HasDerivWithinAt z
        ((β t)⁻¹ • ((xyPosField Φ α β b lam t₀ t (x t, y t)).2 -
            (A t • (xyPosField Φ α β b lam t₀ t (x t, y t)).1 + A' t • x t)) +
          (-derivWithin β (Set.Ici t₀) t / β t ^ 2) • (y t - A t • x t))
        (Set.Ici t₀) t :=
      hβ_inv_d.smul (hdy.sub ((hA_deriv t ht).smul hdx))
    have hdz_eq : (β t)⁻¹ • ((xyPosField Φ α β b lam t₀ t (x t, y t)).2 -
            (A t • (xyPosField Φ α β b lam t₀ t (x t, y t)).1 + A' t • x t)) +
          (-derivWithin β (Set.Ici t₀) t / β t ^ 2) • (y t - A t • x t) =
        (xzField Φ α β b lam t₀ t (x t, z t)).2 := by
      rw [hdx_eq, xyPosField_def, xzField_def, hy_eq]
      dsimp only [A, A']
      set β' := derivWithin β (Set.Ici t₀) t
      set β'' := derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) t
      set b' := derivWithin b (Set.Ici t₀) t
      set gt := gradMoreau Φ (lam t) (x t)
      have hc_z : -((β t)⁻¹ * ((b t - 2 * β') / β t * β t)) +
          (β t)⁻¹ * (b t - β' - α * β t / t) + -(β' / β t ^ 2) * β t + α / t = 0 := by
        field_simp [hβ_ne, ht_ne]; ring
      have hc_x : -(β t)⁻¹ * (β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
            α / t * (b t - β' - β t / t) - b') -
          (β t)⁻¹ * ((b t - 2 * β') / β t * (b t - β' - α * β t / t)) -
          (β t)⁻¹ * (b' - β'' - α / t * (β' - β t / t)) = 0 := by
        field_simp [hβ_ne, ht_ne]; ring
      have hc_g : (β t)⁻¹ * ((b t - β' - α * β t / t) * β t) - (b t - β' - α * β t / t) = 0 := by
        field_simp [hβ_ne]; ring
      rw [← sub_eq_zero]
      calc (β t)⁻¹ • (-((β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
                α / t * (b t - β' - β t / t) - b') • x t +
              ((b t - 2 * β') / β t) • (β t • z t + (b t - β' - α * β t / t) • x t)) -
            ((b t - β' - α * β t / t) • -(β t • gt + z t) +
              (b' - β'' - α / t * (β' - β t / t)) • x t)) +
            (-β' / β t ^ 2) •
              (β t • z t + (b t - β' - α * β t / t) • x t - (b t - β' - α * β t / t) • x t) -
            ((b t - β' - α * β t / t) • gt - (α / t) • z t)
        _ = (-((β t)⁻¹ * ((b t - 2 * β') / β t * β t)) + (β t)⁻¹ * (b t - β' - α * β t / t) +
                -(β' / β t ^ 2) * β t + α / t) • z t +
              (-(β t)⁻¹ * (β'' + (3 * b t * β' - 2 * β' ^ 2 - b t ^ 2) / β t +
                  α / t * (b t - β' - β t / t) - b') -
                (β t)⁻¹ * ((b t - 2 * β') / β t * (b t - β' - α * β t / t)) -
                (β t)⁻¹ * (b' - β'' - α / t * (β' - β t / t))) • x t +
              ((β t)⁻¹ * ((b t - β' - α * β t / t) * β t) -
                (b t - β' - α * β t / t)) • gt := by module
        _ = 0 := by rw [hc_z, hc_x, hc_g, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    rw [hdx_eq] at hdx
    rw [hdz_eq] at hdz_raw
    exact hdx.prodMk hdz_raw

/-- Global existence and uniqueness on `[t₀, ∞)` for the `(x, y)` first-order ODE system when
`β > 0`. -/
theorem existsUnique_xyPos_ode
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_c2 : ContDiffOn ℝ 2 β (Set.Ici t₀))
    (hβ_pos : ∀ t ∈ Set.Ici t₀, 0 < β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hb'_cont : ContinuousOn (derivWithin b (Set.Ici t₀)) (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) :
    ∃ p : ℝ → H × H,
      ODE.IsGlobalODESolutionIciOn t₀ (xyPosField Φ α β b lam t₀)
        (xyPosInit Φ α β b lam t₀ x₀ u₀) p ∧
      ∀ q : ℝ → H × H,
        ODE.IsGlobalODESolutionIciOn t₀ (xyPosField Φ α β b lam t₀)
          (xyPosInit Φ α β b lam t₀ x₀ u₀) q →
        Set.EqOn q p (Set.Ici t₀) := by
  have hβ_c1 : ContDiffOn ℝ 1 β (Set.Ici t₀) := hβ_c2.of_le (by norm_num)
  have hβ_diff_pair := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).mp hβ_c1
  have hβ_cont : ContinuousOn β (Set.Ici t₀) := hβ_diff_pair.1.continuousOn
  have hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) := hβ_diff_pair.2
  have hβ''_cont :
      ContinuousOn (derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀)) (Set.Ici t₀) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).mp
      (hβ_c2.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num))).2
  have hne : ∀ t ∈ Set.Ici t₀, t ≠ 0 := fun t ht ↦ (ht₀.trans_le ht).ne'
  have hβ_ne : ∀ t ∈ Set.Ici t₀, β t ≠ 0 := fun t ht ↦ (hβ_pos t ht).ne'
  let c₁₁ : ℝ → ℝ := fun t ↦ (derivWithin β (Set.Ici t₀) t - b t) / β t + α / t
  let c₁₂ : ℝ → ℝ := fun t ↦ (β t)⁻¹
  let c₂₁ : ℝ → ℝ := fun t ↦
    derivWithin (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) t +
      (3 * b t * derivWithin β (Set.Ici t₀) t - 2 * derivWithin β (Set.Ici t₀) t ^ 2 -
        b t ^ 2) / β t +
      (α / t) * (b t - derivWithin β (Set.Ici t₀) t - β t / t) -
      derivWithin b (Set.Ici t₀) t
  let c₂₂ : ℝ → ℝ := fun t ↦ (b t - 2 * derivWithin β (Set.Ici t₀) t) / β t
  have hc₁₁_cont : ContinuousOn c₁₁ (Set.Ici t₀) :=
    ((hβ'_cont.sub hb_cont).div hβ_cont hβ_ne).add (continuousOn_const.div continuousOn_id hne)
  have hc₁₂_cont : ContinuousOn c₁₂ (Set.Ici t₀) := hβ_cont.inv₀ hβ_ne
  have hc₂₁_cont : ContinuousOn c₂₁ (Set.Ici t₀) := by
    have hnum : ContinuousOn (fun t ↦ 3 * b t * derivWithin β (Set.Ici t₀) t -
        2 * derivWithin β (Set.Ici t₀) t ^ 2 - b t ^ 2) (Set.Ici t₀) :=
      (((continuousOn_const.mul hb_cont).mul hβ'_cont).sub
        (continuousOn_const.mul (hβ'_cont.pow 2))).sub (hb_cont.pow 2)
    have hdiv_t : ContinuousOn (fun t : ℝ ↦ α / t) (Set.Ici t₀) :=
      continuousOn_const.div continuousOn_id hne
    exact ((hβ''_cont.add (hnum.div hβ_cont hβ_ne)).add
      (hdiv_t.mul ((hb_cont.sub hβ'_cont).sub (hβ_cont.div continuousOn_id hne)))).sub hb'_cont
  have hc₂₂_cont : ContinuousOn c₂₂ (Set.Ici t₀) :=
    (hb_cont.sub (continuousOn_const.mul hβ'_cont)).div hβ_cont hβ_ne
  exact existsUnique_moreau_prod_ode hΦ hconv hlsc
    hβ_cont.neg hc₁₁_cont.neg hc₁₂_cont.neg (continuousOn_const (c := (0 : ℝ)))
    hc₂₁_cont.neg hc₂₂_cont.neg hlam_cont hlam_pos
    (fun _ _ _ ↦ by
      rw [xyPosField_def]
      ext <;> dsimp only [c₁₁, c₁₂, c₂₁, c₂₂] <;> simp only [Pi.neg_apply] <;> module)
    (xyPosInit Φ α β b lam t₀ x₀ u₀)

/-- Equivalence between strong global solutions of the second-order system and first-order
global ODE solutions in `(x, y)` coordinates when `β > 0`, `β ∈ C²`, `b` is differentiable,
and `lam` is locally absolutely continuous and positive. -/
theorem isStrongGlobalSolution_iff_exists_xyPos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_c2 : ContDiffOn ℝ 2 β (Set.Ici t₀))
    (hβ_pos : ∀ t ∈ Set.Ici t₀, 0 < β t)
    (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (x₀ u₀ : H) (x : ℝ → H) :
    IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ↔
      ∃ y : ℝ → H,
        ODE.IsGlobalODESolutionIciOn t₀ (xyPosField Φ α β b lam t₀)
          (xyPosInit Φ α β b lam t₀ x₀ u₀) (fun t ↦ (x t, y t)) := by
  have hβ_c1 : ContDiffOn ℝ 1 β (Set.Ici t₀) := hβ_c2.of_le (by norm_num)
  have hβ_diff_pair := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).mp hβ_c1
  exact (isStrongGlobalSolution_iff_exists_xz hΦ hconv hlsc ht₀ hβ_diff_pair.1 hβ_diff_pair.2
    hb_diff.continuousOn (continuousOn_of_locally_ac hlam_ac) hlam_pos
    (Or.inr hlam_ac) x₀ u₀ x).trans
    (isGlobalODESolutionIciOn_xzField_iff_xyPosField Φ ht₀ hβ_c2 hβ_pos hb_diff x₀ u₀ x)

/-- Non-autonomous vector field on $H \times H$ for the $(x, y)$ first-order reformulation when
$\beta \equiv 0$. -/
noncomputable def xyZeroField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (b lam : ℝ → ℝ) (t : ℝ) (p : H × H) : H × H :=
  (p.2, -((α / t) • p.2 + b t • gradMoreau Φ (lam t) p.1))

/-- Definitional unfolding of `Papers.arxiv_2203_00711.xyZeroField`. -/
theorem xyZeroField_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (b lam : ℝ → ℝ) (t : ℝ) (p : H × H) :
    xyZeroField Φ α b lam t p = (p.2, -((α / t) • p.2 + b t • gradMoreau Φ (lam t) p.1)) :=
  rfl

/-- Equivalence between `(x, z)` and `(x, y)` first-order ODE solutions when `β ≡ 0` on
`[t₀, ∞)`. -/
theorem isGlobalODESolutionIciOn_xzField_iff_xyZeroField
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (α : ℝ) {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0)
    (x₀ u₀ : H) (x : ℝ → H) :
    (∃ z : ℝ → H,
      ODE.IsGlobalODESolutionIciOn t₀ (xzField Φ α β b lam t₀)
        (xzInit Φ β lam t₀ x₀ u₀) (fun t ↦ (x t, z t))) ↔
      ∃ y : ℝ → H,
        ODE.IsGlobalODESolutionIciOn t₀ (xyZeroField Φ α b lam) (x₀, u₀) (fun t ↦ (x t, y t)) := by
  obtain ⟨_, hβ'_zero, _⟩ := differentiableOn_and_derivWithin_eq_zero_of_eq_zero hβ_zero
  constructor
  · rintro ⟨z, hp⟩
    refine ⟨fun t ↦ -z t, ODE.isGlobalODESolutionIciOn_iff.mpr ?_⟩
    have hx_cont : ContinuousOn x (Set.Ici t₀) :=
      continuous_fst.comp_continuousOn hp.continuousOn
    have hz_cont : ContinuousOn z (Set.Ici t₀) :=
      continuous_snd.comp_continuousOn hp.continuousOn
    have hinit : (x t₀, -z t₀) = (x₀, u₀) := by
      have hx0 : x t₀ = x₀ := by simpa only [xzInit_def] using congrArg Prod.fst hp.apply_init
      have hz0 : z t₀ = -(u₀ + β t₀ • gradMoreau Φ (lam t₀) x₀) := by
        simpa only [xzInit_def] using congrArg Prod.snd hp.apply_init
      rw [hx0, hz0, hβ_zero t₀ le_rfl, zero_smul, add_zero, neg_neg]
    refine ⟨hx_cont.prodMk hz_cont.neg, hinit, fun t ht ↦ ?_⟩
    have hdx := hasDerivWithinAt_fst (hp.hasDerivWithinAt ht)
    have hdz := hasDerivWithinAt_snd (hp.hasDerivWithinAt ht)
    rw [xzField_def, hβ_zero t ht, zero_smul, zero_add] at hdx
    rw [xzField_def, hβ_zero t ht, hβ'_zero t ht, mul_zero, zero_div, sub_zero, sub_zero] at hdz
    have hdz' : HasDerivWithinAt (fun s ↦ -z s)
        (-((α / t) • (-z t) + b t • gradMoreau Φ (lam t) (x t))) (Set.Ici t₀) t :=
      hdz.neg.congr_deriv (by module)
    simpa only [xyZeroField_def] using hdx.prodMk hdz'
  · rintro ⟨y, hp⟩
    refine ⟨fun t ↦ -y t, ODE.isGlobalODESolutionIciOn_iff.mpr ?_⟩
    have hx_cont : ContinuousOn x (Set.Ici t₀) :=
      continuous_fst.comp_continuousOn hp.continuousOn
    have hy_cont : ContinuousOn y (Set.Ici t₀) :=
      continuous_snd.comp_continuousOn hp.continuousOn
    have hinit : (x t₀, -y t₀) = xzInit Φ β lam t₀ x₀ u₀ := by
      have hx0 : x t₀ = x₀ := congrArg Prod.fst hp.apply_init
      have hy0 : y t₀ = u₀ := congrArg Prod.snd hp.apply_init
      rw [xzInit_def, hx0, hy0, hβ_zero t₀ le_rfl, zero_smul, add_zero]
    refine ⟨hx_cont.prodMk hy_cont.neg, hinit, fun t ht ↦ ?_⟩
    have hdx := hasDerivWithinAt_fst (hp.hasDerivWithinAt ht)
    have hdy := hasDerivWithinAt_snd (hp.hasDerivWithinAt ht)
    rw [xyZeroField_def] at hdx hdy
    have hdx' : HasDerivWithinAt x (xzField Φ α β b lam t₀ t (x t, -y t)).1 (Set.Ici t₀) t := by
      rw [xzField_def, hβ_zero t ht, zero_smul, zero_add, neg_neg]
      exact hdx
    have hdy' : HasDerivWithinAt (fun s ↦ -y s)
        (xzField Φ α β b lam t₀ t (x t, -y t)).2 (Set.Ici t₀) t := by
      rw [xzField_def, hβ_zero t ht, hβ'_zero t ht, mul_zero, zero_div, sub_zero, sub_zero]
      exact hdy.neg.congr_deriv (by module)
    exact hdx'.prodMk hdy'

/-- Global existence and uniqueness on `[t₀, ∞)` for the `(x, y)` first-order ODE system when
`β ≡ 0`. -/
theorem existsUnique_xyZero_ode
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) :
    ∃ p : ℝ → H × H,
      ODE.IsGlobalODESolutionIciOn t₀ (xyZeroField Φ α b lam) (x₀, u₀) p ∧
      ∀ q : ℝ → H × H,
        ODE.IsGlobalODESolutionIciOn t₀ (xyZeroField Φ α b lam) (x₀, u₀) q →
        Set.EqOn q p (Set.Ici t₀) := by
  have hne : ∀ t ∈ Set.Ici t₀, t ≠ 0 := fun t ht ↦ (ht₀.trans_le ht).ne'
  have hdiv_t : ContinuousOn (fun t : ℝ ↦ α / t) (Set.Ici t₀) :=
    continuousOn_const.div continuousOn_id hne
  exact existsUnique_moreau_prod_ode hΦ hconv hlsc
    (continuousOn_const (c := (0 : ℝ))) (continuousOn_const (c := (0 : ℝ)))
    (continuousOn_const (c := (1 : ℝ))) hb_cont.neg (continuousOn_const (c := (0 : ℝ)))
    hdiv_t.neg hlam_cont hlam_pos
    (fun _ _ _ ↦ by rw [xyZeroField_def]; ext <;> simp only [Pi.neg_apply] <;> module)
    (x₀, u₀)

/-- Equivalence between strong global solutions of the second-order system and first-order
global ODE solutions in `(x, y)` coordinates when `β ≡ 0` on `[t₀, ∞)`. -/
theorem isStrongGlobalSolution_iff_exists_xyZero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) (x : ℝ → H) :
    IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ↔
      ∃ y : ℝ → H,
        ODE.IsGlobalODESolutionIciOn t₀ (xyZeroField Φ α b lam) (x₀, u₀) (fun t ↦ (x t, y t)) := by
  obtain ⟨hβ_diff, _, hβ'_cont⟩ := differentiableOn_and_derivWithin_eq_zero_of_eq_zero hβ_zero
  exact (isStrongGlobalSolution_iff_exists_xz hΦ hconv hlsc ht₀ hβ_diff hβ'_cont hb_cont
    hlam_cont hlam_pos (Or.inl hβ_zero) x₀ u₀ x).trans
    (isGlobalODESolutionIciOn_xzField_iff_xyZeroField Φ α hβ_zero x₀ u₀ x)

end XYReformulations

/-! ### 5. Existence and Uniqueness of Strong Global Solutions -/

section WellPosednessTheorems

/-- **Global existence and uniqueness of strong global solutions (sharp form)**: for proper,
convex, lower semicontinuous $\Phi$ on a Hilbert space $H$, $t_0 > 0$,
$\beta \in C^1([t_0, \infty))$, $b \in C([t_0, \infty))$, $\lambda \in C([t_0, \infty))$ with
$\lambda > 0$, if either $\beta \equiv 0$ on $[t_0, \infty)$ or $\lambda$ is locally absolutely
continuous on $[t_0, \infty)$, then for every $(x_0, u_0) \in H \times H$ there exists a strong
global solution $x : \mathbb{R} \to H$ on $[t_0, \infty)$, and any two strong global solutions
agree on $[t_0, \infty)$. -/
theorem existsUnique_strongSolution_of_ac
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀))
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : (∀ t ∈ Set.Ici t₀, β t = 0) ∨
      (∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b'))
    (x₀ u₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ y → Set.EqOn y x (Set.Ici t₀) := by
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_xz_ode hΦ hconv hlsc ht₀
    hβ_diff.continuousOn hβ'_cont hb_cont hlam_cont hlam_pos x₀ u₀ (α := α)
  have heq := isStrongGlobalSolution_iff_exists_xz hΦ hconv hlsc ht₀ hβ_diff hβ'_cont hb_cont
    hlam_cont hlam_pos hlam_ac x₀ u₀ (fun t ↦ (p t).1) (α := α)
  refine ⟨fun t ↦ (p t).1, heq.mpr ⟨fun t ↦ (p t).2, hp⟩, fun y hy ↦ ?_⟩
  obtain ⟨w, hw⟩ := (isStrongGlobalSolution_iff_exists_xz hΦ hconv hlsc ht₀ hβ_diff hβ'_cont
    hb_cont hlam_cont hlam_pos hlam_ac x₀ u₀ y (α := α)).mp hy
  intro t ht
  exact congrArg Prod.fst (hp_uniq (fun s ↦ (y s, w s)) hw ht)

/-- **Global existence and uniqueness when $\beta \equiv 0$**: requires only continuity and
positivity of $\lambda$ on $[t_0, \infty)$ (no absolute continuity assumption on $\lambda$). -/
theorem existsUnique_strongSolution_of_beta_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ y → Set.EqOn y x (Set.Ici t₀) := by
  obtain ⟨hβ_diff, _, hβ'_cont⟩ := differentiableOn_and_derivWithin_eq_zero_of_eq_zero hβ_zero
  exact existsUnique_strongSolution_of_ac hΦ hconv hlsc α ht₀ hβ_diff hβ'_cont hb_cont
    hlam_cont hlam_pos (Or.inl hβ_zero) x₀ u₀

/-- **Global existence and uniqueness for $C^1$ Moreau parameter $\lambda$**: specialization of
`Papers.arxiv_2203_00711.existsUnique_strongSolution_of_ac` when $\lambda$ is differentiable with
continuous
derivative on $[t_0, \infty)$. -/
theorem existsUnique_strongSolution_of_contDiffOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀))
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam'_cont : ContinuousOn (derivWithin lam (Set.Ici t₀)) (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ y → Set.EqOn y x (Set.Ici t₀) :=
  existsUnique_strongSolution_of_ac hΦ hconv hlsc α ht₀ hβ_diff hβ'_cont hb_cont
    hlam_diff.continuousOn hlam_pos
    (Or.inr fun _ _ ha hab' ↦
      ac_of_differentiableOn_continuousOn_derivWithin ha hab' hlam_diff hlam'_cont)
    x₀ u₀

/-- **Global existence and uniqueness for differentiable monotone Moreau parameter $\lambda$**:
specialization of `Papers.arxiv_2203_00711.existsUnique_strongSolution_of_ac` using
`ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici`. -/
theorem existsUnique_strongSolution_of_monotoneOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β b lam : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀))
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (x₀ u₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ y → Set.EqOn y x (Set.Ici t₀) :=
  existsUnique_strongSolution_of_ac hΦ hconv hlsc α ht₀ hβ_diff hβ'_cont hb_cont
    hlam_diff.continuousOn hlam_pos
    (Or.inr (ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici
      hlam_mono hlam_diff))
    x₀ u₀

end WellPosednessTheorems

end Papers.arxiv_2203_00711

end
