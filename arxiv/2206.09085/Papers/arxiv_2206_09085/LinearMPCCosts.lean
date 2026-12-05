module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.LinearMPCSetup

/-!
# Linear-System Stage and Terminal Costs, Descent Conditions, and Hybrid Feedback

This module formalizes Section 4.2 (`\label{sec::terminalCost}`, lines 834–953) of
Wu–Villanueva–Houska (`arXiv:2206.09085`) under standard Lean axioms:

1. **Stage and terminal ambiguity costs**:
   `affineOffsetOf`, `linearStageCost` (`\eqref{eq::LL}`), `linearTerminalCost` (`\eqref{eq::MM}`),
   and the risk-and-performance objective `example5StageCost` (`\label{ex::theta}`), with proofs of
   nonnegativity, vanishing on `Ystar × {0}`, and Lipschitz continuity.
2. **Lemma 3 (`\label{lem::assumptions}`), non-singleton counterexample, and Stein bridge**:
   - `lemma3_properStageTerminalCost` proves Assumption 2 unconditionally for Lipschitz `Θ`,
     `piFun`.
   - `lemma3_singleton_descent` proves `\eqref{eq::LMd}` implies terminal descent on singleton
     ambiguity sets `P = {p}`.
   - `not_lemma3_general_ambiguitySet` gives a 2D nilpotent counterexample on `P = {δ_{e₁}, δ_{e₂}}`
     where `\eqref{eq::LMd}` holds everywhere on `X = [0, 1]^2` while Assumption 3 fails.
   - `lemma3_proper_and_admissible` repairs Lemma 3 for all `P ∈ 𝒦(X)` via the `α`-split Lyapunov
     condition `Θ x 0 ≤ (1 - α) * piFun x` and `max_w piFun(f(x, K x, w)) ≤ α * piFun x`.
   - `steinTerminalCost_isAdmissible` instantiates the repaired Lemma 3 on `steinTerminalCost`.
3. **Hybrid feedback law (`\label{rem::hybrid}`)**:
   `hybridFeedbackLaw` and Borel measurability `measurable_hybridFeedbackLaw`.

## Main declarations

- `Papers.«arxiv-2206.09085».affineOffsetOf`, `Papers.«arxiv-2206.09085».linearStageCost`,
  `Papers.«arxiv-2206.09085».linearTerminalCost`, `Papers.«arxiv-2206.09085».example5StageCost`,
  `Papers.«arxiv-2206.09085».lipschitzWith_example5StageCost`.
- `Papers.«arxiv-2206.09085».lemma3_properStageTerminalCost`,
  `Papers.«arxiv-2206.09085».lemma3_singleton_descent`,
  `Papers.«arxiv-2206.09085».lemma3_proper_and_admissible`,
  `Papers.«arxiv-2206.09085».steinTerminalCost_isAdmissible`,
  `Papers.«arxiv-2206.09085».not_lemma3_general_ambiguitySet`.
- `Papers.«arxiv-2206.09085».hybridFeedbackLaw`,
  `Papers.«arxiv-2206.09085».measurable_hybridFeedbackLaw`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 4.2
  (`\label{sec::terminalCost}`, lines 834–953): `\eqref{eq::LL}`, Example 6
  (`\label{ex::theta}`), `\eqref{eq::LMd}`, `\eqref{eq::MM}`, Lemma 3 (`\label{lem::assumptions}`),
  and Remark 9 (`\label{rem::hybrid}`).

## Formalization notes

See `README.md#formalization-notes`:
1. In Section 4.2, the pointwise condition
   $\Theta(x, 0) + \max_{w \in W} \Pi(f(x, Kx, w)) \le \Pi(x)$ (`\eqref{eq::LMd}`) implies
   $L(P, \mu_0) + M(F(P, \mu_0)) \le M(P)$ for singleton ambiguity sets $P = \{p\}$, but can fail
   for multi-measure sets $P \in \mathcal{K}(X)$ when $\Theta(\cdot, 0)$ and $\Pi$ attain their
   maxima on different measures in $P$ (`not_lemma3_general_ambiguitySet`). Splitting the descent
   via $\Theta(x, 0) \le (1 - \alpha)\Pi(x)$ and $\max_w \Pi(f(x, Kx, w)) \le \alpha\Pi(x)$
   (satisfied by `steinTerminalCost`) restores Assumption 3 for all $P \in \mathcal{K}(X)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2206_09085

section StageTerminalCostsAndLemma3

/-- Extract the central control offset $u_{\mathrm{c}} = \mu(x_0) - K x_0$ of an ancillary
policy `μ : LipPolicy X U` at the canonical witness `x₀ ∈ X`. -/
@[expose] def affineOffsetOf {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (μ : LipPolicy X U) : EuclideanSpace ℝ (Fin nu) :=
  let x₀ : ↥X := ⟨X.nonempty.choose, X.nonempty.choose_spec⟩
  (μ x₀).1 - WithLp.toLp 2 (K *ᵥ x₀.1.ofLp)

theorem affineOffsetOf_def {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (μ : LipPolicy X U) :
    affineOffsetOf K μ =
      let x₀ : ↥X := ⟨X.nonempty.choose, X.nonempty.choose_spec⟩
      (μ x₀).1 - WithLp.toLp 2 (K *ᵥ x₀.1.ofLp) := rfl

@[simp]
theorem affineOffsetOf_parametricAffinePolicy {nx nu : ℕ}
    (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (uc : ↥Uc) :
    affineOffsetOf K (parametricAffinePolicy X U K Uc hUc_mem uc) = uc.1 := by
  ext i
  simp [affineOffsetOf_def]

/-- Linear-system stage cost
$L(P, \mu) = \max_{p \in P} \int \Theta(x, u_{\mathrm{c}})\, p(\mathrm{d}x)$. -/
@[expose] def linearStageCost {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ)
    (P : AmbiguitySet ↥X) (μ : LipPolicy X U) : ℝ :=
  worstCasePerformance (fun x : ↥X ↦ Θ x (affineOffsetOf K μ)) P

theorem linearStageCost_def {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ) :
    linearStageCost (X := X) (U := U) K Θ =
      fun P μ ↦ worstCasePerformance (fun x : ↥X ↦ Θ x (affineOffsetOf K μ)) P := rfl

theorem linearStageCost_apply {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ)
    (P : AmbiguitySet ↥X) (μ : LipPolicy X U) :
    linearStageCost (X := X) (U := U) K Θ P μ =
      worstCasePerformance (fun x : ↥X ↦ Θ x (affineOffsetOf K μ)) P := rfl

@[simp]
theorem linearStageCost_parametricAffine {nx nu : ℕ}
    (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ) (P : AmbiguitySet ↥X) (uc : ↥Uc) :
    linearStageCost K Θ P (parametricAffinePolicy X U K Uc hUc_mem uc) =
      worstCasePerformance (fun x : ↥X ↦ Θ x uc.1) P := by
  simp [linearStageCost_def]

/-- Linear-system terminal cost $M(P) = \max_{p \in P} \int \Pi(x)\, p(\mathrm{d}x)$. -/
@[expose] def linearTerminalCost {nx : ℕ} {X : EuclideanDomain nx}
    (piFun : ↥X → ℝ) (P : AmbiguitySet ↥X) : ℝ :=
  worstCasePerformance piFun P

theorem linearTerminalCost_def {nx : ℕ} {X : EuclideanDomain nx} (piFun : ↥X → ℝ) :
    linearTerminalCost (X := X) piFun = worstCasePerformance piFun := rfl

@[simp]
theorem linearTerminalCost_apply {nx : ℕ} {X : EuclideanDomain nx}
    (piFun : ↥X → ℝ) (P : AmbiguitySet ↥X) :
    linearTerminalCost piFun P = worstCasePerformance piFun P := rfl

/-- Risk-and-performance stage cost (Example 6, `\label{ex::theta}`)
$\Theta(x, u) = \|u\|_2^2 + \mathrm{dist}_2(x, Y^\star)^2 +
\tau \cdot \mathrm{dist}_1(x, \mathbb{X})$. -/
@[expose] def example5StageCost {nx nu : ℕ}
    (Ystar Xc : EuclideanDomain nx) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) : ℝ :=
  ‖u‖ ^ 2 + holderDist 2 x.ofLp Ystar ^ 2 + τ * holderDist 1 x.ofLp Xc

theorem example5StageCost_def {nx nu : ℕ}
    (Ystar Xc : EuclideanDomain nx) (τ : ℝ) :
    example5StageCost (nu := nu) Ystar Xc τ =
      fun x u ↦ ‖u‖ ^ 2 + holderDist 2 x.ofLp Ystar ^ 2 + τ * holderDist 1 x.ofLp Xc := rfl

@[simp]
theorem example5StageCost_apply {nx nu : ℕ}
    (Ystar Xc : EuclideanDomain nx) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) :
    example5StageCost Ystar Xc τ x u =
      ‖u‖ ^ 2 + holderDist 2 x.ofLp Ystar ^ 2 + τ * holderDist 1 x.ofLp Xc := rfl

/-- Nonnegativity of `example5StageCost` when `0 ≤ τ`. -/
theorem example5StageCost_nonneg {nx nu : ℕ}
    (Ystar Xc : EuclideanDomain nx) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) :
    0 ≤ example5StageCost Ystar Xc τ x u := by
  rw [example5StageCost_apply]
  have h1 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ holderDist 2 x.ofLp Ystar ^ 2 := sq_nonneg _
  have h3 : 0 ≤ τ * holderDist 1 x.ofLp Xc := mul_nonneg hτ (holderDist_nonneg 1 x.ofLp Xc)
  linarith

/-- Vanishing of `example5StageCost` on `(y⋆, 0)` when `y⋆ ∈ Ystar` and `Ystar ⊆ Xc`. -/
theorem example5StageCost_zero_of_mem {nx nu : ℕ}
    {Ystar Xc : EuclideanDomain nx}
    (hsub : (Ystar : Set (EuclideanSpace ℝ (Fin nx))) ⊆ (Xc : Set (EuclideanSpace ℝ (Fin nx))))
    (τ : ℝ) {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx)))) :
    example5StageCost (nu := nu) Ystar Xc τ x 0 = 0 := by
  rw [example5StageCost_apply, norm_zero, sq, zero_mul, zero_add]
  have hd2 : holderDist 2 x.ofLp Ystar = 0 :=
    (holderDist_eq_zero_iff_mem (by norm_num) x Ystar).2 hx
  have hd1 : holderDist 1 x.ofLp Xc = 0 :=
    (holderDist_eq_zero_iff_mem le_rfl x Xc).2 (hsub hx)
  simp [hd2, hd1]

/-- Lipschitz continuity of `example5StageCost` on compact `WithLp 1 (↥X × ↥Uc)`. -/
theorem lipschitzWith_example5StageCost {nx nu : ℕ}
    (X : EuclideanDomain nx) (Uc : EuclideanDomain nu)
    (Ystar Xc : EuclideanDomain nx) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ K_Θ : ℝ≥0, LipschitzWith K_Θ
      (fun p : WithLp 1 (↥X × ↥Uc) ↦ example5StageCost Ystar Xc τ p.ofLp.1.1 p.ofLp.2.1) := by
  obtain ⟨R_U, hR_U⟩ := Uc.isCompact.isBounded.exists_norm_le
  let RU : ℝ := max R_U 0
  have hRU_nonneg : 0 ≤ RU := le_max_right _ _
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  let dY : ↥X → ℝ := fun x ↦ holderDist 2 x.1.ofLp Ystar
  have hdY_cont : Continuous dY :=
    (lipschitzWith_one_holderDist_two Ystar).continuous.comp continuous_subtype_val
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨_, Set.mem_univ (Classical.arbitrary ↥X)⟩
    hdY_cont.continuousOn
  let RY : ℝ := dY x₀
  have hRY_nonneg : 0 ≤ RY := holderDist_nonneg 2 x₀.1.ofLp Ystar
  let L : ℝ := 2 * RU + 2 * RY + τ * Real.sqrt nx
  have hL_nonneg : 0 ≤ L := by positivity
  refine ⟨⟨L, hL_nonneg⟩, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_toLp_one_prod a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2, Real.dist_eq]
  set x := a.ofLp.1; set y := b.ofLp.1
  set u := a.ofLp.2; set v := b.ofLp.2
  have hu_le : ‖u.1‖ ≤ RU := (hR_U u.1 u.2).trans (le_max_left _ _)
  have hv_le : ‖v.1‖ ≤ RU := (hR_U v.1 v.2).trans (le_max_left _ _)
  have hterm_u : |‖u.1‖ ^ 2 - ‖v.1‖ ^ 2| ≤ L * dist u v := by
    have hfac : |‖u.1‖ ^ 2 - ‖v.1‖ ^ 2| = (‖u.1‖ + ‖v.1‖) * |‖u.1‖ - ‖v.1‖| := by
      rw [show ‖u.1‖ ^ 2 - ‖v.1‖ ^ 2 = (‖u.1‖ + ‖v.1‖) * (‖u.1‖ - ‖v.1‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hfac]
    have hsum : ‖u.1‖ + ‖v.1‖ ≤ L := by dsimp only [L]; nlinarith [hRY_nonneg, Real.sqrt_nonneg nx]
    have hdiff : |‖u.1‖ - ‖v.1‖| ≤ dist u v := by
      rw [Subtype.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le u.1 v.1
    exact mul_le_mul hsum hdiff (abs_nonneg _) hL_nonneg
  have hx_le : dY x ≤ RY := hx₀ (Set.mem_univ x)
  have hy_le : dY y ≤ RY := hx₀ (Set.mem_univ y)
  have hterm_Y : |dY x ^ 2 - dY y ^ 2| ≤ 2 * RY * dist x y := by
    have hfac : |dY x ^ 2 - dY y ^ 2| = (dY x + dY y) * |dY x - dY y| := by
      rw [show dY x ^ 2 - dY y ^ 2 = (dY x + dY y) * (dY x - dY y) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (holderDist_nonneg _ _ _) (holderDist_nonneg _ _ _))]
    rw [hfac]
    have hd1 : |dY x - dY y| ≤ dist x y := by
      have h1 := (lipschitzWith_one_holderDist_two Ystar).dist_le_mul x.1 y.1
      simpa [Real.dist_eq, dY, Subtype.dist_eq] using h1
    exact mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)
  have hterm_X : |τ * holderDist 1 x.1.ofLp Xc - τ * holderDist 1 y.1.ofLp Xc| ≤
      τ * Real.sqrt nx * dist x y := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ]
    have h1 := (lipschitzWith_holderDist_one Xc).dist_le_mul x.1 y.1
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _), ← Subtype.dist_eq] at h1
    calc τ * |holderDist 1 x.1.ofLp Xc - holderDist 1 y.1.ofLp Xc|
        ≤ τ * (Real.sqrt nx * dist x y) := mul_le_mul_of_nonneg_left h1 hτ
      _ = τ * Real.sqrt nx * dist x y := by ring
  have hsplit : example5StageCost Ystar Xc τ x.1 u.1 - example5StageCost Ystar Xc τ y.1 v.1 =
      (‖u.1‖ ^ 2 - ‖v.1‖ ^ 2) + (dY x ^ 2 - dY y ^ 2) +
        (τ * holderDist 1 x.1.ofLp Xc - τ * holderDist 1 y.1.ofLp Xc) := by
    simp only [example5StageCost_apply, dY]; ring
  rw [hsplit]
  have htri₁ := abs_add_le ((‖u.1‖ ^ 2 - ‖v.1‖ ^ 2) + (dY x ^ 2 - dY y ^ 2))
    (τ * holderDist 1 x.1.ofLp Xc - τ * holderDist 1 y.1.ofLp Xc)
  have htri₂ := add_le_add_right (abs_add_le (‖u.1‖ ^ 2 - ‖v.1‖ ^ 2) (dY x ^ 2 - dY y ^ 2))
    |τ * holderDist 1 x.1.ofLp Xc - τ * holderDist 1 y.1.ofLp Xc|
  have hdx : 0 ≤ dist x y := dist_nonneg
  have hbd_x : 2 * RY * dist x y + τ * Real.sqrt nx * dist x y ≤ L * dist x y := by
    dsimp only [L]; nlinarith [hRU_nonneg, hdx]
  calc |(‖u.1‖ ^ 2 - ‖v.1‖ ^ 2) + (dY x ^ 2 - dY y ^ 2) +
          (τ * holderDist 1 x.1.ofLp Xc - τ * holderDist 1 y.1.ofLp Xc)|
      ≤ |‖u.1‖ ^ 2 - ‖v.1‖ ^ 2| + |dY x ^ 2 - dY y ^ 2| +
          |τ * holderDist 1 x.1.ofLp Xc - τ * holderDist 1 y.1.ofLp Xc| :=
        htri₁.trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ L * dist u v + (2 * RY * dist x y + τ * Real.sqrt nx * dist x y) := by linarith
    _ ≤ L * dist u v + L * dist x y := add_le_add le_rfl hbd_x
    _ = L * (dist x y + dist u v) := by ring

private theorem continuous_integral_probSpace_param {α β : Type*}
    [TopologicalSpace α] [MetricSpace β] [CompactSpace β]
    [MeasurableSpace β] [BorelSpace β]
    {g : α × β → ℝ} (hg : Continuous g) (ω : ProbSpace β) :
    Continuous fun a : α ↦ ∫ b, g (a, b) ∂((ω : ProbabilityMeasure β) : Measure β) := by
  let F : α → C(β, ℝ) := fun a ↦ ⟨fun b ↦ g (a, b), hg.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ hg
  refine continuous_iff_continuousAt.2 fun a₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hF_t : Tendsto F (𝓝 a₀) (𝓝 (F a₀)) := hF.continuousAt
  filter_upwards [Metric.tendsto_nhds.1 hF_t ε hε] with a ha'
  have hint : ∀ u : α, Integrable (fun b ↦ g (u, b))
      ((ω : ProbabilityMeasure β) : Measure β) := fun u ↦
    (F u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hint a) (hint a₀)]
  calc |∫ b, (g (a, b) - g (a₀, b)) ∂((ω : ProbabilityMeasure β) : Measure β)|
      ≤ ∫ b, |g (a, b) - g (a₀, b)| ∂((ω : ProbabilityMeasure β) : Measure β) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := ((ω : ProbabilityMeasure β) : Measure β)) (fun b ↦ g (a, b) - g (a₀, b))
    _ ≤ ∫ _ : β, dist (F a) (F a₀) ∂((ω : ProbabilityMeasure β) : Measure β) :=
        integral_mono (hint a |>.sub (hint a₀)).abs (integrable_const _) fun b ↦ by
          simpa [Real.dist_eq, F] using ContinuousMap.dist_apply_le_dist (f := F a) (g := F a₀) b
    _ = dist (F a) (F a₀) := by simp [integral_const]
    _ < ε := ha'

/-- Proper stage and terminal cost regularity holds unconditionally for `linearStageCost` and
`linearTerminalCost` whenever `Θ` and `piFun` are Lipschitz continuous. -/
theorem lemma3_properStageTerminalCost {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (ℱ : AncillaryFamily X U)
    (hℱ_uc : ∀ μ ∈ ℱ.carrier, affineOffsetOf K μ ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))))
    {K_Θ K_pi : ℝ≥0}
    {Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hΘ_lip : LipschitzWith K_Θ
      (fun p : WithLp 1 (↥X × ↥Uc) ↦ Θ p.ofLp.1 p.ofLp.2.1))
    {piFun : ↥X → ℝ} (hPi_lip : LipschitzWith K_pi piFun) :
    IsProperStageTerminalCost ℱ (linearStageCost K Θ) (linearTerminalCost piFun) where
  proper_stage μ hμ := by
    have huc : affineOffsetOf K μ ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))) := hℱ_uc μ hμ
    have hx_lip : LipschitzWith K_Θ (fun x : ↥X ↦ Θ x (affineOffsetOf K μ)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have h := hΘ_lip.dist_le_mul
        (WithLp.toLp 1 (x, (⟨affineOffsetOf K μ, huc⟩ : ↥Uc)))
        (WithLp.toLp 1 (y, (⟨affineOffsetOf K μ, huc⟩ : ↥Uc)))
      simpa [dist_toLp_one_prod] using h
    exact isProperAmbiguityMeasure_worstCasePerformance hx_lip
  proper_terminal := isProperAmbiguityMeasure_worstCasePerformance hPi_lip
  continuous_stage := by
    have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
    let L_st : ℝ := (K_Θ : ℝ) + (K_Θ : ℝ) * ℱ.domConst
    have hL_nonneg : 0 ≤ L_st :=
      add_nonneg K_Θ.coe_nonneg (mul_nonneg K_Θ.coe_nonneg ℱ.domConst_pos.le)
    have hlip_prod : LipschitzWith ⟨L_st, hL_nonneg⟩
        (fun p : WithLp 1 (AmbiguitySet ↥X × ↥ℱ.carrier) ↦
          linearStageCost K Θ p.ofLp.1 p.ofLp.2.1) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [dist_toLp_one_prod a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2, Real.dist_eq]
      set P := a.ofLp.1; set Q := b.ofLp.1
      set μ := a.ofLp.2; set ν := b.ofLp.2
      have huc_μ : affineOffsetOf K μ.1 ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))) :=
        hℱ_uc μ.1 μ.2
      have huc_ν : affineOffsetOf K ν.1 ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))) :=
        hℱ_uc ν.1 ν.2
      have hx_lip_μ : LipschitzWith K_Θ (fun x : ↥X ↦ Θ x (affineOffsetOf K μ.1)) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        simpa [dist_toLp_one_prod] using hΘ_lip.dist_le_mul
          (WithLp.toLp 1 (x, (⟨affineOffsetOf K μ.1, huc_μ⟩ : ↥Uc)))
          (WithLp.toLp 1 (y, (⟨affineOffsetOf K μ.1, huc_μ⟩ : ↥Uc)))
      have h1 : |linearStageCost K Θ P μ.1 - linearStageCost K Θ Q μ.1| ≤
          (K_Θ : ℝ) * dist P Q := by
        rcases eq_or_ne K_Θ 0 with hK0 | hK_ne
        · obtain ⟨x₀⟩ := X.nonempty.to_subtype
          have hc : ∀ x : ↥X, Θ x (affineOffsetOf K μ.1) = Θ x₀ (affineOffsetOf K μ.1) := fun x ↦
            dist_le_zero.1 (by simpa [hK0] using hx_lip_μ.dist_le_mul x x₀)
          have hP : linearStageCost K Θ P μ.1 = Θ x₀ (affineOffsetOf K μ.1) := by
            obtain ⟨p, _, heq⟩ := exists_mem_worstCasePerformance_eq hx_lip_μ.continuous P
            rw [linearStageCost_apply, ← heq]; simp [hc, integral_const]
          have hQ : linearStageCost K Θ Q μ.1 = Θ x₀ (affineOffsetOf K μ.1) := by
            obtain ⟨q, _, heq⟩ := exists_mem_worstCasePerformance_eq hx_lip_μ.continuous Q
            rw [linearStageCost_apply, ← heq]; simp [hc, integral_const]
          simp [hP, hQ, hK0]
        · have hKpos : (0 : ℝ) < K_Θ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK_ne)
          let φ : Lip1 ↥X := ⟨fun x ↦ (K_Θ : ℝ)⁻¹ * Θ x (affineOffsetOf K μ.1), by
            refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
            rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
              abs_of_pos (inv_pos.2 hKpos), ← Real.dist_eq]
            exact (mul_le_mul_of_nonneg_left (hx_lip_μ.dist_le_mul x y)
              (inv_nonneg.2 hKpos.le)).trans_eq
              (by rw [← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul])⟩
          have hsc : ∀ R : AmbiguitySet ↥X,
              linearStageCost K Θ R μ.1 = (K_Θ : ℝ) * ambiguitySupport R φ := fun R ↦ by
            have heq : (fun x : ↥X ↦ Θ x (affineOffsetOf K μ.1)) =
                fun x ↦ (K_Θ : ℝ) * φ.1 x := by
              ext x; simp [φ, mul_inv_cancel_left₀ hKpos.ne']
            rw [linearStageCost_apply, heq]
            exact worstCasePerformance_smul_pos hKpos φ.1 φ.2.continuous R
          rw [hsc P, hsc Q, ← mul_sub, abs_mul, abs_of_nonneg hKpos.le]
          exact mul_le_mul_of_nonneg_left (abs_ambiguitySupport_sub_le P Q φ) hKpos.le
      have hx_lip_ν : LipschitzWith K_Θ (fun x : ↥X ↦ Θ x (affineOffsetOf K ν.1)) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        simpa [dist_toLp_one_prod] using hΘ_lip.dist_le_mul
          (WithLp.toLp 1 (x, (⟨affineOffsetOf K ν.1, huc_ν⟩ : ↥Uc)))
          (WithLp.toLp 1 (y, (⟨affineOffsetOf K ν.1, huc_ν⟩ : ↥Uc)))
      have h2 : |linearStageCost K Θ Q μ.1 - linearStageCost K Θ Q ν.1| ≤
          (K_Θ : ℝ) * ℱ.domConst * dist μ ν := by
        have huc_dist : dist (⟨affineOffsetOf K μ.1, huc_μ⟩ : ↥Uc) ⟨affineOffsetOf K ν.1, huc_ν⟩ ≤
            ℱ.domConst * dist μ ν := by
          let x₀ : ↥X := ⟨X.nonempty.choose, X.nonempty.choose_spec⟩
          have hd_eq : dist (⟨affineOffsetOf K μ.1, huc_μ⟩ : ↥Uc) ⟨affineOffsetOf K ν.1, huc_ν⟩ =
              dist (μ.1 x₀) (ν.1 x₀) := by
            simp only [Subtype.dist_eq, dist_eq_norm, affineOffsetOf_def]
            congr 1; abel
          rw [hd_eq, Subtype.dist_eq μ ν, dist_lipPolicy_eq_hilbertSobolevDist]
          exact ℱ.dist_le_domConst_mul μ.1 μ.2 ν.1 ν.2 x₀
        have hpt_bd : ∀ x : ↥X, |Θ x (affineOffsetOf K μ.1) - Θ x (affineOffsetOf K ν.1)| ≤
            (K_Θ : ℝ) * (ℱ.domConst * dist μ ν) := fun x ↦ by
          have h := hΘ_lip.dist_le_mul
            (WithLp.toLp 1 (x, (⟨affineOffsetOf K μ.1, huc_μ⟩ : ↥Uc)))
            (WithLp.toLp 1 (x, (⟨affineOffsetOf K ν.1, huc_ν⟩ : ↥Uc)))
          rw [dist_toLp_one_prod, dist_self, zero_add, Real.dist_eq] at h
          exact h.trans (mul_le_mul_of_nonneg_left huc_dist K_Θ.coe_nonneg)
        have hdir : ∀ η₁ η₂ : ↥ℱ.carrier,
            Continuous (fun x : ↥X ↦ Θ x (affineOffsetOf K η₁.1)) →
            Continuous (fun x : ↥X ↦ Θ x (affineOffsetOf K η₂.1)) →
            (∀ x : ↥X, |Θ x (affineOffsetOf K η₁.1) - Θ x (affineOffsetOf K η₂.1)| ≤
              (K_Θ : ℝ) * (ℱ.domConst * dist μ ν)) →
            linearStageCost K Θ Q η₁.1 - linearStageCost K Θ Q η₂.1 ≤
              (K_Θ : ℝ) * ℱ.domConst * dist μ ν := fun η₁ η₂ hc₁ hc₂ hpt ↦ by
          obtain ⟨q₁, hq₁, hq₁_eq⟩ := exists_mem_worstCasePerformance_eq hc₁ Q
          rw [linearStageCost_apply, ← hq₁_eq]
          have hle_q₁ : ∫ x, Θ x (affineOffsetOf K η₂.1)
              ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X) ≤ linearStageCost K Θ Q η₂.1 :=
            integral_le_worstCasePerformance hc₂ hq₁
          have hdiff_int : ∫ x, Θ x (affineOffsetOf K η₁.1)
              ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X) -
              ∫ x, Θ x (affineOffsetOf K η₂.1)
                ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X) ≤
              (K_Θ : ℝ) * ℱ.domConst * dist μ ν := by
            rw [← integral_sub
              (integrable_of_continuous_probSpace hc₁ q₁)
              (integrable_of_continuous_probSpace hc₂ q₁)]
            calc ∫ x, (Θ x (affineOffsetOf K η₁.1) - Θ x (affineOffsetOf K η₂.1))
                    ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X)
                ≤ ∫ x, |Θ x (affineOffsetOf K η₁.1) - Θ x (affineOffsetOf K η₂.1)|
                    ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X) :=
                  integral_mono ((integrable_of_continuous_probSpace hc₁ q₁).sub
                    (integrable_of_continuous_probSpace hc₂ q₁))
                    ((integrable_of_continuous_probSpace hc₁ q₁).sub
                      (integrable_of_continuous_probSpace hc₂ q₁)).abs
                    (fun x ↦ le_abs_self _)
              _ ≤ ∫ _ : ↥X, (K_Θ : ℝ) * (ℱ.domConst * dist μ ν)
                    ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X) :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                    (integrable_const _) (ae_of_all _ hpt)
              _ = (K_Θ : ℝ) * ℱ.domConst * dist μ ν := by simp [integral_const]; ring
          linarith
        have hpt_bd_symm : ∀ x : ↥X, |Θ x (affineOffsetOf K ν.1) - Θ x (affineOffsetOf K μ.1)| ≤
            (K_Θ : ℝ) * (ℱ.domConst * dist μ ν) := fun x ↦ by
          rw [abs_sub_comm]; exact hpt_bd x
        exact abs_sub_le_iff.2
          ⟨hdir μ ν hx_lip_μ.continuous hx_lip_ν.continuous hpt_bd,
            hdir ν μ hx_lip_ν.continuous hx_lip_μ.continuous hpt_bd_symm⟩
      calc |linearStageCost K Θ P μ.1 - linearStageCost K Θ Q ν.1|
          ≤ |linearStageCost K Θ P μ.1 - linearStageCost K Θ Q μ.1| +
              |linearStageCost K Θ Q μ.1 - linearStageCost K Θ Q ν.1| := abs_sub_le _ _ _
        _ ≤ (K_Θ : ℝ) * dist P Q + (K_Θ : ℝ) * ℱ.domConst * dist μ ν := add_le_add h1 h2
        _ ≤ L_st * dist P Q + L_st * dist μ ν := by
            gcongr
            · linarith [mul_nonneg K_Θ.coe_nonneg ℱ.domConst_pos.le]
            · linarith [K_Θ.coe_nonneg]
        _ = L_st * (dist P Q + dist μ ν) := by ring
    exact hlip_prod.continuous.comp (continuous_toLp_one_prod _ _)

private theorem integral_transitionPhi_le_integral_of_sup {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nx}
    (f : ↥X → ↥U → ↥W → ↥X) {Lf : ℝ≥0}
    (hf : LipschitzWith Lf
      (fun p : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f p.ofLp.1 p.ofLp.2.ofLp.1 p.ofLp.2.ofLp.2))
    (μ₀ : LipPolicy X U) {piFun g : ↥X → ℝ}
    (hPi_cont : Continuous piFun) (hg_cont : Continuous g)
    (hbound : ∀ x : ↥X, sSup ((fun w : ↥W ↦ piFun (f x (μ₀ x) w)) '' (Set.univ : Set ↥W)) ≤ g x)
    (p : ProbSpace ↥X) (ω : ProbSpace ↥W) :
    ∫ x, piFun x ∂((transitionPhi f hf p μ₀ ω : ProbabilityMeasure ↥X) : Measure ↥X) ≤
      ∫ x, g x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have hf_cont : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2) :=
    continuous_of_lipschitzWith_triple hf
  rw [integral_transitionPhi f hf p μ₀ ω hPi_cont]
  have hinner : ∀ x : ↥X,
      ∫ w, piFun (f x (μ₀ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) ≤ g x := fun x ↦ by
    have hcw : Continuous fun w : ↥W ↦ piFun (f x (μ₀ x) w) :=
      hPi_cont.comp (hf_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hbdd : BddAbove ((fun w : ↥W ↦ piFun (f x (μ₀ x) w)) '' (Set.univ : Set ↥W)) :=
      (isCompact_univ.image hcw).bddAbove
    have hle_sup : ∫ w, piFun (f x (μ₀ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) ≤
        sSup ((fun w : ↥W ↦ piFun (f x (μ₀ x) w)) '' (Set.univ : Set ↥W)) := by
      calc ∫ w, piFun (f x (μ₀ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)
          ≤ ∫ _ : ↥W, sSup ((fun w : ↥W ↦ piFun (f x (μ₀ x) w)) '' (Set.univ : Set ↥W))
              ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) :=
            integral_mono (integrable_of_continuous_probSpace hcw ω) (integrable_const _)
              fun w ↦ le_csSup hbdd ⟨w, Set.mem_univ w, rfl⟩
        _ = sSup ((fun w : ↥W ↦ piFun (f x (μ₀ x) w)) '' (Set.univ : Set ↥W)) := by
            simp [integral_const]
    exact hle_sup.trans (hbound x)
  have hout_cont : Continuous fun x : ↥X ↦
      ∫ w, piFun (f x (μ₀ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
    have hjoint : Continuous fun xw : ↥X × ↥W ↦ piFun (f xw.1 (μ₀ xw.1) xw.2) :=
      hPi_cont.comp (hf_cont.comp
        (continuous_fst.prodMk ((μ₀.continuous.comp continuous_fst).prodMk continuous_snd)))
    exact continuous_integral_probSpace_param hjoint ω
  exact integral_mono (integrable_of_continuous_probSpace hout_cont p)
    (integrable_of_continuous_probSpace hg_cont p) hinner

/-- Singleton-ambiguity descent: under the pointwise inequality
$\Theta(x, 0) + \max_{w \in W} \Pi(f(x, Kx, w)) \le \Pi(x)$, terminal Lyapunov descent holds
for every singleton ambiguity set $P = \{p\}$. -/
theorem lemma3_singleton_descent {nx nu : ℕ}
    (X : EuclideanDomain nx) (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (U : EuclideanDomain nu) (W : EuclideanDomain nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (h0Uc : (0 : EuclideanSpace ℝ (Fin nu)) ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))))
    (Ω : AmbiguitySet ↥W)
    {K_Θ K_pi : ℝ≥0}
    {Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hΘ_lip : LipschitzWith K_Θ
      (fun p : WithLp 1 (↥X × ↥Uc) ↦ Θ p.ofLp.1 p.ofLp.2.1))
    {piFun : ↥X → ℝ} (hPi_lip : LipschitzWith K_pi piFun)
    (hdesc : ∀ x : ↥X,
      Θ x 0 + sSup ((fun w : ↥W ↦
        piFun (linearProjStep X hX A B x
          (parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩ x) w)) ''
        (Set.univ : Set ↥W)) ≤ piFun x)
    (p : ProbSpace ↥X) :
    let μ₀ := parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩
    linearStageCost K Θ (singletonAmbiguity p) μ₀ +
      linearTerminalCost piFun
        (ambiguityTransition (linearProjStep X hX A B)
          (lipschitzWith_linearProjStep X hX A B) Ω (singletonAmbiguity p) μ₀) ≤
      linearTerminalCost piFun (singletonAmbiguity p) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  intro μ₀
  have hΘ₀_lip : LipschitzWith K_Θ (fun x : ↥X ↦ Θ x 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [dist_toLp_one_prod] using hΘ_lip.dist_le_mul
      (WithLp.toLp 1 (x, (⟨0, h0Uc⟩ : ↥Uc)))
      (WithLp.toLp 1 (y, (⟨0, h0Uc⟩ : ↥Uc)))
  have hΘ₀_cont : Continuous fun x : ↥X ↦ Θ x 0 := hΘ₀_lip.continuous
  have hf_lip := lipschitzWith_linearProjStep X hX (U := U) (W := W) A B
  obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_worstCasePerformance_eq hPi_lip.continuous
    (ambiguityTransition (linearProjStep X hX A B) hf_lip Ω (singletonAmbiguity p) μ₀)
  rw [SetLike.mem_coe, mem_ambiguityTransition_iff] at hr_mem
  obtain ⟨p', hp', ω, _, rfl⟩ := hr_mem
  rw [coe_singletonAmbiguity, Set.mem_singleton_iff] at hp'
  rw [hp'] at hr_eq
  rw [linearTerminalCost_apply, ← hr_eq]
  have hL_sing : linearStageCost K Θ (singletonAmbiguity p) μ₀ =
      ∫ x, Θ x 0 ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
    dsimp only [μ₀]
    rw [linearStageCost_parametricAffine, worstCasePerformance_def]
    simp
  have hM_sing : linearTerminalCost piFun (singletonAmbiguity p) =
      ∫ x, piFun x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
    rw [linearTerminalCost_apply, worstCasePerformance_def]
    simp
  rw [hL_sing, hM_sing]
  have hstep := integral_transitionPhi_le_integral_of_sup
    (linearProjStep X hX A B) hf_lip μ₀ hPi_lip.continuous
    (g := fun x : ↥X ↦ piFun x - Θ x 0) (hPi_lip.continuous.sub hΘ₀_cont)
    (fun x ↦ by linarith [hdesc x]) p ω
  rw [integral_sub (integrable_of_continuous_probSpace hPi_lip.continuous p)
    (integrable_of_continuous_probSpace hΘ₀_cont p)] at hstep
  linarith

/-- Under the $\alpha$-split Lyapunov bounds $\Theta(x, 0) \le (1 - \alpha)\Pi(x)$ and
$\max_{w \in W} \Pi(f(x, Kx, w)) \le \alpha\Pi(x)$ for $\alpha \in [0, 1]$, `linearStageCost` and
`linearTerminalCost` satisfy both `IsProperStageTerminalCost` and `IsAdmissibleTerminalCost` for
all ambiguity sets $P \in \mathcal{K}(X)$. -/
theorem lemma3_proper_and_admissible {nx nu : ℕ}
    (X : EuclideanDomain nx) (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (U : EuclideanDomain nu) (W : EuclideanDomain nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (h0Uc : (0 : EuclideanSpace ℝ (Fin nu)) ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))))
    (ℱ : AncillaryFamily X U)
    (hℱ_zero : parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩ ∈ ℱ.carrier)
    (hℱ_uc : ∀ μ ∈ ℱ.carrier, affineOffsetOf K μ ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))))
    (Ω : AmbiguitySet ↥W)
    {K_Θ K_pi : ℝ≥0}
    {Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hΘ_nonneg : ∀ x : ↥X, ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))), 0 ≤ Θ x uc)
    (hΘ_lip : LipschitzWith K_Θ
      (fun p : WithLp 1 (↥X × ↥Uc) ↦ Θ p.ofLp.1 p.ofLp.2.1))
    {piFun : ↥X → ℝ} (hPi_nonneg : ∀ x : ↥X, 0 ≤ piFun x) (hPi_lip : LipschitzWith K_pi piFun)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hΘ_bound : ∀ x : ↥X, Θ x 0 ≤ (1 - α) * piFun x)
    (hPi_bound : ∀ x : ↥X,
      sSup ((fun w : ↥W ↦
        piFun (linearProjStep X hX A B x
          (parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩ x) w)) ''
        (Set.univ : Set ↥W)) ≤ α * piFun x) :
    IsProperStageTerminalCost ℱ (linearStageCost K Θ) (linearTerminalCost piFun) ∧
      IsAdmissibleTerminalCost (linearProjStep X hX A B)
        (lipschitzWith_linearProjStep X hX A B) ℱ Ω
        (linearStageCost K Θ) (linearTerminalCost piFun) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have hf_lip := lipschitzWith_linearProjStep X hX (U := U) (W := W) A B
  refine ⟨lemma3_properStageTerminalCost K Uc ℱ hℱ_uc hΘ_lip hPi_lip, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro P μ hμ
    have huc := hℱ_uc μ hμ
    have hx_lip : LipschitzWith K_Θ (fun x : ↥X ↦ Θ x (affineOffsetOf K μ)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simpa [dist_toLp_one_prod] using hΘ_lip.dist_le_mul
        (WithLp.toLp 1 (x, (⟨affineOffsetOf K μ, huc⟩ : ↥Uc)))
        (WithLp.toLp 1 (y, (⟨affineOffsetOf K μ, huc⟩ : ↥Uc)))
    exact worstCasePerformance_nonneg hx_lip.continuous (fun x ↦ hΘ_nonneg x _ huc) P
  · intro P
    exact worstCasePerformance_nonneg hPi_lip.continuous hPi_nonneg P
  · intro P
    let μ₀ : LipPolicy X U := parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩
    refine ⟨μ₀, hℱ_zero, ?_⟩
    have hΘ₀_lip : LipschitzWith K_Θ (fun x : ↥X ↦ Θ x 0) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simpa [dist_toLp_one_prod] using hΘ_lip.dist_le_mul
        (WithLp.toLp 1 (x, (⟨0, h0Uc⟩ : ↥Uc)))
        (WithLp.toLp 1 (y, (⟨0, h0Uc⟩ : ↥Uc)))
    have hΘ₀_cont : Continuous fun x : ↥X ↦ Θ x 0 := hΘ₀_lip.continuous
    have hL_le : linearStageCost K Θ P μ₀ ≤ (1 - α) * linearTerminalCost piFun P := by
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := exists_mem_worstCasePerformance_eq hΘ₀_cont P
      rw [linearStageCost_parametricAffine, ← hp₁_eq, linearTerminalCost_apply]
      have hint : ∫ x, Θ x 0 ∂((p₁ : ProbabilityMeasure ↥X) : Measure ↥X) ≤
          ∫ x, ((1 - α) * piFun x) ∂((p₁ : ProbabilityMeasure ↥X) : Measure ↥X) :=
        integral_mono (integrable_of_continuous_probSpace hΘ₀_cont p₁)
          ((integrable_of_continuous_probSpace hPi_lip.continuous p₁).const_mul (1 - α)) hΘ_bound
      rw [integral_const_mul] at hint
      exact hint.trans (mul_le_mul_of_nonneg_left
        (integral_le_worstCasePerformance hPi_lip.continuous hp₁) (sub_nonneg.2 hα1))
    have hM_le : linearTerminalCost piFun
        (ambiguityTransition (linearProjStep X hX A B) hf_lip Ω P μ₀) ≤
        α * linearTerminalCost piFun P := by
      obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_worstCasePerformance_eq hPi_lip.continuous
        (ambiguityTransition (linearProjStep X hX A B) hf_lip Ω P μ₀)
      rw [SetLike.mem_coe, mem_ambiguityTransition_iff] at hr_mem
      obtain ⟨p₂, hp₂, ω, _, rfl⟩ := hr_mem
      rw [linearTerminalCost_apply, ← hr_eq, linearTerminalCost_apply]
      have hstep := integral_transitionPhi_le_integral_of_sup
        (linearProjStep X hX A B) hf_lip μ₀ hPi_lip.continuous
        (g := fun x : ↥X ↦ α * piFun x) (continuous_const.mul hPi_lip.continuous) hPi_bound p₂ ω
      rw [integral_const_mul] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (integral_le_worstCasePerformance hPi_lip.continuous hp₂) hα0)
    linarith


/-- End-to-end admissibility of the repaired Stein terminal cost `steinTerminalCost (A + B * K) W Λ`
on forward-invariant `X` whenever
`Θ x 0 ≤ Λ * weightedInfDist (steinMatrix (A + B * K)) x.1 (minimalRPI (A + B * K) W)`. -/
theorem steinTerminalCost_isAdmissible {nx nu : ℕ} (hnx : 0 < nx)
    (X : EuclideanDomain nx) (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (U : EuclideanDomain nu) (W : EuclideanDomain nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hM_schur : IsSchurStable (A + B * K))
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (h0Uc : (0 : EuclideanSpace ℝ (Fin nu)) ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))))
    (hinv : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        ∀ w ∈ (W : Set (EuclideanSpace ℝ (Fin nx))),
          linearNominalStep A B x (WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp)) w ∈
            (X : Set (EuclideanSpace ℝ (Fin nx))))
    (ℱ : AncillaryFamily X U)
    (hℱ_zero : parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩ ∈ ℱ.carrier)
    (hℱ_uc : ∀ μ ∈ ℱ.carrier, affineOffsetOf K μ ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))))
    (Ω : AmbiguitySet ↥W)
    {K_Θ : ℝ≥0} {Θ : ↥X → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hΘ_nonneg : ∀ x : ↥X, ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))), 0 ≤ Θ x uc)
    (hΘ_lip : LipschitzWith K_Θ
      (fun p : WithLp 1 (↥X × ↥Uc) ↦ Θ p.ofLp.1 p.ofLp.2.1))
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hΘ_dom : ∀ x : ↥X,
      Θ x 0 ≤ Λ * weightedInfDist (steinMatrix (A + B * K)) x.1 (minimalRPI (A + B * K) W)) :
    IsProperStageTerminalCost ℱ (linearStageCost K Θ)
      (linearTerminalCost (fun x : ↥X ↦ steinTerminalCost (A + B * K) W Λ x.1)) ∧
      IsAdmissibleTerminalCost (linearProjStep X hX A B)
        (lipschitzWith_linearProjStep X hX A B) ℱ Ω
        (linearStageCost K Θ)
        (linearTerminalCost (fun x : ↥X ↦ steinTerminalCost (A + B * K) W Λ x.1)) := by
  set M := A + B * K
  set α := steinContractionFactor M
  have hα0 : 0 ≤ α := steinContractionFactor_nonneg M
  have hα1 : α < 1 := steinContractionFactor_lt_one hnx hM_schur
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hPi_lip : LipschitzWith ((Λ / (1 - α)) *
      Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖).toNNReal
      (fun x : ↥X ↦ steinTerminalCost M W Λ x.1) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    exact (lipschitzWith_steinTerminalCost hnx hM_schur W hΛ).dist_le_mul x.1 y.1
  refine lemma3_proper_and_admissible X hX U W A B K Uc hUc_mem h0Uc ℱ hℱ_zero hℱ_uc Ω
    hΘ_nonneg hΘ_lip (fun x ↦ steinTerminalCost_nonneg hnx hM_schur W hΛ x.1) hPi_lip
    hα0 hα1.le (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [steinTerminalCost_def]
    have heq : (1 - α) * ((Λ / (1 - α)) *
        weightedInfDist (steinMatrix M) x.1 (minimalRPI M W)) =
        Λ * weightedInfDist (steinMatrix M) x.1 (minimalRPI M W) := by
      field_simp [h1α.ne']
    rw [heq]; exact hΘ_dom x
  · refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨w, -, rfl⟩
    have hproj : (linearProjStep X hX A B x
        (parametricAffinePolicy X U K Uc hUc_mem ⟨0, h0Uc⟩ x) w).1 =
        WithLp.toLp 2 (M *ᵥ x.1.ofLp) + w.1 := by
      rw [linearProjStep_parametricAffine_eq_of_invariant X hX U W A B K Uc hUc_mem hinv]
      ext i
      simp [M, linearNominalStep_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    dsimp only
    rw [hproj, steinTerminalCost_def, steinTerminalCost_def]
    have hstep := weightedInfDist_minimalRPI_step_le hM_schur W x.1 w.2
    have hcoef : 0 ≤ Λ / (1 - α) := div_nonneg hΛ h1α.le
    calc (Λ / (1 - α)) *
          weightedInfDist (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.1.ofLp) + w.1) (minimalRPI M W)
        ≤ (Λ / (1 - α)) *
            (α * weightedInfDist (steinMatrix M) x.1 (minimalRPI M W)) :=
          mul_le_mul_of_nonneg_left hstep hcoef
      _ = α * ((Λ / (1 - α)) * weightedInfDist (steinMatrix M) x.1 (minimalRPI M W)) := by ring

/-- Genuine 2D nilpotent counterexample refuting pointwise-sum descent on non-singleton ambiguity
sets $P = \{\delta_{e_1}, \delta_{e_2}\}$: $\Theta(x, 0) + \max_w \Pi(f(x, Kx, w)) \le \Pi(x)$
holds everywhere on $X = [0, 1]^2$, yet $L(P, \mu_0) + M(F(P, \mu_0)) = 8/5 > 1 = M(P)$. -/
theorem not_lemma3_general_ambiguitySet :
    let X : EuclideanDomain 2 := unitBoxDomain 2
    let hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx y hy a b ha hb hab
      rw [SetLike.mem_coe, mem_unitBoxDomain] at hx hy ⊢
      intro i
      have hxi := hx i; have hyi := hy i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Set.mem_Icc] at hxi hyi ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    let U : EuclideanDomain 1 := boxDomain (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    let W : EuclideanDomain 2 := boxDomain (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    let A : Matrix (Fin 2) (Fin 2) ℝ := nilpotentShift2
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let hUc : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ uc ∈ (U : Set (EuclideanSpace ℝ (Fin 1))),
          WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro x _ uc huc
      rw [SetLike.mem_coe, mem_boxDomain] at huc ⊢
      intro i
      have hm := huc i
      simp only [Pi.add_apply, K, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
      exact hm
    let h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (U : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [SetLike.mem_coe, mem_boxDomain]; intro _; exact ⟨le_rfl, le_rfl⟩
    let h0W : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (W : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [SetLike.mem_coe, mem_boxDomain]; intro _; exact ⟨le_rfl, le_rfl⟩
    let ℱ : AncillaryFamily X U := parametricAffineFamily X U K U hUc
      (closure_interior_boxDomain (n := 2) (a := 0) (b := 1) (fun _ ↦ zero_lt_one))
    let Ω : AmbiguitySet ↥W := diracAmbiguity ⟨0, h0W⟩
    let Θ : ↥X → EuclideanSpace ℝ (Fin 1) → ℝ := fun x _ ↦ (4 / 5 : ℝ) * |x.1 0|
    let piFun : ↥X → ℝ := fun x ↦ (4 / 5 : ℝ) * |x.1 0| + |x.1 1|
    (∀ x : ↥X, Θ x 0 + sSup ((fun w : ↥W ↦
      piFun (linearProjStep X hX A B x
        (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) w)) ''
      (Set.univ : Set ↥W)) ≤ piFun x) ∧
      ¬ IsAdmissibleTerminalCost (linearProjStep X hX A B)
        (lipschitzWith_linearProjStep X hX A B) ℱ Ω
        (linearStageCost K Θ) (linearTerminalCost piFun) := by
  intro X hX U W A B K hUc h0U h0W ℱ Ω Θ piFun
  have hPi_cont : Continuous piFun := by
    dsimp only [piFun]; fun_prop
  have hstep_val : ∀ (x : ↥X) (w : ↥W),
      (linearProjStep X hX A B x (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) w).1 =
        WithLp.toLp 2 ![x.1 1, 0] := by
    intro x w
    have hw0 : w.1 = 0 := by
      ext i
      have hm := (mem_boxDomain _ _ _ w.1).1 w.2 i
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Icc] at hm ⊢
      linarith [hm.1, hm.2]
    have hnom : linearNominalStep A B x.1
        (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x).1 w.1 =
        WithLp.toLp 2 ![x.1 1, 0] := by
      ext i; fin_cases i <;>
        simp [linearNominalStep_apply, A, B, K, hw0, Matrix.mulVec, dotProduct]
    have hmem : WithLp.toLp 2 ![x.1 1, 0] ∈ (X : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hx := (mem_unitBoxDomain x.1).1 x.2
      rw [SetLike.mem_coe, mem_unitBoxDomain]; intro i; fin_cases i
      · exact hx 1
      · exact ⟨le_rfl, zero_le_one⟩
    rw [linearProjStep_apply, hnom, projEuclideanDomain_of_mem X hX hmem]
  refine ⟨fun x ↦ ?_, fun hadm ↦ ?_⟩
  · have himg : ((fun w : ↥W ↦
        piFun (linearProjStep X hX A B x
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) w)) ''
        (Set.univ : Set ↥W)) = {(4 / 5 : ℝ) * |x.1 1|} := by
      ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, rfl⟩
        have hsv := hstep_val x w
        change (4 / 5 : ℝ) * |((linearProjStep X hX A B x
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) w).1) 0| +
          |((linearProjStep X hX A B x
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) w).1) 1| = _
        rw [hsv]
        simp
      · rintro rfl
        refine ⟨⟨0, h0W⟩, ?_⟩
        have hsv := hstep_val x ⟨0, h0W⟩
        change (4 / 5 : ℝ) * |((linearProjStep X hX A B x
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) ⟨0, h0W⟩).1) 0| +
          |((linearProjStep X hX A B x
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ x) ⟨0, h0W⟩).1) 1| = _
        rw [hsv]
        simp
    rw [himg, csSup_singleton]
    simp only [Θ, piFun]; linarith [abs_nonneg (x.1 0), abs_nonneg (x.1 1)]
  · let e₁ : ↥X := ⟨WithLp.toLp 2 ![1, 0],
      (mem_unitBoxDomain _).2 fun i ↦ by fin_cases i <;> norm_num⟩
    let e₂ : ↥X := ⟨WithLp.toLp 2 ![0, 1],
      (mem_unitBoxDomain _).2 fun i ↦ by fin_cases i <;> norm_num⟩
    let P : AmbiguitySet ↥X :=
      singletonAmbiguity (diracProb e₁) ⊔ singletonAmbiguity (diracProb e₂)
    have he1_P : diracProb e₁ ∈ (P : Set (ProbSpace ↥X)) := by
      rw [NonemptyCompacts.coe_sup, coe_singletonAmbiguity]
      exact Or.inl (Set.mem_singleton _)
    have he2_P : diracProb e₂ ∈ (P : Set (ProbSpace ↥X)) := by
      rw [NonemptyCompacts.coe_sup, coe_singletonAmbiguity]
      exact Or.inr (Set.mem_singleton _)
    obtain ⟨μ, hμ, hdesc_P⟩ := hadm.terminal_descent P
    rcases hμ with ⟨uc, rfl⟩
    have huc_zero : uc = ⟨0, h0U⟩ := by
      ext i; rw [Fin.eq_zero i]
      have hm := (mem_boxDomain _ _ _ uc.1).1 uc.2 0
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Icc] at hm ⊢
      linarith [hm.1, hm.2]
    subst huc_zero
    have hL_ge : (4 / 5 : ℝ) ≤
        linearStageCost K Θ P (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩) := by
      rw [linearStageCost_parametricAffine]
      have hcont : Continuous fun x : ↥X ↦ Θ x 0 :=
        continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).abs
      have hle := integral_le_worstCasePerformance hcont he1_P
      rw [integral_diracProb] at hle
      simpa [Θ, e₁] using hle
    have hM_ge : (4 / 5 : ℝ) ≤
        linearTerminalCost piFun
          (ambiguityTransition (linearProjStep X hX A B)
            (lipschitzWith_linearProjStep X hX A B) Ω P
            (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩)) := by
      let w₀ : ↥W := ⟨0, h0W⟩
      have htrans : transitionPhi (linearProjStep X hX A B)
          (lipschitzWith_linearProjStep X hX A B) (diracProb e₂)
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩) (diracProb w₀) = diracProb e₁ := by
        classical
        apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_transitionPhi, toMeasure_diracProb, toMeasure_diracProb, toMeasure_diracProb,
          Measure.dirac_prod_dirac]
        have hm : Measurable (fun xw : ↥X × ↥W ↦
            linearProjStep X hX A B xw.1
              (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ xw.1) xw.2) :=
          measurable_uncurry_f_prod
            (continuous_of_lipschitzWith_triple (lipschitzWith_linearProjStep X hX A B))
            (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩).continuous.measurable
        ext s hs
        rw [Measure.map_apply hm hs, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage hm), Set.indicator_apply, Set.indicator_apply]
        have hstep_e₂ : linearProjStep X hX A B e₂
            (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ e₂) w₀ = e₁ := by
          ext i; rw [hstep_val e₂ w₀]; fin_cases i <;> simp [e₁, e₂]
        change (if linearProjStep X hX A B e₂
            (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩ e₂) w₀ ∈ s then
            (1 : ENNReal) else 0) = if e₁ ∈ s then 1 else 0
        rw [hstep_e₂]
      have hmem_F : diracProb e₁ ∈ (ambiguityTransition (linearProjStep X hX A B)
          (lipschitzWith_linearProjStep X hX A B) Ω P
          (parametricAffinePolicy X U K U hUc ⟨0, h0U⟩) : Set (ProbSpace ↥X)) := by
        rw [SetLike.mem_coe, mem_ambiguityTransition_iff]
        exact ⟨diracProb e₂, he2_P, diracProb w₀, Set.mem_singleton _, htrans⟩
      rw [linearTerminalCost_apply]
      have hle := integral_le_worstCasePerformance hPi_cont hmem_F
      rw [integral_diracProb] at hle
      simpa [piFun, e₁] using hle
    have hMP_le : linearTerminalCost piFun P ≤ 1 := by
      rw [linearTerminalCost_apply, worstCasePerformance_def]
      refine csSup_le (P.nonempty.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [NonemptyCompacts.coe_sup, coe_singletonAmbiguity, coe_singletonAmbiguity,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff] at hp
      dsimp only
      rcases hp with rfl | rfl
      · rw [integral_diracProb]; simp [piFun, e₁]; norm_num
      · rw [integral_diracProb]; simp [piFun, e₂]
    linarith

/-- Hybrid feedback law $\widetilde{\mu}(y)$ switching between $K y$ inside the target region
`Ystar` and $\mu_{\mathrm{MPC}}(y)$ outside `Ystar`. -/
@[expose] def hybridFeedbackLaw {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ystar : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (μMPC : ↥X → ↥U) (y : ↥X) : ↥U := by
  classical
  exact if hy : y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) then
    ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩
  else
    μMPC y

@[simp]
theorem hybridFeedbackLaw_of_mem_target {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ystar : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (μMPC : ↥X → ↥U) {y : ↥X}
    (hy : y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx)))) :
    hybridFeedbackLaw K Ystar hK_mem μMPC y =
      ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ := by
  classical
  simp [hybridFeedbackLaw, hy]

@[simp]
theorem hybridFeedbackLaw_of_notMem_target {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ystar : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (μMPC : ↥X → ↥U) {y : ↥X}
    (hy : y.1 ∉ (Ystar : Set (EuclideanSpace ℝ (Fin nx)))) :
    hybridFeedbackLaw K Ystar hK_mem μMPC y = μMPC y := by
  classical
  simp [hybridFeedbackLaw, hy]

/-- Borel measurability of `hybridFeedbackLaw` whenever `μMPC` is Borel measurable. -/
theorem measurable_hybridFeedbackLaw {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ystar : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    {μMPC : ↥X → ↥U} (hμ : Measurable μMPC) :
    Measurable (hybridFeedbackLaw K Ystar hK_mem μMPC) := by
  classical
  have hY_meas : MeasurableSet {y : ↥X | y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx)))} :=
    Ystar.isCompact.isClosed.measurableSet.preimage continuous_subtype_val.measurable
  have hK_cont : Continuous fun y : ↥X ↦ WithLp.toLp 2 (K *ᵥ y.1.ofLp) := by
    have heq : (fun y : ↥X ↦ WithLp.toLp 2 (K *ᵥ y.1.ofLp)) =
        (fun y : ↥X ↦ (Matrix.toEuclideanLin K).toContinuousLinearMap y.1) := by
      ext y i; simp [Matrix.toLpLin_apply]
    rw [heq]
    exact (Matrix.toEuclideanLin K).toContinuousLinearMap.continuous.comp continuous_subtype_val
  have hamb : Measurable fun y : ↥X ↦ (hybridFeedbackLaw K Ystar hK_mem μMPC y).1 := by
    have heq : (fun y : ↥X ↦ (hybridFeedbackLaw K Ystar hK_mem μMPC y).1) =
        fun y ↦ if y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) then
          WithLp.toLp 2 (K *ᵥ y.1.ofLp) else (μMPC y).1 := by
      ext y; by_cases hy : y.1 ∈ (Ystar : Set (EuclideanSpace ℝ (Fin nx))) <;> simp [hy]
    rw [heq]
    exact Measurable.ite hY_meas hK_cont.measurable
      (continuous_subtype_val.measurable.comp hμ)
  exact hamb.subtype_mk

end StageTerminalCostsAndLemma3

end Papers.arxiv_2206_09085

end
