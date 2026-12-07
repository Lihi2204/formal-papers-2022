module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Rao, Mamta Rani, Adem Kiliçman,
   Pradeep Malik, Mohammad Ayman-Mursaleen, "Blending type Approximations by Kantorovich variant
   of $\alpha$-Schurer operators", arXiv:2208.12740 (v1), https://arxiv.org/abs/2208.12740.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2208_12740.BivariateMoments

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bivariate Degree of Convergence, Partial Moduli, and Weighted Lipschitz Bounds

Partial and full bivariate moduli of continuity, quantitative error estimates via partial
moduli, distance-to-$E$ approximation bounds in the bivariate weighted Lipschitz maximal
space $\mathcal{L}_{\tau,\tau}(E \times E)$, uniform convergence on $[0, 1]^2$ as
$(m_1, m_2) \to (\infty, \infty)$, and convergence of the bivariate polynomial example
$f(y_1, y_2) = y_1^3 y_2^2$. Proved under standard Lean axioms.

## Main declarations
- `partialModulus₁`, `partialModulus₂`, `bivariateModulus` and their nonnegativity,
  monotonicity, subadditivity, and compact-domain vanishing APIs.
- `bivariateSchurerKantorovichPosMap_error_le_two_partialModuli`: quantitative $2(\omega_1 +
  \omega_2)$ error estimate (Theorem 7.1).
- `IsBivariateWeightedLip`, `isBivariateWeightedLip_nonconst_witness`,
  `bivariateSchurerKantorovichPosMap_lip_bound`: bivariate weighted Lipschitz maximal space
  and distance-to-$E$ error rate (repaired Theorem 7.2).
- `tendsto_bivariateSchurerKantorovichPosMap`, `tendsto_exampleBivariatePoly`: uniform
  convergence on $[0, 1]^2$ and the bivariate polynomial example (Figure 3).

## Source correspondence
- `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`):
  Section 7 (Theorem 7.1 at L644–666, Theorem 7.2 at L686–746, Figure 3 example at L748–755).

## Formalization Notes
- Both Theorem 7.1 and Theorem 7.2 are proved on the positivity and convergence domain
  $y \in [0, 1]^2$ rather than $\mathcal{I}^2 = [0, 1 + q_1) \times [0, 1 + q_2)$, and
  Theorem 7.2 is proved for the sharp exponent range $\tau \in [0, 1]$ rather than
  $\tau \in [0, 1 + p]$; counterexamples for the printed range and domain appear in
  `Papers/arxiv_2208_12740/Errata.lean`.
-/

public section

open Filter Set Finset BigOperators MeasureTheory
open scoped Topology

namespace Papers.arxiv_2208_12740

/-! ### Private Helpers -/

private noncomputable def bivariateExt' {q₁ q₂ : ℕ}
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    ℝ × ℝ → ℝ :=
  fun p ↦ g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
    Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)

private lemma continuous_bivariateExt' {q₁ q₂ : ℕ}
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    Continuous (bivariateExt' g) :=
  g.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))

private lemma bivariateExt'_apply_subtype {q₁ q₂ : ℕ}
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ))
    (p : Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))) :
    bivariateExt' g (p.1, p.2) = g p := by
  dsimp [bivariateExt']; congr 1
  exact Prod.ext (Set.projIcc_of_mem (by positivity) p.1.2)
    (Set.projIcc_of_mem (by positivity) p.2.2)

private lemma coe_mem_Icc_add {q : ℕ} (y : Set.Icc (0 : ℝ) 1) :
    (y : ℝ) ∈ Set.Icc (0 : ℝ) (1 + (q : ℝ)) :=
  ⟨y.2.1, by linarith [y.2.2, Nat.cast_nonneg (α := ℝ) q]⟩

private lemma continuous_rpow_pos {rho : ℝ} (hrho : 0 < rho) :
    Continuous fun t : ℝ ↦ t ^ rho :=
  continuous_iff_continuousAt.mpr fun t ↦ Real.continuousAt_rpow_const t rho (Or.inr hrho.le)

/-! ### Partial Moduli of Continuity and Quantitative Error Estimate -/

/-- First-coordinate partial modulus of continuity $\omega_1(g; \delta)$ on $S_1 \times S_2$. -/
noncomputable def partialModulus₁ (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun y₂ ↦ Metric.modulusOfContinuityOn (fun x ↦ g (x, y₂)) S₁ δ) '' S₂)

/-- Definitional equation for `partialModulus₁`. -/
lemma partialModulus₁_def (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) :
    partialModulus₁ g S₁ S₂ δ =
      sSup ((fun y₂ ↦ Metric.modulusOfContinuityOn (fun x ↦ g (x, y₂)) S₁ δ) '' S₂) := by
  unfold partialModulus₁; rfl

/-- Second-coordinate partial modulus of continuity $\omega_2(g; \delta)$ on $S_1 \times S_2$. -/
noncomputable def partialModulus₂ (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun y₁ ↦ Metric.modulusOfContinuityOn (fun y ↦ g (y₁, y)) S₂ δ) '' S₁)

/-- Definitional equation for `partialModulus₂`. -/
lemma partialModulus₂_def (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) :
    partialModulus₂ g S₁ S₂ δ =
      sSup ((fun y₁ ↦ Metric.modulusOfContinuityOn (fun y ↦ g (y₁, y)) S₂ δ) '' S₁) := by
  unfold partialModulus₂; rfl

/-- Full bivariate modulus of continuity $\omega(g; \delta_1, \delta_2)$ on $S_1 \times S_2$. -/
noncomputable def bivariateModulus (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ₁ δ₂ : ℝ) : ℝ :=
  sSup ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |g q.1 - g q.2|) ''
    {q | q.1.1 ∈ S₁ ∧ q.1.2 ∈ S₂ ∧ q.2.1 ∈ S₁ ∧ q.2.2 ∈ S₂ ∧
      |q.1.1 - q.2.1| ≤ max 0 δ₁ ∧ |q.1.2 - q.2.2| ≤ max 0 δ₂})

/-- Definitional equation for `bivariateModulus`. -/
lemma bivariateModulus_def (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ₁ δ₂ : ℝ) :
    bivariateModulus g S₁ S₂ δ₁ δ₂ =
      sSup ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |g q.1 - g q.2|) ''
        {q | q.1.1 ∈ S₁ ∧ q.1.2 ∈ S₂ ∧ q.2.1 ∈ S₁ ∧ q.2.2 ∈ S₂ ∧
          |q.1.1 - q.2.1| ≤ max 0 δ₁ ∧ |q.1.2 - q.2.2| ≤ max 0 δ₂}) := by
  unfold bivariateModulus; rfl

private lemma partialModulus₂_eq_swap (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) :
    partialModulus₂ g S₁ S₂ δ = partialModulus₁ (fun p ↦ g (p.2, p.1)) S₂ S₁ δ := by
  rw [partialModulus₂_def, partialModulus₁_def]

private lemma isBounded_swap {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) :
    Bornology.IsBounded ((fun p : ℝ × ℝ ↦ g (p.2, p.1)) '' (S₂ ×ˢ S₁)) :=
  hg.subset fun _ ⟨p, hp, hr⟩ ↦ ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, hr⟩

private lemma isBounded_slice₁ {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) {y₂ : ℝ} (hy₂ : y₂ ∈ S₂) :
    Bornology.IsBounded ((fun x ↦ g (x, y₂)) '' S₁) :=
  hg.subset fun _ ⟨x, hx, hr⟩ ↦ ⟨(x, y₂), ⟨hx, hy₂⟩, hr⟩

/-- Nonnegativity of `partialModulus₁`. -/
theorem partialModulus₁_nonneg (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) :
    0 ≤ partialModulus₁ g S₁ S₂ δ :=
  partialModulus₁_def g S₁ S₂ δ ▸
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.modulusOfContinuityOn_nonneg _ S₁ δ

/-- Nonnegativity of `partialModulus₂`. -/
theorem partialModulus₂_nonneg (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ : ℝ) :
    0 ≤ partialModulus₂ g S₁ S₂ δ :=
  partialModulus₂_eq_swap g S₁ S₂ δ ▸ partialModulus₁_nonneg _ S₂ S₁ δ

/-- Nonnegativity of `bivariateModulus`. -/
theorem bivariateModulus_nonneg (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ) (δ₁ δ₂ : ℝ) :
    0 ≤ bivariateModulus g S₁ S₂ δ₁ δ₂ :=
  bivariateModulus_def g S₁ S₂ δ₁ δ₂ ▸ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma bddAbove_partialModulus₁ {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) (δ : ℝ) :
    BddAbove ((fun y₂ ↦ Metric.modulusOfContinuityOn (fun x ↦ g (x, y₂)) S₁ δ) '' S₂) := by
  obtain ⟨M, hM⟩ := hg.subset_closedBall 0
  refine ⟨2 * max 0 M, ?_⟩; rintro _ ⟨y₂, hy₂, rfl⟩
  refine (Metric.modulusOfContinuityOn_le_iff (isBounded_slice₁ hg hy₂)
    (by positivity)).mpr fun x₁ hx₁ x₂ hx₂ _ ↦ ?_
  have h1 := (mem_closedBall_zero_iff.mp (hM ⟨(x₁, y₂), ⟨hx₁, hy₂⟩, rfl⟩)).trans (le_max_right 0 M)
  have h2 := (mem_closedBall_zero_iff.mp (hM ⟨(x₂, y₂), ⟨hx₂, hy₂⟩, rfl⟩)).trans (le_max_right 0 M)
  linarith [norm_sub_le (g (x₁, y₂)) (g (x₂, y₂))]

/-- Scale monotonicity of `partialModulus₁` for functions bounded on $S_1 \times S_2$. -/
theorem partialModulus₁_mono {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) : Monotone (partialModulus₁ g S₁ S₂) :=
  fun _ δ₂ hδ ↦ by
    rw [partialModulus₁_def]; refine Real.sSup_le ?_ (partialModulus₁_nonneg g S₁ S₂ δ₂)
    rintro _ ⟨y₂, hy₂, rfl⟩
    exact (Metric.modulusOfContinuityOn_mono (isBounded_slice₁ hg hy₂) hδ).trans
      (le_csSup (bddAbove_partialModulus₁ hg δ₂) ⟨y₂, hy₂, rfl⟩)

/-- Scale monotonicity of `partialModulus₂` for functions bounded on $S_1 \times S_2$. -/
theorem partialModulus₂_mono {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) : Monotone (partialModulus₂ g S₁ S₂) :=
  fun _ _ hδ ↦ by
    rw [partialModulus₂_eq_swap, partialModulus₂_eq_swap]
    exact partialModulus₁_mono (isBounded_swap hg) hδ

private lemma abs_slice₁_le_partialModulus₁ {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) {x₁ x₂ y₂ δ : ℝ}
    (hx₁ : x₁ ∈ S₁) (hx₂ : x₂ ∈ S₁) (hy₂ : y₂ ∈ S₂) (hdx : |x₁ - x₂| ≤ max 0 δ) :
    |g (x₁, y₂) - g (x₂, y₂)| ≤ partialModulus₁ g S₁ S₂ δ := by
  have hs := (Metric.modulusOfContinuityOn_le_iff (isBounded_slice₁ hg hy₂)
    (Metric.modulusOfContinuityOn_nonneg _ S₁ δ)).mp le_rfl x₁ hx₁ x₂ hx₂
    (by simpa [Real.dist_eq] using hdx)
  rw [partialModulus₁_def]
  exact (by simpa [Real.norm_eq_abs] using hs : |g (x₁, y₂) - g (x₂, y₂)| ≤ _).trans
    (le_csSup (bddAbove_partialModulus₁ hg δ) ⟨y₂, hy₂, rfl⟩)

/-- The full bivariate modulus of continuity is bounded above by the sum of the two partial
moduli on any product set $S_1 \times S_2$ on which $g$ is bounded. -/
theorem bivariateModulus_le_add_partialModuli {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hg : Bornology.IsBounded (g '' (S₁ ×ˢ S₂))) (δ₁ δ₂ : ℝ) :
    bivariateModulus g S₁ S₂ δ₁ δ₂ ≤
      partialModulus₁ g S₁ S₂ δ₁ + partialModulus₂ g S₁ S₂ δ₂ := by
  rw [bivariateModulus_def]
  refine Real.sSup_le ?_
    (add_nonneg (partialModulus₁_nonneg g S₁ S₂ δ₁) (partialModulus₂_nonneg g S₁ S₂ δ₂))
  rintro _ ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, ⟨hx₁, hy₁, hx₂, hy₂, hdx, hdy⟩, rfl⟩
  rw [partialModulus₂_eq_swap]
  exact (abs_sub_le (g (x₁, y₁)) (g (x₂, y₁)) (g (x₂, y₂))).trans
    (add_le_add (abs_slice₁_le_partialModulus₁ hg hx₁ hx₂ hy₁ hdx)
      (abs_slice₁_le_partialModulus₁ (isBounded_swap hg) hy₁ hy₂ hx₂ hdy))

/-- Right-limit $\omega_1(g; \delta) \to 0$ as $\delta \to 0^+$ for continuous $g$ on compact
$S_1 \times S_2$. -/
theorem tendsto_partialModulus₁_of_isCompact {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) (hg : ContinuousOn g (S₁ ×ˢ S₂)) :
    Tendsto (partialModulus₁ g S₁ S₂) (𝓝[>] 0) (𝓝 0) := by
  have hbdd := ((hS₁.prod hS₂).image_of_continuousOn hg).isBounded
  have huc := Metric.uniformContinuousOn_iff.mp
    ((hS₁.prod hS₂).uniformContinuousOn_of_continuous hg)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ0 : 0 < δ := hδ_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (partialModulus₁_nonneg g S₁ S₂ δ)]
  have hle : partialModulus₁ g S₁ S₂ δ ≤ ε / 2 := by
    rw [partialModulus₁_def]; refine Real.sSup_le ?_ (half_pos hε).le; rintro _ ⟨y₂, hy₂, rfl⟩
    refine (Metric.modulusOfContinuityOn_le_iff (isBounded_slice₁ hbdd hy₂)
      (half_pos hε).le).mpr fun x₁ hx₁ x₂ hx₂ hdx ↦ ?_
    rw [max_eq_right hδ0.le] at hdx; rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_lt
    have hdist : dist (x₁, y₂) (x₂, y₂) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdx.trans_lt hδ_lt
    simpa [Real.dist_eq, Real.norm_eq_abs] using
      (hδ (x₁, y₂) ⟨hx₁, hy₂⟩ (x₂, y₂) ⟨hx₂, hy₂⟩ hdist).le
  linarith

/-- Right-limit $\omega_2(g; \delta) \to 0$ as $\delta \to 0^+$ for continuous $g$ on compact
$S_1 \times S_2$. -/
theorem tendsto_partialModulus₂_of_isCompact {g : ℝ × ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) (hg : ContinuousOn g (S₁ ×ˢ S₂)) :
    Tendsto (partialModulus₂ g S₁ S₂) (𝓝[>] 0) (𝓝 0) :=
  (show partialModulus₂ g S₁ S₂ = partialModulus₁ (fun p ↦ g (p.2, p.1)) S₂ S₁ by
    ext δ; exact partialModulus₂_eq_swap g S₁ S₂ δ) ▸
    tendsto_partialModulus₁_of_isCompact hS₂ hS₁
      (hg.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)

/-- Quantitative pointwise error estimate for the bivariate Kantorovich $\alpha$-Schurer operator
via the two partial moduli of continuity at the square roots of the second central moments. -/
theorem bivariateSchurerKantorovichPosMap_error_le_two_partialModuli
    {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁) (hN₂ : 2 ≤ m₂ + q₂)
    {lam₁ lam₂ rho : ℝ} (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1)
    (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ))
    (y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    let gExt : ℝ × ℝ → ℝ := fun p ↦
      g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
        Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)
    let δ₁ : ℝ := Real.sqrt (bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.1 - (y.1 : ℝ)) ^ 2) (y.1 : ℝ) (y.2 : ℝ))
    let δ₂ : ℝ := Real.sqrt (bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.2 - (y.2 : ℝ)) ^ 2) (y.1 : ℝ) (y.2 : ℝ))
    |bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g y -
        gExt (y.1, y.2)| ≤
      2 * (partialModulus₁ gExt (Set.Icc 0 (1 + (q₁ : ℝ))) (Set.Icc 0 (1 + (q₂ : ℝ))) δ₁ +
        partialModulus₂ gExt (Set.Icc 0 (1 + (q₁ : ℝ))) (Set.Icc 0 (1 + (q₂ : ℝ))) δ₂) := by
  intro gExt δ₁ δ₂
  let I₁ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)); let I₂ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))
  let L := bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho
  have hL1 : L 1 = 1 := bivariateSchurerKantorovichPosMap_one hN₁ hN₂ hlam₁ hlam₂ hrho
  have hy₁I : (y.1 : ℝ) ∈ I₁ := coe_mem_Icc_add y.1
  have hy₂I : (y.2 : ℝ) ∈ I₂ := coe_mem_Icc_add y.2
  have hδ₁ : 0 < δ₁ := Real.sqrt_pos.mpr <|
    (bivariateSchurerKantorovichOp_eta20_eq_univariate hN₂ ..).symm ▸
      schurerKantorovichOp_centralMoment_two_pos hN₁ hlam₁ hrho y.1.2
  have hδ₂ : 0 < δ₂ := Real.sqrt_pos.mpr <|
    (bivariateSchurerKantorovichOp_eta02_eq_univariate hN₁ ..).symm ▸
      schurerKantorovichOp_centralMoment_two_pos hN₂ hlam₂ hrho y.2.2
  have hbdd : Bornology.IsBounded (gExt '' (I₁ ×ˢ I₂)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuous_bivariateExt' g).continuousOn).isBounded
  let ω₁ : ℝ := partialModulus₁ gExt I₁ I₂ δ₁; let ω₂ : ℝ := partialModulus₂ gExt I₁ I₂ δ₂
  let d₁ : C(I₁ × I₂, ℝ) := ⟨fun p ↦ |(p.1 : ℝ) - (y.1 : ℝ)|, by fun_prop⟩
  let d₂ : C(I₁ × I₂, ℝ) := ⟨fun p ↦ |(p.2 : ℝ) - (y.2 : ℝ)|, by fun_prop⟩
  have hpt : |g - gExt (y.1, y.2) • (1 : C(I₁ × I₂, ℝ))| ≤
      (ω₁ + ω₂) • 1 + (ω₁ / δ₁) • d₁ + (ω₂ / δ₂) • d₂ :=
    ContinuousMap.le_def.mpr fun p ↦ by
      have h1 := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
        (convex_Icc _ _) (isBounded_slice₁ hbdd p.2.2) p.1.2 hy₁I hδ₁
      have hb1 : |gExt (p.1, p.2) - gExt (y.1, p.2)| ≤ (1 + d₁ p / δ₁) * ω₁ := by
        have hm := le_csSup (bddAbove_partialModulus₁ hbdd δ₁) ⟨(p.2 : ℝ), p.2.2, rfl⟩
        rw [← partialModulus₁_def gExt I₁ I₂ δ₁] at hm
        exact (by simpa [d₁, Real.norm_eq_abs] using h1 :
            |gExt (p.1, p.2) - gExt (y.1, p.2)| ≤ _).trans
          (mul_le_mul_of_nonneg_left hm (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hδ₁.le)))
      have h2 := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
        (convex_Icc _ _) (isBounded_slice₁ (isBounded_swap hbdd) hy₁I) p.2.2 hy₂I hδ₂
      have hb2 : |gExt (y.1, p.2) - gExt (y.1, y.2)| ≤ (1 + d₂ p / δ₂) * ω₂ := by
        have hm := le_csSup (bddAbove_partialModulus₁ (isBounded_swap hbdd) δ₂)
          ⟨(y.1 : ℝ), hy₁I, rfl⟩
        rw [← partialModulus₁_def (fun p ↦ gExt (p.2, p.1)) I₂ I₁ δ₂,
          ← partialModulus₂_eq_swap] at hm
        exact (by simpa [d₂, Real.norm_eq_abs] using h2 :
            |gExt (y.1, p.2) - gExt (y.1, y.2)| ≤ _).trans
          (mul_le_mul_of_nonneg_left hm (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hδ₂.le)))
      change |g p - gExt (y.1, y.2) * 1| ≤ (ω₁ + ω₂) * 1 + (ω₁ / δ₁) * d₁ p + (ω₂ / δ₂) * d₂ p
      rw [mul_one, mul_one, ← bivariateExt'_apply_subtype g p]
      change |gExt (p.1, p.2) - gExt (y.1, y.2)| ≤ _
      have := abs_sub_le (gExt (p.1, p.2)) (gExt (y.1, p.2)) (gExt (y.1, y.2))
      linarith [show (1 + d₁ p / δ₁) * ω₁ + (1 + d₂ p / δ₂) * ω₂ =
        ω₁ + ω₂ + ω₁ / δ₁ * d₁ p + ω₂ / δ₂ * d₂ p by ring]
  have hcs : ∀ d : C(I₁ × I₂, ℝ), (L d y) ^ 2 ≤ L (d ^ 2) y := fun d ↦ by
    simpa [hL1] using L.apply_mul_sq_le d 1 y
  have hcs₁ : L d₁ y ≤ δ₁ := Real.le_sqrt_of_sq_le <|
    (bivariateSchurerKantorovichPosMap_of_global m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho
      (fun p ↦ (p.1 - (y.1 : ℝ)) ^ 2) (d₁ ^ 2) (fun p ↦ by simp [d₁, sq_abs]) y) ▸ hcs d₁
  have hcs₂ : L d₂ y ≤ δ₂ := Real.le_sqrt_of_sq_le <|
    (bivariateSchurerKantorovichPosMap_of_global m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho
      (fun p ↦ (p.2 - (y.2 : ℝ)) ^ 2) (d₂ ^ 2) (fun p ↦ by simp [d₂, sq_abs]) y) ▸ hcs d₂
  have hω₁ : 0 ≤ ω₁ := partialModulus₁_nonneg gExt I₁ I₂ δ₁
  have hω₂ : 0 ≤ ω₂ := partialModulus₂_nonneg gExt I₁ I₂ δ₂
  calc
    |L g y - gExt (y.1, y.2)|
        = |L (g - gExt (y.1, y.2) • 1) y| := by rw [map_sub, map_smul, hL1]; simp [smul_eq_mul]
    _ ≤ L ((ω₁ + ω₂) • 1 + (ω₁ / δ₁) • d₁ + (ω₂ / δ₂) • d₂) y :=
          (L.abs_apply_le_apply_abs _ y).trans (L.monotone hpt y)
    _ = (ω₁ + ω₂) + (ω₁ / δ₁) * L d₁ y + (ω₂ / δ₂) * L d₂ y := by
          rw [map_add, map_add, map_smul, map_smul, map_smul, hL1]; simp [smul_eq_mul]
    _ ≤ (ω₁ + ω₂) + (ω₁ / δ₁) * δ₁ + (ω₂ / δ₂) * δ₂ := by gcongr
    _ = 2 * (ω₁ + ω₂) := by rw [div_mul_cancel₀ _ hδ₁.ne', div_mul_cancel₀ _ hδ₂.ne']; ring

/-! ### Bivariate Weighted Lipschitz Maximal Space and Error Rate -/

/-- Weighted bivariate Lipschitz maximal condition on $S_1 \times S_2$ relative to
$E_1 \times E_2$ with constant $M$ and exponent $\tau$. -/
def IsBivariateWeightedLip (M τ : ℝ) (E₁ E₂ S₁ S₂ : Set ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ S₁, ∀ s ∈ S₂, ∀ x₀ ∈ E₁, ∀ y₀ ∈ E₂,
    (1 + t) ^ τ * (1 + s) ^ τ * (1 + x₀) ^ τ * (1 + y₀) ^ τ * |g (t, s) - g (x₀, y₀)| ≤
      M * |t - x₀| ^ τ * |s - y₀| ^ τ

/-- Definitional characterization of `IsBivariateWeightedLip`. -/
lemma isBivariateWeightedLip_def (M τ : ℝ) (E₁ E₂ S₁ S₂ : Set ℝ) (g : ℝ × ℝ → ℝ) :
    IsBivariateWeightedLip M τ E₁ E₂ S₁ S₂ g ↔
      ∀ t ∈ S₁, ∀ s ∈ S₂, ∀ x₀ ∈ E₁, ∀ y₀ ∈ E₂,
        (1 + t) ^ τ * (1 + s) ^ τ * (1 + x₀) ^ τ * (1 + y₀) ^ τ * |g (t, s) - g (x₀, y₀)| ≤
          M * |t - x₀| ^ τ * |s - y₀| ^ τ := by
  unfold IsBivariateWeightedLip; rfl

/-- Non-vacuity witness for `IsBivariateWeightedLip`: for $\tau \in (0, 1]$,
$g(t, s) = t^\tau s^\tau / ((1 + t)^\tau (1 + s)^\tau)$ is continuous on
$[0, 1 + q_1] \times [0, 1 + q_2]$, non-constant, and satisfies `IsBivariateWeightedLip` with
$M = 1$ and $E_1 = E_2 = \{0\}$. -/
theorem isBivariateWeightedLip_nonconst_witness (q₁ q₂ : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    let g : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ τ * p.2 ^ τ / ((1 + p.1) ^ τ * (1 + p.2) ^ τ)
    ContinuousOn g (Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) ×ˢ Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))) ∧
      g (0, 0) ≠ g (1, 1) ∧ IsBivariateWeightedLip 1 τ {0} {0}
        (Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))) (Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))) g := by
  intro g; have hpow := continuous_rpow_pos hτ.1
  refine ⟨((hpow.comp continuous_fst).mul (hpow.comp continuous_snd)).continuousOn.div
      ((hpow.comp (continuous_const.add continuous_fst)).mul
        (hpow.comp (continuous_const.add continuous_snd))).continuousOn fun p hp ↦
      (mul_pos (Real.rpow_pos_of_pos (by linarith [hp.1.1] : (0 : ℝ) < 1 + p.1) τ)
        (Real.rpow_pos_of_pos (by linarith [hp.2.1] : (0 : ℝ) < 1 + p.2) τ)).ne', ?_, ?_⟩
  · have h0 : g (0, 0) = 0 := by simp [g, Real.zero_rpow hτ.1.ne']
    have h1 : 0 < g (1, 1) := by
      have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1) τ
      dsimp [g]; rw [Real.one_rpow, mul_one]; positivity
    linarith
  · rw [isBivariateWeightedLip_def]; intro t ht s hs x₀ hx₀ y₀ hy₀
    rcases Set.mem_singleton_iff.mp hx₀ with rfl; rcases Set.mem_singleton_iff.mp hy₀ with rfl
    have hden := mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t) τ)
      (Real.rpow_pos_of_pos (by linarith [hs.1] : (0 : ℝ) < 1 + s) τ)
    have hgnn : 0 ≤ g (t, s) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1 τ) (Real.rpow_nonneg hs.1 τ)) hden.le
    rw [show g (0, 0) = 0 by simp [g, Real.zero_rpow hτ.1.ne'], sub_zero, sub_zero, sub_zero,
      abs_of_nonneg hgnn, abs_of_nonneg ht.1, abs_of_nonneg hs.1, add_zero, Real.one_rpow,
      mul_one, mul_one, one_mul]
    dsimp [g]; rw [mul_div_cancel₀ _ hden.ne']

private lemma schurerKantorovichOp_abs_rpow_add_le {m q : ℕ} (hN : 2 ≤ m + q)
    {lam rho τ y a : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) :
    0 ≤ schurerKantorovichOp m q lam rho (fun t ↦ |t - y| ^ τ + a) y ∧
      schurerKantorovichOp m q lam rho (fun t ↦ |t - y| ^ τ + a) y ≤
        a + (schurerKantorovichOp m q lam rho (fun t ↦ (t - y) ^ 2) y) ^ (τ / 2) := by
  let L := schurerKantorovichPosMap m q lam rho hlam hrho
  let I : Set ℝ := Set.Icc (0 : ℝ) (1 + (q : ℝ)); let ySub : Set.Icc (0 : ℝ) 1 := ⟨y, hy⟩
  let fL : C(ℝ, ℝ) := ⟨fun t ↦ |t - y| ^ τ + a,
    ((continuous_rpow_pos hτ.1).comp (continuous_abs.comp (by fun_prop))).add continuous_const⟩
  have hfL_eval := schurerKantorovichPosMap_restrict m q lam rho hlam hrho fL ySub
  refine ⟨hfL_eval ▸ L.map_nonneg (ContinuousMap.le_def.mpr fun _ ↦
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) τ) ha) ySub, ?_⟩
  let δsq : ℝ := schurerKantorovichOp m q lam rho (fun t ↦ (t - y) ^ 2) y
  have hδ : 0 < δsq := schurerKantorovichOp_centralMoment_two_pos hN hlam hrho hy
  let c : ℝ := δsq ^ (τ / 2); have hc : 0 < c := Real.rpow_pos_of_pos hδ (τ / 2)
  have hτ_pos : 0 < τ := hτ.1; have h2τ_pos : 0 < 2 - τ := by linarith [hτ.2]
  have hpq : (2 / τ).HolderConjugate (2 / (2 - τ)) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hτ_pos).mpr (by linarith [hτ.2]), by field_simp [hτ_pos.ne', h2τ_pos.ne']; ring⟩
  have hpt : ∀ t : ℝ,
      |t - y| ^ τ + a ≤ (c * (τ / (2 * δsq))) * (t - y) ^ 2 + (a + c * ((2 - τ) / 2)) := fun t ↦ by
    have hyoung := Real.young_inequality_of_nonneg
      (div_nonneg (Real.rpow_nonneg (abs_nonneg (t - y)) τ) hc.le) zero_le_one hpq
    rw [mul_one, Real.one_rpow, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) τ) hc.le,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hδ.le, mul_div_cancel₀ 2 hτ_pos.ne',
      show τ / 2 * (2 / τ) = 1 by field_simp [hτ_pos.ne'], Real.rpow_two, sq_abs,
      Real.rpow_one] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung hc.le
    have hlhs : c * (|t - y| ^ τ / c) = |t - y| ^ τ := mul_div_cancel₀ _ hc.ne'
    have hrhs : c * ((t - y) ^ 2 / δsq / (2 / τ) + 1 / (2 / (2 - τ))) =
        (c * (τ / (2 * δsq))) * (t - y) ^ 2 + c * ((2 - τ) / 2) := by
      field_simp [hδ.ne', hτ_pos.ne', h2τ_pos.ne']
    linarith
  let fSq : C(ℝ, ℝ) := ⟨fun t ↦ (t - y) ^ 2, by fun_prop⟩
  have hmono : L (fL.restrict I) ySub ≤
      L ((c * (τ / (2 * δsq))) • (fSq.restrict I) + (a + c * ((2 - τ) / 2)) • 1) ySub :=
    L.monotone (ContinuousMap.le_def.mpr fun t ↦ by
      simpa [fL, fSq, smul_eq_mul] using hpt t.1) ySub
  rw [hfL_eval, map_add, map_smul, map_smul, schurerKantorovichPosMap_one hN hlam hrho] at hmono
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one] at hmono
  rw [schurerKantorovichPosMap_restrict] at hmono
  exact hmono.trans_eq (by dsimp [fSq]; change _ = a + c; field_simp [hδ.ne']; ring)

private lemma bivariateSchurerKantorovichPosMap_lip_bound_zero
    {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁) (hN₂ : 2 ≤ m₂ + q₂)
    {lam₁ lam₂ rho M : ℝ}
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (hM : 0 ≤ M) {E : Set ℝ} (hE_ne : E.Nonempty)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ))
    (hg : IsBivariateWeightedLip M 0 E E
      (Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))) (Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)))
      (fun p ↦ g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
        Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)))
    (y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    let gExt : ℝ × ℝ → ℝ := fun p ↦
      g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
        Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)
    let d₁ : ℝ := Metric.infDist (y.1 : ℝ) E; let d₂ : ℝ := Metric.infDist (y.2 : ℝ) E
    let δ₁sq : ℝ := bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.1 - (y.1 : ℝ)) ^ 2) (y.1 : ℝ) (y.2 : ℝ)
    let δ₂sq : ℝ := bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.2 - (y.2 : ℝ)) ^ 2) (y.1 : ℝ) (y.2 : ℝ)
    |bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g y -
        gExt (y.1, y.2)| ≤
      M * ((d₁ ^ (0 : ℝ) + δ₁sq ^ ((0 : ℝ) / 2)) * (d₂ ^ (0 : ℝ) + δ₂sq ^ ((0 : ℝ) / 2)) +
        d₁ ^ (0 : ℝ) * d₂ ^ (0 : ℝ)) := by
  intro gExt d₁ d₂ δ₁sq δ₂sq
  obtain ⟨x₀, hx₀⟩ := hE_ne
  let I₁ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))
  let I₂ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))
  let L := bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho
  have hL1 : L 1 = 1 := bivariateSchurerKantorovichPosMap_one hN₁ hN₂ hlam₁ hlam₂ hrho
  have hlip : ∀ t ∈ I₁, ∀ s ∈ I₂, |gExt (t, s) - gExt (x₀, x₀)| ≤ M := fun t ht s hs ↦ by
    have h := (isBivariateWeightedLip_def M 0 E E I₁ I₂ gExt).mp hg t ht s hs x₀ hx₀ x₀ hx₀
    simpa only [Real.rpow_zero, one_mul, mul_one] using h
  have hdom : |g - gExt (y.1, y.2) • (1 : C(I₁ × I₂, ℝ))| ≤ (2 * M) • 1 :=
    ContinuousMap.le_def.mpr fun p ↦ by
      change |g p - gExt (y.1, y.2) * 1| ≤ 2 * M * 1
      have hgp : g p = gExt (p.1, p.2) := by
        dsimp [gExt]; congr 1
        exact Prod.ext (Set.projIcc_of_mem (by positivity) p.1.2).symm
          (Set.projIcc_of_mem (by positivity) p.2.2).symm
      rw [mul_one, mul_one, hgp]
      have h1 := hlip p.1 p.1.2 p.2 p.2.2
      have h2 := hlip y.1 (coe_mem_Icc_add y.1) y.2 (coe_mem_Icc_add y.2)
      have htri := abs_sub_le (gExt (p.1, p.2)) (gExt (x₀, x₀)) (gExt (y.1, y.2))
      rw [abs_sub_comm (gExt (x₀, x₀)) (gExt (y.1, y.2))] at htri
      linarith
  have hle : |L g y - gExt (y.1, y.2)| ≤ 2 * M :=
    calc
      |L g y - gExt (y.1, y.2)|
          = |L (g - gExt (y.1, y.2) • 1) y| := by rw [map_sub, map_smul, hL1]; simp [smul_eq_mul]
      _ ≤ L ((2 * M) • 1) y := (L.abs_apply_le_apply_abs _ y).trans (L.monotone hdom y)
      _ = 2 * M := by rw [map_smul, hL1]; simp [smul_eq_mul]
  rw [zero_div, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero]
  linarith

/-- Distance-to-$E$ approximation bound for the bivariate Kantorovich $\alpha$-Schurer operator
on the bivariate weighted Lipschitz maximal space $\mathcal{L}_{\tau,\tau}(E \times E)$ for
$\tau \in [0, 1]$ and $y \in [0, 1]^2$. -/
theorem bivariateSchurerKantorovichPosMap_lip_bound
    {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁) (hN₂ : 2 ≤ m₂ + q₂)
    {lam₁ lam₂ rho M τ : ℝ}
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (hM : 0 ≤ M) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {E : Set ℝ} (hE_ne : E.Nonempty)
    (hE₁ : E ⊆ Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))) (hE₂ : E ⊆ Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)))
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ))
    (hg : IsBivariateWeightedLip M τ E E
      (Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))) (Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)))
      (fun p ↦ g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
        Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)))
    (y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    let gExt : ℝ × ℝ → ℝ := fun p ↦
      g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
        Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)
    let d₁ : ℝ := Metric.infDist (y.1 : ℝ) E; let d₂ : ℝ := Metric.infDist (y.2 : ℝ) E
    let δ₁sq : ℝ := bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.1 - (y.1 : ℝ)) ^ 2) (y.1 : ℝ) (y.2 : ℝ)
    let δ₂sq : ℝ := bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.2 - (y.2 : ℝ)) ^ 2) (y.1 : ℝ) (y.2 : ℝ)
    |bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g y -
        gExt (y.1, y.2)| ≤
      M * ((d₁ ^ τ + δ₁sq ^ (τ / 2)) * (d₂ ^ τ + δ₂sq ^ (τ / 2)) + d₁ ^ τ * d₂ ^ τ) := by
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · exact bivariateSchurerKantorovichPosMap_lip_bound_zero hN₁ hN₂ hlam₁ hlam₂ hrho hM hE_ne g hg y
  have hτ' : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hτ_pos, hτ.2⟩
  intro gExt d₁ d₂ δ₁sq δ₂sq
  let I₁ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))
  let I₂ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))
  let L := bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho
  have hL1 : L 1 = 1 := bivariateSchurerKantorovichPosMap_one hN₁ hN₂ hlam₁ hlam₂ hrho
  have hy₁I : (y.1 : ℝ) ∈ I₁ := coe_mem_Icc_add y.1
  have hy₂I : (y.2 : ℝ) ∈ I₂ := coe_mem_Icc_add y.2
  have hδ₁_nn : 0 ≤ δ₁sq := by
    dsimp [δ₁sq]; rw [bivariateSchurerKantorovichOp_eta20_eq_univariate hN₂]
    exact (schurerKantorovichOp_centralMoment_two_pos hN₁ hlam₁ hrho y.1.2).le
  have hpow := continuous_rpow_pos hτ'.1
  have hlip : ∀ t ∈ I₁, ∀ s ∈ I₂, ∀ x₀ ∈ E, ∀ y₀ ∈ E,
      |gExt (t, s) - gExt (x₀, y₀)| ≤ M * |t - x₀| ^ τ * |s - y₀| ^ τ :=
    fun t ht s hs x₀ hx₀ y₀ hy₀ ↦
    ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith [ht.1]) hτ'.1.le)
          (Real.one_le_rpow (by linarith [hs.1]) hτ'.1.le))
        (Real.one_le_rpow (by linarith [(hE₁ hx₀).1]) hτ'.1.le))
        (Real.one_le_rpow (by linarith [(hE₂ hy₀).1]) hτ'.1.le)) (abs_nonneg _))).trans
      ((isBivariateWeightedLip_def M τ E E I₁ I₂ gExt).mp hg t ht s hs x₀ hx₀ y₀ hy₀)
  have hpointwise : ∀ x₀ ∈ E, ∀ y₀ ∈ E, |L g y - gExt (y.1, y.2)| ≤
      M * ((|(y.1 : ℝ) - x₀| ^ τ + δ₁sq ^ (τ / 2)) * (|(y.2 : ℝ) - y₀| ^ τ + δ₂sq ^ (τ / 2)) +
        |(y.1 : ℝ) - x₀| ^ τ * |(y.2 : ℝ) - y₀| ^ τ) := fun x₀ hx₀ y₀ hy₀ ↦ by
    let a₁ : ℝ := |(y.1 : ℝ) - x₀| ^ τ; let a₂ : ℝ := |(y.2 : ℝ) - y₀| ^ τ
    have ha₁ : 0 ≤ a₁ := Real.rpow_nonneg (abs_nonneg _) τ
    have ha₂ : 0 ≤ a₂ := Real.rpow_nonneg (abs_nonneg _) τ
    let u₁ : C(I₁ × I₂, ℝ) := ⟨fun p ↦ |(p.1 : ℝ) - (y.1 : ℝ)| ^ τ,
      hpow.comp (continuous_abs.comp
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const))⟩
    let u₂ : C(I₁ × I₂, ℝ) := ⟨fun p ↦ |(p.2 : ℝ) - (y.2 : ℝ)| ^ τ,
      hpow.comp (continuous_abs.comp
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
    let hsep : C(I₁ × I₂, ℝ) := (u₁ + a₁ • 1) * (u₂ + a₂ • 1)
    have hdom : |g - gExt (y.1, y.2) • (1 : C(I₁ × I₂, ℝ))| ≤ M • (hsep + (a₁ * a₂) • 1) :=
      ContinuousMap.le_def.mpr fun p ↦ by
        have ht1 : |(p.1 : ℝ) - x₀| ^ τ ≤ u₁ p + a₁ :=
          (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le (p.1 : ℝ) (y.1 : ℝ) x₀) hτ'.1.le).trans
            (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hτ'.1.le hτ'.2)
        have ht2 : |(p.2 : ℝ) - y₀| ^ τ ≤ u₂ p + a₂ :=
          (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le (p.2 : ℝ) (y.2 : ℝ) y₀) hτ'.1.le).trans
            (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hτ'.1.le hτ'.2)
        have hprod := mul_le_mul ht1 ht2 (Real.rpow_nonneg (abs_nonneg _) τ)
          (add_nonneg (Real.rpow_nonneg (abs_nonneg _) τ) ha₁)
        have h1 := hlip p.1 p.1.2 p.2 p.2.2 x₀ hx₀ y₀ hy₀
        have h2 := hlip y.1 hy₁I y.2 hy₂I x₀ hx₀ y₀ hy₀
        change |g p - gExt (y.1, y.2) * 1| ≤
          M * ((u₁ p + a₁ * 1) * (u₂ p + a₂ * 1) + a₁ * a₂ * 1)
        rw [mul_one, mul_one, mul_one, mul_one, ← bivariateExt'_apply_subtype g p]
        change |gExt (p.1, p.2) - gExt (y.1, y.2)| ≤ _
        have htri := abs_sub_le (gExt (p.1, p.2)) (gExt (x₀, y₀)) (gExt (y.1, y.2))
        rw [abs_sub_comm (gExt (x₀, y₀)) (gExt (y.1, y.2))] at htri
        have hM1 : M * |(p.1 : ℝ) - x₀| ^ τ * |(p.2 : ℝ) - y₀| ^ τ ≤
            M * ((u₁ p + a₁) * (u₂ p + a₂)) := by
          rw [mul_assoc M]; exact mul_le_mul_of_nonneg_left hprod hM
        have hM2 : M * |(y.1 : ℝ) - x₀| ^ τ * |(y.2 : ℝ) - y₀| ^ τ = M * (a₁ * a₂) := by
          dsimp [a₁, a₂]; ring
        linarith
    have hK₁ := (bivariateSchurerKantorovichOp_eta20_eq_univariate hN₂ lam₁ lam₂ rho (y.1 : ℝ)
      (y.2 : ℝ)) ▸ schurerKantorovichOp_abs_rpow_add_le hN₁ hlam₁ hrho hτ' y.1.2 ha₁
    have hK₂ := (bivariateSchurerKantorovichOp_eta02_eq_univariate hN₁ lam₁ lam₂ rho (y.1 : ℝ)
      (y.2 : ℝ)) ▸ schurerKantorovichOp_abs_rpow_add_le hN₂ hlam₂ hrho hτ' y.2.2 ha₂
    have hsep_le : L hsep y ≤ (a₁ + δ₁sq ^ (τ / 2)) * (a₂ + δ₂sq ^ (τ / 2)) := by
      rw [bivariateSchurerKantorovichPosMap_of_global m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho
            (fun p ↦ (|p.1 - (y.1 : ℝ)| ^ τ + a₁) * (|p.2 - (y.2 : ℝ)| ^ τ + a₂)) hsep
            (fun p ↦ by simp [hsep, u₁, u₂, smul_eq_mul]) y,
          bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho
            (fun t ↦ |t - (y.1 : ℝ)| ^ τ + a₁) (fun s ↦ |s - (y.2 : ℝ)| ^ τ + a₂)]
      exact mul_le_mul hK₁.2 hK₂.2 hK₂.1 (add_nonneg ha₁ (Real.rpow_nonneg hδ₁_nn _))
    calc
      |L g y - gExt (y.1, y.2)|
          = |L (g - gExt (y.1, y.2) • 1) y| := by rw [map_sub, map_smul, hL1]; simp [smul_eq_mul]
      _ ≤ L (M • (hsep + (a₁ * a₂) • 1)) y :=
            (L.abs_apply_le_apply_abs _ y).trans (L.monotone hdom y)
      _ = M * (L hsep y + a₁ * a₂) := by
            rw [map_smul, map_add, map_smul, hL1]; simp [smul_eq_mul]; ring
      _ ≤ M * ((a₁ + δ₁sq ^ (τ / 2)) * (a₂ + δ₂sq ^ (τ / 2)) + a₁ * a₂) := by gcongr
  let Φ : ℝ × ℝ → ℝ := fun r ↦
    M * ((r.1 ^ τ + δ₁sq ^ (τ / 2)) * (r.2 ^ τ + δ₂sq ^ (τ / 2)) + r.1 ^ τ * r.2 ^ τ)
  have hΦ_cont : Continuous Φ := continuous_const.mul
    ((((hpow.comp continuous_fst).add continuous_const).mul
      ((hpow.comp continuous_snd).add continuous_const)).add
      ((hpow.comp continuous_fst).mul (hpow.comp continuous_snd)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hη, hΦ_lt⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := (d₁, d₂))) ε hε
  obtain ⟨x₀, hx₀, hx₀_lt⟩ := (Metric.infDist_lt_iff hE_ne).mp (lt_add_of_pos_right d₁ hη)
  obtain ⟨y₀, hy₀, hy₀_lt⟩ := (Metric.infDist_lt_iff hE_ne).mp (lt_add_of_pos_right d₂ hη)
  have hx₀_ge : d₁ ≤ dist (y.1 : ℝ) x₀ := Metric.infDist_le_dist_of_mem hx₀
  have hy₀_ge : d₂ ≤ dist (y.2 : ℝ) y₀ := Metric.infDist_le_dist_of_mem hy₀
  have hdist_lt : dist (|(y.1 : ℝ) - x₀|, |(y.2 : ℝ) - y₀|) (d₁, d₂) < η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    rw [Real.dist_eq] at hx₀_lt hy₀_lt hx₀_ge hy₀_ge
    constructor <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  have hΦ_close := hΦ_lt hdist_lt; rw [Real.dist_eq] at hΦ_close
  exact (hpointwise x₀ hx₀ y₀ hy₀).trans (by linarith [(abs_sub_le_iff.mp hΦ_close.le).1])

/-! ### Uniform Convergence and Bivariate Polynomial Example -/

/-- Uniform convergence on $[0, 1]^2$ for the bivariate Kantorovich $\alpha$-Schurer operators
$K_{m_1,m_2,q_1,q_2}^{\rho,\lambda_1,\lambda_2}(g)$ as $(m_1, m_2) \to (\infty, \infty)$ for
any continuous $g \in C([0, 1 + q_1] \times [0, 1 + q_2], \mathbb{R})$. -/
theorem tendsto_bivariateSchurerKantorovichPosMap_prod (q₁ q₂ : ℕ) {lam₁ lam₂ rho : ℝ}
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    Tendsto (fun m : ℕ × ℕ ↦
        bivariateSchurerKantorovichPosMap m.1 m.2 q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g)
      (atTop ×ˢ atTop)
      (𝓝 ⟨fun y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        g (⟨y.1.1, y.1.2.1, by linarith [y.1.2.2, Nat.cast_nonneg (α := ℝ) q₁]⟩,
          ⟨y.2.1, y.2.2.1, by linarith [y.2.2.2, Nat.cast_nonneg (α := ℝ) q₂]⟩),
        g.continuous.comp ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩) := by
  let I₁ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₁ : ℝ))
  let I₂ : Set ℝ := Set.Icc (0 : ℝ) (1 + (q₂ : ℝ))
  let gExt : ℝ × ℝ → ℝ := bivariateExt' g
  have hbdd : Bornology.IsBounded (gExt '' (I₁ ×ˢ I₂)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuous_bivariateExt' g).continuousOn).isBounded
  let B (q m : ℕ) : ℝ :=
    Real.sqrt ((((m : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((m : ℝ) + 1) ^ 2)
  have hB : ∀ q : ℕ, Tendsto (B q) atTop (𝓝[>] 0) := fun q ↦ by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m ↦ Real.sqrt_pos.mpr (by positivity))
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfrac : Tendsto (fun m : ℕ ↦
        (((m : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hrew : (fun m : ℕ ↦
          (((m : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((m : ℝ) + 1) ^ 2) =
          fun m : ℕ ↦ (1 / 4) * ((m : ℝ) + 1)⁻¹ +
            (((q : ℝ) + 1) / 4 + ((q : ℝ) + 2) ^ 2 + 1) * (((m : ℝ) + 1)⁻¹) ^ 2 := by
        ext m; have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]; ring
      rw [hrew]; simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
        (hinv.const_mul (1 / 4)).add
          ((hinv.pow 2).const_mul (((q : ℝ) + 1) / 4 + ((q : ℝ) + 2) ^ 2 + 1))
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hfrac
  have hlim_rhs : Tendsto (fun m : ℕ × ℕ ↦
      2 * (partialModulus₁ gExt I₁ I₂ (B q₁ m.1) + partialModulus₂ gExt I₁ I₂ (B q₂ m.2)))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ × ℕ ↦ partialModulus₁ gExt I₁ I₂ (B q₁ m.1))
        (atTop ×ˢ atTop) (𝓝 0) :=
      ((tendsto_partialModulus₁_of_isCompact (S₁ := I₁) (S₂ := I₂) isCompact_Icc isCompact_Icc
        (continuous_bivariateExt' g).continuousOn).comp (hB q₁)).comp tendsto_fst
    have h2 : Tendsto (fun m : ℕ × ℕ ↦ partialModulus₂ gExt I₁ I₂ (B q₂ m.2))
        (atTop ×ˢ atTop) (𝓝 0) :=
      ((tendsto_partialModulus₂_of_isCompact (S₁ := I₁) (S₂ := I₂) isCompact_Icc isCompact_Icc
        (continuous_bivariateExt' g).continuousOn).comp (hB q₂)).comp tendsto_snd
    simpa using (h1.add h2).const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
  have hev : ∀ᶠ m : ℕ × ℕ in atTop ×ˢ atTop, 2 ≤ m.1 ∧ 2 ≤ m.2 :=
    (eventually_ge_atTop 2).prod_mk (eventually_ge_atTop 2)
  filter_upwards [hev] with m hm
  have hN₁ : 2 ≤ m.1 + q₁ := by omega
  have hN₂ : 2 ≤ m.2 + q₂ := by omega
  refine (ContinuousMap.norm_le _ (mul_nonneg zero_le_two
    (add_nonneg (partialModulus₁_nonneg _ _ _ _) (partialModulus₂_nonneg _ _ _ _)))).mpr fun y ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  change |bivariateSchurerKantorovichPosMap m.1 m.2 q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g y -
      g (⟨y.1.1, coe_mem_Icc_add y.1⟩, ⟨y.2.1, coe_mem_Icc_add y.2⟩)| ≤ _
  rw [← bivariateExt'_apply_subtype g
    (⟨y.1.1, coe_mem_Icc_add y.1⟩, ⟨y.2.1, coe_mem_Icc_add y.2⟩)]
  exact (bivariateSchurerKantorovichPosMap_error_le_two_partialModuli
      hN₁ hN₂ hlam₁ hlam₂ hrho g y).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (partialModulus₁_mono hbdd <| Real.sqrt_le_sqrt <|
        (bivariateSchurerKantorovichOp_eta20_eq_univariate hN₂ ..).symm ▸
          schurerKantorovichOp_centralMoment_two_le hN₁ hlam₁ hrho y.1.2)
      (partialModulus₂_mono hbdd <| Real.sqrt_le_sqrt <|
        (bivariateSchurerKantorovichOp_eta02_eq_univariate hN₁ ..).symm ▸
          schurerKantorovichOp_centralMoment_two_le hN₂ hlam₂ hrho y.2.2)) zero_le_two)

/-- Diagonal uniform convergence on $[0, 1]^2$ for $K_{m,m,q_1,q_2}^{\rho,\lambda_1,\lambda_2}(g)$
as $m \to \infty$ for any continuous $g \in C([0, 1 + q_1] \times [0, 1 + q_2], \mathbb{R})$. -/
theorem tendsto_bivariateSchurerKantorovichPosMap (q₁ q₂ : ℕ) {lam₁ lam₂ rho : ℝ}
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    Tendsto (fun m : ℕ ↦
        bivariateSchurerKantorovichPosMap m m q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g) atTop
      (𝓝 ⟨fun y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        g (⟨y.1.1, y.1.2.1, by linarith [y.1.2.2, Nat.cast_nonneg (α := ℝ) q₁]⟩,
          ⟨y.2.1, y.2.2.1, by linarith [y.2.2.2, Nat.cast_nonneg (α := ℝ) q₂]⟩),
        g.continuous.comp ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩) :=
  (tendsto_bivariateSchurerKantorovichPosMap_prod q₁ q₂ hlam₁ hlam₂ hrho g).comp
    (tendsto_id.prodMk tendsto_id)

/-- Uniform convergence on $[0, 1]^2$ for $f(y_1, y_2) = y_1^3 y_2^2$ with parameters
$q_1 = q_2 = 5$, $\lambda_1 = \lambda_2 = 1/2$, and $\rho = 9/10$ as $m_1 = m_2 = m \to \infty$. -/
theorem tendsto_exampleBivariatePoly :
    Tendsto (fun m : ℕ ↦
        bivariateSchurerKantorovichPosMap m m 5 5 (1 / 2) (1 / 2) (9 / 10)
          (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
          ⟨fun p ↦ (p.1 : ℝ) ^ 3 * (p.2 : ℝ) ^ 2, by fun_prop⟩) atTop
      (𝓝 ⟨fun y ↦ (y.1 : ℝ) ^ 3 * (y.2 : ℝ) ^ 2, by fun_prop⟩) :=
  tendsto_bivariateSchurerKantorovichPosMap 5 5
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
    ⟨fun p ↦ (p.1 : ℝ) ^ 3 * (p.2 : ℝ) ^ 2, by fun_prop⟩

end Papers.arxiv_2208_12740
