module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María F. Natale,
   José A. Semitiel, and Domingo A. Tarzia, "Explicit solution for non-classical one-phase Stefan
   problem with variable thermal coefficients and two different heat source terms",
   arXiv:2201.04436 (v1), https://arxiv.org/abs/2201.04436. Original paper copyright (c) 2022
   Julieta Bollati, María F. Natale, José A. Semitiel, and Domingo A. Tarzia, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2201_04436.StefanProblem

/-!
# One-Phase Stefan Problem with a Similarity-Type Heat Source

Explicit similarity theory, characteristic-root existence and uniqueness, Kirchhoff integral
representation, boundary regularity analysis, temperature bounds, and exponential-source
specialization for the doubly nonlinear one-phase Stefan problem driven by a similarity-type heat
source $H_1(x, t) = \frac{\rho l}{t} \beta\left(\frac{x}{2 a \sqrt{t}}\right)$, following Section 2
of Bollati, Natale, Semitiel, and Tarzia (`arXiv:2201.04436v1`).

## Main declarations

- **Similarity-type heat source and PDE–ODE reduction**:
  - `PDE.similarityHeatSource`, `PDE.similaritySourceODERhs`: similarity-type heat source
    $H_1(x, t) = \frac{\rho l}{t} \beta(\eta(x, t))$ and reduced ODE right-hand side
    $\eta \mapsto \frac{4}{\mathrm{Ste}} \beta(\eta)$.
  - `PDE.isOnePhaseStefanSol_similaritySource_iff`: bidirectional equivalence between classical
    similarity solutions of the one-phase Stefan PDE with source $H_1$ and solutions of the reduced
    nonlinear boundary-value ODE problem on $[0, \lambda]$.
- **Admissibility hypothesis $H_\beta$, characteristic function $\varphi_1$, and Kirchhoff
  reduction**:
  - `PDE.IsAdmissibleSimilaritySource`: admissibility hypothesis $H_\beta$ requiring $\beta$ to be
    integrable on $(0, \varepsilon)$ for all $\varepsilon > 0$ and $\beta(\eta) e^{\eta^2}$ to be
    integrable on $(M, +\infty)$ for all $M > 0$, together with local and half-line integrability
    lemmas `PDE.IsAdmissibleSimilaritySource.intervalIntegrable_mul_exp` and
    `PDE.IsAdmissibleSimilaritySource.integrableOn_Ioi_mul_exp`.
  - `PDE.similaritySourceCharFn`, `PDE.similaritySourcePsi`: characteristic function $\varphi_1(x)$
    and Kirchhoff right-hand side $\Psi_1(\eta)$.
  - `PDE.IsReducedStefanODESol.similaritySource_derivWithin_zero`,
    `PDE.isReducedStefanODESol_similaritySource_iff`,
    `PDE.not_literal_similaritySource_kirchhoff_eq`: initial-slope identity, bidirectional
    ODE–functional equivalence, and refutation of the sign typo in the paper's Kirchhoff integral
    formula.
- **Monotonicity of $\varphi_1$, unique root $\lambda$, explicit profile $y$, and regularity**:
  - `PDE.strictMonoOn_similaritySourceCharFn`, `PDE.tendsto_similaritySourceCharFn_atTop`,
    `PDE.similaritySourceLambda`, `PDE.existsUnique_similaritySourceLambda`: strict monotonicity
    and coercivity of $\varphi_1$ on $[0, \infty)$ and existence/uniqueness of the root
    $\lambda > 0$.
  - `PDE.similaritySourceProfile`, `PDE.exists_unique_similaritySource_functional_sol`,
    `PDE.contDiffOn_infty_similaritySourceProfile_Ico`,
    `PDE.contDiffOn_infty_similaritySourceProfile_nat`,
    `PDE.not_contDiffOn_two_similaritySourceProfile_zero_half`,
    `PDE.not_contDiffOn_infty_similaritySourceProfile_zero_half`: explicit profile
    $y(\eta) = \Phi^{-1}(\Psi_1(\eta))$, sharp $C^1[0, \lambda]$ and $C^\infty[0, \lambda)$
    regularity for arbitrary $p > 0$, $C^\infty[0, \lambda]$ smoothness for natural exponents, and
    refutation of $C^2[0, \lambda]$ / $C^\infty[0, \lambda]$ regularity at $p = 1 / 2$.
- **Main PDE existence, uniqueness, temperature bounds, and exponential specialization**:
  - `PDE.isOnePhaseStefanSol_similaritySourceProfile`,
    `PDE.exists_unique_similaritySource_stefan_sol`: existence and uniqueness of the classical
    similarity solution $(\theta, s)$ for general nonnegative similarity sources.
  - `PDE.similaritySourceProfile_mem_Icc`, `PDE.similaritySourceProfile_mem_Ioo`,
    `PDE.similaritySource_temp_bounds`: profile bounds $0 \le y(\eta) \le 1$ and strict interior
    temperature bounds $\theta_f < \theta(x, t) < \theta_0$.
  - `PDE.expSimilarityBeta`, `PDE.expSimilarityCharFn`, `PDE.expSimilarityPsi`,
    `PDE.exists_unique_expSimilarity_stefan_sol`, `PDE.expSimilarityProfile_one_eq_sqrt`,
    `PDE.contDiffOn_infty_expSimilarityProfile_Ico`,
    `PDE.not_literal_expSimilarity_char_eq`,
    `PDE.exists_concrete_expSimilarity_stefan_witness`,
    `PDE.exists_concrete_smooth_expSimilarity_stefan_witness`: closed-form exponential source
    $\beta(\eta) = \frac{1}{2} e^{-\eta^2}$, explicit $p = 1$ quadratic formula, sign-typo
    counterexample, and non-degenerate physical parameter instantiations.

## Source correspondence

- Section 1 (1.11) and Section 2.1 (2.1)–(2.6):
  `PDE.similarityHeatSource`, `PDE.similaritySourceODERhs`,
  `PDE.isOnePhaseStefanSol_similaritySource_iff`.
- Section 2.1, hypothesis $H_\beta$ (`main.tex:187`): `PDE.IsAdmissibleSimilaritySource`,
  `PDE.IsAdmissibleSimilaritySource.intervalIntegrable_mul_exp`,
  `PDE.IsAdmissibleSimilaritySource.integrableOn_Ioi_mul_exp`.
- Section 2.1, Lemma 2.1 (`main.tex:203–265`) and Equations (2.7), (2.8), (2.12):
  `PDE.similaritySourceCharFn`, `PDE.similaritySourcePsi`,
  `PDE.IsReducedStefanODESol.similaritySource_derivWithin_zero`,
  `PDE.isReducedStefanODESol_similaritySource_iff`,
  `PDE.not_literal_similaritySource_kirchhoff_eq`.
- Section 2.1, Lemma 2.2 (`main.tex:269–299`): `PDE.strictMonoOn_similaritySourceCharFn`,
  `PDE.tendsto_similaritySourceCharFn_atTop`, `PDE.similaritySourceLambda`,
  `PDE.existsUnique_similaritySourceLambda`, `PDE.similaritySourceProfile`,
  `PDE.exists_unique_similaritySource_functional_sol`,
  `PDE.contDiffOn_infty_similaritySourceProfile_Ico`,
  `PDE.contDiffOn_infty_similaritySourceProfile_nat`,
  `PDE.not_contDiffOn_two_similaritySourceProfile_zero_half`.
- Section 2.1, Theorem 2.3 (`main.tex:303–305`) and Remark 2.4 (`main.tex:308–315`):
  `PDE.isOnePhaseStefanSol_similaritySourceProfile`,
  `PDE.exists_unique_similaritySource_stefan_sol`, `PDE.similaritySourceProfile_mem_Icc`,
  `PDE.similaritySourceProfile_mem_Ioo`, `PDE.similaritySource_temp_bounds`.
- Section 2.2, Theorem 2.5 (`main.tex:322–335`), Equations (2.16)–(2.17), and Remark 2.6
  (`main.tex:337–343`): `PDE.expSimilarityBeta`, `PDE.expSimilarityCharFn`,
  `PDE.expSimilarityPsi`, `PDE.exists_unique_expSimilarity_stefan_sol`,
  `PDE.expSimilarityProfile_one_eq_sqrt`, `PDE.contDiffOn_infty_expSimilarityProfile_Ico`,
  `PDE.not_literal_expSimilarity_char_eq`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2201_04436.PDE

/-! ### 1. Similarity-type heat source $H_1$ and bidirectional PDE–ODE reduction -/

/-- Similarity-type heat source
$H_1(x, t) = \frac{\rho l}{t} \beta\left(\frac{x}{2 a \sqrt{t}}\right)$
for a dimensionless source profile $\beta : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def similarityHeatSource (ρ l a : ℝ) (β : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (ρ * l / t) * β (similarityEta a x t)
theorem similarityHeatSource_def (ρ l a : ℝ) (β : ℝ → ℝ) (x t : ℝ) :
    similarityHeatSource ρ l a β x t = (ρ * l / t) * β (similarityEta a x t) := rfl
@[simp, grind =]
theorem similarityHeatSource_apply (ρ l a : ℝ) (β : ℝ → ℝ) (x t : ℝ) :
    similarityHeatSource ρ l a β x t = (ρ * l / t) * β (similarityEta a x t) := rfl

/-- Reduced ODE right-hand side $\mathrm{rhs}(\eta) = \frac{4}{\mathrm{Ste}} \beta(\eta)$
corresponding to the similarity-type heat source $H_1$. -/
@[expose] def similaritySourceODERhs (Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) : ℝ := (4 / Ste) * β η
theorem similaritySourceODERhs_def (Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) :
    similaritySourceODERhs Ste β η = (4 / Ste) * β η := rfl
@[simp, grind =]
theorem similaritySourceODERhs_apply (Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) :
    similaritySourceODERhs Ste β η = (4 / Ste) * β η := rfl

/-- Bidirectional similarity reduction for the similarity-type heat source $H_1$: for
$\rho, l, k_0, c_0 > 0$, $\theta_f < \theta_0$, $\lambda > 0$, and $y \in C^1([0, \lambda])$, the
similarity pair $(\theta, s)$ solves `IsOnePhaseStefanSol` with source
`similarityHeatSource ρ l a β` if and only if $y$ solves `IsReducedStefanODESol` with right-hand
side `similaritySourceODERhs Ste β`, where $a = \sqrt{k_0 / (\rho c_0)}$ and
$\mathrm{Ste} = c_0 (\theta_0 - \theta_f) / l$. -/
theorem isOnePhaseStefanSol_similaritySource_iff
    {ρ l k₀ c₀ θf θ₀ δ p lam : ℝ} {β y : ℝ → ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hlam : 0 < lam) (hy : ContDiffOn ℝ 1 y (Set.Icc 0 lam)) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (similarityHeatSource ρ l a β)
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) ↔
    IsReducedStefanODESol δ p Ste lam (similaritySourceODERhs Ste β) y := by
  dsimp only
  have hθ_sub : 0 < θ₀ - θf := sub_pos.mpr hθ
  refine isOnePhaseStefanSol_similarity_iff hρ hl hk₀ hc₀ hθ hlam hy fun t ht x _ ↦ ?_
  rw [similarityHeatSource_def, similaritySourceODERhs_def, stefanNumber_def]
  field_simp [hρ.ne', hl.ne', hc₀.ne', hθ_sub.ne', ht.ne']

/-! ### 2. Hypothesis $H_\beta$, characteristic function $\varphi_1$, and Kirchhoff reduction -/

/-- Admissibility hypothesis $H_\beta$ on the similarity source profile $\beta$: $\beta$ is
integrable on $(0, \varepsilon)$ for all $\varepsilon > 0$, and
$\eta \mapsto \beta(\eta) e^{\eta^2}$ is integrable on $(M, +\infty)$ for all $M > 0$. -/
@[expose] def IsAdmissibleSimilaritySource (β : ℝ → ℝ) : Prop :=
  (∀ ε > 0, IntegrableOn β (Set.Ioo 0 ε) MeasureTheory.volume) ∧
  (∀ M > 0, IntegrableOn (fun η ↦ β η * Real.exp (η ^ 2)) (Set.Ioi M) MeasureTheory.volume)
theorem isAdmissibleSimilaritySource_def (β : ℝ → ℝ) :
    IsAdmissibleSimilaritySource β ↔
      (∀ ε > 0, IntegrableOn β (Set.Ioo 0 ε) MeasureTheory.volume) ∧
      (∀ M > 0, IntegrableOn (fun η ↦ β η * Real.exp (η ^ 2)) (Set.Ioi M) MeasureTheory.volume) :=
  Iff.rfl
@[simp, grind =]
theorem isAdmissibleSimilaritySource_iff (β : ℝ → ℝ) :
    IsAdmissibleSimilaritySource β ↔
      (∀ ε > 0, IntegrableOn β (Set.Ioo 0 ε) MeasureTheory.volume) ∧
      (∀ M > 0, IntegrableOn (fun η ↦ β η * Real.exp (η ^ 2)) (Set.Ioi M) MeasureTheory.volume) :=
  Iff.rfl

namespace IsAdmissibleSimilaritySource
variable {β : ℝ → ℝ}

/-- Under $H_\beta$, $\eta \mapsto \beta(\eta) e^{\eta^2}$ is `IntervalIntegrable` on $[0, x]$
for every $x \ge 0$. -/
theorem intervalIntegrable_mul_exp (hβ : IsAdmissibleSimilaritySource β) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun η ↦ β η * Real.exp (η ^ 2)) MeasureTheory.volume 0 x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact IntervalIntegrable.refl
  · have hioc : IntegrableOn β (Set.Ioc 0 x) MeasureTheory.volume := by
      have hunion : Set.Ioc 0 x = Set.Ioo 0 x ∪ {x} := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        exact ⟨fun ⟨h0, hle⟩ ↦ (lt_or_eq_of_le hle).imp (fun h ↦ ⟨h0, h⟩) id,
          fun h ↦ h.elim (fun ⟨h0, hlt⟩ ↦ ⟨h0, hlt.le⟩) fun h ↦ by subst h; exact ⟨hx_pos, le_rfl⟩⟩
      rw [hunion]
      exact (hβ.1 x hx_pos).union (integrableOn_singleton (x := x) (hx := by simp) (hfx := by simp))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hioc
    exact (hint.continuousOn_mul
      (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (η ^ 2)).continuousOn).congr
      fun η _ ↦ mul_comm _ _

/-- Under $H_\beta$, $\eta \mapsto \beta(\eta) e^{\eta^2}$ is integrable on the whole open half-line
$(0, +\infty)$. -/
theorem integrableOn_Ioi_mul_exp (hβ : IsAdmissibleSimilaritySource β) :
    IntegrableOn (fun η ↦ β η * Real.exp (η ^ 2)) (Set.Ioi 0) MeasureTheory.volume := by
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hβ.intervalIntegrable_mul_exp zero_le_one)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h1.union (hβ.2 1 zero_lt_one)

end IsAdmissibleSimilaritySource

/-- Characteristic function $\varphi_1(x)$ governing the dimensionless free-boundary parameter
$\lambda > 0$ for the similarity-type heat source $H_1$:
$\varphi_1(x) = \frac{\sqrt{\pi}}{\mathrm{Ste}} x\,\mathrm{erf}(x) e^{x^2} +
\frac{2 \sqrt{\pi}}{\mathrm{Ste}} \int_0^x e^{\xi^2} \mathrm{erf}(\xi) \beta(\xi)\,d\xi$. -/
@[expose] def similaritySourceCharFn (Ste : ℝ) (β : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi / Ste) * x * Real.exp (x ^ 2) * TauCeti.Real.erf x +
    (2 * Real.sqrt Real.pi / Ste) *
      (∫ ξ in (0 : ℝ)..x, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ)
theorem similaritySourceCharFn_def (Ste : ℝ) (β : ℝ → ℝ) (x : ℝ) :
    similaritySourceCharFn Ste β x =
      (Real.sqrt Real.pi / Ste) * x * Real.exp (x ^ 2) * TauCeti.Real.erf x +
        (2 * Real.sqrt Real.pi / Ste) *
          (∫ ξ in (0 : ℝ)..x, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ) := rfl
@[simp, grind =]
theorem similaritySourceCharFn_apply (Ste : ℝ) (β : ℝ → ℝ) (x : ℝ) :
    similaritySourceCharFn Ste β x =
      (Real.sqrt Real.pi / Ste) * x * Real.exp (x ^ 2) * TauCeti.Real.erf x +
        (2 * Real.sqrt Real.pi / Ste) *
          (∫ ξ in (0 : ℝ)..x, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ) := rfl

/-- At the origin $x = 0$, `similaritySourceCharFn` vanishes. -/
theorem similaritySourceCharFn_zero (Ste : ℝ) (β : ℝ → ℝ) : similaritySourceCharFn Ste β 0 = 0 := by
  simp
/-- Right-hand side $\Psi_1(\eta)$ of the Kirchhoff functional equation
$\Phi(y(\eta)) = \Psi_1(\eta)$ for the similarity-type heat source $H_1$:
$\Psi_1(\eta) = 1 + \frac{\delta}{p + 1} - \frac{\sqrt{\pi}\,\mathrm{erf}(\eta)}{\mathrm{Ste}}
\left(2 \int_0^\lambda \beta(\xi) e^{\xi^2}\,d\xi + \lambda e^{\lambda^2}\right) +
\frac{2 \sqrt{\pi}}{\mathrm{Ste}} \int_0^\eta \beta(\xi) e^{\xi^2}
(\mathrm{erf}(\eta) - \mathrm{erf}(\xi))\,d\xi$. -/
@[expose] def similaritySourcePsi (δ p Ste : ℝ) (β : ℝ → ℝ) (lam η : ℝ) : ℝ :=
  1 + δ / (p + 1) -
    (Real.sqrt Real.pi * TauCeti.Real.erf η / Ste) *
      (2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)) +
    (2 * Real.sqrt Real.pi / Ste) *
      (∫ ξ in (0 : ℝ)..η, β ξ * Real.exp (ξ ^ 2) *
        (TauCeti.Real.erf η - TauCeti.Real.erf ξ))
theorem similaritySourcePsi_def (δ p Ste : ℝ) (β : ℝ → ℝ) (lam η : ℝ) :
    similaritySourcePsi δ p Ste β lam η =
      1 + δ / (p + 1) -
        (Real.sqrt Real.pi * TauCeti.Real.erf η / Ste) *
          (2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)) +
        (2 * Real.sqrt Real.pi / Ste) *
          (∫ ξ in (0 : ℝ)..η, β ξ * Real.exp (ξ ^ 2) *
            (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) := rfl
@[simp, grind =]
theorem similaritySourcePsi_apply (δ p Ste : ℝ) (β : ℝ → ℝ) (lam η : ℝ) :
    similaritySourcePsi δ p Ste β lam η =
      1 + δ / (p + 1) -
        (Real.sqrt Real.pi * TauCeti.Real.erf η / Ste) *
          (2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)) +
        (2 * Real.sqrt Real.pi / Ste) *
          (∫ ξ in (0 : ℝ)..η, β ξ * Real.exp (ξ ^ 2) *
            (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) := rfl
/-- At $\eta = 0$, `similaritySourcePsi` evaluates to $1 + \frac{\delta}{p + 1}$. -/
theorem similaritySourcePsi_zero (δ p Ste : ℝ) (β : ℝ → ℝ) (lam : ℝ) :
    similaritySourcePsi δ p Ste β lam 0 = 1 + δ / (p + 1) := by simp

/-- Evaluating `similaritySourcePsi` at $\eta = \lambda$ yields
$1 + \frac{\delta}{p + 1} - \varphi_1(\lambda)$ whenever $\xi \mapsto \beta(\xi) e^{\xi^2}$ is
integrable on $[0, \lambda]$. -/
theorem similaritySourcePsi_self {δ p Ste lam : ℝ} {β : ℝ → ℝ}
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    similaritySourcePsi δ p Ste β lam lam =
      1 + δ / (p + 1) - similaritySourceCharFn Ste β lam := by
  have hint_erf : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ)
      MeasureTheory.volume 0 lam := by
    simpa [mul_comm] using hint.continuousOn_mul TauCeti.Real.continuous_erf.continuousOn
  have heq : (fun ξ ↦ β ξ * Real.exp (ξ ^ 2) * (TauCeti.Real.erf lam - TauCeti.Real.erf ξ)) =
      fun ξ ↦ TauCeti.Real.erf lam * (β ξ * Real.exp (ξ ^ 2)) -
        β ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ := by ext ξ; ring
  have horder : (∫ ξ in (0 : ℝ)..lam, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ) =
      ∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [similaritySourcePsi_def, similaritySourceCharFn_def, heq,
    intervalIntegral.integral_sub (hint.const_mul _) hint_erf,
    intervalIntegral.integral_const_mul, horder]
  ring

private lemma intervalIntegrable_similaritySourceODERhs_mul_exp {Ste lam : ℝ} {β : ℝ → ℝ}
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    IntervalIntegrable (fun ξ ↦ similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2))
      MeasureTheory.volume 0 lam := by
  have heq : (fun ξ ↦ similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2)) =
      fun ξ ↦ (4 / Ste) * (β ξ * Real.exp (ξ ^ 2)) := by
    ext ξ; rw [similaritySourceODERhs_def]; ring
  rw [heq]; exact hint.const_mul (4 / Ste)

namespace IsReducedStefanODESol
variable {δ p Ste lam : ℝ} {β y : ℝ → ℝ}

/-- Initial-slope formula at $\eta = 0$ for the similarity-type heat source reduced ODE problem:
$(1 + \delta) y'(0) = -\frac{2}{\mathrm{Ste}}
\left(2 \int_0^\lambda \beta(\xi) e^{\xi^2}\,d\xi + \lambda e^{\lambda^2}\right)$. -/
theorem similaritySource_derivWithin_zero
    (h : IsReducedStefanODESol δ p Ste lam (similaritySourceODERhs Ste β) y) (hp : 0 < p)
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    (1 + δ) * derivWithin y (Set.Icc 0 lam) 0 =
      -(2 / Ste) *
        (2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)) := by
  have h0 := h.one_add_mul_derivWithin_zero hp
    (intervalIntegrable_similaritySourceODERhs_mul_exp hint)
  have heq : (∫ ξ in (0 : ℝ)..lam, similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2)) =
      (4 / Ste) * ∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2) := by
    have hfn : (fun ξ ↦ similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2)) =
        fun ξ ↦ (4 / Ste) * (β ξ * Real.exp (ξ ^ 2)) := by
      ext ξ; rw [similaritySourceODERhs_def]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [heq] at h0; ring_nf at h0 ⊢; linarith

end IsReducedStefanODESol

/-- Bidirectional equivalence between the reduced nonlinear boundary-value ODE problem with
similarity source $\frac{4}{\mathrm{Ste}} \beta(\eta)$ and the coupled characteristic-root /
Kirchhoff functional equations $\varphi_1(\lambda) = 1 + \frac{\delta}{p + 1}$ and
$y(\eta) \left(1 + \frac{\delta}{p + 1} y(\eta)^p\right) = \Psi_1(\eta)$ on $[0, \lambda]$. -/
theorem isReducedStefanODESol_similaritySource_iff {δ p Ste lam : ℝ} {β y : ℝ → ℝ}
    (hp : 0 < p) (hδ : 0 ≤ δ) (hlam : 0 < lam)
    (hy_reg : ContDiffOn ℝ 1 y (Set.Icc 0 lam)) (hy_nonneg : ∀ η ∈ Set.Icc 0 lam, 0 ≤ y η)
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    (hβ_cont : ContinuousOn β (Set.Ioo 0 lam)) :
    IsReducedStefanODESol δ p Ste lam (similaritySourceODERhs Ste β) y ↔
      similaritySourceCharFn Ste β lam = 1 + δ / (p + 1) ∧ ∀ η ∈ Set.Icc 0 lam,
        y η * (1 + (δ / (p + 1)) * y η ^ p) = similaritySourcePsi δ p Ste β lam η := by
  have hint_rhs := intervalIntegrable_similaritySourceODERhs_mul_exp (Ste := Ste) hint
  have hrhs_cont : ContinuousOn (similaritySourceODERhs Ste β) (Set.Ioo 0 lam) :=
    continuousOn_const.mul hβ_cont
  have hchar_eq :
      (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf lam * Real.exp (lam ^ 2) +
        (Real.sqrt Real.pi / 2) *
          (∫ ξ in (0 : ℝ)..lam, similaritySourceODERhs Ste β ξ *
            Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
      similaritySourceCharFn Ste β lam := by
    have hfn : (fun ξ ↦ similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
        fun ξ ↦ (4 / Ste) * (Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ) := by
      ext ξ; rw [similaritySourceODERhs_def]; ring
    rw [hfn, intervalIntegral.integral_const_mul, similaritySourceCharFn_def]
    ring
  have hphi_eq : ∀ η ∈ Set.Icc 0 lam,
      1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf η / 2) *
        ((2 * lam / Ste) * Real.exp (lam ^ 2) +
          ∫ ξ in (0 : ℝ)..lam, similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2)) +
        (Real.sqrt Real.pi / 2) * ∫ ξ in (0 : ℝ)..η,
          similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2) *
            (TauCeti.Real.erf η - TauCeti.Real.erf ξ) =
      similaritySourcePsi δ p Ste β lam η := fun η _ ↦ by
    have hfn1 : (fun ξ ↦ similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2)) =
        fun ξ ↦ (4 / Ste) * (β ξ * Real.exp (ξ ^ 2)) := by
      ext ξ; rw [similaritySourceODERhs_def]; ring
    have hfn2 : (fun ξ ↦ similaritySourceODERhs Ste β ξ * Real.exp (ξ ^ 2) *
        (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) =
        fun ξ ↦ (4 / Ste) * (β ξ * Real.exp (ξ ^ 2) *
          (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) := by
      ext ξ; rw [similaritySourceODERhs_def]; ring
    rw [hfn1, hfn2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      similaritySourcePsi_def]
    ring
  rw [isReducedStefanODESol_iff_kirchhoffPhi_eq hδ hp hlam hy_reg hy_nonneg hint_rhs hrhs_cont,
    hchar_eq]
  refine ⟨fun ⟨hc, hp_all⟩ ↦ ⟨hc, fun η hη ↦ ?_⟩, fun ⟨hc, hp_all⟩ ↦ ⟨hc, fun η hη ↦ ?_⟩⟩
  · rw [← kirchhoffPhi_eq_mul hp (hy_nonneg η hη), hp_all η hη, hphi_eq η hη]
  · rw [kirchhoffPhi_eq_mul hp (hy_nonneg η hη), hp_all η hη, ← hphi_eq η hη]

/-! ### 3. Monotonicity and coercivity of $\varphi_1$, unique root $\lambda$, and profile -/

private def simBaseCharFn (Ste x : ℝ) : ℝ :=
  (Real.sqrt Real.pi / Ste) * x * Real.exp (x ^ 2) * TauCeti.Real.erf x
private def simSourceIntFn (Ste : ℝ) (β : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi / Ste) *
    (∫ ξ in (0 : ℝ)..x, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ)

private lemma simBaseCharFn_zero (Ste : ℝ) : simBaseCharFn Ste 0 = 0 := by simp [simBaseCharFn]

private lemma hasDerivAt_simBaseCharFn (Ste x : ℝ) :
    HasDerivAt (simBaseCharFn Ste)
      ((Real.sqrt Real.pi / Ste) *
        ((1 + 2 * x ^ 2) * Real.exp (x ^ 2) * TauCeti.Real.erf x +
          (2 / Real.sqrt Real.pi) * x)) x := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).exp
  have hxexp : HasDerivAt (fun u : ℝ ↦ u * Real.exp (u ^ 2))
      ((1 + 2 * x ^ 2) * Real.exp (x ^ 2)) x :=
    ((hasDerivAt_id x).mul hexp).congr_deriv (by dsimp; ring)
  have hprod := (hxexp.mul (TauCeti.Real.hasDerivAt_erf x)).const_mul (Real.sqrt Real.pi / Ste)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    dsimp [simBaseCharFn]; ring)).congr_deriv ?_
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [Real.exp_neg]; field_simp

private lemma strictMonoOn_simBaseCharFn {Ste : ℝ} (hSte : 0 < Ste) :
    StrictMonoOn (simBaseCharFn Ste) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_simBaseCharFn Ste x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_simBaseCharFn Ste x).deriv]
  have herf_pos : 0 < TauCeti.Real.erf x := TauCeti.Real.erf_pos hx
  positivity

private lemma two_mul_sq_div_le_simBaseCharFn {Ste x : ℝ} (hSte : 0 < Ste) (hx : 0 ≤ x) :
    2 * x ^ 2 / Ste ≤ simBaseCharFn Ste x := by
  have hmono_int : (∫ _ in (0 : ℝ)..x, Real.exp (-x ^ 2)) ≤
      ∫ z in (0 : ℝ)..x, Real.exp (-z ^ 2) :=
    intervalIntegral.integral_mono_on hx intervalIntegrable_const
      ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-z ^ 2)).intervalIntegrable 0 x)
      fun z hz ↦ Real.exp_le_exp.mpr (by nlinarith [hz.1, hz.2])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_exp_neg_sq] at hmono_int
  have hmul := mul_le_mul_of_nonneg_left hmono_int
    (by positivity : 0 ≤ (2 / Ste) * x * Real.exp (x ^ 2))
  have hlhs : (2 / Ste) * x * Real.exp (x ^ 2) * (x * Real.exp (-x ^ 2)) = 2 * x ^ 2 / Ste := by
    rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]
  have hrhs : (2 / Ste) * x * Real.exp (x ^ 2) * ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf x) =
      simBaseCharFn Ste x := by dsimp [simBaseCharFn]; ring
  linarith

private lemma intervalIntegrable_exp_mul_erf_mul {β : ℝ → ℝ} {b : ℝ}
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    IntervalIntegrable (fun ξ ↦ Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ)
      MeasureTheory.volume 0 b := by
  have h1 : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ)
      MeasureTheory.volume 0 b := by
    simpa [mul_comm] using hint.continuousOn_mul TauCeti.Real.continuous_erf.continuousOn
  exact h1.congr fun ξ _ ↦ by ring

private lemma continuousOn_simSourceIntFn {Ste : ℝ} {β : ℝ → ℝ}
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    ContinuousOn (simSourceIntFn Ste β) (Set.Ici 0) := by
  intro x hx
  have hb_pos : 0 < x + 1 := by linarith [show (0 : ℝ) ≤ x from hx]
  have hint_b := intervalIntegrable_exp_mul_erf_mul (hint (x + 1) hb_pos)
  have hcont_Icc : ContinuousOn (simSourceIntFn Ste β) (Set.Icc 0 (x + 1)) := by
    refine continuousOn_const.mul ?_
    have hprim : IntegrableOn (fun ξ ↦ Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ)
        (Set.uIcc 0 (x + 1)) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hb_pos.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).mp hint_b
    simpa only [Set.uIcc_of_le hb_pos.le] using
      intervalIntegral.continuousOn_primitive_interval hprim
  have hx_mem : x ∈ Set.Icc 0 (x + 1) := ⟨hx, by linarith⟩
  have hnhds : 𝓝[Set.Ici 0] x = 𝓝[Set.Icc 0 (x + 1)] x := by
    refine nhdsWithin_eq_iff_eventuallyEqSet.mpr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one x)] with u hu
    simp only [Set.mem_Ici, Set.mem_Icc, Set.mem_Iio] at hu ⊢
    exact ⟨fun h0 ↦ ⟨h0, hu.le⟩, And.left⟩
  rw [ContinuousWithinAt, hnhds]; exact hcont_Icc x hx_mem

private lemma monotoneOn_simSourceIntFn {Ste : ℝ} {β : ℝ → ℝ}
    (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    MonotoneOn (simSourceIntFn Ste β) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  · have hb_pos : 0 < b := lt_of_le_of_lt ha hab_lt
    have hint_b := intervalIntegrable_exp_mul_erf_mul (hint b hb_pos)
    have hint_a := hint_b.mono_set (by
      rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_right hab)
    have hint_ab := hint_b.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_left ha)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab
    have hnonneg_ab : 0 ≤ ∫ ξ in a..b, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * β ξ := by
      refine intervalIntegral.integral_nonneg hab fun ξ hξ ↦ ?_
      have hξ0 : 0 ≤ ξ := le_trans ha hξ.1
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erf_nonneg hξ0))
        (hβ_nonneg ξ hξ0)
    dsimp [simSourceIntFn]
    have hfac : 0 ≤ 2 * Real.sqrt Real.pi / Ste := by positivity
    nlinarith

/-- Continuity of `similaritySourceCharFn` on $[0, \infty)$ whenever
$\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, b]$ for every $b > 0$. -/
theorem continuousOn_similaritySourceCharFn {Ste : ℝ} {β : ℝ → ℝ}
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    ContinuousOn (similaritySourceCharFn Ste β) (Set.Ici 0) :=
  ContinuousOn.add
    (fun x _ ↦ (hasDerivAt_simBaseCharFn Ste x).continuousAt.continuousWithinAt)
    (continuousOn_simSourceIntFn hint)

/-- Strict monotonicity of `similaritySourceCharFn` on $[0, \infty)$ when $\mathrm{Ste} > 0$,
$\beta \ge 0$ on $[0, \infty)$, and $\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, b]$
for every $b > 0$. -/
theorem strictMonoOn_similaritySourceCharFn {Ste : ℝ} {β : ℝ → ℝ}
    (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    StrictMonoOn (similaritySourceCharFn Ste β) (Set.Ici 0) := fun _ ha _ hb hab ↦
  add_lt_add_of_lt_of_le (strictMonoOn_simBaseCharFn hSte ha hb hab)
    (monotoneOn_simSourceIntFn hSte hβ_nonneg hint ha hb hab.le)

/-- Quadratic lower bound $\frac{2 x^2}{\mathrm{Ste}} \le \varphi_1(x)$ for all $x \ge 0$ when
$\mathrm{Ste} > 0$, $\beta \ge 0$ on $[0, \infty)$, and $\xi \mapsto \beta(\xi) e^{\xi^2}$ is
integrable on $[0, b]$ for every $b > 0$. -/
theorem two_mul_sq_div_le_similaritySourceCharFn {Ste x : ℝ} {β : ℝ → ℝ}
    (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hx : 0 ≤ x) :
    2 * x ^ 2 / Ste ≤ similaritySourceCharFn Ste β x := by
  have hmono := monotoneOn_simSourceIntFn hSte hβ_nonneg hint (le_rfl : (0 : ℝ) ≤ 0) hx hx
  have h0 : simSourceIntFn Ste β 0 = 0 := by simp [simSourceIntFn]
  have hbase := two_mul_sq_div_le_simBaseCharFn hSte hx
  change 2 * x ^ 2 / Ste ≤ simBaseCharFn Ste x + simSourceIntFn Ste β x; linarith

/-- Coercivity $\lim_{x \to +\infty} \varphi_1(x) = +\infty$ when $\mathrm{Ste} > 0$,
$\beta \ge 0$ on $[0, \infty)$, and $\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, b]$
for every $b > 0$. -/
theorem tendsto_similaritySourceCharFn_atTop {Ste : ℝ} {β : ℝ → ℝ}
    (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    Tendsto (similaritySourceCharFn Ste β) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hSte)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hlow := two_mul_sq_div_le_similaritySourceCharFn hSte hβ_nonneg hint hx
  have hsq : 0 ≤ x ^ 2 / Ste := div_nonneg (sq_nonneg x) hSte.le
  linarith [show 2 * x ^ 2 / Ste = 2 * (x ^ 2 / Ste) by ring]

private lemma exists_similaritySourceCharFn_eq {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    ∃ lam > 0, similaritySourceCharFn Ste β lam = 1 + δ / (p + 1) := by
  let c := 1 + δ / (p + 1)
  have hc_pos : 0 < c := by
    have : 0 ≤ δ / (p + 1) := div_nonneg hδ (by positivity); dsimp [c]; linarith
  let M := Real.sqrt (Ste * c)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hSte hc_pos)
  have hM_ge : c ≤ similaritySourceCharFn Ste β M := by
    have hlow := two_mul_sq_div_le_similaritySourceCharFn hSte hβ_nonneg hint hM_pos.le
    have hsq : M ^ 2 / Ste = c := by
      dsimp [M]; rw [Real.sq_sqrt (mul_pos hSte hc_pos).le, mul_div_cancel_left₀ _ hSte.ne']
    have hc_nonneg : 0 ≤ c := hc_pos.le
    linarith [show 2 * M ^ 2 / Ste = 2 * (M ^ 2 / Ste) by ring]
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hM_pos.le
    ((continuousOn_similaritySourceCharFn hint).mono Set.Icc_subset_Ici_self)
    ⟨by rw [similaritySourceCharFn_zero]; exact hc_pos.le, hM_ge⟩
  refine ⟨lam, ?_, hlam_eq⟩
  rcases eq_or_lt_of_le hlam_mem.1 with rfl | hpos
  · rw [similaritySourceCharFn_zero] at hlam_eq; linarith
  · exact hpos

/-- Unique positive root $\lambda > 0$ of the characteristic equation
$\varphi_1(\lambda) = 1 + \frac{\delta}{p + 1}$ for the similarity-type heat source $H_1$,
extended by $0$ outside the admissible parameter domain. -/
@[expose] def similaritySourceLambda (δ p Ste : ℝ) (β : ℝ → ℝ) : ℝ := by
  classical
  exact if 0 ≤ δ ∧ 0 < p ∧ 0 < Ste ∧ (∀ η ≥ 0, 0 ≤ β η) ∧
      (∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) then
    sInf {x : ℝ | 0 ≤ x ∧ 1 + δ / (p + 1) ≤ similaritySourceCharFn Ste β x}
  else 0
theorem similaritySourceLambda_def (δ p Ste : ℝ) (β : ℝ → ℝ) :
    similaritySourceLambda δ p Ste β = by
      classical
      exact if 0 ≤ δ ∧ 0 < p ∧ 0 < Ste ∧ (∀ η ≥ 0, 0 ≤ β η) ∧
          (∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2))
            MeasureTheory.volume 0 b) then
        sInf {x : ℝ | 0 ≤ x ∧ 1 + δ / (p + 1) ≤ similaritySourceCharFn Ste β x}
      else 0 := rfl

private lemma similaritySourceLambda_eq_of_root {δ p Ste lam : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hlam : 0 ≤ lam) (heq : similaritySourceCharFn Ste β lam = 1 + δ / (p + 1)) :
    similaritySourceLambda δ p Ste β = lam := by
  classical
  have hcond : 0 ≤ δ ∧ 0 < p ∧ 0 < Ste ∧ (∀ η ≥ 0, 0 ≤ β η) ∧
      (∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :=
    ⟨hδ, hp, hSte, hβ_nonneg, hint⟩
  rw [similaritySourceLambda_def]; split_ifs; rw [← heq]
  have hmono := strictMonoOn_similaritySourceCharFn hSte hβ_nonneg hint
  have hset : {x : ℝ | 0 ≤ x ∧ similaritySourceCharFn Ste β lam ≤ similaritySourceCharFn Ste β x} =
      Set.Ici lam := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨hx, hle⟩ ↦ (hmono.le_iff_le hlam hx).mp hle,
      fun hxl ↦ ⟨hlam.trans hxl, hmono.monotoneOn hlam (hlam.trans hxl) hxl⟩⟩
  rw [hset, csInf_Ici]

/-- Positivity $\lambda > 0$ of `similaritySourceLambda` when $\delta \ge 0$, $p > 0$,
$\mathrm{Ste} > 0$, $\beta \ge 0$ on $[0, \infty)$, and $\beta(\xi) e^{\xi^2}$ is integrable on
$[0, b]$ for every $b > 0$. -/
theorem similaritySourceLambda_pos {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    0 < similaritySourceLambda δ p Ste β := by
  obtain ⟨lam, hlam_pos, heq⟩ := exists_similaritySourceCharFn_eq hδ hp hSte hβ_nonneg hint
  rwa [similaritySourceLambda_eq_of_root hδ hp hSte hβ_nonneg hint hlam_pos.le heq]

/-- `similaritySourceLambda` solves the characteristic equation
$\varphi_1(\lambda) = 1 + \frac{\delta}{p + 1}$. -/
theorem similaritySourceCharFn_similaritySourceLambda {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    similaritySourceCharFn Ste β (similaritySourceLambda δ p Ste β) = 1 + δ / (p + 1) := by
  obtain ⟨lam, hlam_pos, heq⟩ := exists_similaritySourceCharFn_eq hδ hp hSte hβ_nonneg hint
  rwa [similaritySourceLambda_eq_of_root hδ hp hSte hβ_nonneg hint hlam_pos.le heq]

/-- Characterization of the nonnegative root of $\varphi_1(x) = 1 + \frac{\delta}{p + 1}$. -/
theorem similaritySourceCharFn_eq_iff {δ p Ste x : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hx : 0 ≤ x) :
    similaritySourceCharFn Ste β x = 1 + δ / (p + 1) ↔
      x = similaritySourceLambda δ p Ste β :=
  ⟨fun h ↦ (similaritySourceLambda_eq_of_root hδ hp hSte hβ_nonneg hint hx h).symm,
    fun h ↦ h ▸ similaritySourceCharFn_similaritySourceLambda hδ hp hSte hβ_nonneg hint⟩

/-- Existence and uniqueness of a positive root $\lambda > 0$ of
$\varphi_1(\lambda) = 1 + \frac{\delta}{p + 1}$. -/
theorem existsUnique_similaritySourceLambda {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    ∃! lam : ℝ, 0 < lam ∧ similaritySourceCharFn Ste β lam = 1 + δ / (p + 1) :=
  ⟨similaritySourceLambda δ p Ste β,
    ⟨similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint,
      similaritySourceCharFn_similaritySourceLambda hδ hp hSte hβ_nonneg hint⟩,
    fun _ ⟨hpos, heq⟩ ↦ (similaritySourceCharFn_eq_iff hδ hp hSte hβ_nonneg hint hpos.le).mp heq⟩

/-- One-sided derivative on $[0, \lambda]$ of `similaritySourcePsi` whenever
$\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, \lambda]$, equal to
$-\frac{2}{\mathrm{Ste}} e^{-\eta^2}
\left(2 \int_\eta^\lambda \beta(\xi) e^{\xi^2}\,d\xi + \lambda e^{\lambda^2}\right)$. -/
theorem hasDerivWithinAt_similaritySourcePsi {δ p Ste lam η : ℝ} {β : ℝ → ℝ}
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    (hη : η ∈ Set.Icc 0 lam) :
    HasDerivWithinAt (similaritySourcePsi δ p Ste β lam)
      (-(2 / Ste) * Real.exp (-η ^ 2) *
        (2 * (∫ ξ in η..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)))
      (Set.Icc 0 lam) η := by
  let C := 2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)
  have herf : HasDerivWithinAt
      (fun u ↦ 1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf u / Ste) * C)
      (-(2 / Ste) * Real.exp (-η ^ 2) * C) (Set.Icc 0 lam) η := by
    have h1 := (((TauCeti.Real.hasDerivAt_erf η).const_mul (Real.sqrt Real.pi)).div_const
      Ste).mul_const C
    refine ((hasDerivAt_const η (1 + δ / (p + 1))).sub h1).hasDerivWithinAt.congr_deriv ?_
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp; ring
  have hconv := (hasDerivWithinAt_erf_conv hint hη).const_mul (2 * Real.sqrt Real.pi / Ste)
  have hint_η := hint.mono_set (by
    rw [Set.uIcc_of_le hη.1, Set.uIcc_of_le (hη.1.trans hη.2)]; exact Set.Icc_subset_Icc_right hη.2)
  have hint_η_lam := hint.mono_set (by
    rw [Set.uIcc_of_le hη.2, Set.uIcc_of_le (hη.1.trans hη.2)]; exact Set.Icc_subset_Icc_left hη.1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_η hint_η_lam
  refine (herf.add hconv).congr_deriv ?_
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  dsimp [C]; rw [← hsplit]; field_simp; ring

/-- $C^1([0, \lambda])$ regularity of `similaritySourcePsi` for $\lambda > 0$ whenever
$\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, \lambda]$. -/
theorem contDiffOn_one_similaritySourcePsi {δ p Ste lam : ℝ} {β : ℝ → ℝ} (hlam : 0 < lam)
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    ContDiffOn ℝ 1 (similaritySourcePsi δ p Ste β lam) (Set.Icc 0 lam) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlam)]
  refine ⟨fun η hη ↦ (hasDerivWithinAt_similaritySourcePsi hint hη).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ (fun η hη ↦
    (hasDerivWithinAt_similaritySourcePsi hint hη).derivWithin (uniqueDiffOn_Icc hlam η hη))
  have hprim_int : IntegrableOn (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) (Set.uIcc 0 lam)
      MeasureTheory.volume := by
    rw [Set.uIcc_of_le hlam.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlam.le).mp hint
  have hprim_cont : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, β ξ * Real.exp (ξ ^ 2))
      (Set.Icc 0 lam) := by
    simpa only [Set.uIcc_of_le hlam.le] using
      intervalIntegral.continuousOn_primitive_interval hprim_int
  have hrem_cont : ContinuousOn (fun η ↦ ∫ ξ in η..lam, β ξ * Real.exp (ξ ^ 2))
      (Set.Icc 0 lam) := by
    refine ContinuousOn.congr
      ((continuousOn_const (c := ∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2))).sub hprim_cont)
      fun η hη ↦ ?_
    have hint_η := hint.mono_set (by
      rw [Set.uIcc_of_le hη.1, Set.uIcc_of_le hlam.le]; exact Set.Icc_subset_Icc_right hη.2)
    have hint_η_lam := hint.mono_set (by
      rw [Set.uIcc_of_le hη.2, Set.uIcc_of_le hlam.le]; exact Set.Icc_subset_Icc_left hη.1)
    dsimp; linarith [intervalIntegral.integral_add_adjacent_intervals hint_η hint_η_lam]
  exact ((continuousOn_const.mul ((by fun_prop : Continuous fun η : ℝ ↦
    Real.exp (-η ^ 2)).continuousOn)).mul
    ((continuousOn_const.mul hrem_cont).add continuousOn_const))

/-- Strict antitonicity of `similaritySourcePsi` on $[0, \lambda]$ when $\mathrm{Ste} > 0$,
$\lambda > 0$, $\beta \ge 0$ on $[0, \lambda]$, and $\xi \mapsto \beta(\xi) e^{\xi^2}$ is
integrable on $[0, \lambda]$. -/
theorem strictAntiOn_similaritySourcePsi {δ p Ste lam : ℝ} {β : ℝ → ℝ}
    (hSte : 0 < Ste) (hlam : 0 < lam) (hβ_nonneg : ∀ η ∈ Set.Icc 0 lam, 0 ≤ β η)
    (hint : IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    StrictAntiOn (similaritySourcePsi δ p Ste β lam) (Set.Icc 0 lam) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 lam)
    (contDiffOn_one_similaritySourcePsi hlam hint).continuousOn fun η hη ↦ ?_
  rw [interior_Icc] at hη
  have hdw := hasDerivWithinAt_similaritySourcePsi (δ := δ) (p := p) (Ste := Ste) hint
    (Set.Ioo_subset_Icc_self hη)
  have hd : HasDerivAt (similaritySourcePsi δ p Ste β lam)
      (-(2 / Ste) * Real.exp (-η ^ 2) *
        (2 * (∫ ξ in η..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2))) η :=
    hdw.hasDerivAt (Icc_mem_nhds hη.1 hη.2)
  rw [hd.deriv]
  have hint_nonneg : 0 ≤ ∫ ξ in η..lam, β ξ * Real.exp (ξ ^ 2) := by
    refine intervalIntegral.integral_nonneg hη.2.le fun ξ hξ ↦ ?_
    exact mul_nonneg (hβ_nonneg ξ ⟨hη.1.le.trans hξ.1, hξ.2⟩) (Real.exp_pos _).le
  have hpos : 0 < (2 / Ste) * Real.exp (-η ^ 2) *
      (2 * (∫ ξ in η..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)) := by positivity
  linarith

/-- At $\eta = \mathrm{similaritySourceLambda}(\delta, p, \mathrm{Ste}, \beta)$,
`similaritySourcePsi` vanishes. -/
theorem similaritySourcePsi_similaritySourceLambda {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    let lam := similaritySourceLambda δ p Ste β
    similaritySourcePsi δ p Ste β lam lam = 0 := by
  dsimp only; set lam := similaritySourceLambda δ p Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  rw [similaritySourcePsi_self (hint lam hlam),
    similaritySourceCharFn_similaritySourceLambda hδ hp hSte hβ_nonneg hint, sub_self]

/-- On $[0, \lambda]$ ($\lambda = \mathrm{similaritySourceLambda}$), `similaritySourcePsi` takes
values in $[0, 1 + \delta / (p + 1)]$. -/
theorem similaritySourcePsi_mem_Icc {δ p Ste η : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hη : η ∈ Set.Icc 0 (similaritySourceLambda δ p Ste β)) :
    let lam := similaritySourceLambda δ p Ste β
    similaritySourcePsi δ p Ste β lam η ∈ Set.Icc 0 (1 + δ / (p + 1)) := by
  dsimp only; set lam := similaritySourceLambda δ p Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  have hanti := (strictAntiOn_similaritySourcePsi (δ := δ) (p := p) hSte hlam
    (fun ξ hξ ↦ hβ_nonneg ξ hξ.1) (hint lam hlam)).antitoneOn
  refine ⟨?_, ?_⟩
  · rw [← similaritySourcePsi_similaritySourceLambda hδ hp hSte hβ_nonneg hint]
    exact hanti hη (right_mem_Icc.mpr hlam.le) hη.2
  · rw [← similaritySourcePsi_zero δ p Ste β lam]
    exact hanti (left_mem_Icc.mpr hlam.le) hη hη.1

/-- Strict positivity of `similaritySourcePsi` on $[0, \lambda)$
($\lambda = \mathrm{similaritySourceLambda}$). -/
theorem similaritySourcePsi_pos_of_mem_Ico {δ p Ste η : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hη : η ∈ Set.Ico 0 (similaritySourceLambda δ p Ste β)) :
    let lam := similaritySourceLambda δ p Ste β
    0 < similaritySourcePsi δ p Ste β lam η := by
  dsimp only; set lam := similaritySourceLambda δ p Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  rw [← similaritySourcePsi_similaritySourceLambda hδ hp hSte hβ_nonneg hint]
  exact strictAntiOn_similaritySourcePsi hSte hlam (fun ξ hξ ↦ hβ_nonneg ξ hξ.1) (hint lam hlam)
    ⟨hη.1, hη.2.le⟩ (right_mem_Icc.mpr hlam.le) hη.2

/-- On $(0, \lambda)$ ($\lambda = \mathrm{similaritySourceLambda}$), `similaritySourcePsi` takes
values strictly inside $(0, 1 + \delta / (p + 1))$. -/
theorem similaritySourcePsi_mem_Ioo {δ p Ste η : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hη : η ∈ Set.Ioo 0 (similaritySourceLambda δ p Ste β)) :
    let lam := similaritySourceLambda δ p Ste β
    similaritySourcePsi δ p Ste β lam η ∈ Set.Ioo 0 (1 + δ / (p + 1)) := by
  dsimp only; set lam := similaritySourceLambda δ p Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  refine ⟨similaritySourcePsi_pos_of_mem_Ico hδ hp hSte hβ_nonneg hint ⟨hη.1.le, hη.2⟩, ?_⟩
  rw [← similaritySourcePsi_zero δ p Ste β lam]
  exact strictAntiOn_similaritySourcePsi hSte hlam (fun ξ hξ ↦ hβ_nonneg ξ hξ.1) (hint lam hlam)
    (left_mem_Icc.mpr hlam.le) (Set.Ioo_subset_Icc_self hη) hη.1

/-- Dimensionless similarity temperature profile $y(\eta) = \Phi^{-1}(\Psi_1(\eta))$ for the
similarity-type heat source $H_1$, where
$\lambda = \mathrm{similaritySourceLambda}(\delta, p, \mathrm{Ste}, \beta)$. -/
@[expose] def similaritySourceProfile (δ p Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) : ℝ :=
  kirchhoffPhiInv δ p (similaritySourcePsi δ p Ste β (similaritySourceLambda δ p Ste β) η)
theorem similaritySourceProfile_def (δ p Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) :
    similaritySourceProfile δ p Ste β η =
      kirchhoffPhiInv δ p (similaritySourcePsi δ p Ste β (similaritySourceLambda δ p Ste β) η) :=
  rfl
@[simp, grind =]
theorem similaritySourceProfile_apply (δ p Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) :
    similaritySourceProfile δ p Ste β η =
      kirchhoffPhiInv δ p (similaritySourcePsi δ p Ste β (similaritySourceLambda δ p Ste β) η) :=
  rfl

/-- Nonnegativity of `similaritySourceProfile` for all parameters and arguments. -/
theorem similaritySourceProfile_nonneg (δ p Ste : ℝ) (β : ℝ → ℝ) (η : ℝ) :
    0 ≤ similaritySourceProfile δ p Ste β η := kirchhoffPhiInv_nonneg _ _ _

/-- At $\eta = 0$, `similaritySourceProfile` equals $1$ when $\delta \ge 0$ and $p > 0$. -/
theorem similaritySourceProfile_zero {δ p Ste : ℝ} {β : ℝ → ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    similaritySourceProfile δ p Ste β 0 = 1 := by
  rw [similaritySourceProfile_def, similaritySourcePsi_zero, kirchhoffPhiInv_one_add hδ hp]

/-- At $\eta = \mathrm{similaritySourceLambda}$, `similaritySourceProfile` vanishes. -/
theorem similaritySourceProfile_similaritySourceLambda {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    similaritySourceProfile δ p Ste β (similaritySourceLambda δ p Ste β) = 0 := by
  rw [similaritySourceProfile_def,
    similaritySourcePsi_similaritySourceLambda hδ hp hSte hβ_nonneg hint, kirchhoffPhiInv_zero]

/-- On $[0, \lambda]$, `similaritySourceProfile` satisfies $0 \le y(\eta) \le 1$. -/
theorem similaritySourceProfile_mem_Icc {δ p Ste η : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hη : η ∈ Set.Icc 0 (similaritySourceLambda δ p Ste β)) :
    similaritySourceProfile δ p Ste β η ∈ Set.Icc 0 1 := by
  refine ⟨similaritySourceProfile_nonneg δ p Ste β η, ?_⟩
  rw [similaritySourceProfile_def, kirchhoffPhiInv_le_one_iff hδ hp]
  exact (similaritySourcePsi_mem_Icc hδ hp hSte hβ_nonneg hint hη).2

/-- On $(0, \lambda)$, `similaritySourceProfile` satisfies strict bounds $0 < y(\eta) < 1$. -/
theorem similaritySourceProfile_mem_Ioo {δ p Ste η : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hη : η ∈ Set.Ioo 0 (similaritySourceLambda δ p Ste β)) :
    similaritySourceProfile δ p Ste β η ∈ Set.Ioo 0 1 := by
  have hpsi := similaritySourcePsi_mem_Ioo hδ hp hSte hβ_nonneg hint hη
  rw [similaritySourceProfile_def]
  exact ⟨(kirchhoffPhiInv_pos_iff hδ hp).mpr hpsi.1, (kirchhoffPhiInv_lt_one_iff hδ hp).mpr hpsi.2⟩

/-- Strict antitonicity of `similaritySourceProfile` on $[0, \lambda]$. -/
theorem strictAntiOn_similaritySourceProfile {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    StrictAntiOn (similaritySourceProfile δ p Ste β)
      (Set.Icc 0 (similaritySourceLambda δ p Ste β)) :=
  fun _ ha _ hb hab ↦ strictMonoOn_kirchhoffPhiInv hδ hp
    (similaritySourcePsi_mem_Icc hδ hp hSte hβ_nonneg hint hb).1
    (similaritySourcePsi_mem_Icc hδ hp hSte hβ_nonneg hint ha).1
    (strictAntiOn_similaritySourcePsi hSte
      (similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint)
      (fun ξ hξ ↦ hβ_nonneg ξ hξ.1)
      (hint _ (similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint)) ha hb hab)

/-- `similaritySourceProfile` satisfies the Kirchhoff functional equation
$y(\eta) \left(1 + \frac{\delta}{p + 1} y(\eta)^p\right) = \Psi_1(\eta)$ on $[0, \lambda]$. -/
theorem similaritySourceProfile_functional_eq {δ p Ste η : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hη : η ∈ Set.Icc 0 (similaritySourceLambda δ p Ste β)) :
    similaritySourceProfile δ p Ste β η *
        (1 + (δ / (p + 1)) * similaritySourceProfile δ p Ste β η ^ p) =
      similaritySourcePsi δ p Ste β (similaritySourceLambda δ p Ste β) η := by
  rw [← kirchhoffPhi_eq_mul hp (similaritySourceProfile_nonneg δ p Ste β η),
    similaritySourceProfile_def]
  exact kirchhoffPhi_kirchhoffPhiInv hδ hp
    (similaritySourcePsi_mem_Icc hδ hp hSte hβ_nonneg hint hη).1

/-- $C^1([0, \lambda])$ regularity of `similaritySourceProfile` for $\delta \ge 0$,
$p, \mathrm{Ste} > 0$, $\beta \ge 0$, and locally integrable $\beta(\xi) e^{\xi^2}$. -/
theorem contDiffOn_one_similaritySourceProfile {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    ContDiffOn ℝ 1 (similaritySourceProfile δ p Ste β)
      (Set.Icc 0 (similaritySourceLambda δ p Ste β)) := by
  have hlam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  exact (contDiffOn_one_kirchhoffPhiInv hδ hp).comp
    (contDiffOn_one_similaritySourcePsi hlam (hint _ hlam))
    fun _ hη ↦ (similaritySourcePsi_mem_Icc hδ hp hSte hβ_nonneg hint hη).1

/-- $C^\infty([0, \lambda))$ smoothness of `similaritySourceProfile` up to $\eta = 0$ and across
$(0, \lambda)$ for arbitrary $p > 0$ whenever $\beta \in C^\infty([0, \lambda))$. -/
theorem contDiffOn_infty_similaritySourceProfile_Ico {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hβ_smooth : ContDiffOn ℝ ∞ β (Set.Ico 0 (similaritySourceLambda δ p Ste β))) :
    ContDiffOn ℝ ∞ (similaritySourceProfile δ p Ste β)
      (Set.Ico 0 (similaritySourceLambda δ p Ste β)) := by
  set lam := similaritySourceLambda δ p Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  have hconv : ContDiffOn ℝ ∞ (fun η ↦ ∫ ξ in (0 : ℝ)..η, β ξ * Real.exp (ξ ^ 2) *
      (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) (Set.Ico 0 lam) := fun x hx ↦ by
    let b := (x + lam) / 2
    have hb0 : 0 < b := by dsimp [b]; linarith [hx.1, hx.2]
    have hxb : x < b := by dsimp [b]; linarith [hx.2]
    have hblam : b < lam := by dsimp [b]; linarith [hx.2]
    have hg : ContDiffOn ℝ ∞ (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) (Set.Icc 0 b) :=
      (hβ_smooth.mono (fun u hu ↦ ⟨hu.1, hu.2.trans_lt hblam⟩ : Set.Icc 0 b ⊆ Set.Ico 0 lam)).mul
        (by fun_prop : ContDiff ℝ ∞ fun ξ : ℝ ↦ Real.exp (ξ ^ 2)).contDiffOn
    have hnhds : Set.Icc 0 b ∈ 𝓝[Set.Ico 0 lam] x :=
      mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hxb, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
    exact (contDiffOn_infty_erf_conv hb0 hg x ⟨hx.1, hxb.le⟩).mono_of_mem_nhdsWithin hnhds
  have hpsi : ContDiffOn ℝ ∞ (similaritySourcePsi δ p Ste β lam) (Set.Ico 0 lam) :=
    (contDiffOn_const.sub (((contDiffOn_const.mul contDiff_erf.contDiffOn).div_const Ste).mul
      contDiffOn_const)).add (contDiffOn_const.mul hconv)
  exact (contDiffOn_infty_kirchhoffPhiInv_Ioi hδ hp).comp hpsi
    fun _ hη ↦ similaritySourcePsi_pos_of_mem_Ico hδ hp hSte hβ_nonneg hint hη

/-- Global $C^\infty([0, \lambda])$ smoothness of `similaritySourceProfile` when
$p = m \in \mathbb{N}$ is positive and $\beta \in C^\infty([0, \lambda])$. -/
theorem contDiffOn_infty_similaritySourceProfile_nat {δ Ste : ℝ} {m : ℕ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hβ_smooth : ContDiffOn ℝ ∞ β (Set.Icc 0 (similaritySourceLambda δ (m : ℝ) Ste β))) :
    ContDiffOn ℝ ∞ (similaritySourceProfile δ (m : ℝ) Ste β)
      (Set.Icc 0 (similaritySourceLambda δ (m : ℝ) Ste β)) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  set lam := similaritySourceLambda δ (m : ℝ) Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  have hpsi_smooth : ContDiffOn ℝ ∞ (similaritySourcePsi δ (m : ℝ) Ste β lam) (Set.Icc 0 lam) := by
    have hg_smooth : ContDiffOn ℝ ∞ (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) (Set.Icc 0 lam) :=
      hβ_smooth.mul (by fun_prop : ContDiff ℝ ∞ fun ξ : ℝ ↦ Real.exp (ξ ^ 2)).contDiffOn
    have herf_smooth : ContDiffOn ℝ ∞
        (fun η ↦ 1 + (δ / ((m : ℝ) + 1)) -
          (Real.sqrt Real.pi * TauCeti.Real.erf η / Ste) *
            (2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) + lam * Real.exp (lam ^ 2)))
        (Set.Icc 0 lam) :=
      contDiffOn_const.sub (((contDiffOn_const.mul contDiff_erf.contDiffOn).div_const Ste).mul
        contDiffOn_const)
    exact herf_smooth.add (contDiffOn_const.mul (contDiffOn_infty_erf_conv hlam hg_smooth))
  exact (contDiffOn_infty_kirchhoffPhiInv_nat hδ m hm).comp hpsi_smooth
    fun _ hη ↦ (similaritySourcePsi_mem_Icc hδ hp hSte hβ_nonneg hint hη).1

/-- `similaritySourceProfile` solves `IsReducedStefanODESol` on $[0, \lambda]$ whenever $\beta$ is
continuous on $(0, \lambda)$ and $\xi \mapsto \beta(\xi) e^{\xi^2}$ is locally integrable. -/
theorem isReducedStefanODESol_similaritySourceProfile {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b)
    (hβ_cont : ContinuousOn β (Set.Ioo 0 (similaritySourceLambda δ p Ste β))) :
    let lam := similaritySourceLambda δ p Ste β; let y := similaritySourceProfile δ p Ste β
    IsReducedStefanODESol δ p Ste lam (similaritySourceODERhs Ste β) y := by
  dsimp only; set lam := similaritySourceLambda δ p Ste β
  have hlam : 0 < lam := similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  exact (isReducedStefanODESol_similaritySource_iff hp hδ hlam
    (contDiffOn_one_similaritySourceProfile hδ hp hSte hβ_nonneg hint)
    (fun η _ ↦ similaritySourceProfile_nonneg δ p Ste β η)
    (hint lam hlam) hβ_cont).mpr
    ⟨similaritySourceCharFn_similaritySourceLambda hδ hp hSte hβ_nonneg hint,
      fun _ hη ↦ similaritySourceProfile_functional_eq hδ hp hSte hβ_nonneg hint hη⟩

/-- Existence, $C^1([0, \lambda])$ regularity, and uniqueness for the coupled $(\varphi_1, \Psi_1)$
functional problem when $p, \delta, \mathrm{Ste} > 0$, $\beta \ge 0$ on $[0, \infty)$, and
$\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, b]$ for every $b > 0$. -/
theorem exists_unique_similaritySource_functional_sol {δ p Ste : ℝ} {β : ℝ → ℝ}
    (hp : 0 < p) (hδ : 0 < δ) (hSte : 0 < Ste) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    let lam := similaritySourceLambda δ p Ste β; let y := similaritySourceProfile δ p Ste β
    0 < lam ∧ ContDiffOn ℝ 1 y (Set.Icc 0 lam) ∧
    (∀ η ∈ Set.Icc 0 lam, 0 ≤ y η) ∧ similaritySourceCharFn Ste β lam = 1 + δ / (p + 1) ∧
    (∀ η ∈ Set.Icc 0 lam,
      y η * (1 + (δ / (p + 1)) * y η ^ p) = similaritySourcePsi δ p Ste β lam η) ∧
    ∀ (lam' : ℝ) (y' : ℝ → ℝ), 0 < lam' → (∀ η ∈ Set.Icc 0 lam', 0 ≤ y' η) →
      similaritySourceCharFn Ste β lam' = 1 + δ / (p + 1) →
      (∀ η ∈ Set.Icc 0 lam',
        y' η * (1 + (δ / (p + 1)) * y' η ^ p) = similaritySourcePsi δ p Ste β lam' η) →
      lam' = lam ∧ Set.EqOn y' y (Set.Icc 0 lam) := by
  dsimp only; refine ⟨similaritySourceLambda_pos hδ.le hp hSte hβ_nonneg hint,
    contDiffOn_one_similaritySourceProfile hδ.le hp hSte hβ_nonneg hint,
    fun η _ ↦ similaritySourceProfile_nonneg δ p Ste β η,
    similaritySourceCharFn_similaritySourceLambda hδ.le hp hSte hβ_nonneg hint,
    fun _ hη ↦ similaritySourceProfile_functional_eq hδ.le hp hSte hβ_nonneg hint hη,
    fun lam' y' hlam' hy'_nonneg hchar' hfunc' ↦ ?_⟩
  have hlam_eq := (similaritySourceCharFn_eq_iff hδ.le hp hSte hβ_nonneg hint hlam'.le).mp hchar'
  subst hlam_eq; refine ⟨rfl, fun η hη ↦ ?_⟩
  have hphi' : kirchhoffPhi δ p (y' η) =
      similaritySourcePsi δ p Ste β (similaritySourceLambda δ p Ste β) η := by
    rw [kirchhoffPhi_eq_mul hp (hy'_nonneg η hη), hfunc' η hη]
  exact (kirchhoffPhi_eq_iff hδ.le hp (hy'_nonneg η hη)
    (similaritySourcePsi_mem_Icc hδ.le hp hSte hβ_nonneg hint hη).1).mp hphi'

/-- Counterexample refuting the sign `- \lambda \exp(\lambda^2)` in the paper's Kirchhoff
integral formula (Equation (2.8), `main.tex:215`): for the admissible zero source $\beta = 0$,
$\delta = 1$, $p = 1$, $\mathrm{Ste} = 1$, and $\lambda = \mathrm{similaritySourceLambda}$, at
$\eta = \lambda$ (where $y(\lambda) = 0$) the literal right-hand side with `- lam * exp (lam ^ 2)`
evaluates to $3 \ne 0$. -/
theorem not_literal_similaritySource_kirchhoff_eq :
    let β : ℝ → ℝ := fun _ ↦ 0
    have hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2))
        MeasureTheory.volume 0 b := fun b _ ↦ by
      simp [β]
    let lam := similaritySourceLambda 1 1 1 β
    let y := similaritySourceProfile 1 1 1 β
    y lam * (1 + (1 / ((1 : ℝ) + 1)) * y lam ^ (1 : ℝ)) ≠
      1 + 1 / ((1 : ℝ) + 1) -
        (Real.sqrt Real.pi * TauCeti.Real.erf lam / 1) *
          (2 * (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2)) - lam * Real.exp (lam ^ 2)) +
        (2 * Real.sqrt Real.pi / 1) *
          (∫ ξ in (0 : ℝ)..lam, β ξ * Real.exp (ξ ^ 2) *
            (TauCeti.Real.erf lam - TauCeti.Real.erf ξ)) := by
  dsimp only
  have hint : ∀ b > 0, IntervalIntegrable (fun x : ℝ ↦ (0 : ℝ) * Real.exp (x ^ 2))
      MeasureTheory.volume 0 b := fun b _ ↦ by simp
  set lam := similaritySourceLambda 1 1 1 (fun _ ↦ 0)
  have hchar := similaritySourceCharFn_similaritySourceLambda (δ := 1) (p := 1) (Ste := 1)
    (β := fun _ ↦ 0) zero_le_one zero_lt_one zero_lt_one (fun _ _ ↦ le_rfl) hint
  have hylam : similaritySourceProfile 1 1 1 (fun _ ↦ 0) lam = 0 :=
    similaritySourceProfile_similaritySourceLambda (δ := 1) (p := 1) (Ste := 1)
      (β := fun _ ↦ 0) zero_le_one zero_lt_one zero_lt_one (fun _ _ ↦ le_rfl) hint
  simp only [similaritySourceCharFn_def, intervalIntegral.integral_zero, mul_zero,
    add_zero, div_one] at hchar
  simp only [hylam, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_sub,
    div_one, add_zero]
  intro hbad
  nlinarith [show (Real.sqrt Real.pi * lam) * Real.exp (lam ^ 2) * TauCeti.Real.erf lam =
    Real.sqrt Real.pi * TauCeti.Real.erf lam * (lam * Real.exp (lam ^ 2)) by ring]

/-- Failure of $C^2([0, \lambda])$ regularity at $\eta = \lambda$ for $\beta = 0$ and every
exponent $0 < p < 1$ when $\delta > 0$ and $\mathrm{Ste} > 0$. -/
theorem not_contDiffOn_two_similaritySourceProfile_zero_of_lt_one {δ p Ste : ℝ}
    (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1) (hSte : 0 < Ste) :
    ¬ ContDiffOn ℝ 2 (similaritySourceProfile δ p Ste (fun _ ↦ 0))
      (Set.Icc 0 (similaritySourceLambda δ p Ste (fun _ ↦ 0))) := by
  intro hy2
  have hint : ∀ b > 0, IntervalIntegrable (fun x : ℝ ↦ (0 : ℝ) * Real.exp (x ^ 2))
      MeasureTheory.volume 0 b := fun b _ ↦ by simp
  set lam := similaritySourceLambda δ p Ste (fun _ ↦ 0)
  set y := similaritySourceProfile δ p Ste (fun _ ↦ 0)
  set Ψ := similaritySourcePsi δ p Ste (fun _ ↦ 0) lam
  have hlam : 0 < lam := similaritySourceLambda_pos hδ.le hp hSte (fun _ _ ↦ le_rfl) hint
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 lam) := uniqueDiffOn_Icc hlam
  have hode := isReducedStefanODESol_similaritySourceProfile hδ.le hp hSte
    (fun _ _ ↦ le_rfl) hint continuousOn_const
  have hy2_succ : ContDiffOn ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) y (Set.Icc 0 lam) := by
    convert hy2 using 2; norm_num
  obtain ⟨_, _, hy1⟩ := (contDiffOn_succ_iff_derivWithin huniq).mp hy2_succ
  obtain ⟨hy1_diff, hy2_cont⟩ := (contDiffOn_one_iff_derivWithin huniq).mp hy1
  set y₁ := derivWithin y (Set.Icc 0 lam); set y₂ := derivWithin y₁ (Set.Icc 0 lam)
  have hΨ_eq : ∀ z ∈ Set.Icc 0 lam, Ψ z = kirchhoffPhi δ p (y z) := fun z hz ↦ by
    rw [kirchhoffPhi_eq_mul hp (similaritySourceProfile_nonneg δ p Ste (fun _ ↦ 0) z)]
    exact (similaritySourceProfile_functional_eq hδ.le hp hSte
      (fun _ _ ↦ le_rfl) hint hz).symm
  have hy_hasDerivAt : ∀ z ∈ Set.Ioo 0 lam, HasDerivAt y (y₁ z) z := fun z hz ↦ by
    have hd := (hode.contDiffOn.differentiableOn one_ne_zero z
      (Set.Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)
    simpa [y₁, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] using hd.hasDerivAt
  have hy1_hasDerivAt : ∀ z ∈ Set.Ioo 0 lam, HasDerivAt y₁ (y₂ z) z := fun z hz ↦ by
    have hd := (hy1_diff z (Set.Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)
    simpa [y₂, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] using hd.hasDerivAt
  have hΨ_deriv1 : ∀ z ∈ Set.Ioo 0 lam, deriv Ψ z = (1 + δ * y z ^ p) * y₁ z := fun z hz ↦ by
    have hcomp := (hasDerivAt_kirchhoffPhi (δ := δ) hp).comp z (hy_hasDerivAt z hz)
    have hev : kirchhoffPhi δ p ∘ y =ᶠ[𝓝 z] Ψ :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hz.1 hz.2) fun u hu ↦ (hΨ_eq u hu).symm
    exact (hcomp.congr_of_eventuallyEq hev.symm).deriv
  have hrel : ∀ η ∈ Set.Ioo 0 lam, y η ^ (1 - p) * deriv (deriv Ψ) η =
      δ * p * y₁ η ^ 2 + y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η := fun η hη ↦ by
    have hy_pos : 0 < y η :=
      (similaritySourceProfile_mem_Ioo hδ.le hp hSte (fun _ _ ↦ le_rfl) hint hη).1
    have hpow : HasDerivAt (fun z ↦ 1 + δ * y z ^ p) (δ * (p * y η ^ (p - 1) * y₁ η)) η :=
      ((hasDerivAt_const η (1 : ℝ)).add
        (((hy_hasDerivAt η hη).rpow_const (Or.inl hy_pos.ne')).const_mul δ)).congr_deriv (by ring)
    have hev : (fun z ↦ (1 + δ * y z ^ p) * y₁ z) =ᶠ[𝓝 η] deriv Ψ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hη.1 hη.2) fun z hz ↦ (hΨ_deriv1 z hz).symm
    have hΨ2 := ((hpow.mul (hy1_hasDerivAt η hη)).congr_of_eventuallyEq hev.symm).deriv
    have hrpow_cancel : y η ^ (1 - p) * y η ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hy_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    rw [hΨ2]; linear_combination (δ * p * y₁ η ^ 2) * hrpow_cancel
  have hneBot : (𝓝[Set.Ioo 0 lam] lam).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlam.ne]; exact right_mem_Icc.mpr hlam.le
  have hlam_mem : lam ∈ Set.Icc 0 lam := right_mem_Icc.mpr hlam.le
  have hy_lim : Tendsto y (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    have h := ((hy2.continuousOn lam hlam_mem).mono Set.Ioo_subset_Icc_self).tendsto
    rwa [show y lam = 0 from similaritySourceProfile_similaritySourceLambda hδ.le hp
      hSte (fun _ _ ↦ le_rfl) hint] at h
  have hy_sub_lim : Tendsto (fun η ↦ y η ^ (1 - p)) (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hp1).ne'] using
      hy_lim.rpow_const (Or.inr (sub_pos.mpr hp1).le)
  have hy_p_lim : Tendsto (fun η ↦ y η ^ p) (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using hy_lim.rpow_const (Or.inr hp.le)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    have heq : Ψ = fun η ↦ 1 + δ / (p + 1) -
        (Real.sqrt Real.pi * TauCeti.Real.erf η / Ste) * (lam * Real.exp (lam ^ 2)) := by
      ext η; simp [Ψ]
    rw [heq]; have := contDiff_erf; fun_prop
  have hlhs_lim : Tendsto (fun η ↦ y η ^ (1 - p) * deriv (deriv Ψ) η)
      (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    simpa using hy_sub_lim.mul
      ((hΨ_smooth.iterate_deriv 2).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hy1_lim : Tendsto y₁ (𝓝[Set.Ioo 0 lam] lam) (𝓝 (-(2 * lam / Ste))) := by
    have h := ((hy1.continuousOn lam hlam_mem).mono Set.Ioo_subset_Icc_self).tendsto
    rwa [show y₁ lam = -(2 * lam / Ste) from hode.derivWithin_lam] at h
  have hrhs_lim :
      Tendsto (fun η ↦ δ * p * y₁ η ^ 2 + y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η)
      (𝓝[Set.Ioo 0 lam] lam) (𝓝 (δ * p * (-(2 * lam / Ste)) ^ 2)) := by
    simpa using (tendsto_const_nhds.mul (hy1_lim.pow 2)).add
      ((hy_sub_lim.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hy_p_lim))).mul
        ((hy2_cont lam hlam_mem).mono Set.Ioo_subset_Icc_self).tendsto)
  have heq_lim := tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr' (eventually_nhdsWithin_of_forall fun η hη ↦ (hrel η hη).symm))
  have hpos_rhs : 0 < δ * p * (-(2 * lam / Ste)) ^ 2 := by
    have hne : -(2 * lam / Ste) ≠ 0 := neg_ne_zero.mpr (by positivity); positivity
  linarith

/-- Counterexample refuting $C^2([0, \lambda])$ (and hence $C^\infty([0, \lambda])$) endpoint
regularity for non-integer $p > 0$: for $\beta = 0$, $\delta = 1$, $p = 1 / 2$, and
$\mathrm{Ste} = 1$, `similaritySourceProfile 1 (1 / 2) 1 0` is not $C^2$ on $[0, \lambda]$. -/
theorem not_contDiffOn_two_similaritySourceProfile_zero_half :
    ¬ ContDiffOn ℝ 2 (similaritySourceProfile 1 (1 / 2) 1 (fun _ ↦ 0))
      (Set.Icc 0 (similaritySourceLambda 1 (1 / 2) 1 (fun _ ↦ 0))) :=
  not_contDiffOn_two_similaritySourceProfile_zero_of_lt_one zero_lt_one
    (by norm_num) (by norm_num) zero_lt_one

/-- Concrete counterexample showing that `similaritySourceProfile 1 (1 / 2) 1 0` is not
$C^\infty([0, \lambda])$. -/
theorem not_contDiffOn_infty_similaritySourceProfile_zero_half :
    ¬ ContDiffOn ℝ ∞ (similaritySourceProfile 1 (1 / 2) 1 (fun _ ↦ 0))
      (Set.Icc 0 (similaritySourceLambda 1 (1 / 2) 1 (fun _ ↦ 0))) :=
  fun h ↦ not_contDiffOn_two_similaritySourceProfile_zero_half (h.of_le (by simp))

/-- Pointwise continuity of $\beta$ is necessary for classical ODE/PDE solvability under $H_\beta$:
modifying $\beta = 0$ at the single interior point $\eta = \lambda / 2$ preserves
`IsAdmissibleSimilaritySource β` ($H_\beta$) and the functional equations (2.7)–(2.8), yet the
zero-source solution fails `IsReducedStefanODESol` and `IsOnePhaseStefanSol`. -/
theorem not_isReducedStefanODESol_of_discontinuous_beta :
    let lam := similaritySourceLambda 1 1 1 (fun _ ↦ 0)
    let y := similaritySourceProfile 1 1 1 (fun _ ↦ 0)
    let β : ℝ → ℝ := fun η ↦ if η = lam / 2 then 1 else 0
    IsAdmissibleSimilaritySource β ∧
      ¬ IsReducedStefanODESol 1 1 1 lam (similaritySourceODERhs 1 β) y ∧
      ¬ IsOnePhaseStefanSol 1 1 1 1 0 1 1 1 (similarityHeatSource 1 1 1 β)
          (similarityTemp 0 1 1 y) (similarityFreeBoundary 1 lam) := by
  dsimp only
  let lam := similaritySourceLambda 1 1 1 (fun _ ↦ 0)
  let y := similaritySourceProfile 1 1 1 (fun _ ↦ 0)
  let β : ℝ → ℝ := fun η ↦ if η = lam / 2 then 1 else 0
  have hint0 : ∀ b > 0, IntervalIntegrable (fun ξ : ℝ ↦ (0 : ℝ) * Real.exp (ξ ^ 2))
      MeasureTheory.volume 0 b := fun _ _ ↦ by simp
  have hlam : 0 < lam := similaritySourceLambda_pos zero_le_one zero_lt_one zero_lt_one
    (fun _ _ ↦ le_rfl) hint0
  have hη : lam / 2 ∈ Set.Ioo 0 lam := ⟨by positivity, half_lt_self hlam⟩
  have hβ_ae : β =ᵐ[MeasureTheory.volume] (0 : ℝ → ℝ) :=
    Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (lam / 2))) fun η hne ↦ by
      simp [β, mem_compl_singleton_iff.mp hne]
  have h_adm : IsAdmissibleSimilaritySource β :=
    ⟨fun _ _ ↦ (integrableOn_zero).congr_fun_ae (hβ_ae.symm.filter_mono ae_restrict_le),
     fun _ _ ↦ (integrableOn_zero).congr_fun_ae
       ((hβ_ae.symm.mono fun η h ↦ by simp [← h]).filter_mono ae_restrict_le)⟩
  have h_not_ode : ¬ IsReducedStefanODESol 1 1 1 lam (similaritySourceODERhs 1 β) y := fun hbad ↦ by
    have h0 := (isReducedStefanODESol_similaritySourceProfile zero_le_one zero_lt_one zero_lt_one
      (fun _ _ ↦ le_rfl) hint0 continuousOn_const).ode hη
    have h1 := hbad.ode hη
    have hβ1 : β (lam / 2) = 1 := by simp [β]
    rw [similaritySourceODERhs_apply] at h0; rw [similaritySourceODERhs_apply, hβ1] at h1
    linarith
  have h_not_pde : ¬ IsOnePhaseStefanSol 1 1 1 1 0 1 1 1 (similarityHeatSource 1 1 1 β)
      (similarityTemp 0 1 1 y) (similarityFreeBoundary 1 lam) := fun hpde ↦ by
    have ha : thermalDiffusivity 1 1 1 = 1 := by simp
    have hSte : stefanNumber 1 1 0 1 = 1 := by simp
    have hy_reg := contDiffOn_one_similaritySourceProfile zero_le_one zero_lt_one zero_lt_one
      (fun _ _ ↦ le_rfl) hint0
    have hpde' : IsOnePhaseStefanSol 1 1 1 1 0 1 1 1
        (similarityHeatSource 1 1 (thermalDiffusivity 1 1 1) β)
        (similarityTemp 0 1 (thermalDiffusivity 1 1 1) y)
        (similarityFreeBoundary (thermalDiffusivity 1 1 1) lam) := by simp only [ha]; exact hpde
    have hode := (isOnePhaseStefanSol_similaritySource_iff zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one hlam hy_reg).mp hpde'
    rw [hSte] at hode; exact h_not_ode hode
  exact ⟨h_adm, h_not_ode, h_not_pde⟩

/-! ### 4. Main Section 2.1 PDE existence, uniqueness, and temperature bounds -/

/-- Classical existence of the similarity solution to the one-phase Stefan PDE with similarity-type
heat source $H_1$ when $\rho, l, k_0, c_0 > 0$, $\theta_f < \theta_0$, $\delta \ge 0$, $p > 0$,
$\beta \ge 0$ on $[0, \infty)$, $\beta$ is continuous on $(0, \infty)$, and
$\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, b]$ for every $b > 0$. -/
theorem isOnePhaseStefanSol_similaritySourceProfile {ρ l k₀ c₀ θf θ₀ δ p : ℝ} {β : ℝ → ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 ≤ δ) (hp : 0 < p) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hβ_cont : ContinuousOn β (Set.Ioi 0))
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let lam := similaritySourceLambda δ p Ste β; let y := similaritySourceProfile δ p Ste β
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (similarityHeatSource ρ l a β)
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) := by
  dsimp only
  have hSte : 0 < stefanNumber c₀ l θf θ₀ := stefanNumber_pos hc₀ hl hθ
  have hlam : 0 < similaritySourceLambda δ p (stefanNumber c₀ l θf θ₀) β :=
    similaritySourceLambda_pos hδ hp hSte hβ_nonneg hint
  exact (isOnePhaseStefanSol_similaritySource_iff hρ hl hk₀ hc₀ hθ hlam
    (contDiffOn_one_similaritySourceProfile hδ hp hSte hβ_nonneg hint)).mpr
    (isReducedStefanODESol_similaritySourceProfile hδ hp hSte hβ_nonneg hint
      (hβ_cont.mono Set.Ioo_subset_Ioi_self))

/-- Existence and uniqueness of the classical similarity solution to the nonlinear one-phase Stefan
problem with similarity-type heat source $H_1$ when $\rho, l, k_0, c_0, \delta, p > 0$,
$\theta_f < \theta_0$, $\beta \ge 0$ on $[0, \infty)$, $\beta$ is continuous on $(0, \infty)$, and
$\xi \mapsto \beta(\xi) e^{\xi^2}$ is integrable on $[0, b]$ for every $b > 0$ (in particular,
under `IsAdmissibleSimilaritySource β`). -/
theorem exists_unique_similaritySource_stefan_sol {ρ l k₀ c₀ θf θ₀ δ p : ℝ} {β : ℝ → ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 < δ) (hp : 0 < p) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hβ_cont : ContinuousOn β (Set.Ioi 0))
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let lam := similaritySourceLambda δ p Ste β; let y := similaritySourceProfile δ p Ste β
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (similarityHeatSource ρ l a β)
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) ∧
    ∀ (lam' : ℝ) (y' : ℝ → ℝ), 0 < lam' → ContDiffOn ℝ 1 y' (Set.Icc 0 lam') →
      IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
        (similarityHeatSource ρ l a β)
        (similarityTemp θf θ₀ a y') (similarityFreeBoundary a lam') →
      lam' = lam ∧ Set.EqOn y' y (Set.Icc 0 lam) ∧
      (∀ t, similarityFreeBoundary a lam' t = similarityFreeBoundary a lam t) ∧
      (∀ t > 0, ∀ x ∈ Set.Icc 0 (similarityFreeBoundary a lam t),
        similarityTemp θf θ₀ a y' x t = similarityTemp θf θ₀ a y x t) := by
  dsimp only
  have ha : 0 < thermalDiffusivity k₀ ρ c₀ := thermalDiffusivity_pos hk₀ hρ hc₀
  have hSte : 0 < stefanNumber c₀ l θf θ₀ := stefanNumber_pos hc₀ hl hθ
  refine ⟨isOnePhaseStefanSol_similaritySourceProfile hρ hl hk₀ hc₀ hθ hδ.le hp hβ_nonneg
      hβ_cont hint,
    fun lam' y' hlam' hy'_reg hsol' ↦ ?_⟩
  have hode' := (isOnePhaseStefanSol_similaritySource_iff hρ hl hk₀ hc₀ hθ hlam' hy'_reg).mp hsol'
  obtain ⟨hchar', hfunc'⟩ := (isReducedStefanODESol_similaritySource_iff hp hδ.le hlam' hy'_reg
    (fun _ hη ↦ hode'.nonneg hη) (hint lam' hlam') (hβ_cont.mono Set.Ioo_subset_Ioi_self)).mp hode'
  obtain ⟨hlam_eq, hy_eq⟩ := (exists_unique_similaritySource_functional_sol hp hδ hSte hβ_nonneg
    hint).2.2.2.2.2 lam' y' hlam' (fun _ hη ↦ hode'.nonneg hη) hchar' hfunc'
  subst hlam_eq; refine ⟨rfl, hy_eq, fun _ ↦ rfl, fun t ht x hx ↦ ?_⟩
  rw [similarityTemp_def, similarityTemp_def, hy_eq ((mem_Icc_similarityEta_iff ha ht).mpr hx)]

/-- Strict interior liquid-phase temperature bounds $\theta_f < \theta(x, t) < \theta_0$ for
$t > 0$ and $0 < x < s(t)$ under the similarity-type heat source $H_1$. -/
theorem similaritySource_temp_bounds {ρ l k₀ c₀ θf θ₀ δ p : ℝ} {β : ℝ → ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 ≤ δ) (hp : 0 < p) (hβ_nonneg : ∀ η ≥ 0, 0 ≤ β η)
    (hint : ∀ b > 0, IntervalIntegrable (fun ξ ↦ β ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 b) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let lam := similaritySourceLambda δ p Ste β; let y := similaritySourceProfile δ p Ste β
    ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
      θf < similarityTemp θf θ₀ a y x t ∧ similarityTemp θf θ₀ a y x t < θ₀ := by
  dsimp only
  have ha : 0 < thermalDiffusivity k₀ ρ c₀ := thermalDiffusivity_pos hk₀ hρ hc₀
  have hSte : 0 < stefanNumber c₀ l θf θ₀ := stefanNumber_pos hc₀ hl hθ
  have hθ_sub : 0 < θ₀ - θf := sub_pos.mpr hθ
  intro t ht x hx
  obtain ⟨hy_pos, hy_lt⟩ := similaritySourceProfile_mem_Ioo hδ hp hSte hβ_nonneg hint
    ((mem_Ioo_similarityEta_iff ha ht).mpr hx)
  rw [similarityTemp_def]; exact ⟨by nlinarith, by nlinarith⟩

/-! ### 5. Particular exponential heat source $\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$ -/

/-- Particular Gaussian similarity source profile $\beta_{\exp}(\eta) = \frac{1}{2} \exp(-\eta^2)$
studied in Section 2.2 of `arXiv:2201.04436v1`. -/
@[expose] def expSimilarityBeta (η : ℝ) : ℝ := (1 / 2) * Real.exp (-η ^ 2)
theorem expSimilarityBeta_def (η : ℝ) : expSimilarityBeta η = (1 / 2) * Real.exp (-η ^ 2) := rfl
@[simp, grind =]
theorem expSimilarityBeta_apply (η : ℝ) : expSimilarityBeta η = (1 / 2) * Real.exp (-η ^ 2) := rfl
/-- Nonnegativity of `expSimilarityBeta` everywhere on $\mathbb{R}$. -/
theorem expSimilarityBeta_nonneg (η : ℝ) : 0 ≤ expSimilarityBeta η := by
  rw [expSimilarityBeta_def]; positivity
/-- Global $C^\infty$ smoothness of `expSimilarityBeta`. -/
theorem contDiff_expSimilarityBeta : ContDiff ℝ ∞ expSimilarityBeta := by
  rw [show expSimilarityBeta = fun η : ℝ ↦ (1 / 2) * Real.exp (-η ^ 2) from rfl]; fun_prop
/-- Exact cancellation $\beta_{\exp}(\eta) e^{\eta^2} = \frac{1}{2}$. -/
theorem expSimilarityBeta_mul_exp (η : ℝ) :
    expSimilarityBeta η * Real.exp (η ^ 2) = 1 / 2 := by
  rw [expSimilarityBeta_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
/-- Local integrability of $\eta \mapsto \beta_{\exp}(\eta) e^{\eta^2}$ on $[0, b]$ for every
$b \in \mathbb{R}$. -/
theorem intervalIntegrable_expSimilarityBeta_mul_exp (b : ℝ) :
    IntervalIntegrable (fun η ↦ expSimilarityBeta η * Real.exp (η ^ 2))
      MeasureTheory.volume 0 b := by
  simp_rw [expSimilarityBeta_mul_exp]; exact intervalIntegrable_const
/-- Counterexample showing that $\eta \mapsto \beta_{\exp}(\eta) e^{\eta^2} = \frac{1}{2}$ is not
integrable on $(M, +\infty)$ for any $M \in \mathbb{R}$ (far-field clause of $H_\beta$). -/
theorem not_integrableOn_Ioi_expSimilarityBeta_mul_exp {M : ℝ} :
    ¬ IntegrableOn (fun η ↦ expSimilarityBeta η * Real.exp (η ^ 2)) (Set.Ioi M)
      MeasureTheory.volume := by
  simp only [expSimilarityBeta_mul_exp]
  intro h
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi M) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.congr_fun (h.const_mul (2 : ℝ))
      (fun _ _ ↦ by norm_num) measurableSet_Ioi
  have htop := h1.lintegral_lt_top
  simp [Real.volume_Ioi] at htop

/-- Closed-form characteristic function $\varphi_{1,\exp}(x)$ for the exponential source
$\beta_{\exp}(\eta) = \frac{1}{2} \exp(-\eta^2)$:
$\varphi_{1,\exp}(x) = \frac{1}{\mathrm{Ste}} (e^{-x^2} - 1) +
\frac{\sqrt{\pi}}{\mathrm{Ste}} x\,\mathrm{erf}(x) (e^{x^2} + 1)$. -/
@[expose] def expSimilarityCharFn (Ste x : ℝ) : ℝ :=
  (1 / Ste) * (Real.exp (-x ^ 2) - 1) +
    (Real.sqrt Real.pi / Ste) * x * TauCeti.Real.erf x * (Real.exp (x ^ 2) + 1)
theorem expSimilarityCharFn_def (Ste x : ℝ) :
    expSimilarityCharFn Ste x =
      (1 / Ste) * (Real.exp (-x ^ 2) - 1) +
        (Real.sqrt Real.pi / Ste) * x * TauCeti.Real.erf x * (Real.exp (x ^ 2) + 1) := rfl
@[simp, grind =]
theorem expSimilarityCharFn_apply (Ste x : ℝ) :
    expSimilarityCharFn Ste x =
      (1 / Ste) * (Real.exp (-x ^ 2) - 1) +
        (Real.sqrt Real.pi / Ste) * x * TauCeti.Real.erf x * (Real.exp (x ^ 2) + 1) := rfl
/-- Exact evaluation
`similaritySourceCharFn Ste expSimilarityBeta x = expSimilarityCharFn Ste x`. -/
theorem similaritySourceCharFn_expSimilarityBeta_eq (Ste x : ℝ) :
    similaritySourceCharFn Ste expSimilarityBeta x = expSimilarityCharFn Ste x := by
  have hint_eq : (∫ ξ in (0 : ℝ)..x, Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * expSimilarityBeta ξ) =
      (1 / 2) * (∫ ξ in (0 : ℝ)..x, TauCeti.Real.erf ξ) := by
    have hfn : (fun ξ ↦ Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * expSimilarityBeta ξ) =
        fun ξ ↦ (1 / 2) * TauCeti.Real.erf ξ := by
      ext ξ
      calc
        Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ * expSimilarityBeta ξ
          = (expSimilarityBeta ξ * Real.exp (ξ ^ 2)) * TauCeti.Real.erf ξ := by ring
        _ = (1 / 2) * TauCeti.Real.erf ξ := by rw [expSimilarityBeta_mul_exp]
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [similaritySourceCharFn_def, hint_eq, integral_erf, expSimilarityCharFn_def]
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp; ring
/-- Closed-form Kirchhoff right-hand side $\Psi_{1,\exp}(\eta)$ for the exponential source
$\beta_{\exp}(\eta) = \frac{1}{2} \exp(-\eta^2)$:
$\Psi_{1,\exp}(\eta) = 1 + \frac{\delta}{p + 1} + \frac{1}{\mathrm{Ste}} (1 - e^{-\eta^2}) -
\frac{\sqrt{\pi}}{\mathrm{Ste}} \lambda\,\mathrm{erf}(\eta) (1 + e^{\lambda^2})$. -/
@[expose] def expSimilarityPsi (δ p Ste lam η : ℝ) : ℝ :=
  1 + δ / (p + 1) + (1 / Ste) * (1 - Real.exp (-η ^ 2)) -
    (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf η * (1 + Real.exp (lam ^ 2))
theorem expSimilarityPsi_def (δ p Ste lam η : ℝ) :
    expSimilarityPsi δ p Ste lam η =
      1 + δ / (p + 1) + (1 / Ste) * (1 - Real.exp (-η ^ 2)) -
        (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf η * (1 + Real.exp (lam ^ 2)) := rfl
@[simp, grind =]
theorem expSimilarityPsi_apply (δ p Ste lam η : ℝ) :
    expSimilarityPsi δ p Ste lam η =
      1 + δ / (p + 1) + (1 / Ste) * (1 - Real.exp (-η ^ 2)) -
        (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf η * (1 + Real.exp (lam ^ 2)) := rfl
/-- Exact evaluation
`similaritySourcePsi δ p Ste expSimilarityBeta lam η = expSimilarityPsi δ p Ste lam η`. -/
theorem similaritySourcePsi_expSimilarityBeta_eq (δ p Ste lam η : ℝ) :
    similaritySourcePsi δ p Ste expSimilarityBeta lam η = expSimilarityPsi δ p Ste lam η := by
  have hint1 : (∫ ξ in (0 : ℝ)..lam, expSimilarityBeta ξ * Real.exp (ξ ^ 2)) = lam / 2 := by
    simp_rw [expSimilarityBeta_mul_exp]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hint2 : (∫ ξ in (0 : ℝ)..η, expSimilarityBeta ξ * Real.exp (ξ ^ 2) *
      (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) =
      (1 / 2) * ((∫ _ in (0 : ℝ)..η, TauCeti.Real.erf η) -
        ∫ ξ in (0 : ℝ)..η, TauCeti.Real.erf ξ) := by
    simp_rw [expSimilarityBeta_mul_exp]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (TauCeti.Real.continuous_erf.intervalIntegrable 0 η)]
  rw [similaritySourcePsi_def, hint1, hint2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    integral_erf, expSimilarityPsi_def]
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp; ring
/-- Closed-form quadratic root formula at $p = 1$ for the exponential source
$\beta_{\exp}(\eta) = \frac{1}{2} \exp(-\eta^2)$ on $[0, \lambda]$ when $\delta > 0$ and
$\mathrm{Ste} > 0$:
$y(\eta) = \frac{\sqrt{1 + 2\delta \Psi_{1,\exp}(\eta)} - 1}{\delta}$. -/
theorem expSimilarityProfile_one_eq_sqrt {δ Ste η : ℝ} (hδ : 0 < δ) (hSte : 0 < Ste)
    (hη : η ∈ Set.Icc 0 (similaritySourceLambda δ 1 Ste expSimilarityBeta)) :
    similaritySourceProfile δ 1 Ste expSimilarityBeta η =
      (Real.sqrt (1 + 2 * δ * expSimilarityPsi δ 1 Ste
        (similaritySourceLambda δ 1 Ste expSimilarityBeta) η) - 1) / δ := by
  have hpsi_nonneg : 0 ≤ expSimilarityPsi δ 1 Ste
      (similaritySourceLambda δ 1 Ste expSimilarityBeta) η := by
    rw [← similaritySourcePsi_expSimilarityBeta_eq]
    exact (similaritySourcePsi_mem_Icc hδ.le zero_lt_one hSte
      (fun _ _ ↦ expSimilarityBeta_nonneg _)
      (fun b _ ↦ intervalIntegrable_expSimilarityBeta_mul_exp b) hη).1
  rw [similaritySourceProfile_def, similaritySourcePsi_expSimilarityBeta_eq]
  exact kirchhoffPhiInv_one_eq_sqrt hδ hpsi_nonneg

/-- $C^\infty([0, \lambda))$ smoothness of the exponential-source profile for arbitrary $p > 0$. -/
theorem contDiffOn_infty_expSimilarityProfile_Ico {δ p Ste : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) :
    ContDiffOn ℝ ∞ (similaritySourceProfile δ p Ste expSimilarityBeta)
      (Set.Ico 0 (similaritySourceLambda δ p Ste expSimilarityBeta)) :=
  contDiffOn_infty_similaritySourceProfile_Ico hδ hp hSte (fun _ _ ↦ expSimilarityBeta_nonneg _)
    (fun b _ ↦ intervalIntegrable_expSimilarityBeta_mul_exp b) contDiff_expSimilarityBeta.contDiffOn

/-- Counterexample refuting the sign typos in the paper's exponential-source equations
(Equation (2.16), `main.tex:326`, and Equation (2.17), `main.tex:330`): at $\delta = 1$, $p = 1$,
$\mathrm{Ste} = 1$, and the unique positive root $\lambda$ of the true characteristic equation,
the literal left-hand side of Equation (2.16) does not equal $1 + \delta / (p + 1)$. -/
theorem not_literal_expSimilarity_char_eq :
    let lam := similaritySourceLambda 1 1 1 expSimilarityBeta
    (1 / (1 : ℝ)) * (1 - Real.exp (-lam ^ 2)) +
      (Real.sqrt Real.pi / 1) * lam * TauCeti.Real.erf lam * (Real.exp (lam ^ 2) - 1) ≠
      1 + 1 / ((1 : ℝ) + 1) := by
  dsimp only
  have hint : ∀ b > 0, IntervalIntegrable (fun η ↦ expSimilarityBeta η * Real.exp (η ^ 2))
      MeasureTheory.volume 0 b := fun b _ ↦ intervalIntegrable_expSimilarityBeta_mul_exp b
  set lam := similaritySourceLambda 1 1 1 expSimilarityBeta
  have hlam : 0 < lam := similaritySourceLambda_pos zero_le_one zero_lt_one zero_lt_one
    (fun _ _ ↦ expSimilarityBeta_nonneg _) hint
  have hchar := similaritySourceCharFn_similaritySourceLambda (δ := 1) (p := 1) (Ste := 1)
    (β := expSimilarityBeta) zero_le_one zero_lt_one zero_lt_one
    (fun _ _ ↦ expSimilarityBeta_nonneg _) hint
  rw [similaritySourceCharFn_expSimilarityBeta_eq, expSimilarityCharFn_def] at hchar
  let g : ℝ → ℝ := fun x ↦ Real.sqrt Real.pi * x * TauCeti.Real.erf x - (1 - Real.exp (-x ^ 2))
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by have := contDiff_erf; dsimp [g]; fun_prop) fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have h1 := (((hasDerivAt_id x).const_mul (Real.sqrt Real.pi)).mul
      (TauCeti.Real.hasDerivAt_erf x)).sub (((hasDerivAt_pow 2 x).neg.exp).const_sub (1 : ℝ))
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    have herf_pos : 0 < TauCeti.Real.erf x := TauCeti.Real.erf_pos hx
    have hd : HasDerivAt g (Real.sqrt Real.pi * TauCeti.Real.erf x) x :=
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp; field_simp; ring)
    rw [hd.deriv]; positivity
  have hg_pos : 0 < g lam := by
    simpa [g] using hg_mono (le_rfl : (0 : ℝ) ≤ 0) hlam.le hlam
  dsimp [g] at hg_pos; intro hbad
  change (1 / (1 : ℝ)) * (Real.exp (-lam ^ 2) - 1) +
      (Real.sqrt Real.pi / 1) * lam * TauCeti.Real.erf lam * (Real.exp (lam ^ 2) + 1) =
    1 + 1 / ((1 : ℝ) + 1) at hchar
  simp only [div_one, one_mul] at hchar hbad; ring_nf at hchar hbad; linarith

/-- Existence, uniqueness, explicit characteristic/Kirchhoff equations, and $C^1([0, \lambda])$
regularity for the one-phase Stefan problem with the exponential similarity heat source
$\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$ (see `contDiffOn_infty_expSimilarityProfile_Ico` for
$C^\infty([0, \lambda))$ regularity and `contDiffOn_infty_similaritySourceProfile_nat` with
`contDiff_expSimilarityBeta` for $C^\infty([0, \lambda])$ when $p \in \mathbb{N}_{>0}$). -/
theorem exists_unique_expSimilarity_stefan_sol {ρ l k₀ c₀ θf θ₀ δ p : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 < δ) (hp : 0 < p) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let lam := similaritySourceLambda δ p Ste expSimilarityBeta
    let y := similaritySourceProfile δ p Ste expSimilarityBeta
    0 < lam ∧ ContDiffOn ℝ 1 y (Set.Icc 0 lam) ∧
    expSimilarityCharFn Ste lam = 1 + δ / (p + 1) ∧
    (∀ η ∈ Set.Icc 0 lam, y η * (1 + (δ / (p + 1)) * y η ^ p) = expSimilarityPsi δ p Ste lam η) ∧
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (similarityHeatSource ρ l a expSimilarityBeta)
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) ∧
    ∀ (lam' : ℝ) (y' : ℝ → ℝ), 0 < lam' → ContDiffOn ℝ 1 y' (Set.Icc 0 lam') →
      IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
        (similarityHeatSource ρ l a expSimilarityBeta)
        (similarityTemp θf θ₀ a y') (similarityFreeBoundary a lam') →
      lam' = lam ∧ Set.EqOn y' y (Set.Icc 0 lam) := by
  dsimp only
  have hSte : 0 < stefanNumber c₀ l θf θ₀ := stefanNumber_pos hc₀ hl hθ
  have hβ_nonneg : ∀ η ≥ 0, 0 ≤ expSimilarityBeta η := fun _ _ ↦ expSimilarityBeta_nonneg _
  have hint : ∀ b > 0, IntervalIntegrable (fun η ↦ expSimilarityBeta η * Real.exp (η ^ 2))
      MeasureTheory.volume 0 b := fun b _ ↦ intervalIntegrable_expSimilarityBeta_mul_exp b
  obtain ⟨hsol, hunique⟩ := exists_unique_similaritySource_stefan_sol hρ hl hk₀ hc₀ hθ hδ hp
    hβ_nonneg contDiff_expSimilarityBeta.continuous.continuousOn hint
  have hchar := similaritySourceCharFn_similaritySourceLambda hδ.le hp hSte hβ_nonneg hint
  rw [similaritySourceCharFn_expSimilarityBeta_eq] at hchar
  refine ⟨similaritySourceLambda_pos hδ.le hp hSte hβ_nonneg hint,
    contDiffOn_one_similaritySourceProfile hδ.le hp hSte hβ_nonneg hint,
    hchar, fun η hη ↦ ?_, hsol, fun lam' y' hlam' hy' hsol' ↦ ?_⟩
  · rw [← similaritySourcePsi_expSimilarityBeta_eq]
    exact similaritySourceProfile_functional_eq hδ.le hp hSte hβ_nonneg hint hη
  · exact ⟨(hunique lam' y' hlam' hy' hsol').1, (hunique lam' y' hlam' hy' hsol').2.1⟩

private lemma expSimilarityWitness_sol_bounds {p : ℝ} (hp : 0 < p) :
    let a := thermalDiffusivity 5 2 7; let Ste := stefanNumber 7 3 273 373
    let lam := similaritySourceLambda 2 p Ste expSimilarityBeta
    let y := similaritySourceProfile 2 p Ste expSimilarityBeta
    0 < a ∧ 0 < Ste ∧ 0 < lam ∧
      IsOnePhaseStefanSol 2 3 5 7 273 373 2 p
        (similarityHeatSource 2 3 a expSimilarityBeta)
        (similarityTemp 273 373 a y) (similarityFreeBoundary a lam) ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
        273 < similarityTemp 273 373 a y x t ∧ similarityTemp 273 373 a y x t < 373 := by
  dsimp only
  have ha := thermalDiffusivity_pos (k₀ := 5) (ρ := 2) (c₀ := 7)
    (by norm_num) (by norm_num) (by norm_num)
  have hSte := stefanNumber_pos (c₀ := 7) (l := 3) (θf := 273) (θ₀ := 373)
    (by norm_num) (by norm_num) (by norm_num)
  have hβ : ∀ η ≥ 0, 0 ≤ expSimilarityBeta η := fun _ _ ↦ expSimilarityBeta_nonneg _
  have hint : ∀ b > 0, IntervalIntegrable (fun η ↦ expSimilarityBeta η * Real.exp (η ^ 2))
      MeasureTheory.volume 0 b := fun b _ ↦ intervalIntegrable_expSimilarityBeta_mul_exp b
  exact ⟨ha, hSte, similaritySourceLambda_pos (by norm_num) hp hSte hβ hint,
    isOnePhaseStefanSol_similaritySourceProfile (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hp hβ
      contDiff_expSimilarityBeta.continuous.continuousOn hint,
    similaritySource_temp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hp hβ hint⟩

/-- Non-degenerate intended-domain witness with concrete non-unit physical parameters
($\rho = 2$, $l = 3$, $k_0 = 5$, $c_0 = 7$, $\theta_f = 273$, $\theta_0 = 373$, $\delta = 2$,
$p = 3 / 2$, $\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$), exhibiting a classical similarity
solution $(\theta, s)$ with $273 < \theta(x, t) < 373$ across the open liquid domain. -/
theorem exists_concrete_expSimilarity_stefan_witness :
    ∃ (θ : ℝ → ℝ → ℝ) (s : ℝ → ℝ), (∀ t > 0, 0 < s t) ∧
      IsOnePhaseStefanSol 2 3 5 7 273 373 2 (3 / 2)
        (similarityHeatSource 2 3 (thermalDiffusivity 5 2 7) expSimilarityBeta) θ s ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), 273 < θ x t ∧ θ x t < 373 := by
  obtain ⟨ha, _, hlam, hsol, hbds⟩ := expSimilarityWitness_sol_bounds (p := 3 / 2) (by norm_num)
  exact ⟨_, _, fun t ht ↦ similarityFreeBoundary_pos ha hlam ht, hsol, hbds⟩

/-- Smooth natural-exponent intended-domain witness at $p = 2$ ($\rho = 2$, $l = 3$, $k_0 = 5$,
$c_0 = 7$, $\theta_f = 273$, $\theta_0 = 373$, $\delta = 2$,
$\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$), exhibiting a $C^\infty([0, \lambda])$ similarity profile
solving the one-phase Stefan PDE with strict temperature bounds. -/
theorem exists_concrete_smooth_expSimilarity_stefan_witness :
    let a := thermalDiffusivity 5 2 7
    ∃ (lam : ℝ) (y : ℝ → ℝ), 0 < lam ∧ ContDiffOn ℝ ∞ y (Set.Icc 0 lam) ∧
      IsOnePhaseStefanSol 2 3 5 7 273 373 2 2
        (similarityHeatSource 2 3 a expSimilarityBeta)
        (similarityTemp 273 373 a y) (similarityFreeBoundary a lam) ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
        273 < similarityTemp 273 373 a y x t ∧ similarityTemp 273 373 a y x t < 373 := by
  dsimp only
  obtain ⟨_, hSte, hlam, hsol, hbds⟩ := expSimilarityWitness_sol_bounds (p := 2) (by norm_num)
  have hsmooth := contDiffOn_infty_similaritySourceProfile_nat (δ := 2) (m := 2)
    (by norm_num) (by norm_num) hSte (fun _ _ ↦ expSimilarityBeta_nonneg _)
    (fun b _ ↦ intervalIntegrable_expSimilarityBeta_mul_exp b)
    contDiff_expSimilarityBeta.contDiffOn
  push_cast at hsmooth; exact ⟨_, _, hlam, hsmooth, hsol, hbds⟩

end Papers.arxiv_2201_04436.PDE
