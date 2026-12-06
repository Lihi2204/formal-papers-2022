module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02743.MainTheorem

/-!
# Example 2.1 and Corollary 2.1: Signed Conjunction Confidence Regions

This module formalizes Example 2.1 and Corollary 2.1 of Thomas Maullin-Sapey,
Armin Schwartzman, and Thomas E. Nichols, *"Spatial Confidence Regions for Combinations of
Excursion Sets in Image Analysis"* (`arXiv:2201.02743v1`):

1. **Reflection transformation and signed conjunction excursion sets**:
   * the reflection transformation $\tilde{\mu}^i(s) = c + \delta_i(\mu^i(s) - c)$ for
     $\delta_i \in \{-1, 1\}$ (`signedField`, giving $\tilde{\mu}^1 = \mu^1$ and
     $\tilde{\mu}^2 = 2c - \mu^2$ when $\delta_1 = 1, \delta_2 = -1$),
   * signed conjunction excursion sets $\mathcal{F}_c(\delta) = \bigcap_{i \in \mathcal{M}}
     (\mathcal{A}_c^i)^{\delta_i}$ (`signedConjExcursionSet`) and boundary segments
     $\partial^\alpha \mathcal{F}_c(\delta)$ (`signedBoundarySegment`),
   * proof that $\mathcal{F}_c(\delta) = \tilde{\mathcal{F}}_c$,
     $\partial(\mathcal{F}_c(\delta)) = \partial \tilde{\mathcal{F}}_c$, and
     $\partial^\alpha \mathcal{F}_c(\delta) = \partial^\alpha \tilde{\mathcal{F}}_c$ directly
     from the Section 2.2 regularity assumptions
     (`signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity`,
     `frontier_signedConjExcursionSet_eq_conjLevelSet`,
     `signedBoundarySegment_eq_boundarySegment_signedField`).
2. **Signed confidence regions and Corollary 2.1**:
   * the signed confidence regions
     $$\hat{\mathcal{F}}_c^+(a, \delta) =
       \bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
         +\delta_i a\right\}^{\delta_i}, \qquad
     \hat{\mathcal{F}}_c^-(a, \delta) =
       \bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
         -\delta_i a\right\}^{\delta_i},$$
   * the signed boundary maximum statistic $H_\delta(G)$ (`signedBoundaryMaxStat`) and its
     continuity (`continuous_signedBoundaryMaxStat`),
   * the Portmanteau sandwich (`prob_signed_lt_le_liminf_and_limsup_le_prob_le`) and asymptotic
     coverage convergence (`tendsto_prob_signedConfRegion_inclusion`) directly under Assumptions
     2.2.1–2.2.3.

## Main declarations

* `Papers.arxiv_2201_02743.signedField`, `Papers.arxiv_2201_02743.signedCtsField`:
  the reflected fields $\tilde{\mu}^i(s) = c + \delta_i(\mu^i(s) - c)$ and
  $\tilde{G}^i(s) = \delta_i G^i(s)$ of Example 2.1.
* `Papers.arxiv_2201_02743.signedConjExcursionSet`,
  `Papers.arxiv_2201_02743.signedBoundarySegment`,
  `Papers.arxiv_2201_02743.signedLowerConfRegion`,
  `Papers.arxiv_2201_02743.signedUpperConfRegion`,
  `Papers.arxiv_2201_02743.signedBoundaryMaxStat`: carriers for Corollary 2.1.
* `Papers.arxiv_2201_02743.signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity`,
  `Papers.arxiv_2201_02743.frontier_signedConjExcursionSet_eq_conjLevelSet`,
  `Papers.arxiv_2201_02743.signedBoundarySegment_eq_boundarySegment_signedField`: set and
  boundary equivalence with the reflected conjunction system.
* `Papers.arxiv_2201_02743.prob_signed_lt_le_liminf_and_limsup_le_prob_le`,
  `Papers.arxiv_2201_02743.tendsto_prob_signedConfRegion_inclusion`: Corollary 2.1.

## Source correspondence

* Example 2.1 & Corollary 2.1 (`JASA-template.tex:240-256`):
  `signedField`, `signedField_neg_one`, `signedCtsField`, `signedConjExcursionSet`,
  `signedBoundarySegment`, `signedLowerConfRegion`, `signedUpperConfRegion`,
  `signedBoundaryMaxStat`, `tendsto_prob_signedConfRegion_inclusion`.

## Formalization notes

* In **Corollary 2.1 (`JASA-template.tex:250`)** of `arXiv:2201.02743v1`, the displayed set
  comprehensions omit the sign factor $\delta_i$ on $\pm a$; the definitions
  `signedLowerConfRegion` and `signedUpperConfRegion` include the factor $\delta_i$ matching the
  reflection transformation $\tilde{\mu}^i = c + \delta_i(\mu^i - c)$ of Example 2.1. See
  `Papers.arxiv_2201_02743.DisjunctionCorollaries` for the literal printed definitions and
  `Papers.arxiv_2201_02743.NonVacuity` for the standing-hypothesis counterexample.
* `Corollary1Proof` assumes `[CompactSpace S]` (`JASA-template.tex:97`) and
  `tendsto_prob_signedConfRegion_inclusion` makes explicit `hcont_a : P' {ω' | H_δ(G ω') = a} = 0`
  (`JASA-template.tex:248-256`); the unconditional Portmanteau sandwich
  `prob_signed_lt_le_liminf_and_limsup_le_prob_le` is proved without `hcont_a`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_02743

/-! ### Example 2.1 reflection transformation and signed conjunction carriers -/

section SignedConjunctionCarriers

variable {ι S : Type*}

/-- The reflected field $\tilde{\mu}^i(s) = c + \delta_i(\mu^i(s) - c)$ of Example 2.1 for a sign
vector $\delta : \mathcal{M} \to \mathbb{Z}$ with $\delta_i \in \{-1, 1\}$. -/
def signedField (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (i : ι) (s : S) : ℝ :=
  c + (δ i : ℝ) * (μ i s - c)

/-- Definitional unfolding of `signedField`. -/
theorem signedField_def (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (i : ι) (s : S) :
    signedField μ c δ i s = c + (δ i : ℝ) * (μ i s - c) := by rfl

/-- When $\delta_i = 1$, $\tilde{\mu}^i(s) = \mu^i(s)$ (Example 2.1). -/
@[simp, grind =]
theorem signedField_one (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) {i : ι} (hδ : δ i = 1) (s : S) :
    signedField μ c δ i s = μ i s := by
  simp [signedField, hδ]

/-- When $\delta_i = -1$, $\tilde{\mu}^i(s) = 2c - \mu^i(s)$ (Example 2.1, line 242). -/
@[simp, grind =]
theorem signedField_neg_one (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) {i : ι} (hδ : δ i = -1) (s : S) :
    signedField μ c δ i s = 2 * c - μ i s := by
  simp only [signedField, hδ, Int.cast_neg, Int.cast_one]
  ring

/-- Standardizing the reflected field $\tilde{\mu}^i$ at threshold $c$ multiplies the standardized
field $g^i$ by $\delta_i$: $\tilde{g}^i(s) = \delta_i g^i(s)$. -/
theorem stdField_signedField (μ σ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (i : ι) (s : S) :
    stdField (signedField μ c δ) σ c i s = (δ i : ℝ) * stdField μ σ c i s := by
  rw [stdField_def, stdField_def, signedField_def]
  ring

/-- The CLT standardized error field of the reflected estimator $\tilde{\hat{\mu}}_n^i$ and target
$\tilde{\mu}^i$ equals $\delta_i G_n^i(s)$ (Example 2.1, line 242). -/
theorem stdErrorField_signedField (μHat μ σ : ι → S → ℝ) (c τ : ℝ) (δ : ι → ℤ) (i : ι) (s : S) :
    stdErrorField (signedField μHat c δ) (signedField μ c δ) σ τ i s =
      (δ i : ℝ) * stdErrorField μHat μ σ τ i s := by
  rw [stdErrorField_def, stdErrorField_def, signedField_def, signedField_def]
  ring

/-- For $\delta_i \in \{-1, 1\}$, the individual level set $\partial \mathcal{A}_c^i$ is preserved
by reflection $\tilde{\mu}^i = c + \delta_i(\mu^i - c)$. -/
theorem excursionLevelSet_signedField (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) {i : ι}
    (hδ : δ i = 1 ∨ δ i = -1) :
    excursionLevelSet (signedField μ c δ) c i = excursionLevelSet μ c i := by
  ext s
  simp only [mem_excursionLevelSet_iff]
  rcases hδ with h1 | hneg1
  · rw [signedField_one μ c δ h1]
  · rw [signedField_neg_one μ c δ hneg1]
    constructor <;> intro h <;> linarith

/-- The sign-multiplied continuous random field $\tilde{G}^i(s) = \delta_i G^i(s)$ in
$C(S, \mathcal{M} \to \mathbb{R})$. -/
def signedCtsField [TopologicalSpace S] (δ : ι → ℤ) (f : C(S, ι → ℝ)) : C(S, ι → ℝ) where
  toFun s i := (δ i : ℝ) * f s i
  continuous_toFun := continuous_pi fun i ↦
    continuous_const.mul ((continuous_apply i).comp f.continuous)

@[simp, grind =]
theorem signedCtsField_apply [TopologicalSpace S] (δ : ι → ℤ) (f : C(S, ι → ℝ)) (s : S) (i : ι) :
    signedCtsField δ f s i = (δ i : ℝ) * f s i := by rfl

variable [TopologicalSpace S]

/-- The signed conjunction excursion set
$\mathcal{F}_c(\delta) = \bigcap_{i \in \mathcal{M}} (\mathcal{A}_c^i)^{\delta_i}$ of
Corollary 2.1. -/
def signedConjExcursionSet (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) : Set S :=
  ⋂ i : ι, signedSet (excursionSet μ c i) (δ i)

/-- Definitional unfolding of `signedConjExcursionSet`. -/
theorem signedConjExcursionSet_def (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) :
    signedConjExcursionSet μ c δ = ⋂ i : ι, signedSet (excursionSet μ c i) (δ i) := by rfl

/-- The boundary segment $\partial^\alpha \mathcal{F}_c(\delta)$ of the signed conjunction
excursion set $\mathcal{F}_c(\delta)$:
$$\partial^\alpha \mathcal{F}_c(\delta) =
  \partial \mathcal{F}_c(\delta) \cap
    \left(\bigcap_{i \in \alpha} \partial \mathcal{A}_c^i\right) \cap
    \left(\bigcap_{j \notin \alpha} (\partial \mathcal{A}_c^j)^c\right).$$ -/
def signedBoundarySegment (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (α : Finset ι) : Set S :=
  frontier (signedConjExcursionSet μ c δ) ∩
    (⋂ i ∈ α, excursionLevelSet μ c i) ∩
    (⋂ j ∉ α, (excursionLevelSet μ c j)ᶜ)

/-- Definitional unfolding of `signedBoundarySegment`. -/
theorem signedBoundarySegment_def (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (α : Finset ι) :
    signedBoundarySegment μ c δ α =
      frontier (signedConjExcursionSet μ c δ) ∩
        (⋂ i ∈ α, excursionLevelSet μ c i) ∩
        (⋂ j ∉ α, (excursionLevelSet μ c j)ᶜ) := by rfl

/-- The repaired lower (inner) confidence region of Corollary 2.1:
$$\hat{\mathcal{F}}_c^+(a, \delta) =
  \bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
    +\delta_i a\right\}^{\delta_i}.$$ -/
def signedLowerConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  ⋂ i : ι, signedSet {s : S | (δ i : ℝ) * a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)

/-- Definitional unfolding of `signedLowerConfRegion`. -/
theorem signedLowerConfRegion_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    signedLowerConfRegion μHat σ c τ a δ =
      ⋂ i : ι, signedSet {s : S | (δ i : ℝ) * a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i) := by rfl

/-- The repaired upper (outer) confidence region of Corollary 2.1:
$$\hat{\mathcal{F}}_c^-(a, \delta) =
  \bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
    -\delta_i a\right\}^{\delta_i}.$$ -/
def signedUpperConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  ⋂ i : ι, signedSet {s : S | -(δ i : ℝ) * a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)

/-- Definitional unfolding of `signedUpperConfRegion`. -/
theorem signedUpperConfRegion_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    signedUpperConfRegion μHat σ c τ a δ =
      ⋂ i : ι, signedSet {s : S | -(δ i : ℝ) * a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i) := by rfl

/-- The signed lower confidence region expressed in terms of an error field
$f : S \to \mathcal{M} \to \mathbb{R}$. -/
def signedFieldLowerConfRegion (μ σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ)
    (f : S → ι → ℝ) : Set S :=
  ⋂ i : ι, signedSet {s : S | (δ i : ℝ) * a ≤ τ⁻¹ * stdField μ σ c i s + f s i} (δ i)

/-- The signed upper confidence region expressed in terms of an error field
$f : S \to \mathcal{M} \to \mathbb{R}$. -/
def signedFieldUpperConfRegion (μ σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ)
    (f : S → ι → ℝ) : Set S :=
  ⋂ i : ι, signedSet {s : S | -(δ i : ℝ) * a ≤ τ⁻¹ * stdField μ σ c i s + f s i} (δ i)

/-- When $f(s, i) = G_n^i(s)$, `signedLowerConfRegion` and `signedUpperConfRegion` coincide with
`signedFieldLowerConfRegion` and `signedFieldUpperConfRegion`. -/
theorem signedConfRegion_eq_signedFieldConfRegion (μHat μ σ : ι → S → ℝ) (c τ a : ℝ)
    (δ : ι → ℤ) (f : S → ι → ℝ) (hf : ∀ i s, f s i = stdErrorField μHat μ σ τ i s) :
    signedLowerConfRegion μHat σ c τ a δ = signedFieldLowerConfRegion μ σ c τ a δ f ∧
      signedUpperConfRegion μHat σ c τ a δ = signedFieldUpperConfRegion μ σ c τ a δ f := by
  have heq (i : ι) (s : S) :
      τ⁻¹ * stdField μHat σ c i s = τ⁻¹ * stdField μ σ c i s + f s i := by
    rw [hf i s, inv_mul_stdField_eq_add_stdErrorField]
  constructor <;> simp only [signedLowerConfRegion, signedUpperConfRegion,
    signedFieldLowerConfRegion, signedFieldUpperConfRegion, heq]

/-- Inclusion event set in $C(S, \mathcal{M} \to \mathbb{R})$ for the signed conjunction confidence
regions of Corollary 2.1. -/
def signedConfInclusionSet (μ σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set C(S, ι → ℝ) :=
  {f : C(S, ι → ℝ) |
    signedFieldLowerConfRegion μ σ c τ a δ f ⊆ signedConjExcursionSet μ c δ ∧
      signedConjExcursionSet μ c δ ⊆ signedFieldUpperConfRegion μ σ c τ a δ f}

@[simp, grind =]
theorem mem_signedConfInclusionSet_iff {μ σ : ι → S → ℝ} {c τ a : ℝ} {δ : ι → ℤ}
    {f : C(S, ι → ℝ)} :
    f ∈ signedConfInclusionSet μ σ c τ a δ ↔
      signedFieldLowerConfRegion μ σ c τ a δ f ⊆ signedConjExcursionSet μ c δ ∧
        signedConjExcursionSet μ c δ ⊆ signedFieldUpperConfRegion μ σ c τ a δ f := Iff.rfl

/-- The signed boundary maximum statistic of Corollary 2.1:
$$H_\delta(G) = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
  \left(\sup_{s \in \partial^\alpha \mathcal{F}_c(\delta)}
    \left|\min_{i \in \alpha} (\delta_i G^i(s))\right|\right).$$ -/
noncomputable def signedBoundaryMaxStat [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ)
    (δ : ι → ℤ) (f : C(S, ι → ℝ)) : ℝ :=
  boundaryMaxStat (signedField μ c δ) c (signedCtsField δ f)

/-- Definitional unfolding of `signedBoundaryMaxStat`. -/
theorem signedBoundaryMaxStat_def [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ)
    (δ : ι → ℤ) (f : C(S, ι → ℝ)) :
    signedBoundaryMaxStat μ c δ f =
      boundaryMaxStat (signedField μ c δ) c (signedCtsField δ f) := by rfl

end SignedConjunctionCarriers

/-! ### Proof of Corollary 2.1 directly from Section 2.2 assumptions -/

section Corollary1Proof

variable {N : ℕ} {ι : Type*} {S : Set (EuclideanSpace ℝ (Fin N))}

/-- For any sign vector $\delta : \mathcal{M} \to \mathbb{Z}$, the map
$f \mapsto \tilde{f} = (\delta_i f^i)_{i \in \mathcal{M}}$ on $C(S, \mathcal{M} \to \mathbb{R})$
is continuous. -/
theorem continuous_signedCtsField (δ : ι → ℤ) :
    Continuous (signedCtsField δ : C(S, ι → ℝ) → C(S, ι → ℝ)) := by
  let g : C(ι → ℝ, ι → ℝ) :=
    ⟨fun x i ↦ (δ i : ℝ) * x i, continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)⟩
  exact g.continuous_postcomp

/-- Continuity of the signed boundary maximum functional $f \mapsto H_\delta(f)$. -/
theorem continuous_signedBoundaryMaxStat [CompactSpace S] [Fintype ι] [Nonempty ι]
    (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) :
    Continuous (signedBoundaryMaxStat μ c δ : C(S, ι → ℝ) → ℝ) :=
  (continuous_boundaryMaxStat (signedField μ c δ) c).comp (continuous_signedCtsField δ)

/-- If $(\mu, \sigma, \tau, \hat{\mu}_n, \mathcal{G}_n, G)$ satisfies Assumption 2.2.1
(`ExcursionCLT`), then the reflected system
$(\tilde{\mu}, \sigma, \tau, \tilde{\hat{\mu}}_n, \tilde{\mathcal{G}}_n, \tilde{G})$ also
satisfies Assumption 2.2.1. -/
theorem ExcursionCLT.signed {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G) (c : ℝ) (δ : ι → ℤ) :
    ExcursionCLT S P P' (signedField μ c δ) σ τ (fun n ω ↦ signedField (μHat n ω) c δ)
      (fun n ω ↦ signedCtsField δ (𝒢 n ω)) (fun ω' ↦ signedCtsField δ (G ω')) where
  sigma_pos := hclt.sigma_pos
  sigma_bdd := hclt.sigma_bdd
  tau_pos := hclt.tau_pos
  tau_tendsto := hclt.tau_tendsto
  stdError_eq := by
    filter_upwards [hclt.stdError_eq] with n hn ω i s
    rw [signedCtsField_apply, hn ω i s, stdErrorField_signedField]
  tendstoInDistribution := by
    let _ : MeasurableSpace C(S, ι → ℝ) := borel C(S, ι → ℝ)
    have _ : BorelSpace C(S, ι → ℝ) := ⟨rfl⟩
    exact hclt.tendstoInDistribution.continuous_comp (continuous_signedCtsField δ)

/-- If $(\mu, \sigma, \hat{\mu}_n)$ satisfies Assumption 2.2.2 (`ExcursionContinuity`), then the
reflected system $(\tilde{\mu}, \sigma, \tilde{\hat{\mu}}_n)$ also satisfies Assumption 2.2.2. -/
theorem ExcursionContinuity.signed {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hcont : ExcursionContinuity S μ σ μHat c) (δ : ι → ℤ) :
    ExcursionContinuity S (signedField μ c δ) σ (fun n ω ↦ signedField (μHat n ω) c δ) c where
  continuous_stdTarget i := by
    have heq : stdField (signedField μ c δ) σ c i = fun s ↦ (δ i : ℝ) * stdField μ σ c i s :=
      funext (stdField_signedField μ σ c δ i)
    rw [heq]
    exact continuous_const.mul (hcont.continuous_stdTarget i)
  eventually_continuous_stdEst := by
    filter_upwards [hcont.eventually_continuous_stdEst] with n hn ω i
    have heq : stdField (signedField (μHat n ω) c δ) σ c i =
        fun s ↦ (δ i : ℝ) * stdField (μHat n ω) σ c i s :=
      funext (stdField_signedField (μHat n ω) σ c δ i)
    rw [heq]
    exact continuous_const.mul (hn ω i)

/-- Under the Section 2.2 regularity assumptions on the reflected field
$\tilde{\mu}^i = c + \delta_i(\mu^i - c)$, the signed conjunction excursion set
$\mathcal{F}_c(\delta) = \bigcap_{i \in \mathcal{M}} (\mathcal{A}_c^i)^{\delta_i}$ coincides with
the conjunction excursion set $\tilde{\mathcal{F}}_c$ of the reflected field $\tilde{\mu}$. -/
theorem signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity [Fintype ι]
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c) :
    signedConjExcursionSet μ c δ = conjExcursionSet (signedField μ c δ) c := by
  ext s
  simp only [signedConjExcursionSet_def, mem_iInter, mem_conjExcursionSet_iff]
  constructor
  · intro hs i
    rcases hδ i with h1 | hneg1
    · have hi := hs i
      rw [h1, signedSet_one, mem_excursionSet_iff] at hi
      rwa [signedField_one μ c δ h1]
    · have hi := hs i
      rw [hneg1, signedSet_neg_one] at hi
      have hclosed : IsClosed {z : S | stdField μ σ c i z ≤ 0} :=
        isClosed_le (hcont.continuous_stdTarget i) continuous_const
      have hsub : (excursionSet μ c i)ᶜ ⊆ {z : S | stdField μ σ c i z ≤ 0} := by
        intro z hz
        simp only [mem_compl_iff, mem_excursionSet_iff, not_le] at hz
        rw [Set.mem_ofPred_eq, stdField_def]
        exact (div_neg_of_neg_of_pos (sub_neg.2 hz) (hσ i z)).le
      have hgs : stdField μ σ c i s ≤ 0 := (hclosed.closure_subset_iff.2 hsub) hi
      rw [stdField_def] at hgs
      have hμs : μ i s ≤ c := sub_nonpos.1 ((div_nonpos_iff.1 hgs).resolve_left
        (fun h ↦ (hσ i s).not_ge h.2)).1
      rw [signedField_neg_one μ c δ hneg1]
      linarith
  · intro hs i
    rcases hδ i with h1 | hneg1
    · rw [h1, signedSet_one, mem_excursionSet_iff]
      simpa [signedField_one μ c δ h1] using hs i
    · rw [hneg1, signedSet_neg_one]
      have hμs : μ i s ≤ c := by
        have := hs i
        rw [signedField_neg_one μ c δ hneg1] at this
        linarith
      rcases lt_or_eq_of_le hμs with hlt | heq
      · exact subset_closure (by simp [mem_excursionSet_iff, hlt])
      · have hs_lvl : s ∈ conjLevelSet (signedField μ c δ) c := by
          rw [mem_conjLevelSet_iff]
          refine ⟨hs, ⟨i, ?_⟩⟩
          rw [signedField_neg_one μ c δ hneg1, heq]
          ring
        refine Metric.mem_closure_iff.2 fun r hr ↦ ?_
        obtain ⟨z, hz_ball, hz_int⟩ := hreg.ball_inter_interior_nonempty s hs_lvl r hr
        have hz_conj : z ∈ conjExcursionSet (signedField μ c δ) c := interior_subset hz_int
        have hz_not_fr : z ∉ frontier (conjExcursionSet (signedField μ c δ) c) :=
          fun hfr ↦ hfr.2 hz_int
        rw [frontier_conjExcursionSet_eq_conjLevelSet hσ (hcont.signed δ) hreg] at hz_not_fr
        have hz_ne : signedField μ c δ i z ≠ c := fun hzi ↦
          hz_not_fr (mem_conjLevelSet_iff.2 ⟨mem_conjExcursionSet_iff.1 hz_conj, ⟨i, hzi⟩⟩)
        have hz_gt : c < signedField μ c δ i z :=
          lt_of_le_of_ne ((mem_conjExcursionSet_iff.1 hz_conj) i) hz_ne.symm
        rw [signedField_neg_one μ c δ hneg1] at hz_gt
        refine ⟨z, ?_, Metric.mem_ball'.1 hz_ball⟩
        simp [mem_excursionSet_iff, show μ i z < c by linarith]

/-- Under the Section 2.2 assumptions on the reflected system, the topological boundary
$\partial(\mathcal{F}_c(\delta))$ coincides with $\partial \tilde{\mathcal{F}}_c$. -/
theorem frontier_signedConjExcursionSet_eq_conjLevelSet [Fintype ι]
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c) :
    frontier (signedConjExcursionSet μ c δ) = conjLevelSet (signedField μ c δ) c := by
  rw [signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity hδ hσ hcont hreg]
  exact frontier_conjExcursionSet_eq_conjLevelSet hσ (hcont.signed δ) hreg

/-- Under the Section 2.2 assumptions on the reflected system, every boundary segment
$\partial^\alpha \mathcal{F}_c(\delta)$ coincides with
$\partial^\alpha \tilde{\mathcal{F}}_c$. -/
theorem signedBoundarySegment_eq_boundarySegment_signedField [Fintype ι]
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c) (α : Finset ι) :
    signedBoundarySegment μ c δ α = boundarySegment (signedField μ c δ) c α := by
  rw [signedBoundarySegment_def, boundarySegment_def,
    frontier_signedConjExcursionSet_eq_conjLevelSet hδ hσ hcont hreg]
  have hlvl (i : ι) : excursionLevelSet (signedField μ c δ) c i = excursionLevelSet μ c i :=
    excursionLevelSet_signedField μ c δ (hδ i)
  simp only [hlvl]

/-- Under the Section 2.2 assumptions on the reflected system, `signedBoundaryMaxStat` equals the
boundary maximum over `signedBoundarySegment`. -/
theorem signedBoundaryMaxStat_eq_sup_signedBoundarySegment [Fintype ι] [Nonempty ι]
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c) (f : C(S, ι → ℝ)) :
    signedBoundaryMaxStat μ c δ f =
      (nonemptyPowerset ι).attach.sup' (nonemptyPowerset_nonempty.attach)
        (fun α ↦ sSup (minAbsOn α.1 (mem_nonemptyPowerset_iff.1 α.2) (signedCtsField δ f) ''
          signedBoundarySegment μ c δ α.1)) := by
  rw [signedBoundaryMaxStat_def, boundaryMaxStat_def]
  congr 1
  ext α
  rw [segmentSup_def, signedBoundarySegment_eq_boundarySegment_signedField hδ hσ hcont hreg]

/-- Lower-inclusion monotonicity used across signed conjunction and disjunction proofs. -/
theorem signedFieldLowerConfRegion_subset_fieldConfRegion
    {μ σ : ι → S → ℝ} {c τ a a₁ : ℝ} {δ : ι → ℤ} (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hcont : ∀ i, Continuous (stdField μ σ c i)) (ha : a₁ ≤ a) (f : C(S, ι → ℝ)) :
    signedFieldLowerConfRegion μ σ c τ a δ f ⊆
      fieldConfRegion (signedField μ c δ) σ c τ a₁ (signedCtsField δ f) := by
  intro s hs
  rw [mem_fieldConfRegion_iff]
  intro i
  have hi := mem_iInter.1 hs i
  rw [stdField_signedField, signedCtsField_apply]
  rcases hδ i with h1 | hneg1
  · rw [h1, signedSet_one] at hi
    simp only [h1, Int.cast_one, one_mul, Set.mem_ofPred_eq] at hi ⊢
    linarith
  · rw [hneg1, signedSet_neg_one] at hi
    have hcont_fn : Continuous (fun z : S ↦ τ⁻¹ * stdField μ σ c i z + f z i) :=
      (continuous_const.mul (hcont i)).add ((continuous_apply i).comp f.continuous)
    have hclosed : IsClosed {z : S | τ⁻¹ * stdField μ σ c i z + f z i ≤ -a} :=
      isClosed_le hcont_fn continuous_const
    have hsub : {z : S | ((-1 : ℤ) : ℝ) * a ≤ τ⁻¹ * stdField μ σ c i z + f z i}ᶜ ⊆
        {z : S | τ⁻¹ * stdField μ σ c i z + f z i ≤ -a} := by
      intro z hz
      simp only [mem_compl_iff, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one,
        neg_one_mul, not_le] at hz
      exact hz.le
    have hle : τ⁻¹ * stdField μ σ c i s + f s i ≤ -a := (hclosed.closure_subset_iff.2 hsub) hi
    simp only [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg]
    linarith

/-- Upper-inclusion monotonicity used across signed conjunction and disjunction proofs. -/
theorem fieldConfRegion_subset_signedFieldUpperConfRegion
    {μ σ : ι → S → ℝ} {c τ a a₁ : ℝ} {δ : ι → ℤ} (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (ha : a₁ < a) (f : C(S, ι → ℝ)) :
    fieldConfRegion (signedField μ c δ) σ c τ (-a₁) (signedCtsField δ f) ⊆
      signedFieldUpperConfRegion μ σ c τ a δ f := by
  intro s hs
  refine mem_iInter.2 fun i ↦ ?_
  have hi := mem_fieldConfRegion_iff.1 hs i
  rw [stdField_signedField, signedCtsField_apply] at hi
  rcases hδ i with h1 | hneg1
  · rw [h1, signedSet_one]
    simp only [h1, Int.cast_one, one_mul, Set.mem_ofPred_eq] at hi ⊢
    linarith
  · rw [hneg1, signedSet_neg_one]
    refine subset_closure ?_
    simp only [mem_compl_iff, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one,
      neg_neg, one_mul, not_le]
    simp only [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg] at hi
    linarith

/-- Lower-inclusion reverse monotonicity used across signed conjunction and disjunction proofs. -/
theorem fieldConfRegion_subset_signedFieldLowerConfRegion
    {μ σ : ι → S → ℝ} {c τ a a₂ : ℝ} {δ : ι → ℤ} (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (ha : a < a₂) (f : C(S, ι → ℝ)) :
    fieldConfRegion (signedField μ c δ) σ c τ a₂ (signedCtsField δ f) ⊆
      signedFieldLowerConfRegion μ σ c τ a δ f := by
  intro s hs
  refine mem_iInter.2 fun i ↦ ?_
  have hi := mem_fieldConfRegion_iff.1 hs i
  rw [stdField_signedField, signedCtsField_apply] at hi
  rcases hδ i with h1 | hneg1
  · rw [h1, signedSet_one]
    simp only [h1, Int.cast_one, one_mul, Set.mem_ofPred_eq] at hi ⊢
    linarith
  · rw [hneg1, signedSet_neg_one]
    refine subset_closure ?_
    simp only [mem_compl_iff, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one,
      neg_one_mul, not_le]
    simp only [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg] at hi
    linarith

/-- Upper-inclusion reverse monotonicity used across signed conjunction and disjunction proofs. -/
theorem signedFieldUpperConfRegion_subset_fieldConfRegion
    {μ σ : ι → S → ℝ} {c τ a a₂ : ℝ} {δ : ι → ℤ} (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hcont : ∀ i, Continuous (stdField μ σ c i)) (ha : a ≤ a₂) (f : C(S, ι → ℝ)) :
    signedFieldUpperConfRegion μ σ c τ a δ f ⊆
      fieldConfRegion (signedField μ c δ) σ c τ (-a₂) (signedCtsField δ f) := by
  intro s hs
  rw [mem_fieldConfRegion_iff]
  intro i
  have hi := mem_iInter.1 hs i
  rw [stdField_signedField, signedCtsField_apply]
  rcases hδ i with h1 | hneg1
  · rw [h1, signedSet_one] at hi
    simp only [h1, Int.cast_one, one_mul, Set.mem_ofPred_eq] at hi ⊢
    linarith
  · rw [hneg1, signedSet_neg_one] at hi
    have hcont_fn : Continuous (fun z : S ↦ τ⁻¹ * stdField μ σ c i z + f z i) :=
      (continuous_const.mul (hcont i)).add ((continuous_apply i).comp f.continuous)
    have hclosed : IsClosed {z : S | τ⁻¹ * stdField μ σ c i z + f z i ≤ a} :=
      isClosed_le hcont_fn continuous_const
    have hsub : {z : S | -((-1 : ℤ) : ℝ) * a ≤ τ⁻¹ * stdField μ σ c i z + f z i}ᶜ ⊆
        {z : S | τ⁻¹ * stdField μ σ c i z + f z i ≤ a} := by
      intro z hz
      simp only [mem_compl_iff, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one,
        neg_neg, one_mul, not_le] at hz
      exact hz.le
    have hle : τ⁻¹ * stdField μ σ c i s + f s i ≤ a := (hclosed.closure_subset_iff.2 hsub) hi
    simp only [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg]
    linarith

variable [CompactSpace S] [Fintype ι] [Nonempty ι]

/-- Sample-path open-ball containment for `signedConfInclusionSet` when
$H_\delta(f_0) < a$. -/
theorem eventually_ball_subset_signedConfInclusionSet_of_lt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c)
    {f₀ : C(S, ι → ℝ)} (hf₀ : signedBoundaryMaxStat μ c δ f₀ < a) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Metric.ball f₀ ε ⊆ signedConfInclusionSet μ σ c (τ n) a δ := by
  set a₁ := (signedBoundaryMaxStat μ c δ f₀ + a) / 2
  have ha₁_gt : boundaryMaxStat (signedField μ c δ) c (signedCtsField δ f₀) < a₁ := by
    dsimp [a₁]; rw [signedBoundaryMaxStat_def] at hf₀ ⊢; linarith
  have ha₁_lt : a₁ < a := by dsimp [a₁]; linarith
  obtain ⟨ε, hε, N₀, hN₀⟩ := eventually_ball_subset_confInclusionSet_of_lt
    (hclt.signed c δ) (hcont.signed δ) hreg ha₁_gt
  obtain ⟨ε', hε', hmap⟩ := Metric.continuous_iff.1 (continuous_signedCtsField (S := S) δ) f₀ ε hε
  have hF_eq := signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity
    hδ hclt.sigma_pos hcont hreg
  refine ⟨ε', hε', N₀, fun n hn f hf ↦ ?_⟩
  have hinc := mem_confInclusionSet_iff.1 (hN₀ n hn (hmap f hf))
  refine ⟨?_, ?_⟩
  · rw [hF_eq]
    exact (signedFieldLowerConfRegion_subset_fieldConfRegion hδ hcont.continuous_stdTarget
      ha₁_lt.le f).trans hinc.1
  · rw [hF_eq]
    exact hinc.2.trans (fieldConfRegion_subset_signedFieldUpperConfRegion hδ ha₁_lt f)

private lemma eventually_disjoint_ball_signedConfInclusionSet_of_gt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c)
    (ha : 0 ≤ a) {f₀ : C(S, ι → ℝ)} (hf₀ : a < signedBoundaryMaxStat μ c δ f₀) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Disjoint (Metric.ball f₀ ε) (signedConfInclusionSet μ σ c (τ n) a δ) := by
  set a₂ := (a + signedBoundaryMaxStat μ c δ f₀) / 2
  have ha₂_gt : a < a₂ := by dsimp [a₂]; linarith
  have ha₂_lt : a₂ < boundaryMaxStat (signedField μ c δ) c (signedCtsField δ f₀) := by
    dsimp [a₂]; rw [signedBoundaryMaxStat_def] at hf₀ ⊢; linarith
  obtain ⟨ε, hε, N₀, hN₀⟩ := eventually_disjoint_ball_confInclusionSet_of_gt
    (hclt.signed c δ) (hcont.signed δ) hreg (ha.trans ha₂_gt.le) ha₂_lt
  obtain ⟨ε', hε', hmap⟩ := Metric.continuous_iff.1 (continuous_signedCtsField (S := S) δ) f₀ ε hε
  have hF_eq := signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity
    hδ hclt.sigma_pos hcont hreg
  refine ⟨ε', hε', N₀, fun n hn ↦ Set.disjoint_left.2 fun f hf hinc ↦ ?_⟩
  refine Set.disjoint_left.1 (hN₀ n hn) (hmap f hf) (mem_confInclusionSet_iff.2 ⟨?_, ?_⟩)
  · rw [← hF_eq]
    exact (fieldConfRegion_subset_signedFieldLowerConfRegion hδ ha₂_gt f).trans hinc.1
  · rw [← hF_eq]
    exact hinc.2.trans (signedFieldUpperConfRegion_subset_fieldConfRegion hδ
      hcont.continuous_stdTarget ha₂_gt.le f)

/-- **Unconditional Portmanteau sandwich bounds for Corollary 2.1.**
Directly under Assumptions 2.2.1–2.2.3 on the reflected system, for every $a \geq 0$:
$$\mathbb{P}[H_\delta < a] \leq
  \liminf_{n \to \infty} \mathbb{P}[\hat{\mathcal{F}}_c^+(a, \delta) \subseteq
    \mathcal{F}_c(\delta) \subseteq \hat{\mathcal{F}}_c^-(a, \delta)]$$
and
$$\limsup_{n \to \infty} \mathbb{P}[\hat{\mathcal{F}}_c^+(a, \delta) \subseteq
    \mathcal{F}_c(\delta) \subseteq \hat{\mathcal{F}}_c^-(a, \delta)]
  \leq \mathbb{P}[H_\delta \leq a].$$ -/
theorem prob_signed_lt_le_liminf_and_limsup_le_prob_le {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c) (ha : 0 ≤ a) :
    P' {ω' | signedBoundaryMaxStat μ c δ (G ω') < a} ≤
      atTop.liminf (fun n ↦ P n {ω |
        signedLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedConjExcursionSet μ c δ ∧
          signedConjExcursionSet μ c δ ⊆ signedUpperConfRegion (μHat n ω) σ c (τ n) a δ}) ∧
    atTop.limsup (fun n ↦ P n {ω |
        signedLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedConjExcursionSet μ c δ ∧
          signedConjExcursionSet μ c δ ⊆ signedUpperConfRegion (μHat n ω) σ c (τ n) a δ}) ≤
      P' {ω' | signedBoundaryMaxStat μ c δ (G ω') ≤ a} := by
  let _ : MeasurableSpace C(S, ι → ℝ) := borel C(S, ι → ℝ)
  have _ : BorelSpace C(S, ι → ℝ) := ⟨rfl⟩
  set A_minus : Set C(S, ι → ℝ) := {f | signedBoundaryMaxStat μ c δ f < a}
  set A_plus : Set C(S, ι → ℝ) := {f | signedBoundaryMaxStat μ c δ f ≤ a}
  have hA_minus_open : IsOpen A_minus :=
    isOpen_lt (continuous_signedBoundaryMaxStat μ c δ) continuous_const
  have hA_plus_closed : IsClosed A_plus :=
    isClosed_le (continuous_signedBoundaryMaxStat μ c δ) continuous_const
  have hsand := portmanteau_sandwich_of_eventually_ball hclt.tendstoInDistribution
    (E := fun n ↦ signedConfInclusionSet μ σ c (τ n) a δ)
    (A_minus := A_minus) (A_plus := A_plus)
    (fun f hf ↦ eventually_ball_subset_signedConfInclusionSet_of_lt hclt hcont hδ hreg hf)
    (fun f hf ↦ eventually_disjoint_ball_signedConfInclusionSet_of_gt hclt hcont hδ hreg ha
      (not_le.1 hf))
  have h_prob_eq :
      (fun n ↦ P n (𝒢 n ⁻¹' signedConfInclusionSet μ σ c (τ n) a δ)) =ᶠ[atTop]
        (fun n ↦ P n {ω |
          signedLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedConjExcursionSet μ c δ ∧
            signedConjExcursionSet μ c δ ⊆ signedUpperConfRegion (μHat n ω) σ c (τ n) a δ}) := by
    filter_upwards [hclt.stdError_eq] with n hn
    congr 1
    ext ω
    have hconf := signedConfRegion_eq_signedFieldConfRegion (μHat n ω) μ σ c (τ n) a δ
      (𝒢 n ω) (hn ω)
    simp only [mem_preimage, mem_signedConfInclusionSet_iff, Set.mem_ofPred_eq, hconf.1, hconf.2]
  have h_minus_eq : (P'.map G) A_minus =
      P' {ω' | signedBoundaryMaxStat μ c δ (G ω') < a} :=
    Measure.map_apply_of_aemeasurable hclt.tendstoInDistribution.aemeasurable_limit
      hA_minus_open.measurableSet
  have h_plus_eq : (P'.map G) A_plus =
      P' {ω' | signedBoundaryMaxStat μ c δ (G ω') ≤ a} :=
    Measure.map_apply_of_aemeasurable hclt.tendstoInDistribution.aemeasurable_limit
      hA_plus_closed.measurableSet
  rw [h_minus_eq, h_plus_eq, Filter.liminf_congr h_prob_eq, Filter.limsup_congr h_prob_eq] at hsand
  exact hsand

/-- **Corollary 2.1 (`JASA-template.tex:248-256`, repaired sign factors on $\pm \delta_i a$).**
Under Assumptions 2.2.1–2.2.3 on the reflected system
$\tilde{\mu}^i = c + \delta_i(\mu^i - c)$, for any threshold $a \geq 0$ with
$\mathbb{P}[H_\delta = a] = 0$,
$$\lim_{n \to \infty}
  \mathbb{P}\left[\hat{\mathcal{F}}_c^+(a, \delta) \subseteq \mathcal{F}_c(\delta) \subseteq
    \hat{\mathcal{F}}_c^-(a, \delta)\right] = \mathbb{P}[H_\delta \leq a].$$ -/
theorem tendsto_prob_signedConfRegion_inclusion {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c δ) σ
      (fun n ω ↦ signedField (μHat n ω) c δ) c) (ha : 0 ≤ a)
    (hcont_a : P' {ω' | signedBoundaryMaxStat μ c δ (G ω') = a} = 0) :
    Tendsto (fun n ↦ P n {ω |
        signedLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedConjExcursionSet μ c δ ∧
          signedConjExcursionSet μ c δ ⊆ signedUpperConfRegion (μHat n ω) σ c (τ n) a δ})
      atTop (𝓝 (P' {ω' | signedBoundaryMaxStat μ c δ (G ω') ≤ a})) := by
  obtain ⟨h_lower, h_upper⟩ :=
    prob_signed_lt_le_liminf_and_limsup_le_prob_le hclt hcont hδ hreg ha
  have heq : P' {ω' | signedBoundaryMaxStat μ c δ (G ω') ≤ a} =
      P' {ω' | signedBoundaryMaxStat μ c δ (G ω') < a} := by
    have hunion : {ω' | signedBoundaryMaxStat μ c δ (G ω') ≤ a} =
        {ω' | signedBoundaryMaxStat μ c δ (G ω') < a} ∪
          {ω' | signedBoundaryMaxStat μ c δ (G ω') = a} := by
      ext ω'
      simp [le_iff_lt_or_eq]
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hcont_a]))
      (measure_mono subset_union_left)
  exact tendsto_of_le_liminf_of_limsup_le (heq ▸ h_lower) h_upper

end Corollary1Proof

end Papers.arxiv_2201_02743
