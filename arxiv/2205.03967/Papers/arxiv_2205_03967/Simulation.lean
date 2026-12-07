module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v2), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03967.LocalStability
public import Papers.arxiv_2205_03967.ModelAndInference

/-!
# Local Stability Proposition and Counterexamples (`arXiv:2205.03967v2`, §4.1)

Formalizes Proposition 1 of the main text (`prop:LocallyStable`), the general multi-species
Papangelou upper bound under Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$), explicit
counterexamples showing both the inter-species failure (with unbounded Papangelou intensity on the
two-species simulation parameters of `main.tex` §5.1) and the single-species heterogeneous-mark
failure of the uncorrected statement, and the sharp repaired local-stability theorems.

## Main declarations

- `Papers.«arxiv-2205.03967».posPart`, `localStabilityBound`, `NonPositiveMediumInteractions`:
  $x^+ := \max(x, 0)$, the local stability upper bound
  $h_1(x, i) := \exp(\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x) +
  6N \sum_{j=1}^p \alpha_{i, j}^+)$, and Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$).
- `Papers.«arxiv-2205.03967».papangelouIntensity_le_generalMultiSpeciesBound`,
  `papangelouIntensity_le_localStabilityBound`,
  `papangelouIntensity_le_localStabilityBound_singleSpecies`: sharp multi-species upper bound under
  Hypothesis **(H)**, repaired `prop:LocallyStable` under non-attractive inter-species short-range
  interactions ($\alpha_{i, j} \le 0$ for $j \ne i$ or $|\omega_j| \le 5N$), and unconditional
  unmarked single-species corollary ($p = 1$).
- `Papers.«arxiv-2205.03967».exists_counterexample_prop_locallyStable_multiSpecies`,
  `exists_arbitrarily_large_papangelouIntensity_multiSpecies`: translated $20$-point witnesses and
  complete unboundedness across the positive-measure disk $B(0, 1/2) \subseteq W$ on the exact
  two-species parameters of `main.tex` §5.1 (`subsec:FirstSimulation`), refuting the a.e. bound
  $\pi \le h_1$ and showing no a.e. bound $h(x)$ exists on $W$.
- `Papers.«arxiv-2205.03967».exists_counterexample_prop_locallyStable_marked`: translated
  single-species ($p = 1$, $\gamma = 0$, $0 < m \le 1$, $W = [-1, 1]^2$) counterexamples across
  $B(0, 1/2) \subseteq W$ and $m \in [1/2, 1]$, refuting both $\pi \le h_1$ a.e. and any a.e. local
  stability bound $h(x)$ for marked potentials `markedU`.

## Source correspondence

- `main.tex`:
  - §4.1, `\label{subsec:CFTP}`, `\label{prop:LocallyStable}` (lines 561–593):
    `posPart`, `localStabilityBound`, `NonPositiveMediumInteractions`,
    `papangelouIntensity_le_generalMultiSpeciesBound`, `papangelouIntensity_le_localStabilityBound`,
    `papangelouIntensity_le_localStabilityBound_singleSpecies`,
    `exists_counterexample_prop_locallyStable_multiSpecies`,
    `exists_arbitrarily_large_papangelouIntensity_multiSpecies`,
    `exists_counterexample_prop_locallyStable_marked`.
  - §5.1, `\label{subsec:FirstSimulation}` (lines 616–629): simulation parameters used in
    `exists_counterexample_prop_locallyStable_multiSpecies` and
    `exists_arbitrarily_large_papangelouIntensity_multiSpecies`.

## Formalization notes

- In Proposition 1 of `main.tex` (`\label{prop:LocallyStable}`, lines 569–584), the bound
  $\pi((x, i, m), \omega) \le h_1(x, i)$ applies Lemma 1 of the supplementary material
  (`\label{lem:AihuaLemma}`) to each species term
  $\sum_{z \in \omega_{i_2}} [u(z, ((\omega \setminus \{z\}) \cup \{(x, i, m)\})_i) -
  u(z, (\omega \setminus \{z\})_i)]$. First, when $i_2 \ne i$, $z$ ranges over $\omega_{i_2}$
  while its neighbour set in $u(z, \cdot)$ is $\omega_i$: if $\omega_i = \emptyset$ and
  $\alpha_{i, i_2} > 0$, clustering arbitrarily many species-$i_2$ points near $x$ makes
  $\pi((x, i, m), \omega)$ unbounded (`exists_arbitrarily_large_papangelouIntensity_multiSpecies`),
  exceeding $h_1(x, i)$ already for $20$ points on the §5.1 parameters
  (`exists_counterexample_prop_locallyStable_multiSpecies`). Second, in the marked case (`markedU`,
  eq. (3)), scaling distances by $(m_1 + m_2)/2$ breaks Lemma 1 even for $p = 1$ and $\gamma = 0$:
  points with small marks $m \ll m_0$ around $(x_0, 0, m_0)$ interact with $z_0$ without
  interacting with one another (`exists_counterexample_prop_locallyStable_marked`).
-/

public section

namespace Papers.arxiv_2205_03967

open Finset Real

private theorem plane_sub_apply (u v : Plane) (i : Fin 2) : (u - v) i = u i - v i := (rfl)

private theorem plane_zero_apply (i : Fin 2) : (0 : Plane) i = 0 := (rfl)

private theorem mul_le_posPart_mul (a : ℝ) {b B : ℝ} (hb : 0 ≤ b) (hB : b ≤ B) :
    a * b ≤ max a 0 * B := by
  calc a * b ≤ max a 0 * b := mul_le_mul_of_nonneg_right (le_max_left a 0) hb
    _ ≤ max a 0 * B := mul_le_mul_of_nonneg_left hB (le_max_right a 0)

/-! ### §4.1 Proposition 1 (`prop:LocallyStable`) and sharp multi-species bounds -/

/-- Positive part $x^+ := \max(x, 0)$ of a real number $x$ (`main.tex` §4.1, line 568). -/
def posPart (x : ℝ) : ℝ := max x 0

@[simp]
theorem posPart_def (x : ℝ) : posPart x = max x 0 := (rfl)

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0

/-- The local stability upper-bound function $h_1(x, i)$ (`main.tex` §4.1, Proposition 1,
`\label{prop:LocallyStable}`, lines 577–580):
$$h_1(x, i) := \exp\Biggl[\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x)
  + 6N \sum_{j=1}^p \alpha_{i, j}^+\Biggr].$$ -/
noncomputable def localStabilityBound {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (N : ℕ) (α : Fin p → Fin p → ℝ) (x : Plane) (i : Fin p) : ℝ :=
  Real.exp
    (β₀ i + (∑ k : Fin K, β i k * X k x) +
      6 * (N : ℝ) * ∑ j : Fin p, posPart (α i j))

theorem localStabilityBound_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (N : ℕ) (α : Fin p → Fin p → ℝ) (x : Plane) (i : Fin p) :
    localStabilityBound β₀ X β N α x i =
      Real.exp
        (β₀ i + (∑ k : Fin K, β i k * X k x) +
          6 * (N : ℝ) * ∑ j : Fin p, posPart (α i j)) := (rfl)

/-- Hypothesis **(H)** (`main.tex` §4.1, line 588): none of the medium-range interactions are
attractive, i.e., $\gamma_{i_1, i_2} \le 0$ for all $1 \le i_1, i_2 \le p$. -/
def NonPositiveMediumInteractions {p : ℕ} (γ : Fin p → Fin p → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin p, γ i₁ i₂ ≤ 0

@[simp]
theorem nonPositiveMediumInteractions_iff {p : ℕ} (γ : Fin p → Fin p → ℝ) :
    NonPositiveMediumInteractions γ ↔ ∀ i₁ i₂ : Fin p, γ i₁ i₂ ≤ 0 := Iff.rfl

/-- Unconditional multi-species upper bound on the Papangelou conditional intensity under
Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$) for unmarked short-range interactions: the
intra-species $j = i$ short-range contribution is bounded by $6 N \alpha_{i, i}^+$ via Lemma 1
(`lem:AihuaLemma`), and each inter-species $j \ne i$ short-range contribution is bounded by
$(N + |\omega_j|) \alpha_{i, j}^+$. -/
theorem papangelouIntensity_le_generalMultiSpeciesBound {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ) (α γ : Fin p → Fin p → ℝ) (C : ℝ)
    (hC : C ≠ 0) (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hH : NonPositiveMediumInteractions γ)
    (hφ_Icc : ∀ i₁ i₂ r, 0 ≤ r → φ i₁ i₂ r ∈ Set.Icc (0 : ℝ) 1)
    (hφ_anti : ∀ i₁ i₂, AntitoneOn (φ i₁ i₂) (Set.Ici 0))
    {z₀ : Individual p} {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω) :
    let i := indSpecies z₀
    papangelouIntensity β₀ X β (unmarkedU φ (N : ℕ∞)) (unmarkedV ψ (N : ℕ∞)) α γ C z₀ ω ≤
      Real.exp
        (β₀ i + (∑ k : Fin K, β i k * X k (indLoc z₀)) +
          6 * (N : ℝ) * posPart (α i i) +
          ∑ j ∈ univ.erase i,
            posPart (α i j) * ((N : ℝ) + ((speciesSubconfig ω j).card : ℝ))) := by
  classical
  intro i
  rw [papangelouIntensity_explicit β₀ X β (unmarkedU φ (N : ℕ∞)) (unmarkedV ψ (N : ℕ∞))
    hα hγ hC hz₀]
  apply Real.exp_le_exp.mpr
  have hγ_nonpos :
      (∑ i₂ : Fin p,
        γ (indSpecies z₀) i₂ * unmarkedV ψ (N : ℕ∞) i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ z ∈ ω, γ (indSpecies z₀) (indSpecies z) *
        (unmarkedV ψ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
        unmarkedV ψ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ≤ 0 := by
    apply add_nonpos
    · apply sum_nonpos
      intro i₂ _
      exact mul_nonpos_of_nonpos_of_nonneg (hH _ _) (unmarkedV_nonneg _ _ _ _ _)
    · apply sum_nonpos
      intro z _
      have hmono : unmarkedV ψ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)) ≤
        unmarkedV ψ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) :=
        unmarkedV_mono _ _ _ _ (speciesSubconfig_mono (subset_insert z₀ (ω.erase z)) _)
      exact mul_nonpos_of_nonpos_of_nonneg (hH _ _) (sub_nonneg.mpr hmono)
  have hu_first_bound : ∀ j : Fin p,
      unmarkedU φ (N : ℕ∞) j z₀ (speciesSubconfig ω j) ≤ (N : ℝ) := fun j ↦
    unmarkedU_le_natCast φ N j z₀ (speciesSubconfig ω j)
      (fun r hr ↦ (hφ_Icc (indSpecies z₀) j r hr).2)
  have hu_second_split :
      (∑ z ∈ ω, α (indSpecies z₀) (indSpecies z) *
        (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
        unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)))) =
      ∑ j : Fin p, α (indSpecies z₀) j *
        ∑ z ∈ speciesSubconfig ω j,
          (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
            (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
            (speciesSubconfig (ω.erase z) (indSpecies z₀))) := by
    rw [← sum_speciesSubconfig ω]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun z hz ↦ ?_)
    rw [(mem_speciesSubconfig.mp hz).2]
  have hu_intra :
      (∑ z ∈ speciesSubconfig ω (indSpecies z₀),
        (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
        unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ≤ 5 * (N : ℝ) := by
    have hcongr :
        (∑ z ∈ speciesSubconfig ω (indSpecies z₀),
          (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
            (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
            (speciesSubconfig (ω.erase z) (indSpecies z₀)))) =
        ∑ z ∈ speciesSubconfig ω (indSpecies z₀),
          (saturatedSum (fun w ↦ φ (indSpecies z₀) (indSpecies z₀) ‖indLoc z - indLoc w‖)
            (insert z₀ ((speciesSubconfig ω (indSpecies z₀)).erase z)) (N : ℕ∞) -
          saturatedSum (fun w ↦ φ (indSpecies z₀) (indSpecies z₀) ‖indLoc z - indLoc w‖)
            ((speciesSubconfig ω (indSpecies z₀)).erase z) (N : ℕ∞)) := by
      refine sum_congr rfl (fun z hz ↦ ?_)
      have hz_sp : indSpecies z = indSpecies z₀ := (mem_speciesSubconfig.mp hz).2
      rw [unmarkedU_def, unmarkedU_def, hz_sp,
        speciesSubconfig_insert_of_eq _ _ rfl, speciesSubconfig_erase]
    rw [hcongr]
    exact (aihua_local_stability_bounds (φ (indSpecies z₀) (indSpecies z₀)) N z₀
      (speciesSubconfig ω (indSpecies z₀))
      (hφ_Icc (indSpecies z₀) (indSpecies z₀))
      (hφ_anti (indSpecies z₀) (indSpecies z₀))).2
  have hu_inter : ∀ j : Fin p,
      0 ≤ (∑ z ∈ speciesSubconfig ω j,
        (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
        unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ∧
      (∑ z ∈ speciesSubconfig ω j,
        (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
        unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ≤
        ((speciesSubconfig ω j).card : ℝ) := by
    intro j
    constructor
    · apply sum_nonneg
      intro z _
      exact sub_nonneg.mpr
        (unmarkedU_mono _ _ _ _ (speciesSubconfig_mono (subset_insert z₀ (ω.erase z)) _))
    · calc (∑ z ∈ speciesSubconfig ω j,
            (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (ω.erase z) (indSpecies z₀))))
          ≤ ∑ _z ∈ speciesSubconfig ω j, (1 : ℝ) := by
            refine sum_le_sum (fun z _ ↦ ?_)
            rw [unmarkedU_def, unmarkedU_def, speciesSubconfig_insert_of_eq _ _ rfl]
            have h1 := saturatedSum_insert_le_add
              (fun w ↦ φ (indSpecies z) (indSpecies z₀) ‖indLoc z - indLoc w‖)
              (speciesSubconfig (ω.erase z) (indSpecies z₀)) z₀ (N : ℕ∞)
              (hφ_Icc _ _ _ (norm_nonneg _)).1
            have h2 := (hφ_Icc (indSpecies z) (indSpecies z₀)
              ‖indLoc z - indLoc z₀‖ (norm_nonneg _)).2
            linarith
        _ = ((speciesSubconfig ω j).card : ℝ) := by simp
  have hsum_α_bound :
      (∑ j : Fin p, α (indSpecies z₀) j * unmarkedU φ (N : ℕ∞) j z₀ (speciesSubconfig ω j)) +
      (∑ z ∈ ω, α (indSpecies z₀) (indSpecies z) *
        (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
        unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
          (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ≤
      6 * (N : ℝ) * posPart (α (indSpecies z₀) (indSpecies z₀)) +
      ∑ j ∈ univ.erase (indSpecies z₀),
        posPart (α (indSpecies z₀) j) * ((N : ℝ) + ((speciesSubconfig ω j).card : ℝ)) := by
    rw [hu_second_split, ← sum_add_distrib,
      ← sum_erase_add _ _ (mem_univ (indSpecies z₀)), add_comm (∑ j ∈ _, _)]
    apply add_le_add
    · rw [← mul_add]
      have hpos : 0 ≤ unmarkedU φ (N : ℕ∞) (indSpecies z₀) z₀
            (speciesSubconfig ω (indSpecies z₀)) +
          ∑ z ∈ speciesSubconfig ω (indSpecies z₀),
            (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (ω.erase z) (indSpecies z₀))) :=
        add_nonneg (unmarkedU_nonneg _ _ _ _ _) (hu_inter (indSpecies z₀)).1
      have h6N : unmarkedU φ (N : ℕ∞) (indSpecies z₀) z₀
            (speciesSubconfig ω (indSpecies z₀)) +
          (∑ z ∈ speciesSubconfig ω (indSpecies z₀),
            (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ≤ 6 * (N : ℝ) := by
        linarith [hu_first_bound (indSpecies z₀), hu_intra]
      have hmul := mul_le_posPart_mul (α (indSpecies z₀) (indSpecies z₀)) hpos h6N
      rw [posPart_def]
      linarith
    · refine sum_le_sum (fun j _ ↦ ?_)
      rw [← mul_add]
      have hpos : 0 ≤ unmarkedU φ (N : ℕ∞) j z₀ (speciesSubconfig ω j) +
          ∑ z ∈ speciesSubconfig ω j,
            (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (ω.erase z) (indSpecies z₀))) :=
        add_nonneg (unmarkedU_nonneg _ _ _ _ _) (hu_inter j).1
      have hNj : unmarkedU φ (N : ℕ∞) j z₀ (speciesSubconfig ω j) +
          (∑ z ∈ speciesSubconfig ω j,
            (unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            unmarkedU φ (N : ℕ∞) (indSpecies z₀) z
              (speciesSubconfig (ω.erase z) (indSpecies z₀)))) ≤
          (N : ℝ) + ((speciesSubconfig ω j).card : ℝ) :=
        add_le_add (hu_first_bound j) (hu_inter j).2
      rw [posPart_def]
      exact mul_le_posPart_mul (α (indSpecies z₀) j) hpos hNj
  dsimp [i]
  linarith

/-- **Proposition 1 of the main text** (`\label{prop:LocallyStable}`, `main.tex` §4.1,
lines 569–584, repaired): under Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$), for unmarked
interaction potentials `unmarkedU` and `unmarkedV`, when every inter-species pair $j \ne i$ has
either non-attractive short-range interaction $\alpha_{i, j} \le 0$ (which includes all
single-species models $p = 1$ and multi-species models with repulsive inter-species short-range
interactions as in `main.tex` §5.2–§5.3) or $|\omega_j| \le 5N$, the Papangelou conditional
intensity satisfies
$$\pi((x, i, m), \omega) \le h_1(x, i) := \exp\Biggl[\beta_{i, 0} +
  \sum_{k=1}^K \beta_{i, k} X_k(x) + 6N \sum_{j=1}^p \alpha_{i, j}^+\Biggr].$$ -/
theorem papangelouIntensity_le_localStabilityBound {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ) (α γ : Fin p → Fin p → ℝ) (C : ℝ)
    (hC : C ≠ 0) (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hH : NonPositiveMediumInteractions γ)
    (hφ_Icc : ∀ i₁ i₂ r, 0 ≤ r → φ i₁ i₂ r ∈ Set.Icc (0 : ℝ) 1)
    (hφ_anti : ∀ i₁ i₂, AntitoneOn (φ i₁ i₂) (Set.Ici 0))
    {z₀ : Individual p} {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω)
    (h_inter : ∀ j ≠ indSpecies z₀,
      α (indSpecies z₀) j ≤ 0 ∨ (speciesSubconfig ω j).card ≤ 5 * N) :
    papangelouIntensity β₀ X β (unmarkedU φ (N : ℕ∞)) (unmarkedV ψ (N : ℕ∞)) α γ C z₀ ω ≤
      localStabilityBound β₀ X β N α (indLoc z₀) (indSpecies z₀) := by
  classical
  refine (papangelouIntensity_le_generalMultiSpeciesBound β₀ X β φ ψ N α γ C
    hC hα hγ hH hφ_Icc hφ_anti hz₀).trans ?_
  rw [localStabilityBound_def]
  apply Real.exp_le_exp.mpr
  rw [← sum_erase_add _ _ (mem_univ (indSpecies z₀)),
    add_comm (∑ j ∈ _, posPart (α (indSpecies z₀) j)), mul_add, ← add_assoc]
  apply add_le_add le_rfl
  rw [mul_sum]
  refine sum_le_sum (fun j hj ↦ ?_)
  rcases h_inter j (ne_of_mem_erase hj) with hα_neg | hcard_le
  · have hpos0 : posPart (α (indSpecies z₀) j) = 0 := max_eq_right hα_neg
    rw [hpos0, zero_mul, mul_zero]
  · have h1 : (N : ℝ) + ((speciesSubconfig ω j).card : ℝ) ≤ 6 * (N : ℝ) := by
      have hcast : ((speciesSubconfig ω j).card : ℝ) ≤ 5 * (N : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (posPart_nonneg (α (indSpecies z₀) j))
    linarith

/-- Single-species unmarked corollary of Proposition 1 (`prop:LocallyStable`): when $p = 1$,
$\pi((x, 0, m), \omega) \le h_1(x, 0)$ holds unconditionally for all $\omega \in \mathcal{N}$
and all $\alpha_{0, 0} \in \mathbb{R}$ whenever $\gamma_{0, 0} \le 0$. -/
theorem papangelouIntensity_le_localStabilityBound_singleSpecies {K : ℕ}
    (β₀ : Fin 1 → ℝ) (X : Fin K → Plane → ℝ) (β : Fin 1 → Fin K → ℝ)
    (φ ψ : Fin 1 → Fin 1 → ℝ → ℝ) (N : ℕ) (α γ : Fin 1 → Fin 1 → ℝ) (C : ℝ)
    (hC : C ≠ 0) (hH : NonPositiveMediumInteractions γ)
    (hφ_Icc : ∀ i₁ i₂ r, 0 ≤ r → φ i₁ i₂ r ∈ Set.Icc (0 : ℝ) 1)
    (hφ_anti : ∀ i₁ i₂, AntitoneOn (φ i₁ i₂) (Set.Ici 0))
    {z₀ : Individual 1} {ω : Finset (Individual 1)} (hz₀ : z₀ ∉ ω) :
    papangelouIntensity β₀ X β (unmarkedU φ (N : ℕ∞)) (unmarkedV ψ (N : ℕ∞)) α γ C z₀ ω ≤
      localStabilityBound β₀ X β N α (indLoc z₀) (indSpecies z₀) := by
  apply papangelouIntensity_le_localStabilityBound β₀ X β φ ψ N α γ C hC
    ((isSymmetricMatrix_iff α).mpr (fun i₁ i₂ ↦ by fin_cases i₁; fin_cases i₂; rfl))
    ((isSymmetricMatrix_iff γ).mpr (fun i₁ i₂ ↦ by fin_cases i₁; fin_cases i₂; rfl))
    hH hφ_Icc hφ_anti hz₀
  intro j hj
  exfalso
  exact hj (Subsingleton.elim j _)

/-! ### Counterexamples to Proposition 1 (`prop:LocallyStable`): §5.1 Unboundedness and Marked -/

private theorem mem_ball_half_coords {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) (1 / 2)) :
    |x 0| < 1 / 2 ∧ |x 1| < 1 / 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  exact ⟨lt_of_le_of_lt h0 hx, lt_of_le_of_lt h1 hx⟩

private theorem ball_half_subset_unitBox :
    Metric.ball (0 : Plane) (1 / 2) ⊆
      {x : Plane | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by
  intro x hx
  rcases mem_ball_half_coords hx with ⟨h0, h1⟩
  rcases abs_lt.mp h0 with ⟨h0l, h0r⟩
  rcases abs_lt.mp h1 with ⟨h1l, h1r⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem exists_mem_ball_of_ae_restrict {W : Set Plane}
    (hball : Metric.ball (0 : Plane) (1 / 2) ⊆ W) {P : Plane → Prop}
    (h_ae : ∀ᵐ x ∂(MeasureTheory.volume.restrict W), P x) :
    ∃ x ∈ Metric.ball (0 : Plane) (1 / 2), P x := by
  have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : Plane) (1 / 2)) :=
    Metric.measure_ball_pos MeasureTheory.volume (0 : Plane) (by norm_num)
  have hne : MeasureTheory.volume.restrict (Metric.ball (0 : Plane) (1 / 2)) ≠ 0 := by
    intro h0
    have hu := MeasureTheory.Measure.measure_univ_eq_zero.mpr h0
    rw [MeasureTheory.Measure.restrict_apply_univ] at hu
    exact hpos.ne' hu
  have : (MeasureTheory.ae (MeasureTheory.volume.restrict
      (Metric.ball (0 : Plane) (1 / 2)))).NeBot :=
    MeasureTheory.ae_neBot.mpr hne
  have h_sub := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hball h_ae
  have h_mem : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Metric.ball (0 : Plane) (1 / 2))),
      x ∈ Metric.ball (0 : Plane) (1 / 2) :=
    MeasureTheory.ae_restrict_mem measurableSet_ball
  exact (h_mem.and h_sub).exists

private theorem plane_add_apply (v w : Plane) (i : Fin 2) : (v + w) i = v i + w i := (rfl)

private noncomputable def sim51ClosePtAt (x : Plane) (M n : ℕ) : Individual 2 :=
  (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(n + 1 : ℝ) / (50 * ((M : ℝ) + 1)), 0], 1, 0)

private noncomputable def sim51ConfigOfAt (x : Plane) (M : ℕ) : Finset (Individual 2) := by
  classical
  exact (range M).image (sim51ClosePtAt x M)

private theorem sim51ConfigOfAt_def [DecidableEq (Individual 2)] (x : Plane) (M : ℕ) :
    sim51ConfigOfAt x M = (range M).image (sim51ClosePtAt x M) := by
  unfold sim51ConfigOfAt
  convert rfl

private noncomputable def sim51β₀ : Fin 2 → ℝ := ![5 / 2, 2]
private def sim51X : Fin 2 → Plane → ℝ := ![fun x ↦ x 0, fun x ↦ x 1]
private noncomputable def sim51β : Fin 2 → Fin 2 → ℝ := fun i k ↦
  if i = 0 then (if k = 0 then 2 else 1) else (if k = 0 then 5 / 2 else 3 / 2)
private noncomputable def sim51φ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ squareBumpPotential (1 / 20)
private noncomputable def sim51ψ : Fin 2 → Fin 2 → ℝ → ℝ :=
  fun _ _ ↦ normalPotential (7 / 100) (12 / 100)
private noncomputable def sim51α : Fin 2 → Fin 2 → ℝ := fun i j ↦
  if i = j then (if i = 0 then -1 / 5 else -3 / 5) else 1 / 10
private noncomputable def sim51γ : Fin 2 → Fin 2 → ℝ := fun i j ↦
  if i = j then (if i = 0 then -3 / 5 else 0) else -3 / 10
private def sim51W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

private theorem sim51ConfigOfAt_papangelou_lower {x : Plane}
    (hx : x ∈ Metric.ball (0 : Plane) (1 / 2)) (m : ℝ) (M : ℕ) :
    IsAdmissibleConfig sim51W (sim51ConfigOfAt x M) ∧
    (x, (0 : Fin 2), m) ∉ sim51ConfigOfAt x M ∧
    (∀ z₁ ∈ sim51ConfigOfAt x M, ∀ z₂ ∈ sim51ConfigOfAt x M, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
    Real.exp (5 / 2 + 2 * x 0 + x 1 - 3 / 25 + (M : ℝ) * (7 / 100)) ≤
      papangelouIntensity sim51β₀ sim51X sim51β
        (unmarkedU sim51φ 2) (unmarkedV sim51ψ 2) sim51α sim51γ 1 (x, 0, m)
        (sim51ConfigOfAt x M) := by
  classical
  let z₀ : Individual 2 := (x, 0, m)
  have hz₀_notMem : z₀ ∉ sim51ConfigOfAt x M := by
    intro hz₀
    rw [sim51ConfigOfAt_def, mem_image] at hz₀
    rcases hz₀ with ⟨n, _, hEq⟩
    have hsp := congrArg indSpecies hEq
    dsimp [sim51ClosePtAt, z₀] at hsp
    rw [indSpecies_mk, indSpecies_mk] at hsp
    revert hsp; decide
  refine ⟨?_, hz₀_notMem, ?_, ?_⟩
  · rcases mem_ball_half_coords hx with ⟨hx0_abs, hx1_abs⟩
    rcases abs_lt.mp hx0_abs with ⟨hx0_lo, hx0_hi⟩
    rcases abs_lt.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
    rw [isAdmissibleConfig_iff]
    intro z hz
    rw [sim51ConfigOfAt_def, mem_image] at hz
    rcases hz with ⟨n, hn, rfl⟩
    rw [mem_range] at hn
    have hn_le : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn.le
    have hden : (0 : ℝ) < 50 * ((M : ℝ) + 1) := by positivity
    have hpos : 0 ≤ (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) := by positivity
    have hle50 : (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) ≤ 1 / 50 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    rw [indLoc_mk]
    dsimp [sim51W]
    have hx0 : (sim51ClosePtAt x M n).1 0 = x 0 + (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) :=
      plane_add_apply _ _ 0
    have hx1 : (sim51ClosePtAt x M n).1 1 = x 1 := by
      change (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm _ ) 1 = x 1
      rw [plane_add_apply, plane_mk_apply_one, add_zero]
    simp only [Set.mem_Icc, hx0, hx1]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro z₁ hz₁ z₂ hz₂ hloc
    rw [sim51ConfigOfAt_def, mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨n₁, _, rfl⟩
    rcases hz₂ with ⟨n₂, _, rfl⟩
    have hM_ne : (50 * ((M : ℝ) + 1)) ≠ 0 := by positivity
    have h0 := congrArg (fun v : Plane ↦ v 0) hloc
    rw [indLoc_mk, indLoc_mk] at h0
    change (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(n₁ + 1 : ℝ) / (50 * ((M : ℝ) + 1)), 0]) 0 =
      (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(n₂ + 1 : ℝ) / (50 * ((M : ℝ) + 1)), 0]) 0 at h0
    rw [plane_add_apply, plane_add_apply, plane_mk_apply_zero, plane_mk_apply_zero] at h0
    have hsub : (n₁ + 1 : ℝ) / (50 * ((M : ℝ) + 1)) =
        (n₂ + 1 : ℝ) / (50 * ((M : ℝ) + 1)) := by linarith
    rw [div_left_inj₀ hM_ne] at hsub
    have hn : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
    rw [Nat.cast_injective (R := ℝ) hn]
  · have hα_symm : IsSymmetricMatrix sim51α := by
      rw [isSymmetricMatrix_iff]
      intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> rfl
    have hγ_symm : IsSymmetricMatrix sim51γ := by
      rw [isSymmetricMatrix_iff]
      intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> rfl
    change Real.exp (5 / 2 + 2 * x 0 + x 1 - 3 / 25 + (M : ℝ) * (7 / 100)) ≤
      papangelouIntensity sim51β₀ sim51X sim51β
        (unmarkedU sim51φ 2) (unmarkedV sim51ψ 2) sim51α sim51γ 1 z₀ (sim51ConfigOfAt x M)
    rw [papangelouIntensity_explicit sim51β₀ sim51X sim51β
      (unmarkedU sim51φ 2) (unmarkedV sim51ψ 2) hα_symm hγ_symm one_ne_zero hz₀_notMem]
    apply Real.exp_le_exp.mpr
    have hsp0 : speciesSubconfig (sim51ConfigOfAt x M) 0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_speciesSubconfig, sim51ConfigOfAt_def, mem_image] at hz
      rcases hz with ⟨⟨n, _, rfl⟩, hsp⟩
      dsimp [sim51ClosePtAt] at hsp
      rw [indSpecies_mk] at hsp
      revert hsp; decide
    have hsp0_erase :
        ∀ z ∈ sim51ConfigOfAt x M, speciesSubconfig ((sim51ConfigOfAt x M).erase z) 0 = ∅ := by
      intro z _
      rw [speciesSubconfig_erase, hsp0, erase_empty]
    have hsp0_insert :
        ∀ z ∈ sim51ConfigOfAt x M,
          speciesSubconfig (insert z₀ ((sim51ConfigOfAt x M).erase z)) 0 = {z₀} := by
      intro z hz
      have h1 : speciesSubconfig (insert z₀ ((sim51ConfigOfAt x M).erase z)) 0 =
          insert z₀ (speciesSubconfig ((sim51ConfigOfAt x M).erase z) 0) :=
        speciesSubconfig_insert_of_eq ((sim51ConfigOfAt x M).erase z) z₀ (indSpecies_mk _ _ _)
      rw [h1, hsp0_erase z hz, insert_empty_eq]
    have hdist_bnd : ∀ n ∈ range M,
        0 < (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) ∧
        (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) ≤ 1 / 50 := by
      intro n hn
      rw [mem_range] at hn
      have hn_le : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn.le
      have hden_pos : (0 : ℝ) < 50 * ((M : ℝ) + 1) := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith
    have hnorm_pt : ∀ n : ℕ,
        ‖indLoc z₀ - indLoc (sim51ClosePtAt x M n)‖ = (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) := by
      intro n
      have hsub : indLoc z₀ - indLoc (sim51ClosePtAt x M n) =
          -((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(n + 1 : ℝ) / (50 * ((M : ℝ) + 1)), 0]) := by
        dsimp [z₀, sim51ClosePtAt]
        rw [indLoc_mk, indLoc_mk, sub_add_cancel_left]
      rw [hsub, norm_neg]
      have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![(n + 1 : ℝ) / (50 * ((M : ℝ) + 1)), 0]‖ ^ 2 =
          ((n + 1 : ℝ) / (50 * ((M : ℝ) + 1))) ^ 2 := by
        rw [plane_norm_sq, plane_mk_apply_zero, plane_mk_apply_one]
        ring
      have hpos1 : 0 ≤ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![(n + 1 : ℝ) / (50 * ((M : ℝ) + 1)), 0]‖ := norm_nonneg _
      have hpos2 : 0 ≤ (n + 1 : ℝ) / (50 * ((M : ℝ) + 1)) := by positivity
      nlinarith
    have hψ_small : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 50 →
        normalPotential (7 / 100) (12 / 100) r ≤ 1 / 15 := by
      intro r hr0 hr50
      rw [normalPotential_def]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsq_ge : (3 / 40 : ℝ) ^ 2 ≤ (r - (7 / 100 + 12 / 100) / 2) ^ 2 := by
        have hid : (r - (7 / 100 + 12 / 100) / 2) ^ 2 - (3 / 40 : ℝ) ^ 2 =
            ((7 / 100 + 12 / 100) / 2 - r - 3 / 40) *
              ((7 / 100 + 12 / 100) / 2 - r + 3 / 40) := by ring
        have hpos : 0 ≤ ((7 / 100 + 12 / 100) / 2 - r - 3 / 40) *
            ((7 / 100 + 12 / 100) / 2 - r + 3 / 40) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hexp_arg : -4 * (r - (7 / 100 + 12 / 100) / 2) ^ 2 * Real.log 2 /
          (12 / 100 - 7 / 100) ^ 2 ≤ -4 * Real.log 2 := by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith
      calc Real.exp (-4 * (r - (7 / 100 + 12 / 100) / 2) ^ 2 * Real.log 2 /
              (12 / 100 - 7 / 100) ^ 2)
          ≤ Real.exp (-4 * Real.log 2) := Real.exp_le_exp.mpr hexp_arg
        _ = ((Real.exp (Real.log 2)) ^ (4 : ℕ))⁻¹ := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]
            congr 1; push_cast; ring
        _ ≤ 1 / 15 := by
            rw [Real.exp_log (by norm_num)]
            norm_num
    have hφ_large : ∀ r : ℝ, 0 < r → r ≤ 1 / 50 →
        (9 / 10 : ℝ) ≤ squareBumpPotential (1 / 20) r := by
      intro r hr0 hr50
      rw [squareBumpPotential_def]
      simp only [hr0.ne', ↓reduceIte]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp_arg : -((1 / 20 : ℝ) ^ 2) * Real.log 2 / r ^ 2 ≤ -4 * Real.log 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hr0)]
        have hsq_le : r ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr0, abs_of_pos (by norm_num)]; exact hr50)
        nlinarith
      have hexp_le : Real.exp (-((1 / 20 : ℝ) ^ 2) * Real.log 2 / r ^ 2) ≤ 1 / 10 := by
        calc Real.exp (-((1 / 20 : ℝ) ^ 2) * Real.log 2 / r ^ 2)
            ≤ Real.exp (-4 * Real.log 2) := Real.exp_le_exp.mpr hexp_arg
          _ = ((Real.exp (Real.log 2)) ^ (4 : ℕ))⁻¹ := by
              rw [← Real.exp_nat_mul, ← Real.exp_neg]
              congr 1; push_cast; ring
          _ ≤ 1 / 10 := by
              rw [Real.exp_log (by norm_num)]
              norm_num
      linarith
    have hu_first_nonneg :
        0 ≤ ∑ i₂ : Fin 2, sim51α 0 i₂ *
          unmarkedU sim51φ 2 i₂ z₀ (speciesSubconfig (sim51ConfigOfAt x M) i₂) := by
      rw [Fin.sum_univ_two, hsp0, unmarkedU_empty, mul_zero, zero_add]
      have hα01 : sim51α 0 1 = 1 / 10 := rfl
      rw [hα01]
      exact mul_nonneg (by norm_num)
        (unmarkedU_nonneg sim51φ 2 1 z₀ (speciesSubconfig (sim51ConfigOfAt x M) 1))
    have hv_first_ge :
        -(3 / 25 : ℝ) ≤
          ∑ i₂ : Fin 2, sim51γ 0 i₂ *
            unmarkedV sim51ψ 2 i₂ z₀ (speciesSubconfig (sim51ConfigOfAt x M) i₂) := by
      rw [Fin.sum_univ_two, hsp0, unmarkedV_empty]
      have hγ01 : sim51γ 0 1 = -3 / 10 := rfl
      rw [hγ01, mul_zero, zero_add]
      have hv_le : unmarkedV sim51ψ 2 1 z₀ (speciesSubconfig (sim51ConfigOfAt x M) 1) ≤
          (2 / 5 : ℝ) := by
        rw [unmarkedV_def]
        have hψ_le : ∀ w ∈ speciesSubconfig (sim51ConfigOfAt x M) 1,
            sim51ψ 0 1 ‖indLoc z₀ - indLoc w‖ ≤ 1 / 5 := by
          intro w hw
          have hw_ω := speciesSubconfig_subset (sim51ConfigOfAt x M) 1 hw
          rw [sim51ConfigOfAt_def, mem_image] at hw_ω
          rcases hw_ω with ⟨n, hn, rfl⟩
          rw [hnorm_pt n]
          exact (hψ_small _ (hdist_bnd n hn).1.le (hdist_bnd n hn).2).trans (by norm_num)
        have hmul := saturatedSum_le_mul_of_le (B := 1 / 5) _
          (speciesSubconfig (sim51ConfigOfAt x M) 1) 2 (by norm_num) hψ_le
        have hz0 : indSpecies z₀ = 0 := indSpecies_mk _ _ _
        rw [hz0]
        norm_num at hmul
        exact hmul
      linarith
    have hcard_ω : (sim51ConfigOfAt x M).card = M := by
      rw [sim51ConfigOfAt_def, card_image_of_injective, card_range]
      intro n₁ n₂ hn
      have hM_ne : (50 * ((M : ℝ) + 1)) ≠ 0 := by positivity
      have h0 := congrArg (fun z : Individual 2 ↦ indLoc z 0) hn
      rw [indLoc_mk, indLoc_mk] at h0
      change x 0 + (n₁ + 1 : ℝ) / (50 * ((M : ℝ) + 1)) =
        x 0 + (n₂ + 1 : ℝ) / (50 * ((M : ℝ) + 1)) at h0
      have hsub : (n₁ + 1 : ℝ) / (50 * ((M : ℝ) + 1)) =
          (n₂ + 1 : ℝ) / (50 * ((M : ℝ) + 1)) := by linarith
      rw [div_left_inj₀ hM_ne] at hsub
      have h1 : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
      exact Nat.cast_injective (R := ℝ) h1
    have hsum_uv_ge :
        (M : ℝ) * (7 / 100) ≤
          (∑ z ∈ sim51ConfigOfAt x M, sim51α 0 (indSpecies z) *
            (unmarkedU sim51φ 2 0 z
              (speciesSubconfig (insert z₀ ((sim51ConfigOfAt x M).erase z)) 0) -
              unmarkedU sim51φ 2 0 z (speciesSubconfig ((sim51ConfigOfAt x M).erase z) 0))) +
          (∑ z ∈ sim51ConfigOfAt x M, sim51γ 0 (indSpecies z) *
            (unmarkedV sim51ψ 2 0 z
              (speciesSubconfig (insert z₀ ((sim51ConfigOfAt x M).erase z)) 0) -
              unmarkedV sim51ψ 2 0 z (speciesSubconfig ((sim51ConfigOfAt x M).erase z) 0))) := by
      rw [← sum_add_distrib]
      have hterm_ge : ∀ z ∈ sim51ConfigOfAt x M,
          (7 / 100 : ℝ) ≤
            sim51α 0 (indSpecies z) *
              (unmarkedU sim51φ 2 0 z
                (speciesSubconfig (insert z₀ ((sim51ConfigOfAt x M).erase z)) 0) -
                unmarkedU sim51φ 2 0 z (speciesSubconfig ((sim51ConfigOfAt x M).erase z) 0)) +
            sim51γ 0 (indSpecies z) *
              (unmarkedV sim51ψ 2 0 z
                (speciesSubconfig (insert z₀ ((sim51ConfigOfAt x M).erase z)) 0) -
                unmarkedV sim51ψ 2 0 z (speciesSubconfig ((sim51ConfigOfAt x M).erase z) 0)) := by
        intro z hz
        rw [hsp0_insert z hz, hsp0_erase z hz]
        have h_mem := hz
        rw [sim51ConfigOfAt_def, mem_image] at h_mem
        rcases h_mem with ⟨n, hn, rfl⟩
        have hsp_pt : indSpecies (sim51ClosePtAt x M n) = 1 := indSpecies_mk _ _ _
        rw [hsp_pt, unmarkedU_empty, unmarkedV_empty, sub_zero, sub_zero]
        have hu_single : unmarkedU sim51φ 2 0 (sim51ClosePtAt x M n) {z₀} =
            squareBumpPotential (1 / 20) ‖indLoc (sim51ClosePtAt x M n) - indLoc z₀‖ := by
          rw [unmarkedU_def, saturatedSum_eq_sum_of_card_le]
          · simp [sim51φ]
          · intro w _
            exact (((isShortRangePotential_iff (1 / 20) _).mp
              (isShortRangePotential_squareBumpPotential (by norm_num))).1 _
              (norm_nonneg _)).1
          · rw [card_singleton]; norm_num
        have hv_single : unmarkedV sim51ψ 2 0 (sim51ClosePtAt x M n) {z₀} =
            normalPotential (7 / 100) (12 / 100)
              ‖indLoc (sim51ClosePtAt x M n) - indLoc z₀‖ := by
          rw [unmarkedV_def, saturatedSum_eq_sum_of_card_le]
          · simp [sim51ψ]
          · intro w _
            exact (((isMediumRangePotential_iff (7 / 100) (12 / 100) _).mp
              (isMediumRangePotential_normalPotential (by norm_num))).1 _
              (norm_nonneg _)).1
          · rw [card_singleton]; norm_num
        rw [hu_single, hv_single, norm_sub_rev (indLoc (sim51ClosePtAt x M n)), hnorm_pt n]
        have hφ_ge := hφ_large _ (hdist_bnd n hn).1 (hdist_bnd n hn).2
        have hψ_le := hψ_small _ (hdist_bnd n hn).1.le (hdist_bnd n hn).2
        have hα01 : sim51α 0 1 = 1 / 10 := rfl
        have hγ01 : sim51γ 0 1 = -3 / 10 := rfl
        rw [hα01, hγ01]
        linarith
      calc (M : ℝ) * (7 / 100)
          = ∑ _z ∈ sim51ConfigOfAt x M, (7 / 100 : ℝ) := by simp [hcard_ω]
        _ ≤ _ := sum_le_sum hterm_ge
    have hcov0 : sim51β₀ (indSpecies z₀) +
        ∑ k : Fin 2, sim51β (indSpecies z₀) k * sim51X k (indLoc z₀) =
        5 / 2 + 2 * x 0 + x 1 := by
      simp only [z₀, indSpecies_mk, indLoc_mk, Fin.sum_univ_two, sim51β₀, sim51β, sim51X]
      norm_num; ring
    have hz₀_sp : indSpecies z₀ = 0 := indSpecies_mk _ _ _
    rw [hcov0, hz₀_sp]
    linarith

/-- Compiling counterexample to Proposition 1 (`prop:LocallyStable`, `main.tex` §4.1) on the
exact two-species simulation parameters of `main.tex` §5.1 (`subsec:FirstSimulation`,
lines 616–629: $p = 2, K = 2, N = 2, R^{\mathrm{S}} = 0.05, R^{\mathrm{M}} = 0.07,
R^{\mathrm{L}} = 0.12, \beta_0 = (2.5, 2), \beta_1 = (2, 2.5), \beta_2 = (1, 1.5),
\alpha_{1, 1} = -0.2, \alpha_{1, 2} = \alpha_{2, 1} = 0.1, \alpha_{2, 2} = -0.6,
\gamma_{1, 1} = -0.6, \gamma_{1, 2} = \gamma_{2, 1} = -0.3, \gamma_{2, 2} = 0$, square-bump
short-range potential, normal medium-range potential, $W = [-1, 1]^2$): on the positive-measure
disk $B(0, 1/2) \subseteq W$, a translated $20$-point admissible configuration $\omega$ satisfies
$\pi((x, 0, m), \omega) > h_1(x, 0)$ for every $x \in B(0, 1/2)$ and $m \in \mathbb{R}$, refuting
the almost-everywhere bound $\pi \le h_1$ on $W$. -/
theorem exists_counterexample_prop_locallyStable_multiSpecies :
    let β₀ : Fin 2 → ℝ := ![5 / 2, 2]
    let X : Fin 2 → Plane → ℝ := ![fun x ↦ x 0, fun x ↦ x 1]
    let β : Fin 2 → Fin 2 → ℝ := fun i k ↦
      if i = 0 then (if k = 0 then 2 else 1) else (if k = 0 then 5 / 2 else 3 / 2)
    let φ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ squareBumpPotential (1 / 20)
    let ψ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ normalPotential (7 / 100) (12 / 100)
    let α : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = j then (if i = 0 then -1 / 5 else -3 / 5) else 1 / 10
    let γ : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = j then (if i = 0 then -3 / 5 else 0) else -3 / 10
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    IsSymmetricMatrix α ∧
    IsSymmetricMatrix γ ∧
    NonPositiveMediumInteractions γ ∧
    HasBoundedCovariates W X ∧
    (∀ i₁ i₂, IsShortRangePotential (1 / 20) (φ i₁ i₂)) ∧
    (∀ i₁ i₂, IsMediumRangePotential (7 / 100) (12 / 100) (ψ i₁ i₂)) ∧
    Metric.ball (0 : Plane) (1 / 2) ⊆ W ∧
    0 < MeasureTheory.volume (Metric.ball (0 : Plane) (1 / 2)) ∧
    (∀ x ∈ Metric.ball (0 : Plane) (1 / 2), ∀ m : ℝ, ∃ ω : Finset (Individual 2),
      IsAdmissibleConfig W ω ∧
      (x, (0 : Fin 2), m) ∉ ω ∧
      (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
      localStabilityBound β₀ X β 2 α x 0 <
        papangelouIntensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1 (x, 0, m) ω) ∧
    ¬ (∀ᵐ x ∂(MeasureTheory.volume.restrict W),
      ∀ (i : Fin 2) (m : ℝ) (ω : Finset (Individual 2)),
        IsAdmissibleConfig W ω →
        (x, i, m) ∉ ω →
        (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) →
        papangelouIntensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1 (x, i, m) ω ≤
          localStabilityBound β₀ X β 2 α x i) := by
  intro β₀ X β φ ψ α γ W
  have hball : Metric.ball (0 : Plane) (1 / 2) ⊆ W := ball_half_subset_unitBox
  have hpt : ∀ x ∈ Metric.ball (0 : Plane) (1 / 2), ∀ m : ℝ, ∃ ω : Finset (Individual 2),
      IsAdmissibleConfig W ω ∧
      (x, (0 : Fin 2), m) ∉ ω ∧
      (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
      localStabilityBound β₀ X β 2 α x 0 <
        papangelouIntensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1 (x, 0, m) ω := by
    intro x hx m
    obtain ⟨hadm, hnot, hinj, hlow⟩ := sim51ConfigOfAt_papangelou_lower hx m 20
    refine ⟨sim51ConfigOfAt x 20, hadm, hnot, hinj, ?_⟩
    have hbound :
        localStabilityBound β₀ X β 2 α x 0 = Real.exp (5 / 2 + 2 * x 0 + x 1 + 6 / 5) := by
      rw [localStabilityBound_def]
      congr 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [β₀, β, X, α, posPart]
      norm_num
      ring
    rw [hbound]
    have hexp_lt :
        Real.exp (5 / 2 + 2 * x 0 + x 1 + 6 / 5) <
          Real.exp (5 / 2 + 2 * x 0 + x 1 - 3 / 25 + (20 : ℝ) * (7 / 100)) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact lt_of_lt_of_le hexp_lt hlow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hball,
    Metric.measure_ball_pos MeasureTheory.volume (0 : Plane) (by norm_num), hpt, ?_⟩
  · rw [isSymmetricMatrix_iff]; intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> rfl
  · rw [isSymmetricMatrix_iff]; intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> rfl
  · rw [nonPositiveMediumInteractions_iff]
    intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> norm_num [γ]
  · rw [hasBoundedCovariates_iff]; intro k
    refine ⟨1, fun x hx ↦ ?_⟩
    fin_cases k
    · exact abs_le.mpr hx.1
    · exact abs_le.mpr hx.2
  · intro _ _; exact isShortRangePotential_squareBumpPotential (by norm_num)
  · intro _ _; exact isMediumRangePotential_normalPotential (by norm_num)
  · intro h_ae
    obtain ⟨x, hx, hPx⟩ := exists_mem_ball_of_ae_restrict hball h_ae
    obtain ⟨ω, hadm, hnot, hinj, hgt⟩ := hpt x hx 0
    exact (not_le_of_gt hgt) (hPx 0 0 ω hadm hnot hinj)

/-- Complete unboundedness of the Papangelou conditional intensity on the two-species §5.1
simulation parameters (`main.tex` §4.1 `prop:LocallyStable`, §5.1): for every $x \in B(0, 1/2)
\subseteq W = [-1, 1]^2$, $m \in \mathbb{R}$, and $B \in \mathbb{R}$, there exists a finite
admissible configuration $\omega$ of distinct locations in $W$ with $(x, 0, m) \notin \omega$
such that $\pi((x, 0, m), \omega) > e^B$. Hence no almost-everywhere local stability bound
$h(x)$ exists on $W$. -/
theorem exists_arbitrarily_large_papangelouIntensity_multiSpecies :
    let β₀ : Fin 2 → ℝ := ![5 / 2, 2]
    let X : Fin 2 → Plane → ℝ := ![fun x ↦ x 0, fun x ↦ x 1]
    let β : Fin 2 → Fin 2 → ℝ := fun i k ↦
      if i = 0 then (if k = 0 then 2 else 1) else (if k = 0 then 5 / 2 else 3 / 2)
    let φ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ squareBumpPotential (1 / 20)
    let ψ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ normalPotential (7 / 100) (12 / 100)
    let α : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = j then (if i = 0 then -1 / 5 else -3 / 5) else 1 / 10
    let γ : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = j then (if i = 0 then -3 / 5 else 0) else -3 / 10
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    Metric.ball (0 : Plane) (1 / 2) ⊆ W ∧
    0 < MeasureTheory.volume (Metric.ball (0 : Plane) (1 / 2)) ∧
    (∀ x ∈ Metric.ball (0 : Plane) (1 / 2), ∀ m B : ℝ, ∃ ω : Finset (Individual 2),
      IsAdmissibleConfig W ω ∧
      (x, (0 : Fin 2), m) ∉ ω ∧
      (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
      Real.exp B <
        papangelouIntensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1 (x, 0, m) ω) ∧
    ¬ (∃ h : Plane → ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict W),
      ∀ (i : Fin 2) (m : ℝ) (ω : Finset (Individual 2)),
        IsAdmissibleConfig W ω →
        (x, i, m) ∉ ω →
        (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) →
        papangelouIntensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1 (x, i, m) ω ≤ h x) := by
  intro β₀ X β φ ψ α γ W
  have hball : Metric.ball (0 : Plane) (1 / 2) ⊆ W := ball_half_subset_unitBox
  have hunb : ∀ x ∈ Metric.ball (0 : Plane) (1 / 2), ∀ m B : ℝ, ∃ ω : Finset (Individual 2),
      IsAdmissibleConfig W ω ∧
      (x, (0 : Fin 2), m) ∉ ω ∧
      (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
      Real.exp B <
        papangelouIntensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1 (x, 0, m) ω := by
    intro x hx m B
    obtain ⟨M, hM⟩ := exists_nat_gt ((B - (5 / 2 + 2 * x 0 + x 1 - 3 / 25)) / (7 / 100))
    obtain ⟨hadm, hnot, hinj, hlow⟩ := sim51ConfigOfAt_papangelou_lower hx m M
    refine ⟨sim51ConfigOfAt x M, hadm, hnot, hinj, ?_⟩
    have hlt :
        Real.exp B < Real.exp (5 / 2 + 2 * x 0 + x 1 - 3 / 25 + (M : ℝ) * (7 / 100)) := by
      apply Real.exp_lt_exp.mpr
      rw [div_lt_iff₀ (by norm_num)] at hM
      linarith
    exact lt_of_lt_of_le hlt hlow
  refine ⟨hball, Metric.measure_ball_pos MeasureTheory.volume (0 : Plane) (by norm_num),
    hunb, ?_⟩
  rintro ⟨h, hh⟩
  obtain ⟨x, hx, hPx⟩ := exists_mem_ball_of_ae_restrict hball hh
  have h_pos : 0 < max (h x) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨ω, hadm, hnot, hinj, hgt⟩ := hunb x hx 0 (Real.log (max (h x) 1) + 1)
  have h_le_exp : h x < Real.exp (Real.log (max (h x) 1) + 1) := by
    calc h x ≤ max (h x) 1 := le_max_left _ _
      _ = Real.exp (Real.log (max (h x) 1)) := (Real.exp_log h_pos).symm
      _ < Real.exp (Real.log (max (h x) 1) + 1) := Real.exp_lt_exp.mpr (by linarith)
  exact (not_le_of_gt (lt_trans h_le_exp hgt)) (hPx 0 0 ω hadm hnot hinj)

private noncomputable def markedCexPtAt (x : Plane) (M n : ℕ) : Individual 1 :=
  (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(n + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0],
    0, 1 / (5 * ((M : ℝ) + 1)))

private noncomputable def markedCexConfigAt (x : Plane) (M : ℕ) : Finset (Individual 1) := by
  classical
  exact (range M).image (markedCexPtAt x M)

private theorem markedCexConfigAt_def [DecidableEq (Individual 1)] (x : Plane) (M : ℕ) :
    markedCexConfigAt x M = (range M).image (markedCexPtAt x M) := by
  unfold markedCexConfigAt
  convert rfl

private theorem markedCexConfigAt_papangelou_lower {x : Plane}
    (hx : x ∈ Metric.ball (0 : Plane) (1 / 2)) {m : ℝ} (hm : m ∈ Set.Icc (1 / 2 : ℝ) 1)
    (M : ℕ) :
    let β₀ : Fin 1 → ℝ := fun _ ↦ 0
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let β : Fin 1 → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    IsAdmissibleConfig W (markedCexConfigAt x M) ∧
    (x, (0 : Fin 1), m) ∉ markedCexConfigAt x M ∧
    (∀ z ∈ markedCexConfigAt x M, 0 < indMark z ∧ indMark z ≤ 1) ∧
    (∀ z₁ ∈ markedCexConfigAt x M, ∀ z₂ ∈ markedCexConfigAt x M,
      indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
    Real.exp (M : ℝ) ≤
      papangelouIntensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 (x, 0, m)
        (markedCexConfigAt x M) := by
  classical
  intro β₀ X β φ ψ α γ W
  let z₀ : Individual 1 := (x, 0, m)
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm.1
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hm_mark_lt : 1 / (5 * ((M : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hz₀_notMem : z₀ ∉ markedCexConfigAt x M := by
    intro hz₀
    rw [markedCexConfigAt_def, mem_image] at hz₀
    rcases hz₀ with ⟨n, _, hEq⟩
    have hm_eq := congrArg indMark hEq
    dsimp [markedCexPtAt, z₀] at hm_eq
    rw [indMark_mk, indMark_mk] at hm_eq
    linarith [hm.1]
  refine ⟨?_, hz₀_notMem, ?_, ?_, ?_⟩
  · rcases mem_ball_half_coords hx with ⟨hx0_abs, hx1_abs⟩
    rcases abs_lt.mp hx0_abs with ⟨hx0_lo, hx0_hi⟩
    rcases abs_lt.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
    rw [isAdmissibleConfig_iff]
    intro z hz
    rw [markedCexConfigAt_def, mem_image] at hz
    rcases hz with ⟨n, hn, rfl⟩
    rw [mem_range] at hn
    have hn_le : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn.le
    have hpos : 0 ≤ (n + 1 : ℝ) / (4 * ((M : ℝ) + 1)) := by positivity
    have hle4 : (n + 1 : ℝ) / (4 * ((M : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [indLoc_mk]
    dsimp [W]
    have hx0 : (markedCexPtAt x M n).1 0 = x 0 + (n + 1 : ℝ) / (4 * ((M : ℝ) + 1)) :=
      plane_add_apply _ _ 0
    have hx1 : (markedCexPtAt x M n).1 1 = x 1 := by
      change (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm _) 1 = x 1
      rw [plane_add_apply, plane_mk_apply_one, add_zero]
    simp only [Set.mem_Icc, hx0, hx1]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro z hz
    rw [markedCexConfigAt_def, mem_image] at hz
    rcases hz with ⟨n, _, rfl⟩
    dsimp [markedCexPtAt]
    rw [indMark_mk]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  · intro z₁ hz₁ z₂ hz₂ hloc
    rw [markedCexConfigAt_def, mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨n₁, _, rfl⟩
    rcases hz₂ with ⟨n₂, _, rfl⟩
    have hden : (4 * ((M : ℝ) + 1)) ≠ 0 := by positivity
    have h0 := congrArg (fun v : Plane ↦ v 0) hloc
    rw [indLoc_mk, indLoc_mk] at h0
    change (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]) 0 =
      (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]) 0 at h0
    rw [plane_add_apply, plane_add_apply, plane_mk_apply_zero, plane_mk_apply_zero] at h0
    have hsub : (n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)) =
        (n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)) := by linarith
    rw [div_left_inj₀ hden] at hsub
    have hn : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
    rw [Nat.cast_injective (R := ℝ) hn]
  · have hα_symm : IsSymmetricMatrix α := (isSymmetricMatrix_iff α).mpr (fun _ _ ↦ rfl)
    have hγ_symm : IsSymmetricMatrix γ := (isSymmetricMatrix_iff γ).mpr (fun _ _ ↦ rfl)
    change Real.exp (M : ℝ) ≤
      papangelouIntensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 z₀ (markedCexConfigAt x M)
    rw [papangelouIntensity_explicit β₀ X β (markedU φ 1) (markedV ψ 1)
      hα_symm hγ_symm one_ne_zero hz₀_notMem]
    apply Real.exp_le_exp.mpr
    have hsp_all : ∀ s : Finset (Individual 1), speciesSubconfig s 0 = s := by
      intro s
      rw [speciesSubconfig_def, filter_eq_self]
      intro w _
      exact Subsingleton.elim _ _
    have hcov_rhs : β₀ (indSpecies z₀) +
        ∑ k : Fin 0, β (indSpecies z₀) k * X k (indLoc z₀) = 0 := by
      simp [β₀]
    have hdist_z0 : ∀ n ∈ range M,
        2 * ‖indLoc (markedCexPtAt x M n) - indLoc z₀‖ /
          (indMark (markedCexPtAt x M n) + indMark z₀) ≤ 1 := by
      intro n hn
      rw [mem_range] at hn
      have hn_le : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn.le
      have hnorm : ‖indLoc (markedCexPtAt x M n) - indLoc z₀‖ =
          (n + 1 : ℝ) / (4 * ((M : ℝ) + 1)) := by
        have hsub : indLoc (markedCexPtAt x M n) - indLoc z₀ =
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(n + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0] := by
          dsimp [z₀, markedCexPtAt]
          rw [indLoc_mk, indLoc_mk, add_sub_cancel_left]
        rw [hsub]
        have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![(n + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]‖ ^ 2 =
            ((n + 1 : ℝ) / (4 * ((M : ℝ) + 1))) ^ 2 := by
          rw [plane_norm_sq, plane_mk_apply_zero, plane_mk_apply_one]
          ring
        have h0 : 0 ≤ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![(n + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]‖ := norm_nonneg _
        have h1 : 0 ≤ (n + 1 : ℝ) / (4 * ((M : ℝ) + 1)) := by positivity
        nlinarith
      have hle4 : (n + 1 : ℝ) / (4 * ((M : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hm1 : indMark (markedCexPtAt x M n) = 1 / (5 * ((M : ℝ) + 1)) := indMark_mk _ _ _
      have hm0 : indMark z₀ = m := indMark_mk _ _ _
      have hmark_pos : 0 < 1 / (5 * ((M : ℝ) + 1)) := by positivity
      have hsum_pos : 0 < 1 / (5 * ((M : ℝ) + 1)) + m := add_pos hmark_pos hm_pos
      rw [hnorm, hm1, hm0, div_le_one hsum_pos]
      linarith [hm.1, hle4]
    have hdist_diff : ∀ {n₁ n₂ : ℕ}, n₁ ≠ n₂ →
        1 < 2 * ‖indLoc (markedCexPtAt x M n₁) - indLoc (markedCexPtAt x M n₂)‖ /
          (indMark (markedCexPtAt x M n₁) + indMark (markedCexPtAt x M n₂)) := by
      intro n₁ n₂ hne
      have hnorm : ‖indLoc (markedCexPtAt x M n₁) - indLoc (markedCexPtAt x M n₂)‖ =
          |(n₁ : ℝ) - n₂| / (4 * ((M : ℝ) + 1)) := by
        have hsub : indLoc (markedCexPtAt x M n₁) - indLoc (markedCexPtAt x M n₂) =
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0] -
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![(n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0] := by
          dsimp [markedCexPtAt]
          rw [indLoc_mk, indLoc_mk, add_sub_add_left_eq_sub]
        rw [hsub]
        have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![(n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0] -
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![(n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]‖ ^ 2 =
            (|(n₁ : ℝ) - n₂| / (4 * ((M : ℝ) + 1))) ^ 2 := by
          rw [plane_norm_sq, plane_sub_apply, plane_sub_apply,
            plane_mk_apply_zero, plane_mk_apply_zero, plane_mk_apply_one, plane_mk_apply_one,
            sub_zero, zero_pow two_ne_zero, add_zero, div_pow, sq_abs]
          field_simp
          ring
        have h0 : 0 ≤ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![(n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0] -
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![(n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]‖ := norm_nonneg _
        have h1 : 0 ≤ |(n₁ : ℝ) - n₂| / (4 * ((M : ℝ) + 1)) := by positivity
        nlinarith
      have hge1 : (1 : ℝ) ≤ |(n₁ : ℝ) - n₂| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (n₁ : ℝ) + 1 ≤ n₂ := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hsub : (n₂ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hm1 : indMark (markedCexPtAt x M n₁) = 1 / (5 * ((M : ℝ) + 1)) := indMark_mk _ _ _
      have hm2 : indMark (markedCexPtAt x M n₂) = 1 / (5 * ((M : ℝ) + 1)) := indMark_mk _ _ _
      have hsum_pos : 0 < 1 / (5 * ((M : ℝ) + 1)) + 1 / (5 * ((M : ℝ) + 1)) := by positivity
      rw [hnorm, hm1, hm2, lt_div_iff₀ hsum_pos]
      have hcancel :
          1 / (5 * ((M : ℝ) + 1)) + 1 / (5 * ((M : ℝ) + 1)) <
            2 * (1 / (4 * ((M : ℝ) + 1))) := by
        have hden_pos : (0 : ℝ) < 5 * ((M : ℝ) + 1) := by positivity
        rw [← add_div, mul_one_div, lt_div_iff₀ (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ hden_pos]
        nlinarith
      have hmul_le :
          2 * (1 / (4 * ((M : ℝ) + 1))) ≤ 2 * (|(n₁ : ℝ) - n₂| / (4 * ((M : ℝ) + 1))) := by
        have hle : 1 / (4 * ((M : ℝ) + 1)) ≤ |(n₁ : ℝ) - n₂| / (4 * ((M : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hge1 (by positivity)
        linarith
      linarith
    have hcard_ω : (markedCexConfigAt x M).card = M := by
      rw [markedCexConfigAt_def, card_image_of_injective, card_range]
      intro n₁ n₂ hn
      have hden : (4 * ((M : ℝ) + 1)) ≠ 0 := by positivity
      have h0 := congrArg (fun z : Individual 1 ↦ indLoc z 0) hn
      rw [indLoc_mk, indLoc_mk] at h0
      change (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![(n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]) 0 =
        (x + (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![(n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)), 0]) 0 at h0
      rw [plane_add_apply, plane_add_apply, plane_mk_apply_zero, plane_mk_apply_zero] at h0
      have hsub : (n₁ + 1 : ℝ) / (4 * ((M : ℝ) + 1)) =
          (n₂ + 1 : ℝ) / (4 * ((M : ℝ) + 1)) := by linarith
      rw [div_left_inj₀ hden] at hsub
      have h1 : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
      exact Nat.cast_injective (R := ℝ) h1
    have hsum_ge :
        (M : ℝ) ≤
          ∑ z ∈ markedCexConfigAt x M, α (indSpecies z₀) (indSpecies z) *
            (markedU φ 1 (indSpecies z₀) z
              (speciesSubconfig (insert z₀ ((markedCexConfigAt x M).erase z)) (indSpecies z₀)) -
            markedU φ 1 (indSpecies z₀) z
              (speciesSubconfig ((markedCexConfigAt x M).erase z) (indSpecies z₀))) := by
      have hterm : ∀ z ∈ markedCexConfigAt x M,
          (1 : ℝ) ≤ α (indSpecies z₀) (indSpecies z) *
            (markedU φ 1 (indSpecies z₀) z
              (speciesSubconfig (insert z₀ ((markedCexConfigAt x M).erase z)) (indSpecies z₀)) -
            markedU φ 1 (indSpecies z₀) z
              (speciesSubconfig ((markedCexConfigAt x M).erase z) (indSpecies z₀))) := by
        intro z hz
        have hα1 : α (indSpecies z₀) (indSpecies z) = 1 := rfl
        have hz₀0 : indSpecies z₀ = 0 := indSpecies_mk _ _ _
        rw [hα1, one_mul, hz₀0, hsp_all, hsp_all]
        rw [markedCexConfigAt_def, mem_image] at hz
        rcases hz with ⟨n, hn, rfl⟩
        have herase_zero :
            ∀ w ∈ (markedCexConfigAt x M).erase (markedCexPtAt x M n),
              φ (indSpecies (markedCexPtAt x M n)) 0
                (2 * ‖indLoc (markedCexPtAt x M n) - indLoc w‖ /
                  (indMark (markedCexPtAt x M n) + indMark w)) = 0 := by
          intro w hw
          have hne_w : w ≠ markedCexPtAt x M n := ne_of_mem_erase hw
          have hw_mem := mem_of_mem_erase hw
          rw [markedCexConfigAt_def, mem_image] at hw_mem
          rcases hw_mem with ⟨k, _, rfl⟩
          have hnk : n ≠ k := fun h ↦ hne_w (by rw [h])
          dsimp [φ]
          apply stepPotential_of_notMem
          intro hmem
          linarith [hdist_diff hnk, hmem.2]
        have h_er :
            markedU φ 1 0 (markedCexPtAt x M n)
              ((markedCexConfigAt x M).erase (markedCexPtAt x M n)) = 0 := by
          rw [markedU_def]
          apply le_antisymm
          · rw [saturatedSum_le_iff]
            intro η hη _
            rw [sum_congr rfl (fun w hw ↦ herase_zero w (hη hw)), sum_const_zero]
          · exact saturatedSum_nonneg _ _ _
        have hz0_one :
            φ (indSpecies (markedCexPtAt x M n)) 0
              (2 * ‖indLoc (markedCexPtAt x M n) - indLoc z₀‖ /
                (indMark (markedCexPtAt x M n) + indMark z₀)) = 1 := by
          dsimp [φ]
          apply stepPotential_of_mem
          have hden_pos : 0 < indMark (markedCexPtAt x M n) + indMark z₀ := by
            rw [indMark_mk, indMark_mk]
            dsimp [markedCexPtAt]
            exact add_pos (by positivity) hm_pos
          exact ⟨div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hden_pos.le,
            hdist_z0 n hn⟩
        have h_ins :
            1 ≤ markedU φ 1 0 (markedCexPtAt x M n)
              (insert z₀ ((markedCexConfigAt x M).erase (markedCexPtAt x M n))) := by
          rw [markedU_def]
          calc (1 : ℝ)
              = ∑ w ∈ ({z₀} : Finset (Individual 1)),
                  φ (indSpecies (markedCexPtAt x M n)) 0
                    (2 * ‖indLoc (markedCexPtAt x M n) - indLoc w‖ /
                      (indMark (markedCexPtAt x M n) + indMark w)) := by
                simp [hz0_one]
            _ ≤ _ := sum_le_saturatedSum _ (singleton_subset_iff.mpr (mem_insert_self _ _))
                (by rw [card_singleton]; norm_num)
        linarith
      calc (M : ℝ) = ∑ _z ∈ markedCexConfigAt x M, (1 : ℝ) := by simp [hcard_ω]
        _ ≤ _ := sum_le_sum hterm
    have hfirst_nonneg :
        0 ≤ ∑ i₂ : Fin 1, α (indSpecies z₀) i₂ *
          markedU φ 1 i₂ z₀ (speciesSubconfig (markedCexConfigAt x M) i₂) := by
      rw [Fin.sum_univ_one]
      have hα00 : α (indSpecies z₀) 0 = 1 := rfl
      rw [hα00, one_mul]
      exact markedU_nonneg _ _ _ _ _
    have hγ0 :
        (∑ i₂ : Fin 1, γ (indSpecies z₀) i₂ *
          markedV ψ 1 i₂ z₀ (speciesSubconfig (markedCexConfigAt x M) i₂)) +
        (∑ z ∈ markedCexConfigAt x M, γ (indSpecies z₀) (indSpecies z) *
          (markedV ψ 1 (indSpecies z₀) z
            (speciesSubconfig (insert z₀ ((markedCexConfigAt x M).erase z)) (indSpecies z₀)) -
          markedV ψ 1 (indSpecies z₀) z
            (speciesSubconfig ((markedCexConfigAt x M).erase z) (indSpecies z₀)))) = 0 := by
      simp [γ]
    rw [hcov_rhs]
    linarith

/-- Marked single-species counterexample to Proposition 1 (`prop:LocallyStable`, `main.tex` §4.1):
even with $p = 1$ species, $\gamma = 0$, $N = 1$, step potential $\mathbf{1}_{[0, 1]}$, and
positive marks $0 < m \le 1$ on $W = [-1, 1]^2$, heterogeneous marks break the planar kissing-number
constraint of Lemma 1 across the entire positive-measure disk $B(0, 1/2) \subseteq W$ and mark
interval $m \in [1/2, 1]$: $\pi((x, 0, m), \omega) \ge e^7 > e^6 = h_1(x, 0)$, and in fact
$\pi((x, 0, m), \omega)$ grows arbitrarily large as $|\omega|$ increases, so no almost-everywhere
local stability bound $h(x)$ exists on $W$. -/
theorem exists_counterexample_prop_locallyStable_marked :
    let β₀ : Fin 1 → ℝ := fun _ ↦ 0
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let β : Fin 1 → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    IsSymmetricMatrix α ∧
    IsSymmetricMatrix γ ∧
    NonPositiveMediumInteractions γ ∧
    HasBoundedCovariates W X ∧
    (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
    (∀ i₁ i₂, IsMediumRangePotential 2 3 (ψ i₁ i₂)) ∧
    Metric.ball (0 : Plane) (1 / 2) ⊆ W ∧
    0 < MeasureTheory.volume (Metric.ball (0 : Plane) (1 / 2)) ∧
    (∀ x ∈ Metric.ball (0 : Plane) (1 / 2), ∀ m ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∃ ω : Finset (Individual 1),
        IsAdmissibleConfig W ω ∧
        (x, (0 : Fin 1), m) ∉ ω ∧
        (∀ z ∈ ω, 0 < indMark z ∧ indMark z ≤ 1) ∧
        (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
        localStabilityBound β₀ X β 1 α x 0 <
          papangelouIntensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 (x, 0, m) ω) ∧
    ¬ (∀ᵐ x ∂(MeasureTheory.volume.restrict W),
      ∀ (i : Fin 1) (m : ℝ) (ω : Finset (Individual 1)),
        0 < m → m ≤ 1 →
        IsAdmissibleConfig W ω →
        (x, i, m) ∉ ω →
        (∀ z ∈ ω, 0 < indMark z ∧ indMark z ≤ 1) →
        (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) →
        papangelouIntensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 (x, i, m) ω ≤
          localStabilityBound β₀ X β 1 α x i) ∧
    ¬ (∃ h : Plane → ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict W),
      ∀ (i : Fin 1) (m : ℝ) (ω : Finset (Individual 1)),
        0 < m → m ≤ 1 →
        IsAdmissibleConfig W ω →
        (x, i, m) ∉ ω →
        (∀ z ∈ ω, 0 < indMark z ∧ indMark z ≤ 1) →
        (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) →
        papangelouIntensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 (x, i, m) ω ≤ h x) := by
  intro β₀ X β φ ψ α γ W
  have hball : Metric.ball (0 : Plane) (1 / 2) ⊆ W := ball_half_subset_unitBox
  have hpt : ∀ x ∈ Metric.ball (0 : Plane) (1 / 2), ∀ m ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∃ ω : Finset (Individual 1),
        IsAdmissibleConfig W ω ∧
        (x, (0 : Fin 1), m) ∉ ω ∧
        (∀ z ∈ ω, 0 < indMark z ∧ indMark z ≤ 1) ∧
        (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
        localStabilityBound β₀ X β 1 α x 0 <
          papangelouIntensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 (x, 0, m) ω := by
    intro x hx m hm
    obtain ⟨hadm, hnot, hmarks, hinj, hlow⟩ := markedCexConfigAt_papangelou_lower hx hm 7
    refine ⟨markedCexConfigAt x 7, hadm, hnot, hmarks, hinj, ?_⟩
    have hbound : localStabilityBound β₀ X β 1 α x 0 = Real.exp 6 := by
      rw [localStabilityBound_def]
      congr 1
      simp [β₀, α, posPart]
    rw [hbound]
    have hexp_lt : Real.exp 6 < Real.exp ((7 : ℕ) : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact lt_of_lt_of_le hexp_lt hlow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hball,
    Metric.measure_ball_pos MeasureTheory.volume (0 : Plane) (by norm_num), hpt, ?_, ?_⟩
  · rw [isSymmetricMatrix_iff]; intro i₁ i₂; rfl
  · rw [isSymmetricMatrix_iff]; intro i₁ i₂; rfl
  · rw [nonPositiveMediumInteractions_iff]; intro i₁ i₂; simp [γ]
  · rw [hasBoundedCovariates_iff]; intro k; exact Fin.elim0 k
  · intro _ _; exact isShortRangePotential_stepPotential zero_le_one
  · intro _ _; exact isMediumRangePotential_geyerPotential 2 3
  · intro h_ae
    obtain ⟨x, hx, hPx⟩ := exists_mem_ball_of_ae_restrict hball h_ae
    obtain ⟨ω, hadm, hnot, hmarks, hinj, hgt⟩ := hpt x hx 1 ⟨by norm_num, le_rfl⟩
    exact (not_le_of_gt hgt) (hPx 0 1 ω one_pos le_rfl hadm hnot hmarks hinj)
  · rintro ⟨h, hh⟩
    obtain ⟨x, hx, hPx⟩ := exists_mem_ball_of_ae_restrict hball hh
    have h_pos : 0 < max (h x) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.log (max (h x) 1))
    obtain ⟨hadm, hnot, hmarks, hinj, hlow⟩ :=
      markedCexConfigAt_papangelou_lower hx ⟨by norm_num, le_rfl⟩ M
    have h_lt_exp : h x < Real.exp (M : ℝ) := by
      calc h x ≤ max (h x) 1 := le_max_left _ _
        _ = Real.exp (Real.log (max (h x) 1)) := (Real.exp_log h_pos).symm
        _ < Real.exp (M : ℝ) := Real.exp_lt_exp.mpr hM
    exact (not_le_of_gt (lt_of_lt_of_le h_lt_exp hlow))
      (hPx 0 1 (markedCexConfigAt x M) one_pos le_rfl hadm hnot hmarks hinj)

end Papers.arxiv_2205_03967
