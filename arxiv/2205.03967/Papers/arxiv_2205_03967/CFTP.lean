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

public import Papers.arxiv_2205_03967.Simulation

/-!
# Coupling From The Past (CFTP) Factorization, Monotonicity, and Errata (`arXiv:2205.03967v2`)

Formalizes Supplementary §3 (`supplementary_material.tex` lines 196–224) of `arXiv:2205.03967v2`:
the factorization $\pi(z, \omega) = \pi_{\mathrm{increasing}}(z, \omega) \cdot
\pi_{\mathrm{decreasing}}(z, \omega)$ under Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$), the
upper bounds $\pi_{\mathrm{decreasing}} \le 1$ and $\pi_{\mathrm{increasing}} \le h_1$, monotonicity
of $\pi_{\mathrm{increasing}}$ and antitonicity of $\pi_{\mathrm{decreasing}}$ together with the
repaired CFTP birth-rate sandwich in the unsaturated pairwise regime $N = \infty$, counterexamples
showing that **both** monotonicity claims fail under finite saturation $N < \infty$, and a
disproof of the literal line-222 swapped bounding rate labels $\alpha_{\min}$ and $\alpha_{\max}$.

## Main declarations

- `Papers.«arxiv-2205.03967».cftpTermA`, `cftpTermG`, `piIncreasing`, `piDecreasing`:
  CFTP exponents $A((x, i, m), \omega)$ and $G((x, i, m), \omega)$ and factors
  $\pi_{\mathrm{increasing}}$, $\pi_{\mathrm{decreasing}}$ (`supplementary_material.tex` §3,
  lines 203–214).
- `Papers.«arxiv-2205.03967».cftpAlphaMin`, `cftpAlphaMax`: the literal expressions printed in
  `supplementary_material.tex` §3 line 222.
- `Papers.«arxiv-2205.03967».cftpLowerRate`, `cftpUpperRate`: the mathematically valid lower and
  upper CFTP acceptance-rate bounds
  $\pi_{\mathrm{increasing}}(z, l) \pi_{\mathrm{decreasing}}(z, u)$ and
  $\pi_{\mathrm{increasing}}(z, u) \pi_{\mathrm{decreasing}}(z, l)$ for
  $l \subseteq \omega \subseteq u$.
- `Papers.«arxiv-2205.03967».papangelouIntensity_eq_piIncreasing_mul_piDecreasing`,
  `piDecreasing_le_one`, `piIncreasing_le_localStabilityBound`: algebraic factorization and upper
  bounds under Hypothesis **(H)**.
- `Papers.«arxiv-2205.03967».mono_piIncreasing_unsat_unmarked`,
  `antitone_piDecreasing_unsat_unmarked`, `mono_piIncreasing_unsat_marked`,
  `antitone_piDecreasing_unsat_marked`, `cftp_sandwich_unsat_unmarked`,
  `cftp_sandwich_unsat_marked`: full monotonicity and corrected CFTP sandwich inequalities in the
  unsaturated pairwise limit $N = \infty$ (`⊤ : ℕ∞`) for both unmarked and marked potentials.
- `Papers.«arxiv-2205.03967».exists_not_mono_piIncreasing_saturated`,
  `exists_not_antitone_piDecreasing_saturated`, `exists_cftpAlphaMax_lt_cftpAlphaMin`: explicit
  finite-$N$ counterexamples to monotonicity/antitonicity of $\pi_{\mathrm{increasing}}$ and
  $\pi_{\mathrm{decreasing}}$ and explicit strict disproof $\alpha_{\max}(z, l, u) <
  \alpha_{\min}(z, l, u)$ of line 222.

## Source correspondence

- `supplementary_material.tex`:
  - §3 (lines 196–224): all definitions, factorizations, monotonicity theorems, and errata
    witnesses above.

## Formalization notes

- **Finite-saturation non-monotonicity (`supplementary_material.tex` §3, line 219)**: line 219
  claims unconditionally that $\pi_{\mathrm{increasing}}$ is increasing and
  $\pi_{\mathrm{decreasing}}$ is decreasing whenever $u, v$ are increasing. Both statements hold in
  the unsaturated pairwise regime $N = \infty$ (`mono_piIncreasing_unsat_*`,
  `antitone_piDecreasing_unsat_*`), but both fail for finite saturation $N < \infty$ because adding
  neighbours saturates marginal increments $\Delta_{z_0} u(z, \omega)$
  (`exists_not_mono_piIncreasing_saturated`, `exists_not_antitone_piDecreasing_saturated`).
- **Swapped CFTP bounding rates (`supplementary_material.tex` §3, line 222)**: line 222 writes
  $\alpha_{\min}(z, l, u) = \pi_{\mathrm{increasing}}(z, u) \cdot \pi_{\mathrm{decreasing}}(z, l)$
  and $\alpha_{\max}(z, l, u) = \pi_{\mathrm{increasing}}(z, l) \cdot
  \pi_{\mathrm{decreasing}}(z, u)$, interchanging the lower and upper bounds whenever $l \subset u$
  (`exists_cftpAlphaMax_lt_cftpAlphaMin`, repaired in `cftp_sandwich_unsat_*`).
-/

public section

namespace Papers.arxiv_2205_03967

open Finset Real

/-! ### Supplementary §3: CFTP definitions and algebraic factorization -/

/-- Short-range negative-interaction exponent $A((x, i, m), \omega)$ of the CFTP factorization
(`supplementary_material.tex` §3, lines 205–208):
$$A((x, i, m), \omega) := \sum_{i_2=1}^p \min(\alpha_{i, i_2}, 0) \biggl(u((x, i, m), \omega_{i_2})
  + \sum_{z \in \omega_{i_2}} [u(z, ((\omega \setminus \{z\}) \cup \{(x, i, m)\})_i) -
  u(z, (\omega \setminus \{z\})_i)]\biggr).$$ -/
noncomputable def cftpTermA {p : ℕ} (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) : ℝ := by
  classical
  exact ∑ i₂ : Fin p, min (α (indSpecies z₀) i₂) 0 *
    (u i₂ z₀ (speciesSubconfig ω i₂) +
      ∑ z ∈ speciesSubconfig ω i₂,
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))))

theorem cftpTermA_def {p : ℕ} [DecidableEq (Individual p)]
    (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    cftpTermA u α z₀ ω =
      ∑ i₂ : Fin p, min (α (indSpecies z₀) i₂) 0 *
        (u i₂ z₀ (speciesSubconfig ω i₂) +
          ∑ z ∈ speciesSubconfig ω i₂,
            (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
              u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) := by
  unfold cftpTermA
  convert rfl

private theorem sum_coeff_mul_speciesSubconfig_add {p : ℕ}
    (ω : Finset (Individual p)) (c a : Fin p → ℝ) (b : Individual p → ℝ) :
    (∑ i₂ : Fin p, c i₂ * (a i₂ + ∑ z ∈ speciesSubconfig ω i₂, b z)) =
      (∑ i₂ : Fin p, c i₂ * a i₂) + ∑ z ∈ ω, c (indSpecies z) * b z := by
  classical
  simp_rw [mul_add, sum_add_distrib]
  congr 1
  rw [← sum_speciesSubconfig ω]
  refine sum_congr rfl (fun i₂ _ ↦ ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun z hz ↦ ?_)
  rw [(mem_speciesSubconfig.mp hz).2]

theorem cftpTermA_eq_split {p : ℕ} [DecidableEq (Individual p)]
    (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    cftpTermA u α z₀ ω =
      (∑ i₂ : Fin p, min (α (indSpecies z₀) i₂) 0 * u i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ z ∈ ω, min (α (indSpecies z₀) (indSpecies z)) 0 *
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) := by
  rw [cftpTermA_def]
  exact sum_coeff_mul_speciesSubconfig_add ω _ _ _

/-- Medium-range negative-interaction exponent $G((x, i, m), \omega)$ of the CFTP factorization
(`supplementary_material.tex` §3, lines 211–214). -/
noncomputable def cftpTermG {p : ℕ} (v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) : ℝ := by
  classical
  exact ∑ i₂ : Fin p, min (γ (indSpecies z₀) i₂) 0 *
    (v i₂ z₀ (speciesSubconfig ω i₂) +
      ∑ z ∈ speciesSubconfig ω i₂,
        (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))))

theorem cftpTermG_def {p : ℕ} [DecidableEq (Individual p)]
    (v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    cftpTermG v γ z₀ ω =
      ∑ i₂ : Fin p, min (γ (indSpecies z₀) i₂) 0 *
        (v i₂ z₀ (speciesSubconfig ω i₂) +
          ∑ z ∈ speciesSubconfig ω i₂,
            (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
              v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) := by
  unfold cftpTermG
  convert rfl

theorem cftpTermG_eq_split {p : ℕ} [DecidableEq (Individual p)]
    (v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    cftpTermG v γ z₀ ω =
      (∑ i₂ : Fin p, min (γ (indSpecies z₀) i₂) 0 * v i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ z ∈ ω, min (γ (indSpecies z₀) (indSpecies z)) 0 *
        (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) := by
  rw [cftpTermG_def]
  exact sum_coeff_mul_speciesSubconfig_add ω _ _ _

/-- Positive-interaction CFTP factor $\pi_{\mathrm{increasing}}(z_0, \omega)$ obtained from
`eq:ModelPapangelou` by replacing $\alpha_{i, i_2}$ with $\max(\alpha_{i, i_2}, 0)$ and setting
$\gamma_{i, i_2} = 0$ (`supplementary_material.tex` §3, line 203). -/
noncomputable def piIncreasing {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) : ℝ := by
  classical
  exact Real.exp
    (β₀ (indSpecies z₀) +
    (∑ k : Fin K, β (indSpecies z₀) k * X k (indLoc z₀)) +
    ∑ i₂ : Fin p, max (α (indSpecies z₀) i₂) 0 *
      (u i₂ z₀ (speciesSubconfig ω i₂) +
        ∑ z ∈ speciesSubconfig ω i₂,
          (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))))

theorem piIncreasing_def {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u : Fin p → Individual p → Finset (Individual p) → ℝ) (α : Fin p → Fin p → ℝ)
    (z₀ : Individual p) (ω : Finset (Individual p)) :
    piIncreasing β₀ X β u α z₀ ω =
      Real.exp
        (β₀ (indSpecies z₀) +
        (∑ k : Fin K, β (indSpecies z₀) k * X k (indLoc z₀)) +
        ∑ i₂ : Fin p, max (α (indSpecies z₀) i₂) 0 *
          (u i₂ z₀ (speciesSubconfig ω i₂) +
            ∑ z ∈ speciesSubconfig ω i₂,
              (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
                u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))))) := by
  unfold piIncreasing
  convert rfl

theorem piIncreasing_pos {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    0 < piIncreasing β₀ X β u α z₀ ω := by
  classical
  rw [piIncreasing_def]
  exact Real.exp_pos _

theorem piIncreasing_eq_split {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u : Fin p → Individual p → Finset (Individual p) → ℝ) (α : Fin p → Fin p → ℝ)
    (z₀ : Individual p) (ω : Finset (Individual p)) :
    piIncreasing β₀ X β u α z₀ ω =
      Real.exp
        (β₀ (indSpecies z₀) +
        (∑ k : Fin K, β (indSpecies z₀) k * X k (indLoc z₀)) +
        (∑ i₂ : Fin p, max (α (indSpecies z₀) i₂) 0 * u i₂ z₀ (speciesSubconfig ω i₂)) +
        (∑ z ∈ ω, max (α (indSpecies z₀) (indSpecies z)) 0 *
          (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))))) := by
  rw [piIncreasing_def]
  congr 1
  rw [add_assoc (β₀ (indSpecies z₀) + _)]
  congr 1
  exact sum_coeff_mul_speciesSubconfig_add ω _ _ _

theorem piIncreasing_eq_papangelouIntensity {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) {α : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) {C : ℝ} (hC : C ≠ 0) {z₀ : Individual p}
    {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω) :
    piIncreasing β₀ X β u α z₀ ω =
      papangelouIntensity β₀ X β u v (fun i j ↦ max (α i j) 0) (fun _ _ ↦ 0) C z₀ ω := by
  classical
  have hmax : IsSymmetricMatrix (fun i j ↦ max (α i j) 0) :=
    (isSymmetricMatrix_iff _).mpr (fun i₁ i₂ ↦ by rw [(isSymmetricMatrix_iff α).mp hα i₁ i₂])
  have hzero : IsSymmetricMatrix (fun _ _ : Fin p ↦ (0 : ℝ)) :=
    (isSymmetricMatrix_iff _).mpr (fun _ _ ↦ rfl)
  rw [piIncreasing_eq_split, papangelouIntensity_explicit β₀ X β u v hmax hzero hC hz₀]
  simp

/-- Negative-interaction CFTP factor
$\pi_{\mathrm{decreasing}}((x, i, m), \omega) := \exp[A((x, i, m), \omega) + G((x, i, m), \omega)]$
(`supplementary_material.tex` §3, line 203). -/
noncomputable def piDecreasing {p : ℕ} (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) : ℝ :=
  Real.exp (cftpTermA u α z₀ ω + cftpTermG v γ z₀ ω)

theorem piDecreasing_def {p : ℕ} (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    piDecreasing u v α γ z₀ ω = Real.exp (cftpTermA u α z₀ ω + cftpTermG v γ z₀ ω) := (rfl)

theorem piDecreasing_pos {p : ℕ} (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    0 < piDecreasing u v α γ z₀ ω :=
  Real.exp_pos _

/-- Literal expression named $\alpha_{\min}(z_0, \omega_l, \omega_u)$ in
`supplementary_material.tex` §3 line 222:
$\pi_{\mathrm{increasing}}(z_0, \omega_u) \cdot \pi_{\mathrm{decreasing}}(z_0, \omega_l)$.
Note that under monotonicity of $\pi_{\mathrm{increasing}}$ and antitonicity of
$\pi_{\mathrm{decreasing}}$ this is actually the **upper** bound on $\pi(z_0, \omega)$ for
$\omega_l \subseteq \omega \subseteq \omega_u$ (the paper swaps $\alpha_{\min}$ and
$\alpha_{\max}$). -/
noncomputable def cftpAlphaMin {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) : ℝ :=
  piIncreasing β₀ X β u α z₀ ωu * piDecreasing u v α γ z₀ ωl

theorem cftpAlphaMin_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) :
    cftpAlphaMin β₀ X β u v α γ z₀ ωl ωu =
      piIncreasing β₀ X β u α z₀ ωu * piDecreasing u v α γ z₀ ωl := (rfl)

/-- Literal expression named $\alpha_{\max}(z_0, \omega_l, \omega_u)$ in
`supplementary_material.tex` §3 line 222:
$\pi_{\mathrm{increasing}}(z_0, \omega_l) \cdot \pi_{\mathrm{decreasing}}(z_0, \omega_u)$.
Note that this is actually the **lower** bound on $\pi(z_0, \omega)$ for
$\omega_l \subseteq \omega \subseteq \omega_u$. -/
noncomputable def cftpAlphaMax {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) : ℝ :=
  piIncreasing β₀ X β u α z₀ ωl * piDecreasing u v α γ z₀ ωu

theorem cftpAlphaMax_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) :
    cftpAlphaMax β₀ X β u v α γ z₀ ωl ωu =
      piIncreasing β₀ X β u α z₀ ωl * piDecreasing u v α γ z₀ ωu := (rfl)

/-- Mathematically valid CFTP lower bounding rate $\pi_{\mathrm{increasing}}(z_0, \omega_l) \cdot
\pi_{\mathrm{decreasing}}(z_0, \omega_u)$ for $\omega_l \subseteq \omega \subseteq \omega_u$. -/
noncomputable def cftpLowerRate {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) : ℝ :=
  piIncreasing β₀ X β u α z₀ ωl * piDecreasing u v α γ z₀ ωu

theorem cftpLowerRate_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) :
    cftpLowerRate β₀ X β u v α γ z₀ ωl ωu =
      piIncreasing β₀ X β u α z₀ ωl * piDecreasing u v α γ z₀ ωu := (rfl)

/-- Mathematically valid CFTP upper bounding rate $\pi_{\mathrm{increasing}}(z_0, \omega_u) \cdot
\pi_{\mathrm{decreasing}}(z_0, \omega_l)$ for $\omega_l \subseteq \omega \subseteq \omega_u$. -/
noncomputable def cftpUpperRate {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) : ℝ :=
  piIncreasing β₀ X β u α z₀ ωu * piDecreasing u v α γ z₀ ωl

theorem cftpUpperRate_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p)
    (ωl ωu : Finset (Individual p)) :
    cftpUpperRate β₀ X β u v α γ z₀ ωl ωu =
      piIncreasing β₀ X β u α z₀ ωu * piDecreasing u v α γ z₀ ωl := (rfl)

/-- CFTP factorization identity under Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$):
$\pi(z_0, \omega) = \pi_{\mathrm{increasing}}(z_0, \omega) \cdot
\pi_{\mathrm{decreasing}}(z_0, \omega)$ (`supplementary_material.tex` §3, line 203). -/
theorem papangelouIntensity_eq_piIncreasing_mul_piDecreasing {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hH : NonPositiveMediumInteractions γ) {C : ℝ} (hC : C ≠ 0)
    {z₀ : Individual p} {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω) :
    papangelouIntensity β₀ X β u v α γ C z₀ ω =
      piIncreasing β₀ X β u α z₀ ω * piDecreasing u v α γ z₀ ω := by
  classical
  rw [papangelouIntensity_explicit β₀ X β u v hα hγ hC hz₀,
    piIncreasing_eq_split, piDecreasing_def, cftpTermA_eq_split, cftpTermG_eq_split,
    ← Real.exp_add]
  congr 1
  have hα_split1 :
      (∑ i₂ : Fin p, max (α (indSpecies z₀) i₂) 0 * u i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ i₂ : Fin p, min (α (indSpecies z₀) i₂) 0 * u i₂ z₀ (speciesSubconfig ω i₂)) =
      ∑ i₂ : Fin p, α (indSpecies z₀) i₂ * u i₂ z₀ (speciesSubconfig ω i₂) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i₂ _ ↦ ?_)
    rw [← add_mul, max_add_min, add_zero]
  have hα_split2 :
      (∑ z ∈ ω, max (α (indSpecies z₀) (indSpecies z)) 0 *
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) +
      (∑ z ∈ ω, min (α (indSpecies z₀) (indSpecies z)) 0 *
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) =
      ∑ z ∈ ω, α (indSpecies z₀) (indSpecies z) *
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun z _ ↦ ?_)
    rw [← add_mul, max_add_min, add_zero]
  have hγ_eq1 :
      (∑ i₂ : Fin p, min (γ (indSpecies z₀) i₂) 0 * v i₂ z₀ (speciesSubconfig ω i₂)) =
      ∑ i₂ : Fin p, γ (indSpecies z₀) i₂ * v i₂ z₀ (speciesSubconfig ω i₂) := by
    refine sum_congr rfl (fun i₂ _ ↦ ?_)
    rw [min_eq_left ((nonPositiveMediumInteractions_iff _).mp hH _ _)]
  have hγ_eq2 :
      (∑ z ∈ ω, min (γ (indSpecies z₀) (indSpecies z)) 0 *
        (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) =
      ∑ z ∈ ω, γ (indSpecies z₀) (indSpecies z) *
        (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))) := by
    refine sum_congr rfl (fun z _ ↦ ?_)
    rw [min_eq_left ((nonPositiveMediumInteractions_iff _).mp hH _ _)]
  linarith

/-- Whenever $u$ and $v$ are non-negative and inclusion-monotone, $\pi_{\mathrm{decreasing}}(z_0,
\omega) \le 1$ (`supplementary_material.tex` §3, line 220). -/
theorem piDecreasing_le_one {p : ℕ}
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (hu_nonneg : ∀ i z η₀, 0 ≤ u i z η₀)
    (hu_mono : ∀ i z {η₁ η₂}, η₁ ⊆ η₂ → u i z η₁ ≤ u i z η₂)
    (hv_nonneg : ∀ i z η₀, 0 ≤ v i z η₀)
    (hv_mono : ∀ i z {η₁ η₂}, η₁ ⊆ η₂ → v i z η₁ ≤ v i z η₂)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    piDecreasing u v α γ z₀ ω ≤ 1 := by
  classical
  rw [piDecreasing_def, Real.exp_le_one_iff]
  have hA : cftpTermA u α z₀ ω ≤ 0 := by
    rw [cftpTermA_def]
    refine sum_nonpos (fun i₂ _ ↦ mul_nonpos_of_nonpos_of_nonneg (min_le_right _ 0) ?_)
    refine add_nonneg (hu_nonneg _ _ _) (sum_nonneg (fun z _ ↦ sub_nonneg.mpr ?_))
    exact hu_mono _ _ (speciesSubconfig_mono (subset_insert z₀ (ω.erase z)) _)
  have hG : cftpTermG v γ z₀ ω ≤ 0 := by
    rw [cftpTermG_def]
    refine sum_nonpos (fun i₂ _ ↦ mul_nonpos_of_nonpos_of_nonneg (min_le_right _ 0) ?_)
    refine add_nonneg (hv_nonneg _ _ _) (sum_nonneg (fun z _ ↦ sub_nonneg.mpr ?_))
    exact hv_mono _ _ (speciesSubconfig_mono (subset_insert z₀ (ω.erase z)) _)
  exact add_nonpos hA hG

theorem piDecreasing_le_one_unmarked {p : ℕ} (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    piDecreasing (unmarkedU φ N) (unmarkedV ψ N) α γ z₀ ω ≤ 1 :=
  piDecreasing_le_one (unmarkedU φ N) (unmarkedV ψ N)
    (fun i z η₀ ↦ unmarkedU_nonneg φ N i z η₀)
    (fun i z _ _ h ↦ unmarkedU_mono φ N i z h)
    (fun i z η₀ ↦ unmarkedV_nonneg ψ N i z η₀)
    (fun i z _ _ h ↦ unmarkedV_mono ψ N i z h) α γ z₀ ω

theorem piDecreasing_le_one_marked {p : ℕ} (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (α γ : Fin p → Fin p → ℝ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    piDecreasing (markedU φ N) (markedV ψ N) α γ z₀ ω ≤ 1 :=
  piDecreasing_le_one (markedU φ N) (markedV ψ N)
    (fun i z η₀ ↦ markedU_nonneg φ N i z η₀)
    (fun i z _ _ h ↦ markedU_mono φ N i z h)
    (fun i z η₀ ↦ markedV_nonneg ψ N i z η₀)
    (fun i z _ _ h ↦ markedV_mono ψ N i z h) α γ z₀ ω

/-- Bound $\pi_{\mathrm{increasing}}(z_0, \omega) \le h_1(x_0, i_0)$ for unmarked short-range
potentials under the repaired local-stability hypothesis of Proposition 1 (`main.tex` §4.1,
`supplementary_material.tex` §3 line 220). -/
theorem piIncreasing_le_localStabilityBound {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ) {α : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α)
    (hφ_Icc : ∀ i₁ i₂ r, 0 ≤ r → φ i₁ i₂ r ∈ Set.Icc (0 : ℝ) 1)
    (hφ_anti : ∀ i₁ i₂, AntitoneOn (φ i₁ i₂) (Set.Ici 0))
    {z₀ : Individual p} {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω)
    (h_inter : ∀ j ≠ indSpecies z₀,
      α (indSpecies z₀) j ≤ 0 ∨ (speciesSubconfig ω j).card ≤ 5 * N) :
    piIncreasing β₀ X β (unmarkedU φ (N : ℕ∞)) α z₀ ω ≤
      localStabilityBound β₀ X β N α (indLoc z₀) (indSpecies z₀) := by
  have hmax_symm : IsSymmetricMatrix (fun i j ↦ max (α i j) 0) :=
    (isSymmetricMatrix_iff _).mpr (fun i₁ i₂ ↦ by rw [(isSymmetricMatrix_iff α).mp hα i₁ i₂])
  have hzero_symm : IsSymmetricMatrix (fun _ _ : Fin p ↦ (0 : ℝ)) :=
    (isSymmetricMatrix_iff _).mpr (fun _ _ ↦ rfl)
  have hH_zero : NonPositiveMediumInteractions (fun _ _ : Fin p ↦ (0 : ℝ)) :=
    (nonPositiveMediumInteractions_iff _).mpr (fun _ _ ↦ le_rfl)
  have h_inter_max : ∀ j ≠ indSpecies z₀,
      max (α (indSpecies z₀) j) 0 ≤ 0 ∨ (speciesSubconfig ω j).card ≤ 5 * N := by
    intro j hj
    rcases h_inter j hj with hle | hcard
    · exact Or.inl (max_le hle le_rfl)
    · exact Or.inr hcard
  have hle := papangelouIntensity_le_localStabilityBound β₀ X β φ (fun _ _ _ ↦ 0) N
    (fun i j ↦ max (α i j) 0) (fun _ _ ↦ 0) 1 one_ne_zero hmax_symm hzero_symm hH_zero
    hφ_Icc hφ_anti hz₀ h_inter_max
  rw [← piIncreasing_eq_papangelouIntensity β₀ X β (unmarkedU φ (N : ℕ∞))
    (unmarkedV (fun _ _ _ ↦ 0) (N : ℕ∞)) hα one_ne_zero hz₀] at hle
  refine hle.trans_eq ?_
  rw [localStabilityBound_def, localStabilityBound_def]
  congr 2
  congr 1
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [posPart_def, posPart_def, max_assoc, max_self]

/-! ### Unsaturated ($N = \infty$) monotonicity and repaired CFTP sandwich bounds -/

private theorem unsat_term_sum_mono {p : ℕ}
    (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (F : Individual p → Fin p → Individual p → ℝ)
    {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)}
    (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂)
    (hF_nonneg : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ w ∈ insert z₀ ω₂, 0 ≤ F z j w)
    (hu_eq : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ η₀ : Finset (Individual p),
      η₀ ⊆ insert z₀ ω₂ → u j z η₀ = ∑ w ∈ η₀, F z j w)
    (i₂ : Fin p) :
    (u i₂ z₀ (speciesSubconfig ω₁ i₂) +
      ∑ z ∈ speciesSubconfig ω₁ i₂,
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω₁.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω₁.erase z) (indSpecies z₀)))) ≤
    (u i₂ z₀ (speciesSubconfig ω₂ i₂) +
      ∑ z ∈ speciesSubconfig ω₂ i₂,
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω₂.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω₂.erase z) (indSpecies z₀)))) := by
  classical
  have hz₀1 : z₀ ∉ ω₁ := fun h ↦ hz₀ (hω h)
  have hz₀_in : z₀ ∈ insert z₀ ω₂ := mem_insert_self _ _
  have hsub₁ : speciesSubconfig ω₁ i₂ ⊆ insert z₀ ω₂ :=
    (speciesSubconfig_subset ω₁ i₂).trans (hω.trans (subset_insert z₀ ω₂))
  have hsub₂ : speciesSubconfig ω₂ i₂ ⊆ insert z₀ ω₂ :=
    (speciesSubconfig_subset ω₂ i₂).trans (subset_insert z₀ ω₂)
  have h1 : u i₂ z₀ (speciesSubconfig ω₁ i₂) ≤ u i₂ z₀ (speciesSubconfig ω₂ i₂) := by
    rw [hu_eq z₀ hz₀_in i₂ _ hsub₁, hu_eq z₀ hz₀_in i₂ _ hsub₂]
    exact sum_le_sum_of_subset_of_nonneg (speciesSubconfig_mono hω i₂)
      (fun w hw _ ↦ hF_nonneg z₀ hz₀_in i₂ w (hsub₂ hw))
  have hdiff : ∀ {ω : Finset (Individual p)}, ω ⊆ ω₂ → z₀ ∉ ω →
      ∀ z ∈ speciesSubconfig ω i₂,
        u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)) =
        F z (indSpecies z₀) z₀ := by
    intro ω hω₂ hnot z hz
    have hz_in : z ∈ insert z₀ ω₂ := mem_insert_of_mem (hω₂ (speciesSubconfig_subset ω i₂ hz))
    have hsub_er : speciesSubconfig (ω.erase z) (indSpecies z₀) ⊆ insert z₀ ω₂ :=
      (speciesSubconfig_subset _ _).trans
        ((erase_subset _ _).trans (hω₂.trans (subset_insert z₀ ω₂)))
    have hsub_ins : speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀) ⊆ insert z₀ ω₂ := by
      rw [speciesSubconfig_insert_of_eq _ z₀ rfl]
      exact insert_subset_iff.mpr ⟨hz₀_in, hsub_er⟩
    rw [hu_eq z hz_in (indSpecies z₀) _ hsub_ins,
      hu_eq z hz_in (indSpecies z₀) _ hsub_er,
      speciesSubconfig_insert_of_eq _ z₀ rfl, sum_insert]
    · ring
    · simp [hnot]
  have h2 :
      (∑ z ∈ speciesSubconfig ω₁ i₂,
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω₁.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω₁.erase z) (indSpecies z₀)))) ≤
      (∑ z ∈ speciesSubconfig ω₂ i₂,
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω₂.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω₂.erase z) (indSpecies z₀)))) := by
    rw [sum_congr rfl (fun z hz ↦ hdiff hω hz₀1 z hz),
      sum_congr rfl (fun z hz ↦ hdiff Subset.rfl hz₀ z hz)]
    exact sum_le_sum_of_subset_of_nonneg (speciesSubconfig_mono hω i₂)
      (fun z hz _ ↦ hF_nonneg z (hsub₂ hz) (indSpecies z₀) z₀ hz₀_in)
  exact add_le_add h1 h2

private theorem mono_piIncreasing_unsat_core {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (F : Individual p → Fin p → Individual p → ℝ)
    (α : Fin p → Fin p → ℝ) {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)}
    (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂)
    (hF_nonneg : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ w ∈ insert z₀ ω₂, 0 ≤ F z j w)
    (hu_eq : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ η₀ : Finset (Individual p),
      η₀ ⊆ insert z₀ ω₂ → u j z η₀ = ∑ w ∈ η₀, F z j w) :
    piIncreasing β₀ X β u α z₀ ω₁ ≤ piIncreasing β₀ X β u α z₀ ω₂ := by
  classical
  rw [piIncreasing_def, piIncreasing_def]
  apply Real.exp_le_exp.mpr
  refine add_le_add le_rfl (sum_le_sum (fun i₂ _ ↦ ?_))
  exact mul_le_mul_of_nonneg_left
    (unsat_term_sum_mono u F hω hz₀ hF_nonneg hu_eq i₂) (le_max_right _ 0)

private theorem antitone_piDecreasing_unsat_core {p : ℕ}
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (Fu Fv : Individual p → Fin p → Individual p → ℝ)
    (α γ : Fin p → Fin p → ℝ) {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)}
    (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂)
    (hFu_nonneg : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ w ∈ insert z₀ ω₂, 0 ≤ Fu z j w)
    (hu_eq : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ η₀ : Finset (Individual p),
      η₀ ⊆ insert z₀ ω₂ → u j z η₀ = ∑ w ∈ η₀, Fu z j w)
    (hFv_nonneg : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ w ∈ insert z₀ ω₂, 0 ≤ Fv z j w)
    (hv_eq : ∀ z ∈ insert z₀ ω₂, ∀ j : Fin p, ∀ η₀ : Finset (Individual p),
      η₀ ⊆ insert z₀ ω₂ → v j z η₀ = ∑ w ∈ η₀, Fv z j w) :
    piDecreasing u v α γ z₀ ω₂ ≤ piDecreasing u v α γ z₀ ω₁ := by
  classical
  rw [piDecreasing_def, piDecreasing_def]
  apply Real.exp_le_exp.mpr
  refine add_le_add ?_ ?_
  · rw [cftpTermA_def, cftpTermA_def]
    refine sum_le_sum (fun i₂ _ ↦ ?_)
    exact mul_le_mul_of_nonpos_left
      (unsat_term_sum_mono u Fu hω hz₀ hFu_nonneg hu_eq i₂) (min_le_right _ 0)
  · rw [cftpTermG_def, cftpTermG_def]
    refine sum_le_sum (fun i₂ _ ↦ ?_)
    exact mul_le_mul_of_nonpos_left
      (unsat_term_sum_mono v Fv hω hz₀ hFv_nonneg hv_eq i₂) (min_le_right _ 0)

/-- In the unsaturated pairwise regime $N = \infty$ (`⊤ : ℕ∞`), $\pi_{\mathrm{increasing}}(z_0,
\cdot)$ is inclusion-monotone on unmarked potentials whenever $\varphi \ge 0$ on $[0, \infty)$ and
$z_0 \notin \omega_2$ (`supplementary_material.tex` §3, line 219 repaired). -/
theorem mono_piIncreasing_unsat_unmarked {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ : Fin p → Fin p → ℝ → ℝ) (α : Fin p → Fin p → ℝ)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)} (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂) :
    piIncreasing β₀ X β (unmarkedU φ ⊤) α z₀ ω₁ ≤
      piIncreasing β₀ X β (unmarkedU φ ⊤) α z₀ ω₂ :=
  mono_piIncreasing_unsat_core β₀ X β (unmarkedU φ ⊤)
    (fun z j w ↦ φ (indSpecies z) j ‖indLoc z - indLoc w‖) α hω hz₀
    (fun _ _ _ _ _ ↦ hφ_nonneg _ _ _ (norm_nonneg _))
    (fun _ _ _ η₀ _ ↦ unmarkedU_top_eq_sum φ _ _ η₀
      (fun _ _ ↦ hφ_nonneg _ _ _ (norm_nonneg _)))

/-- In the unsaturated pairwise regime $N = \infty$ (`⊤ : ℕ∞`), $\pi_{\mathrm{decreasing}}(z_0,
\cdot)$ is inclusion-antitone on unmarked potentials whenever $\varphi, \psi \ge 0$ on $[0, \infty)$
and $z_0 \notin \omega_2$ (`supplementary_material.tex` §3, line 219 repaired). -/
theorem antitone_piDecreasing_unsat_unmarked {p : ℕ}
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (α γ : Fin p → Fin p → ℝ)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)} (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂) :
    piDecreasing (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ω₂ ≤
      piDecreasing (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ω₁ :=
  antitone_piDecreasing_unsat_core (unmarkedU φ ⊤) (unmarkedV ψ ⊤)
    (fun z j w ↦ φ (indSpecies z) j ‖indLoc z - indLoc w‖)
    (fun z j w ↦ ψ (indSpecies z) j ‖indLoc z - indLoc w‖)
    α γ hω hz₀
    (fun _ _ _ _ _ ↦ hφ_nonneg _ _ _ (norm_nonneg _))
    (fun _ _ _ η₀ _ ↦ unmarkedU_top_eq_sum φ _ _ η₀
      (fun _ _ ↦ hφ_nonneg _ _ _ (norm_nonneg _)))
    (fun _ _ _ _ _ ↦ hψ_nonneg _ _ _ (norm_nonneg _))
    (fun _ _ _ η₀ _ ↦ unmarkedV_top_eq_sum ψ _ _ η₀
      (fun _ _ ↦ hψ_nonneg _ _ _ (norm_nonneg _)))

/-- In the unsaturated pairwise regime $N = \infty$ (`⊤ : ℕ∞`), $\pi_{\mathrm{increasing}}(z_0,
\cdot)$ is inclusion-monotone on marked potentials whenever $\varphi \ge 0$ on $[0, \infty)$,
$z_0$ and all points of $\omega_2$ have positive marks, and $z_0 \notin \omega_2$
(`supplementary_material.tex` §3, line 219 repaired). -/
theorem mono_piIncreasing_unsat_marked {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ : Fin p → Fin p → ℝ → ℝ) (α : Fin p → Fin p → ℝ)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)} (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂)
    (hz₀_mark : 0 < indMark z₀) (hω₂_mark : ∀ z ∈ ω₂, 0 < indMark z) :
    piIncreasing β₀ X β (markedU φ ⊤) α z₀ ω₁ ≤
      piIncreasing β₀ X β (markedU φ ⊤) α z₀ ω₂ := by
  have hmark_in : ∀ z ∈ insert z₀ ω₂, 0 < indMark z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz2
    · exact hz₀_mark
    · exact hω₂_mark z hz2
  refine mono_piIncreasing_unsat_core β₀ X β (markedU φ ⊤)
    (fun z j w ↦ φ (indSpecies z) j (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))
    α hω hz₀ ?_ ?_
  · intro z hz j w hw
    exact hφ_nonneg _ _ _ (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (add_pos (hmark_in z hz) (hmark_in w hw)).le)
  · intro z hz j η₀ hη₀
    exact markedU_top_eq_sum φ j z η₀ (fun w hw ↦ hφ_nonneg _ _ _
      (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
        (add_pos (hmark_in z hz) (hmark_in w (hη₀ hw))).le))

/-- In the unsaturated pairwise regime $N = \infty$ (`⊤ : ℕ∞`), $\pi_{\mathrm{decreasing}}(z_0,
\cdot)$ is inclusion-antitone on marked potentials whenever $\varphi, \psi \ge 0$ on $[0, \infty)$,
$z_0$ and all points of $\omega_2$ have positive marks, and $z_0 \notin \omega_2$
(`supplementary_material.tex` §3, line 219 repaired). -/
theorem antitone_piDecreasing_unsat_marked {p : ℕ}
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (α γ : Fin p → Fin p → ℝ)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {z₀ : Individual p} {ω₁ ω₂ : Finset (Individual p)} (hω : ω₁ ⊆ ω₂) (hz₀ : z₀ ∉ ω₂)
    (hz₀_mark : 0 < indMark z₀) (hω₂_mark : ∀ z ∈ ω₂, 0 < indMark z) :
    piDecreasing (markedU φ ⊤) (markedV ψ ⊤) α γ z₀ ω₂ ≤
      piDecreasing (markedU φ ⊤) (markedV ψ ⊤) α γ z₀ ω₁ := by
  have hmark_in : ∀ z ∈ insert z₀ ω₂, 0 < indMark z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz2
    · exact hz₀_mark
    · exact hω₂_mark z hz2
  refine antitone_piDecreasing_unsat_core (markedU φ ⊤) (markedV ψ ⊤)
    (fun z j w ↦ φ (indSpecies z) j (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))
    (fun z j w ↦ ψ (indSpecies z) j (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))
    α γ hω hz₀ ?_ ?_ ?_ ?_
  · intro z hz j w hw
    exact hφ_nonneg _ _ _ (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (add_pos (hmark_in z hz) (hmark_in w hw)).le)
  · intro z hz j η₀ hη₀
    exact markedU_top_eq_sum φ j z η₀ (fun w hw ↦ hφ_nonneg _ _ _
      (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
        (add_pos (hmark_in z hz) (hmark_in w (hη₀ hw))).le))
  · intro z hz j w hw
    exact hψ_nonneg _ _ _ (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (add_pos (hmark_in z hz) (hmark_in w hw)).le)
  · intro z hz j η₀ hη₀
    exact markedV_top_eq_sum ψ j z η₀ (fun w hw ↦ hψ_nonneg _ _ _
      (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
        (add_pos (hmark_in z hz) (hmark_in w (hη₀ hw))).le))

/-- Corrected CFTP sandwich inequality in the unsaturated pairwise regime $N = \infty$ for unmarked
potentials (`supplementary_material.tex` §3, line 222 repaired): for $\omega_l \subseteq \omega
\subseteq \omega_u$ with $z_0 \notin \omega_u$ under Hypothesis **(H)** ($\gamma_{i_1, i_2} \le 0$),
$$\alpha_{\max}(z_0, \omega_l, \omega_u) = \pi_{\mathrm{increasing}}(z_0, \omega_l)
  \pi_{\mathrm{decreasing}}(z_0, \omega_u) \le \pi(z_0, \omega) \le
  \pi_{\mathrm{increasing}}(z_0, \omega_u) \pi_{\mathrm{decreasing}}(z_0, \omega_l)
  = \alpha_{\min}(z_0, \omega_l, \omega_u).$$ -/
theorem cftp_sandwich_unsat_unmarked {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) {α γ : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hH : NonPositiveMediumInteractions γ) {C : ℝ} (hC : C ≠ 0)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {z₀ : Individual p} {ωl ω ωu : Finset (Individual p)}
    (hl : ωl ⊆ ω) (hu : ω ⊆ ωu) (hz₀ : z₀ ∉ ωu) :
    let pi := papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C z₀ ω
    cftpLowerRate β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ωl ωu ≤ pi ∧
      pi ≤ cftpUpperRate β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ωl ωu := by
  intro pi
  have hz₀_ω : z₀ ∉ ω := fun h ↦ hz₀ (hu h)
  have hfac : pi =
      piIncreasing β₀ X β (unmarkedU φ ⊤) α z₀ ω *
        piDecreasing (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ω :=
    papangelouIntensity_eq_piIncreasing_mul_piDecreasing β₀ X β
      (unmarkedU φ ⊤) (unmarkedV ψ ⊤) hα hγ hH hC hz₀_ω
  have hinc_l := mono_piIncreasing_unsat_unmarked β₀ X β φ α hφ_nonneg hl hz₀_ω
  have hinc_u := mono_piIncreasing_unsat_unmarked β₀ X β φ α hφ_nonneg hu hz₀
  have hdec_u := antitone_piDecreasing_unsat_unmarked φ ψ α γ hφ_nonneg hψ_nonneg hu hz₀
  have hdec_l := antitone_piDecreasing_unsat_unmarked φ ψ α γ hφ_nonneg hψ_nonneg hl hz₀_ω
  rw [cftpLowerRate_def, cftpUpperRate_def, hfac]
  exact ⟨mul_le_mul hinc_l hdec_u (piDecreasing_pos _ _ _ _ _ _).le
      (piIncreasing_pos _ _ _ _ _ _ _).le,
    mul_le_mul hinc_u hdec_l (piDecreasing_pos _ _ _ _ _ _).le
      (piIncreasing_pos _ _ _ _ _ _ _).le⟩

/-- Corrected CFTP sandwich inequality in the unsaturated pairwise regime $N = \infty$ for marked
potentials (`supplementary_material.tex` §3, line 222 repaired). -/
theorem cftp_sandwich_unsat_marked {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) {α γ : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hH : NonPositiveMediumInteractions γ) {C : ℝ} (hC : C ≠ 0)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {z₀ : Individual p} {ωl ω ωu : Finset (Individual p)}
    (hl : ωl ⊆ ω) (hu : ω ⊆ ωu) (hz₀ : z₀ ∉ ωu)
    (hz₀_mark : 0 < indMark z₀) (hωu_mark : ∀ z ∈ ωu, 0 < indMark z) :
    let pi := papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C z₀ ω
    cftpLowerRate β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ z₀ ωl ωu ≤ pi ∧
      pi ≤ cftpUpperRate β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ z₀ ωl ωu := by
  intro pi
  have hz₀_ω : z₀ ∉ ω := fun h ↦ hz₀ (hu h)
  have hω_mark : ∀ z ∈ ω, 0 < indMark z := fun z hz ↦ hωu_mark z (hu hz)
  have hfac : pi =
      piIncreasing β₀ X β (markedU φ ⊤) α z₀ ω *
        piDecreasing (markedU φ ⊤) (markedV ψ ⊤) α γ z₀ ω :=
    papangelouIntensity_eq_piIncreasing_mul_piDecreasing β₀ X β
      (markedU φ ⊤) (markedV ψ ⊤) hα hγ hH hC hz₀_ω
  have hinc_l := mono_piIncreasing_unsat_marked β₀ X β φ α hφ_nonneg hl hz₀_ω hz₀_mark hω_mark
  have hinc_u := mono_piIncreasing_unsat_marked β₀ X β φ α hφ_nonneg hu hz₀ hz₀_mark hωu_mark
  have hdec_u :=
    antitone_piDecreasing_unsat_marked φ ψ α γ hφ_nonneg hψ_nonneg hu hz₀ hz₀_mark hωu_mark
  have hdec_l :=
    antitone_piDecreasing_unsat_marked φ ψ α γ hφ_nonneg hψ_nonneg hl hz₀_ω hz₀_mark hω_mark
  rw [cftpLowerRate_def, cftpUpperRate_def, hfac]
  exact ⟨mul_le_mul hinc_l hdec_u (piDecreasing_pos _ _ _ _ _ _).le
      (piIncreasing_pos _ _ _ _ _ _ _).le,
    mul_le_mul hinc_u hdec_l (piDecreasing_pos _ _ _ _ _ _).le
      (piIncreasing_pos _ _ _ _ _ _ _).le⟩

/-! ### Supplementary §3 counterexamples: finite-N non-monotonicity and line-222 label swap -/

private theorem plane_sub_apply (u v : Plane) (i : Fin 2) : (u - v) i = u i - v i := (rfl)

private theorem plane_zero_apply (i : Fin 2) : (0 : Plane) i = 0 := (rfl)

private noncomputable def cftpCexZ0 : Individual 1 := (0, 0, 0)
private noncomputable def cftpCexZ1 : Individual 1 :=
  ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4 / 5, 0], 0, 0)
private noncomputable def cftpCexZ2 : Individual 1 :=
  ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![7 / 5, 0], 0, 0)

private theorem cftpCex_geometry :
    cftpCexZ1 ≠ cftpCexZ2 ∧
    cftpCexZ0 ∉ ({cftpCexZ1, cftpCexZ2} : Finset (Individual 1)) ∧
    ‖indLoc cftpCexZ0 - indLoc cftpCexZ1‖ = 4 / 5 ∧
    ‖indLoc cftpCexZ1 - indLoc cftpCexZ2‖ = 3 / 5 ∧
    ‖indLoc cftpCexZ0 - indLoc cftpCexZ2‖ = 7 / 5 := by
  have h12 : cftpCexZ1 ≠ cftpCexZ2 := by
    intro h
    have h0 := congrArg (fun z : Individual 1 ↦ indLoc z 0) h
    rw [indLoc_mk, indLoc_mk] at h0
    change (4 / 5 : ℝ) = 7 / 5 at h0
    norm_num at h0
  have hz0_1 : cftpCexZ0 ≠ cftpCexZ1 := by
    intro h
    have h0 := congrArg (fun z : Individual 1 ↦ indLoc z 0) h
    rw [indLoc_mk, indLoc_mk] at h0
    change (0 : ℝ) = 4 / 5 at h0
    norm_num at h0
  have hz0_2 : cftpCexZ0 ≠ cftpCexZ2 := by
    intro h
    have h0 := congrArg (fun z : Individual 1 ↦ indLoc z 0) h
    rw [indLoc_mk, indLoc_mk] at h0
    change (0 : ℝ) = 7 / 5 at h0
    norm_num at h0
  have hnorm01 : ‖indLoc cftpCexZ0 - indLoc cftpCexZ1‖ = 4 / 5 := by
    have hsq : ‖indLoc cftpCexZ0 - indLoc cftpCexZ1‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      rw [plane_norm_sq]
      simp only [cftpCexZ0, cftpCexZ1, indLoc_mk, plane_sub_apply, plane_zero_apply,
        plane_mk_apply_zero, plane_mk_apply_one]
      norm_num
    nlinarith [norm_nonneg (indLoc cftpCexZ0 - indLoc cftpCexZ1)]
  have hnorm12 : ‖indLoc cftpCexZ1 - indLoc cftpCexZ2‖ = 3 / 5 := by
    have hsq : ‖indLoc cftpCexZ1 - indLoc cftpCexZ2‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [plane_norm_sq]
      simp only [cftpCexZ1, cftpCexZ2, indLoc_mk, plane_sub_apply,
        plane_mk_apply_zero, plane_mk_apply_one]
      norm_num
    nlinarith [norm_nonneg (indLoc cftpCexZ1 - indLoc cftpCexZ2)]
  have hnorm02 : ‖indLoc cftpCexZ0 - indLoc cftpCexZ2‖ = 7 / 5 := by
    have hsq : ‖indLoc cftpCexZ0 - indLoc cftpCexZ2‖ ^ 2 = (7 / 5 : ℝ) ^ 2 := by
      rw [plane_norm_sq]
      simp only [cftpCexZ0, cftpCexZ2, indLoc_mk, plane_sub_apply, plane_zero_apply,
        plane_mk_apply_zero, plane_mk_apply_one]
      norm_num
    nlinarith [norm_nonneg (indLoc cftpCexZ0 - indLoc cftpCexZ2)]
  refine ⟨h12, ?_, hnorm01, hnorm12, hnorm02⟩
  simp [hz0_1, hz0_2]

private theorem cftpCex_adm1 :
    IsAdmissibleConfig
      {x : Plane | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2} {cftpCexZ1} := by
  rw [isAdmissibleConfig_iff]
  intro z hz
  rw [mem_singleton.mp hz, indLoc_mk]
  have hx0 : cftpCexZ1.1 0 = 4 / 5 := rfl
  have hx1 : cftpCexZ1.1 1 = 0 := rfl
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, hx0, hx1]
  norm_num

private theorem cftpCex_adm2 :
    IsAdmissibleConfig
      {x : Plane | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
      {cftpCexZ1, cftpCexZ2} := by
  rw [isAdmissibleConfig_iff]
  intro z hz
  rcases mem_insert.mp hz with rfl | hz2
  · exact (isAdmissibleConfig_iff _ _).mp cftpCex_adm1 _ (mem_singleton_self _)
  · rw [mem_singleton.mp hz2, indLoc_mk]
    have hx0 : cftpCexZ2.1 0 = 7 / 5 := rfl
    have hx1 : cftpCexZ2.1 1 = 0 := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, hx0, hx1]
    norm_num

private theorem cftpCex_unmarked_eval :
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ω : Finset (Individual 1) := {cftpCexZ1}
    let η : Finset (Individual 1) := {cftpCexZ1, cftpCexZ2}
    unmarkedU φ 1 0 cftpCexZ0 ω +
      (unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (ω.erase cftpCexZ1)) -
        unmarkedU φ 1 0 cftpCexZ1 (ω.erase cftpCexZ1)) = 2 ∧
    unmarkedU φ 1 0 cftpCexZ0 η +
      (unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (η.erase cftpCexZ1)) -
        unmarkedU φ 1 0 cftpCexZ1 (η.erase cftpCexZ1)) +
      (unmarkedU φ 1 0 cftpCexZ2 (insert cftpCexZ0 (η.erase cftpCexZ2)) -
        unmarkedU φ 1 0 cftpCexZ2 (η.erase cftpCexZ2)) = 1 := by
  classical
  intro φ ω η
  obtain ⟨h12, hz0_not, h01, h12_n, h02⟩ := cftpCex_geometry
  have h10 : ‖indLoc cftpCexZ1 - indLoc cftpCexZ0‖ = 4 / 5 := by
    rw [norm_sub_rev]; exact h01
  have h21 : ‖indLoc cftpCexZ2 - indLoc cftpCexZ1‖ = 3 / 5 := by
    rw [norm_sub_rev]; exact h12_n
  have h20 : ‖indLoc cftpCexZ2 - indLoc cftpCexZ0‖ = 7 / 5 := by
    rw [norm_sub_rev]; exact h02
  have hω_er : ω.erase cftpCexZ1 = ∅ := by simp [ω]
  have hη_er1 : η.erase cftpCexZ1 = {cftpCexZ2} := by
    ext x
    simp only [η, mem_erase, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_left hx, fun hx ↦ ⟨hx ▸ h12.symm, Or.inr hx⟩⟩
  have hη_er2 : η.erase cftpCexZ2 = {cftpCexZ1} := by
    ext x
    simp only [η, mem_erase, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_right hx, fun hx ↦ ⟨hx ▸ h12, Or.inl hx⟩⟩
  have hu_step : ∀ (z : Individual 1) (S : Finset (Individual 1)),
      unmarkedU φ 1 0 z S =
        ((min 1 (S.filter (fun w ↦ ‖indLoc z - indLoc w‖ ≤ 1)).card : ℕ) : ℝ) := by
    intro z S
    have hcongr : φ = (fun _ _ ↦ stepPotential 1) := rfl
    rw [hcongr]
    simpa [Subsingleton.elim (indSpecies z) 0] using
      unmarkedU_stepPotential_eq_min (fun _ _ ↦ (1 : ℝ)) 1 0 z S
  have u_z0_ω : unmarkedU φ 1 0 cftpCexZ0 ω = 1 := by
    rw [hu_step]
    have hfilt : (ω.filter (fun w ↦ ‖indLoc cftpCexZ0 - indLoc w‖ ≤ 1)) = {cftpCexZ1} := by
      ext w
      simp only [ω, mem_filter, mem_singleton]
      exact ⟨And.left, fun hw ↦ ⟨hw, by rw [hw, h01]; norm_num⟩⟩
    rw [hfilt, card_singleton]
    norm_num
  have u_z1_er : unmarkedU φ 1 0 cftpCexZ1 (ω.erase cftpCexZ1) = 0 := by
    rw [hω_er, unmarkedU_empty]
  have u_z1_ins : unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (ω.erase cftpCexZ1)) = 1 := by
    rw [hω_er, insert_empty_eq, hu_step]
    have hfilt :
        (({cftpCexZ0} : Finset (Individual 1)).filter
          (fun w ↦ ‖indLoc cftpCexZ1 - indLoc w‖ ≤ 1)) = {cftpCexZ0} := by
      ext w
      simp only [mem_filter, mem_singleton]
      exact ⟨And.left, fun hw ↦ ⟨hw, by rw [hw, h10]; norm_num⟩⟩
    rw [hfilt, card_singleton]
    norm_num
  have u_z0_η : unmarkedU φ 1 0 cftpCexZ0 η = 1 := by
    rw [hu_step]
    have hfilt : (η.filter (fun w ↦ ‖indLoc cftpCexZ0 - indLoc w‖ ≤ 1)) = {cftpCexZ1} := by
      ext w
      simp only [η, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hw⟩
        · rfl
        · exfalso; rw [h02] at hw; norm_num at hw
      · rintro rfl
        exact ⟨Or.inl rfl, by rw [h01]; norm_num⟩
    rw [hfilt, card_singleton]
    norm_num
  have u_z1_η_er : unmarkedU φ 1 0 cftpCexZ1 (η.erase cftpCexZ1) = 1 := by
    rw [hη_er1, hu_step]
    have hfilt :
        (({cftpCexZ2} : Finset (Individual 1)).filter
          (fun w ↦ ‖indLoc cftpCexZ1 - indLoc w‖ ≤ 1)) = {cftpCexZ2} := by
      ext w
      simp only [mem_filter, mem_singleton]
      exact ⟨And.left, fun hw ↦ ⟨hw, by rw [hw, h12_n]; norm_num⟩⟩
    rw [hfilt, card_singleton]
    norm_num
  have u_z1_η_ins :
      unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (η.erase cftpCexZ1)) = 1 := by
    rw [hη_er1, hu_step]
    have hfilt :
        (({cftpCexZ0, cftpCexZ2} : Finset (Individual 1)).filter
          (fun w ↦ ‖indLoc cftpCexZ1 - indLoc w‖ ≤ 1)) = {cftpCexZ0, cftpCexZ2} := by
      ext w
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rw [h10]; norm_num⟩
        · exact ⟨Or.inr rfl, by rw [h12_n]; norm_num⟩
    have hz0_2 : cftpCexZ0 ≠ cftpCexZ2 := fun h ↦
      hz0_not (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hcard : ({cftpCexZ0, cftpCexZ2} : Finset (Individual 1)).card = 2 := by
      rw [card_pair hz0_2]
    rw [hfilt, hcard]
    norm_num
  have u_z2_η_er : unmarkedU φ 1 0 cftpCexZ2 (η.erase cftpCexZ2) = 1 := by
    rw [hη_er2, hu_step]
    have hfilt :
        (({cftpCexZ1} : Finset (Individual 1)).filter
          (fun w ↦ ‖indLoc cftpCexZ2 - indLoc w‖ ≤ 1)) = {cftpCexZ1} := by
      ext w
      simp only [mem_filter, mem_singleton]
      exact ⟨And.left, fun hw ↦ ⟨hw, by rw [hw, h21]; norm_num⟩⟩
    rw [hfilt, card_singleton]
    norm_num
  have u_z2_η_ins :
      unmarkedU φ 1 0 cftpCexZ2 (insert cftpCexZ0 (η.erase cftpCexZ2)) = 1 := by
    rw [hη_er2, hu_step]
    have hfilt :
        (({cftpCexZ0, cftpCexZ1} : Finset (Individual 1)).filter
          (fun w ↦ ‖indLoc cftpCexZ2 - indLoc w‖ ≤ 1)) = {cftpCexZ1} := by
      ext w
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hw⟩
        · exfalso; rw [h20] at hw; norm_num at hw
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, by rw [h21]; norm_num⟩
    rw [hfilt, card_singleton]
    norm_num
  rw [u_z0_ω, u_z1_er, u_z1_ins, u_z0_η, u_z1_η_er, u_z1_η_ins, u_z2_η_er, u_z2_η_ins]
  norm_num

private theorem cftpCex_standing (a b : ℝ) (hb : 0 ≤ b) :
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ a
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-b) b ∧ x 1 ∈ Set.Icc (-b) b}
    let z₀ : Individual 1 := (0, 0, 0)
    IsSymmetricMatrix α ∧ IsSymmetricMatrix γ ∧ NonPositiveMediumInteractions γ ∧
    HasBoundedCovariates W X ∧ (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
    (∀ i₁ i₂, IsMediumRangePotential 2 3 (ψ i₁ i₂)) ∧ indLoc z₀ ∈ W := by
  refine ⟨(isSymmetricMatrix_iff _).mpr (fun _ _ ↦ rfl),
    (isSymmetricMatrix_iff _).mpr (fun _ _ ↦ rfl),
    (nonPositiveMediumInteractions_iff _).mpr (fun _ _ ↦ le_rfl),
    (hasBoundedCovariates_iff _ _).mpr (fun k ↦ Fin.elim0 k),
    fun _ _ ↦ isShortRangePotential_stepPotential zero_le_one,
    fun _ _ ↦ isMediumRangePotential_geyerPotential 2 3, ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, indLoc_mk]
  exact ⟨⟨neg_nonpos.mpr hb, hb⟩, ⟨neg_nonpos.mpr hb, hb⟩⟩

/-- Counterexample refuting monotonicity of $\pi_{\mathrm{increasing}}(z_0, \cdot)$ under finite
saturation $N = 1$ (`supplementary_material.tex` §3, line 219): there exist admissible
configurations $\omega \subsetneq \eta$ in $W = [-2, 2]^2$ with $z_0 \notin \eta$ and
$\pi_{\mathrm{increasing}}(z_0, \eta) = e^1 < e^2 = \pi_{\mathrm{increasing}}(z_0, \omega)$. -/
theorem exists_not_mono_piIncreasing_saturated :
    let β₀ : Fin 1 → ℝ := fun _ ↦ 0
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let β : Fin 1 → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let z₀ : Individual 1 := (0, 0, 0)
    IsSymmetricMatrix α ∧ IsSymmetricMatrix γ ∧ NonPositiveMediumInteractions γ ∧
    HasBoundedCovariates W X ∧ (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
    (∀ i₁ i₂, IsMediumRangePotential 2 3 (ψ i₁ i₂)) ∧ indLoc z₀ ∈ W ∧
    ∃ ω η : Finset (Individual 1),
      IsAdmissibleConfig W ω ∧
      IsAdmissibleConfig W η ∧
      ω ⊆ η ∧
      z₀ ∉ η ∧
      piIncreasing β₀ X β (unmarkedU φ 1) α z₀ η <
        piIncreasing β₀ X β (unmarkedU φ 1) α z₀ ω := by
  classical
  intro β₀ X β φ ψ α γ W z₀
  rcases cftpCex_standing 1 2 (by norm_num) with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hz₀_eq : z₀ = cftpCexZ0 := rfl
  rw [hz₀_eq]
  obtain ⟨h12, hz0_not, _⟩ := cftpCex_geometry
  obtain ⟨hω_val, hη_val⟩ := cftpCex_unmarked_eval
  let ω : Finset (Individual 1) := {cftpCexZ1}
  let η : Finset (Individual 1) := {cftpCexZ1, cftpCexZ2}
  have hsub : ω ⊆ η := by intro x hx; rw [mem_singleton.mp hx]; exact mem_insert_self _ _
  refine ⟨ω, η, cftpCex_adm1, cftpCex_adm2, hsub, hz0_not, ?_⟩
  have hsp : ∀ (s : Finset (Individual 1)), speciesSubconfig s 0 = s := by
    intro s; rw [speciesSubconfig_def, filter_eq_self]; intro z _; exact Subsingleton.elim _ _
  have hz00 : indSpecies cftpCexZ0 = 0 := Subsingleton.elim _ _
  have hsp_er : ∀ s : Finset (Individual 1),
      speciesSubconfig (insert cftpCexZ0 s) 0 = insert cftpCexZ0 (speciesSubconfig s 0) :=
    fun s ↦ speciesSubconfig_insert_of_eq s cftpCexZ0 hz00
  have hpi_ω : piIncreasing β₀ X β (unmarkedU φ 1) α cftpCexZ0 ω = Real.exp 2 := by
    rw [piIncreasing_def]
    simp only [β₀, α, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, zero_add]
    rw [hz00, hsp, max_eq_left zero_le_one, one_mul, sum_singleton]
    simp_rw [hsp_er, hsp]
    rw [hω_val]
  have hpi_η : piIncreasing β₀ X β (unmarkedU φ 1) α cftpCexZ0 η = Real.exp 1 := by
    rw [piIncreasing_def]
    simp only [β₀, α, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, zero_add]
    rw [hz00, hsp, max_eq_left zero_le_one, one_mul, sum_pair h12]
    simp_rw [hsp_er, hsp]
    have hη_eq : unmarkedU φ 1 0 cftpCexZ0 η +
        ((unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (η.erase cftpCexZ1)) -
          unmarkedU φ 1 0 cftpCexZ1 (η.erase cftpCexZ1)) +
        (unmarkedU φ 1 0 cftpCexZ2 (insert cftpCexZ0 (η.erase cftpCexZ2)) -
          unmarkedU φ 1 0 cftpCexZ2 (η.erase cftpCexZ2))) = 1 := by
      linarith [hη_val]
    rw [hη_eq]
  rw [hpi_η, hpi_ω]
  exact Real.exp_lt_exp.mpr one_lt_two

/-- Counterexample refuting antitonicity of $\pi_{\mathrm{decreasing}}(z_0, \cdot)$ under finite
saturation $N = 1$ (`supplementary_material.tex` §3, line 219): with $\alpha = -1$ and $\gamma = 0$
on the same configurations $\omega \subsetneq \eta$, $\pi_{\mathrm{decreasing}}(z_0, \omega) =
e^{-2} < e^{-1} = \pi_{\mathrm{decreasing}}(z_0, \eta)$. -/
theorem exists_not_antitone_piDecreasing_saturated :
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -1
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let z₀ : Individual 1 := (0, 0, 0)
    IsSymmetricMatrix α ∧ IsSymmetricMatrix γ ∧ NonPositiveMediumInteractions γ ∧
    HasBoundedCovariates W X ∧ (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
    (∀ i₁ i₂, IsMediumRangePotential 2 3 (ψ i₁ i₂)) ∧ indLoc z₀ ∈ W ∧
    ∃ ω η : Finset (Individual 1),
      IsAdmissibleConfig W ω ∧
      IsAdmissibleConfig W η ∧
      ω ⊆ η ∧
      z₀ ∉ η ∧
      piDecreasing (unmarkedU φ 1) (unmarkedV ψ 1) α γ z₀ ω <
        piDecreasing (unmarkedU φ 1) (unmarkedV ψ 1) α γ z₀ η := by
  classical
  intro X φ ψ α γ W z₀
  rcases cftpCex_standing (-1) 2 (by norm_num) with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hz₀_eq : z₀ = cftpCexZ0 := rfl
  rw [hz₀_eq]
  obtain ⟨h12, hz0_not, _⟩ := cftpCex_geometry
  obtain ⟨hω_val, hη_val⟩ := cftpCex_unmarked_eval
  let ω : Finset (Individual 1) := {cftpCexZ1}
  let η : Finset (Individual 1) := {cftpCexZ1, cftpCexZ2}
  have hsub : ω ⊆ η := by intro x hx; rw [mem_singleton.mp hx]; exact mem_insert_self _ _
  refine ⟨ω, η, cftpCex_adm1, cftpCex_adm2, hsub, hz0_not, ?_⟩
  have hsp : ∀ (s : Finset (Individual 1)), speciesSubconfig s 0 = s := by
    intro s; rw [speciesSubconfig_def, filter_eq_self]; intro z _; exact Subsingleton.elim _ _
  have hz00 : indSpecies cftpCexZ0 = 0 := Subsingleton.elim _ _
  have hsp_er : ∀ s : Finset (Individual 1),
      speciesSubconfig (insert cftpCexZ0 s) 0 = insert cftpCexZ0 (speciesSubconfig s 0) :=
    fun s ↦ speciesSubconfig_insert_of_eq s cftpCexZ0 hz00
  have hG0 : ∀ s : Finset (Individual 1), cftpTermG (unmarkedV ψ 1) γ cftpCexZ0 s = 0 := by
    intro s; rw [cftpTermG_def]; simp [γ]
  have hdec_ω :
      piDecreasing (unmarkedU φ 1) (unmarkedV ψ 1) α γ cftpCexZ0 ω = Real.exp (-2) := by
    rw [piDecreasing_def, hG0, add_zero, cftpTermA_def]
    simp only [α, Fin.sum_univ_one]
    rw [hz00, hsp, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0), sum_singleton]
    simp_rw [hsp_er, hsp]
    have hω_eq : unmarkedU φ 1 0 cftpCexZ0 ω +
        (unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (ω.erase cftpCexZ1)) -
          unmarkedU φ 1 0 cftpCexZ1 (ω.erase cftpCexZ1)) = 2 := hω_val
    rw [hω_eq]
    norm_num
  have hdec_η :
      piDecreasing (unmarkedU φ 1) (unmarkedV ψ 1) α γ cftpCexZ0 η = Real.exp (-1) := by
    rw [piDecreasing_def, hG0, add_zero, cftpTermA_def]
    simp only [α, Fin.sum_univ_one]
    rw [hz00, hsp, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0), sum_pair h12]
    simp_rw [hsp_er, hsp]
    have hη_eq : unmarkedU φ 1 0 cftpCexZ0 η +
        ((unmarkedU φ 1 0 cftpCexZ1 (insert cftpCexZ0 (η.erase cftpCexZ1)) -
          unmarkedU φ 1 0 cftpCexZ1 (η.erase cftpCexZ1)) +
        (unmarkedU φ 1 0 cftpCexZ2 (insert cftpCexZ0 (η.erase cftpCexZ2)) -
          unmarkedU φ 1 0 cftpCexZ2 (η.erase cftpCexZ2))) = 1 := by
      linarith [hη_val]
    rw [hη_eq, mul_one]
  rw [hdec_ω, hdec_η]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- Disproof of the literal line-222 bounding rate labels in `supplementary_material.tex` §3:
whenever $l \subsetneq u$ strictly increases $\pi_{\mathrm{increasing}}(z_0, \cdot)$ (here $p = 1$,
$N = \infty$, $\alpha = 1$, $\gamma = 0$, $\varphi = \mathbf{1}_{[0, 1]}$, $l = \emptyset$,
$u = \{z_1\}$ in $W = [-1, 1]^2$), the paper's expression labeled $\alpha_{\max}(z_0, l, u)$ is
strictly smaller than $\alpha_{\min}(z_0, l, u)$ ($1 < e^2$). -/
theorem exists_cftpAlphaMax_lt_cftpAlphaMin :
    let β₀ : Fin 1 → ℝ := fun _ ↦ 0
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let β : Fin 1 → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    let z₀ : Individual 1 := (0, 0, 0)
    IsSymmetricMatrix α ∧ IsSymmetricMatrix γ ∧ NonPositiveMediumInteractions γ ∧
    HasBoundedCovariates W X ∧ (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
    (∀ i₁ i₂, IsMediumRangePotential 2 3 (ψ i₁ i₂)) ∧ indLoc z₀ ∈ W ∧
    ∃ ωl ωu : Finset (Individual 1),
      IsAdmissibleConfig W ωl ∧
      IsAdmissibleConfig W ωu ∧
      ωl ⊆ ωu ∧
      z₀ ∉ ωu ∧
      cftpAlphaMax β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ωl ωu <
        cftpAlphaMin β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ z₀ ωl ωu := by
  classical
  intro β₀ X β φ ψ α γ W z₀
  rcases cftpCex_standing 1 1 (by norm_num) with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hz₀_eq : z₀ = cftpCexZ0 := rfl
  rw [hz₀_eq]
  obtain ⟨_, hz0_not, h01, _, _⟩ := cftpCex_geometry
  have hz0_n1 : cftpCexZ0 ∉ ({cftpCexZ1} : Finset (Individual 1)) := by
    intro h
    rw [mem_singleton] at h
    exact hz0_not (mem_insert.mpr (Or.inl h))
  have hadm1 : IsAdmissibleConfig W {cftpCexZ1} := by
    rw [isAdmissibleConfig_iff]
    intro z hz
    rw [mem_singleton.mp hz, indLoc_mk]
    have hx0 : cftpCexZ1.1 0 = 4 / 5 := rfl
    have hx1 : cftpCexZ1.1 1 = 0 := rfl
    simp only [W, Set.mem_ofPred_eq, Set.mem_Icc, hx0, hx1]
    norm_num
  refine ⟨∅, {cftpCexZ1}, isAdmissibleConfig_empty W, hadm1, empty_subset _, hz0_n1, ?_⟩
  have hdec_empty : ∀ s : Finset (Individual 1),
      piDecreasing (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ cftpCexZ0 s = 1 := by
    intro s
    rw [piDecreasing_def, cftpTermA_def, cftpTermG_def]
    simp [α, γ]
  have hinc_empty : piIncreasing β₀ X β (unmarkedU φ ⊤) α cftpCexZ0 ∅ = 1 := by
    rw [piIncreasing_def]
    simp [β₀]
  have hinc_single :
      piIncreasing β₀ X β (unmarkedU φ ⊤) α cftpCexZ0 {cftpCexZ1} = Real.exp 2 := by
    have hz00 : indSpecies cftpCexZ0 = 0 := Subsingleton.elim _ _
    have hsp1 : speciesSubconfig ({cftpCexZ1} : Finset (Individual 1)) 0 = {cftpCexZ1} := by
      rw [speciesSubconfig_def, filter_eq_self]
      intro w _; exact Subsingleton.elim _ _
    have hsp0 : speciesSubconfig ({cftpCexZ0} : Finset (Individual 1)) 0 = {cftpCexZ0} := by
      rw [speciesSubconfig_def, filter_eq_self]
      intro w _; exact Subsingleton.elim _ _
    rw [piIncreasing_def]
    simp only [β₀, α, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, zero_add]
    rw [hz00, hsp1, max_eq_left zero_le_one, one_mul, sum_singleton]
    have her : ({cftpCexZ1} : Finset (Individual 1)).erase cftpCexZ1 = ∅ := by simp
    have hins : speciesSubconfig (insert cftpCexZ0 ∅) 0 = {cftpCexZ0} := by simpa using hsp0
    rw [her, speciesSubconfig_empty, unmarkedU_empty, sub_zero, hins]
    have hu0 : unmarkedU φ ⊤ 0 cftpCexZ0 {cftpCexZ1} = 1 := by
      rw [unmarkedU_top_eq_sum]
      · rw [sum_singleton]
        dsimp [φ]
        rw [h01]
        exact stepPotential_of_mem (by norm_num)
      · intro w _
        dsimp [φ]
        rw [stepPotential_def]
        split_ifs <;> norm_num
    have hu1 : unmarkedU φ ⊤ 0 cftpCexZ1 {cftpCexZ0} = 1 := by
      rw [unmarkedU_top_eq_sum]
      · have h10 : ‖indLoc cftpCexZ1 - indLoc cftpCexZ0‖ = 4 / 5 := by
          rw [norm_sub_rev]; exact h01
        rw [sum_singleton]
        dsimp [φ]
        rw [h10]
        exact stepPotential_of_mem (by norm_num)
      · intro w _
        dsimp [φ]
        rw [stepPotential_def]
        split_ifs <;> norm_num
    rw [hu0, hu1]
    norm_num
  rw [cftpAlphaMax_def, cftpAlphaMin_def, hinc_empty, hinc_single, hdec_empty, hdec_empty,
    mul_one, mul_one, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by norm_num)

end Papers.arxiv_2205_03967
