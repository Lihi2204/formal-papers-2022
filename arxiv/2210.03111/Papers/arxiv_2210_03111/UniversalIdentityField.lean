module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.G2RootSystem
public import Papers.arxiv_2210_03111.DeformedBC

/-!
# Universal Identity Vector Field Across Root Systems and Projections (Theorem 8.5)

This module completes **Theorem 8.5** (`\label{universal e}`, `main.tex:2633-2699`) of Maali
Alkadhem and Misha Feigin, *Commutativity equations and their trigonometric solutions*
(`arXiv:2210.03111v1`), under standard Lean axioms, covering:

- **Cases (1) and (2)** (`isIdentityFieldAt_universal_f4_and_projections_case1`,
  `isIdentityFieldAt_universal_f4_and_projections_case2`,
  `f4Proj2D_universalDenominator_nonvacuous`):
  $F_4^+$ and all six of its projections for $r = -2q \neq 0$ and $r = -4q \neq 0$.
- **Cases (3) and (4)**: re-exported from `Papers.«arxiv-2210.03111».G2RootSystem`
  (`isIdentityFieldAt_universal_g2Pos_case3`, `isIdentityFieldAt_universal_g2Pos_case4`).
- **Case (5)** (`universalDenominator_deformedBC_eq_zero_of_r_eq_zero`,
  `bcCase5Boundary_exists_identity`, `isIdentityFieldAt_universal_deformedBC_case5`):
  boundary vanishing $H \equiv 0$ at $r = 0$ and Theorem 8.5 Case (5) for
  $BC_n(q, r, s; \underline{m})$ with $r \neq 0$.
- **Case (6)** (`universalDenominator_bc1Pos_eq_zero_of_r_eq_zero`,
  `bc1Boundary_exists_identity`, `isIdentityFieldAt_universal_bc1Pos_case6`):
  boundary vanishing $H \equiv 0$ at $r = 0$ and Theorem 8.5 Case (6) for $BC_1^+$ with
  $r \neq 0$ and $r + 8s \neq 0$.
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Cases (1) and (2): $F_4^+$ and All Six Projections (`main.tex:2645-2656`) -/

section F4AllProjections

/-- Auxiliary weights $\bar{c}_\alpha$ on the six projected configurations of $F_4^+$:
in Case (1) (`qBar = q, rBar = -2q`), $\bar{c} = \tilde{c}$; in Case (2) (`qBar = 0, rBar = -4q`),
$\bar{c} = \tilde{c}|_{q=0}$. -/
private lemma simple_subset_A11 :
    ∀ β ∈ ({f4Simple3} : Finset (Fin 4 → ℂ)), ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := by
  intro β hβ; rw [Finset.mem_singleton.mp hβ]; exact ⟨(0, 0, 0, 2), by decide, rfl⟩

private lemma simple_subset_A12 :
    ∀ β ∈ ({f4Simple2} : Finset (Fin 4 → ℂ)), ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := by
  intro β hβ; rw [Finset.mem_singleton.mp hβ]; exact ⟨(0, 0, 2, -2), by decide, rfl⟩

private lemma simple_subset_A21 :
    ∀ β ∈ ({f4Simple1, f4Simple2} : Finset (Fin 4 → ℂ)),
      ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | h2
  · exact ⟨(0, 2, -2, 0), by decide, rfl⟩
  · rw [Finset.mem_singleton.mp h2]; exact ⟨(0, 0, 2, -2), by decide, rfl⟩

private lemma simple_subset_A1Sq :
    ∀ β ∈ ({f4Simple1, f4Simple3} : Finset (Fin 4 → ℂ)),
      ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | h3
  · exact ⟨(0, 2, -2, 0), by decide, rfl⟩
  · rw [Finset.mem_singleton.mp h3]; exact ⟨(0, 0, 0, 2), by decide, rfl⟩

private lemma simple_subset_A22 :
    ∀ β ∈ ({f4Simple3, f4Simple4} : Finset (Fin 4 → ℂ)),
      ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | h4
  · exact ⟨(0, 0, 0, 2), by decide, rfl⟩
  · rw [Finset.mem_singleton.mp h4]; exact ⟨(1, -1, -1, -1), by decide, rfl⟩

private lemma simple_subset_B2 :
    ∀ β ∈ ({f4Simple2, f4Simple3} : Finset (Fin 4 → ℂ)),
      ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | h3
  · exact ⟨(0, 0, 2, -2), by decide, rfl⟩
  · rw [Finset.mem_singleton.mp h3]; exact ⟨(0, 0, 0, 2), by decide, rfl⟩

/-- **Theorem 8.5, Case (1)** (`\label{universal e}`, `main.tex:2645-2651`): for $r = -2q \neq 0$,
$c_0 = -1/(4q)$, $H_0 = 0$, and $\bar{c}_\alpha = c_\alpha$, `universalIdentityField` is the
identity vector field ($e(F_{ij}) = \delta_{ij}$) and induces `SatisfiesMetricWDVVAt ... 1` for
$F_4^+$ and all six of its projections $(F_4, A_1)_1$, $(F_4, A_1)_2$, $(F_4, A_2)_1$,
$(F_4, A_2)_2$, $(F_4, B_2)$, and $(F_4, A_1^2)$. -/
theorem isIdentityFieldAt_universal_f4_and_projections_case1 {q r : ℂ}
    (hr : r = -2 * q) (hq : q ≠ 0) :
    let c₀ : ℂ := -1 / (4 * q)
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator 0 (f4Multiplicity q r) f4PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
          (universalIdentityField c₀ 0 (f4Multiplicity q r) f4PosConfig) x ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r)) 1 x) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA11Config,
      universalDenominator 0 (f4ProjA11Mult q r) f4ProjA11Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r))
          (universalIdentityField c₀ 0 (f4ProjA11Mult q r) f4ProjA11Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA12Config,
      universalDenominator 0 (f4ProjA12Mult q r) f4ProjA12Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r))
          (universalIdentityField c₀ 0 (f4ProjA12Mult q r) f4ProjA12Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA21Config,
      universalDenominator 0 (f4ProjA21Mult q r) f4ProjA21Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA21Config (f4ProjA21Mult q r))
          (universalIdentityField c₀ 0 (f4ProjA21Mult q r) f4ProjA21Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA21Config (f4ProjA21Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA22Config,
      universalDenominator 0 (f4ProjA22Mult q r) f4ProjA22Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA22Config (f4ProjA22Mult q r))
          (universalIdentityField c₀ 0 (f4ProjA22Mult q r) f4ProjA22Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA22Config (f4ProjA22Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjB2Config,
      universalDenominator 0 (f4ProjB2Mult q r) f4ProjB2Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjB2Config (f4ProjB2Mult q r))
          (universalIdentityField c₀ 0 (f4ProjB2Mult q r) f4ProjB2Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjB2Config (f4ProjB2Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA1SqConfig,
      universalDenominator 0 (f4ProjA1SqMult q r) f4ProjA1SqConfig ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA1SqConfig (f4ProjA1SqMult q r))
          (universalIdentityField c₀ 0 (f4ProjA1SqMult q r) f4ProjA1SqConfig) ξ ∧
        SatisfiesMetricWDVVAt
          (coordTrigPrepotential f4ProjA1SqConfig (f4ProjA1SqMult q r)) 1 ξ) := by
  subst hr
  intro c₀
  have hqr : -2 * q = -2 * q ∨ -2 * q = -4 * q := Or.inl rfl
  have hid_F4 : ∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator 0 (f4Multiplicity q (-2 * q)) f4PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q (-2 * q)))
          (universalIdentityField c₀ 0 (f4Multiplicity q (-2 * q)) f4PosConfig) x := by
    have hP := hid_F4_of_f4UniversalParams hqr hq
    simpa [f4UniversalParams_def, c₀] using hP
  have hcomm_proj := satisfiesCommutativityOn_f4Projections hqr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hH
    have hid := hid_F4 x hx hH
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp (satisfiesCommutativityOn_f4Pos hqr) x hx
    exact ⟨hid, (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).1⟩
  · intro ξ hξ hH
    have hsub : f4SubA11 = f4GenSubsystem {f4Simple3} := by dsimp [f4SubA11_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A11
      f4FrameA11_orthonormal_and_span.1 (hsub ▸ f4FrameA11_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA11Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA11Config_def, f4ProjA11Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q (-2 * q)))
        (universalIdentityField c₀ 0 (f4ProjA11Mult q (-2 * q)) f4ProjA11Config) ξ := by
      dsimp only [f4ProjA11Config_def, f4ProjA11Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA12 = f4GenSubsystem {f4Simple2} := by dsimp [f4SubA12_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A12
      f4FrameA12_orthonormal_and_span.1 (hsub ▸ f4FrameA12_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA12Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA12Config_def, f4ProjA12Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q (-2 * q)))
        (universalIdentityField c₀ 0 (f4ProjA12Mult q (-2 * q)) f4ProjA12Config) ξ := by
      dsimp only [f4ProjA12Config_def, f4ProjA12Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA21 = f4GenSubsystem {f4Simple1, f4Simple2} := by dsimp [f4SubA21_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A21
      f4FrameA21_orthonormal_and_span.1 (hsub ▸ f4FrameA21_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA21Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA21Config_def, f4ProjA21Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA21Config (f4ProjA21Mult q (-2 * q)))
        (universalIdentityField c₀ 0 (f4ProjA21Mult q (-2 * q)) f4ProjA21Config) ξ := by
      dsimp only [f4ProjA21Config_def, f4ProjA21Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA22 = f4GenSubsystem {f4Simple3, f4Simple4} := by dsimp [f4SubA22_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A22
      f4FrameA22_orthonormal_and_span.1 (hsub ▸ f4FrameA22_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA22Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA22Config_def, f4ProjA22Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA22Config (f4ProjA22Mult q (-2 * q)))
        (universalIdentityField c₀ 0 (f4ProjA22Mult q (-2 * q)) f4ProjA22Config) ξ := by
      dsimp only [f4ProjA22Config_def, f4ProjA22Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.2.2.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubB2 = f4GenSubsystem {f4Simple2, f4Simple3} := by dsimp [f4SubB2_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_B2
      f4FrameB2_orthonormal_and_span.1 (hsub ▸ f4FrameB2_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjB2Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjB2Config_def, f4ProjB2Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjB2Config (f4ProjB2Mult q (-2 * q)))
        (universalIdentityField c₀ 0 (f4ProjB2Mult q (-2 * q)) f4ProjB2Config) ξ := by
      dsimp only [f4ProjB2Config_def, f4ProjB2Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.2.2.2 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA1Sq = f4GenSubsystem {f4Simple1, f4Simple3} := by dsimp [f4SubA1Sq_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A1Sq
      f4FrameA1Sq_orthonormal_and_span.1 (hsub ▸ f4FrameA1Sq_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA1SqConfig_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA1SqConfig_def, f4ProjA1SqMult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt
        (coordTrigPrepotential f4ProjA1SqConfig (f4ProjA1SqMult q (-2 * q)))
        (universalIdentityField c₀ 0 (f4ProjA1SqMult q (-2 * q)) f4ProjA1SqConfig) ξ := by
      dsimp only [f4ProjA1SqConfig_def, f4ProjA1SqMult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.2.1 ξ hξ) hid').1⟩

/-- **Theorem 8.5, Case (2)** (`\label{universal e}`, `main.tex:2653-2656`): for $r = -4q \neq 0$,
$c_0 = 1/(4q)$, $H_0 = 36q$, and $\bar{c}_\alpha = c_\alpha|_{q=0}$, `universalIdentityField` is the
identity vector field ($e(F_{ij}) = \delta_{ij}$) and induces `SatisfiesMetricWDVVAt ... 1` for
$F_4^+$ and all six of its projections. -/
theorem isIdentityFieldAt_universal_f4_and_projections_case2 {q r : ℂ}
    (hr : r = -4 * q) (hq : q ≠ 0) :
    let c₀ : ℂ := 1 / (4 * q)
    let H₀ : ℂ := 36 * q
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator H₀ (f4Multiplicity 0 r) f4PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
          (universalIdentityField c₀ H₀ (f4Multiplicity 0 r) f4PosConfig) x ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r)) 1 x) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA11Config,
      universalDenominator H₀ (f4ProjA11Mult 0 r) f4ProjA11Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r))
          (universalIdentityField c₀ H₀ (f4ProjA11Mult 0 r) f4ProjA11Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA12Config,
      universalDenominator H₀ (f4ProjA12Mult 0 r) f4ProjA12Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r))
          (universalIdentityField c₀ H₀ (f4ProjA12Mult 0 r) f4ProjA12Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA21Config,
      universalDenominator H₀ (f4ProjA21Mult 0 r) f4ProjA21Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA21Config (f4ProjA21Mult q r))
          (universalIdentityField c₀ H₀ (f4ProjA21Mult 0 r) f4ProjA21Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA21Config (f4ProjA21Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA22Config,
      universalDenominator H₀ (f4ProjA22Mult 0 r) f4ProjA22Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA22Config (f4ProjA22Mult q r))
          (universalIdentityField c₀ H₀ (f4ProjA22Mult 0 r) f4ProjA22Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA22Config (f4ProjA22Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjB2Config,
      universalDenominator H₀ (f4ProjB2Mult 0 r) f4ProjB2Config ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjB2Config (f4ProjB2Mult q r))
          (universalIdentityField c₀ H₀ (f4ProjB2Mult 0 r) f4ProjB2Config) ξ ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjB2Config (f4ProjB2Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA1SqConfig,
      universalDenominator H₀ (f4ProjA1SqMult 0 r) f4ProjA1SqConfig ξ ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4ProjA1SqConfig (f4ProjA1SqMult q r))
          (universalIdentityField c₀ H₀ (f4ProjA1SqMult 0 r) f4ProjA1SqConfig) ξ ∧
        SatisfiesMetricWDVVAt
          (coordTrigPrepotential f4ProjA1SqConfig (f4ProjA1SqMult q r)) 1 ξ) := by
  subst hr
  intro c₀ H₀
  have hqr : -4 * q = -2 * q ∨ -4 * q = -4 * q := Or.inr rfl
  have hid_F4 : ∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator H₀ (f4Multiplicity 0 (-4 * q)) f4PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q (-4 * q)))
          (universalIdentityField c₀ H₀ (f4Multiplicity 0 (-4 * q)) f4PosConfig) x := by
    have hP := hid_F4_of_f4UniversalParams hqr hq
    simpa [f4UniversalParams_def, hq, c₀, H₀] using hP
  have hcomm_proj := satisfiesCommutativityOn_f4Projections hqr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hH
    have hid := hid_F4 x hx hH
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp (satisfiesCommutativityOn_f4Pos hqr) x hx
    exact ⟨hid, (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).1⟩
  · intro ξ hξ hH
    have hsub : f4SubA11 = f4GenSubsystem {f4Simple3} := by dsimp [f4SubA11_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A11
      f4FrameA11_orthonormal_and_span.1 (hsub ▸ f4FrameA11_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA11Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA11Config_def, f4ProjA11Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q (-4 * q)))
        (universalIdentityField c₀ H₀ (f4ProjA11Mult 0 (-4 * q)) f4ProjA11Config) ξ := by
      dsimp only [f4ProjA11Config_def, f4ProjA11Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA12 = f4GenSubsystem {f4Simple2} := by dsimp [f4SubA12_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A12
      f4FrameA12_orthonormal_and_span.1 (hsub ▸ f4FrameA12_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA12Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA12Config_def, f4ProjA12Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q (-4 * q)))
        (universalIdentityField c₀ H₀ (f4ProjA12Mult 0 (-4 * q)) f4ProjA12Config) ξ := by
      dsimp only [f4ProjA12Config_def, f4ProjA12Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA21 = f4GenSubsystem {f4Simple1, f4Simple2} := by dsimp [f4SubA21_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A21
      f4FrameA21_orthonormal_and_span.1 (hsub ▸ f4FrameA21_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA21Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA21Config_def, f4ProjA21Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA21Config (f4ProjA21Mult q (-4 * q)))
        (universalIdentityField c₀ H₀ (f4ProjA21Mult 0 (-4 * q)) f4ProjA21Config) ξ := by
      dsimp only [f4ProjA21Config_def, f4ProjA21Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA22 = f4GenSubsystem {f4Simple3, f4Simple4} := by dsimp [f4SubA22_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A22
      f4FrameA22_orthonormal_and_span.1 (hsub ▸ f4FrameA22_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA22Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA22Config_def, f4ProjA22Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA22Config (f4ProjA22Mult q (-4 * q)))
        (universalIdentityField c₀ H₀ (f4ProjA22Mult 0 (-4 * q)) f4ProjA22Config) ξ := by
      dsimp only [f4ProjA22Config_def, f4ProjA22Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.2.2.1 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubB2 = f4GenSubsystem {f4Simple2, f4Simple3} := by dsimp [f4SubB2_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_B2
      f4FrameB2_orthonormal_and_span.1 (hsub ▸ f4FrameB2_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjB2Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjB2Config_def, f4ProjB2Mult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjB2Config (f4ProjB2Mult q (-4 * q)))
        (universalIdentityField c₀ H₀ (f4ProjB2Mult 0 (-4 * q)) f4ProjB2Config) ξ := by
      dsimp only [f4ProjB2Config_def, f4ProjB2Mult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.2.2.2 ξ hξ) hid').1⟩
  · intro ξ hξ hH
    have hsub : f4SubA1Sq = f4GenSubsystem {f4Simple1, f4Simple3} := by dsimp [f4SubA1Sq_def]
    have hid := isIdentityFieldAt_f4GenSubsystem simple_subset_A1Sq
      f4FrameA1Sq_orthonormal_and_span.1 (hsub ▸ f4FrameA1Sq_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA1SqConfig_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA1SqConfig_def, f4ProjA1SqMult_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt
        (coordTrigPrepotential f4ProjA1SqConfig (f4ProjA1SqMult q (-4 * q)))
        (universalIdentityField c₀ H₀ (f4ProjA1SqMult 0 (-4 * q)) f4ProjA1SqConfig) ξ := by
      dsimp only [f4ProjA1SqConfig_def, f4ProjA1SqMult_def]; rwa [hsub]
    exact ⟨hid', (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField
      ((satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.2.2.1 ξ hξ) hid').1⟩

private lemma ne_zero_of_mem_f4Proj2D :
    (∀ γ ∈ f4ProjA21Config, γ ≠ 0) ∧
    (∀ γ ∈ f4ProjA22Config, γ ≠ 0) ∧
    (∀ γ ∈ f4ProjB2Config, γ ≠ 0) ∧
    (∀ γ ∈ f4ProjA1SqConfig, γ ≠ 0) := by
  classical
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have h3ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ hγ h0
    dsimp [f4ProjA21Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    apply (Finset.mem_sdiff.mp hα).2
    have hc0 := congrFun h0 0; have hc1 := congrFun h0 1
    simp only [projCoord_apply, f4FrameA21_def, stdComplexBilin_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hc0 hc1
    have hc1' : (α 1 + α 2 + α 3) * (1 / ((Real.sqrt 3 : ℝ) : ℂ)) = 0 := by linear_combination hc1
    have hc1'' : α 1 + α 2 + α 3 = 0 := (mul_eq_zero.mp hc1').resolve_right (one_div_ne_zero h3ne)
    have hα_eq : α = (α 1) • f4Simple1 + (α 1 + α 2) • f4Simple2 := by
      ext i
      fin_cases i <;> (dsimp [f4Simple1_def, f4Simple2_def, f4TupleVec_def]; push_cast)
      · linear_combination hc0
      · ring
      · ring
      · linear_combination hc1''
    dsimp [f4SubA21_def, f4GenSubsystem_def]
    refine mem_subsystemOfSubspace.mpr ⟨(Finset.mem_sdiff.mp hα).1, ?_⟩
    rw [hα_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro γ hγ h0
    dsimp [f4ProjA22Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    apply (Finset.mem_sdiff.mp hα).2
    have hc0 := congrFun h0 0; have hc1 := congrFun h0 1
    simp only [projCoord_apply, f4FrameA22_def, stdComplexBilin_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hc0 hc1
    have h0a : (α 1 - α 2) * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = 0 := by linear_combination hc0
    have hc0' : α 1 - α 2 = 0 := (mul_eq_zero.mp h0a).resolve_right (one_div_ne_zero h2ne)
    have h1a : (2 * α 0 + α 1 + α 2) * (1 / ((Real.sqrt 6 : ℝ) : ℂ)) = 0 := by
      linear_combination hc1
    have hc1' : 2 * α 0 + α 1 + α 2 = 0 :=
      (mul_eq_zero.mp h1a).resolve_right (one_div_ne_zero h6ne)
    have hα_eq : α = (2 * α 0) • f4Simple4 + (α 0 + α 3) • f4Simple3 := by
      ext i
      fin_cases i <;> (dsimp [f4Simple3_def, f4Simple4_def, f4TupleVec_def]; push_cast)
      · ring
      · linear_combination (1 / 2 : ℂ) * hc0' + (1 / 2 : ℂ) * hc1'
      · linear_combination -(1 / 2 : ℂ) * hc0' + (1 / 2 : ℂ) * hc1'
      · ring
    dsimp [f4SubA22_def, f4GenSubsystem_def]
    refine mem_subsystemOfSubspace.mpr ⟨(Finset.mem_sdiff.mp hα).1, ?_⟩
    rw [hα_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro γ hγ h0
    dsimp [f4ProjB2Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    apply (Finset.mem_sdiff.mp hα).2
    have hc0 := congrFun h0 0; have hc1 := congrFun h0 1
    simp only [projCoord_apply, f4FrameB2_def, stdComplexBilin_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hc0 hc1
    have hα_eq : α = (α 2) • f4Simple2 + (α 2 + α 3) • f4Simple3 := by
      ext i
      fin_cases i <;> (dsimp [f4Simple2_def, f4Simple3_def, f4TupleVec_def]; push_cast)
      · linear_combination hc0
      · linear_combination hc1
      · ring
      · ring
    dsimp [f4SubB2_def, f4GenSubsystem_def]
    refine mem_subsystemOfSubspace.mpr ⟨(Finset.mem_sdiff.mp hα).1, ?_⟩
    rw [hα_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro γ hγ h0
    dsimp [f4ProjA1SqConfig_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    apply (Finset.mem_sdiff.mp hα).2
    have hc0 := congrFun h0 0; have hc1 := congrFun h0 1
    simp only [projCoord_apply, f4FrameA1Sq_def, stdComplexBilin_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hc0 hc1
    have h1a : (α 1 + α 2) * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = 0 := by linear_combination hc1
    have hc1' : α 1 + α 2 = 0 := (mul_eq_zero.mp h1a).resolve_right (one_div_ne_zero h2ne)
    have hα_eq : α = (α 1) • f4Simple1 + (α 3) • f4Simple3 := by
      ext i
      fin_cases i <;> (dsimp [f4Simple1_def, f4Simple3_def, f4TupleVec_def]; push_cast)
      · linear_combination hc0
      · ring
      · linear_combination hc1'
      · ring
    dsimp [f4SubA1Sq_def, f4GenSubsystem_def]
    refine mem_subsystemOfSubspace.mpr ⟨(Finset.mem_sdiff.mp hα).1, ?_⟩
    rw [hα_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Non-vacuity of the open regular locus $\{ξ \in \mathrm{TrigAnalyticDomain} \mid H(ξ) \neq 0\}$
for all four 2-dimensional projections of $F_4^+$ in both Cases (1) and (2) (complementing
`f4IdentityAndWDVV_nonvacuous` for $F_4^+$, $(F_4, A_1)_1$, and $(F_4, A_1)_2$). -/
theorem f4Proj2D_universalDenominator_nonvacuous {q r : ℂ} (hq : q ≠ 0) :
    let P := f4UniversalParams q r
    (∃ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA21Config,
      universalDenominator P.2.1 (f4ProjA21Mult P.2.2.1 P.2.2.2) f4ProjA21Config ξ ≠ 0) ∧
    (∃ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA22Config,
      universalDenominator P.2.1 (f4ProjA22Mult P.2.2.1 P.2.2.2) f4ProjA22Config ξ ≠ 0) ∧
    (∃ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjB2Config,
      universalDenominator P.2.1 (f4ProjB2Mult P.2.2.1 P.2.2.2) f4ProjB2Config ξ ≠ 0) ∧
    (∃ ξ ∈ TrigAnalyticDomain (stdComplexBilin 2) f4ProjA1SqConfig,
      universalDenominator P.2.1 (f4ProjA1SqMult P.2.2.1 P.2.2.2) f4ProjA1SqConfig ξ ≠ 0) := by
  classical
  intro P
  let xStar : Fin 4 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0, 0, 0]
  let yStar : Fin 4 → ℂ := ![0, ((Real.pi / 2 : ℝ) : ℂ), -((Real.pi / 2 : ℝ) : ℂ), 0]
  have hsin_pi2 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; norm_num
  have hH_x :
      universalDenominator P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig xStar ≠ 0 := by
    have hs_pi4 : Complex.sin ((1 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
      rw [show (1 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_four, ← Complex.ofReal_pow,
        div_pow, Real.sq_sqrt two_pos.le]; norm_num
    have hp1 : (2 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by ring
    have hz0 : (0 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
    have es : (f4ShortPosList.map fun t ↦
        Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = 5 := by
      dsimp only [f4ShortPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        stdComplexBilin_apply, Fin.sum_univ_four]
      dsimp [f4TupleVec_def, xStar]
      simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, mul_zero, add_zero,
        hp1, hz0, Complex.sin_zero, hsin_pi2, hs_pi4]
      norm_num
    have el : (f4LongPosList.map fun t ↦
        Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = 6 := by
      dsimp only [f4LongPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        stdComplexBilin_apply, Fin.sum_univ_four]
      dsimp [f4TupleVec_def, xStar]
      simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero,
        hp1, hz0, Complex.sin_zero, hsin_pi2]
      norm_num
    dsimp [P, f4UniversalParams_def]
    by_cases h2 : r = -2 * q
    · simp only [h2, ↓reduceIte, universalDenominator_apply, zero_add, sum_f4PosConfig]
      dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append]
      have hs : (f4ShortPosList.map fun t ↦ f4Multiplicity q (-2 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = (-2 * q) * 5 := by
        rw [← es, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_short (List.mem_append_left _ ht)])
      have hl : (f4LongPosList.map fun t ↦ f4Multiplicity q (-2 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = q * 6 := by
        rw [← el, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_long (List.mem_append_left _ ht)])
      rw [hs, hl]; intro h0; apply hq; linear_combination (-1 / 4 : ℂ) * h0
    · simp only [h2, ↓reduceIte, universalDenominator_apply, sum_f4PosConfig]
      dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append]
      have hs : (f4ShortPosList.map fun t ↦ f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = (-4 * q) * 5 := by
        rw [← es, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_short (List.mem_append_left _ ht)])
      have hl : (f4LongPosList.map fun t ↦ f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = 0 := by
        have hz' : (f4LongPosList.map fun t ↦ f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
            Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2) =
            f4LongPosList.map fun _ ↦ (0 : ℂ) :=
          List.map_congr_left fun t ht ↦ by
            rw [f4Multiplicity_long (List.mem_append_left _ ht), zero_mul]
        rw [hz']; simp
      rw [hs, hl]; intro h0; apply hq; linear_combination (1 / 16 : ℂ) * h0
  have hH_y :
      universalDenominator P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig yStar ≠ 0 := by
    have hsin_pi : Complex.sin (Real.pi : ℂ) ^ 2 = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_pi]; norm_num
    have es : (f4ShortPosList.map fun t ↦
        Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2).sum = 6 := by
      dsimp only [f4ShortPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        stdComplexBilin_apply, Fin.sum_univ_four]
      dsimp [f4TupleVec_def, yStar]
      simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg]
      have hp1 : (2 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hn1 : (2 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hz0 : (1 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) +
          (1 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      have hz0' : (-1 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) +
          (-1 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      have hp2 : (1 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) +
          (-1 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hn2 : (-1 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) +
          (1 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hz1 : (0 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      have hz2 : (0 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      simp only [mul_zero, hp1, hn1, hz0, hz0', hp2, hn2, hz1, hz2, add_zero, zero_add,
        Complex.sin_neg, neg_sq, Complex.sin_zero, hsin_pi2]
      norm_num
    have el : (f4LongPosList.map fun t ↦
        Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2).sum = 8 := by
      dsimp only [f4LongPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        stdComplexBilin_apply, Fin.sum_univ_four]
      dsimp [f4TupleVec_def, yStar]
      simp only [Int.cast_ofNat, Int.cast_zero, Int.cast_neg]
      have hp1 : (2 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hn1 : (-2 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hn2 : (2 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hp2 : (-2 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by ring
      have hz1 : (0 : ℂ) / 2 * ((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      have hz2 : (0 : ℂ) / 2 * -((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      have hz3 : ((Real.pi / 2 : ℝ) : ℂ) + -((Real.pi / 2 : ℝ) : ℂ) = 0 := by ring
      have hpi : ((Real.pi / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) := by
        push_cast; ring
      simp only [mul_zero, hp1, hn1, hn2, hp2, hz1, hz2, add_zero, zero_add, hz3, hpi,
        Complex.sin_neg, neg_sq, Complex.sin_zero, hsin_pi2, hsin_pi]
      norm_num
    dsimp [P, f4UniversalParams_def]
    by_cases h2 : r = -2 * q
    · simp only [h2, ↓reduceIte, universalDenominator_apply, zero_add, sum_f4PosConfig]
      dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append]
      have hs : (f4ShortPosList.map fun t ↦ f4Multiplicity q (-2 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2).sum = (-2 * q) * 6 := by
        rw [← es, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_short (List.mem_append_left _ ht)])
      have hl : (f4LongPosList.map fun t ↦ f4Multiplicity q (-2 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2).sum = q * 8 := by
        rw [← el, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_long (List.mem_append_left _ ht)])
      rw [hs, hl]; intro h0; apply hq; linear_combination (-1 / 4 : ℂ) * h0
    · simp only [h2, ↓reduceIte, universalDenominator_apply, sum_f4PosConfig]
      dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append]
      have hs : (f4ShortPosList.map fun t ↦ f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2).sum = (-4 * q) * 6 := by
        rw [← es, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_short (List.mem_append_left _ ht)])
      have hl : (f4LongPosList.map fun t ↦ f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2).sum = 0 := by
        have hz : (f4LongPosList.map fun t ↦ f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
            Complex.sin (stdComplexBilin 4 (f4TupleVec t) yStar) ^ 2) =
            f4LongPosList.map fun _ ↦ (0 : ℂ) :=
          List.map_congr_left fun t ht ↦ by
            rw [f4Multiplicity_long (List.mem_append_left _ ht), zero_mul]
        rw [hz]; simp
      rw [hs, hl]; intro h0; apply hq; linear_combination (1 / 12 : ℂ) * h0
  have him_f4 : ∀ α ∈ f4PosConfig, ∀ i : Fin 4, (α i).im = 0 := by
    intro α hα i
    rcases mem_f4PosConfig_iff.mp hα with ⟨t, _, rfl⟩
    fin_cases i <;> simp [f4TupleVec_def]
  have h0_2d := ne_zero_of_mem_f4Proj2D
  refine ⟨?_, ?_, ?_, ?_⟩
  · let ξ₀ : Fin 2 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0]
    have hemb : embedCoord f4FrameA21 ξ₀ = xStar := by
      ext i; fin_cases i <;>
        (rw [embedCoord_apply, Fin.sum_univ_two]; dsimp [f4FrameA21_def, ξ₀, xStar]; ring)
    have hBA : f4SubA21 ⊆ f4PosConfig := fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
    have hf_in : ∀ p : Fin 2, f4FrameA21 p ∈ orthogonalSubspace f4SubA21 := fun p ↦ by
      rw [← f4FrameA21_orthonormal_and_span.2]; exact Submodule.subset_span ⟨p, rfl⟩
    refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0_2d.1
      (continuous_universalDenominator _ _ _).continuousAt
      (by
        dsimp [f4ProjA21Config_def, f4ProjA21Mult_def]
        rw [← universalDenominator_embedCoord_eq hBA hf_in, hemb]; exact hH_x)
      (fun γ hγ ↦ ?_)
    dsimp [f4ProjA21Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    rw [← stdComplexBilin_embedCoord, hemb, stdComplexBilin_apply, Fin.sum_univ_four]
    simp [xStar, him_f4 α (Finset.mem_sdiff.mp hα).1 0]
  · let ξ₀ : Fin 2 → ℂ := ![((Real.pi / Real.sqrt 2 : ℝ) : ℂ), 0]
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hemb : embedCoord f4FrameA22 ξ₀ = yStar := by
      ext i
      fin_cases i <;> (
        rw [embedCoord_apply, Fin.sum_univ_two]; dsimp [f4FrameA22_def, ξ₀, yStar]
        push_cast; field_simp [h2ne])
      · ring
      · rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; push_cast; ring
      · rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; push_cast; ring
      · ring
    have hBA : f4SubA22 ⊆ f4PosConfig := fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
    have hf_in : ∀ p : Fin 2, f4FrameA22 p ∈ orthogonalSubspace f4SubA22 := fun p ↦ by
      rw [← f4FrameA22_orthonormal_and_span.2]; exact Submodule.subset_span ⟨p, rfl⟩
    refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0_2d.2.1
      (continuous_universalDenominator _ _ _).continuousAt
      (by
        dsimp [f4ProjA22Config_def, f4ProjA22Mult_def]
        rw [← universalDenominator_embedCoord_eq hBA hf_in, hemb]; exact hH_y)
      (fun γ hγ ↦ ?_)
    dsimp [f4ProjA22Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    have hαA := (Finset.mem_sdiff.mp hα).1
    rw [← stdComplexBilin_embedCoord, hemb, stdComplexBilin_apply, Fin.sum_univ_four]
    simp [yStar, him_f4 α hαA 1, him_f4 α hαA 2]
  · let ξ₀ : Fin 2 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0]
    have hemb : embedCoord f4FrameB2 ξ₀ = xStar := by
      ext i; fin_cases i <;>
        (rw [embedCoord_apply, Fin.sum_univ_two]; dsimp [f4FrameB2_def, ξ₀, xStar]; ring)
    have hBA : f4SubB2 ⊆ f4PosConfig := fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
    have hf_in : ∀ p : Fin 2, f4FrameB2 p ∈ orthogonalSubspace f4SubB2 := fun p ↦ by
      rw [← f4FrameB2_orthonormal_and_span.2]; exact Submodule.subset_span ⟨p, rfl⟩
    refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0_2d.2.2.1
      (continuous_universalDenominator _ _ _).continuousAt
      (by
        dsimp [f4ProjB2Config_def, f4ProjB2Mult_def]
        rw [← universalDenominator_embedCoord_eq hBA hf_in, hemb]; exact hH_x)
      (fun γ hγ ↦ ?_)
    dsimp [f4ProjB2Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    rw [← stdComplexBilin_embedCoord, hemb, stdComplexBilin_apply, Fin.sum_univ_four]
    simp [xStar, him_f4 α (Finset.mem_sdiff.mp hα).1 0]
  · let ξ₀ : Fin 2 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0]
    have hemb : embedCoord f4FrameA1Sq ξ₀ = xStar := by
      ext i
      fin_cases i <;>
        (rw [embedCoord_apply, Fin.sum_univ_two]; dsimp [f4FrameA1Sq_def, ξ₀, xStar]; ring)
    have hBA : f4SubA1Sq ⊆ f4PosConfig := fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
    have hf_in : ∀ p : Fin 2, f4FrameA1Sq p ∈ orthogonalSubspace f4SubA1Sq := fun p ↦ by
      rw [← f4FrameA1Sq_orthonormal_and_span.2]; exact Submodule.subset_span ⟨p, rfl⟩
    refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0_2d.2.2.2
      (continuous_universalDenominator _ _ _).continuousAt
      (by
        dsimp [f4ProjA1SqConfig_def, f4ProjA1SqMult_def]
        rw [← universalDenominator_embedCoord_eq hBA hf_in, hemb]; exact hH_x)
      (fun γ hγ ↦ ?_)
    dsimp [f4ProjA1SqConfig_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    rw [← stdComplexBilin_embedCoord, hemb, stdComplexBilin_apply, Fin.sum_univ_four]
    simp [xStar, him_f4 α (Finset.mem_sdiff.mp hα).1 0]

end F4AllProjections

/-! ### Case (5): $BC_n(q, r, s; \underline{m})$ (`main.tex:2668-2672`) -/

section DeformedBCUniversal

/-- At the boundary $r = 0$, the denominator $H(x)$ in Theorem 8.5 Case (5) vanishes identically
for all $x \in \mathbb{C}^n$, whereas for $n = 2$, $m_1 = m_2 = 1$, $q = 1$, $s = 0$ ($r = 0$) an
identity vector field still exists at $x_0 = (\pi/8, \pi/4)$. -/
theorem universalDenominator_deformedBC_eq_zero_of_r_eq_zero {n : ℕ} (q s : ℂ)
    (m μ : Fin n → ℂ) (x : Fin n → ℂ) :
    universalDenominator ((0 : ℂ) * (2 * s - q) / q)
      (deformedBCBarMultiplicity 0 m μ) (deformedBCConfig μ) x = 0 := by
  rw [universalDenominator_apply, sum_deformedBCBarMultiplicity_mul]
  simp

/-- Explicit regular evaluation point $x_0 = (\pi/8, \pi/4) \in \mathbb{C}^2$ witnessing the
boundary $r = 0$ behavior of Theorem 8.5 Case (5). -/
def bcCase5CounterPoint : Fin 2 → ℂ := ![((Real.pi / 8 : ℝ) : ℂ), ((Real.pi / 4 : ℝ) : ℂ)]

theorem bcCase5Boundary_exists_identity :
    let m : Fin 2 → ℂ := fun _ ↦ 1
    let μ : Fin 2 → ℂ := fun _ ↦ 1
    let q : ℂ := 1
    let s : ℂ := 0
    let r : ℂ := 0
    (2 ≤ (2 : ℕ)) ∧ (q ≠ 0) ∧ (∀ i, μ i ^ 2 * m i = 1) ∧
      (r = -8 * s - 2 * q * ((∑ i : Fin 2, m i) - 2)) ∧
      bcCase5CounterPoint ∈ TrigAnalyticDomain (stdComplexBilin 2) (deformedBCConfig μ) ∧
      (∃ e : (Fin 2 → ℂ) → (Fin 2 → ℂ),
        IsIdentityFieldAt
          (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
          e bcCase5CounterPoint) := by
  classical
  intro m μ q s r
  have hx_dom :
      bcCase5CounterPoint ∈ TrigAnalyticDomain (stdComplexBilin 2) (deformedBCConfig μ) := by
    rw [mem_trigAnalyticDomain]
    intro α hα
    dsimp [deformedBCConfig_def] at hα
    have hangle : ∃ θ : ℝ,
        stdComplexBilin 2 α bcCase5CounterPoint = (θ : ℂ) ∧ Real.sin θ ≠ 0 := by
      rcases Finset.mem_union.mp hα with h123 | hm
      · rcases Finset.mem_union.mp h123 with h12 | hp
        · rcases Finset.mem_union.mp h12 with hs | hd
          · rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
            fin_cases i
            · refine ⟨Real.pi / 8, ?_, (Real.sin_pos_of_pos_of_lt_pi
                (by positivity) (by linarith [Real.pi_pos])).ne'⟩
              simp [stdComplexBilin_apply, bcShortVec_def, stdBasisVec_apply,
                bcCase5CounterPoint, μ]
            · refine ⟨Real.pi / 4, ?_, (Real.sin_pos_of_pos_of_lt_pi
                (by positivity) (by linarith [Real.pi_pos])).ne'⟩
              simp [stdComplexBilin_apply, bcShortVec_def, stdBasisVec_apply,
                bcCase5CounterPoint, μ]
          · rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
            fin_cases i
            · refine ⟨Real.pi / 4, ?_, (Real.sin_pos_of_pos_of_lt_pi
                (by positivity) (by linarith [Real.pi_pos])).ne'⟩
              rw [stdComplexBilin_apply, Fin.sum_univ_two]
              simp only [bcDoubleVec_def, stdBasisVec_apply, bcCase5CounterPoint, μ,
                Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
              push_cast; ring
            · refine ⟨Real.pi / 2, ?_, (Real.sin_pos_of_pos_of_lt_pi
                (by positivity) (by linarith [Real.pi_pos])).ne'⟩
              rw [stdComplexBilin_apply, Fin.sum_univ_two]
              simp only [bcDoubleVec_def, stdBasisVec_apply, bcCase5CounterPoint, μ,
                Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
              push_cast; ring
        · rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, hij, rfl⟩
          have hij' : i = 0 ∧ j = 1 := by
            have hlt := mem_orderedFinPairs.mp hij; fin_cases i <;> fin_cases j <;> simp_all
          rcases hij' with ⟨rfl, rfl⟩
          refine ⟨3 * Real.pi / 8, ?_, (Real.sin_pos_of_pos_of_lt_pi
            (by positivity) (by linarith [Real.pi_pos])).ne'⟩
          rw [stdComplexBilin_apply, Fin.sum_univ_two]
          simp only [bcPlusVec_def, stdBasisVec_apply, bcCase5CounterPoint, μ, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast; ring
      · rcases Finset.mem_image.mp hm with ⟨⟨i, j⟩, hij, rfl⟩
        have hij' : i = 0 ∧ j = 1 := by
          have hlt := mem_orderedFinPairs.mp hij; fin_cases i <;> fin_cases j <;> simp_all
        rcases hij' with ⟨rfl, rfl⟩
        refine ⟨-(Real.pi / 8), ?_, ?_⟩
        · rw [stdComplexBilin_apply, Fin.sum_univ_two]
          simp only [bcMinusVec_def, stdBasisVec_apply, bcCase5CounterPoint, μ, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast; ring
        · rw [Real.sin_neg, neg_ne_zero]
          exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    rcases hangle with ⟨θ, hθ, hsin⟩
    rw [hθ]
    exact one_sub_exp_neg_two_I_ofReal_mem_slitPlane_of_sin_ne_zero hsin
  refine ⟨le_rfl, one_ne_zero, fun _ ↦ by norm_num [m, μ], by norm_num [q, r, s, m], hx_dom, ?_⟩
  let αp := bcPlusVec μ 0 1
  let αm := bcMinusVec μ 0 1
  let Kp := Complex.cot (stdComplexBilin 2 αp bcCase5CounterPoint)
  let Km := Complex.cot (stdComplexBilin 2 αm bcCase5CounterPoint)
  have hKp : Kp ≠ 0 := by
    have ha : stdComplexBilin 2 αp bcCase5CounterPoint = ((3 * Real.pi / 8 : ℝ) : ℂ) := by
      rw [stdComplexBilin_apply, Fin.sum_univ_two]
      simp only [αp, μ, bcPlusVec_def, stdBasisVec_apply, bcCase5CounterPoint, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    dsimp [Kp]; rw [ha, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne')
      (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
        (by positivity) (by linarith [Real.pi_pos])).ne')
  have hKm : Km ≠ 0 := by
    have ha : stdComplexBilin 2 αm bcCase5CounterPoint = ((-(Real.pi / 8) : ℝ) : ℂ) := by
      rw [stdComplexBilin_apply, Fin.sum_univ_two]
      simp only [αm, μ, bcMinusVec_def, stdBasisVec_apply, bcCase5CounterPoint, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    dsimp [Km]; rw [ha, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg]
    exact div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne')
      (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
        (by positivity) (by linarith [Real.pi_pos])).ne'))
  let e₀ : Fin 2 → ℂ := (4 * Kp)⁻¹ • αp + (4 * Km)⁻¹ • αm
  refine ⟨fun _ ↦ e₀, ?_⟩
  rw [isIdentityFieldAt_iff]
  intro v
  rw [tangentMul_coordTrigPrepotential _ _ hx_dom]
  ext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum_eq : (∑ x ∈ deformedBCConfig μ,
      deformedBCMultiplicity q r s m μ x * stdComplexBilin 2 x e₀ *
        stdComplexBilin 2 x v * Complex.cot (stdComplexBilin 2 x bcCase5CounterPoint) * x k) =
      ∑ x ∈ deformedBCConfig μ, deformedBCMultiplicity q r s m μ x *
        (stdComplexBilin 2 x e₀ * stdComplexBilin 2 x v *
          Complex.cot (stdComplexBilin 2 x bcCase5CounterPoint) * x k) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq, sum_deformedBCConfig_mul]
  have ho : orderedFinPairs 2 = {(0, 1)} := by decide
  rw [ho]
  simp only [Finset.sum_singleton, q, r, s, m, zero_mul, sub_self, mul_zero, add_zero, zero_add,
    one_mul, Finset.sum_const_zero]
  change stdComplexBilin 2 αp e₀ * stdComplexBilin 2 αp v * Kp * αp k +
      stdComplexBilin 2 αm e₀ * stdComplexBilin 2 αm v * Km * αm k = v k
  have hpe : stdComplexBilin 2 αp e₀ = (2 * Kp)⁻¹ := by
    simp only [e₀, αp, αm, μ, bcPlusVec_def, bcMinusVec_def, stdComplexBilin_apply,
      Fin.sum_univ_two, stdBasisVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hKp]; ring
  have hme : stdComplexBilin 2 αm e₀ = (2 * Km)⁻¹ := by
    simp only [e₀, αp, αm, μ, bcPlusVec_def, bcMinusVec_def, stdComplexBilin_apply,
      Fin.sum_univ_two, stdBasisVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hKm]; ring
  rw [hpe, hme]
  fin_cases k <;> (
    simp only [αp, αm, μ, bcPlusVec_def, bcMinusVec_def, stdComplexBilin_apply, Fin.sum_univ_two,
      stdBasisVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hKp, hKm]; ring)



/-- **Theorem 8.5, Case (5) (Repaired with $r \neq 0$)** (`\label{universal e}`,
`main.tex:2668-2672`): for $n \ge 2$, $\mu_i^2 m_i = 1$, $q \neq 0$,
$r = -8s - 2q(\sum_{i=1}^n m_i - 2)$, and $r \neq 0$, `universalIdentityField` satisfies
$e(F_{ij}) = \delta_{ij}$ and induces `SatisfiesMetricWDVVAt` on the non-empty open regular locus
where $H(x) \neq 0$. -/
theorem isIdentityFieldAt_universal_deformedBC_case5 {n : ℕ} (hn : 2 ≤ n)
    {q r s : ℂ} {m μ : Fin n → ℂ} (hμm : ∀ i, μ i ^ 2 * m i = 1)
    (hq : q ≠ 0) (hr : r = -8 * s - 2 * q * ((∑ i : Fin n, m i) - 2)) (hr_ne : r ≠ 0) :
    let c₀ : ℂ := -1 / (4 * q)
    let H₀ : ℂ := r * (2 * s - q) / q
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ),
      universalDenominator H₀ (deformedBCBarMultiplicity r m μ) (deformedBCConfig μ) x ≠ 0 →
        IsIdentityFieldAt
          (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
          (universalIdentityField c₀ H₀ (deformedBCBarMultiplicity r m μ) (deformedBCConfig μ))
          x ∧
        (Matrix.of fun i j ↦
          directionalSecondPartial
            (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
            (universalIdentityField c₀ H₀ (deformedBCBarMultiplicity r m μ) (deformedBCConfig μ))
            x i j) = 1 ∧
        SatisfiesMetricWDVVAt
          (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ)) 1 x) ∧
    (∃ x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ),
      universalDenominator H₀ (deformedBCBarMultiplicity r m μ) (deformedBCConfig μ) x ≠ 0) := by
  intro c₀ H₀
  have hc₀ : c₀ ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hq)
  refine ⟨?_, ?_⟩
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    intro x hx hH
    have hid := isIdentityFieldAt_universalIdentityField_of_sum_identity
      (c := deformedBCMultiplicity q r s m μ) hx hc₀ hH fun u v ↦ by
      rw [deformedBC_universal_identity_sum hμm hq hr hx u v, universalDenominator_apply]
      congr 1; dsimp [c₀, H₀]; field_simp [hq]
    have hC3 := contDiffAt_coordTrigPrepotential _ (deformedBCMultiplicity q r s m μ) hx
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp
      (satisfiesCommutativityOn_deformedBC (q := q) (r := r) (s := s) hμm hr) x hx
    exact ⟨hid, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hC3).mpr hid,
      (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).1⟩
  · have h0 := ne_zero_of_mem_deformedBCConfig (μ := μ) fun i hz ↦ by
      have h := hμm i; rw [hz, zero_pow two_ne_zero, zero_mul] at h; exact zero_ne_one h
    by_cases hH0 : universalDenominator H₀ (deformedBCBarMultiplicity r m μ)
        (deformedBCConfig μ) 0 ≠ 0
    · exact exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0
        (continuous_universalDenominator _ _ _).continuousAt hH0 fun α _ ↦ by simp
    · rw [Classical.not_not] at hH0
      let i₀ : Fin n := ⟨0, by omega⟩
      have hμ0 : μ i₀ ≠ 0 := fun hz ↦ by
        have h := hμm i₀; rw [hz, zero_pow two_ne_zero, zero_mul] at h; exact zero_ne_one h
      have hm0 : m i₀ ≠ 0 := fun hz ↦ by
        have h := hμm i₀; rw [hz, mul_zero] at h; exact zero_ne_one h
      let x₁ : Fin n → ℂ := fun k ↦ if k = i₀ then ((Real.pi / 2 : ℝ) : ℂ) / μ i₀ else 0
      have hbil_short : ∀ i : Fin n, stdComplexBilin n (bcShortVec μ i) x₁ = μ i * x₁ i :=
        fun i ↦ by
          dsimp [bcShortVec_def]
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          congr 1
          simp [stdComplexBilin_apply, stdBasisVec_apply]
      have hH_x1 : universalDenominator H₀ (deformedBCBarMultiplicity r m μ)
          (deformedBCConfig μ) x₁ ≠ 0 := by
        have hdiff : universalDenominator H₀ (deformedBCBarMultiplicity r m μ)
            (deformedBCConfig μ) x₁ -
            universalDenominator H₀ (deformedBCBarMultiplicity r m μ)
              (deformedBCConfig μ) 0 = r * m i₀ := by
          rw [universalDenominator_apply, universalDenominator_apply,
            sum_deformedBCBarMultiplicity_mul, sum_deformedBCBarMultiplicity_mul]
          have h0_sum : (∑ i : Fin n,
              r * m i * Complex.sin (stdComplexBilin n (bcShortVec μ i) 0) ^ 2) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ by simp
          rw [h0_sum, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have herase0 : (∑ i ∈ Finset.univ.erase i₀,
              r * m i * Complex.sin (stdComplexBilin n (bcShortVec μ i) x₁) ^ 2) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              rw [hbil_short i]
              simp only [x₁, hne, ↓reduceIte, mul_zero, Complex.sin_zero, sq]
          have hi₀_val : stdComplexBilin n (bcShortVec μ i₀) x₁ = ((Real.pi / 2 : ℝ) : ℂ) := by
            rw [hbil_short i₀]
            simp only [x₁, ↓reduceIte, mul_div_cancel₀ _ hμ0]
          have hsin1 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) ^ 2 = 1 := by
            rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; norm_num
          rw [herase0, add_zero, hi₀_val, hsin1]; ring
        rw [hH0, sub_zero] at hdiff
        rw [hdiff]; exact mul_ne_zero hr_ne hm0
      have hμx1_im : ∀ i : Fin n, (μ i * x₁ i).im = 0 := fun i ↦ by
        by_cases hi : i = i₀
        · simp [x₁, hi, mul_div_cancel₀ _ hμ0]
        · simp [x₁, hi]
      refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0
        (continuous_universalDenominator _ _ _).continuousAt hH_x1 fun α hα ↦ ?_
      classical
      dsimp [deformedBCConfig_def] at hα
      rcases Finset.mem_union.mp hα with h123 | hm_set
      · rcases Finset.mem_union.mp h123 with h12 | hp_set
        · rcases Finset.mem_union.mp h12 with hs | hd
          · rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
            rw [hbil_short i]; exact hμx1_im i
          · rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
            have hd_eq : bcDoubleVec μ i = (2 : ℂ) • bcShortVec μ i := by
              ext k; simp [bcDoubleVec_def, bcShortVec_def]
            rw [hd_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, hbil_short i]
            simp [Complex.mul_im, hμx1_im i]
        · rcases Finset.mem_image.mp hp_set with ⟨⟨i, j⟩, _, rfl⟩
          change (stdComplexBilin n (bcShortVec μ i + bcShortVec μ j) x₁).im = 0
          rw [map_add, LinearMap.add_apply, hbil_short i, hbil_short j, Complex.add_im,
            hμx1_im i, hμx1_im j, add_zero]
      · rcases Finset.mem_image.mp hm_set with ⟨⟨i, j⟩, _, rfl⟩
        change (stdComplexBilin n (bcShortVec μ i - bcShortVec μ j) x₁).im = 0
        rw [map_sub, LinearMap.sub_apply, hbil_short i, hbil_short j, Complex.sub_im,
          hμx1_im i, hμx1_im j, sub_zero]

end DeformedBCUniversal

/-! ### Case (6): Rank-1 System $BC_1^+$ (`main.tex:2674-2676`) -/

section BC1Universal

/-- The positive root system $BC_1^+ = \{e_1, 2e_1\} \subset \mathbb{C}^1$ (`main.tex:2674`). -/
def bc1PosConfig : Finset (Fin 1 → ℂ) :=
  by classical exact {stdBasisVec 0, (2 : ℂ) • stdBasisVec 0}

/-- Multiplicity function $c_{e_1} = r$, $c_{2e_1} = s$ on $BC_1^+$ (`main.tex:2674`). -/
def bc1Multiplicity (r s : ℂ) (α : Fin 1 → ℂ) : ℂ :=
  by classical exact
    if α = stdBasisVec 0 then r
    else if α = (2 : ℂ) • stdBasisVec 0 then s
    else 0

/-- Auxiliary weight $\bar{c}_{e_1} = r$, $\bar{c}_{2e_1} = 0$ on $BC_1^+$ (`main.tex:2675`). -/
def bc1BarMultiplicity (r : ℂ) (α : Fin 1 → ℂ) : ℂ :=
  bc1Multiplicity r 0 α

private lemma bc1_roots_ne : (stdBasisVec (N := 1) 0) ≠ (2 : ℂ) • stdBasisVec 0 := fun h ↦ by
  have h0 := congrFun h 0
  simp only [stdBasisVec_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_one] at h0
  norm_num at h0

theorem ne_zero_of_mem_bc1PosConfig : ∀ α ∈ bc1PosConfig, α ≠ 0 := by
  classical
  intro α hα h0
  dsimp [bc1PosConfig] at hα
  rcases Finset.mem_insert.mp hα with rfl | h2
  · simpa [stdBasisVec_apply] using congrFun h0 0
  · rw [Finset.mem_singleton.mp h2] at h0
    simpa [stdBasisVec_apply] using congrFun h0 0

/-- In dimension $N = 1$, every trigonometric prepotential automatically satisfies the
commutativity equations on `TrigAnalyticDomain`. -/
theorem satisfiesCommutativityOn_bc1Pos (r s : ℂ) :
    SatisfiesCommutativityOn
      (coordTrigPrepotential bc1PosConfig (bc1Multiplicity r s))
      (TrigAnalyticDomain (stdComplexBilin 1) bc1PosConfig) := by
  refine (satisfiesCommutativityOn_iff _ _).mpr fun x hx ↦ ?_
  rw [satisfiesCommutativityAt_iff]
  refine ⟨contDiffAt_coordTrigPrepotential _ _ hx, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j; rfl

/-- **Identity `\eqref{new identity for e}` for $BC_1^+$** (`main.tex:2674-2676, 2685`). -/
theorem bc1Pos_universal_identity_sum (r s : ℂ) {x : Fin 1 → ℂ}
    (hx : x ∈ TrigRegDomain (stdComplexBilin 1) bc1PosConfig) (u v : Fin 1 → ℂ) :
    (∑ α ∈ bc1PosConfig, ∑ β ∈ bc1PosConfig,
      bc1BarMultiplicity r α * bc1Multiplicity r s β *
        stdComplexBilin 1 α β * stdComplexBilin 1 β u * stdComplexBilin 1 β v *
        Complex.sin (2 * stdComplexBilin 1 α x) * Complex.cot (stdComplexBilin 1 β x)) =
      (2 * r * (r + 4 * s) - 2 * (r + 8 * s) * (r * Complex.sin (x 0) ^ 2)) *
        stdComplexBilin 1 u v := by
  classical
  have he1_mem : (stdBasisVec 0 : Fin 1 → ℂ) ∈ bc1PosConfig := by
    dsimp [bc1PosConfig]; exact Finset.mem_insert_self _ _
  have h2e1_mem : ((2 : ℂ) • stdBasisVec 0 : Fin 1 → ℂ) ∈ bc1PosConfig := by
    dsimp [bc1PosConfig]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsin1 : Complex.sin (x 0) ≠ 0 := by
    simpa [stdComplexBilin_apply, stdBasisVec_apply] using mem_trigRegDomain.mp hx _ he1_mem
  have hsin2 : Complex.sin (2 * x 0) ≠ 0 := by
    simpa [stdComplexBilin_apply, stdBasisVec_apply] using mem_trigRegDomain.mp hx _ h2e1_mem
  have hpair : ∀ g : (Fin 1 → ℂ) → ℂ,
      ∑ α ∈ bc1PosConfig, g α = g (stdBasisVec 0) + g ((2 : ℂ) • stdBasisVec 0) := fun g ↦ by
    dsimp [bc1PosConfig]; exact Finset.sum_pair bc1_roots_ne
  rw [hpair, hpair, hpair]
  dsimp [bc1BarMultiplicity, bc1Multiplicity]
  simp only [bc1_roots_ne.symm, ↓reduceIte, stdComplexBilin_apply, Fin.sum_univ_one,
    stdBasisVec_apply, Pi.smul_apply, smul_eq_mul, mul_one, one_mul, zero_mul, add_zero]
  have hcot1 : Complex.sin (2 * x 0) * Complex.cot (x 0) = 2 * (1 - Complex.sin (x 0) ^ 2) := by
    calc Complex.sin (2 * x 0) * Complex.cot (x 0)
        = 2 * Complex.cos (x 0) * (Complex.cos (x 0) / Complex.sin (x 0) * Complex.sin (x 0)) := by
            rw [Complex.cot_eq_cos_div_sin, Complex.sin_two_mul]; ring
      _ = 2 * Complex.cos (x 0) ^ 2 := by rw [div_mul_cancel₀ _ hsin1]; ring
      _ = 2 * (1 - Complex.sin (x 0) ^ 2) := by
            linear_combination 2 * Complex.sin_sq_add_cos_sq (x 0)
  have hcot2 : Complex.sin (2 * x 0) * Complex.cot (2 * x 0) =
      1 - 2 * Complex.sin (x 0) ^ 2 := by
    rw [Complex.cot_eq_cos_div_sin, mul_div_cancel₀ _ hsin2, show 2 * x 0 = x 0 + x 0 by ring,
      Complex.cos_add]
    linear_combination Complex.sin_sq_add_cos_sq (x 0)
  linear_combination
    r ^ 2 * u 0 * v 0 * hcot1 + 8 * r * s * u 0 * v 0 * hcot2

/-- At $r = 0$, the denominator $H(x)$ in Theorem 8.5 Case (6) vanishes identically for all
$x \in \mathbb{C}^1$, whereas for $r = 0, s = 1$ an identity vector field (`e = 1/8`) still exists
at $x_0 = (\pi/8)$. -/
theorem universalDenominator_bc1Pos_eq_zero_of_r_eq_zero (s : ℂ) (x : Fin 1 → ℂ) :
    universalDenominator (-(0 : ℂ) * ((0 : ℂ) + 4 * s) / ((0 : ℂ) + 8 * s))
      (bc1BarMultiplicity 0) bc1PosConfig x = 0 := by
  classical
  rw [universalDenominator_apply]
  dsimp [bc1PosConfig, bc1BarMultiplicity, bc1Multiplicity]
  rw [Finset.sum_pair bc1_roots_ne]; simp

/-- Explicit regular evaluation point $x_0 = (\pi/8) \in \mathbb{C}^1$ witnessing the boundary
$r = 0$ behavior of Theorem 8.5 Case (6). -/
def bc1CounterPoint : Fin 1 → ℂ := ![((Real.pi / 8 : ℝ) : ℂ)]

theorem bc1Boundary_exists_identity :
    let r : ℂ := 0
    let s : ℂ := 1
    let H₀ : ℂ := -r * (r + 4 * s) / (r + 8 * s)
    (r + 8 * s ≠ 0) ∧
      bc1CounterPoint ∈ TrigAnalyticDomain (stdComplexBilin 1) bc1PosConfig ∧
      (∃ e : (Fin 1 → ℂ) → (Fin 1 → ℂ),
        IsIdentityFieldAt (coordTrigPrepotential bc1PosConfig (bc1Multiplicity r s))
          e bc1CounterPoint) ∧
      universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig bc1CounterPoint = 0 := by
  classical
  intro r s H₀
  have hx_dom : bc1CounterPoint ∈ TrigAnalyticDomain (stdComplexBilin 1) bc1PosConfig := by
    rw [mem_trigAnalyticDomain]
    intro α hα
    dsimp [bc1PosConfig] at hα
    rcases Finset.mem_insert.mp hα with rfl | h2
    · have hθ : stdComplexBilin 1 (stdBasisVec 0) bc1CounterPoint = ((Real.pi / 8 : ℝ) : ℂ) := by
        simp [stdComplexBilin_apply, stdBasisVec_apply, bc1CounterPoint]
      rw [hθ]; exact one_sub_exp_neg_two_I_ofReal_mem_slitPlane_of_sin_ne_zero
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    · rw [Finset.mem_singleton.mp h2]
      have hθ : stdComplexBilin 1 ((2 : ℂ) • stdBasisVec 0) bc1CounterPoint =
          ((Real.pi / 4 : ℝ) : ℂ) := by
        rw [stdComplexBilin_apply, Fin.sum_univ_one]
        simp only [stdBasisVec_apply, bc1CounterPoint, Pi.smul_apply, smul_eq_mul,
          Fin.isValue, ↓reduceIte, Matrix.cons_val_zero]
        push_cast; ring
      rw [hθ]; exact one_sub_exp_neg_two_I_ofReal_mem_slitPlane_of_sin_ne_zero
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hcot_pi4 : Complex.cot ((Real.pi / 4 : ℝ) : ℂ) = 1 := by
    rw [Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
    exact Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr two_pos) two_pos).ne'
  have hH0 : universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig bc1CounterPoint = 0 := by
    rw [universalDenominator_apply]
    dsimp [bc1PosConfig, bc1BarMultiplicity, bc1Multiplicity, H₀, r]
    rw [Finset.sum_pair bc1_roots_ne]; simp
  refine ⟨by norm_num [r, s], hx_dom, ⟨fun _ ↦ ![(1 / 8 : ℂ)], ?_⟩, hH0⟩
  · rw [isIdentityFieldAt_iff]
    intro v
    rw [tangentMul_coordTrigPrepotential _ _ hx_dom]
    dsimp [bc1PosConfig]
    rw [Finset.sum_pair bc1_roots_ne]
    dsimp [bc1Multiplicity, r, s]
    simp only [bc1_roots_ne.symm, ↓reduceIte]
    ext k; fin_cases k
    have h2arg : stdComplexBilin 1 ((2 : ℂ) • stdBasisVec 0) bc1CounterPoint =
        ((Real.pi / 4 : ℝ) : ℂ) := by
      rw [stdComplexBilin_apply, Fin.sum_univ_one]
      simp only [stdBasisVec_apply, bc1CounterPoint, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, Matrix.cons_val_zero]
      push_cast; ring
    rw [h2arg, hcot_pi4]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdComplexBilin_apply, Fin.sum_univ_one,
      stdBasisVec_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero]
    ring


/-- **Theorem 8.5, Case (6) (Repaired with $r \neq 0$ and $r + 8s \neq 0$)** (`\label{universal e}`,
`main.tex:2674-2676`): for $\mathcal{A} = BC_1^+$ with $r \neq 0$ and $r + 8s \neq 0$,
`universalIdentityField` satisfies $e(F_{ij}) = \delta_{ij}$ and induces `SatisfiesMetricWDVVAt`
on the non-empty open regular locus where $H(x) \neq 0$. -/
theorem isIdentityFieldAt_universal_bc1Pos_case6 {r s : ℂ}
    (hr_ne : r ≠ 0) (hrs : r + 8 * s ≠ 0) :
    let c₀ : ℂ := -1 / (2 * (r + 8 * s))
    let H₀ : ℂ := -r * (r + 4 * s) / (r + 8 * s)
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin 1) bc1PosConfig,
      universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential bc1PosConfig (bc1Multiplicity r s))
          (universalIdentityField c₀ H₀ (bc1BarMultiplicity r) bc1PosConfig) x ∧
        (Matrix.of fun i j ↦
          directionalSecondPartial (coordTrigPrepotential bc1PosConfig (bc1Multiplicity r s))
            (universalIdentityField c₀ H₀ (bc1BarMultiplicity r) bc1PosConfig) x i j) = 1 ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential bc1PosConfig (bc1Multiplicity r s)) 1 x) ∧
    (∃ x ∈ TrigAnalyticDomain (stdComplexBilin 1) bc1PosConfig,
      universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig x ≠ 0) := by
  classical
  intro c₀ H₀
  have hc₀ : c₀ ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hrs)
  have hH_eval : ∀ x : Fin 1 → ℂ,
      universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig x =
        H₀ + r * Complex.sin (x 0) ^ 2 := fun x ↦ by
    rw [universalDenominator_apply]
    dsimp [bc1PosConfig, bc1BarMultiplicity, bc1Multiplicity]
    rw [Finset.sum_pair bc1_roots_ne]
    simp [bc1_roots_ne.symm, stdComplexBilin_apply, stdBasisVec_apply]
  refine ⟨?_, ?_⟩
  · intro x hx hH
    have hid := isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀ hH fun u v ↦ by
      rw [bc1Pos_universal_identity_sum r s (trigAnalyticDomain_subset_trigRegDomain _ _ hx) u v,
        hH_eval x]
      congr 1; dsimp [c₀, H₀]
      generalize hd : r + 8 * s = d at hrs ⊢
      field_simp
      rw [← hd]; ring
    have hC3 := contDiffAt_coordTrigPrepotential bc1PosConfig (bc1Multiplicity r s) hx
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp (satisfiesCommutativityOn_bc1Pos r s) x hx
    exact ⟨hid, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hC3).mpr hid,
      (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).1⟩
  · by_cases h0 : universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig 0 ≠ 0
    · exact exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero ne_zero_of_mem_bc1PosConfig
        (continuous_universalDenominator _ _ _).continuousAt h0 fun α _ ↦ by simp
    · rw [Classical.not_not] at h0
      let x₁ : Fin 1 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ)]
      have hH_x1 : universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig x₁ ≠ 0 := by
        have hdiff : universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig x₁ -
            universalDenominator H₀ (bc1BarMultiplicity r) bc1PosConfig 0 = r := by
          rw [hH_eval x₁, hH_eval 0]
          have hs1 : Complex.sin (x₁ 0) ^ 2 = 1 := by
            dsimp [x₁]; rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; norm_num
          simp [hs1]
        rw [h0, sub_zero] at hdiff
        rwa [hdiff]
      refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero ne_zero_of_mem_bc1PosConfig
        (continuous_universalDenominator _ _ _).continuousAt hH_x1 fun α hα ↦ ?_
      dsimp [bc1PosConfig] at hα
      rcases Finset.mem_insert.mp hα with rfl | h2
      · simp [stdComplexBilin_apply, stdBasisVec_apply, x₁]
      · rw [Finset.mem_singleton.mp h2]; simp [stdComplexBilin_apply, stdBasisVec_apply, x₁]

end BC1Universal

end

end Papers.arxiv_2210_03111
