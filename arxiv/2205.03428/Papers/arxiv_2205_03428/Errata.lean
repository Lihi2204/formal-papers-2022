module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.AnomalySystem
public import Papers.arxiv_2205_03428.ThreeFlavorRuling
public import Papers.arxiv_2205_03428.Hypercharge
public import Papers.arxiv_2205_03428.Table3Models

/-!
# Counterexamples and Sharp Repairs for Anomaly-Cancellation and Axion-Quality Statements

Formalizes compiling counterexamples on genuine `𝔰𝔲(3)` / `𝔰𝔲(4)` / `𝔰𝔲(5)` unitary
representations and sharp repaired theorems for every substantive mathematical discrepancy in
`integers.tex` (`arXiv:2205.03428v1`):

1. **Section 3.2.1 (lines 258–285)**:
   `erratum1_sec321_ruling_counterexample` exhibits a genuine chiral `SU(5)` `(5̄, 10, 1)`
   solution with `W ≠ 0` and `p_i + q_i ≠ 0` lying on a tangent-plane ruling line, impossible
   under lines 263–285, and realizes it via `threeFlavorNondegenRulingSol*`.
2. **Section 4.2 (eq. (50), line 474)**:
   `erratum2_sec42_eq46_disc_counterexample` exhibits a genuine chiral anomaly-free `SU(4)`
   `(4, 6, 1)` solution with nontrivial integer hypercharge `y = (1, 0, 2)` whose printed
   eq. (50) radicand is `-10368 < 0` (not a square in `ℤ`), while
   `hyperchargeThreeFlavorReducedDisc` equals `96^2 = 9216`.
3. **Section 5.1 (Table 2, lines 596–609)**:
   `erratum3_sec51_table2_kl_counterexample` exhibits `SU(3)_c` `(3 ⊕ 1, 3(3 ⊕ 1))` at
   `(k, ℓ) = (2, 1)` (`2 > 14/9`, above the printed `(k/ℓ)_min`), admitting a gauge-invariant
   neutral bilinear operator `(ψ₁ χ₂)(ψ₂ χ₁)²` of classical dimension `9 < 12 = Δ_PQ^max`, alongside
   the sharp threshold `k/ℓ > 16/5` from `twoFlavor_subop_O1_dim_lower_bound`.
4. **Section 5.2 (lines 712, 717, 722, 723, 744, and 758)**:
   `erratum4a_sec52_bezout_counterexample` exhibits `SU(5)` `(1, 5̄, 10, 15)` (`ν = 4`) where the
   printed `D_{ν, ν-1}` Bézout formula violates line 701 (`300 ≠ 0`), and
   `erratum4b_sec52_kep_counterexample` exhibits `SU(5)_GUT` `(1, 5̄, 10)` where a neutral generic
   operator violates the printed line 744 (`160 ≠ 0`) while satisfying the repaired identity with
   `D_{ν-1, ν}`.
5. **Section 3.2.2 & Section 3.3 (lines 333, 350, 366)**:
   `erratum5_sec322_sec33_ruling_counterexample` exhibits a genuine chiral `SU(3)` `(3, 3, 3)`
   solution `p = ![2, -1, 1]`, `q = ![1, -1, -2]` (`∑ d_i (p_i^2 - q_i^2) = 0`) and a
   non-constant vectorlike solution `p = ![1, -1, 0]`, `q = ![-1, 1, 0]`, both unreachable by
   `generalSolP` / `generalSolQ` for all `(ℓ, m, n)` and realized on the `A_1 = A_2 = 0` ruling
   locus via `generalRulingSolP` / `generalRulingSolQ`.

## Source correspondence

- `integers.tex` (`arXiv:2205.03428v1`), lines 258–285, 333, 350,
  366, 474, 596–609, 712–723, 744, and 758.
- Full prose documentation: `Papers/arxiv_2205_03428/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

section FormalizationNoteSupport

-- Uses `repPairCarrier`/`repPair` and `repQuadCarrier`/`repQuad` from
-- `Papers.arxiv_2205_03428.AnomalySystem`.

end FormalizationNoteSupport

/-! ### Note 1: Section 3.2.1 tangent-plane ruling lines (lines 258–285) -/

/-- Counterexample and sharp repair for Section 3.2.1 (lines 263–285):
for `G = SU(3)` (`suFundRep 3`) and `G_SM = SU(5)` with `(5̄, 10, 1)` (`suAntiFundRep 5`,
`suAntisymRep 5`, `suTrivialRep 5`), the genuine chiral (`p_i + q_i ≠ 0`), finite-chart
(`W = p₁ - q₁ = -3 ≠ 0`) anomaly-free charges `p = ![-3, -1, 1]`, `q = ![0, 2, 4]` cannot be
produced by `threeFlavorNondegenSol*` for any `(n, k, ℓ, m) : ℤ⁴`, because they lie on a
tangent-plane ruling line (`IsThreeFlavorRulingDir 5 10 1 1 3 0 0 0 (-3)`) and are instead
realized by `threeFlavorNondegenRulingSol*` at `(r, s, n) = (-3, 1, -1)`. -/
theorem erratum1_sec321_ruling_counterexample :
    let ρSM := repTriple (suAntiFundRep 5) (suAntisymRep 5) (suTrivialRep 5)
    let T : Fin 3 → ℤ := ![1, 3, 0]
    let p : Fin 3 → ℤ := ![-3, -1, 1]
    let q : Fin 3 → ℤ := ![0, 2, 4]
    let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
    M.dimSM = ![5, 10, 1] ∧ IsGaugeAnomalyFree M ∧
    (∀ x y : LieAlgebra.Unitary.su (Fin 5), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    (∀ i : Fin 3, p i + q i ≠ 0) ∧ p 0 - q 0 ≠ 0 ∧
    (¬ ∃ n k ℓ m : ℤ,
      threeFlavorNondegenSolP₁ 5 10 1 1 3 0 k ℓ m n = p 0 ∧
      threeFlavorNondegenSolQ₁ 5 10 1 1 3 0 k ℓ m n = q 0 ∧
      threeFlavorNondegenSolP₂ 5 10 1 1 3 0 k ℓ m n = p 1 ∧
      threeFlavorNondegenSolQ₂ 5 10 1 1 3 0 k ℓ m n = q 1 ∧
      threeFlavorNondegenSolP₃ 5 10 1 1 3 0 k ℓ m n = p 2 ∧
      threeFlavorNondegenSolQ₃ 5 10 1 1 3 0 k ℓ m n = q 2) ∧
    (IsThreeFlavorRulingDir 5 10 1 1 3 0 0 0 (-3) ∧
      threeFlavorNondegenRulingSolP₁ 5 10 1 1 3 0 0 0 (-3) (-3) 1 (-1) = p 0 ∧
      threeFlavorNondegenRulingSolQ₁ 5 10 1 1 3 0 0 0 (-3) (-3) 1 (-1) = q 0 ∧
      threeFlavorNondegenRulingSolP₂ 5 10 1 1 3 0 0 0 (-3) (-3) 1 (-1) = p 1 ∧
      threeFlavorNondegenRulingSolQ₂ 5 10 1 1 3 0 0 0 (-3) (-3) 1 (-1) = q 1 ∧
      threeFlavorNondegenRulingSolP₃ 5 10 1 1 3 0 0 0 (-3) (-3) 1 (-1) = p 2 ∧
      threeFlavorNondegenRulingSolQ₃ 5 10 1 1 3 0 0 0 (-3) (-3) 1 (-1) = q 2) := by
  intro ρSM T p q M
  have hdim_eq : (fun i : Fin 3 ↦ (repDim (ρSM i) : ℤ)) = ![5, 10, 1] := by
    ext i
    match i with
    | ⟨0, _⟩ => change (repDim (suAntiFundRep 5) : ℤ) = 5; rw [repDim_suAntiFundRep]; norm_num
    | ⟨1, _⟩ => change (repDim (suAntisymRep 5) : ℤ) = 10; rw [repDim_suAntisymRep]; decide
    | ⟨2, _⟩ => change (repDim (suTrivialRep 5) : ℤ) = 1; rw [repDim_suTrivialRep]; norm_num
  have hT_vec : ∀ i : Fin 3, HasDynkinIndex (ρSM i) (suFundTraceForm 5) (T i)
    | ⟨0, _⟩ => hasDynkinIndex_suAntiFundRep 5
    | ⟨1, _⟩ => hasDynkinIndex_suAntisymRep 5 (by decide)
    | ⟨2, _⟩ => hasDynkinIndex_suTrivialRep 5
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) T p q := by
    rw [hdim_eq, isAnomalyCancelled_def]
    simp [Fin.sum_univ_three, T, p, q]
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hno := tangentPlane_not_in_threeFlavorNondegenSol (d₁ := 5) (d₂ := 10) (d₃ := 1)
    (T₁ := 1) (T₂ := 3) (T₃ := 0) (p₁ := -3) (p₂ := -1) (p₃ := 1)
    (q₁ := 0) (q₂ := 2) (q₃ := 4)
    (by simp [dynkinDet_apply]) (by decide) (by simp [dynkinDet_apply])
  have hrul : IsThreeFlavorRulingDir 5 10 1 1 3 0 0 0 (-3) := by
    rw [isThreeFlavorRulingDir_iff]
    simp [dynkinDet_apply]
  refine ⟨?_, hphys.1, hphys.2.1, fun i ↦ by fin_cases i <;> decide, by decide, hno,
    ⟨hrul, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i; simp only [M, chiralMultipletOfReps_dimSM]; exact congrFun hdim_eq i
  all_goals
    simp only [threeFlavorNondegenRulingSolP₁_apply, threeFlavorNondegenRulingSolQ₁_apply,
      threeFlavorNondegenRulingSolP₂_apply, threeFlavorNondegenRulingSolQ₂_apply,
      threeFlavorNondegenRulingSolP₃_apply, threeFlavorNondegenRulingSolQ₃_apply,
      threeFlavorNondegenRulingRawP₁_apply, threeFlavorNondegenRulingRawQ₁_apply,
      threeFlavorNondegenRulingRawP₂_apply, threeFlavorNondegenRulingRawQ₂_apply,
      threeFlavorNondegenRulingRawP₃_apply, threeFlavorNondegenRulingRawQ₃_apply,
      threeFlavorNondegenRulingMu₃_apply, dynkinDet_apply]
    decide

/-! ### Note 2: Section 4.2 eq. (50) reduced discriminant (line 474) -/

/-- Counterexample and sharp repair for Section 4.2 (eq. (50), line 474):
for `G = SU(3)` (`suFundRep 3`) and `G_SM = SU(4)` with `(4, 6, 1)` (`suFundRep 4`,
`suAntisymRep 4`, `suTrivialRep 4`), charges `p = ![2, -1, 1]`, `q = ![0, 0, -3]` and nontrivial
hypercharges `y = ![1, 0, 2]` satisfy all gauge and mixed hypercharge anomaly equations with
`p_i + q_i ≠ 0`, `p₃ ≠ q₃`, and `d₁ D₂₃³ + d₂ D₃₁³ + d₃ D₁₂³ ≠ 0`. Yet the printed eq. (50)
radicand evaluates to `-10368 < 0` (no square root in `ℤ`), while the exact
`hyperchargeThreeFlavorReducedDisc` equals `96 ^ 2 = 9216`. -/
theorem erratum2_sec42_eq46_disc_counterexample :
    let ρSM := repTriple (suFundRep 4) (suAntisymRep 4) (suTrivialRep 4)
    let T : Fin 3 → ℤ := ![1, 2, 0]
    let d : Fin 3 → ℤ := ![4, 6, 1]
    let p : Fin 3 → ℤ := ![2, -1, 1]
    let q : Fin 3 → ℤ := ![0, 0, -3]
    let y : Fin 3 → ℤ := ![1, 0, 2]
    let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
    let D₁₂ := dynkinDet (d 0) (T 0) (d 1) (T 1)
    let D₂₃ := dynkinDet (d 1) (T 1) (d 2) (T 2)
    let D₃₁ := dynkinDet (d 2) (T 2) (d 0) (T 0)
    let printedRadicand := -d 0 * d 1 * D₂₃ * D₃₁ * (p 2 - q 2) *
      (d 0 * D₂₃ * (p 0 - q 0) + d 1 * D₃₁ * (p 1 - q 1) + d 0 * D₂₃ * (p 2 - q 2))
    M.dimSM = d ∧ IsGaugeAnomalyFree M ∧
    (∀ x yv : LieAlgebra.Unitary.su (Fin 4), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x yv = 0) ∧
    (∀ i : Fin 3, p i + q i ≠ 0) ∧ p 2 ≠ q 2 ∧
    d 0 * D₂₃ ^ 3 + d 1 * D₃₁ ^ 3 + d 2 * D₁₂ ^ 3 ≠ 0 ∧
    IsFlavorHyperchargeCancelled d y p q ∧ (y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0) ∧
    (printedRadicand = -10368 ∧ ¬ ∃ Δ : ℤ, Δ ^ 2 = printedRadicand) ∧
    hyperchargeThreeFlavorReducedDisc 4 6 1 1 2 0 2 (-1) 1 0 0 (-3) = (96 : ℤ) ^ 2 := by
  intro ρSM T d p q y M D₁₂ D₂₃ D₃₁ printedRadicand
  have hdim_eq : (fun i : Fin 3 ↦ (repDim (ρSM i) : ℤ)) = d := by
    ext i
    match i with
    | ⟨0, _⟩ => change (repDim (suFundRep 4) : ℤ) = 4; rw [repDim_suFundRep]; norm_num
    | ⟨1, _⟩ => change (repDim (suAntisymRep 4) : ℤ) = 6; rw [repDim_suAntisymRep]; decide
    | ⟨2, _⟩ => change (repDim (suTrivialRep 4) : ℤ) = 1; rw [repDim_suTrivialRep]; norm_num
  have hT_vec : ∀ i : Fin 3, HasDynkinIndex (ρSM i) (suFundTraceForm 4) (T i)
    | ⟨0, _⟩ => hasDynkinIndex_suFundRep 4
    | ⟨1, _⟩ => hasDynkinIndex_suAntisymRep 4 (by decide)
    | ⟨2, _⟩ => hasDynkinIndex_suTrivialRep 4
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) T p q := by
    rw [hdim_eq, isAnomalyCancelled_def]
    simp [Fin.sum_univ_three, d, T, p, q]
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hpr : printedRadicand = -10368 := by
    dsimp only [printedRadicand, D₂₃, D₃₁, d, T, p, q]
    simp [dynkinDet_apply]
  refine ⟨?_, hphys.1, hphys.2.1, fun i ↦ by fin_cases i <;> decide, by decide,
    by simp [D₁₂, D₂₃, D₃₁, d, T, dynkinDet_apply],
    by rw [isFlavorHyperchargeCancelled_def]; simp [Fin.sum_univ_three, d, y, p, q],
    Or.inl (by decide), ⟨hpr, ?_⟩,
    by rw [hyperchargeThreeFlavorReducedDisc_apply]; simp [dynkinDet_apply]⟩
  · ext i; simp only [M, chiralMultipletOfReps_dimSM]; exact congrFun hdim_eq i
  · rintro ⟨Δ, hΔ⟩
    rw [hpr] at hΔ
    have hsq := sq_nonneg Δ
    omega

/-! ### Note 3: Section 5.1 Table 2 `(k/ℓ)_min` threshold (lines 596–609) -/

/-- Counterexample and sharp repair for Section 5.1 (Table 2, lines 596–609):
in `SU(3)_c` model `(3 ⊕ 1, 3(3 ⊕ 1))` (`d₁ = 4`, `d₂ = 12`, `Δ_PQ^max = 12`, printed
`(k/ℓ)_min = 14/9`), choosing `(k, ℓ) = (2, 1)` satisfies `14 * ℓ < 9 * k` and yields genuine
chiral anomaly-free charges `(p, q) = (![26, -19], ![1, 10])` with `IsMinimalSingleInsertionDim`
`12`. Yet the bilinear cross-flavor operator `(ψ₁ χ₂)(ψ₂ χ₁)²` (`(λ₁, λ₂) = (1, 2)`) is
`SU(3)`-invariant and `U(1)`-neutral with classical dimension `9 < 12`. By
`twoFlavor_subop_O1_dim_lower_bound`, full protection requires `k/ℓ > 16/5` (e.g.
`(k, ℓ) = (4, 1)`).
-/
theorem erratum3_sec51_table2_kl_counterexample :
    let ρ₁ := suFundPlusTrivialRep 3 1
    let ρ₂ := replicateRep 3 (suFundPlusTrivialRep 3 1)
    let ρSM := repPair ρ₁ ρ₂
    let T : Fin 2 → ℤ := ![1, 3]
    let p : Fin 2 → ℤ := ![twoFlavorSolP₁ 4 12 1 2 1, twoFlavorSolP₂ 4 12 1 2 1]
    let q : Fin 2 → ℤ := ![twoFlavorSolQ₁ 4 12 1 2 1, twoFlavorSolQ₂ 4 12 1 2 1]
    let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
    let lam₁ : ℤ := 1
    let lam₂ : ℤ := 2
    (14 : ℤ) * 1 < 9 * 2 ∧
    M.dimSM = ![4, 12] ∧ IsGaugeAnomalyFree M ∧
    (∀ x y : LieAlgebra.Unitary.su (Fin 3), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 2, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    (p = ![26, -19] ∧ q = ![1, 10]) ∧
    (∀ i : Fin 2, p i + q i ≠ 0) ∧ IsMinimalSingleInsertionDim p q 12 ∧
    (lam₁, lam₂) ≠ (0, 0) ∧ lam₁ * (p 0 + q 1) + lam₂ * (p 1 + q 0) = 0 ∧
    3 * (|lam₁| + |lam₂|) < 12 ∧
    (∀ μ₁ μ₂ : ℤ, (μ₁, μ₂) ≠ (0, 0) →
      μ₁ * (twoFlavorSolP₁ 4 12 1 4 1 + twoFlavorSolQ₂ 4 12 1 4 1) +
        μ₂ * (twoFlavorSolP₂ 4 12 1 4 1 + twoFlavorSolQ₁ 4 12 1 4 1) = 0 →
      (12 : ℚ) < 4 + 5 * ((|μ₁| + |μ₂| : ℤ) : ℚ) / 3 ∧ 12 < 3 * (|μ₁| + |μ₂|)) := by
  intro ρ₁ ρ₂ ρSM T p q M lam₁ lam₂
  have hdim_eq : (fun i : Fin 2 ↦ (repDim (ρSM i) : ℤ)) = ![4, 12] := by
    ext i
    match i with
    | ⟨0, _⟩ => change (repDim ρ₁ : ℤ) = 4; rw [repDim_suFundPlusTrivialRep]; norm_num
    | ⟨1, _⟩ =>
      change (repDim ρ₂ : ℤ) = 12; rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; norm_num
  have hT_vec : ∀ i : Fin 2, HasDynkinIndex (ρSM i) (suFundTraceForm 3) (T i)
    | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 3 1
    | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 3
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) T p q := by
    rw [hdim_eq]
    exact isAnomalyCancelled_twoFlavorSol (d₁ := 4) (d₂ := 12) (T₁ := 1) (T₂ := 3)
      (by norm_num) 1 2 1
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hp_eq : p = ![26, -19] := by
    ext i
    fin_cases i <;>
      (simp only [p, twoFlavorSolP₁_apply, twoFlavorSolP₂_apply, twoFlavorRawP₁_apply,
        twoFlavorRawP₂_apply, twoFlavorRawQ₁_apply, twoFlavorRawQ₂_apply, twoFlavorMu₂_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
       decide)
  have hq_eq : q = ![1, 10] := by
    ext i
    fin_cases i <;>
      (simp only [q, twoFlavorSolQ₁_apply, twoFlavorSolQ₂_apply, twoFlavorRawP₁_apply,
        twoFlavorRawP₂_apply, twoFlavorRawQ₁_apply, twoFlavorRawQ₂_apply, twoFlavorMu₂_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
       decide)
  have hmin12 : IsMinimalSingleInsertionDim p q 12 := by
    have hmin := twoFlavor_local_min_dim (d₁ := 4) (d₂ := 12) (n := 1) (k := 2) (l := 1)
      (by norm_num) (by norm_num) one_ne_zero (by norm_num) one_ne_zero
    rwa [show 3 * ((4 : ℤ) + 12) / (Int.gcd 4 12 : ℤ) = 12 by decide] at hmin
  refine ⟨by decide, ?_, hphys.1, hphys.2.1, ⟨hp_eq, hq_eq⟩, ?_, hmin12, by decide, ?_, by decide,
    fun μ₁ μ₂ hne hneut ↦ ?_⟩
  · ext i; simp only [M, chiralMultipletOfReps_dimSM]; exact congrFun hdim_eq i
  · rw [hp_eq, hq_eq]; intro i; fin_cases i <;> decide
  · rw [hp_eq, hq_eq]; decide
  · have hcross := (twoFlavor_subop_cross_neutral_iff (d₁ := 4) (d₂ := 12) (n := 1) (k := 4)
      (l := 1) (by norm_num) one_ne_zero (by norm_num) one_ne_zero).mp hneut
    have hbd := twoFlavor_subop_O1_dim_lower_bound (d₁ := 4) (d₂ := 12) (k := 4) (l := 1)
      (by norm_num) (by norm_num) one_pos (by norm_num) hne hcross
    have hrat := (hbd.2.1 12 (by norm_num)).1
    have hloc_le : 3 * (4 * (12 : ℤ)) ≤ 1 * (12 - 4) * (3 * (|μ₁| + |μ₂|)) := hbd.1
    exact ⟨hrat, by omega⟩

/-! ### Note 4: Section 5.2 Bézout sign and reduced neutrality `D_{ν-1, ν}` factor -/

/-- Counterexample and sharp repair for Section 5.2 (lines 712, 717, 722, 723): in the genuine
`ν = 4` `SU(5)` model `(1, 5̄, 10, 15)` (`d = ![1, 5, 10, 15]`, `T = ![0, 1, 3, 7]`),
`(x₀, y₀) = (-2, 7)` solves the printed Bézout equation `D_{4,3} x₀ + D_{4,1} y₀ = E_4`
(`(-25)(-2) + (-7)(7) = 1`), yet at `(h₁, h₂) = (1, 0)` the printed formulas (lines 711–713)
yield `(κ₁, κ₃, κ₄) = (6, -21, 1)` violating line 701 (`300 ≠ 0`). With `D_{3,4} = 25`
(`generalPQBezoutKappa` with `(x₀, y₀) = (2, 7)`), `general_pq_bezout_sound` holds identically. -/
theorem erratum4a_sec52_bezout_counterexample :
    let ρSM := repQuad (suTrivialRep 5) (suAntiFundRep 5) (suAntisymRep 5) (suSymRep 5)
    let d : Fin 4 → ℤ := ![1, 5, 10, 15]
    let T : Fin 4 → ℤ := ![0, 1, 3, 7]
    let D34 := dynkinDet (d 2) (T 2) (d 3) (T 3)
    let D43 := dynkinDet (d 3) (T 3) (d 2) (T 2)
    let D41 := dynkinDet (d 3) (T 3) (d 0) (T 0)
    let D13 := dynkinDet (d 0) (T 0) (d 2) (T 2)
    let E4 : ℤ := (Int.gcd D43 D41 : ℤ)
    let κ₁_pr := -D13 * ((-2 : ℤ) * 1 + D41 * 0)
    let κ₃_pr := -D13 * ((7 : ℤ) * 1 - D43 * 0)
    let κ₄_pr := E4 * 1
    (∀ i : Fin 4, (repDim (ρSM i) : ℤ) = d i ∧
      HasDynkinIndex (ρSM i) (suFundTraceForm 5) (T i)) ∧
    D43 * (-2) + D41 * 7 = E4 ∧
    κ₁_pr * D34 + κ₃_pr * D41 + κ₄_pr * D13 = 300 ∧
    (D34 * 2 + D41 * 7 = (Int.gcd D34 D41 : ℤ) ∧
      ∀ y₀ h₁ h₂ : ℤ, ∀ i : Fin 2,
        let κ := generalPQBezoutKappa d T (by omega) y₀ h₁ h₂
        κ ⟨i.1, by omega⟩ * dynkinDet (d ⟨2, by omega⟩) (T ⟨2, by omega⟩)
            (d ⟨3, by omega⟩) (T ⟨3, by omega⟩) +
          κ ⟨2, by omega⟩ * dynkinDet (d ⟨3, by omega⟩) (T ⟨3, by omega⟩)
            (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) +
          κ ⟨3, by omega⟩ * dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
            (d ⟨2, by omega⟩) (T ⟨2, by omega⟩) = 0) := by
  intro ρSM d T D34 D43 D41 D13 E4 κ₁_pr κ₃_pr κ₄_pr
  have hD34 : D34 = 25 := by simp [D34, d, T]
  have hD43 : D43 = -25 := by simp [D43, d, T]
  have hD41 : D41 = -7 := by simp [D41, d, T]
  have hD13 : D13 = 3 := by simp [D13, d, T]
  have hE4 : E4 = 1 := by
    rw [show E4 = (Int.gcd D43 D41 : ℤ) from rfl, hD43, hD41]
    decide
  refine ⟨fun | ⟨0, _⟩ => ⟨by
                  change (repDim (suTrivialRep 5) : ℤ) = 1
                  rw [repDim_suTrivialRep]; norm_num, hasDynkinIndex_suTrivialRep 5⟩
              | ⟨1, _⟩ => ⟨by
                  change (repDim (suAntiFundRep 5) : ℤ) = 5
                  rw [repDim_suAntiFundRep]; norm_num, hasDynkinIndex_suAntiFundRep 5⟩
              | ⟨2, _⟩ => ⟨by
                  change (repDim (suAntisymRep 5) : ℤ) = 10
                  rw [repDim_suAntisymRep]; decide, hasDynkinIndex_suAntisymRep 5 (by decide)⟩
              | ⟨3, _⟩ => ⟨by
                  change (repDim (suSymRep 5) : ℤ) = 15
                  rw [repDim_suSymRep]; decide, hasDynkinIndex_suSymRep 5⟩,
    by rw [hD43, hD41, hE4]; norm_num,
    by dsimp only [κ₁_pr, κ₃_pr, κ₄_pr]; rw [hD34, hD43, hD41, hD13, hE4]; norm_num,
    ⟨by rw [hD34, hD41]; decide, fun y₀ h₁ h₂ i ↦
      general_pq_bezout_sound d T (by omega) y₀ h₁ h₂ i⟩⟩

/-- Counterexample and sharp repair for Section 5.2 (lines 744 and 758):
for `SU(5)_GUT` `(1, 5̄, 10)` (`d = ![1, 5, 10]`, `T = ![0, 1, 3]`, `D₂₃ = 5`), parameters
`ℓ = ![5, -3, 1]`, `m = ![0, 0]`, `n = 1` satisfy the Dynkin constraint with `A₁ = 24000 ≠ 0` and
yield genuine chiral anomaly-free charges `p = ![-5, 3, -1]`, `q = ![0, 0, 0]`. The neutral
generic local operator `(κ, ε) = (![1, 0, -1], ![-1, 0, 1])` (`IsGenericOperatorNeutral p q κ ε`)
violates the printed line 744 expression `(ℓ₁ + m₁) J₁(κ) + d₃ ∑ ε_i ℓ_i = 160 ≠ 0`, whereas
restoring `D_{23} = 5` gives `0` identically (`generalSol_generic_neutral_iff`). -/
theorem erratum4b_sec52_kep_counterexample :
    let ρSM := repTriple (suTrivialRep 5) (suAntiFundRep 5) (suAntisymRep 5)
    let d : Fin 3 → ℤ := ![1, 5, 10]
    let T : Fin 3 → ℤ := ![0, 1, 3]
    let l : Fin 3 → ℤ := ![5, -3, 1]
    let m : Fin 2 → ℤ := ![0, 0]
    let p := generalSolP d (by omega : 0 < 3) l m 1
    let q := generalSolQ d (by omega : 0 < 3) l m 1
    let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
    let κ : Fin 3 → ℤ := ![1, 0, -1]
    let ε : Fin 3 → ℤ := ![-1, 0, 1]
    M.dimSM = d ∧ IsGaugeAnomalyFree M ∧
    (∀ x y : LieAlgebra.Unitary.su (Fin 5), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    (p = ![-5, 3, -1] ∧ q = ![0, 0, 0]) ∧
    generalCubicA₁ d (by omega : 0 < 3) l m = 24000 ∧
    IsGenericOperatorNeutral p q κ ε ∧
    ((l 0 + m 0) * generalOperatorJ d T (by omega : 0 < 3) κ ⟨0, by omega⟩ +
      d 2 * (∑ i : Fin 3, ε i * l i) = 160) ∧
    ((l 0 + m 0) * generalOperatorJ d T (by omega : 0 < 3) κ ⟨0, by omega⟩ +
      dynkinDet (d 1) (T 1) (d 2) (T 2) * d 2 * (∑ i : Fin 3, ε i * l i) = 0) := by
  intro ρSM d T l m p q M κ ε
  have hdim_eq : (fun i : Fin 3 ↦ (repDim (ρSM i) : ℤ)) = d := by
    ext i
    match i with
    | ⟨0, _⟩ => change (repDim (suTrivialRep 5) : ℤ) = 1; rw [repDim_suTrivialRep]; norm_num
    | ⟨1, _⟩ => change (repDim (suAntiFundRep 5) : ℤ) = 5; rw [repDim_suAntiFundRep]; norm_num
    | ⟨2, _⟩ => change (repDim (suAntisymRep 5) : ℤ) = 10; rw [repDim_suAntisymRep]; decide
  have hT_vec : ∀ i : Fin 3, HasDynkinIndex (ρSM i) (suFundTraceForm 5) (T i)
    | ⟨0, _⟩ => hasDynkinIndex_suTrivialRep 5
    | ⟨1, _⟩ => hasDynkinIndex_suAntiFundRep 5
    | ⟨2, _⟩ => hasDynkinIndex_suAntisymRep 5 (by decide)
  have hdyn : ∑ i : Fin 2, dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
      (d ⟨2, by omega⟩) (T ⟨2, by omega⟩) * (l ⟨i.1, by omega⟩ + m i) = 0 := by
    simp [Fin.sum_univ_two, dynkinDet_apply, d, T, l, m]
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) T p q := by
    rw [hdim_eq]
    exact isAnomalyCancelled_generalSol d T (by omega : 0 < 3) (by decide) l m 1 hdyn
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hp_eq : p = ![-5, 3, -1] := by
    ext i
    fin_cases i <;>
      (simp only [p, d, l, m, generalSolP_apply, generalRawP_apply, generalRawQ_apply,
        generalCubicA₁_apply, generalCubicA₂_apply, generalMu_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       decide)
  have hq_eq : q = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [q, d, l, m]
  refine ⟨?_, hphys.1, hphys.2.1, ⟨hp_eq, hq_eq⟩, by simp [d, l, m], ?_, ?_, ?_⟩
  · ext i; simp only [M, chiralMultipletOfReps_dimSM]; exact congrFun hdim_eq i
  · rw [isGenericOperatorNeutral_iff, hp_eq, hq_eq]
    constructor <;> decide
  · simp only [Fin.isValue, Nat.reduceSub, Fin.zero_eta, generalOperatorJ_apply, Fin.mk_one,
      Nat.add_one_sub_one, Fin.reduceFinMk, dynkinDet_apply, Fin.val_eq_zero]
    decide
  · simp only [Fin.isValue, Nat.reduceSub, Fin.zero_eta, generalOperatorJ_apply, Fin.mk_one,
      Nat.add_one_sub_one, Fin.reduceFinMk, dynkinDet_apply, Fin.val_eq_zero]
    decide

/-! ### Note 5: Sections 3.2.2 & 3.3 `A_1 = 0` ruling and non-constant vectorlike locus -/

/-- Counterexample and sharp repair for Sections 3.2.2 & 3.3 (lines 333, 350, 366): for
`G = SU(3)` (`suFundRep 3`) and `G_SM = SU(3)` with `(3, 3, 3)` (`d = ![3, 3, 3]`, `T = ![1, 1,
1]`):
- the genuine chiral (`p_i + q_i ≠ 0`) anomaly-free assignment `p = ![2, -1, 1]`,
  `q = ![1, -1, -2]` satisfies `∑ d_i (p_i^2 - q_i^2) = 0`, cannot be produced by
  `generalSolP` / `generalSolQ` for any `(l, m, n)`, and lies on the `A_1 = A_2 = 0` ruling locus
  realized by `generalRulingSolP` / `generalRulingSolQ` at `(k₁, k₂, n) = (0, 1, 1)`;
- the non-constant vectorlike (`p_i + q_i = 0`, `p_0 ≠ p_1`) anomaly-free assignment
  `p_vl = ![1, -1, 0]`, `q_vl = ![-1, 1, 0]` likewise cannot be produced by
  `generalSolP` / `generalSolQ` for any `(l, m, n)` (disproving the claim that `A_1 = 0` gives
  only constant multiples of `Π_0`), and is realized via `generalRulingSolP` /
  `generalRulingSolQ` at `(k₁, k₂, n) = (0, 1, 1)`. -/
theorem erratum5_sec322_sec33_ruling_counterexample :
    let ρSM := repTriple (suFundRep 3) (suFundRep 3) (suFundRep 3)
    let T : Fin 3 → ℤ := ![1, 1, 1]
    let d : Fin 3 → ℤ := ![3, 3, 3]
    let p : Fin 3 → ℤ := ![2, -1, 1]
    let q : Fin 3 → ℤ := ![1, -1, -2]
    let m : Fin 2 → ℤ := ![1, -1]
    let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
    let pv : Fin 3 → ℤ := ![1, -1, 0]
    let qv : Fin 3 → ℤ := ![-1, 1, 0]
    let mv : Fin 2 → ℤ := ![-1, 1]
    let Mv := chiralMultipletOfReps (suFundRep 3) 1 ρSM T pv qv
    M.dimSM = d ∧ IsGaugeAnomalyFree M ∧
    (∀ x y : LieAlgebra.Unitary.su (Fin 3), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 3, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    (∀ i : Fin 3, p i + q i ≠ 0) ∧
    (¬ ∃ l m' n, generalSolP d (by omega : 0 < 3) l m' n = p ∧
      generalSolQ d (by omega : 0 < 3) l m' n = q) ∧
    (IsGeneralRulingDir d (by omega : 0 < 3) p m ∧
      generalRulingSolP d (by omega : 0 < 3) p m 0 1 1 = p ∧
      generalRulingSolQ d (by omega : 0 < 3) p m 0 1 1 = q) ∧
    Mv.dimSM = d ∧ IsGaugeAnomalyFree Mv ∧
    (∀ x y : LieAlgebra.Unitary.su (Fin 3), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 3, ((pv i + qv i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    pv 0 ≠ pv 1 ∧
    (¬ ∃ l m' n, generalSolP d (by omega : 0 < 3) l m' n = pv ∧
      generalSolQ d (by omega : 0 < 3) l m' n = qv) ∧
    (IsGeneralRulingDir d (by omega : 0 < 3) pv mv ∧
      generalRulingSolP d (by omega : 0 < 3) pv mv 0 1 1 = pv ∧
      generalRulingSolQ d (by omega : 0 < 3) pv mv 0 1 1 = qv) := by
  intro ρSM T d p q m M pv qv mv Mv
  have hdim_eq : (fun i : Fin 3 ↦ (repDim (ρSM i) : ℤ)) = d := by
    ext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      change (repDim (suFundRep 3) : ℤ) = 3; rw [repDim_suFundRep]; norm_num
  have hT_vec : ∀ i : Fin 3, HasDynkinIndex (ρSM i) (suFundTraceForm 3) (T i)
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => hasDynkinIndex_suFundRep 3
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) T p q := by
    rw [hdim_eq, isAnomalyCancelled_def]
    simp [Fin.sum_univ_three, d, T, p, q]
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hcan_v : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) T pv qv := by
    rw [hdim_eq, isAnomalyCancelled_def]
    simp [Fin.sum_univ_three, d, T, pv, qv]
  have hphys_v := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan_v
  have hsq : ∑ i : Fin 3, d i * (p i ^ 2 - q i ^ 2) = 0 := by
    simp [Fin.sum_univ_three, d, p, q]
  have hno := generalSol_weighted_sq_diff_ne_zero d p q (by omega) hsq ⟨0, 0, Or.inl (by decide)⟩
  have hsq_v : ∑ i : Fin 3, d i * (pv i ^ 2 - qv i ^ 2) = 0 := by
    simp [Fin.sum_univ_three, d, pv, qv]
  have hno_v :=
    generalSol_weighted_sq_diff_ne_zero d pv qv (by omega) hsq_v ⟨0, 1, Or.inr (by decide)⟩
  have hrul : IsGeneralRulingDir d (by omega : 0 < 3) p m := by
    rw [isGeneralRulingDir_iff]
    constructor <;> simp [Fin.sum_univ_two, d, p, m]
  have hrul_v : IsGeneralRulingDir d (by omega : 0 < 3) pv mv := by
    rw [isGeneralRulingDir_iff]
    constructor <;> simp [Fin.sum_univ_two, d, pv, mv]
  refine ⟨?_, hphys.1, hphys.2.1, fun i ↦ by fin_cases i <;> decide, hno,
    ⟨hrul, ?_, ?_⟩, ?_, hphys_v.1, hphys_v.2.1, by decide, hno_v, ⟨hrul_v, ?_, ?_⟩⟩
  · ext i; simp only [M, chiralMultipletOfReps_dimSM]; exact congrFun hdim_eq i
  · ext i
    fin_cases i <;>
      (simp only [d, p, m, generalRulingSolP_apply, generalRulingRawP_apply,
        generalRulingRawQ_apply, generalRulingMu_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Int.reduceNeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       decide)
  · ext i
    fin_cases i <;>
      (simp only [d, p, q, m, generalRulingSolQ_apply, generalRulingRawP_apply,
        generalRulingRawQ_apply, generalRulingMu_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Int.reduceNeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       decide)
  · ext i; simp only [Mv, chiralMultipletOfReps_dimSM]; exact congrFun hdim_eq i
  · ext i
    fin_cases i <;>
      (simp only [d, pv, mv, generalRulingSolP_apply, generalRulingRawP_apply,
        generalRulingRawQ_apply, generalRulingMu_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Int.reduceNeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       decide)
  · ext i
    fin_cases i <;>
      (simp only [d, pv, qv, mv, generalRulingSolQ_apply, generalRulingRawP_apply,
        generalRulingRawQ_apply, generalRulingMu_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Int.reduceNeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       decide)

end Papers.arxiv_2205_03428
