module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.CoherenceBounds
public import Papers.arxiv_2201_00980.ContinuousWelch

/-!
# Open Questions on Measure-Space Classification and Continuous Banach Coherence Bounds

Formalization of Section 4 Question 4.8 (measure-space classification for continuous Banach Welch
bounds) and Question 4.11 (continuous Banach-space analogues of the Bukh–Cox, Orthoplex/Rankin,
Levenstein, and Exponential coherence bounds) from K. Mahesh Krishna, *Discrete and Continuous
Welch Bounds for Banach Spaces with Applications* (`arXiv:2201.00980`).

## Main declarations

- Question 4.8: `ContinuousWelchMeasureSpaceClassification`.
- Question 4.11(i)–(iv): `HasContinuousBanachBukhCoxBound`, `HasContinuousBanachOrthoplexBound`,
  `HasContinuousBanachLevensteinBound`, `HasContinuousBanachExponentialBound`,
  `HasContinuousBanachCoherenceLowerBound`.

## Source correspondence

- `WELCH.tex` Section 4: Question 4.8 (lines 1054–1056) and Question 4.11 (lines 1123–1131).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2201_00980

/-! ### Question 4.8: Measure-space classification for continuous Banach Welch bounds -/

section Question4_8

/-- Open question (Question 4.8): whether the validity of the higher-order continuous Banach Welch
integral inequality on a measurable space `(Ω, μ)` for all finite-dimensional Banach spaces `X`
characterizes a structural class of measures (such as `SigmaFinite μ`). -/
def ContinuousWelchMeasureSpaceClassification.{u, v, w} : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω),
    MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
    (∀ (𝕜 : Type v) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [FiniteDimensional 𝕜 X] (m : ℕ),
        0 < Module.finrank 𝕜 X →
        ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
          IsLinContinuousBesselFamily μ
            (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m) →
          Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m) (μ.prod μ) →
          IsDiagNonnegSpec
            (linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m)
              (fun α ↦ symTensorPow (τ α) m)) →
          (RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
              (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≤
            RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ))) →
    SigmaFinite μ

theorem continuousWelchMeasureSpaceClassification_def.{u, v, w} :
    ContinuousWelchMeasureSpaceClassification.{u, v, w} =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω),
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        (∀ (𝕜 : Type v) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
            [FiniteDimensional 𝕜 X] (m : ℕ),
            0 < Module.finrank 𝕜 X →
            ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
              IsLinContinuousBesselFamily μ
                (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m) →
              Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m) (μ.prod μ) →
              IsDiagNonnegSpec
                (linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m)
                  (fun α ↦ symTensorPow (τ α) m)) →
              (RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
                  (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≤
                RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ))) →
        SigmaFinite μ := by
  rfl

theorem continuousWelchMeasureSpaceClassification_iff.{u, v, w} :
    ContinuousWelchMeasureSpaceClassification.{u, v, w} ↔
      ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω),
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        (∀ (𝕜 : Type v) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
            [FiniteDimensional 𝕜 X] (m : ℕ),
            0 < Module.finrank 𝕜 X →
            ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
              IsLinContinuousBesselFamily μ
                (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m) →
              Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m) (μ.prod μ) →
              IsDiagNonnegSpec
                (linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m)
                  (fun α ↦ symTensorPow (τ α) m)) →
              (RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
                  (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≤
                RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ))) →
        SigmaFinite μ := by
  rfl

end Question4_8

/-! ### Question 4.11: Continuous coherence bounds for Banach spaces -/

section Question4_11

/-- Open question (Question 4.11(i)): whether there exists a continuous Bukh–Cox-type off-diagonal
coherence lower bound for unit-norm normalized continuous Bessel families with nonnegative
diagonalizable frame operator on `d`-dimensional Banach spaces (`(d : ℝ) < μ(Ω)`). -/
def HasContinuousBanachBukhCoxBound.{u, w} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∃ B : ℕ → ℝ → ℝ → ℝ, (∀ d : ℕ, 0 < d → ∀ M Δ : ℝ, (d : ℝ) < M → 0 ≤ Δ → 0 < B d M Δ) ∧
    ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
      MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
      (d : ℝ) < μ.real Set.univ →
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
          IsContinuousBesselFamily μ f τ →
          (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
          Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
          IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
          B d (μ.real Set.univ) ((μ.prod μ).real (Set.diagonal Ω)) ≤
            continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)

theorem hasContinuousBanachBukhCoxBound_def.{u, w} (𝕜 : Type*) [RCLike 𝕜] :
    HasContinuousBanachBukhCoxBound.{u, w} 𝕜 =
      ∃ B : ℕ → ℝ → ℝ → ℝ, (∀ d : ℕ, 0 < d → ∀ M Δ : ℝ, (d : ℝ) < M → 0 ≤ Δ → 0 < B d M Δ) ∧
        ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
          MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
          (d : ℝ) < μ.real Set.univ →
          ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
            Module.finrank 𝕜 X = d →
            ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
              IsContinuousBesselFamily μ f τ →
              (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
              Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
              IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
              B d (μ.real Set.univ) ((μ.prod μ).real (Set.diagonal Ω)) ≤
                continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

@[simp, grind =]
theorem hasContinuousBanachBukhCoxBound_iff.{u, w} {𝕜 : Type*} [RCLike 𝕜] :
    HasContinuousBanachBukhCoxBound.{u, w} 𝕜 ↔
      ∃ B : ℕ → ℝ → ℝ → ℝ, (∀ d : ℕ, 0 < d → ∀ M Δ : ℝ, (d : ℝ) < M → 0 ≤ Δ → 0 < B d M Δ) ∧
        ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
          MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
          (d : ℝ) < μ.real Set.univ →
          ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
            Module.finrank 𝕜 X = d →
            ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
              IsContinuousBesselFamily μ f τ →
              (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
              Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
              IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
              B d (μ.real Set.univ) ((μ.prod μ).real (Set.diagonal Ω)) ≤
                continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

/-- Open question (Question 4.11(ii)): whether the continuous Orthoplex/Rankin coherence lower bound
`1 / √d` holds for unit-norm normalized continuous Bessel families on `d`-dimensional Banach spaces
whenever `(Z(d, 𝕜) : ℝ) < μ(Ω)` and `(μ × μ)(Δ) ≤ μ(Ω)`. -/
def HasContinuousBanachOrthoplexBound.{u, w} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
    MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
    (InnerProductSpace.gerzonBound 𝕜 d : ℝ) < μ.real Set.univ →
    (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
      Module.finrank 𝕜 X = d →
      ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
        IsContinuousBesselFamily μ f τ →
        (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
        Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
        IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
        1 / Real.sqrt (d : ℝ) ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)

theorem hasContinuousBanachOrthoplexBound_def.{u, w} (𝕜 : Type*) [RCLike 𝕜] :
    HasContinuousBanachOrthoplexBound.{u, w} 𝕜 =
      ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        (InnerProductSpace.gerzonBound 𝕜 d : ℝ) < μ.real Set.univ →
        (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
        ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
          Module.finrank 𝕜 X = d →
          ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
            IsContinuousBesselFamily μ f τ →
            (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
            Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
            IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
            1 / Real.sqrt (d : ℝ) ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

@[simp, grind =]
theorem hasContinuousBanachOrthoplexBound_iff.{u, w} {𝕜 : Type*} [RCLike 𝕜] :
    HasContinuousBanachOrthoplexBound.{u, w} 𝕜 ↔
      ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        (InnerProductSpace.gerzonBound 𝕜 d : ℝ) < μ.real Set.univ →
        (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
        ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
          Module.finrank 𝕜 X = d →
          ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
            IsContinuousBesselFamily μ f τ →
            (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
            Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
            IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
            1 / Real.sqrt (d : ℝ) ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

/-- Open question (Question 4.11(iii)): whether the continuous Levenstein coherence lower bound
holds for unit-norm normalized continuous Bessel families on `d`-dimensional Banach spaces whenever
`(Z(d, 𝕜) : ℝ) < μ(Ω)` and `(μ × μ)(Δ) ≤ μ(Ω)`. -/
def HasContinuousBanachLevensteinBound.{u, w} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
    MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
    (InnerProductSpace.gerzonBound 𝕜 d : ℝ) < μ.real Set.univ →
    (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
      Module.finrank 𝕜 X = d →
      ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
        IsContinuousBesselFamily μ f τ →
        (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
        Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
        IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
        let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
        let M : ℝ := μ.real Set.univ
        Real.sqrt ((M * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
            ((M - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
          continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)

theorem hasContinuousBanachLevensteinBound_def.{u, w} (𝕜 : Type*) [RCLike 𝕜] :
    HasContinuousBanachLevensteinBound.{u, w} 𝕜 =
      ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        (InnerProductSpace.gerzonBound 𝕜 d : ℝ) < μ.real Set.univ →
        (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
        ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
          Module.finrank 𝕜 X = d →
          ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
            IsContinuousBesselFamily μ f τ →
            (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
            Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
            IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
            let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
            let M : ℝ := μ.real Set.univ
            Real.sqrt ((M * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
                ((M - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
              continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

@[simp, grind =]
theorem hasContinuousBanachLevensteinBound_iff.{u, w} {𝕜 : Type*} [RCLike 𝕜] :
    HasContinuousBanachLevensteinBound.{u, w} 𝕜 ↔
      ∀ {d : ℕ} (_hd : 0 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        (InnerProductSpace.gerzonBound 𝕜 d : ℝ) < μ.real Set.univ →
        (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
        ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
          Module.finrank 𝕜 X = d →
          ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
            IsContinuousBesselFamily μ f τ →
            (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
            Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
            IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
            let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
            let M : ℝ := μ.real Set.univ
            Real.sqrt ((M * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
                ((M - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
              continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

/-- Open question (Question 4.11(iv)): whether the continuous Exponential coherence lower bound
`1 - 2 * μ(Ω) ^ (-1 / (d - 1))` holds for unit-norm normalized continuous Bessel families on
`d`-dimensional Banach spaces (`1 < d`, `1 < μ(Ω)`, `(μ × μ)(Δ) ≤ μ(Ω)`). -/
def HasContinuousBanachExponentialBound.{u, w} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d : ℕ} (_hd : 1 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
    MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
    1 < μ.real Set.univ → (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
      Module.finrank 𝕜 X = d →
      ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
        IsContinuousBesselFamily μ f τ →
        (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
        Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
        IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
        1 - 2 * (μ.real Set.univ) ^ (-1 / ((d : ℝ) - 1)) ≤
          continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)

theorem hasContinuousBanachExponentialBound_def.{u, w} (𝕜 : Type*) [RCLike 𝕜] :
    HasContinuousBanachExponentialBound.{u, w} 𝕜 =
      ∀ {d : ℕ} (_hd : 1 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        1 < μ.real Set.univ → (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
        ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
          Module.finrank 𝕜 X = d →
          ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
            IsContinuousBesselFamily μ f τ →
            (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
            Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
            IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
            1 - 2 * (μ.real Set.univ) ^ (-1 / ((d : ℝ) - 1)) ≤
              continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

@[simp, grind =]
theorem hasContinuousBanachExponentialBound_iff.{u, w} {𝕜 : Type*} [RCLike 𝕜] :
    HasContinuousBanachExponentialBound.{u, w} 𝕜 ↔
      ∀ {d : ℕ} (_hd : 1 < d) (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ],
        MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
        1 < μ.real Set.univ → (μ.prod μ).real (Set.diagonal Ω) ≤ μ.real Set.univ →
        ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
          Module.finrank 𝕜 X = d →
          ∀ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
            IsContinuousBesselFamily μ f τ →
            (∀ α, ‖f α‖ = 1) → (∀ α, ‖τ α‖ = 1) → (∀ α, f α (τ α) = 1) →
            Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
            IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
            1 - 2 * (μ.real Set.univ) ^ (-1 / ((d : ℝ) - 1)) ≤
              continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rfl

/-- Open question (Question 4.11): whether continuous Banach-space versions of all four coherence
lower bounds of Theorem 2.15 (Bukh–Cox, Orthoplex/Rankin, Levenstein, and Exponential) hold
simultaneously over `𝕜`. -/
def HasContinuousBanachCoherenceLowerBound.{u, w} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  HasContinuousBanachBukhCoxBound.{u, w} 𝕜 ∧
    HasContinuousBanachOrthoplexBound.{u, w} 𝕜 ∧
    HasContinuousBanachLevensteinBound.{u, w} 𝕜 ∧
    HasContinuousBanachExponentialBound.{u, w} 𝕜

theorem hasContinuousBanachCoherenceLowerBound_def.{u, w} (𝕜 : Type*) [RCLike 𝕜] :
    HasContinuousBanachCoherenceLowerBound.{u, w} 𝕜 =
      (HasContinuousBanachBukhCoxBound.{u, w} 𝕜 ∧
        HasContinuousBanachOrthoplexBound.{u, w} 𝕜 ∧
        HasContinuousBanachLevensteinBound.{u, w} 𝕜 ∧
        HasContinuousBanachExponentialBound.{u, w} 𝕜) := by
  rfl

@[simp, grind =]
theorem hasContinuousBanachCoherenceLowerBound_iff.{u, w} {𝕜 : Type*} [RCLike 𝕜] :
    HasContinuousBanachCoherenceLowerBound.{u, w} 𝕜 ↔
      HasContinuousBanachBukhCoxBound.{u, w} 𝕜 ∧
        HasContinuousBanachOrthoplexBound.{u, w} 𝕜 ∧
        HasContinuousBanachLevensteinBound.{u, w} 𝕜 ∧
        HasContinuousBanachExponentialBound.{u, w} 𝕜 := by
  rfl

end Question4_11

end Papers.arxiv_2201_00980
