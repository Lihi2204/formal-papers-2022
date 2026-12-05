module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.BrownianMeanderUniqueness
public import Papers.arxiv_2210_08543.ErgodicFrequencies

/-!
# Classification of Ergodic Lattice-Central Measures on `Fin 2` (`arXiv:2210.08543`)

Lean 4 formalization of the complete classification and exhaustion of the absolute for ergodic
lattice-central probability measures on `ℕ → Fin 2` in Section 3.2 of A. M. Vershik,
*One-dimensional central measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, before `\end{document}`), under standard Lean axioms,
without assuming `HasEmpiricalFreqs`.

Every tail-ergodic lattice-central probability measure `μ` on `ℕ → Fin 2` satisfies
`1 / 2 ≤ empiricalFreq μ 1` and is either Pitman's discrete Brownian meander `meanderMeasure`
(when `empiricalFreq μ 1 = 1 / 2`, equivalently whenever `empiricalFreq μ` fails `AgreesWithOrder`,
fails injectivity, or differs from every conditioned Bernoulli measure) or
`latticeBernoulliMeasure hΛ` with `1 / 2 < Λ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open MeasureTheory

section BrownianMeanderClassification

private theorem empiricalFreq_fin2_sum_eq_one {μ : Measure (ℕ → Fin 2)}
    [IsProbabilityMeasure μ] (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ) :
    empiricalFreq μ 0 + empiricalFreq μ 1 = 1 := by
  simpa [Fin.sum_univ_two] using
    (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg).sum_eq_one

private theorem agreesWithOrder_fin2_of_half_lt {Λ : Fin 2 → ℝ} (hΛ : IsProbabilityVector Λ)
    (hgt : 1 / 2 < Λ 1) : AgreesWithOrder Λ := by
  rw [agreesWithOrder_fin2_iff]
  have hsum : Λ 0 + Λ 1 = 1 := by simpa [Fin.sum_univ_two] using hΛ.sum_eq_one
  linarith

/-- Any tail-ergodic lattice-central probability measure `μ` on `ℕ → Fin 2` has limiting empirical
frequency at least `1 / 2` on `1`. -/
theorem half_le_empiricalFreq_one_of_isLatticeCentral_isTailErgodic
    {μ : Measure (ℕ → Fin 2)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ) :
    1 / 2 ≤ empiricalFreq μ 1 := by
  have hle : empiricalFreq μ 0 ≤ empiricalFreq μ 1 :=
    le_of_lt_empiricalFreq_of_isOffsetLatticeCentral (k₀ := fun _ ↦ 0)
      (fun _ _ _ ↦ le_rfl) (isLatticeCentral_eq_offset_zero (Fin 2) μ ▸ hcent) herg
      (by decide : (0 : Fin 2) < 1)
  have hsum := empiricalFreq_fin2_sum_eq_one hcent herg
  linarith

/-- Any tail-ergodic lattice-central probability measure `μ` on `ℕ → Fin 2` whose empirical
frequencies do not strictly agree with the order equals `meanderMeasure`. -/
theorem eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_not_agreesWithOrder
    {μ : Measure (ℕ → Fin 2)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ)
    (hnord : ¬ AgreesWithOrder (empiricalFreq μ)) :
    μ = meanderMeasure := by
  rw [agreesWithOrder_fin2_iff] at hnord
  have hle : empiricalFreq μ 1 ≤ empiricalFreq μ 0 := not_lt.mp hnord
  have hge := half_le_empiricalFreq_one_of_isLatticeCentral_isTailErgodic hcent herg
  have hsum := empiricalFreq_fin2_sum_eq_one hcent herg
  exact eq_meanderMeasure_of_isLatticeCentral_isTailErgodic hcent herg (by linarith)

/-- Any tail-ergodic lattice-central probability measure `μ` on `ℕ → Fin 2` whose empirical
frequencies are not injective equals `meanderMeasure`. -/
theorem eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_not_injective
    {μ : Measure (ℕ → Fin 2)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ)
    (hninj : ¬ Function.Injective (empiricalFreq μ)) :
    μ = meanderMeasure := by
  have hnord : ¬ AgreesWithOrder (empiricalFreq μ) := by
    intro hord
    apply hninj
    have hlt : empiricalFreq μ 0 < empiricalFreq μ 1 :=
      (agreesWithOrder_fin2_iff (empiricalFreq μ)).mp hord
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hlt.ne
    · exact absurd hab hlt.ne'
    · rfl
  exact eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_not_agreesWithOrder hcent herg hnord

/-- Any tail-ergodic lattice-central probability measure `μ` on `ℕ → Fin 2` distinct from every
conditioned Bernoulli measure `latticeBernoulliMeasure hΛ` equals `meanderMeasure`. -/
theorem eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_ne_bernoulli
    {μ : Measure (ℕ → Fin 2)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ)
    (hne : ∀ (Λ : Fin 2 → ℝ) (hΛ : IsProbabilityVector Λ), μ ≠ latticeBernoulliMeasure hΛ) :
    μ = meanderMeasure := by
  by_cases hord : AgreesWithOrder (empiricalFreq μ)
  · exact absurd
      (eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic hcent herg hord)
      (hne (empiricalFreq μ) (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg))
  · exact
      eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_not_agreesWithOrder hcent herg hord

/-- Exhaustion of the absolute on `Fin 2`: a probability measure `μ` on `ℕ → Fin 2` is
lattice-central and tail ergodic if and only if it is either `meanderMeasure` or
`latticeBernoulliMeasure hΛ` for some probability vector `Λ` with `1 / 2 < Λ 1`. -/
theorem isLatticeCentral_and_isTailErgodic_fin2_iff
    (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ] :
    (IsLatticeCentral (Fin 2) μ ∧ IsTailErgodic μ) ↔
      μ = meanderMeasure ∨
        ∃ (Λ : Fin 2 → ℝ) (hΛ : IsProbabilityVector Λ),
          1 / 2 < Λ 1 ∧ μ = latticeBernoulliMeasure hΛ := by
  constructor
  · rintro ⟨hcent, herg⟩
    rcases eq_or_lt_of_le
        (half_le_empiricalFreq_one_of_isLatticeCentral_isTailErgodic hcent herg) with
      heq | hlt
    · exact Or.inl (eq_meanderMeasure_of_isLatticeCentral_isTailErgodic hcent herg heq.symm)
    · have hΛ := isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg
      exact Or.inr ⟨empiricalFreq μ, hΛ, hlt,
        eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic hcent herg
          (agreesWithOrder_fin2_of_half_lt hΛ hlt)⟩
  · rintro (rfl | ⟨Λ, hΛ, hgt, rfl⟩)
    · exact ⟨isLatticeCentral_meanderMeasure, isTailErgodic_meanderMeasure⟩
    · have hord := agreesWithOrder_fin2_of_half_lt hΛ hgt
      exact ⟨isLatticeCentral_latticeBernoulliMeasure hΛ hord,
        isTailErgodic_latticeBernoulliMeasure hΛ hord⟩

/-- Explicit classification of any tail-ergodic lattice-central probability measure `μ` on
`ℕ → Fin 2`: either `μ = meanderMeasure` with `empiricalFreq μ = fairFin2Freqs`, or
`1 / 2 < empiricalFreq μ 1` with `μ` equal to the conditioned Bernoulli measure for
`empiricalFreq μ`. -/
theorem existsUnique_classification_isLatticeCentral_isTailErgodic_fin2
    {μ : Measure (ℕ → Fin 2)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ) :
    (μ = meanderMeasure ∧ empiricalFreq μ = fairFin2Freqs) ∨
      (1 / 2 < empiricalFreq μ 1 ∧
        μ = latticeBernoulliMeasure
          (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg)) := by
  rcases eq_or_lt_of_le
      (half_le_empiricalFreq_one_of_isLatticeCentral_isTailErgodic hcent herg) with
    heq | hlt
  · have hμ : μ = meanderMeasure :=
      eq_meanderMeasure_of_isLatticeCentral_isTailErgodic hcent herg heq.symm
    refine Or.inl ⟨hμ, ?_⟩
    rw [hμ]
    exact empiricalFreq_eq_of_hasEmpiricalFreqs hasEmpiricalFreqs_meanderMeasure
  · exact Or.inr ⟨hlt, eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic hcent herg
      (agreesWithOrder_fin2_of_half_lt
        (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg) hlt)⟩

end BrownianMeanderClassification

end Papers.arxiv_2210_08543
