module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_05690.OperatorNormAndTrace
public import Papers.arxiv_2201_05690.OptimalRIE

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Compiled-Source Counterexamples on Genuine Carriers

This module constructs compiling counterexamples, on genuine carriers satisfying all standing and
local hypotheses of Florent Benaych-Georges, *"A short proof of Ledoit-Péché's RIE formula for
covariance matrices"* (`arXiv:2201.05690v2`), for the two compiled-source statement discrepancies
recorded in `README.md#formalization-notes`:

## Main declarations (in `Papers.arxiv_2201_05690`)

* `stieltjes_ratio_counterexample_repeated_eigenvalue`: rank-one sample covariance witness
  (`n = 3`, `T = 1`, `S = diag(1, 2, 3)` strictly positive definite, `E = sampleCovariance X =
  diag(1, 0, 0)`) showing that Equation (4) fails at repeated eigenvalues (`λ = 0` of
  multiplicity `2`), where the Radon–Nikodym ratio converges to the eigenspace average `5 / 2`
  rather than `u₁ᵀ S u₁ = 2`.
* `stieltjes_ratio_counterexample_nonsingular_sampleCovariance`: invertible sample covariance
  witness (`n = 2`, `T = 2`, `S = diag(2, 1)` strictly positive definite, `X = I₂`,
  `E = sampleCovariance X = (1 / 2) I₂` strictly positive definite), where the ratio converges to
  `3 / 2` rather than `u₀ᵀ S u₀ = 2`.
* `sampleCovariance_opNorm_ratio_counterexample`: vanishing-ratio counterexample
  (`n k = k + 1`, `T k = (k + 1) ^ 2`, `S k = I_{n k}` strictly positive definite) showing that
  Lemma 1.4 fails as stated without either replacing `q` by `q + 1` or assuming a
  positive lower bound `0 < c_q ≤ q`.

## Source correspondence

* `arXiv:2201.05690v2`, Section 1, Equation (4):
  `stieltjes_ratio_counterexample_repeated_eigenvalue`,
  `stieltjes_ratio_counterexample_nonsingular_sampleCovariance`.
* `arXiv:2201.05690v2`, Section 1, Lemma 1.4:
  `sampleCovariance_opNorm_ratio_counterexample`.

See `README.md#formalization-notes` for full mathematical discussion and repaired statements.
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti.Probability
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2201_05690

private lemma orthonormal_stdBasis (n : ℕ) :
    Orthonormal ℝ
      (fun k : Fin n ↦ WithLp.toLp 2 (fun i : Fin n ↦ if k = i then (1 : ℝ) else 0)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Counterexample to Equation (4) (`arXiv:2201.05690v2`, Section 1) when an empirical
eigenvalue has multiplicity `≥ 2`. Taking `n = 3`, `T = 1`, strictly positive-definite
`S = diag(1, 2, 3)`, and the rank-one sample `X = [1, 0, 0]ᵀ`, `E = sampleCovariance X = diag(1, 0,
0)` has repeated eigenvalue `λ₁ = λ₂ = 0` isolated by `ε = 1 / 2`, and the Stieltjes ratio
converges to the eigenspace average `5 / 2 ≠ 2 = u₁ᵀ S u₁`. -/
theorem stieltjes_ratio_counterexample_repeated_eigenvalue :
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i : Fin 3 ↦ (i : ℝ) + 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.sampleCovariance X
    let u : Fin 3 → Fin 3 → ℝ := fun k i ↦ if k = i then 1 else 0
    let lam : Fin 3 → ℝ := fun k ↦ if k = 0 then 1 else 0
    S.PosDef ∧
      Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) ∧
      (∀ k, E *ᵥ u k = lam k • u k) ∧
      (∀ j, lam j ∈ Set.Icc (lam 1 - (1 / 2 : ℝ)) (lam 1 + (1 / 2 : ℝ)) → lam j = lam 1) ∧
      Filter.Tendsto
        (fun η : ℝ ↦
          (∫ x in (lam 1 - (1 / 2 : ℝ))..(lam 1 + (1 / 2 : ℝ)),
            (empWeightedL 1 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
          (∫ x in (lam 1 - (1 / 2 : ℝ))..(lam 1 + (1 / 2 : ℝ)),
            (empStieltjesG 1 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
        (nhdsWithin 0 {0}ᶜ) (nhds (5 / 2 : ℝ)) ∧
      ¬ Filter.Tendsto
        (fun η : ℝ ↦
          (∫ x in (lam 1 - (1 / 2 : ℝ))..(lam 1 + (1 / 2 : ℝ)),
            (empWeightedL 1 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
          (∫ x in (lam 1 - (1 / 2 : ℝ))..(lam 1 + (1 / 2 : ℝ)),
            (empStieltjesG 1 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
        (nhdsWithin 0 {0}ᶜ) (nhds (u 1 ⬝ᵥ S *ᵥ u 1)) := by
  intro S X E u lam
  have hS_pd : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by positivity
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis 3
  have heig : ∀ k : Fin 3, E *ᵥ u k = lam k • u k := by
    intro k
    ext i
    fin_cases k <;> fin_cases i <;>
      simp [E, X, u, lam, Matrix.sampleCovariance_def, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hiso : ∀ j : Fin 3,
      lam j ∈ Set.Icc (lam 1 - (1 / 2 : ℝ)) (lam 1 + (1 / 2 : ℝ)) → lam j = lam 1 := by
    intro j hj
    fin_cases j
    · simp only [lam] at hj
      norm_num at hj
    · rfl
    · rfl
  have hlim := tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG
    (n := 3) (T := 1) one_pos S hu heig 1 (by norm_num : (0 : ℝ) < 1 / 2) hiso
  have hfilter : (Finset.univ.filter fun j : Fin 3 ↦ lam j = lam 1) = {1, 2} := by
    ext j
    fin_cases j <;> simp [lam]
  have hdot1 : u 1 ⬝ᵥ S *ᵥ u 1 = 2 := by
    simp [u, S, dotProduct, mulVec]
    norm_num
  have hdot2 : u 2 ⬝ᵥ S *ᵥ u 2 = 3 := by
    simp [u, S, dotProduct, mulVec]
    norm_num
  have hcard : (Finset.univ.filter fun j : Fin 3 ↦ lam j = lam 1).card = 2 := by
    rw [hfilter]
    decide
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ lam j = lam 1), u j ⬝ᵥ S *ᵥ u j = 5 := by
    rw [hfilter, Finset.sum_pair (by decide), hdot1, hdot2]
    norm_num
  rw [hcard, hsum] at hlim
  have hlim52 : Filter.Tendsto
      (fun η : ℝ ↦
        (∫ x in (lam 1 - (1 / 2 : ℝ))..(lam 1 + (1 / 2 : ℝ)),
          (empWeightedL 1 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in (lam 1 - (1 / 2 : ℝ))..(lam 1 + (1 / 2 : ℝ)),
          (empStieltjesG 1 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      (nhdsWithin 0 {0}ᶜ) (nhds (5 / 2 : ℝ)) := by
    simpa [show ((2 : ℝ)⁻¹ * 5 : ℝ) = 5 / 2 by norm_num] using hlim
  refine ⟨hS_pd, hu, heig, hiso, hlim52, fun hbad ↦ ?_⟩
  have heq : (5 / 2 : ℝ) = u 1 ⬝ᵥ S *ᵥ u 1 := tendsto_nhds_unique hlim52 hbad
  rw [hdot1] at heq
  norm_num at heq

/-- Nonsingular sample covariance counterexample to Equation (4) (`arXiv:2201.05690v2`,
Section 1) with `T ≥ n`: taking `n = 2`, `T = 2`, strictly positive-definite `S = diag(2, 1)`, and
`X = I₂`, the sample covariance `E = sampleCovariance X = (1 / 2) I₂` is strictly positive definite
with repeated eigenvalue `1 / 2`, yet the Stieltjes ratio converges to `3 / 2 ≠ 2 = u₀ᵀ S u₀`. -/
theorem stieltjes_ratio_counterexample_nonsingular_sampleCovariance :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.sampleCovariance X
    let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
    let lam : Fin 2 → ℝ := fun _ ↦ 1 / 2
    S.PosDef ∧ E.PosDef ∧
      Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) ∧
      (∀ k, E *ᵥ u k = lam k • u k) ∧
      (∀ j, lam j ∈ Set.Icc (lam 0 - (1 / 2 : ℝ)) (lam 0 + (1 / 2 : ℝ)) → lam j = lam 0) ∧
      Filter.Tendsto
        (fun η : ℝ ↦
          (∫ x in (lam 0 - (1 / 2 : ℝ))..(lam 0 + (1 / 2 : ℝ)),
            (empWeightedL 2 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
          (∫ x in (lam 0 - (1 / 2 : ℝ))..(lam 0 + (1 / 2 : ℝ)),
            (empStieltjesG 2 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
        (nhdsWithin 0 {0}ᶜ) (nhds (3 / 2 : ℝ)) ∧
      ¬ Filter.Tendsto
        (fun η : ℝ ↦
          (∫ x in (lam 0 - (1 / 2 : ℝ))..(lam 0 + (1 / 2 : ℝ)),
            (empWeightedL 2 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
          (∫ x in (lam 0 - (1 / 2 : ℝ))..(lam 0 + (1 / 2 : ℝ)),
            (empStieltjesG 2 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
        (nhdsWithin 0 {0}ᶜ) (nhds (u 0 ⬝ᵥ S *ᵥ u 0)) := by
  intro S X E u lam
  have hS_pd : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hE_eq : E = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, X, Matrix.sampleCovariance_def]
  have hE_pd : E.PosDef := by
    rw [hE_eq]
    exact Matrix.PosDef.one.smul (by positivity)
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis 2
  have heig : ∀ k : Fin 2, E *ᵥ u k = lam k • u k := by
    intro k
    rw [hE_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hiso : ∀ j : Fin 2,
      lam j ∈ Set.Icc (lam 0 - (1 / 2 : ℝ)) (lam 0 + (1 / 2 : ℝ)) → lam j = lam 0 := fun _ _ ↦ rfl
  have hlim := tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG
    (n := 2) (T := 2) (by decide) S hu heig 0 (by norm_num : (0 : ℝ) < 1 / 2) hiso
  have hfilter : (Finset.univ.filter fun j : Fin 2 ↦ lam j = lam 0) = Finset.univ := by
    ext j; simp [lam]
  have hdot0 : u 0 ⬝ᵥ S *ᵥ u 0 = 2 := by
    simp [u, S, dotProduct, mulVec]
  have hdot1 : u 1 ⬝ᵥ S *ᵥ u 1 = 1 := by
    simp [u, S, dotProduct, mulVec]
  rw [hfilter, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, hdot0, hdot1] at hlim
  have hlim32 : Filter.Tendsto
      (fun η : ℝ ↦
        (∫ x in (lam 0 - (1 / 2 : ℝ))..(lam 0 + (1 / 2 : ℝ)),
          (empWeightedL 2 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in (lam 0 - (1 / 2 : ℝ))..(lam 0 + (1 / 2 : ℝ)),
          (empStieltjesG 2 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      (nhdsWithin 0 {0}ᶜ) (nhds (3 / 2 : ℝ)) := by
    simpa [show ((2 : ℝ)⁻¹ * (2 + 1) : ℝ) = 3 / 2 by norm_num] using hlim
  refine ⟨hS_pd, hE_pd, hu, heig, hiso, hlim32, fun hbad ↦ ?_⟩
  have heq : (3 / 2 : ℝ) = u 0 ⬝ᵥ S *ᵥ u 0 := tendsto_nhds_unique hlim32 hbad
  rw [hdot0] at heq
  norm_num at heq

/-- Counterexample to Lemma 1.4 (`arXiv:2201.05690v2`, Section 1) in the
vanishing-ratio regime `n / T → 0`: with `n k = k + 1`, `T k = (k + 1) ^ 2`, strictly
positive-definite covariances `S k = I_{n k}` (with `‖S k‖ ≤ 1` and `0 < (S k).trace`), and
standard Gaussian data `Y ~ stdGaussianMatrix (n k) (T k)`, all standing hypotheses hold yet no
constant `C > 0` satisfies `‖sampleCovariance Y‖ ≤ (n k / T k) * ‖S k‖ * C` with probability
tending to `1`. -/
theorem sampleCovariance_opNorm_ratio_counterexample :
    ∃ (n T : ℕ → ℕ) (S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ),
      Tendsto n atTop atTop ∧
      Tendsto T atTop atTop ∧
      (∀ k, 0 < T k) ∧
      (∀ k, (S k).PosDef) ∧
      (∀ k, 0 < (S k).trace) ∧
      (∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq) ∧
      (∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS) ∧
      (∀ k, iIndepFun (fun (t : Fin (T k)) (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) i ↦ Y i t)
        (TauCeti.Probability.stdGaussianMatrix (n k) (T k))) ∧
      (∀ k t, HasLaw (fun (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) ↦
          WithLp.toLp 2 (fun i ↦ Y i t))
        (multivariateGaussian 0 (S k))
        (TauCeti.Probability.stdGaussianMatrix (n k) (T k))) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ Tendsto (fun k ↦
          (TauCeti.Probability.stdGaussianMatrix (n k) (T k)).real
            {Y | ‖Matrix.sampleCovariance Y‖ ≤ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C ∧
              (S k).trace / C ≤ (Matrix.sampleCovariance Y).trace}) atTop (𝓝 1) := by
  let n : ℕ → ℕ := fun k ↦ k + 1
  let T : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
  let S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ := fun _ ↦ 1
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat 1
  have hT : Tendsto T atTop atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by dsimp [T]; positivity
  have hS_pd : ∀ k, (S k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hS_tr_pos : ∀ k, 0 < (S k).trace := fun k ↦ by
    have hn_pos : 0 < n k := by dsimp [n]; positivity
    simpa [S] using Nat.cast_pos (α := ℝ).mpr hn_pos
  have hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq := ⟨1, fun k ↦ by
    dsimp [n, T]
    rw [div_le_one (by positivity)]
    push_cast
    nlinarith⟩
  have hS_bdd : ∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS := ⟨1, fun _ ↦ Matrix.l2_opNorm_one_le⟩
  have hcol_law (k : ℕ) (t : Fin (T k)) :
      HasLaw (fun Y : Matrix (Fin (n k)) (Fin (T k)) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t))
        (multivariateGaussian 0 (S k)) (stdGaussianMatrix (n k) (T k)) := by
    refine ⟨(WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply) |>.aemeasurable, ?_⟩
    rw [stdGaussianMatrix_def,
      map_col_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one t]
    have hz : (WithLp.toLp 2 fun _ : Fin (n k) ↦ (0 : ℝ)) = 0 := rfl
    simp [S, hz]
  have hcol_indep (k : ℕ) :
      iIndepFun (fun (t : Fin (T k)) (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) i ↦ Y i t)
        (stdGaussianMatrix (n k) (T k)) := by
    let e : (Σ _ : Fin (T k), Fin (n k)) ≃ Fin (n k) × Fin (T k) :=
      Equiv.sigmaEquivProd (Fin (T k)) (Fin (n k)) |>.trans (Equiv.prodComm _ _)
    let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin (n k) × Fin (T k) ↦ ℝ) e
    have hmp1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix (n k) (T k)
    have hmp2 := (measurePreserving_piCongrLeft (fun _ : Fin (n k) × Fin (T k) ↦ gaussianReal 0 1)
      e).symm ePi
    have hmp3 := TauCeti.measurePreserving_piCurry
      (fun (_ : Fin (T k)) (_ : Fin (n k)) ↦ gaussianReal 0 1)
    have hmp := (hmp3.comp hmp2).comp hmp1
    have hmarg (t : Fin (T k)) :
        HasLaw (fun (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) i ↦ Y i t)
          (Measure.pi fun _ : Fin (n k) ↦ gaussianReal 0 1) (stdGaussianMatrix (n k) (T k)) := by
      have hof : HasLaw (WithLp.ofLp (p := 2) (V := Fin (n k) → ℝ))
          (Measure.pi fun _ : Fin (n k) ↦ gaussianReal 0 1)
          (multivariateGaussian 0 (S k)) := by
        refine ⟨(WithLp.measurable_ofLp 2 _).aemeasurable, ?_⟩
        rw [show S k = 1 from rfl, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
          Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
        exact Measure.map_id
      exact hof.comp (hcol_law k t)
    exact (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hmp.hasLaw
  refine ⟨n, T, S, hn, hT, hT_pos, hS_pd, hS_tr_pos, hq_bdd, hS_bdd, hcol_indep, hcol_law, ?_⟩
  rintro ⟨C, hC_pos, hC_tendsto⟩
  have hq_zero : Tendsto (fun k ↦ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((n k : ℝ))⁻¹) * C) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
      simpa using hinv.mul_const C
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h1
    have hSk : ‖S k‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hnk_pos : (0 : ℝ) < n k := by dsimp [n]; positivity
    have hq_eq : (n k : ℝ) / (T k : ℝ) = (n k : ℝ)⁻¹ := by
      dsimp [n, T]; push_cast; field_simp
    rw [hq_eq]
    calc (n k : ℝ)⁻¹ * ‖S k‖ * C ≤ (n k : ℝ)⁻¹ * 1 * C := by gcongr
      _ = (n k : ℝ)⁻¹ * C := by ring
  have hev_lt : ∀ᶠ k in atTop, ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C < 1 / 2 :=
    hq_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hprob_le : ∀ᶠ k in atTop,
      (stdGaussianMatrix (n k) (T k)).real
        {Y | ‖Matrix.sampleCovariance Y‖ ≤ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C ∧
          (S k).trace / C ≤ (Matrix.sampleCovariance Y).trace} ≤ 8 / (T k : ℝ) := by
    filter_upwards [hev_lt] with k hk_lt
    refine (measureReal_mono fun Y hY ↦ ?_).trans
      (measureReal_trace_sampleCovariance_lt_half_le (hT_pos k) (hS_pd k).posSemidef
        (hcol_indep k) (hcol_law k))
    simp only [Set.mem_ofPred_eq] at hY ⊢
    have hnorm_lt : ‖Matrix.sampleCovariance Y‖ < 1 / 2 := hY.1.trans_lt hk_lt
    have htr_le_norm : (Matrix.sampleCovariance Y).trace ≤
        (n k : ℝ) * ‖Matrix.sampleCovariance Y‖ := by
      have hpsd_sc := (Matrix.posSemidef_sampleCovariance Y).trace_nonneg
      have h := Matrix.norm_trace_le_card_mul_l2_opNorm (Matrix.sampleCovariance Y)
      rw [Fintype.card_fin, Real.norm_of_nonneg hpsd_sc] at h
      exact h
    have hStr : (S k).trace = (n k : ℝ) := by simp [S]
    have hnk_pos : (0 : ℝ) < n k := by dsimp [n]; positivity
    rw [hStr]
    nlinarith
  have h8T : Tendsto (fun k ↦ 8 / (T k : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((T k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hT)
    simpa [div_eq_mul_inv] using hinv.const_mul (8 : ℝ)
  have hle_lim : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hC_tendsto h8T hprob_le
  linarith

end Papers.arxiv_2201_05690
