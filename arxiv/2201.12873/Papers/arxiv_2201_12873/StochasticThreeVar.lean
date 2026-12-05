module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2201_12873.BrownianTail
public import Papers.arxiv_2201_12873.Defs
public import Papers.arxiv_2201_12873.PrismGlobalODE
public import Papers.arxiv_2201_12873.ThreeVarEquilibria
public import Papers.arxiv_2201_12873.VectorAdditiveSDE

import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Strong Well-Posedness of the Three-Variable Stochastic Ethnogenesis System

Formalization of Section 4 (equations `(10)`–`(11)` and Lemma `l1`) and the Appendix strong
existence and uniqueness proof (`Gumilev9.tex`, lines 245–313 and 488–670) of Piunovskiy and
Vasiev, *"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`), under standard Lean axioms:

1. **Diagonal diffusion matrix and additive noise driver**: `threeVarSigma` and `diagNoisePath`
   encoding `Ξ W(t, ω) = (σ₁ W₁(t, ω), σ₂ W₂(t, ω), σ₃ W₃(t, ω))` (`Gumilev9.tex`, lines 267–269,
   492–494).
2. **Radially truncated SDE `(14)`/`(15)`**: `isUniformVectorDrift_truncatedLogThreeVarField`,
   `truncatedLogThreeVarSDESolution`, `existsUnique_truncatedLogThreeVarSDE`, and
   `adapted_truncatedLogThreeVarSDESolution` establishing global strong existence, pathwise
   uniqueness, and `(ℱ_t)`-adaptedness for each prism truncation `V^i` (`Gumilev9.tex`, lines
   419–429, 488–498).
3. **Prism-exit barrier, Step 2 exit probability bound, and unconditional pathwise well-posedness**:
   * `mem_logPrism_succ_of_oscillation_lt`: deterministic/pathwise prism-barrier estimate showing
     that if `σ_j (w_j(t₂) - w_j(t₁)) < k` on `[0, T]`, then `V¹` never leaves `Π₁` on `[0, T]`
     (`Gumilev9.tex`, lines 608–637).
   * `exists_prismSequence_exit_prob_lt_one`: Step 2 stochastic prism-exit bound showing that for
     any `τ > 0` and `σ₁, σ₂, σ₃ > 0`, there exist `k > 0` and an expanding prism sequence
     `(Π_i)_{i ≥ 0}` such that `P {ω | ∃ t ∈ [0, τ], V¹(t, ω) ∉ Π₁} < 1` (`Gumilev9.tex`,
     lines 569–648).
   * `existsUnique_pathwise_logThreeVarSDE`, `logThreeVarSDESolution`, and
     `adapted_logThreeVarSDESolution`: unconditional pathwise existence, uniqueness, continuity, and
     `(ℱ_t)`-adaptedness on `[0, ∞)` for the logarithmic SDE `(10)` (`Gumilev9.tex`, lines 650–670).
4. **Lemma 4.1 and multiplicative-noise SDE `(11)`**:
   * `existsUnique_logThreeVarSDE`: global strong existence, pathwise uniqueness, and
     `(ℱ_t)`-adaptedness on `[0, ∞)` for the logarithmic additive-noise SDE `(10)` (`Gumilev9.tex`,
     Lemma `l1`, lines 292–294).
   * `expLogThreeVarSDESolution`, `expLogThreeVarSDE_pos_and_adapted`,
     `expLogThreeVarSDE_isMultiLocalItoProcess`, `expLogThreeVarSDE_solvesVecItoSDE`,
     `expLogThreeVarSDE_unique_solvesVecItoSDE`, `exists_indist_unique_threeVarItoSDE`, and
     `expLogThreeVarSDE_unique_isMultiLocalItoProcess`: strict positivity, continuity,
     `(ℱ_t)`-adaptedness, Itô SDE `(11)`, and direct indistinguishability
     uniqueness (with no a priori positivity hypothesis) both on arbitrary filtered probability
     spaces `(Ω, ℱ, P)` and on `MultiWienerSpace (Fin 3)`.

## Main declarations

* `Papers.arxiv_2201_12873.threeVarSigma`, `Papers.arxiv_2201_12873.diagNoisePath`:
  three-variable noise amplitude vector and diagonal noise driver.
* `Papers.arxiv_2201_12873.isUniformVectorDrift_truncatedLogThreeVarField`,
  `Papers.arxiv_2201_12873.truncatedLogThreeVarSDESolution`,
  `Papers.arxiv_2201_12873.existsUnique_truncatedLogThreeVarSDE`,
  `Papers.arxiv_2201_12873.adapted_truncatedLogThreeVarSDESolution`: well-posedness and
  adaptedness of the radially truncated SDE `(15)`.
* `Papers.arxiv_2201_12873.mem_logPrism_succ_of_oscillation_lt`,
  `Papers.arxiv_2201_12873.exists_prismSequence_exit_prob_lt_one`: pathwise prism-barrier lemma
  and Step 2 stochastic exit probability bound `< 1`.
* `Papers.arxiv_2201_12873.existsUnique_pathwise_logThreeVarSDE`,
  `Papers.arxiv_2201_12873.logThreeVarSDESolution`,
  `Papers.arxiv_2201_12873.adapted_logThreeVarSDESolution`: global pathwise solution operator
  and adaptedness for eq. `(10)`.
* `Papers.arxiv_2201_12873.existsUnique_logThreeVarSDE`,
  `Papers.arxiv_2201_12873.expLogThreeVarSDESolution`,
  `Papers.arxiv_2201_12873.expLogThreeVarSDE_pos_and_adapted`,
  `Papers.arxiv_2201_12873.expLogThreeVarSDE_isMultiLocalItoProcess`,
  `Papers.arxiv_2201_12873.expLogThreeVarSDE_solvesVecItoSDE`,
  `Papers.arxiv_2201_12873.expLogThreeVarSDE_unique_solvesVecItoSDE`,
  `Papers.arxiv_2201_12873.exists_indist_unique_threeVarItoSDE`,
  `expLogThreeVarSDE_unique_isMultiLocalItoProcess`: Lemma 4.1 for eqs. `(10)` and `(11)`,
  including general-space and
  `MultiWienerSpace (Fin 3)` existence and direct uniqueness.

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Equations `(10)`–`(11)` and Lemma `l1` (lines 264–294): `threeVarSigma`, `diagNoisePath`,
    `existsUnique_logThreeVarSDE`, `expLogThreeVarSDESolution`,
    `expLogThreeVarSDE_pos_and_adapted`, `expLogThreeVarSDE_isMultiLocalItoProcess`,
    `expLogThreeVarSDE_solvesVecItoSDE`, `expLogThreeVarSDE_unique_solvesVecItoSDE`,
    `exists_indist_unique_threeVarItoSDE`, `expLogThreeVarSDE_unique_isMultiLocalItoProcess`.
  * Truncated SDE `(15)` (lines 488–498): `isUniformVectorDrift_truncatedLogThreeVarField`,
    `truncatedLogThreeVarSDESolution`, `existsUnique_truncatedLogThreeVarSDE`,
    `adapted_truncatedLogThreeVarSDESolution`.
  * Step 2 exit probability estimate and global extension (lines 569–670):
    `mem_logPrism_succ_of_oscillation_lt`, `exists_prismSequence_exit_prob_lt_one`,
    `existsUnique_pathwise_logThreeVarSDE`, `logThreeVarSDESolution`,
    `adapted_logThreeVarSDESolution`.

## Formalization notes

See `Papers/arxiv_2201_12873/README.md` (`## Formalization Notes`) for the placement of the Itô
correction `\sigma_i^2 / 2` in equation `(11)` (, lines 280–282 of `Gumilev9.tex`),
where applying Itô's formula to `X_i = e^{V_i}` in `(10)` (, lines 267–269) yields
drift `X_i (\gamma_i B_i(X) + \sigma_i^2 / 2)` rather than `\gamma_i X_i (B_i(X) + \sigma_i^2 /
2)` (agreeing when `\gamma_i = 1`). `expLogThreeVarSDE_isMultiLocalItoProcess`,
`expLogThreeVarSDE_solvesVecItoSDE`, `expLogThreeVarSDE_unique_solvesVecItoSDE`,
`exists_indist_unique_threeVarItoSDE`, and `expLogThreeVarSDE_unique_isMultiLocalItoProcess`
formalize this exact Itô drift.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### 1. Noise Diffusion Vector and Diagonal Noise Driver
(`Gumilev9.tex`, lines 267–269, 492–494) -/

section NoiseDriver

/-- Three-variable noise amplitude vector `![σ₁, σ₂, σ₃]` (`Gumilev9.tex`, lines 267–269, 493). -/
@[expose] def threeVarSigma (σ₁ σ₂ σ₃ : ℝ) : Fin 3 → ℝ :=
  ![σ₁, σ₂, σ₃]

/-- Definitional unfolding of `threeVarSigma`. -/
theorem threeVarSigma_def (σ₁ σ₂ σ₃ : ℝ) :
    threeVarSigma σ₁ σ₂ σ₃ = ![σ₁, σ₂, σ₃] := rfl

@[simp]
theorem threeVarSigma_zero (σ₁ σ₂ σ₃ : ℝ) : threeVarSigma σ₁ σ₂ σ₃ 0 = σ₁ := rfl

@[simp]
theorem threeVarSigma_one (σ₁ σ₂ σ₃ : ℝ) : threeVarSigma σ₁ σ₂ σ₃ 1 = σ₂ := rfl

@[simp]
theorem threeVarSigma_two (σ₁ σ₂ σ₃ : ℝ) : threeVarSigma σ₁ σ₂ σ₃ 2 = σ₃ := rfl

/-- Coordinatewise positivity of `threeVarSigma σ₁ σ₂ σ₃` is equivalent to
`0 < σ₁ ∧ 0 < σ₂ ∧ 0 < σ₃` (`Gumilev9.tex`, line 274). -/
theorem threeVarSigma_pos_iff {σ₁ σ₂ σ₃ : ℝ} :
    (∀ i : Fin 3, 0 < threeVarSigma σ₁ σ₂ σ₃ i) ↔ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < σ₃ := by
  simp [Fin.forall_fin_succ]

/-- Diagonal multiplicative scaling `(Ξ w)(t)_i = σ_i w_i(t)` of a three-dimensional driving path
`w : ℝ≥0 → Fin 3 → ℝ` (`Gumilev9.tex`, line 490). -/
@[expose] def diagNoisePath (σ : Fin 3 → ℝ) (w : ℝ≥0 → Fin 3 → ℝ) (t : ℝ≥0) (i : Fin 3) : ℝ :=
  σ i * w t i

/-- Definitional unfolding of `diagNoisePath`. -/
theorem diagNoisePath_def (σ : Fin 3 → ℝ) (w : ℝ≥0 → Fin 3 → ℝ) :
    diagNoisePath σ w = fun t i ↦ σ i * w t i := rfl

/-- Coordinatewise evaluation of `diagNoisePath`. -/
@[grind =]
theorem diagNoisePath_apply (σ : Fin 3 → ℝ) (w : ℝ≥0 → Fin 3 → ℝ) (t : ℝ≥0) (i : Fin 3) :
    diagNoisePath σ w t i = σ i * w t i := rfl

/-- If `w 0 = 0`, then `diagNoisePath σ w 0 = 0`. -/
theorem diagNoisePath_zero (σ : Fin 3 → ℝ) {w : ℝ≥0 → Fin 3 → ℝ} (hw : w 0 = 0) :
    diagNoisePath σ w 0 = 0 := by
  ext i
  simp [diagNoisePath_apply, hw]

/-- Sample-path continuity of `diagNoisePath σ w` whenever `w` is continuous. -/
theorem continuous_diagNoisePath (σ : Fin 3 → ℝ) {w : ℝ≥0 → Fin 3 → ℝ} (hw : Continuous w) :
    Continuous (diagNoisePath σ w) :=
  continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp hw)

/-- Coordinatewise measurability of `ω ↦ diagNoisePath σ (fun s ↦ W s ω) t i`. -/
theorem measurable_diagNoisePath_eval {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    (σ : Fin 3 → ℝ) {W : ℝ≥0 → Ω → Fin 3 → ℝ} {t : ℝ≥0} {i : Fin 3}
    (hW : Measurable (fun ω ↦ W t ω i)) :
    Measurable (fun ω ↦ diagNoisePath σ (fun s ↦ W s ω) t i) :=
  measurable_const.mul hW

end NoiseDriver

/-! ### 2. Radially Truncated Log-SDE `(14)`/`(15)` (`Gumilev9.tex`, lines 419–429, 488–498) -/

section TruncatedSDE

/-- For `1 < a`, `1 < b`, and `1 < c`, the autonomous drift
`fun _ v ↦ truncatedLogThreeVarField p a b c v` satisfies `IsUniformVectorDrift` with global
Lipschitz and uniform-bound constants (`Gumilev9.tex`, line 429). -/
theorem isUniformVectorDrift_truncatedLogThreeVarField (p : ThreeVarParams)
    {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ∃ K B : ℝ, IsUniformVectorDrift (fun _ v ↦ truncatedLogThreeVarField p a b c v) K B := by
  obtain ⟨K₀, hK₀⟩ := lipschitzWith_truncatedLogThreeVarField p ha hb hc
  obtain ⟨M₀, hM₀⟩ := norm_truncatedLogThreeVarField_le p ha hb hc
  refine ⟨(K₀ : ℝ), (M₀ : ℝ), K₀.coe_nonneg, M₀.coe_nonneg, ?_, ?_, ?_⟩
  · intro x hx i
    exact ((continuous_apply i).comp
      (hK₀.continuous.comp (hx.comp continuous_real_toNNReal))).measurable
  · intro _ x i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (truncatedLogThreeVarField p a b c x) i).trans (hM₀ x)
  · intro _ x y i
    have hcoord : |truncatedLogThreeVarField p a b c x i -
        truncatedLogThreeVarField p a b c y i| ≤
        dist (truncatedLogThreeVarField p a b c x) (truncatedLogThreeVarField p a b c y) := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ i
    have hl1 : dist x y ≤ ∑ j : Fin 3, |x j - y j| := by
      rw [dist_eq_norm,
        pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      intro j
      exact Finset.single_le_sum (f := fun r : Fin 3 ↦ |x r - y r|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    calc |truncatedLogThreeVarField p a b c x i - truncatedLogThreeVarField p a b c y i|
        ≤ dist (truncatedLogThreeVarField p a b c x)
            (truncatedLogThreeVarField p a b c y) := hcoord
      _ ≤ (K₀ : ℝ) * dist x y := hK₀.dist_le_mul x y
      _ ≤ (K₀ : ℝ) * ∑ j : Fin 3, |x j - y j| :=
          mul_le_mul_of_nonneg_left hl1 K₀.coe_nonneg

/-- Canonical pathwise solution `V^{a,b,c}` to the radially truncated logarithmic SDE `(15)`
starting from `logVec u₀` with diagonal noise driver `diagNoisePath σ w` (`Gumilev9.tex`,
equation `(e11)`, line 490). -/
@[expose] def truncatedLogThreeVarSDESolution (p : ThreeVarParams) (a b c : ℝ) (u₀ : Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (w : ℝ≥0 → Fin 3 → ℝ) : ℝ≥0 → Fin 3 → ℝ :=
  vecPathwiseAdditiveSDESolution (fun _ v ↦ truncatedLogThreeVarField p a b c v)
    (logVec u₀) (diagNoisePath σ w)

/-- Definitional unfolding of `truncatedLogThreeVarSDESolution`. -/
theorem truncatedLogThreeVarSDESolution_def (p : ThreeVarParams) (a b c : ℝ) (u₀ : Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (w : ℝ≥0 → Fin 3 → ℝ) :
    truncatedLogThreeVarSDESolution p a b c u₀ σ w =
      vecPathwiseAdditiveSDESolution (fun _ v ↦ truncatedLogThreeVarField p a b c v)
        (logVec u₀) (diagNoisePath σ w) := rfl

/-- Pointwise evaluation of `truncatedLogThreeVarSDESolution`. -/
@[grind =]
theorem truncatedLogThreeVarSDESolution_apply (p : ThreeVarParams) (a b c : ℝ) (u₀ : Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (w : ℝ≥0 → Fin 3 → ℝ) (t : ℝ≥0) (i : Fin 3) :
    truncatedLogThreeVarSDESolution p a b c u₀ σ w t i =
      vecPathwiseAdditiveSDESolution (fun _ v ↦ truncatedLogThreeVarField p a b c v)
        (logVec u₀) (diagNoisePath σ w) t i := rfl

/-- For `1 < a`, `1 < b`, `1 < c` and continuous `w`, `truncatedLogThreeVarSDESolution` solves the
pathwise truncated SDE `(15)` (`Gumilev9.tex`, line 490). -/
theorem solvesPathwiseVecAdditiveSDE_truncatedLogThreeVarSDESolution (p : ThreeVarParams)
    {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (u₀ : Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw : Continuous w) :
    SolvesPathwiseVecAdditiveSDE (fun _ v ↦ truncatedLogThreeVarField p a b c v)
      (logVec u₀) (diagNoisePath σ w) (truncatedLogThreeVarSDESolution p a b c u₀ σ w) := by
  obtain ⟨K, B, hdrift⟩ := isUniformVectorDrift_truncatedLogThreeVarField p ha hb hc
  exact solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution hdrift (logVec u₀)
    (continuous_diagNoisePath σ hw)

/-- Global pathwise existence and uniqueness for the radially truncated SDE `(15)` whenever
`1 < a`, `1 < b`, `1 < c` and `w` is continuous (`Gumilev9.tex`, lines 490, 498). -/
theorem existsUnique_truncatedLogThreeVarSDE (p : ThreeVarParams)
    {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (u₀ : Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw : Continuous w) :
    ∃! V : ℝ≥0 → Fin 3 → ℝ,
      SolvesPathwiseVecAdditiveSDE (fun _ v ↦ truncatedLogThreeVarField p a b c v)
        (logVec u₀) (diagNoisePath σ w) V := by
  obtain ⟨K, B, hdrift⟩ := isUniformVectorDrift_truncatedLogThreeVarField p ha hb hc
  exact existsUnique_solvesPathwiseVecAdditiveSDE hdrift (logVec u₀)
    (continuous_diagNoisePath σ hw)

/-- `(ℱ_t)`-adaptedness of `truncatedLogThreeVarSDESolution` for any continuous `(ℱ_t)`-adapted
driver `W` (`Gumilev9.tex`, line 490). -/
theorem adapted_truncatedLogThreeVarSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (p : ThreeVarParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (u₀ : Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    {W : ℝ≥0 → Ω → Fin 3 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (t : ℝ≥0) (i : Fin 3) :
    Measurable[ℱ t]
      (fun ω ↦ truncatedLogThreeVarSDESolution p a b c u₀ σ (fun s ↦ W s ω) t i) := by
  obtain ⟨K, B, hdrift⟩ := isUniformVectorDrift_truncatedLogThreeVarField p ha hb hc
  obtain ⟨K₀, hK₀⟩ := lipschitzWith_truncatedLogThreeVarField p ha hb hc
  refine adapted_vecPathwiseAdditiveSDESolution hdrift
    (fun s x hx_cont hx_adap j ↦ ?_)
    (logVec u₀)
    (fun ω ↦ continuous_diagNoisePath σ (hW_cont ω))
    (fun s j ↦ measurable_diagNoisePath_eval σ (hW_adap s j))
    t i
  have hmeas_j : Measurable (Function.uncurry
      (fun (_ : ℝ) (v : Fin 3 → ℝ) ↦ truncatedLogThreeVarField p a b c v j)) :=
    ((continuous_apply j).comp (hK₀.continuous.comp continuous_snd)).measurable
  exact measurable_intervalIntegral_of_adapted_continuous hmeas_j hx_cont s hx_adap

/-- Existence and uniqueness at level `i : ℕ` of an `IsPrismSequence p u₀ k a b c` with `0 ≤ k`
(`Gumilev9.tex`, equation `(e11)`, line 490). -/
theorem existsUnique_truncatedLogThreeVarSDE_at_level {p : ThreeVarParams} {u₀ : Fin 3 → ℝ}
    {k : ℝ} {a b c : ℕ → ℝ} (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 ≤ k) (i : ℕ)
    (σ : Fin 3 → ℝ) {w : ℝ≥0 → Fin 3 → ℝ} (hw : Continuous w) :
    ∃! V : ℝ≥0 → Fin 3 → ℝ,
      SolvesPathwiseVecAdditiveSDE (fun _ v ↦ truncatedLogThreeVarField p (a i) (b i) (c i) v)
        (logVec u₀) (diagNoisePath σ w) V := by
  obtain ⟨hai, hbi, hci⟩ := hseq.one_lt hk i
  exact existsUnique_truncatedLogThreeVarSDE p hai hbi hci u₀ σ hw

/-- `(ℱ_t)`-adaptedness at level `i : ℕ` of an `IsPrismSequence p u₀ k a b c` with `0 ≤ k`
(`Gumilev9.tex`, line 490). -/
theorem adapted_truncatedLogThreeVarSDESolution_at_level {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 ≤ k) (i : ℕ) (σ : Fin 3 → ℝ)
    {W : ℝ≥0 → Ω → Fin 3 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (t : ℝ≥0) (j : Fin 3) :
    Measurable[ℱ t]
      (fun ω ↦ truncatedLogThreeVarSDESolution p (a i) (b i) (c i) u₀ σ (fun s ↦ W s ω) t j) := by
  obtain ⟨hai, hbi, hci⟩ := hseq.one_lt hk i
  exact adapted_truncatedLogThreeVarSDESolution p hai hbi hci u₀ σ hW_cont hW_adap t j

end TruncatedSDE

/-! ### 3. Prism-Exit Barrier, Step 2 Exit Bound, and Pathwise Well-Posedness
(`Gumilev9.tex`, lines 569–670) -/

section PrismBarrierAndPathwise

private lemma truncatedLogThreeVarField_collar_neg {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} {k : ℝ} {a b c : ℕ → ℝ} (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 < k)
    {v : Fin 3 → ℝ} (hv : v ∈ logPrism (a 1) (b 1) (c 1)) (j : Fin 3)
    (hj : Real.log (![a 0, b 0, c 0] j) ≤ v j) :
    truncatedLogThreeVarField p (a 1) (b 1) (c 1) v j < 0 := by
  obtain ⟨ha1, hb1, hc1⟩ := hseq.one_lt hk.le 1
  obtain ⟨ha0, hb0, hc0⟩ := hseq.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hγ₁, hγ₂, hγ₃⟩ := hp
  obtain ⟨_, _, _, _, hbr0, hbr1, hbr2⟩ := hseq
  rw [truncatedLogThreeVarField_eq_of_mem_logPrism p ha1 hb1 hc1 hv, logThreeVarField_apply]
  have hexp0_pos : 0 < Real.exp (v 0) := Real.exp_pos (v 0)
  have hexp1_pos : 0 < Real.exp (v 1) := Real.exp_pos (v 1)
  have hexp2_pos : 0 < Real.exp (v 2) := Real.exp_pos (v 2)
  have hexp0_le : Real.exp (v 0) ≤ a 1 :=
    (Real.exp_le_exp.mpr hv.1).trans (Real.exp_log (by linarith)).le
  have hexp1_le : Real.exp (v 1) ≤ b 1 :=
    (Real.exp_le_exp.mpr hv.2.1).trans (Real.exp_log (by linarith)).le
  have hexp2_le : Real.exp (v 2) ≤ c 1 :=
    (Real.exp_le_exp.mpr hv.2.2).trans (Real.exp_log (by linarith)).le
  have hexp_vec : expVec v = ![Real.exp (v 0), Real.exp (v 1), Real.exp (v 2)] := by
    ext r
    fin_cases r <;> rfl
  rw [hexp_vec]
  fin_cases j
  · simp only at hj
    have ha0_le : a 0 ≤ Real.exp (v 0) :=
      (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.mpr hj)
    exact mul_neg_of_pos_of_neg hγ₁
      (hbr0 0 (Real.exp (v 0)) (Real.exp (v 1)) (Real.exp (v 2))
        ha0_le hexp0_le hexp1_pos hexp1_le hexp2_pos hexp2_le)
  · simp only at hj
    have hb0_le : b 0 ≤ Real.exp (v 1) :=
      (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.mpr hj)
    exact mul_neg_of_pos_of_neg hγ₂
      (hbr1 0 (Real.exp (v 0)) (Real.exp (v 1)) (Real.exp (v 2))
        hexp0_pos hexp0_le hb0_le hexp1_le hexp2_pos hexp2_le)
  · simp only at hj
    have hc0_le : c 0 ≤ Real.exp (v 2) :=
      (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.mpr hj)
    exact mul_neg_of_pos_of_neg hγ₃
      (hbr2 0 (Real.exp (v 0)) (Real.exp (v 1)) (Real.exp (v 2))
        hexp0_pos hexp0_le hexp1_pos hexp1_le hc0_le hexp2_le)

private lemma prism_coord_barrier {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {k : ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 < k)
    {σ : Fin 3 → ℝ} {T : ℝ≥0}
    {w : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0)
    (hosc : ∀ t₁ ∈ Icc (0 : ℝ≥0) T, ∀ t₂ ∈ Icc (0 : ℝ≥0) T, ∀ i : Fin 3,
      σ i * (w t₂ i - w t₁ i) < k)
    {D : ℝ≥0} (hDT : D ≤ T)
    (hmem_le : ∀ s ∈ Icc (0 : ℝ≥0) D,
      truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ w s ∈ logPrism (a 1) (b 1) (c 1))
    (j : Fin 3) (hface : truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ w D j =
      Real.log (![a 1, b 1, c 1] j)) :
    False := by
  let V := truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ w
  obtain ⟨ha1, hb1, hc1⟩ := hseq.one_lt hk.le 1
  obtain ⟨_, B, hdrift⟩ := isUniformVectorDrift_truncatedLogThreeVarField p ha1 hb1 hc1
  have hV_sol : SolvesPathwiseVecAdditiveSDE
      (fun _ v ↦ truncatedLogThreeVarField p (a 1) (b 1) (c 1) v)
      (logVec u₀) (diagNoisePath σ w) V :=
    solvesPathwiseVecAdditiveSDE_truncatedLogThreeVarSDESolution p ha1 hb1 hc1 u₀ σ hw_cont
  let b0 : ℝ := ![a 0, b 0, c 0] j
  let b1 : ℝ := ![a 1, b 1, c 1] j
  have hlog_step : Real.log b0 + k ≤ Real.log b1 := by
    fin_cases j
    · exact (hseq.2.2.2.1 0).1
    · exact (hseq.2.2.2.1 0).2.1
    · exact (hseq.2.2.2.1 0).2.2
  have hV0_le : V 0 j ≤ Real.log b0 := by
    rw [hV_sol.apply_zero, logVec_apply]
    fin_cases j
    · exact Real.log_le_log (hu₀ 0) hseq.2.1.1.le
    · exact Real.log_le_log (hu₀ 1) hseq.2.1.2.1.le
    · exact Real.log_le_log (hu₀ 2) hseq.2.1.2.2.le
  let H : Set ℝ≥0 := {s ∈ Icc (0 : ℝ≥0) D | V s j ≤ Real.log b0}
  have hH_compact : IsCompact H :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage ((continuous_apply j).comp hV_sol.continuous))
  have hH_ne : H.Nonempty := ⟨0, ⟨le_rfl, D.2⟩, hV0_le⟩
  let T₀ : ℝ≥0 := sSup H
  have hT₀_mem : T₀ ∈ H := hH_compact.sSup_mem hH_ne
  have hT₀_lt_D : T₀ < D := by
    rcases eq_or_lt_of_le hT₀_mem.1.2 with hTD | hTD
    · rw [hTD] at hT₀_mem
      have _hVD : V D j = Real.log b1 := hface
      linarith [hT₀_mem.2]
    · exact hTD
  have hgt_after : ∀ s ∈ Ioc T₀ D, Real.log b0 < V s j := by
    intro s hs
    by_contra hs_le
    have hsH : s ∈ H := ⟨⟨hT₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hs_le⟩
    exact not_le_of_gt hs.1 (le_csSup hH_compact.bddAbove hsH)
  have hneBot : (𝓝[Ioc T₀ D] T₀).NeBot := nhdsWithin_Ioc_eq_nhdsGT hT₀_lt_D ▸ nhdsGT_neBot T₀
  have hVT₀_eq : V T₀ j = Real.log b0 := by
    apply le_antisymm hT₀_mem.2
    have hcont_j : Continuous (fun s : ℝ≥0 ↦ V s j) := (continuous_apply j).comp hV_sol.continuous
    exact ge_of_tendsto hcont_j.continuousWithinAt
      (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hgt_after s hs).le)
  have h_in_collar : ∀ s ∈ Icc T₀ D, Real.log b0 ≤ V s j := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact hVT₀_eq.ge
    · exact (hgt_after s ⟨hlt, hs.2⟩).le
  have hint_0T₀ := hdrift.intervalIntegrable_comp hV_sol.continuous j 0 (T₀ : ℝ)
  have hint_T₀D := hdrift.intervalIntegrable_comp hV_sol.continuous j (T₀ : ℝ) (D : ℝ)
  have hint_nonpos :
      (∫ s in (T₀ : ℝ)..(D : ℝ),
        truncatedLogThreeVarField p (a 1) (b 1) (c 1) (V s.toNNReal) j) ≤ 0 := by
    calc (∫ s in (T₀ : ℝ)..(D : ℝ),
          truncatedLogThreeVarField p (a 1) (b 1) (c 1) (V s.toNNReal) j)
        ≤ ∫ _s in (T₀ : ℝ)..(D : ℝ), (0 : ℝ) := by
          refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hT₀_lt_D.le)
            hint_T₀D intervalIntegrable_const fun s hs ↦ ?_
          have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s (T₀.2.trans hs.1)
          have hs_mem : s.toNNReal ∈ Icc T₀ D :=
            ⟨NNReal.coe_le_coe.mp (hs_coe.symm ▸ hs.1), NNReal.coe_le_coe.mp (hs_coe.symm ▸ hs.2)⟩
          have hs_0D : s.toNNReal ∈ Icc (0 : ℝ≥0) D := ⟨T₀.2.trans hs_mem.1, hs_mem.2⟩
          exact (truncatedLogThreeVarField_collar_neg hp hseq hk (hmem_le s.toNNReal hs_0D) j
            (h_in_collar s.toNNReal hs_mem)).le
      _ = 0 := intervalIntegral.integral_zero
  have hsplit : (∫ s in (0 : ℝ)..(D : ℝ),
        truncatedLogThreeVarField p (a 1) (b 1) (c 1) (V s.toNNReal) j) =
      (∫ s in (0 : ℝ)..(T₀ : ℝ),
        truncatedLogThreeVarField p (a 1) (b 1) (c 1) (V s.toNNReal) j) +
      (∫ s in (T₀ : ℝ)..(D : ℝ),
        truncatedLogThreeVarField p (a 1) (b 1) (c 1) (V s.toNNReal) j) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0T₀ hint_T₀D).symm
  have hVD := hV_sol.eq_at D j
  have hVT₀ := hV_sol.eq_at T₀ j
  have hdiff : V D j - V T₀ j =
      (∫ s in (T₀ : ℝ)..(D : ℝ),
        truncatedLogThreeVarField p (a 1) (b 1) (c 1) (V s.toNNReal) j) +
      σ j * (w D j - w T₀ j) := by
    rw [hVD, hVT₀, hsplit]
    simp only [diagNoisePath_apply, hw0, Pi.zero_apply, mul_zero, sub_zero]
    ring
  have hosc_lt := hosc T₀ ⟨T₀.2, hT₀_lt_D.le.trans hDT⟩ D ⟨D.2, hDT⟩ j
  have _hVD_eq : V D j = Real.log b1 := hface
  linarith

/-- **Pathwise prism-exit barrier (`Gumilev9.tex`, lines 608–637)**: for an `IsPrismSequence` with
`k > 0`, if a continuous path `w` starting at `0` has directional oscillations
`σ_i (w_i(t₂) - w_i(t₁)) < k` on `[0, T]`, then the level-`1` truncated solution `V¹` remains
inside `logPrism (a 1) (b 1) (c 1)` for all `t ∈ [0, T]`. -/
theorem mem_logPrism_succ_of_oscillation_lt {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {k : ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 < k)
    {σ : Fin 3 → ℝ} (T : ℝ≥0)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0)
    (hosc : ∀ t₁ ∈ Icc (0 : ℝ≥0) T, ∀ t₂ ∈ Icc (0 : ℝ≥0) T, ∀ i : Fin 3,
      σ i * (w t₂ i - w t₁ i) < k) :
    ∀ t ∈ Icc (0 : ℝ≥0) T,
      truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ w t ∈
        logPrism (a 1) (b 1) (c 1) := by
  let V := truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ w
  obtain ⟨ha1, hb1, hc1⟩ := hseq.one_lt hk.le 1
  obtain ⟨_ha0, _hb0, _hc0⟩ := hseq.1
  have hV_sol : SolvesPathwiseVecAdditiveSDE
      (fun _ v ↦ truncatedLogThreeVarField p (a 1) (b 1) (c 1) v)
      (logVec u₀) (diagNoisePath σ w) V :=
    solvesPathwiseVecAdditiveSDE_truncatedLogThreeVarSDESolution p ha1 hb1 hc1 u₀ σ hw_cont
  have hlog_lt : Real.log (a 0) < Real.log (a 1) ∧ Real.log (b 0) < Real.log (b 1) ∧
      Real.log (c 0) < Real.log (c 1) := by
    obtain ⟨h0, h1, h2⟩ := hseq.2.2.2.1 0
    exact ⟨by linarith, by linarith, by linarith⟩
  have hV0_int : V 0 0 < Real.log (a 1) ∧ V 0 1 < Real.log (b 1) ∧ V 0 2 < Real.log (c 1) := by
    rw [hV_sol.apply_zero]
    simp only [logVec_apply]
    exact ⟨(Real.log_lt_log (hu₀ 0) hseq.2.1.1).trans hlog_lt.1,
      (Real.log_lt_log (hu₀ 1) hseq.2.1.2.1).trans hlog_lt.2.1,
      (Real.log_lt_log (hu₀ 2) hseq.2.1.2.2).trans hlog_lt.2.2⟩
  intro t ht
  by_contra hnot
  let E : Set ℝ≥0 := {s ∈ Icc (0 : ℝ≥0) T | V s ∉ logPrism (a 1) (b 1) (c 1)}
  have hE_ne : E.Nonempty := ⟨t, ht, hnot⟩
  let D : ℝ≥0 := sInf E
  have hDt : D ≤ t := csInf_le (OrderBot.bddBelow E) ⟨⟨ht.1, ht.2⟩, hnot⟩
  have hDT : D ≤ T := hDt.trans ht.2
  have hbefore : ∀ s ∈ Ico (0 : ℝ≥0) D, V s ∈ logPrism (a 1) (b 1) (c 1) := by
    intro s hs
    by_contra hs_not
    have hsE : s ∈ E := ⟨⟨hs.1, hs.2.le.trans hDT⟩, hs_not⟩
    exact not_le_of_gt hs.2 (csInf_le (OrderBot.bddBelow E) hsE)
  have hD_pos : 0 < D := by
    let U : Set ℝ≥0 :=
      {s | V s 0 < Real.log (a 1) ∧ V s 1 < Real.log (b 1) ∧ V s 2 < Real.log (c 1)}
    have hU_open : IsOpen U :=
      ((isOpen_Iio.preimage ((continuous_apply 0).comp hV_sol.continuous)).inter
        ((isOpen_Iio.preimage ((continuous_apply 1).comp hV_sol.continuous)).inter
          (isOpen_Iio.preimage ((continuous_apply 2).comp hV_sol.continuous))))
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hU_open 0 hV0_int
    let r₀ : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hr₀_pos : 0 < r₀ := by
      change (0 : ℝ) < r / 2
      positivity
    have hlb : r₀ ≤ D := by
      refine le_csInf hE_ne fun s hs ↦ ?_
      by_contra hs_lt
      have hs_ball : s ∈ Metric.ball (0 : ℝ≥0) r := by
        rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
        have : (s : ℝ) < r / 2 := NNReal.coe_lt_coe.mpr (not_le.mp hs_lt)
        linarith
      have hsU := hr hs_ball
      exact hs.2 ⟨hsU.1.le, hsU.2.1.le, hsU.2.2.le⟩
    exact lt_of_lt_of_le hr₀_pos hlb
  have hprism_closed : IsClosed (logPrism (a 1) (b 1) (c 1)) := by
    rw [logPrism_def]
    exact (isClosed_Iic.preimage (continuous_apply 0)).inter
      ((isClosed_Iic.preimage (continuous_apply 1)).inter
        (isClosed_Iic.preimage (continuous_apply 2)))
  have hVD_mem : V D ∈ logPrism (a 1) (b 1) (c 1) := by
    have hD_mem_cl : D ∈ closure (Ico (0 : ℝ≥0) D) := by
      rw [closure_Ico (ne_of_lt hD_pos)]
      exact ⟨D.2, le_rfl⟩
    have hsub_pre : Ico (0 : ℝ≥0) D ⊆ V ⁻¹' logPrism (a 1) (b 1) (c 1) := hbefore
    exact (hprism_closed.preimage hV_sol.continuous).closure_subset_iff.mpr hsub_pre hD_mem_cl
  have hmem_le : ∀ s ∈ Icc (0 : ℝ≥0) D, V s ∈ logPrism (a 1) (b 1) (c 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hVD_mem
    · exact hbefore s ⟨hs.1, hlt⟩
  have hnot_int : ¬ (V D 0 < Real.log (a 1) ∧ V D 1 < Real.log (b 1) ∧ V D 2 < Real.log (c 1)) := by
    intro hVD_int
    let U : Set ℝ≥0 :=
      {s | V s 0 < Real.log (a 1) ∧ V s 1 < Real.log (b 1) ∧ V s 2 < Real.log (c 1)}
    have hU_open : IsOpen U :=
      ((isOpen_Iio.preimage ((continuous_apply 0).comp hV_sol.continuous)).inter
        ((isOpen_Iio.preimage ((continuous_apply 1).comp hV_sol.continuous)).inter
          (isOpen_Iio.preimage ((continuous_apply 2).comp hV_sol.continuous))))
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hU_open D hVD_int
    have hDT_lt : D < T := by
      rcases eq_or_lt_of_le hDT with h_eq | hlt
      · have _hVT_mem : V T ∈ logPrism (a 1) (b 1) (c 1) := h_eq ▸ hVD_mem
        have htD : t = D := le_antisymm (h_eq ▸ ht.2) hDt
        exact absurd (htD ▸ hVD_mem) hnot
      · exact hlt
    let D' : ℝ≥0 := min T (D + ⟨r / 2, by positivity⟩)
    have hDD' : D < D' := by
      refine lt_min hDT_lt ?_
      have : (0 : ℝ) < r / 2 := by positivity
      exact lt_add_of_pos_right D (NNReal.coe_lt_coe.mp this)
    have hlb : D' ≤ D := by
      refine le_csInf hE_ne fun s hs ↦ ?_
      by_contra hs_lt
      have hs_lt' : s < D' := not_le.mp hs_lt
      have hs_ge_D : D ≤ s := csInf_le (OrderBot.bddBelow E) hs
      have hs_ball : s ∈ Metric.ball D r := by
        rw [Metric.mem_ball, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_ge_D))]
        have hs_le_add : (s : ℝ) ≤ (D : ℝ) + r / 2 :=
          NNReal.coe_le_coe.mpr (hs_lt'.le.trans (min_le_right _ _))
        linarith
      have hsU := hr hs_ball
      exact hs.2 ⟨hsU.1.le, hsU.2.1.le, hsU.2.2.le⟩
    exact not_lt_of_ge hlb hDD'
  have hface_disj : V D 0 = Real.log (a 1) ∨ V D 1 = Real.log (b 1) ∨ V D 2 = Real.log (c 1) := by
    by_contra hnone
    push Not at hnone
    exact hnot_int ⟨lt_of_le_of_ne hVD_mem.1 hnone.1,
      lt_of_le_of_ne hVD_mem.2.1 hnone.2.1,
      lt_of_le_of_ne hVD_mem.2.2 hnone.2.2⟩
  rcases hface_disj with hf0 | hf1 | hf2
  · exact prism_coord_barrier hp hu₀ hseq hk hw_cont hw0 hosc hDT hmem_le 0 hf0
  · exact prism_coord_barrier hp hu₀ hseq hk hw_cont hw0 hosc hDT hmem_le 1 hf1
  · exact prism_coord_barrier hp hu₀ hseq hk hw_cont hw0 hosc hDT hmem_le 2 hf2

/-- **Step 2 stochastic prism-exit bound (`Gumilev9.tex`, lines 569–648)**: for any time horizon
`τ > 0` and positive noise amplitudes `σ₁, σ₂, σ₃ > 0`, there exist a step `k > 0` and an
expanding prism sequence `(Π_i)_{i ≥ 0}` such that the probability that `V¹` exits `Π₁` during
`[0, τ]` is strictly less than `1`. -/
theorem exists_prismSequence_exit_prob_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {σ : Fin 3 → ℝ} (hσ : ∀ i, 0 < σ i)
    {W : ℝ≥0 → Ω → Fin 3 → ℝ}
    (hW : ∀ i : Fin 3, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω i) P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (hW0 : ∀ ω, W 0 ω = 0)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ (k : ℝ) (a b c : ℕ → ℝ), 0 < k ∧ IsPrismSequence p u₀ k a b c ∧
      P {ω | ∃ t ∈ Icc (0 : ℝ≥0) τ,
        truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ (fun s ↦ W s ω) t ∉
          logPrism (a 1) (b 1) (c 1)} < 1 := by
  have hex_i : ∀ i : Fin 3, ∃ kᵢ : ℝ, 0 < kᵢ ∧ ∀ k : ℝ, kᵢ ≤ k →
      P {ω | ∃ t₁ ∈ Icc (0 : ℝ≥0) τ, ∃ t₂ ∈ Icc (0 : ℝ≥0) τ,
        k / σ i ≤ W t₂ ω i - W t₁ ω i} < 1 / 3 := fun i ↦
    exists_brownian_oscillation_tail_lt_one_third (hW i)
      (fun ω ↦ (continuous_apply i).comp (hW_cont ω))
      (fun ω ↦ congrFun (hW0 ω) i) (hσ i) hτ
  choose kᵢ hkᵢ_pos hkᵢ_lt using hex_i
  let k : ℝ := max (kᵢ 0) (max (kᵢ 1) (kᵢ 2))
  have hk_pos : 0 < k := lt_of_lt_of_le (hkᵢ_pos 0) (le_max_left _ _)
  obtain ⟨a, b, c, hseq⟩ := exists_isPrismSequence hp u₀ hk_pos
  refine ⟨k, a, b, c, hk_pos, hseq, ?_⟩
  let E_i : Fin 3 → Set Ω := fun i ↦
    {ω | ∃ t₁ ∈ Icc (0 : ℝ≥0) τ, ∃ t₂ ∈ Icc (0 : ℝ≥0) τ, k / σ i ≤ W t₂ ω i - W t₁ ω i}
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ≥0) τ,
        truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ (fun s ↦ W s ω) t ∉
          logPrism (a 1) (b 1) (c 1)} ⊆ ⋃ i : Fin 3, E_i i := by
    intro ω hω
    by_contra hnot_u
    simp only [mem_iUnion, E_i, mem_ofPred_eq, not_exists] at hnot_u
    push Not at hnot_u
    obtain ⟨t, ht, hnot_mem⟩ := hω
    refine hnot_mem (mem_logPrism_succ_of_oscillation_lt hp hu₀ hseq hk_pos τ
      (hW_cont ω) (hW0 ω) (fun t₁ ht₁ t₂ ht₂ i ↦ ?_) t ht)
    have hlt_div := hnot_u i t₁ ht₁ t₂ ht₂
    calc σ i * (W t₂ ω i - W t₁ ω i)
        < σ i * (k / σ i) := mul_lt_mul_of_pos_left hlt_div (hσ i)
      _ = k := mul_div_cancel₀ k (hσ i).ne'
  have h0 : P (E_i 0) < 1 / 3 := hkᵢ_lt 0 k (le_max_left _ _)
  have h1 : P (E_i 1) < 1 / 3 := hkᵢ_lt 1 k (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : P (E_i 2) < 1 / 3 := hkᵢ_lt 2 k (le_trans (le_max_right _ _) (le_max_right _ _))
  have hunion_eq : (⋃ i : Fin 3, E_i i) = E_i 0 ∪ (E_i 1 ∪ E_i 2) := by
    ext ω
    simp [Fin.exists_fin_succ]
  have hsum_third : (1 / 3 : ℝ≥0∞) + (1 / 3 + 1 / 3) = 1 := by
    rw [← add_assoc, ← two_mul,
      show (2 : ℝ≥0∞) * (1 / 3) + 1 / 3 = 3 * 3⁻¹ by rw [one_div]; ring]
    exact ENNReal.mul_inv_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ∞)
  calc P {ω | ∃ t ∈ Icc (0 : ℝ≥0) τ,
          truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ (fun s ↦ W s ω) t ∉
            logPrism (a 1) (b 1) (c 1)}
      ≤ P (⋃ i : Fin 3, E_i i) := measure_mono hsub
    _ = P (E_i 0 ∪ (E_i 1 ∪ E_i 2)) := by rw [hunion_eq]
    _ ≤ P (E_i 0) + P (E_i 1 ∪ E_i 2) := measure_union_le _ _
    _ ≤ P (E_i 0) + (P (E_i 1) + P (E_i 2)) :=
        add_le_add le_rfl (measure_union_le _ _)
    _ < (1 / 3 : ℝ≥0∞) + (1 / 3 + 1 / 3) :=
        ENNReal.add_lt_add h0 (ENNReal.add_lt_add h1 h2)
    _ = 1 := hsum_third

private lemma gronwall_zero_of_le_integral {u : ℝ → ℝ} {L T : ℝ}
    (hu_cont : Continuous u) (hu_nn : ∀ t, 0 ≤ u t) (hL : 0 ≤ L)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ L * ∫ s in (0 : ℝ)..t, u s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t = 0 := by
  rcases hL.eq_or_lt with rfl | _hL_pos
  · exact le_antisymm (by simpa using hu_le t ht) (hu_nn t)
  · let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
    let F : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * I r
    have hI_cont : Continuous I :=
      intervalIntegral.continuous_primitive (fun a b ↦ hu_cont.intervalIntegrable a b) 0
    have hF_deriv : ∀ r : ℝ,
        HasDerivAt F (Real.exp (-L * r) * (u r - L * I r)) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-L * x)) (Real.exp (-L * r) * (-L)) r := by
        simpa using ((hasDerivAt_id r).const_mul (-L)).exp
      have h2 : HasDerivAt I (u r) r := (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
      convert h1.mul h2 using 1
      ring
    have hF_anti : AntitoneOn F (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hI_cont).continuousOn
        (fun r _ ↦ (hF_deriv r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
      rw [interior_Icc] at hr
      rw [(hF_deriv r).deriv]
      have hur : u r - L * I r ≤ 0 := by linarith [hu_le r ⟨hr.1.le, hr.2.le⟩]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hur
    have hFt_le : F t ≤ F 0 := hF_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    have hF0 : F 0 = 0 := by simp [F, I]
    have hIt_le : I t ≤ 0 := by
      have hprod_pos : 0 < Real.exp (-L * t) := Real.exp_pos _
      nlinarith [show F t ≤ 0 by linarith]
    have hut_le : u t ≤ 0 := by
      have := hu_le t ht
      dsimp [I] at hIt_le
      nlinarith
    exact le_antisymm hut_le (hu_nn t)

private lemma eqOn_Icc_of_integral_eq_logThreeVar (p : ThreeVarParams)
    {v₀ : Fin 3 → ℝ} {w V₁ V₂ : ℝ≥0 → Fin 3 → ℝ} {T : ℝ≥0}
    (hc₁ : Continuous V₁) (hc₂ : Continuous V₂)
    (heq₁ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ i : Fin 3,
      V₁ t i = v₀ i + (∫ s in (0 : ℝ)..(t : ℝ), logThreeVarField p (V₁ s.toNNReal) i) +
        (w t i - w 0 i))
    (heq₂ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ i : Fin 3,
      V₂ t i = v₀ i + (∫ s in (0 : ℝ)..(t : ℝ), logThreeVarField p (V₂ s.toNNReal) i) +
        (w t i - w 0 i)) :
    EqOn V₁ V₂ (Icc (0 : ℝ≥0) T) := by
  have hcomp1 : IsCompact (V₁ '' Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn hc₁.continuousOn
  have hcomp2 : IsCompact (V₂ '' Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn hc₂.continuousOn
  obtain ⟨R₁, hR₁⟩ := hcomp1.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hcomp2.isBounded.subset_closedBall 0
  let R : ℝ := max (max R₁ R₂) 0 + 1
  let bnd : ℝ := Real.exp R
  have hbnd : 1 < bnd := Real.one_lt_exp_iff.mpr (by dsimp [R]; positivity)
  have hmem1 : ∀ s ∈ Icc (0 : ℝ≥0) T, V₁ s ∈ logPrism bnd bnd bnd := by
    intro s hs
    have hnorm : ‖V₁ s‖ ≤ R₁ := by
      simpa [mem_closedBall, dist_zero_right] using hR₁ (mem_image_of_mem V₁ hs)
    have hleR : ∀ i : Fin 3, V₁ s i ≤ Real.log bnd := fun i ↦ by
      rw [Real.log_exp]
      have hi : V₁ s i ≤ ‖V₁ s‖ := (le_abs_self _).trans (norm_le_pi_norm (V₁ s) i)
      dsimp [R]
      linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
    exact ⟨hleR 0, hleR 1, hleR 2⟩
  have hmem2 : ∀ s ∈ Icc (0 : ℝ≥0) T, V₂ s ∈ logPrism bnd bnd bnd := by
    intro s hs
    have hnorm : ‖V₂ s‖ ≤ R₂ := by
      simpa [mem_closedBall, dist_zero_right] using hR₂ (mem_image_of_mem V₂ hs)
    have hleR : ∀ i : Fin 3, V₂ s i ≤ Real.log bnd := fun i ↦ by
      rw [Real.log_exp]
      have hi : V₂ s i ≤ ‖V₂ s‖ := (le_abs_self _).trans (norm_le_pi_norm (V₂ s) i)
      dsimp [R]
      linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
    exact ⟨hleR 0, hleR 1, hleR 2⟩
  obtain ⟨K, B, hdrift⟩ := isUniformVectorDrift_truncatedLogThreeVarField p hbnd hbnd hbnd
  let u : ℝ → ℝ := fun r ↦ ∑ i : Fin 3, |V₁ r.toNNReal i - V₂ r.toNNReal i|
  have hu_cont : Continuous u := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_abs.comp (((continuous_apply i).comp hc₁).comp continuous_real_toNNReal
      |>.sub (((continuous_apply i).comp hc₂).comp continuous_real_toNNReal))
  have hu_nn : ∀ r, 0 ≤ u r := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlog_cont : Continuous (logThreeVarField p) := (logThreeVarField_contDiff p).continuous
  have hu_le : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), u r ≤ (3 * K) * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hr₀_le : r₀ ≤ T := by exact_mod_cast hr₀_coe.le.trans hr.2
    have hcoord (i : Fin 3) :
        |V₁ r₀ i - V₂ r₀ i| ≤ K * ∫ s in (0 : ℝ)..r, u s := by
      have hc1 : Continuous (fun s : ℝ ↦ logThreeVarField p (V₁ s.toNNReal) i) :=
        (continuous_apply i).comp (hlog_cont.comp (hc₁.comp continuous_real_toNNReal))
      have hc2 : Continuous (fun s : ℝ ↦ logThreeVarField p (V₂ s.toNNReal) i) :=
        (continuous_apply i).comp (hlog_cont.comp (hc₂.comp continuous_real_toNNReal))
      have h1 := heq₁ r₀ ⟨r₀.2, hr₀_le⟩ i
      have h2 := heq₂ r₀ ⟨r₀.2, hr₀_le⟩ i
      rw [hr₀_coe] at h1 h2
      have hdiff : V₁ r₀ i - V₂ r₀ i =
          ∫ s in (0 : ℝ)..r,
            (logThreeVarField p (V₁ s.toNNReal) i - logThreeVarField p (V₂ s.toNNReal) i) := by
        rw [h1, h2, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 r)
          (hc2.intervalIntegrable 0 r)]
        ring
      rw [hdiff]
      calc |∫ s in (0 : ℝ)..r,
            (logThreeVarField p (V₁ s.toNNReal) i - logThreeVarField p (V₂ s.toNNReal) i)|
          ≤ ∫ s in (0 : ℝ)..r,
              |logThreeVarField p (V₁ s.toNNReal) i - logThreeVarField p (V₂ s.toNNReal) i| :=
            intervalIntegral.abs_integral_le_integral_abs hr.1
        _ ≤ ∫ s in (0 : ℝ)..r, K * u s := by
            refine intervalIntegral.integral_mono_on hr.1
              ((hc1.sub hc2).abs.intervalIntegrable 0 r)
              ((hu_cont.const_mul K).intervalIntegrable 0 r) fun s hs ↦ ?_
            have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
            have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) T :=
              ⟨by positivity, NNReal.coe_le_coe.mp (hs_coe.le.trans (hs.2.trans hr.2))⟩
            rw [← truncatedLogThreeVarField_eq_of_mem_logPrism p hbnd hbnd hbnd (hmem1 _ hs_mem),
              ← truncatedLogThreeVarField_eq_of_mem_logPrism p hbnd hbnd hbnd (hmem2 _ hs_mem)]
            exact hdrift.lipschitz_le s _ _ i
        _ = K * ∫ s in (0 : ℝ)..r, u s := intervalIntegral.integral_const_mul K _
    calc u r = ∑ i : Fin 3, |V₁ r₀ i - V₂ r₀ i| := rfl
      _ ≤ ∑ _i : Fin 3, K * ∫ s in (0 : ℝ)..r, u s := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (3 * K) * ∫ s in (0 : ℝ)..r, u s := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  intro t ht
  have hut0 := gronwall_zero_of_le_integral hu_cont hu_nn (mul_nonneg (by norm_num) hdrift.nonneg_K)
    hu_le ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
  ext i
  have hterm : |V₁ t i - V₂ t i| ≤ 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin 3 ↦ |V₁ t j - V₂ t j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hu_eq : u (t : ℝ) = ∑ j : Fin 3, |V₁ t j - V₂ t j| := by simp [u]
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hterm)

/-- Pathwise uniqueness on `[0, T]` for solutions of the logarithmic three-variable additive-noise
SDE `(10)` sharing the same initial condition and driving trajectory (`Gumilev9.tex`, lines
656–662). -/
theorem eqOn_of_solvesPathwise_logThreeVarSDE (p : ThreeVarParams)
    {v₀ : Fin 3 → ℝ} {w V₁ V₂ : ℝ≥0 → Fin 3 → ℝ}
    (hV₁ : SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v) v₀ w V₁)
    (hV₂ : SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v) v₀ w V₂)
    (T : ℝ≥0) :
    EqOn V₁ V₂ (Icc (0 : ℝ≥0) T) :=
  eqOn_Icc_of_integral_eq_logThreeVar p hV₁.continuous hV₂.continuous
    (fun t _ i ↦ hV₁.eq_at t i) (fun t _ i ↦ hV₂.eq_at t i)

/-- Global pathwise uniqueness on `[0, ∞)` for solutions of the logarithmic three-variable
additive-noise SDE `(10)` (`Gumilev9.tex`, lines 664–669). -/
theorem SolvesPathwiseVecAdditiveSDE.unique_logThreeVarField {p : ThreeVarParams}
    {v₀ : Fin 3 → ℝ} {w V₁ V₂ : ℝ≥0 → Fin 3 → ℝ}
    (hV₁ : SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v) v₀ w V₁)
    (hV₂ : SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v) v₀ w V₂) :
    V₁ = V₂ := by
  ext t i
  exact congrFun (eqOn_of_solvesPathwise_logThreeVarSDE p hV₁ hV₂ t ⟨t.2, le_rfl⟩) i

/-- **Unconditional pathwise existence and uniqueness on `[0, ∞)`**: for every `p.IsStandard`,
positive `u₀`, noise amplitudes `σ`, and every continuous driving trajectory `w : ℝ≥0 → Fin 3 → ℝ`
with `w 0 = 0`, the logarithmic three-variable additive-noise SDE `(10)` admits a unique continuous
solution on `[0, ∞)` (`Gumilev9.tex`, Lemma `l1` and lines 664–670). -/
theorem existsUnique_pathwise_logThreeVarSDE {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0) :
    ∃! V : ℝ≥0 → Fin 3 → ℝ,
      SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
        (logVec u₀) (diagNoisePath σ w) V := by
  have hex_n : ∀ n : ℕ, ∃ Vₙ : ℝ≥0 → Fin 3 → ℝ,
      Continuous Vₙ ∧
      ∀ t ∈ Icc (0 : ℝ≥0) ((n : ℝ≥0) + 1), ∀ i : Fin 3,
        Vₙ t i = logVec u₀ i +
          (∫ s in (0 : ℝ)..(t : ℝ), logThreeVarField p (Vₙ s.toNNReal) i) +
          (diagNoisePath σ w t i - diagNoisePath σ w 0 i) := by
    intro n
    let Tₙ : ℝ≥0 := (n : ℝ≥0) + 1
    have hcomp_i : ∀ i : Fin 3, IsCompact ((fun s : ℝ≥0 ↦ σ i * w s i) '' Icc 0 Tₙ) := fun i ↦
      isCompact_Icc.image_of_continuousOn
        (continuous_const.mul ((continuous_apply i).comp hw_cont)).continuousOn
    have hbnd_i : ∀ i : Fin 3, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ≥0) Tₙ, |σ i * w s i| ≤ M := fun i ↦ by
      obtain ⟨M, hM⟩ := (hcomp_i i).isBounded.subset_closedBall 0
      exact ⟨M, fun s hs ↦ by
        simpa [mem_closedBall, dist_zero_right] using hM (mem_image_of_mem _ hs)⟩
    choose M hM using hbnd_i
    let kₙ : ℝ := 2 * max (max (M 0) (M 1)) (max (M 2) 0) + 1
    have hkₙ_pos : 0 < kₙ := by
      dsimp [kₙ]
      linarith [le_max_right (M 2) (0 : ℝ), le_max_right (max (M 0) (M 1)) (max (M 2) 0)]
    obtain ⟨a, b, c, hseq⟩ := exists_isPrismSequence hp u₀ hkₙ_pos
    obtain ⟨ha1, hb1, hc1⟩ := hseq.one_lt hkₙ_pos.le 1
    let Vₙ := truncatedLogThreeVarSDESolution p (a 1) (b 1) (c 1) u₀ σ w
    have hVₙ_sol :=
      solvesPathwiseVecAdditiveSDE_truncatedLogThreeVarSDESolution p ha1 hb1 hc1 u₀ σ hw_cont
    have hosc : ∀ t₁ ∈ Icc (0 : ℝ≥0) Tₙ, ∀ t₂ ∈ Icc (0 : ℝ≥0) Tₙ, ∀ i : Fin 3,
        σ i * (w t₂ i - w t₁ i) < kₙ := by
      intro t₁ ht₁ t₂ ht₂ i
      have h1 : σ i * w t₂ i ≤ M i := (le_abs_self _).trans (hM i t₂ ht₂)
      have h2 : -(σ i * w t₁ i) ≤ M i := (neg_le_abs _).trans (hM i t₁ ht₁)
      have hMi : M i ≤ max (max (M 0) (M 1)) (max (M 2) 0) := by
        fin_cases i
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
      dsimp [kₙ]
      linarith [show σ i * (w t₂ i - w t₁ i) = σ i * w t₂ i - σ i * w t₁ i by ring]
    have hmem_prism : ∀ s ∈ Icc (0 : ℝ≥0) Tₙ, Vₙ s ∈ logPrism (a 1) (b 1) (c 1) :=
      mem_logPrism_succ_of_oscillation_lt hp hu₀ hseq hkₙ_pos Tₙ hw_cont hw0 hosc
    refine ⟨Vₙ, hVₙ_sol.continuous, fun t ht i ↦ ?_⟩
    dsimp only [Vₙ]
    rw [hVₙ_sol.eq_at t i]
    congr 2
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) Tₙ :=
      ⟨by positivity, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht.2⟩
    exact congrFun
      (truncatedLogThreeVarField_eq_of_mem_logPrism p ha1 hb1 hc1 (hmem_prism s.toNNReal hs_mem)) i
  choose Vₙ hVₙ_cont hVₙ_eq using hex_n
  have hcompat : ∀ (n m : ℕ) {t : ℝ≥0}, t ≤ (n : ℝ≥0) + 1 → t ≤ (m : ℝ≥0) + 1 →
      Vₙ n t = Vₙ m t := fun n m t htn htm ↦
    eqOn_Icc_of_integral_eq_logThreeVar p (hVₙ_cont n) (hVₙ_cont m)
      (fun s hs i ↦ hVₙ_eq n s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ i)
      (fun s hs i ↦ hVₙ_eq m s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ i)
      ⟨t.2, le_min htn htm⟩
  let V : ℝ≥0 → Fin 3 → ℝ := fun t ↦ Vₙ (Nat.floor (t : ℝ)) t
  have hV_eq_of_lt : ∀ (n : ℕ) {t : ℝ≥0}, t < (n : ℝ≥0) + 1 → V t = Vₙ n t := by
    intro n t htn
    have hfl : t ≤ (Nat.floor (t : ℝ) : ℝ≥0) + 1 := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    exact hcompat _ n hfl htn.le
  have hV_cont : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro t
    let n := Nat.floor (t : ℝ)
    have hlt : t < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    have hev : V =ᶠ[𝓝 t] Vₙ n := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact hV_eq_of_lt n hs
    exact (hVₙ_cont n).continuousAt.congr_of_eventuallyEq hev
  have hlog_cont : Continuous (logThreeVarField p) := (logThreeVarField_contDiff p).continuous
  have hV_sol : SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
      (logVec u₀) (diagNoisePath σ w) V := by
    refine ⟨hV_cont, fun t i ↦ ⟨((continuous_apply i).comp
      (hlog_cont.comp (hV_cont.comp continuous_real_toNNReal))).intervalIntegrable 0 (t : ℝ), ?_⟩⟩
    let n := Nat.floor (t : ℝ)
    have hlt : t < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    have hVt : V t i = Vₙ n t i := congrFun (hV_eq_of_lt n hlt) i
    rw [hVt, hVₙ_eq n t ⟨t.2, hlt.le⟩ i]
    congr 2
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_lt : s.toNNReal < (n : ℝ≥0) + 1 :=
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans_lt hlt
    rw [hV_eq_of_lt n hs_lt]
  exact ⟨V, hV_sol, fun V' hV' ↦ hV'.unique_logThreeVarField hV_sol⟩

/-- Canonical pathwise solution operator `V` on `[0, ∞)` for the logarithmic three-variable
additive-noise SDE `(10)` (`Gumilev9.tex`, equation `(e9)`, line 264). -/
@[expose] def logThreeVarSDESolution (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    (w : ℝ≥0 → Fin 3 → ℝ) : ℝ≥0 → Fin 3 → ℝ :=
  Classical.epsilon fun V ↦
    SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
      (logVec u₀) (diagNoisePath σ w) V

/-- Definitional unfolding of `logThreeVarSDESolution`. -/
theorem logThreeVarSDESolution_def (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    (w : ℝ≥0 → Fin 3 → ℝ) :
    logThreeVarSDESolution p u₀ σ w =
      Classical.epsilon fun V ↦
        SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
          (logVec u₀) (diagNoisePath σ w) V := rfl

/-- `logThreeVarSDESolution p u₀ σ w` solves the logarithmic three-variable additive-noise
SDE `(10)` on `[0, ∞)` whenever `p.IsStandard`, `0 < u₀ i`, and `w` is continuous with `w 0 = 0`. -/
theorem solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0) :
    SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
      (logVec u₀) (diagNoisePath σ w) (logThreeVarSDESolution p u₀ σ w) :=
  Classical.epsilon_spec (existsUnique_pathwise_logThreeVarSDE hp hu₀ σ hw_cont hw0).exists

/-- Any pathwise solution of the logarithmic three-variable additive-noise SDE `(10)` coincides
with `logThreeVarSDESolution p u₀ σ w`. -/
theorem eq_logThreeVarSDESolution_of_solvesPathwise {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {σ : Fin 3 → ℝ}
    {w V : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0)
    (hV : SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
      (logVec u₀) (diagNoisePath σ w) V) :
    V = logThreeVarSDESolution p u₀ σ w :=
  hV.unique_logThreeVarField
    (solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ hw_cont hw0)

/-- Sample-path continuity of `logThreeVarSDESolution p u₀ σ w`. -/
theorem continuous_logThreeVarSDESolution {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0) :
    Continuous (logThreeVarSDESolution p u₀ σ w) :=
  (solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ hw_cont hw0).continuous

/-- Initial condition `logThreeVarSDESolution p u₀ σ w 0 = logVec u₀` (`Gumilev9.tex`, line 270). -/
theorem logThreeVarSDESolution_apply_zero {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {w : ℝ≥0 → Fin 3 → ℝ} (hw_cont : Continuous w) (hw0 : w 0 = 0) :
    logThreeVarSDESolution p u₀ σ w 0 = logVec u₀ :=
  (solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ hw_cont hw0).apply_zero

/-- `(ℱ_t)`-adaptedness of `logThreeVarSDESolution` obtained as the pointwise limit of the
adapted truncated solutions `truncatedLogThreeVarSDESolution` along an exhausting prism sequence
(`Gumilev9.tex`, lines 517–522, 650–654). -/
theorem adapted_logThreeVarSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {W : ℝ≥0 → Ω → Fin 3 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (hW0 : ∀ ω, W 0 ω = 0) (t : ℝ≥0) (i : Fin 3) :
    Measurable[ℱ t]
      (fun ω ↦ logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t i) := by
  let : MeasurableSpace Ω := ℱ t
  obtain ⟨a, b, c, hseq⟩ := exists_isPrismSequence hp u₀ zero_lt_one
  let V_trunc : ℕ → Ω → ℝ := fun n ω ↦
    truncatedLogThreeVarSDESolution p (a n) (b n) (c n) u₀ σ (fun s ↦ W s ω) t i
  have hV_trunc_meas : ∀ n : ℕ, Measurable (V_trunc n) := fun n ↦
    adapted_truncatedLogThreeVarSDESolution_at_level hseq zero_le_one n σ hW_cont hW_adap t i
  refine measurable_of_tendsto_metrizable hV_trunc_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  let Vω := logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω)
  have hVω_sol := solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ
    (hW_cont ω) (hW0 ω)
  have hcomp : IsCompact (Vω '' Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.image_of_continuousOn hVω_sol.continuous.continuousOn
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  have htend : ∀ r : ℝ, Tendsto (fun n : ℕ ↦ r + (n : ℝ) * 1) atTop atTop := fun r ↦
    tendsto_atTop_add_const_left atTop r
      (Tendsto.atTop_mul_const zero_lt_one tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((htend (Real.log (a 0))).eventually_ge_atTop R)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((htend (Real.log (b 0))).eventually_ge_atTop R)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((htend (Real.log (c 0))).eventually_ge_atTop R)
  let N := max N₀ (max N₁ N₂)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  obtain ⟨han, hbn, hcn⟩ := hseq.one_lt zero_le_one n
  have hmem_prism : ∀ s ∈ Icc (0 : ℝ≥0) t, Vω s ∈ logPrism (a n) (b n) (c n) := by
    intro s hs
    have hnorm : ‖Vω s‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR (mem_image_of_mem Vω hs)
    have h0 : Vω s 0 ≤ Real.log (a n) := by
      have hi : Vω s 0 ≤ ‖Vω s‖ := (le_abs_self _).trans (norm_le_pi_norm (Vω s) 0)
      have hlog := (hseq.log_linear_lower n).1
      have hN := hN₀ n (le_trans (le_max_left _ _) hn)
      linarith
    have h1 : Vω s 1 ≤ Real.log (b n) := by
      have hi : Vω s 1 ≤ ‖Vω s‖ := (le_abs_self _).trans (norm_le_pi_norm (Vω s) 1)
      have hlog := (hseq.log_linear_lower n).2.1
      have hN := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
      linarith
    have h2 : Vω s 2 ≤ Real.log (c n) := by
      have hi : Vω s 2 ≤ ‖Vω s‖ := (le_abs_self _).trans (norm_le_pi_norm (Vω s) 2)
      have hlog := (hseq.log_linear_lower n).2.2
      have hN := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
      linarith
    exact ⟨h0, h1, h2⟩
  let Vₙω := truncatedLogThreeVarSDESolution p (a n) (b n) (c n) u₀ σ (fun s ↦ W s ω)
  have hVₙω_sol := solvesPathwiseVecAdditiveSDE_truncatedLogThreeVarSDESolution p han hbn hcn
    u₀ σ (hW_cont ω)
  obtain ⟨K, B, hdrift⟩ := isUniformVectorDrift_truncatedLogThreeVarField p han hbn hcn
  have hlog_cont : Continuous (logThreeVarField p) := (logThreeVarField_contDiff p).continuous
  let u : ℝ → ℝ := fun r ↦ ∑ j : Fin 3, |Vₙω r.toNNReal j - Vω r.toNNReal j|
  have hu_cont : Continuous u := continuous_finsetSum Finset.univ fun j _ ↦
    continuous_abs.comp
      (((continuous_apply j).comp hVₙω_sol.continuous).comp continuous_real_toNNReal
        |>.sub (((continuous_apply j).comp hVω_sol.continuous).comp continuous_real_toNNReal))
  have hu_le : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), u r ≤ (3 * K) * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have _hr₀_le : r₀ ≤ t := by exact_mod_cast hr₀_coe.le.trans hr.2
    have hcoord (j : Fin 3) : |Vₙω r₀ j - Vω r₀ j| ≤ K * ∫ s in (0 : ℝ)..r, u s := by
      have hi1 := hdrift.intervalIntegrable_comp hVₙω_sol.continuous j 0 r
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ logThreeVarField p (Vω s.toNNReal) j) volume 0 r :=
        ((continuous_apply j).comp
          (hlog_cont.comp
            (hVω_sol.continuous.comp continuous_real_toNNReal))).intervalIntegrable 0 r
      have h1 := hVₙω_sol.eq_at r₀ j
      have h2 := hVω_sol.eq_at r₀ j
      rw [hr₀_coe] at h1 h2
      have hdiff : Vₙω r₀ j - Vω r₀ j =
          ∫ s in (0 : ℝ)..r,
            (truncatedLogThreeVarField p (a n) (b n) (c n) (Vₙω s.toNNReal) j -
              logThreeVarField p (Vω s.toNNReal) j) := by
        dsimp only [Vₙω, Vω]
        rw [h1, h2, intervalIntegral.integral_sub hi1 hi2]
        ring
      rw [hdiff]
      calc |∫ s in (0 : ℝ)..r,
            (truncatedLogThreeVarField p (a n) (b n) (c n) (Vₙω s.toNNReal) j -
              logThreeVarField p (Vω s.toNNReal) j)|
          ≤ ∫ s in (0 : ℝ)..r,
              |truncatedLogThreeVarField p (a n) (b n) (c n) (Vₙω s.toNNReal) j -
                logThreeVarField p (Vω s.toNNReal) j| :=
            intervalIntegral.abs_integral_le_integral_abs hr.1
        _ ≤ ∫ s in (0 : ℝ)..r, K * u s := by
            refine intervalIntegral.integral_mono_on hr.1
              ((hi1.sub hi2).abs) ((hu_cont.const_mul K).intervalIntegrable 0 r) fun s hs ↦ ?_
            have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
            have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
              ⟨by positivity, NNReal.coe_le_coe.mp (hs_coe.le.trans (hs.2.trans hr.2))⟩
            rw [← truncatedLogThreeVarField_eq_of_mem_logPrism p han hbn hcn (hmem_prism _ hs_mem)]
            exact hdrift.lipschitz_le s _ _ j
        _ = K * ∫ s in (0 : ℝ)..r, u s := intervalIntegral.integral_const_mul K _
    calc u r = ∑ j : Fin 3, |Vₙω r₀ j - Vω r₀ j| := rfl
      _ ≤ ∑ _j : Fin 3, K * ∫ s in (0 : ℝ)..r, u s := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (3 * K) * ∫ s in (0 : ℝ)..r, u s := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hut0 := gronwall_zero_of_le_integral hu_cont
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (by norm_num) hdrift.nonneg_K) hu_le ⟨t.coe_nonneg, le_rfl⟩
  have hterm : |Vₙω t i - Vω t i| ≤ 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin 3 ↦ |Vₙω t j - Vω t j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hu_eq : u (t : ℝ) = ∑ j : Fin 3, |Vₙω t j - Vω t j| := by simp [u]
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hterm)

end PrismBarrierAndPathwise

/-! ### 4. Lemma 4.1 and Multiplicative-Noise SDE `(11)`
(`Gumilev9.tex`, lines 264–294) -/

section LemmaFourOne

/-- **Lemma 4.1 (, `Gumilev9.tex`, lines 292–294) for the logarithmic SDE `(10)`**:
under the standing parameter regime `p.IsStandard`, strictly positive initial data `u₀ > 0`,
noise amplitudes `σ : Fin 3 → ℝ`, and any continuous `(ℱ_t)`-adapted driver `W` with `W 0 = 0`,
the logarithmic system `(10)` has a unique continuous `(ℱ_t)`-adapted strong solution `V` on
`[0, ∞)`. -/
theorem existsUnique_logThreeVarSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {W : ℝ≥0 → Ω → Fin 3 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (hW0 : ∀ ω, W 0 ω = 0) :
    ∃! V : ℝ≥0 → Ω → Fin 3 → ℝ,
      (∀ ω, Continuous (fun t ↦ V t ω)) ∧
      (∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ V t ω i)) ∧
      (∀ ω, SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
        (logVec u₀) (diagNoisePath σ (fun s ↦ W s ω)) (fun t ↦ V t ω)) := by
  let V : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω ↦ logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t
  refine ⟨V, ⟨fun ω ↦ continuous_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0 ω),
    fun t i ↦ adapted_logThreeVarSDESolution hp hu₀ σ hW_cont hW_adap hW0 t i,
    fun ω ↦ solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0 ω)⟩,
    ?_⟩
  rintro V' ⟨_, _, hV'⟩
  ext t ω i
  exact congrFun (congrFun (eq_logThreeVarSDESolution_of_solvesPathwise hp hu₀
    (hW_cont ω) (hW0 ω) (hV' ω)) t) i

/-- Exponential population process `X(t, ω) = expVec (V(t, ω))` associated to the unique strong
solution `V` of the logarithmic SDE `(10)` (`Gumilev9.tex`, line 275). -/
@[expose] def expLogThreeVarSDESolution {Ω : Type*} (p : ThreeVarParams) (u₀ : Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (W : ℝ≥0 → Ω → Fin 3 → ℝ) (t : ℝ≥0) (ω : Ω) : Fin 3 → ℝ :=
  expVec (logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t)

/-- Definitional unfolding of `expLogThreeVarSDESolution`. -/
theorem expLogThreeVarSDESolution_def {Ω : Type*} (p : ThreeVarParams) (u₀ : Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (W : ℝ≥0 → Ω → Fin 3 → ℝ) :
    expLogThreeVarSDESolution p u₀ σ W =
      fun t ω ↦ expVec (logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t) := rfl

/-- Coordinatewise evaluation of `expLogThreeVarSDESolution`. -/
@[grind =]
theorem expLogThreeVarSDESolution_apply {Ω : Type*} (p : ThreeVarParams) (u₀ : Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (W : ℝ≥0 → Ω → Fin 3 → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin 3) :
    expLogThreeVarSDESolution p u₀ σ W t ω i =
      Real.exp (logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t i) := rfl

/-- **Lemma 4.1 strict positivity, continuity, adaptedness, and log-uniqueness for
`(X, Y, Z) = (exp V₁, exp V₂, exp V₃)` (`Gumilev9.tex`, lines 275, 292–294)**:
`X := expLogThreeVarSDESolution p u₀ σ W` is strictly positive, continuous in `t`,
`(ℱ_t)`-adapted, starts at `u₀`, satisfies `logVec (X t ω) = V t ω`, and is the unique strictly
positive process whose logarithm solves eq. `(10)`. -/
theorem expLogThreeVarSDE_pos_and_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {W : ℝ≥0 → Ω → Fin 3 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (hW0 : ∀ ω, W 0 ω = 0) :
    let X := expLogThreeVarSDESolution p u₀ σ W
    (∀ (t : ℝ≥0) (ω : Ω) (i : Fin 3), 0 < X t ω i) ∧
    (∀ ω, Continuous (fun t ↦ X t ω)) ∧
    (∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ X t ω i)) ∧
    (∀ (ω : Ω) (i : Fin 3), X 0 ω i = u₀ i) ∧
    (∀ (t : ℝ≥0) (ω : Ω), logVec (X t ω) = logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t) ∧
    (∀ Y : ℝ≥0 → Ω → Fin 3 → ℝ,
      (∀ t ω i, 0 < Y t ω i) →
      (∀ ω, SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
        (logVec u₀) (diagNoisePath σ (fun s ↦ W s ω)) (fun t ↦ logVec (Y t ω))) →
      Y = X) := by
  dsimp only
  refine ⟨fun t ω i ↦ Real.exp_pos _, fun ω ↦ continuous_pi fun i ↦
    Real.continuous_exp.comp ((continuous_apply i).comp
      (continuous_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0 ω))),
    fun t i ↦ Real.measurable_exp.comp
      (adapted_logThreeVarSDESolution hp hu₀ σ hW_cont hW_adap hW0 t i),
    fun ω i ↦ ?_, fun t ω ↦ ?_, fun Y hY_pos hY_sol ↦ ?_⟩
  · rw [expLogThreeVarSDESolution_apply,
      logThreeVarSDESolution_apply_zero hp hu₀ σ (hW_cont ω) (hW0 ω),
      logVec_apply, Real.exp_log (hu₀ i)]
  · ext i
    rw [logVec_apply, expLogThreeVarSDESolution_apply, Real.log_exp]
  · ext t ω i
    have hlog_eq := eq_logThreeVarSDESolution_of_solvesPathwise hp hu₀
      (hW_cont ω) (hW0 ω) (hY_sol ω)
    have hcoord := congrFun (congrFun hlog_eq t) i
    simp only [logVec_apply] at hcoord
    rw [expLogThreeVarSDESolution_apply, ← hcoord, Real.exp_log (hY_pos t ω i)]

/-- **Lemma 4.1 (, `Gumilev9.tex`, lines 276–294) Itô SDE `(11)` on
`MultiWienerSpace (Fin 3)`**: driven by three independent standard Brownian motions
`W_i = multiWienerCoord i`, the exponential solution `X := expLogThreeVarSDESolution p u₀ σ W` is
an `IsMultiLocalItoProcess` in each coordinate `i : Fin 3` starting at `u₀ i`, with Itô drift
`X t ω i * (threeVarRate p i * threeVarBracket p (X t ω) i + (σ i) ^ 2 / 2)` and diffusion
`j ↦ if j = i then σ i * X t ω i else 0`. -/
theorem expLogThreeVarSDE_isMultiLocalItoProcess {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    (i : Fin 3) :
    let W : ℝ≥0 → MultiWienerSpace (Fin 3) → Fin 3 → ℝ :=
      fun t ω j ↦ multiWienerCoord j t ω
    let X := expLogThreeVarSDESolution p u₀ σ W
    IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun _ ↦ u₀ i)
      (fun t ω ↦ X t ω i * (threeVarRate p i * threeVarBracket p (X t ω) i + (σ i) ^ 2 / 2))
      (fun j t ω ↦ by classical exact if j = i then σ i * X t ω i else 0) := by
  classical
  dsimp only
  let W : ℝ≥0 → MultiWienerSpace (Fin 3) → Fin 3 → ℝ :=
    fun t ω j ↦ multiWienerCoord j t ω
  have hW_cont : ∀ ω, Continuous (fun t ↦ W t ω) := fun ω ↦
    continuous_pi fun j ↦ continuous_multiWienerCoord j ω
  have hW_adap : ∀ (t : ℝ≥0) (j : Fin 3),
      Measurable[multiWienerFiltration (Fin 3) t] (fun ω ↦ W t ω j) := fun t j ↦
    adapted_multiWienerCoord j t
  have hW0 : ∀ ω, W 0 ω = 0 := fun ω ↦ by
    ext j
    exact multiWienerCoord_zero j ω
  let V : ℝ≥0 → MultiWienerSpace (Fin 3) → ℝ :=
    fun t ω ↦ logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t i
  let μ : ℝ≥0 → MultiWienerSpace (Fin 3) → ℝ :=
    fun t ω ↦ logThreeVarField p (logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t) i
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) := fun ω ↦
    (continuous_apply i).comp (continuous_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0 ω))
  have hV_adap : StronglyAdapted (multiWienerFiltration (Fin 3)) V := fun t ↦
    (adapted_logThreeVarSDESolution hp hu₀ σ hW_cont hW_adap hW0 t i).stronglyMeasurable
  have hV_pred : IsStronglyPredictable (multiWienerFiltration (Fin 3)) V :=
    hV_adap.isStronglyPredictable_of_continuous hV_cont
  have hlog_cont : Continuous (logThreeVarField p) := (logThreeVarField_contDiff p).continuous
  have hμ_cont : ∀ ω, Continuous (fun t ↦ μ t ω) := fun ω ↦
    (continuous_apply i).comp
      (hlog_cont.comp (continuous_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0 ω)))
  have hμ_adap : StronglyAdapted (multiWienerFiltration (Fin 3)) μ := fun t ↦ by
    let : MeasurableSpace (MultiWienerSpace (Fin 3)) := multiWienerFiltration (Fin 3) t
    have hVvec_meas : Measurable
        (fun ω ↦ logThreeVarSDESolution p u₀ σ (fun s ↦ W s ω) t) :=
      measurable_pi_iff.mpr fun j ↦
        adapted_logThreeVarSDESolution hp hu₀ σ hW_cont hW_adap hW0 t j
    exact (((continuous_apply i).comp hlog_cont).measurable.comp hVvec_meas).stronglyMeasurable
  have hμ_pred : IsStronglyPredictable (multiWienerFiltration (Fin 3)) μ :=
    hμ_adap.isStronglyPredictable_of_continuous hμ_cont
  have hμ_bdd : ∀ᵐ ω ∂(multiWienerMeasure (Fin 3)),
      ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |μ s ω| ≤ C := by
    refine Filter.Eventually.of_forall fun ω T ↦ ?_
    have hcomp : IsCompact ((fun s : ℝ≥0 ↦ μ s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hμ_cont ω).continuousOn
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall 0
    exact ⟨C, fun s hs ↦ by
      simpa [mem_closedBall, dist_zero_right] using hC (mem_image_of_mem _ ⟨hs.1.le, hs.2⟩)⟩
  have hV_eq : ∀ (t : ℝ≥0) (ω : MultiWienerSpace (Fin 3)),
      V t ω = Real.log (u₀ i) + (∫ s in (0 : ℝ)..(t : ℝ), μ s.toNNReal ω) +
        σ i * multiWienerCoord i t ω := by
    intro t ω
    have hsol := solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ
      (hW_cont ω) (hW0 ω)
    have heq := hsol.eq_at t i
    simpa [V, μ, logVec_apply, diagNoisePath_apply, W, multiWienerCoord_zero] using heq
  have hbase := isMultiLocalItoProcess_exp_of_const_additive
    (v₀ := Real.log (u₀ i)) (c := σ i) (k := i)
    hV_cont hV_pred hμ_pred hμ_bdd hV_eq
  rw [Real.exp_log (hu₀ i)] at hbase
  have hdrift_eq :
      (fun t ω ↦ Real.exp (V t ω) * (μ t ω + (σ i) ^ 2 / 2)) =
      (fun t ω ↦ expLogThreeVarSDESolution p u₀ σ W t ω i *
        (threeVarRate p i * threeVarBracket p (expLogThreeVarSDESolution p u₀ σ W t ω) i +
          (σ i) ^ 2 / 2)) := by
    ext t ω
    simp [V, μ, expLogThreeVarSDESolution_def, logThreeVarField_apply, expVec_apply]
  rw [hdrift_eq] at hbase
  convert hbase using 1
  · rfl
  · ext j t ω
    split_ifs <;> simp [V, W, expLogThreeVarSDESolution_apply, mul_comm]

private lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (T : ℝ≥0) : IntegrableOn f (Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine (integrableOn_const (C := max C 0) (hs := by simp)
    (hC := ENNReal.coe_ne_top)).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs]
  have hs' : |f s| ≤ C := by simpa [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩
  exact hs'.trans (le_max_left C 0)

private lemma multiLocalItoIntegral_diag_const_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ W i t ω))
    (hW0 : ∀ (i : Fin 3) (ω : Ω), W i 0 ω = 0)
    (σ : Fin 3 → ℝ) (i : Fin 3) :
    multiLocalItoIntegral hW (fun j _ _ ↦ by classical exact if j = i then σ i else 0) ≡ᵐ[P]
      fun t ω ↦ σ i * W i t ω := by
  classical
  have hcoord (j : Fin 3) :
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun _ _ ↦ if j = i then σ i else 0) ≡ᵐ[P]
      fun t ω ↦ if j = i then σ i * W i t ω else 0 := by
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hconst := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_const_indist
        (.of_forall (hcW j)) (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ ↦ σ j)
      filter_upwards [hconst] with ω hω t
      simpa [hW0 j ω] using hω t
    · simp only [hji, ↓reduceIte]
      exact (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist
        (.of_forall (hcW j))
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hω j t, Finset.sum_ite_eq']
  simp

/-- **Arbitrary-space Itô SDE `(11)` solution property (`Gumilev9.tex`, lines
276–294)**: on any filtered probability space carrying three independent continuous filtered
Brownian motions `hW`, the exponential process `expLogThreeVarSDESolution p u₀ σ Wvec` solves
the multiplicative Itô SDE `(11)` in the sense of `SolvesVecItoSDE`. -/
theorem expLogThreeVarSDE_solvesVecItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ W i t ω))
    (hW0 : ∀ (i : Fin 3) (ω : Ω), W i 0 ω = 0)
    {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ) :
    let Wvec : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω j ↦ W j t ω
    let X := expLogThreeVarSDESolution p u₀ σ Wvec
    SolvesVecItoSDE hW u₀
      (fun _ x i ↦ x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2))
      (fun _ x i j ↦ by classical exact if j = i then σ i * x i else 0) X := by
  classical
  dsimp only
  let Wvec : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω j ↦ W j t ω
  have hW_cont : ∀ ω, Continuous (fun t ↦ Wvec t ω) := fun ω ↦
    continuous_pi fun j ↦ hcW j ω
  have hW_adap : ∀ (t : ℝ≥0) (j : Fin 3), Measurable[ℱ t] (fun ω ↦ Wvec t ω j) := fun t j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted t
  have hW0' : ∀ ω, Wvec 0 ω = 0 := fun ω ↦ funext fun j ↦ hW0 j ω
  let V : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω ↦ logThreeVarSDESolution p u₀ σ (fun s ↦ Wvec s ω) t
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) := fun ω ↦
    continuous_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0' ω)
  have hV_pred (i : Fin 3) : IsStronglyPredictable ℱ (fun t ω ↦ V t ω i) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦
        (adapted_logThreeVarSDESolution hp hu₀ σ hW_cont hW_adap hW0' t i).stronglyMeasurable)
      fun ω ↦ (continuous_apply i).comp (hV_cont ω)
  have hlog_cont : Continuous (logThreeVarField p) := (logThreeVarField_contDiff p).continuous
  have hb_int (i : Fin 3) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun (s : ℝ≥0) ↦ logThreeVarField p (V s ω) i) (Ioc 0 T) nnvolume :=
    .of_forall fun ω T ↦ integrableOn_Ioc_nnvolume_of_continuous
      ((continuous_apply i).comp (hlog_cont.comp (hV_cont ω))) T
  have hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin 3, |σ i| ≤ C := fun _ ↦
    ⟨∑ j : Fin 3, |σ j|, fun _ _ i ↦
      Finset.single_le_sum (f := fun j : Fin 3 ↦ |σ j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)⟩
  have hV_eq (i : Fin 3) : (fun t ω ↦ V t ω i) ≡ᵐ[P] fun t ω ↦
      Real.log (u₀ i) +
        (∫ (s : ℝ≥0) in Ioc 0 t, logThreeVarField p (V s ω) i ∂nnvolume) +
        multiLocalItoIntegral hW (fun j _ _ ↦ if j = i then σ i else 0) t ω := by
    filter_upwards [multiLocalItoIntegral_diag_const_indist hW hcW hW0 σ i] with ω hω t
    have heq :=
      (solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0' ω)).eq_at t i
    have h0 : diagNoisePath σ (fun s ↦ Wvec s ω) 0 i = 0 := by
      rw [diagNoisePath_apply]
      simp [Wvec, hW0 i ω]
    dsimp only [V]
    rw [heq, logVec_apply, h0, sub_zero, diagNoisePath_apply, ← hω t,
      integral_Ioc_nnvolume_eq_intervalIntegral (fun s ↦ logThreeVarField p (V s ω) i) t]
  exact solvesVecItoSDE_exp_of_additive hW (fun i ↦ .of_forall (hcW i)) hu₀
    (b_log := fun _ v ↦ logThreeVarField p v) (σ_fn := fun _ i ↦ σ i)
    hV_pred (.of_forall hV_cont) hb_int (fun _ ↦ measurable_const) hσ_bdd (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by split_ifs <;> rfl) hV_eq

/-- **Direct Itô SDE `(11)` uniqueness without a priori positivity (`Gumilev9.tex`, lines
280–294)**: any `SolvesVecItoSDE` solution `Y` (without assuming `0 < Y`) on an arbitrary filtered
probability space `(Ω, ℱ, P)` is `P`-indistinguishable from
`expLogThreeVarSDESolution p u₀ σ Wvec`. -/
theorem expLogThreeVarSDE_unique_solvesVecItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ W i t ω))
    (hW0 : ∀ (i : Fin 3) (ω : Ω), W i 0 ω = 0)
    {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {Y : ℝ≥0 → Ω → Fin 3 → ℝ}
    (hY : SolvesVecItoSDE hW u₀
      (fun _ x i ↦ x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2))
      (fun _ x i j ↦ by classical exact if j = i then σ i * x i else 0) Y) :
    let Wvec : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω j ↦ W j t ω
    Y ≡ᵐ[P] expLogThreeVarSDESolution p u₀ σ Wvec := by
  classical
  dsimp only
  let Wvec : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω j ↦ W j t ω
  have hW_cont : ∀ ω, Continuous (fun t ↦ Wvec t ω) := fun ω ↦
    continuous_pi fun j ↦ hcW j ω
  have hW0' : ∀ ω, Wvec 0 ω = 0 := fun ω ↦ funext fun j ↦ hW0 j ω
  let noise : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω ↦ diagNoisePath σ (fun s ↦ Wvec s ω) t
  have hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin 3, |σ i| ≤ C := fun _ ↦
    ⟨∑ j : Fin 3, |σ j|, fun _ _ i ↦
      Finset.single_le_sum (f := fun j : Fin 3 ↦ |σ j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)⟩
  have hnoise_eq (i : Fin 3) :
      multiLocalItoIntegral hW (fun j _ _ ↦ by classical exact if j = i then σ i else 0) ≡ᵐ[P]
        fun t ω ↦ noise t ω i :=
    multiLocalItoIntegral_diag_const_indist hW hcW hW0 σ i
  have hdrift : ∀ (t : ℝ) (x : Fin 3 → ℝ), (∀ i : Fin 3, 0 < x i) → ∀ i : Fin 3,
      x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2) =
        x i * (logThreeVarField p (fun j ↦ Real.log (x j)) i + (σ i) ^ 2 / 2) := by
    intro _ x hx i
    have hexp : expVec (fun j ↦ Real.log (x j)) = x := funext fun j ↦ Real.exp_log (hx j)
    rw [logThreeVarField_apply, hexp]
  have hV_sol : ∀ᵐ ω ∂P, SolvesPathwiseVecAdditiveSDE (fun _ v ↦ logThreeVarField p v)
      (fun i ↦ Real.log (u₀ i)) (fun t ↦ noise t ω)
      (fun t ↦ logThreeVarSDESolution p u₀ σ (fun s ↦ Wvec s ω) t) :=
    .of_forall fun ω ↦
      solvesPathwiseVecAdditiveSDE_logThreeVarSDESolution hp hu₀ σ (hW_cont ω) (hW0' ω)
  exact eq_indist_exp_of_solvesVecItoSDE hW (fun i ↦ .of_forall (hcW i)) hu₀
    (b_log := fun _ v ↦ logThreeVarField p v) (σ_fn := fun _ i ↦ σ i)
    (fun _ ↦ measurable_const) hσ_bdd
    (.of_forall fun ω ↦ continuous_diagNoisePath σ (hW_cont ω))
    (.of_forall fun ω ↦ diagNoisePath_zero σ (w := fun s ↦ Wvec s ω) (hW0' ω))
    hnoise_eq hdrift (fun _ _ _ _ ↦ by split_ifs <;> rfl) hV_sol
    (fun ω T V₁ V₂ _ _ hc₁ hc₂ heq₁ heq₂ ↦
      eqOn_Icc_of_integral_eq_logThreeVar p hc₁ hc₂ heq₁ heq₂)
    hY

/-- **Full strong existence and indistinguishability-uniqueness for the multiplicative Itô SDE
`(11)` (, `Gumilev9.tex`, Lemma `l1`, lines 280–294)**: on any filtered probability
space carrying independent continuous filtered Brownian motions `hW`, there exists a strictly
positive, continuous, `(ℱ_t)`-adapted `SolvesVecItoSDE` solution `X`, and every `SolvesVecItoSDE`
solution `Y` (with no positivity assumption) is `P`-indistinguishable from `X`. -/
theorem exists_indist_unique_threeVarItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ W i t ω))
    (hW0 : ∀ (i : Fin 3) (ω : Ω), W i 0 ω = 0)
    {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ) :
    ∃ X : ℝ≥0 → Ω → Fin 3 → ℝ,
      SolvesVecItoSDE hW u₀
        (fun _ x i ↦ x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2))
        (fun _ x i j ↦ by classical exact if j = i then σ i * x i else 0) X ∧
      (∀ (t : ℝ≥0) (ω : Ω) (i : Fin 3), 0 < X t ω i) ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ (t : ℝ≥0) (i : Fin 3), Measurable[ℱ t] (fun ω ↦ X t ω i)) ∧
      (∀ Y : ℝ≥0 → Ω → Fin 3 → ℝ,
        SolvesVecItoSDE hW u₀
          (fun _ x i ↦ x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2))
          (fun _ x i j ↦ by classical exact if j = i then σ i * x i else 0) Y →
        Y ≡ᵐ[P] X) := by
  let Wvec : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω j ↦ W j t ω
  have hW_cont : ∀ ω, Continuous (fun t ↦ Wvec t ω) := fun ω ↦
    continuous_pi fun j ↦ hcW j ω
  have hW_adap : ∀ (t : ℝ≥0) (j : Fin 3), Measurable[ℱ t] (fun ω ↦ Wvec t ω j) := fun t j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted t
  have hW0' : ∀ ω, Wvec 0 ω = 0 := fun ω ↦ funext fun j ↦ hW0 j ω
  obtain ⟨hpos, hcont, hadap, _, _, _⟩ :=
    expLogThreeVarSDE_pos_and_adapted hp hu₀ σ hW_cont hW_adap hW0'
  exact ⟨expLogThreeVarSDESolution p u₀ σ Wvec,
    expLogThreeVarSDE_solvesVecItoSDE hW hcW hW0 hp hu₀ σ,
    hpos, hcont, hadap,
    fun Y hY ↦ expLogThreeVarSDE_unique_solvesVecItoSDE hW hcW hW0 hp hu₀ σ hY⟩

/-- **Direct uniqueness on `MultiWienerSpace (Fin 3)` (`Gumilev9.tex`, lines 280–294)**: any
process `Y` whose coordinates are `IsMultiLocalItoProcess` solutions of the multiplicative Itô
SDE `(11)` (with no positivity or `logVec` hypothesis) is `multiWienerMeasure (Fin 3)`-
indistinguishable from `expLogThreeVarSDESolution p u₀ σ (fun t ω j ↦ multiWienerCoord j t ω)`. -/
theorem expLogThreeVarSDE_unique_isMultiLocalItoProcess {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (σ : Fin 3 → ℝ)
    {Y : ℝ≥0 → MultiWienerSpace (Fin 3) → Fin 3 → ℝ}
    (hY : ∀ i : Fin 3, IsMultiLocalItoProcess (fun t ω ↦ Y t ω i) (fun _ ↦ u₀ i)
      (fun t ω ↦ Y t ω i * (threeVarRate p i * threeVarBracket p (Y t ω) i + (σ i) ^ 2 / 2))
      (fun j t ω ↦ by classical exact if j = i then σ i * Y t ω i else 0)) :
    Y ≡ᵐ[multiWienerMeasure (Fin 3)]
      expLogThreeVarSDESolution p u₀ σ (fun t ω j ↦ multiWienerCoord j t ω) := by
  have hdrift_cont : Continuous (Function.uncurry fun (_ : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) ↦
      x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2)) := by
    have hbr : Continuous (threeVarBracket p) := (threeVarBracket_contDiff p).continuous
    refine continuous_pi fun i ↦ ?_
    exact ((continuous_apply i).comp continuous_snd).mul
      ((continuous_const.mul ((continuous_apply i).comp (hbr.comp continuous_snd))).add
        continuous_const)
  have hY_sde := (solvesVecItoSDE_multiWiener_iff
    (drift := fun _ x i ↦ x i * (threeVarRate p i * threeVarBracket p x i + (σ i) ^ 2 / 2))
    (diff := fun _ x i j ↦ by classical exact if j = i then σ i * x i else 0)
    hdrift_cont.measurable).mpr hY
  exact expLogThreeVarSDE_unique_solvesVecItoSDE isFilteredIndepPreBrownian_multiWienerCoord
    continuous_multiWienerCoord multiWienerCoord_zero hp hu₀ σ hY_sde

end LemmaFourOne

end Papers.arxiv_2201_12873

end
end
