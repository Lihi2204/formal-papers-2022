module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v2),
   https://arxiv.org/abs/2204.00875v2, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_00875.InvolutionTheorem

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Application I: Heat Exchange Problem

This module formalizes Application I (the quantum two-point measurement heat exchange problem and
its Exchange Fluctuation Theorem specialization, Eqs. (13)–(17)) of Domingos S. P. Salazar,
*Lower bound for entropy production rate in stochastic systems far from equilibrium*
(`arXiv:2204.00875v2`).

## Main declarations

* `Papers.arxiv_2204_00875.twoPointJumpProb`, `Papers.arxiv_2204_00875.energyGapSupport`,
  `Papers.arxiv_2204_00875.EnergyGapType`, `Papers.arxiv_2204_00875.energyGapMass`,
  `Papers.arxiv_2204_00875.energyGapPMF`: two-point projective energy measurement distribution
  $P(\Delta E)$ (Eq. (13)) induced by an initial density matrix $\rho_0$ and quantum channel $\Phi$.
* `Papers.arxiv_2204_00875.negEnergyGap`,
  `Papers.arxiv_2204_00875.heat_exchange_eInvolutionKLBound_le_klDiv`,
  `Papers.arxiv_2204_00875.heat_exchange_involutionKLBound_le_toReal_klDiv`: general
  heat-exchange KL–TV lower bound $D[P(\Delta E) \mid P(-\Delta E)] \ge B(w)$ (Eqs. (14)–(15)).
* `Papers.arxiv_2204_00875.avgEntropyProdXFT`, `Papers.arxiv_2204_00875.probPosEntropyXFT`,
  `Papers.arxiv_2204_00875.probNegEntropyXFT`,
  `Papers.arxiv_2204_00875.heat_exchange_xft_bound`,
  `Papers.arxiv_2204_00875.heat_exchange_second_law_violation_bound`: Exchange Fluctuation
  Theorem specialization $\langle \Sigma \rangle \ge B(\mathrm{Prob}(\Sigma > 0) -
  \mathrm{Prob}(\Sigma < 0))$ (Eqs. (16)–(17)) and apparent second-law violation bound
  $\mathrm{Prob}(\Sigma < 0) \le (1 - B^{-1}(\langle \Sigma \rangle)) / 2$.
* `Papers.arxiv_2204_00875.exists_heatExchange_qubit_witness`: non-degenerate `Fin 2` amplitude
  damping Kraus qubit witness.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v2`, lines 152–182):
* Eq. (13): `twoPointJumpProb`, `energyGapSupport`, `EnergyGapType`, `energyGapMass`,
  `energyGapPMF`.
* Eqs. (14)–(15): `negEnergyGap`, `heat_exchange_eInvolutionKLBound_le_klDiv`,
  `heat_exchange_involutionKLBound_le_toReal_klDiv`.
* Eqs. (16)–(17) and second-law violation bound: `avgEntropyProdXFT`, `probPosEntropyXFT`,
  `probNegEntropyXFT`, `heat_exchange_xft_bound`, `heat_exchange_second_law_violation_bound`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set
open scoped ComplexOrder ENNReal Matrix NNReal

/-! ### Two-point energy measurement setup (Eq. (13)) -/

section TwoPointMeasurement

/-- Each computational-basis projector $|i\rangle\langle i| = \mathrm{single}\,i\,i\,1$ is a
density matrix (`paper.tex:153`). -/
theorem isDensityMatrix_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Matrix.single i i (1 : ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, by simp [Matrix.trace, Matrix.single]⟩
  have hvec : Matrix.single i i (1 : ℂ) =
      Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
    ext a b
    by_cases hai : a = i <;> by_cases hbi : b = i
    · subst hai hbi; simp [Matrix.single, Matrix.vecMulVec_apply]
    · subst hai; simp [Matrix.single, Matrix.vecMulVec_apply, hbi, Ne.symm hbi]
    · subst hbi; simp [Matrix.single, Matrix.vecMulVec_apply, hai, Ne.symm hai]
    · simp [Matrix.single, Matrix.vecMulVec_apply, hai, Ne.symm hai]
  rw [hvec]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Applying a quantum channel `Φ` to a basis projector $|i\rangle\langle i|$ yields a density
matrix (`paper.tex:155`). -/
theorem isDensityMatrix_channel_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Matrix.IsQuantumChannel Φ) (i : ι) :
    (Φ (Matrix.single i i (1 : ℂ))).IsDensityMatrix :=
  hΦ.isDensityMatrix (isDensityMatrix_single_one i)

private lemma isDensityMatrix_re_diag_nonneg {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (i : ι) : 0 ≤ (ρ i i).re := by
  classical
  have hq := hρ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single i (1 : ℂ) = ρ i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  exact (Complex.nonneg_iff.mp (hval ▸ hq)).1

private lemma isDensityMatrix_sum_re_diag {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : ∑ i : ι, (ρ i i).re = 1 := by
  rw [← Complex.re_sum]; exact hρ.re_trace

/-- Joint two-point energy measurement transition probability
$P(j, i) = \langle j | \Phi(|i\rangle\langle i|) | j \rangle \langle i | \rho_0 | i \rangle$
(Eq. (13)). -/
def twoPointJumpProb {ι : Type*} [DecidableEq ι]
    (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (i j : ι) : ℝ :=
  (Φ (Matrix.single i i 1) j j).re * (ρ₀ i i).re

/-- Definitional unfolding of `twoPointJumpProb`. -/
theorem twoPointJumpProb_def {ι : Type*} [DecidableEq ι]
    (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (i j : ι) :
    twoPointJumpProb ρ₀ Φ i j = (Φ (Matrix.single i i 1) j j).re * (ρ₀ i i).re := by rfl

/-- Nonnegativity of the two-point measurement transition probability `twoPointJumpProb`. -/
theorem twoPointJumpProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Matrix.IsQuantumChannel Φ) (i j : ι) :
    0 ≤ twoPointJumpProb ρ₀ Φ i j :=
  mul_nonneg (isDensityMatrix_re_diag_nonneg (isDensityMatrix_channel_single_one hΦ i) j)
    (isDensityMatrix_re_diag_nonneg hρ₀ i)

/-- Normalization of `twoPointJumpProb` over all initial and final eigenstates `(i, j)`. -/
theorem sum_twoPointJumpProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Matrix.IsQuantumChannel Φ) :
    ∑ i : ι, ∑ j : ι, twoPointJumpProb ρ₀ Φ i j = 1 := by
  have hinner (i : ι) :
      ∑ j : ι, twoPointJumpProb ρ₀ Φ i j = (ρ₀ i i).re := by
    simp_rw [twoPointJumpProb_def, ← Finset.sum_mul,
      isDensityMatrix_sum_re_diag (isDensityMatrix_channel_single_one hΦ i), one_mul]
  simp_rw [hinner]
  exact isDensityMatrix_sum_re_diag hρ₀

/-- Finite set of attainable energy differences $\Delta E = E_j - E_i$ (Application I). -/
noncomputable def energyGapSupport {ι : Type*} [Fintype ι] (E : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ E p.2 - E p.1)

/-- Definitional unfolding of `energyGapSupport`. -/
theorem energyGapSupport_def {ι : Type*} [Fintype ι] (E : ι → ℝ) :
    energyGapSupport E = Finset.univ.image (fun p : ι × ι ↦ E p.2 - E p.1) := by rfl

/-- The set of energy gaps `energyGapSupport E` is closed under negation:
`-(E_j - E_i) = E_i - E_j`. -/
theorem neg_mem_energyGapSupport {ι : Type*} [Fintype ι] {E : ι → ℝ} {x : ℝ}
    (hx : x ∈ energyGapSupport E) :
    -x ∈ energyGapSupport E := by
  rw [energyGapSupport_def, Finset.mem_image] at hx ⊢
  obtain ⟨⟨i, j⟩, _, rfl⟩ := hx
  exact ⟨(j, i), Finset.mem_univ _, by ring⟩

/-- Subtype of energy gaps $\Delta E \in \{E_j - E_i \mid i, j \in \iota\}$. -/
abbrev EnergyGapType {ι : Type*} [Fintype ι] (E : ι → ℝ) : Type _ :=
  {x : ℝ // x ∈ energyGapSupport E}

/-- Real-valued probability mass $P(\Delta E)$ of energy variation $\Delta E$ (Eq. (13)):
$P(\Delta E) = \sum_{i, j : E_j - E_i = \Delta E} \langle j | \Phi(|i\rangle\langle i|) | j \rangle
\langle i | \rho_0 | i \rangle$. -/
noncomputable def energyGapMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (x : EnergyGapType E) : ℝ :=
  ∑ i : ι, ∑ j : ι, if E j - E i = x.1 then twoPointJumpProb ρ₀ Φ i j else 0

/-- Definitional unfolding of `energyGapMass`. -/
theorem energyGapMass_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (x : EnergyGapType E) :
    energyGapMass E ρ₀ Φ x =
      ∑ i : ι, ∑ j : ι, if E j - E i = x.1 then twoPointJumpProb ρ₀ Φ i j else 0 := by rfl

/-- Nonnegativity of `energyGapMass`. -/
theorem energyGapMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Matrix.IsQuantumChannel Φ)
    (x : EnergyGapType E) :
    0 ≤ energyGapMass E ρ₀ Φ x := by
  rw [energyGapMass_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact twoPointJumpProb_nonneg hρ₀ hΦ i j
  · exact le_rfl

/-- Normalization `∑ x, energyGapMass E ρ₀ Φ x = 1`. -/
theorem sum_energyGapMass_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Matrix.IsQuantumChannel Φ) :
    ∑ x : EnergyGapType E, energyGapMass E ρ₀ Φ x = 1 := by
  simp_rw [energyGapMass_def]
  rw [Finset.sum_comm]
  have hinner (i j : ι) :
      (∑ x : EnergyGapType E, if E j - E i = x.1 then twoPointJumpProb ρ₀ Φ i j else 0) =
        twoPointJumpProb ρ₀ Φ i j := by
    let x₀ : EnergyGapType E :=
      ⟨E j - E i, Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))⟩
    rw [Finset.sum_eq_single x₀]
    · simp [x₀]
    · intro x _ hne
      have hne' : E j - E i ≠ x.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ x₀) hmem
  have hrow (i : ι) :
      (∑ x : EnergyGapType E, ∑ j : ι,
          if E j - E i = x.1 then twoPointJumpProb ρ₀ Φ i j else 0) =
        ∑ j : ι, twoPointJumpProb ρ₀ Φ i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ hinner i j
  simp_rw [hrow]
  exact sum_twoPointJumpProb_eq_one hρ₀ hΦ

/-- Energy-gap probability mass function $P(\Delta E)$ on `EnergyGapType E` (Eq. (13)). -/
noncomputable def energyGapPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) :
    PMF (EnergyGapType E) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (energyGapMass E ρ₀ Φ x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ energyGapMass_nonneg E hρ₀ hΦ x),
      sum_energyGapMass_eq_one E hρ₀ hΦ, ENNReal.ofReal_one]

/-- Definitional unfolding of `energyGapPMF`. -/
theorem energyGapPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) :
    energyGapPMF E ρ₀ Φ hρ₀ hΦ =
      PMF.ofFintype (fun x ↦ ENNReal.ofReal (energyGapMass E ρ₀ Φ x)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ energyGapMass_nonneg E hρ₀ hΦ x),
          sum_energyGapMass_eq_one E hρ₀ hΦ, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `energyGapPMF`. -/
@[simp]
theorem energyGapPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) (x : EnergyGapType E) :
    energyGapPMF E ρ₀ Φ hρ₀ hΦ x = ENNReal.ofReal (energyGapMass E ρ₀ Φ x) :=
  PMF.ofFintype_apply _ _

/-- Real-valued pointwise probability `(energyGapPMF E ρ₀ Φ hρ₀ hΦ x).toReal` equals
`energyGapMass E ρ₀ Φ x`. -/
theorem toReal_energyGapPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) (x : EnergyGapType E) :
    (energyGapPMF E ρ₀ Φ hρ₀ hΦ x).toReal = energyGapMass E ρ₀ Φ x := by
  rw [energyGapPMF_apply, ENNReal.toReal_ofReal (energyGapMass_nonneg E hρ₀ hΦ x)]

/-! ### Heat-exchange involution and KL–TV inequality (Eqs. (14)–(15)) -/

/-- Sign-reversal involution $m(\Delta E) = -\Delta E$ on `EnergyGapType E` (`paper.tex:158`). -/
def negEnergyGap {ι : Type*} [Fintype ι] (E : ι → ℝ) (x : EnergyGapType E) : EnergyGapType E :=
  ⟨-x.1, neg_mem_energyGapSupport x.2⟩

/-- Definitional unfolding of `negEnergyGap`. -/
theorem negEnergyGap_def {ι : Type*} [Fintype ι] (E : ι → ℝ) (x : EnergyGapType E) :
    negEnergyGap E x = ⟨-x.1, neg_mem_energyGapSupport x.2⟩ := by rfl

/-- `negEnergyGap E` is an involution ($m(m(\Delta E)) = \Delta E$). -/
theorem negEnergyGap_involutive {ι : Type*} [Fintype ι] (E : ι → ℝ) :
    Function.Involutive (negEnergyGap E) :=
  fun x ↦ Subtype.ext (neg_neg x.1)

/-- Total variation distance $w = \frac{1}{2} \sum_{\Delta E} |P(\Delta E) - P(-\Delta E)|$
for the energy-gap distribution (Eq. (15)). -/
theorem heat_exchange_tvDistHalf_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) :
    tvDistHalf (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
        ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure =
      (1 / 2 : ℝ) * ∑ x : EnergyGapType E,
        |(energyGapPMF E ρ₀ Φ hρ₀ hΦ x).toReal -
          (energyGapPMF E ρ₀ Φ hρ₀ hΦ (negEnergyGap E x)).toReal| := by
  rw [tvDistHalf_pmf_eq_half_sum]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [pmf_map_involutive_apply _ (negEnergyGap_involutive E)]

/-- **Heat-exchange KL–TV inequality (Eq. (14), unconditional `ℝ≥0∞` form)**:
For any two-point energy measurement distribution $P(\Delta E)$,
$B(\Delta(P(\Delta E), P(-\Delta E))) \le D(P(\Delta E) \mid P(-\Delta E))$. -/
theorem heat_exchange_eInvolutionKLBound_le_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) :
    eInvolutionKLBound (tvDistHalf (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
      ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure) ≤
      klDiv (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
        ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure :=
  eInvolutionKLBound_tvDistHalf_le_klDiv_pmf
    (energyGapPMF E ρ₀ Φ hρ₀ hΦ) (negEnergyGap_involutive E)

/-- **Heat-exchange KL–TV inequality (Eq. (14), real finite-KL form)**:
When $D(P(\Delta E) \mid P(-\Delta E)) < \infty$,
$B(\Delta(P(\Delta E), P(-\Delta E))) \le D(P(\Delta E) \mid P(-\Delta E))$. -/
theorem heat_exchange_involutionKLBound_le_toReal_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (ρ₀ : Matrix ι ι ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ)
    (hfin : klDiv (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
      ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure ≠ ∞) :
    involutionKLBound (tvDistHalf (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
      ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure) ≤
      (klDiv (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
        ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure).toReal :=
  involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf
    (energyGapPMF E ρ₀ Φ hρ₀ hΦ) (negEnergyGap_involutive E) hfin

/-! ### Exchange Fluctuation Theorem (XFT) specialization (Eqs. (16)–(17)) -/

/-- Average entropy production
$\langle \Sigma \rangle = \sum_{\Delta E} (\alpha \Delta E) P(\Delta E)$
under linear affinity $\Sigma = \alpha \Delta E$ (`paper.tex:169–177`). -/
noncomputable def avgEntropyProdXFT {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) : ℝ :=
  ∑ x : EnergyGapType E, (α * x.1) * (P x).toReal

/-- Definitional unfolding of `avgEntropyProdXFT`. -/
theorem avgEntropyProdXFT_def {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) :
    avgEntropyProdXFT P α = ∑ x : EnergyGapType E, (α * x.1) * (P x).toReal := by rfl

/-- Forward-entropy probability $\mathrm{Prob}(\Sigma > 0) = \sum_{\alpha \Delta E > 0} P(\Delta E)$
(`paper.tex:179`). -/
noncomputable def probPosEntropyXFT {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) : ℝ :=
  ∑ x : EnergyGapType E, if 0 < α * x.1 then (P x).toReal else 0

/-- Definitional unfolding of `probPosEntropyXFT`. -/
theorem probPosEntropyXFT_def {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) :
    probPosEntropyXFT P α = ∑ x : EnergyGapType E, if 0 < α * x.1 then (P x).toReal else 0 := by rfl

/-- Apparent second-law violation probability
$\mathrm{Prob}(\Sigma < 0) = \sum_{\alpha \Delta E < 0} P(\Delta E)$ (`paper.tex:179–181`). -/
noncomputable def probNegEntropyXFT {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) : ℝ :=
  ∑ x : EnergyGapType E, if α * x.1 < 0 then (P x).toReal else 0

/-- Definitional unfolding of `probNegEntropyXFT`. -/
theorem probNegEntropyXFT_def {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) :
    probNegEntropyXFT P α = ∑ x : EnergyGapType E, if α * x.1 < 0 then (P x).toReal else 0 := by rfl

/-- For positive affinity `0 < α`, `probPosEntropyXFT P α` sums `P x` over `0 < x.1`. -/
theorem probPosEntropyXFT_eq_sum_pos {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) {α : ℝ} (hα : 0 < α) :
    probPosEntropyXFT P α = ∑ x : EnergyGapType E, if 0 < x.1 then (P x).toReal else 0 := by
  rw [probPosEntropyXFT_def]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_pos_iff_of_pos_left hα]

/-- For positive affinity `0 < α`, `probNegEntropyXFT P α` sums `P x` over `x.1 < 0`. -/
theorem probNegEntropyXFT_eq_sum_neg {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) {α : ℝ} (hα : 0 < α) :
    probNegEntropyXFT P α = ∑ x : EnergyGapType E, if x.1 < 0 then (P x).toReal else 0 := by
  rw [probNegEntropyXFT_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : α * x.1 < 0 ↔ x.1 < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h hα.le, fun h ↦ mul_neg_of_pos_of_neg hα h⟩
  simp [hiff]

/-- Total probability conservation $\mathrm{Prob}(\Sigma > 0) + \mathrm{Prob}(\Sigma < 0) \le 1$. -/
theorem probPosEntropyXFT_add_probNegEntropyXFT_le_one {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ) :
    probPosEntropyXFT P α + probNegEntropyXFT P α ≤ 1 := by
  rw [probPosEntropyXFT_def, probNegEntropyXFT_def, ← Finset.sum_add_distrib]
  have hle : (∑ x : EnergyGapType E,
      ((if 0 < α * x.1 then (P x).toReal else 0) + (if α * x.1 < 0 then (P x).toReal else 0))) ≤
      ∑ x : EnergyGapType E, (P x).toReal := Finset.sum_le_sum fun x _ ↦ by
    by_cases hpos : 0 < α * x.1
    · simp [hpos, not_lt.mpr hpos.le]
    · by_cases hneg : α * x.1 < 0 <;> simp [hpos, hneg, ENNReal.toReal_nonneg]
  have hsum1 : ∑ x : EnergyGapType E, (P x).toReal = 1 := by
    have h1 : ENNReal.ofReal (∑ x : EnergyGapType E, (P x).toReal) =
        ∑ x : EnergyGapType E, P x := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun x _ ↦ ENNReal.ofReal_toReal (P.apply_ne_top x)
    have hcoe : ∑ x : EnergyGapType E, P x = 1 := by
      simpa using (hasSum_fintype (fun x : EnergyGapType E ↦ P x)).tsum_eq.symm.trans P.tsum_coe
    exact ENNReal.ofReal_eq_one.mp (hcoe ▸ h1)
  linarith

/-- On positive-probability support under the XFT (Eq. (16)),
$\Sigma > 0 \iff P(\Delta E) > P(-\Delta E)$ (`paper.tex:179`). -/
theorem xft_pos_iff_lt_apply {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1))
    {x : EnergyGapType E} (hx : P x ≠ 0) :
    0 < α * x.1 ↔ (P (negEnergyGap E x)).toReal < (P x).toReal := by
  have hmx : P (negEnergyGap E x) ≠ 0 := mt (h_xft_zero x).mpr hx
  have hden : 0 < (P (negEnergyGap E x)).toReal := ENNReal.toReal_pos hmx (P.apply_ne_top _)
  rw [← Real.one_lt_exp_iff, ← h_xft_ratio x hx, one_lt_div hden]

/-- On positive-probability support under the XFT (Eq. (16)),
$\Sigma < 0 \iff P(\Delta E) < P(-\Delta E)$ (`paper.tex:179`). -/
theorem xft_neg_iff_apply_lt {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1))
    {x : EnergyGapType E} (hx : P x ≠ 0) :
    α * x.1 < 0 ↔ (P x).toReal < (P (negEnergyGap E x)).toReal := by
  have hmx : P (negEnergyGap E x) ≠ 0 := mt (h_xft_zero x).mpr hx
  have hden : 0 < (P (negEnergyGap E x)).toReal := ENNReal.toReal_pos hmx (P.apply_ne_top _)
  rw [← Real.exp_lt_one_iff, ← h_xft_ratio x hx, div_lt_one hden]

private lemma klDiv_negEnergyGap_ne_top_of_xft {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E))
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0) :
    klDiv P.toMeasure (P.map (negEnergyGap E)).toMeasure ≠ ∞ := by
  rw [klDiv_ne_top_iff]
  refine ⟨(pmf_toMeasure_ac_iff P (P.map (negEnergyGap E))).mpr fun x hQx ↦ ?_,
    Integrable.of_finite⟩
  rw [pmf_map_involutive_apply P (negEnergyGap_involutive E)] at hQx
  exact (h_xft_zero x).mpr hQx

/-- Under the Exchange Fluctuation Theorem (Eq. (16)), the KL divergence equals the average
entropy production: $\langle \Sigma \rangle = D[P(\Delta E) \mid P(-\Delta E)]$
(`paper.tex:174–177`). -/
theorem avgEntropyProdXFT_eq_toReal_klDiv {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1)) :
    avgEntropyProdXFT P α =
      (klDiv P.toMeasure (P.map (negEnergyGap E)).toMeasure).toReal := by
  have hfin := klDiv_negEnergyGap_ne_top_of_xft P h_xft_zero
  rw [← tsum_entropyProdVar_mul_eq_toReal_klDiv P (negEnergyGap_involutive E) hfin,
    (hasSum_fintype (fun x : EnergyGapType E ↦
      (P x).toReal * entropyProdVar P (negEnergyGap E) x)).tsum_eq,
    avgEntropyProdXFT_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P x = 0
  · simp [hx]
  · have hmx : P (negEnergyGap E x) ≠ 0 := mt (h_xft_zero x).mpr hx
    have hexp : Real.exp (entropyProdVar P (negEnergyGap E) x) = Real.exp (α * x.1) := by
      rw [← detailed_fluctuation_theorem P (negEnergyGap E) hx hmx, h_xft_ratio x hx]
    rw [Real.exp_injective hexp, mul_comm]

/-- Under the Exchange Fluctuation Theorem (Eq. (16)), the normalized total variation distance
equals $\mathrm{Prob}(\Sigma > 0) - \mathrm{Prob}(\Sigma < 0)$ (`paper.tex:177–179`). -/
theorem tvDistHalf_eq_probPos_sub_probNeg_of_xft {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1)) :
    tvDistHalf P.toMeasure (P.map (negEnergyGap E)).toMeasure =
      probPosEntropyXFT P α - probNegEntropyXFT P α := by
  let m := negEnergyGap E
  have hm : Function.Involutive m := negEnergyGap_involutive E
  rw [tvDistHalf_pmf_eq_half_sum]
  have hterm (x : EnergyGapType E) :
      |(P x).toReal - ((P.map m) x).toReal| =
        ((if 0 < α * x.1 then (P x).toReal else 0) -
          (if α * x.1 < 0 then (P x).toReal else 0)) +
        ((if 0 < α * (m x).1 then (P (m x)).toReal else 0) -
          (if α * (m x).1 < 0 then (P (m x)).toReal else 0)) := by
    rw [pmf_map_involutive_apply P hm x]
    have hpos_m : 0 < α * (m x).1 ↔ α * x.1 < 0 := by
      change 0 < α * (-x.1) ↔ α * x.1 < 0; constructor <;> intro h <;> linarith
    have hneg_m : α * (m x).1 < 0 ↔ 0 < α * x.1 := by
      change α * (-x.1) < 0 ↔ 0 < α * x.1; constructor <;> intro h <;> linarith
    by_cases hx : P x = 0
    · have hmx : P (m x) = 0 := (h_xft_zero x).mp hx
      simp [hx, hmx]
    · by_cases hpos : 0 < α * x.1
      · have hnotneg : ¬ (α * x.1 < 0) := not_lt.mpr hpos.le
        have hlt : (P (m x)).toReal < (P x).toReal :=
          (xft_pos_iff_lt_apply P α h_xft_zero h_xft_ratio hx).mp hpos
        rw [abs_of_pos (sub_pos.mpr hlt)]
        simp only [hpos, hnotneg, hpos_m, hneg_m, ↓reduceIte]; ring
      · by_cases hneg : α * x.1 < 0
        · have hlt : (P x).toReal < (P (m x)).toReal :=
            (xft_neg_iff_apply_lt P α h_xft_zero h_xft_ratio hx).mp hneg
          rw [abs_of_neg (sub_neg.mpr hlt)]
          simp only [hpos, hneg, hpos_m, hneg_m, ↓reduceIte]; ring
        · have hzero : α * x.1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          have hmx : P (m x) ≠ 0 := mt (h_xft_zero x).mpr hx
          have hden : (P (m x)).toReal ≠ 0 := (ENNReal.toReal_pos hmx (P.apply_ne_top _)).ne'
          have hratio := h_xft_ratio x hx
          rw [hzero, Real.exp_zero, div_eq_one_iff_eq hden] at hratio
          simp [hpos, hneg, hpos_m, hneg_m, hratio]
  have hcongr : (∑ x : EnergyGapType E, |(P x).toReal - ((P.map m) x).toReal|) =
      (probPosEntropyXFT P α - probNegEntropyXFT P α) +
        ∑ x : EnergyGapType E,
          ((if 0 < α * (m x).1 then (P (m x)).toReal else 0) -
            (if α * (m x).1 < 0 then (P (m x)).toReal else 0)) := by
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← probPosEntropyXFT_def, ← probNegEntropyXFT_def]
  have hperm :
      (∑ x : EnergyGapType E,
          ((if 0 < α * (m x).1 then (P (m x)).toReal else 0) -
            (if α * (m x).1 < 0 then (P (m x)).toReal else 0))) =
        probPosEntropyXFT P α - probNegEntropyXFT P α := by
    refine (Equiv.sum_comp hm.toPerm (fun x ↦
      (if 0 < α * x.1 then (P x).toReal else 0) -
        (if α * x.1 < 0 then (P x).toReal else 0))).trans ?_
    rw [Finset.sum_sub_distrib, ← probPosEntropyXFT_def, ← probNegEntropyXFT_def]
  rw [hcongr, hperm]
  ring

/-- **Heat-exchange XFT lower bound (Eq. (17))**:
Under the Exchange Fluctuation Theorem (Eq. (16)),
$\langle \Sigma \rangle \ge B\big(\mathrm{Prob}(\Sigma > 0) - \mathrm{Prob}(\Sigma < 0)\big)$. -/
theorem heat_exchange_xft_bound {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1)) :
    involutionKLBound (probPosEntropyXFT P α - probNegEntropyXFT P α) ≤
      avgEntropyProdXFT P α := by
  have hfin := klDiv_negEnergyGap_ne_top_of_xft P h_xft_zero
  rw [← tvDistHalf_eq_probPos_sub_probNeg_of_xft P α h_xft_zero h_xft_ratio,
    avgEntropyProdXFT_eq_toReal_klDiv P α h_xft_zero h_xft_ratio]
  exact involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf P (negEnergyGap_involutive E) hfin

/-- **Inverted XFT asymmetry bound (`paper.tex:181`)**:
Inverting Eq. (17) via $B'(x) > 0$ yields the sharp upper bound
$\mathrm{Prob}(\Sigma > 0) - \mathrm{Prob}(\Sigma < 0) \le B^{-1}(\langle \Sigma \rangle)$. -/
theorem probPos_sub_probNeg_le_involutionKLBoundInv {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1)) :
    probPosEntropyXFT P α - probNegEntropyXFT P α ≤
      involutionKLBoundInv (avgEntropyProdXFT P α) := by
  have hac : ∀ x : EnergyGapType E, P x = 0 → P (negEnergyGap E x) = 0 :=
    fun x hx ↦ (h_xft_zero x).mp hx
  have hw_mem : probPosEntropyXFT P α - probNegEntropyXFT P α ∈ Ico (0 : ℝ) 1 := by
    rw [← tvDistHalf_eq_probPos_sub_probNeg_of_xft P α h_xft_zero h_xft_ratio]
    exact ⟨tvDistHalf_nonneg _ _, tvDistHalf_lt_one_of_ac P (negEnergyGap_involutive E) hac⟩
  have havg_nn : 0 ≤ avgEntropyProdXFT P α := by
    rw [avgEntropyProdXFT_eq_toReal_klDiv P α h_xft_zero h_xft_ratio]
    exact ENNReal.toReal_nonneg
  exact (le_involutionKLBoundInv_iff hw_mem havg_nn).mpr
    (heat_exchange_xft_bound P α h_xft_zero h_xft_ratio)

/-- **Apparent second-law violation bounds from Eq. (17) (`paper.tex:181` repair)**:
Combining $\mathrm{Prob}(\Sigma > 0) - \mathrm{Prob}(\Sigma < 0) \le B^{-1}(\langle \Sigma \rangle)$
with $p_{\neq 0} = \mathrm{Prob}(\Sigma > 0) + \mathrm{Prob}(\Sigma < 0)$ gives
$\frac{1}{2}(p_{\neq 0} - B^{-1}(\langle \Sigma \rangle)) \le \mathrm{Prob}(\Sigma < 0) \le
\frac{1}{2} p_{\neq 0} \le 1/2$. -/
theorem probNegEntropyXFT_bounds_of_xft {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1)) :
    (probPosEntropyXFT P α + probNegEntropyXFT P α -
        involutionKLBoundInv (avgEntropyProdXFT P α)) / 2 ≤ probNegEntropyXFT P α ∧
      probNegEntropyXFT P α ≤ (probPosEntropyXFT P α + probNegEntropyXFT P α) / 2 ∧
      probNegEntropyXFT P α ≤ 1 / 2 := by
  have hle_inv := probPos_sub_probNeg_le_involutionKLBoundInv P α h_xft_zero h_xft_ratio
  have hdiff_nn : 0 ≤ probPosEntropyXFT P α - probNegEntropyXFT P α := by
    rw [← tvDistHalf_eq_probPos_sub_probNeg_of_xft P α h_xft_zero h_xft_ratio]
    exact tvDistHalf_nonneg _ _
  have hsum_le := probPosEntropyXFT_add_probNegEntropyXFT_le_one P α
  refine ⟨?_, (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith), by linarith⟩
  have htwo : probPosEntropyXFT P α + probNegEntropyXFT P α -
      involutionKLBoundInv (avgEntropyProdXFT P α) ≤ 2 * probNegEntropyXFT P α := by
    calc probPosEntropyXFT P α + probNegEntropyXFT P α -
          involutionKLBoundInv (avgEntropyProdXFT P α)
        ≤ probPosEntropyXFT P α + probNegEntropyXFT P α -
            (probPosEntropyXFT P α - probNegEntropyXFT P α) := sub_le_sub_left hle_inv _
      _ = 2 * probNegEntropyXFT P α := by ring
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_comm]; exact htwo)

/-- **Exact two-pair saturation for `Prob(Σ < 0)` when `Prob(Σ = 0) = 0`**:
When $\mathrm{Prob}(\Sigma > 0) + \mathrm{Prob}(\Sigma < 0) = 1$ and Eq. (17) saturates,
$\mathrm{Prob}(\Sigma < 0) = \frac{1}{2}(1 - B^{-1}(\langle \Sigma \rangle))$. -/
theorem probNegEntropyXFT_eq_half_one_sub_inv_of_saturated {ι : Type*} [Fintype ι]
    {E : ι → ℝ} (P : PMF (EnergyGapType E)) (α : ℝ)
    (h_xft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0)
    (h_xft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1))
    (h_no_zero : probPosEntropyXFT P α + probNegEntropyXFT P α = 1)
    (h_sat : involutionKLBound (probPosEntropyXFT P α - probNegEntropyXFT P α) =
      avgEntropyProdXFT P α) :
    probNegEntropyXFT P α = (1 - involutionKLBoundInv (avgEntropyProdXFT P α)) / 2 := by
  have hac : ∀ x : EnergyGapType E, P x = 0 → P (negEnergyGap E x) = 0 :=
    fun x hx ↦ (h_xft_zero x).mp hx
  have hw_mem : probPosEntropyXFT P α - probNegEntropyXFT P α ∈ Ico (0 : ℝ) 1 := by
    rw [← tvDistHalf_eq_probPos_sub_probNeg_of_xft P α h_xft_zero h_xft_ratio]
    exact ⟨tvDistHalf_nonneg _ _, tvDistHalf_lt_one_of_ac P (negEnergyGap_involutive E) hac⟩
  rw [← h_sat, involutionKLBoundInv_involutionKLBound hw_mem]
  linarith

end TwoPointMeasurement

/-! ### Non-degenerate `Fin 2` Kraus qubit witnesses -/

section QubitWitness

private lemma univ_energyGapType_finTwo :
    (Finset.univ : Finset (EnergyGapType (![0, 1] : Fin 2 → ℝ))) =
      {⟨0, Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by norm_num⟩⟩,
       ⟨1, Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, by norm_num⟩⟩,
       ⟨-1, Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, by norm_num⟩⟩} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
  rcases Finset.mem_image.mp x.2 with ⟨⟨i, j⟩, _, hxy⟩
  fin_cases i <;> fin_cases j <;> dsimp at hxy <;>
    [left; (right; left); (right; right); left] <;> linarith

/-- **Non-degenerate `Fin 2` amplitude-damping heat-exchange witness**:
for $\rho_0 = \mathrm{diag}(3/4, 1/4)$, energy spectrum $E = (0, 1)$, and the non-unital amplitude
damping Kraus channel $\Phi$ with damping $\gamma = 1/2$, we have $\Phi(1) \neq 1$ and
$\Delta(P(\Delta E), P(-\Delta E)) = 1/8 > 0$, even though $P(+1) = 0 < 1/8 = P(-1)$ makes
$D[P(\Delta E) \mid P(-\Delta E)] = \infty$. -/
theorem exists_heatExchange_qubit_witness :
    ∃ (E : Fin 2 → ℝ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ),
      Φ 1 ≠ 1 ∧
      tvDistHalf (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
        ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure = 1 / 8 ∧
      0 < tvDistHalf (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
        ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure := by
  let E : Fin 2 → ℝ := ![0, 1]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3 / 4, 1 / 4]
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Matrix.diagonal ![1, c], Matrix.single 0 1 c]
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Matrix.krausChannel K
  have hc_star : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hc_sq : c * c = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hρ₀ : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun i ↦ by
      fin_cases i <;> simp [Complex.nonneg_iff]; norm_num,
      by simp [ρ₀, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num⟩
  have hK : ∑ r, (K r)ᴴ * K r = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single, hc_star, hc_sq]; norm_num
  have hΦ : Matrix.IsQuantumChannel Φ := Matrix.isQuantumChannel_krausChannel hK
  have hnonunital : Φ 1 ≠ 1 := fun h1 ↦ by
    have h00 := congr_fun₂ h1 0 0
    simp [Φ, Matrix.krausChannel_apply, K, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.single, hc_star, hc_sq] at h00
  have hΦ0 : Φ (Matrix.single 0 0 1) = Matrix.single 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.krausChannel_apply, K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hΦ1 : Φ (Matrix.single 1 1 1) =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.krausChannel_apply, K, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.single, hc_star, hc_sq]
  have hj00 : twoPointJumpProb ρ₀ Φ 0 0 = 3 / 4 := by simp [twoPointJumpProb_def, hΦ0, ρ₀]
  have hj01 : twoPointJumpProb ρ₀ Φ 0 1 = 0 := by simp [twoPointJumpProb_def, hΦ0, ρ₀]
  have hj10 : twoPointJumpProb ρ₀ Φ 1 0 = 1 / 8 := by
    simp [twoPointJumpProb_def, hΦ1, ρ₀]; norm_num
  have hj11 : twoPointJumpProb ρ₀ Φ 1 1 = 1 / 8 := by
    simp [twoPointJumpProb_def, hΦ1, ρ₀]; norm_num
  have htv : tvDistHalf (energyGapPMF E ρ₀ Φ hρ₀ hΦ).toMeasure
      ((energyGapPMF E ρ₀ Φ hρ₀ hΦ).map (negEnergyGap E)).toMeasure = 1 / 8 := by
    rw [heat_exchange_tvDistHalf_eq, univ_energyGapType_finTwo,
      Finset.sum_insert (by simp [Subtype.ext_iff]),
      Finset.sum_insert (by simp [Subtype.ext_iff]; norm_num), Finset.sum_singleton]
    simp only [toReal_energyGapPMF_apply, energyGapMass_def, negEnergyGap_def, Fin.sum_univ_two,
      hj00, hj01, hj10, hj11, E, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨E, ρ₀, Φ, hρ₀, hΦ, hnonunital, htv, by rw [htv]; norm_num⟩

/-- **Genuine `Fin 2` Kraus XFT witness (`paper.tex:169–181`)**:
for a `Fin 2` qubit with $E = (0, 1)$, $\rho_0 = \mathrm{diag}(7/10, 3/10)$, and the Kraus channel
$\Phi$ with transition probabilities $T_{1|0} = 6/7$, $T_{0|0} = 1/7$, $T_{0|1} = 1$, $T_{1|1} = 0$,
the energy-gap distribution satisfies $P(+1) = 3/5$, $P(-1) = 3/10$, $P(0) = 1/10$, the Exchange
Fluctuation Theorem (Eq. (16)) with $\alpha = \ln 2 > 0$,
$\mathrm{Prob}(\Sigma > 0) - \mathrm{Prob}(\Sigma < 0) = 3/10 > 0$, and
$\mathrm{Prob}(\Sigma < 0) = 3/10 < (1 - B^{-1}(\langle \Sigma \rangle)) / 2$ (showing the
necessity of $\mathrm{Prob}(\Sigma = 0) = 0$ for the lower bound in
`probNegEntropyXFT_bounds_of_xft`). -/
theorem exists_xft_probNeg_lt_half_one_sub_inv :
    ∃ (E : Fin 2 → ℝ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (hρ₀ : ρ₀.IsDensityMatrix) (hΦ : Matrix.IsQuantumChannel Φ) (α : ℝ),
      0 < α ∧
      (∀ x : EnergyGapType E,
        energyGapPMF E ρ₀ Φ hρ₀ hΦ x = 0 ↔
          energyGapPMF E ρ₀ Φ hρ₀ hΦ (negEnergyGap E x) = 0) ∧
      (∀ x : EnergyGapType E, energyGapPMF E ρ₀ Φ hρ₀ hΦ x ≠ 0 →
        (energyGapPMF E ρ₀ Φ hρ₀ hΦ x).toReal /
          (energyGapPMF E ρ₀ Φ hρ₀ hΦ (negEnergyGap E x)).toReal = Real.exp (α * x.1)) ∧
      0 < probPosEntropyXFT (energyGapPMF E ρ₀ Φ hρ₀ hΦ) α -
        probNegEntropyXFT (energyGapPMF E ρ₀ Φ hρ₀ hΦ) α ∧
      probNegEntropyXFT (energyGapPMF E ρ₀ Φ hρ₀ hΦ) α <
        (1 - involutionKLBoundInv
          (avgEntropyProdXFT (energyGapPMF E ρ₀ Φ hρ₀ hΦ) α)) / 2 := by
  let E : Fin 2 → ℝ := ![0, 1]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![7 / 10, 3 / 10]
  let a : ℂ := ((Real.sqrt (1 / 7 : ℝ) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt (6 / 7 : ℝ) : ℝ) : ℂ)
  let K : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.single 0 0 a, Matrix.single 1 0 b, Matrix.single 0 1 1]
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Matrix.krausChannel K
  have ha_star : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
  have hb_star : (starRingEnd ℂ) b = b := Complex.conj_ofReal _
  have ha_sq : a * a = ((1 / 7 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  have hb_sq : b * b = ((6 / 7 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  have hρ₀ : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun i ↦ by
      fin_cases i <;> simp [Complex.nonneg_iff] <;> norm_num,
      by simp [ρ₀, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num⟩
  have hK : ∑ r, (K r)ᴴ * K r = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single, ha_star, hb_star, ha_sq,
        hb_sq]; norm_num
  have hΦ : Matrix.IsQuantumChannel Φ := Matrix.isQuantumChannel_krausChannel hK
  have hΦ0 : Φ (Matrix.single 0 0 1) =
      Matrix.diagonal ![((1 / 7 : ℝ) : ℂ), ((6 / 7 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.krausChannel_apply, K, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.single, ha_star, hb_star, ha_sq, hb_sq]
  have hΦ1 : Φ (Matrix.single 1 1 1) = Matrix.single 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.krausChannel_apply, K, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
  have hj00 : twoPointJumpProb ρ₀ Φ 0 0 = 1 / 10 := by
    simp [twoPointJumpProb_def, hΦ0, ρ₀]; norm_num
  have hj01 : twoPointJumpProb ρ₀ Φ 0 1 = 3 / 5 := by
    simp [twoPointJumpProb_def, hΦ0, ρ₀]; norm_num
  have hj10 : twoPointJumpProb ρ₀ Φ 1 0 = 3 / 10 := by simp [twoPointJumpProb_def, hΦ1, ρ₀]
  have hj11 : twoPointJumpProb ρ₀ Φ 1 1 = 0 := by simp [twoPointJumpProb_def, hΦ1, ρ₀]
  let P := energyGapPMF E ρ₀ Φ hρ₀ hΦ
  let α : ℝ := Real.log 2
  have hα : 0 < α := Real.log_pos (by norm_num)
  have hP_val (x : EnergyGapType E) :
      (P x).toReal =
        if x.1 = 0 then (1 / 10 : ℝ) else if x.1 = 1 then (3 / 5 : ℝ) else (3 / 10 : ℝ) := by
    have hx_cases : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = -1 := by
      have hmem : x ∈ (Finset.univ : Finset (EnergyGapType E)) := Finset.mem_univ x
      rw [univ_energyGapType_finTwo] at hmem
      simpa [Subtype.ext_iff] using hmem
    simp only [P, toReal_energyGapPMF_apply, energyGapMass_def, Fin.sum_univ_two,
      hj00, hj01, hj10, hj11, E, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hx_cases with h | h | h <;> rw [h] <;> norm_num
  have hP_ne (x : EnergyGapType E) : P x ≠ 0 := fun h0 ↦ by
    have hp : 0 < (P x).toReal := by rw [hP_val x]; split_ifs <;> norm_num
    simp [h0] at hp
  have hxft_zero : ∀ x : EnergyGapType E, P x = 0 ↔ P (negEnergyGap E x) = 0 :=
    fun x ↦ ⟨fun h ↦ absurd h (hP_ne x), fun h ↦ absurd h (hP_ne (negEnergyGap E x))⟩
  have hxft_ratio : ∀ x : EnergyGapType E, P x ≠ 0 →
      (P x).toReal / (P (negEnergyGap E x)).toReal = Real.exp (α * x.1) := by
    intro x _
    have hx_cases : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = -1 := by
      have hmem : x ∈ (Finset.univ : Finset (EnergyGapType E)) := Finset.mem_univ x
      rw [univ_energyGapType_finTwo] at hmem
      simpa [Subtype.ext_iff] using hmem
    have hneg_val : (negEnergyGap E x).1 = -x.1 := rfl
    rw [hP_val x, hP_val (negEnergyGap E x), hneg_val]
    rcases hx_cases with h | h | h <;> rw [h] <;>
      norm_num [α, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hpos_val : probPosEntropyXFT P α = 3 / 5 := by
    rw [probPosEntropyXFT_eq_sum_pos P hα, univ_energyGapType_finTwo,
      Finset.sum_insert (by simp [Subtype.ext_iff]),
      Finset.sum_insert (by simp [Subtype.ext_iff]; norm_num), Finset.sum_singleton]
    simp only [hP_val]; norm_num
  have hneg_val : probNegEntropyXFT P α = 3 / 10 := by
    rw [probNegEntropyXFT_eq_sum_neg P hα, univ_energyGapType_finTwo,
      Finset.sum_insert (by simp [Subtype.ext_iff]),
      Finset.sum_insert (by simp [Subtype.ext_iff]; norm_num), Finset.sum_singleton]
    simp only [hP_val]; norm_num
  have havg_val : avgEntropyProdXFT P α = (3 / 10 : ℝ) * Real.log 2 := by
    rw [avgEntropyProdXFT_def, univ_energyGapType_finTwo,
      Finset.sum_insert (by simp [Subtype.ext_iff]),
      Finset.sum_insert (by simp [Subtype.ext_iff]; norm_num), Finset.sum_singleton]
    simp only [hP_val, α]; norm_num; ring
  have hinv_lt : involutionKLBoundInv (avgEntropyProdXFT P α) < 2 / 5 := by
    have havg_nn : 0 ≤ avgEntropyProdXFT P α := by rw [havg_val]; positivity
    rw [← involutionKLBound_lt_involutionKLBound_iff
      (involutionKLBoundInv_mem_Ico _) ⟨by norm_num, by norm_num⟩,
      involutionKLBound_involutionKLBoundInv havg_nn,
      involutionKLBound_eq_mul_log_div ⟨by norm_num, by norm_num⟩, havg_val,
      show (1 + (2 / 5 : ℝ)) / (1 - (2 / 5 : ℝ)) = 7 / 3 by norm_num]
    have hlog_lt : 3 * Real.log 2 < 4 * Real.log (7 / 3 : ℝ) := by
      simpa [Real.log_pow] using Real.log_lt_log (by positivity)
        (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (7 / 3 : ℝ) ^ (4 : ℕ))
    linarith
  set u := involutionKLBoundInv (avgEntropyProdXFT P α)
  have hviol : probNegEntropyXFT P α < (1 - u) / 2 := by rw [hneg_val]; linarith
  exact ⟨E, ρ₀, Φ, hρ₀, hΦ, α, hα, hxft_zero, hxft_ratio,
    by rw [hpos_val, hneg_val]; norm_num, hviol⟩

end QubitWitness

end Papers.arxiv_2204_00875
