module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_05884.Spectral

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Thermodynamic Operators and Grand Partition Functions of Quons

Defines the bounded functional-calculus operators ($e^{-\beta H}$, $\ln(I - z q e^{-\beta H})$,
and $(z^{-1} e^{\beta H} - q)^{-1}$), the Gibbs trace-class condition, the partition function
$\zeta = \mathrm{Tr}(e^{-\beta H})$, the grand partition functions $Z_{\pm 1}, Z_0, Z_q$, the
Landau grand potential $\Omega_q$, occupation numbers $n_q(\varepsilon)$, and total particle
number $N$ on a complex Hilbert space $\mathcal{H}$.

## Main declarations

* `IsSpectralBddBelow`, `isSpectralBddBelow_of_isNonnegative`,
  `exists_eigenbasis_of_isSpectralBddBelow`, `minSpectrum_mem_realSpectrum_of_bddBelow`,
  `isSpectralBddBelow_perturbEigenvalue`: lower-bounded compact-resolvent spectral theory.
* `expNegBeta`, `IsGibbsTraceClass`, `partitionFunc`, `partitionFunc_eq_tsum`,
  `partitionFunc_eq_tsum_spectrum`, `partitionFunc_perturbEigenvalue_split`: Gibbs semigroup
  operator $e^{-\beta H}$ and partition function $\zeta(\beta)$.
* `ValidQuonRegion`, `logOneSubOp`, `quonNumOp`, `grandPartitionBose`, `grandPartitionFermi`,
  `grandPartitionBoltzmann`, `grandPartition`, `landauPotential`, `occNumSingle`, `occNum`,
  `totalNum`: quon logarithm/number operators, grand partition functions $Z_q$, Landau potential
  $\Omega_q$, occupation numbers $n_q(\varepsilon)$, and total particle number $N$.

## Source correspondence

Corresponds to Sections 2--4 of Fabio Ciolli and Francesco Fidaleo, *On the Thermodynamics of the
q-Particles*, `arXiv:2209.05884v1` (`main.tex`):
* Section 2 (`\label{1mic1}`, `main.tex:485-576`): `IsGibbsTraceClass`, `partitionFunc`,
  `grandPartitionBose`, `grandPartitionFermi`, `grandPartitionBoltzmann`.
* Section 4 (`\label{gpfqmm}`, `\eqref{occq3}`, `\eqref{pivu}`,
  `main.tex:621-756`): `ValidQuonRegion`, `logOneSubOp`, `quonNumOp`, `grandPartition`,
  `landauPotential`, `occNum`, `totalNum`.

## Formalization Notes

None in the core definitions of this file; statement discrepancies in `main.tex` Theorems/Equations
`\label{Qgp}`, `\eqref{pivu}`, Section 5 thermal wavelength, and Section 6 Boolean strictness are
formalized in downstream modules and documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology InnerProductSpace
open scoped LinearPMap ENNReal

namespace Papers.arxiv_2209_05884

/-! ### Bounded-Below Spectral Theory and Functional Calculus Helpers -/

section BoundedBelowSpectral

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Lower boundedness of the real spectrum of `H : ℋ →ₗ.[ℂ] ℋ`. -/
@[expose]
def IsSpectralBddBelow (H : ℋ →ₗ.[ℂ] ℋ) : Prop :=
  BddBelow (realSpectrum H)

@[simp]
theorem isSpectralBddBelow_iff (H : ℋ →ₗ.[ℂ] ℋ) :
    IsSpectralBddBelow H ↔ BddBelow (realSpectrum H) := Iff.rfl

/-- If `IsSpectralBddBelow H`, every `ε ∈ realSpectrum H` satisfies `minSpectrum H ≤ ε`. -/
theorem minSpectrum_le_of_mem_realSpectrum_of_bddBelow {H : ℋ →ₗ.[ℂ] ℋ}
    (hH_bd : IsSpectralBddBelow H) {ε : ℝ} (hε : ε ∈ realSpectrum H) :
    minSpectrum H ≤ ε :=
  csInf_le hH_bd hε

end BoundedBelowSpectral

section BoundedBelowComplete

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Every nonnegative self-adjoint operator has lower-bounded real spectrum. -/
theorem isSpectralBddBelow_of_isNonnegative {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) : IsSpectralBddBelow H :=
  ⟨0, fun _ hε => realSpectrum_subset_nonneg hH hH_nn hε⟩

/-- Every self-adjoint operator `H` with compact resolvent and lower-bounded real spectrum admits a
countable orthonormal eigenbasis `(b k)` with real eigenvalues `lam k → +∞` along `cofinite`. -/
theorem exists_eigenbasis_of_isSpectralBddBelow {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ),
      Countable κ ∧
      (∀ k, minSpectrum H ≤ lam k) ∧
      Tendsto lam cofinite atTop ∧
      (∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) := by
  obtain ⟨κ, b, lam, hev⟩ :=
    hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hH_cr
  have hlam_mem : ∀ k : κ, lam k ∈ realSpectrum H := fun k => by
    rw [mem_realSpectrum_iff]
    exact eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hev k)
  have hlam_ge : ∀ k : κ, minSpectrum H ≤ lam k := fun k =>
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd (hlam_mem k)
  have hcomp : IsCompactOperator (H.resolvent (-Complex.I)) :=
    (hH.hasCompactResolvent_iff_isCompactOperator_resolvent (z := -Complex.I) (by simp)).mp hH_cr
  have hnorm_lim : Tendsto (fun k : κ => ‖H.resolvent (-Complex.I) (b k)‖) cofinite (𝓝 0) :=
    Orthonormal.tendsto_norm_apply_cofinite b.orthonormal hcomp
  have hnorm_eq : ∀ k : κ,
      ‖H.resolvent (-Complex.I) (b k)‖ = (Real.sqrt (1 + (lam k) ^ 2))⁻¹ := by
    intro k
    obtain ⟨hk, heq⟩ := hev k
    have hr := H.resolvent_apply_of_apply_eq_smul hH.neg_I_mem_resolventSet ⟨b k, hk⟩ heq
    rw [hr, norm_smul, b.orthonormal.1 k, mul_one, norm_inv]
    have hnormSq : ‖-Complex.I - (lam k : ℂ)‖ = Real.sqrt (1 + (lam k) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
        Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.ofReal_im, sub_zero]
      congr 1
      ring
    rw [hnormSq]
  have hlim_inv : Tendsto (fun k : κ => (Real.sqrt (1 + (lam k) ^ 2))⁻¹) cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using hnorm_lim
  have hlim_lam : Tendsto lam cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    set B : ℝ := max R (max (-minSpectrum H) 0)
    have hδ_pos : 0 < (Real.sqrt (1 + B ^ 2))⁻¹ := by positivity
    have hev_lt :
        ∀ᶠ k : κ in cofinite, (Real.sqrt (1 + (lam k) ^ 2))⁻¹ < (Real.sqrt (1 + B ^ 2))⁻¹ :=
      hlim_inv.eventually (gt_mem_nhds hδ_pos)
    refine hev_lt.mono fun k hk => ?_
    have hsqrt_gt : Real.sqrt (1 + B ^ 2) < Real.sqrt (1 + (lam k) ^ 2) :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mp hk
    have hsq_gt : B ^ 2 < (lam k) ^ 2 := by
      have h1 := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsqrt_gt
      linarith
    have hpos_B : 0 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hk_gt : B < |lam k| := by
      by_contra hle
      push Not at hle
      have : (lam k) ^ 2 ≤ B ^ 2 := by
        calc (lam k) ^ 2 = |lam k| ^ 2 := (sq_abs _).symm
          _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith
    have hnn_lam : 0 ≤ lam k := by
      by_contra hneg
      push Not at hneg
      have h1 : |lam k| = -lam k := abs_of_neg hneg
      have h2 : -lam k ≤ -minSpectrum H := neg_le_neg (hlam_ge k)
      have h3 : -minSpectrum H ≤ B := (le_max_left _ 0).trans (le_max_right R _)
      linarith
    rw [abs_of_nonneg hnn_lam] at hk_gt
    exact (le_max_left R _).trans hk_gt.le
  have hκ_count : Countable κ := by
    have hunion : (Set.univ : Set κ) = ⋃ n : ℕ, {k : κ | lam k ≤ n} := by
      ext k
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact exists_nat_ge (lam k)
    have hfin : ∀ n : ℕ, ({k : κ | lam k ≤ n} : Set κ).Finite := by
      intro n
      have hev_gt : ∀ᶠ k : κ in cofinite, (n : ℝ) < lam k :=
        (Filter.tendsto_atTop.mp hlim_lam (n + 1)).mono fun k hk => by linarith
      rw [Filter.eventually_cofinite] at hev_gt
      exact hev_gt.subset fun k hk => by simpa [Set.mem_ofPred_eq] using hk
    have hcount_univ : (Set.univ : Set κ).Countable := by
      rw [hunion]
      exact Set.countable_iUnion fun n => (hfin n).countable
    exact Set.countable_univ_iff.mp hcount_univ
  exact ⟨κ, b, lam, hκ_count, hlam_ge, hlim_lam, hev⟩

/-- For a bounded-below self-adjoint operator `H` with compact resolvent and `Nontrivial ℋ`,
`minSpectrum H ∈ realSpectrum H`. -/
theorem minSpectrum_mem_realSpectrum_of_bddBelow [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) :
    minSpectrum H ∈ realSpectrum H := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  obtain ⟨v, hv⟩ := exists_ne (0 : ℋ)
  have hκ_ne : Nonempty κ := by
    by_contra h
    have : IsEmpty κ := not_nonempty_iff.mp h
    have hv0 : v = 0 := by
      apply b.repr.injective
      ext k
      exact IsEmpty.elim this k
    exact hv hv0
  obtain ⟨k₀⟩ := hκ_ne
  have hfin_k : ({k : κ | lam k ≤ lam k₀} : Set κ).Finite := finite_eigenbasis_le hlim (lam k₀)
  have hfin : ({ε : ℝ | ε ∈ realSpectrum H ∧ ε ≤ lam k₀} : Set ℝ).Finite := by
    refine (hfin_k.image lam).subset ?_
    rintro ε ⟨hε, hle⟩
    rw [hspec] at hε
    obtain ⟨k, rfl⟩ := hε
    exact ⟨k, hle, rfl⟩
  have hne_s : hfin.toFinset.Nonempty :=
    ⟨lam k₀, hfin.mem_toFinset.mpr ⟨hspec ▸ ⟨k₀, rfl⟩, le_rfl⟩⟩
  set m : ℝ := hfin.toFinset.min' hne_s
  have hm_mem : m ∈ realSpectrum H := (hfin.mem_toFinset.mp (Finset.min'_mem _ hne_s)).1
  have hm_lb : ∀ ε ∈ realSpectrum H, m ≤ ε := by
    intro ε hε
    by_cases hle : ε ≤ lam k₀
    · exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨hε, hle⟩)
    · push Not at hle
      have hmk : m ≤ lam k₀ := (hfin.mem_toFinset.mp (Finset.min'_mem _ hne_s)).2
      linarith
  have hm_eq : minSpectrum H = m :=
    le_antisymm (csInf_le hH_bd hm_mem) (le_csInf ⟨m, hm_mem⟩ hm_lb)
  rwa [hm_eq]

/-- `perturbEigenvalue H hH ε₀ x` has lower-bounded real spectrum whenever `H` does. -/
theorem isSpectralBddBelow_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) (ε₀ x : ℝ) :
    IsSpectralBddBelow (perturbEigenvalue H hH ε₀ x) := by
  obtain ⟨κ, b, lam, -, hlam_ge, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hQ_sa := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  let lam' : κ → ℝ := fun k => if lam k = ε₀ then x else lam k
  have hlim' : Tendsto lam' cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    have hev_gt : ∀ᶠ k : κ in cofinite, max R (|ε₀| + 1) ≤ lam k :=
      Filter.tendsto_atTop.mp hlim (max R (|ε₀| + 1))
    refine hev_gt.mono fun k hk => ?_
    have hne : lam k ≠ ε₀ := by
      have h1 : |ε₀| + 1 ≤ lam k := (le_max_right R _).trans hk
      linarith [le_abs_self ε₀]
    dsimp [lam']
    rw [ite_eq_right hne]
    exact (le_max_left R _).trans hk
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hQ_sa b hlim' hQ_ev).2
  refine ⟨min (minSpectrum H) x, ?_⟩
  intro r hr
  rw [hspec] at hr
  obtain ⟨k, rfl⟩ := hr
  dsimp [lam']
  split_ifs
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (hlam_ge k)

private theorem pvm_integral_real_isSelfAdjoint (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (f : TauCeti.BoundedBorelFunction ℝ) (g : ℝ → ℝ) (hfg : ∀ t, f t = (g t : ℂ)) :
    IsSelfAdjoint ((H.realSpectralPVM hH).integral f) := by
  change star ((H.realSpectralPVM hH).integral f) = (H.realSpectralPVM hH).integral f
  rw [← map_star]
  congr 1
  ext t
  simp [TauCeti.BoundedBorelFunction.star_apply, hfg t]

private theorem pvm_integral_real_isPositive (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (f : TauCeti.BoundedBorelFunction ℝ) (g : ℝ → ℝ) (hfg : ∀ t, f t = (g t : ℂ))
    (hg : ∀ t, 0 ≤ g t) :
    ((H.realSpectralPVM hH).integral f).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨pvm_integral_real_isSelfAdjoint H hH f g hfg, fun x => ?_⟩
  have hint : Integrable (fun t : ℝ => g t) ((H.realSpectralPVM hH).diag x) := by
    have hfb := f.integrable ((H.realSpectralPVM hH).diag x)
    have hre := Complex.reCLM.integrable_comp hfb
    refine hre.congr (Filter.Eventually.of_forall fun t => ?_)
    simp [hfg t]
  have hcoe : ⟪x, ((H.realSpectralPVM hH).integral f) x⟫_ℂ =
      ((∫ t : ℝ, g t ∂((H.realSpectralPVM hH).diag x) : ℝ) : ℂ) := by
    have hint2 := Complex.ofRealCLM.integral_comp_comm hint
    simp only [Complex.ofRealCLM_apply] at hint2
    rw [← TauCeti.ProjValMeasure.integral_diag_eq_inner_integral, ← hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => hfg t)
  rw [← inner_conj_symm _ x, hcoe, Complex.conj_ofReal, Complex.zero_le_real]
  exact integral_nonneg hg

private theorem pvm_integral_real_nonneg (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (f : TauCeti.BoundedBorelFunction ℝ) (g : ℝ → ℝ) (hfg : ∀ t, f t = (g t : ℂ))
    (hg : ∀ t, 0 ≤ g t) :
    0 ≤ (H.realSpectralPVM hH).integral f :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (pvm_integral_real_isPositive H hH f g hfg hg)

private theorem pvm_integral_real_le (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (f₁ f₂ : TauCeti.BoundedBorelFunction ℝ) (g₁ g₂ : ℝ → ℝ)
    (hf₁ : ∀ t, f₁ t = (g₁ t : ℂ)) (hf₂ : ∀ t, f₂ t = (g₂ t : ℂ))
    (hle : ∀ t, g₁ t ≤ g₂ t) :
    (H.realSpectralPVM hH).integral f₁ ≤ (H.realSpectralPVM hH).integral f₂ := by
  rw [ContinuousLinearMap.le_def, ← map_sub]
  refine pvm_integral_real_isPositive H hH (f₂ - f₁) (fun t => g₂ t - g₁ t) ?_ ?_
  · intro t
    simp [TauCeti.BoundedBorelFunction.sub_apply, hf₁ t, hf₂ t]
  · intro t
    linarith [hle t]

private theorem pvm_integral_real_eigenbasis {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (f : TauCeti.BoundedBorelFunction ℝ) (g : ℝ → ℝ) (hfg : ∀ t, f t = (g t : ℂ)) (k : κ) :
    (H.realSpectralPVM hH).integral f (b k) = (g (lam k) : ℂ) • b k := by
  rw [LinearPMap.integral_realSpectralPVM_eigenbasis hH b hev f k, hfg (lam k)]

private theorem pvm_integral_real_mem_traceClass_iff {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (f : TauCeti.BoundedBorelFunction ℝ) (g : ℝ → ℝ) (hfg : ∀ t, f t = (g t : ℂ))
    (hg : ∀ t, 0 ≤ g t) :
    ((H.realSpectralPVM hH).integral f) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule ↔
      Summable (fun k : κ => g (lam k)) := by
  have hpos := pvm_integral_real_isPositive H hH f g hfg hg
  rw [← hpos.summable_re_inner_iff_mem_traceClass b]
  refine summable_congr fun k => ?_
  rw [pvm_integral_real_eigenbasis hH b hev f g hfg k, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
  simp

private theorem pvm_integral_real_operatorTrace_eq_tsum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (f : TauCeti.BoundedBorelFunction ℝ) (g : ℝ → ℝ) (hfg : ∀ t, f t = (g t : ℂ))
    (hg : ∀ t, 0 ≤ g t) :
    ((H.realSpectralPVM hH).integral f).operatorTrace.re = ∑' k : κ, g (lam k) := by
  have hpos := pvm_integral_real_isPositive H hH f g hfg hg
  rw [← RCLike.re_to_complex, ← hpos.tsum_re_inner_eq_re_operatorTrace b]
  refine tsum_congr fun k => ?_
  rw [pvm_integral_real_eigenbasis hH b hev f g hfg k, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
  simp

private theorem tsum_eigenbasis_eq_tsum_realSpectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ} (hlim : Tendsto lam cofinite atTop)
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {g : ℝ → ℝ} (hsum : Summable (fun k : κ => g (lam k))) :
    (∑' k : κ, g (lam k)) =
      ∑' ε : realSpectrum H, (multiplicity H hH ε.1 : ℝ) * g ε.1 := by
  classical
  have hspec : realSpectrum H = Set.range lam :=
    (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  let φ : κ → realSpectrum H := fun k => ⟨lam k, hspec ▸ ⟨k, rfl⟩⟩
  have hsum_sig :
      Summable (fun p : (ε : realSpectrum H) × {k : κ // φ k = ε} =>
        g (lam ((Equiv.sigmaFiberEquiv φ) p))) :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hsum
  have hsigma :
      (∑' k : κ, g (lam k)) =
        ∑' ε : realSpectrum H, ∑' k : {k : κ // φ k = ε}, g (lam k.1) := by
    rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq (fun k => g (lam k)),
      hsum_sig.tsum_sigma' fun ε => hsum.comp_injective Subtype.coe_injective]
    rfl
  rw [hsigma]
  refine tsum_congr fun ε => ?_
  set s : Finset κ := (finite_eigenbasis_le hlim ε.1).toFinset.filter (fun k => lam k = ε.1)
  have hmult : multiplicity H hH ε.1 = s.card :=
    (spectralProj_eq_sum_rankOne hH b hlim hev ε.1).2
  have hs_iff : ∀ k : κ, k ∈ s ↔ φ k = ε := fun k => by
    simp only [s, φ, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Subtype.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  let e : {k : κ // φ k = ε} ≃ s :=
    { toFun := fun k => ⟨k.1, (hs_iff k.1).mpr k.2⟩
      invFun := fun k => ⟨k.1, (hs_iff k.1).mp k.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' k : {k : κ // φ k = ε}, g (lam (e k).1)) = _
  rw [e.tsum_eq (fun y : s => g (lam y.1))]
  have hconst : ∀ k : s, g (lam k.1) = g ε.1 := fun k => by
    have hk : lam k.1 = ε.1 := congrArg Subtype.val ((hs_iff k.1).mp k.2)
    rw [hk]
  simp_rw [hconst]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hmult]

end BoundedBelowComplete

/-! ### Boltzmann Operator `exp(-β H)` and Partition Function `ζ` -/

section ExpNegBeta

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private def expNegBetaSymbol (m β : ℝ) : TauCeti.BoundedBorelFunction ℝ := by
  classical
  exact if hβ : 0 ≤ β then
    TauCeti.BoundedBorelFunction.ofFunction
      (fun t : ℝ => (Real.exp (-β * max t m) : ℂ))
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.max continuous_const)))).measurable
      ⟨Real.exp (-β * m), (Real.exp_pos _).le, fun t => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)⟩
  else 0

private lemma expNegBetaSymbol_apply {m β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    expNegBetaSymbol m β t = (Real.exp (-β * max t m) : ℂ) := by
  classical
  dsimp [expNegBetaSymbol]
  rw [dite_eq_left hβ, TauCeti.BoundedBorelFunction.ofFunction_apply]

private lemma expNegBetaSymbol_of_not_nonneg {m β : ℝ} (hβ : ¬ 0 ≤ β) :
    expNegBetaSymbol m β = 0 := by
  classical
  dsimp [expNegBetaSymbol]
  exact dite_eq_right hβ

/-- The Gibbs operator $e^{-\beta H} : \mathcal{H} \to_L \mathcal{H}$ defined by functional
calculus (`0` for `β < 0`). -/
def expNegBeta (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).integral (expNegBetaSymbol (minSpectrum H) β)

private theorem expNegBeta_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    expNegBeta H hH β =
      (H.realSpectralPVM hH).integral (expNegBetaSymbol (minSpectrum H) β) := by
  unfold expNegBeta; rfl

/-- `expNegBeta H hH β` is self-adjoint. -/
theorem isSelfAdjoint_expNegBeta (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    IsSelfAdjoint (expNegBeta H hH β) := by
  rw [expNegBeta_def]
  by_cases hβ : 0 ≤ β
  · exact pvm_integral_real_isSelfAdjoint H hH _ (fun t => Real.exp (-β * max t (minSpectrum H)))
      (fun t => expNegBetaSymbol_apply hβ t)
  · rw [expNegBetaSymbol_of_not_nonneg hβ, map_zero]
    simp

/-- `expNegBeta H hH β` is positive. -/
theorem isPositive_expNegBeta (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    (expNegBeta H hH β).IsPositive := by
  rw [expNegBeta_def]
  exact pvm_integral_real_isPositive H hH _ (fun t => Real.exp (-β * max t (minSpectrum H)))
    (fun t => expNegBetaSymbol_apply hβ t) (fun _ => (Real.exp_pos _).le)

/-- `expNegBeta H hH β` is nonnegative in the Loewner order (`0 ≤ expNegBeta H hH β`). -/
theorem nonneg_expNegBeta (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ expNegBeta H hH β :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_expNegBeta H hH hβ)

/-- `expNegBeta H hH 0` equals the identity operator on `ℋ`. -/
@[simp]
theorem expNegBeta_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) :
    expNegBeta H hH 0 = ContinuousLinearMap.id ℂ ℋ := by
  rw [expNegBeta_def]
  have h1 : expNegBetaSymbol (minSpectrum H) 0 = 1 := by
    ext t
    rw [expNegBetaSymbol_apply le_rfl]
    simp
  rw [h1, map_one]
  rfl

/-- Semigroup property `expNegBeta H hH (β₁ + β₂) = expNegBeta H hH β₁ ∘L expNegBeta H hH β₂`. -/
theorem expNegBeta_add (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂) :
    expNegBeta H hH (β₁ + β₂) = expNegBeta H hH β₁ ∘L expNegBeta H hH β₂ := by
  rw [expNegBeta_def, expNegBeta_def, expNegBeta_def, ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1
  ext t
  rw [TauCeti.BoundedBorelFunction.mul_apply, expNegBetaSymbol_apply (add_nonneg h₁ h₂),
    expNegBetaSymbol_apply h₁, expNegBetaSymbol_apply h₂, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- Action of `expNegBeta H hH β` on an eigenvector `(b k)` with eigenvalue `lam k ≥ minSpectrum H`.
-/
theorem expNegBeta_eigenbasis {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {β : ℝ} (hβ : 0 ≤ β) (k : κ) :
    expNegBeta H hH β (b k) = (Real.exp (-β * lam k) : ℂ) • b k := by
  rw [expNegBeta_def, pvm_integral_real_eigenbasis hH b hev _
    (fun t => Real.exp (-β * max t (minSpectrum H))) (expNegBetaSymbol_apply hβ) k,
    max_eq_left (hmin k)]

/-- Operator-norm bound `‖expNegBeta H hH β‖ ≤ Real.exp (-β * minSpectrum H)`. -/
theorem norm_expNegBeta_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    ‖expNegBeta H hH β‖ ≤ Real.exp (-β * minSpectrum H) := by
  rw [expNegBeta_def]
  refine (H.realSpectralPVM hH).norm_integral_le (Real.exp_pos _).le fun t => ?_
  rw [expNegBetaSymbol_apply hβ t, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (le_max_right t _) (neg_nonpos.mpr hβ)

/-- Loewner monotonicity of `expNegBeta H hH β` in `β` for nonnegative `H`: if `0 ≤ β₁ ≤ β₂`,
then `expNegBeta H hH β₂ ≤ expNegBeta H hH β₁`. -/
theorem expNegBeta_le_expNegBeta [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂) :
    expNegBeta H hH β₂ ≤ expNegBeta H hH β₁ := by
  have hm := minSpectrum_nonneg hH hH_nn hH_cr
  have h₂ := h₁.trans h₁₂
  rw [expNegBeta_def, expNegBeta_def]
  refine pvm_integral_real_le H hH _ _
    (fun t => Real.exp (-β₂ * max t (minSpectrum H)))
    (fun t => Real.exp (-β₁ * max t (minSpectrum H)))
    (expNegBetaSymbol_apply h₂) (expNegBetaSymbol_apply h₁) fun t => ?_
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg h₁₂) (hm.trans (le_max_right t _))

/-- Standing Gibbs trace-class hypothesis: $e^{-\beta H}$ belongs to the trace-class ideal. -/
@[expose]
def IsGibbsTraceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) : Prop :=
  expNegBeta H hH β ∈
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule

/-- Definitional unfolding of `IsGibbsTraceClass`. -/
theorem isGibbsTraceClass_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    IsGibbsTraceClass H hH β ↔
      expNegBeta H hH β ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule :=
  Iff.rfl

/-- `IsGibbsTraceClass H hH β` holds iff `∑ k, exp (-β * lam k)` is summable in an eigenbasis. -/
theorem isGibbsTraceClass_iff_summable {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {β : ℝ} (hβ : 0 ≤ β) :
    IsGibbsTraceClass H hH β ↔ Summable (fun k : κ => Real.exp (-β * lam k)) := by
  rw [isGibbsTraceClass_def, expNegBeta_def,
    pvm_integral_real_mem_traceClass_iff hH b hev _
      (fun t => Real.exp (-β * max t (minSpectrum H))) (expNegBetaSymbol_apply hβ)
      (fun _ => (Real.exp_pos _).le)]
  simp_rw [max_eq_left (hmin _)]

/-- Monotonicity of `IsGibbsTraceClass` in `β`: for nonnegative `H`, if `0 ≤ β₁ ≤ β₂` and
`e^{-β₁ H}` is trace class, then `e^{-β₂ H}` is trace class. -/
theorem isGibbsTraceClass_mono [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂) (htc : IsGibbsTraceClass H hH β₁) :
    IsGibbsTraceClass H hH β₂ :=
  ContinuousLinearMap.mem_traceClass_of_nonneg_of_le (nonneg_expNegBeta H hH (h₁.trans h₁₂))
    (expNegBeta_le_expNegBeta hH hH_nn hH_cr h₁ h₁₂) htc

/-- On a finite-dimensional Hilbert space, `IsGibbsTraceClass H hH β` holds automatically. -/
theorem isGibbsTraceClass_of_finiteDimensional [FiniteDimensional ℂ ℋ]
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) : IsGibbsTraceClass H hH β := by
  rw [isGibbsTraceClass_def, TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top]
  refine ContinuousLinearMap.nuclearENorm_ne_top_of_rank_le (expNegBeta H hH β)
    (k := Module.finrank ℂ ℋ) ?_
  exact (LinearMap.rank_le_domain (expNegBeta H hH β : ℋ →ₗ[ℂ] ℋ)).trans_eq
    (Module.finrank_eq_rank ℂ ℋ).symm

/-- Partition function $\zeta(\beta) = \mathrm{Tr}(e^{-\beta H})$ (real part of `operatorTrace`). -/
@[expose]
def partitionFunc (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) : ℝ :=
  (expNegBeta H hH β).operatorTrace.re

/-- Definitional unfolding of `partitionFunc`. -/
theorem partitionFunc_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    partitionFunc H hH β = (expNegBeta H hH β).operatorTrace.re := rfl

/-- `operatorTrace` of `expNegBeta H hH β` equals `(partitionFunc H hH β : ℂ)`. -/
theorem operatorTrace_expNegBeta_eq_ofReal (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 ≤ β) :
    (expNegBeta H hH β).operatorTrace = (partitionFunc H hH β : ℂ) := by
  simpa [partitionFunc_def, RCLike.re_to_complex] using
    (isPositive_expNegBeta H hH hβ).operatorTrace_eq_ofReal_re

/-- Nonnegativity of `partitionFunc`. -/
theorem partitionFunc_nonneg (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ partitionFunc H hH β :=
  (isPositive_expNegBeta H hH hβ).re_operatorTrace_nonneg

/-- Spectral eigenbasis series `partitionFunc H hH β = ∑' k, Real.exp (-β * lam k)`. -/
theorem partitionFunc_eq_tsum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunc H hH β = ∑' k : κ, Real.exp (-β * lam k) := by
  rw [partitionFunc_def, expNegBeta_def, pvm_integral_real_operatorTrace_eq_tsum hH b hev _
    (fun t => Real.exp (-β * max t (minSpectrum H))) (expNegBetaSymbol_apply hβ)
    (fun _ => (Real.exp_pos _).le)]
  exact tsum_congr fun k => by rw [max_eq_left (hmin k)]

/-- Distinct-eigenvalue spectral trace formula
`partitionFunc H hH β = ∑' ε : realSpectrum H, (multiplicity H hH ε.1 : ℝ) * exp (-β * ε.1)`. -/
theorem partitionFunc_eq_tsum_spectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    partitionFunc H hH β =
      ∑' ε : realSpectrum H, (multiplicity H hH ε.1 : ℝ) * Real.exp (-β * ε.1) := by
  obtain ⟨κ, b, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hsum : Summable (fun k : κ => Real.exp (-β * lam k)) :=
    (isGibbsTraceClass_iff_summable hH b hev hmin hβ).mp htc
  rw [partitionFunc_eq_tsum hH b hev hmin hβ]
  exact tsum_eigenbasis_eq_tsum_realSpectrum hH b hlim hev
    (g := fun ε => Real.exp (-β * ε)) hsum

/-- Ground-state lower bound `Real.exp (-β * minSpectrum H) ≤ partitionFunc H hH β` when `ℋ` is
nontrivial and `e^{-β H}` is trace class. -/
theorem exp_neg_mul_minSpectrum_le_partitionFunc [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    Real.exp (-β * minSpectrum H) ≤ partitionFunc H hH β := by
  obtain ⟨κ, b, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hsum : Summable (fun k : κ => Real.exp (-β * lam k)) :=
    (isGibbsTraceClass_iff_summable hH b hev hmin hβ).mp htc
  have hm_mem := minSpectrum_mem_realSpectrum_of_bddBelow hH hH_bd hH_cr
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  rw [hspec] at hm_mem
  obtain ⟨k₀, hk₀⟩ := hm_mem
  rw [partitionFunc_eq_tsum hH b hev hmin hβ, ← hk₀]
  exact hsum.le_tsum k₀ fun k _ => (Real.exp_pos _).le

/-- Strict positivity of `partitionFunc H hH β` for nontrivial `ℋ` under `IsGibbsTraceClass`. -/
theorem partitionFunc_pos [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    0 < partitionFunc H hH β :=
  (Real.exp_pos _).trans_le
    (exp_neg_mul_minSpectrum_le_partitionFunc hH hH_bd hH_cr hβ htc)

/-- Antitonicity of `partitionFunc` in `β` for nonnegative `H`. -/
theorem partitionFunc_antitone [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂) (htc : IsGibbsTraceClass H hH β₁) :
    partitionFunc H hH β₂ ≤ partitionFunc H hH β₁ := by
  simpa [partitionFunc_def, RCLike.re_to_complex] using
    (isPositive_expNegBeta H hH (h₁.trans h₁₂)).re_operatorTrace_le_of_le
      (expNegBeta_le_expNegBeta hH hH_nn hH_cr h₁ h₁₂) htc

/-- Splitting `partitionFunc` for the single-eigenvalue perturbation `H_{ε₀}(x)` on an isolating
interval: `ζ_{H_{ε₀}(x)}(β) = g(ε₀) e^{-β x} + C`, with `C` independent of `x`. -/
theorem partitionFunc_perturbEigenvalue_split {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ : ℝ} {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    ∃ C : ℝ, ∀ x : ℝ,
      IsGibbsTraceClass (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β ∧
      partitionFunc (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β =
        (multiplicity H hH ε₀ : ℝ) * Real.exp (-β * x) + C := by
  obtain ⟨κ, b, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hsum : Summable (fun k : κ => Real.exp (-β * lam k)) :=
    (isGibbsTraceClass_iff_summable hH b hev hmin hβ).mp htc
  set s : Finset κ := (finite_eigenbasis_le hlim ε₀).toFinset.filter (fun k => lam k = ε₀)
  have hmult : multiplicity H hH ε₀ = s.card :=
    (spectralProj_eq_sum_rankOne hH b hlim hev ε₀).2
  have hs_iff : ∀ k : κ, k ∈ s ↔ lam k = ε₀ := fun k => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  let g_rem : κ → ℝ := fun k => if lam k = ε₀ then 0 else Real.exp (-β * lam k)
  have hsum_rem : Summable g_rem :=
    Summable.of_nonneg_of_le (fun k => by dsimp [g_rem]; split_ifs <;> positivity)
      (fun k => by dsimp [g_rem]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum
  refine ⟨∑' k : κ, g_rem k, fun x => ?_⟩
  let Q := perturbEigenvalue H hH ε₀ x
  have hQ_sa := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_bd := isSpectralBddBelow_perturbEigenvalue hH hH_bd hH_cr ε₀ x
  let lam' : κ → ℝ := fun k => if lam k = ε₀ then x else lam k
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  have hQ_min : ∀ k : κ, minSpectrum Q ≤ lam' k := fun k => by
    apply minSpectrum_le_of_mem_realSpectrum_of_bddBelow hQ_bd
    rw [mem_realSpectrum_iff]
    exact eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hQ_ev k)
  let g_s : κ → ℝ := fun k => if lam k = ε₀ then Real.exp (-β * x) else 0
  have hsum_s : Summable g_s :=
    summable_of_ne_finset_zero (s := s) fun k hk => by
      dsimp [g_s]
      rw [ite_eq_right ((not_iff_not.mpr (hs_iff k)).mp hk)]
  have hsum_Q : Summable (fun k : κ => Real.exp (-β * lam' k)) := by
    refine (hsum_s.add hsum_rem).congr fun k => ?_
    dsimp [lam', g_s, g_rem]
    split_ifs <;> ring
  have htc_Q : IsGibbsTraceClass Q hQ_sa β :=
    (isGibbsTraceClass_iff_summable hQ_sa b hQ_ev hQ_min hβ).mpr hsum_Q
  refine ⟨htc_Q, ?_⟩
  rw [partitionFunc_eq_tsum hQ_sa b hQ_ev hQ_min hβ]
  have htsum_eq : (∑' k : κ, Real.exp (-β * lam' k)) =
      (∑' k : κ, g_s k) + ∑' k : κ, g_rem k := by
    rw [← hsum_s.tsum_add hsum_rem]
    refine tsum_congr fun k => ?_
    dsimp [lam', g_s, g_rem]
    split_ifs <;> ring
  have htsum_s : (∑' k : κ, g_s k) = (multiplicity H hH ε₀ : ℝ) * Real.exp (-β * x) := by
    rw [tsum_eq_sum (s := s)]
    · rw [Finset.sum_congr rfl fun k hk => ?_, Finset.sum_const, nsmul_eq_mul, hmult]
      dsimp [g_s]
      rw [ite_eq_left ((hs_iff k).mp hk)]
    · intro k hk
      dsimp [g_s]
      rw [ite_eq_right ((not_iff_not.mpr (hs_iff k)).mp hk)]
  rw [htsum_eq, htsum_s]

end ExpNegBeta

/-! ### Quon Logarithm Operator, Number Operator, and Thermodynamic Potentials -/

section QuonOperators

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Admissibility condition on `(q, β, z)` for the functional calculus operators `logOneSubOp` and
`quonNumOp`: `0 ≤ β`, `0 ≤ z`, and for `q > 0`, `z * q * exp (-β * minSpectrum H) < 1`. -/
@[expose]
def ValidQuonRegion (m q β z : ℝ) : Prop :=
  0 ≤ β ∧ 0 ≤ z ∧ (q ≤ 0 ∨ z * q * Real.exp (-β * m) < 1)

@[simp]
theorem validQuonRegion_iff (m q β z : ℝ) :
    ValidQuonRegion m q β z ↔ 0 ≤ β ∧ 0 ≤ z ∧ (q ≤ 0 ∨ z * q * Real.exp (-β * m) < 1) :=
  Iff.rfl

private lemma one_sub_mul_exp_bounds_of_valid {m q β z : ℝ} (hv : ValidQuonRegion m q β z)
    (t : ℝ) :
    0 < min 1 (1 - z * q * Real.exp (-β * m)) ∧
      min 1 (1 - z * q * Real.exp (-β * m)) ≤ 1 - z * q * Real.exp (-β * max t m) ∧
      1 - z * q * Real.exp (-β * max t m) ≤ max 1 (1 - z * q * Real.exp (-β * m)) := by
  rcases hv with ⟨hβ, hz, hq | hq⟩
  · have hexp_pos : 0 < Real.exp (-β * max t m) := Real.exp_pos _
    have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)
    have hzq : z * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz hq
    have hnp : z * q * Real.exp (-β * max t m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hzq hexp_pos.le
    have hle_m : z * q * Real.exp (-β * m) ≤ z * q * Real.exp (-β * max t m) :=
      mul_le_mul_of_nonpos_left hexp_le hzq
    have hlow_m : z * q * Real.exp (-β * m) ≤ 0 := hle_m.trans hnp
    refine ⟨lt_min zero_lt_one (by linarith), (min_le_left _ _).trans (by linarith),
      (by linarith : 1 - z * q * Real.exp (-β * max t m) ≤ 1 - z * q * Real.exp (-β * m)).trans
        (le_max_right _ _)⟩
  · by_cases hq0 : q ≤ 0
    · have hexp_pos : 0 < Real.exp (-β * max t m) := Real.exp_pos _
      have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)
      have hzq : z * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz hq0
      have hnp : z * q * Real.exp (-β * max t m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hzq hexp_pos.le
      have hle_m : z * q * Real.exp (-β * m) ≤ z * q * Real.exp (-β * max t m) :=
        mul_le_mul_of_nonpos_left hexp_le hzq
      refine ⟨lt_min zero_lt_one (by linarith), (min_le_left _ _).trans (by linarith),
        (by linarith : 1 - z * q * Real.exp (-β * max t m) ≤ 1 - z * q * Real.exp (-β * m)).trans
          (le_max_right _ _)⟩
    · have hqp : 0 < q := lt_of_not_ge hq0
      have hzqp : 0 ≤ z * q := mul_nonneg hz hqp.le
      have hexp_pos : 0 < Real.exp (-β * max t m) := Real.exp_pos _
      have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)
      have h1 : 0 ≤ z * q * Real.exp (-β * max t m) := mul_nonneg hzqp hexp_pos.le
      have h2 : z * q * Real.exp (-β * max t m) ≤ z * q * Real.exp (-β * m) :=
        mul_le_mul_of_nonneg_left hexp_le hzqp
      refine ⟨lt_min zero_lt_one (by linarith), (min_le_right _ _).trans (by linarith),
        (by linarith : 1 - z * q * Real.exp (-β * max t m) ≤ 1).trans (le_max_left _ _)⟩

private lemma one_sub_mul_exp_pos_of_valid {m q β z : ℝ} (hv : ValidQuonRegion m q β z)
    (t : ℝ) : 0 < 1 - z * q * Real.exp (-β * max t m) :=
  let ⟨h1, h2, _⟩ := one_sub_mul_exp_bounds_of_valid hv t
  h1.trans_le h2

private def logOneSubSymbol (m q β z : ℝ) : TauCeti.BoundedBorelFunction ℝ := by
  classical
  exact if hv : ValidQuonRegion m q β z then
    TauCeti.BoundedBorelFunction.ofFunction
      (fun t : ℝ => (Real.log (1 - z * q * Real.exp (-β * max t m)) : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (Real.measurable_log.comp
          (continuous_const.sub (continuous_const.mul
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.max continuous_const))))).measurable))
      ⟨|Real.log (1 - z * q * Real.exp (-β * m))|, abs_nonneg _, fun t => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        rcases hv with ⟨hβ, hz, hq | hq⟩
        · have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)
          have hzq : z * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz hq
          have h1 : 1 ≤ 1 - z * q * Real.exp (-β * max t m) := by
            have := mul_nonpos_of_nonpos_of_nonneg hzq (Real.exp_pos (-β * max t m)).le
            linarith
          have h2 : 1 - z * q * Real.exp (-β * max t m) ≤ 1 - z * q * Real.exp (-β * m) := by
            have := mul_le_mul_of_nonpos_left hexp_le hzq
            linarith
          have hlog1 : 0 ≤ Real.log (1 - z * q * Real.exp (-β * max t m)) :=
            Real.log_nonneg h1
          have hlog2 : Real.log (1 - z * q * Real.exp (-β * max t m)) ≤
              Real.log (1 - z * q * Real.exp (-β * m)) :=
            Real.log_le_log (by linarith) h2
          rw [abs_of_nonneg hlog1, abs_of_nonneg (hlog1.trans hlog2)]
          exact hlog2
        · by_cases hq0 : q ≤ 0
          · have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
              rw [Real.exp_le_exp]
              exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)
            have hzq : z * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz hq0
            have h1 : 1 ≤ 1 - z * q * Real.exp (-β * max t m) := by
              have := mul_nonpos_of_nonpos_of_nonneg hzq (Real.exp_pos (-β * max t m)).le
              linarith
            have h2 : 1 - z * q * Real.exp (-β * max t m) ≤ 1 - z * q * Real.exp (-β * m) := by
              have := mul_le_mul_of_nonpos_left hexp_le hzq
              linarith
            have hlog1 : 0 ≤ Real.log (1 - z * q * Real.exp (-β * max t m)) :=
              Real.log_nonneg h1
            have hlog2 : Real.log (1 - z * q * Real.exp (-β * max t m)) ≤
                Real.log (1 - z * q * Real.exp (-β * m)) :=
              Real.log_le_log (by linarith) h2
            rw [abs_of_nonneg hlog1, abs_of_nonneg (hlog1.trans hlog2)]
            exact hlog2
          · have hqp : 0 < q := lt_of_not_ge hq0
            have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
              rw [Real.exp_le_exp]
              exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hβ)
            have hpos_m : 0 < 1 - z * q * Real.exp (-β * m) := sub_pos.mpr hq
            have hle1 : 1 - z * q * Real.exp (-β * max t m) ≤ 1 := by
              have := mul_nonneg (mul_nonneg hz hqp.le) (Real.exp_pos (-β * max t m)).le
              linarith
            have hge_m : 1 - z * q * Real.exp (-β * m) ≤ 1 - z * q * Real.exp (-β * max t m) := by
              have := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hz hqp.le)
              linarith
            have hlog1 : Real.log (1 - z * q * Real.exp (-β * m)) ≤
                Real.log (1 - z * q * Real.exp (-β * max t m)) :=
              Real.log_le_log hpos_m hge_m
            have hlog2 : Real.log (1 - z * q * Real.exp (-β * max t m)) ≤ 0 :=
              Real.log_nonpos (hpos_m.trans_le hge_m).le hle1
            rw [abs_of_nonpos hlog2, abs_of_nonpos (hlog1.trans hlog2)]
            exact neg_le_neg hlog1⟩
  else 0

private lemma logOneSubSymbol_apply {m q β z : ℝ} (hv : ValidQuonRegion m q β z) (t : ℝ) :
    logOneSubSymbol m q β z t = (Real.log (1 - z * q * Real.exp (-β * max t m)) : ℂ) := by
  classical
  dsimp [logOneSubSymbol]
  rw [dite_eq_left hv, TauCeti.BoundedBorelFunction.ofFunction_apply]

private lemma logOneSubSymbol_of_not_valid {m q β z : ℝ} (hv : ¬ ValidQuonRegion m q β z) :
    logOneSubSymbol m q β z = 0 := by
  classical
  dsimp [logOneSubSymbol]
  exact dite_eq_right hv

/-- The bounded operator $\ln(I - z q e^{-\beta H}) : \mathcal{H} \to_L \mathcal{H}$ defined via
spectral Borel functional calculus (`0` outside `ValidQuonRegion`). -/
def logOneSubOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).integral (logOneSubSymbol (minSpectrum H) q β z)

private theorem logOneSubOp_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    logOneSubOp H hH q β z =
      (H.realSpectralPVM hH).integral (logOneSubSymbol (minSpectrum H) q β z) := by
  unfold logOneSubOp; rfl

/-- `logOneSubOp H hH q β z` is self-adjoint. -/
theorem isSelfAdjoint_logOneSubOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    IsSelfAdjoint (logOneSubOp H hH q β z) := by
  rw [logOneSubOp_def]
  by_cases hv : ValidQuonRegion (minSpectrum H) q β z
  · exact pvm_integral_real_isSelfAdjoint H hH _
      (fun t => Real.log (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
      (logOneSubSymbol_apply hv)
  · rw [logOneSubSymbol_of_not_valid hv, map_zero]
    simp

/-- Eigenbasis action of `logOneSubOp`. -/
theorem logOneSubOp_eigenbasis {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) (k : κ) :
    logOneSubOp H hH q β z (b k) =
      (Real.log (1 - z * q * Real.exp (-β * lam k)) : ℂ) • b k := by
  rw [logOneSubOp_def, pvm_integral_real_eigenbasis hH b hev _
    (fun t => Real.log (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (logOneSubSymbol_apply hv) k, max_eq_left (hmin k)]

/-- Parameter rescaling of `logOneSubOp` for `0 < c`:
`logOneSubOp H hH (q / c) β (z * c) = logOneSubOp H hH q β z`. -/
theorem logOneSubOp_rescale (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q : ℝ) {c β z : ℝ}
    (hc : 0 < c) :
    logOneSubOp H hH (q / c) β (z * c) = logOneSubOp H hH q β z := by
  rw [logOneSubOp_def, logOneSubOp_def]
  congr 1
  have hv_eq : ValidQuonRegion (minSpectrum H) (q / c) β (z * c) ↔
      ValidQuonRegion (minSpectrum H) q β z := by
    refine ⟨fun ⟨hβ, hzc, hq⟩ => ?_, fun ⟨hβ, hz, hq⟩ => ?_⟩
    · refine ⟨hβ, nonneg_of_mul_nonneg_left hzc hc, ?_⟩
      rcases hq with hle | hlt
      · exact Or.inl (by rwa [div_le_iff₀ hc, zero_mul] at hle)
      · exact Or.inr (by
          calc z * q * Real.exp (-β * minSpectrum H)
              = (z * c) * (q / c) * Real.exp (-β * minSpectrum H) := by field_simp [hc.ne']
            _ < 1 := hlt)
    · refine ⟨hβ, mul_nonneg hz hc.le, ?_⟩
      rcases hq with hle | hlt
      · exact Or.inl (by rwa [div_le_iff₀ hc, zero_mul])
      · exact Or.inr (by
          calc (z * c) * (q / c) * Real.exp (-β * minSpectrum H)
              = z * q * Real.exp (-β * minSpectrum H) := by field_simp [hc.ne']
            _ < 1 := hlt)
  by_cases hv : ValidQuonRegion (minSpectrum H) q β z
  · have hv' : ValidQuonRegion (minSpectrum H) (q / c) β (z * c) := hv_eq.mpr hv
    ext t
    rw [logOneSubSymbol_apply hv' t, logOneSubSymbol_apply hv t]
    have hmul : (z * c) * (q / c) = z * q := by field_simp [hc.ne']
    rw [hmul]
  · have hv' : ¬ ValidQuonRegion (minSpectrum H) (q / c) β (z * c) := fun h => hv (hv_eq.mp h)
    rw [logOneSubSymbol_of_not_valid hv', logOneSubSymbol_of_not_valid hv]

private lemma neg_inv_mul_log_one_sub_nonneg {m q β z : ℝ} (hv : ValidQuonRegion m q β z)
    (hq : q ≠ 0) (t : ℝ) :
    0 ≤ (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t m)) := by
  have hpos := one_sub_mul_exp_pos_of_valid hv t
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · have h1 : 1 ≤ 1 - z * q * Real.exp (-β * max t m) := by
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.2.1 hqn.le)
        (Real.exp_pos (-β * max t m)).le
      linarith
    exact mul_nonneg (neg_nonneg.mpr (inv_nonpos.mpr hqn.le)) (Real.log_nonneg h1)
  · have hle1 : 1 - z * q * Real.exp (-β * max t m) ≤ 1 := by
      have := mul_nonneg (mul_nonneg hv.2.1 hqp.le) (Real.exp_pos (-β * max t m)).le
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hqp.le))
      (Real.log_nonpos hpos.le hle1)

private lemma neg_inv_mul_log_one_sub_le_fermi {m q β z : ℝ} (hv : ValidQuonRegion m q β z)
    (hq : q < 0) (t : ℝ) :
    (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t m)) ≤ z * Real.exp (-β * max t m) := by
  have hpos := one_sub_mul_exp_pos_of_valid hv t
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hinv : 0 ≤ -q⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hq.le)
  calc (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t m))
      ≤ (-q⁻¹) * ((1 - z * q * Real.exp (-β * max t m)) - 1) :=
        mul_le_mul_of_nonneg_left hlog hinv
    _ = z * Real.exp (-β * max t m) := by
        have hq0 : q ≠ 0 := hq.ne
        field_simp [hq0]
        ring

private lemma neg_inv_mul_log_one_sub_le_bose {m q β z : ℝ} (hv : ValidQuonRegion m q β z)
    (hq : 0 < q) (hr : z * q * Real.exp (-β * m) < 1) (t : ℝ) :
    (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t m)) ≤
      (z / (1 - z * q * Real.exp (-β * m))) * Real.exp (-β * max t m) := by
  have hpos := one_sub_mul_exp_pos_of_valid hv t
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hneg : -Real.log (1 - z * q * Real.exp (-β * max t m)) ≤
      (z * q * Real.exp (-β * max t m)) / (1 - z * q * Real.exp (-β * max t m)) := by
    have heq : (1 - z * q * Real.exp (-β * max t m))⁻¹ - 1 =
        (z * q * Real.exp (-β * max t m)) / (1 - z * q * Real.exp (-β * max t m)) := by
      rw [neg_mul] at hpos ⊢
      field_simp [hpos.ne']
      ring
    linarith
  have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hv.1)
  have hden_le : 1 - z * q * Real.exp (-β * m) ≤ 1 - z * q * Real.exp (-β * max t m) := by
    have := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hv.2.1 hq.le)
    linarith
  have hnum_nn : 0 ≤ z * q * Real.exp (-β * max t m) :=
    mul_nonneg (mul_nonneg hv.2.1 hq.le) (Real.exp_pos _).le
  have hmono : (z * q * Real.exp (-β * max t m)) / (1 - z * q * Real.exp (-β * max t m)) ≤
      (z * q * Real.exp (-β * max t m)) / (1 - z * q * Real.exp (-β * m)) :=
    div_le_div_of_nonneg_left hnum_nn (sub_pos.mpr hr) hden_le
  have hstep : (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t m)) ≤
      q⁻¹ * ((z * q * Real.exp (-β * max t m)) / (1 - z * q * Real.exp (-β * m))) := by
    calc (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t m))
        = q⁻¹ * (-Real.log (1 - z * q * Real.exp (-β * max t m))) := by ring
      _ ≤ q⁻¹ * ((z * q * Real.exp (-β * max t m)) / (1 - z * q * Real.exp (-β * m))) :=
          mul_le_mul_of_nonneg_left (hneg.trans hmono) (inv_pos.mpr hq).le
  refine hstep.trans_eq ?_
  have hq0 : q ≠ 0 := hq.ne'
  field_simp [hq0]

/-- `(-(q⁻¹) : ℂ) • logOneSubOp H hH q β z` is positive for `q ≠ 0` in `ValidQuonRegion`. -/
theorem neg_inv_smul_logOneSubOp_isPositive (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q ≠ 0) (hv : ValidQuonRegion (minSpectrum H) q β z) :
    (((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z).IsPositive := by
  rw [logOneSubOp_def, ← map_smul]
  refine pvm_integral_real_isPositive H hH _
    (fun t => (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (fun t => by
      rw [TauCeti.BoundedBorelFunction.smul_apply, logOneSubSymbol_apply hv t,
        ← Complex.ofReal_mul])
    (fun t => neg_inv_mul_log_one_sub_nonneg hv hq t)

/-- `0 ≤ ((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z` in the Loewner order. -/
theorem neg_inv_smul_logOneSubOp_nonneg (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q ≠ 0) (hv : ValidQuonRegion (minSpectrum H) q β z) :
    0 ≤ ((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (neg_inv_smul_logOneSubOp_isPositive H hH hq hv)

/-- Loewner upper bound for Fermi-like quons (`q < 0`):
`((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z ≤ (z : ℂ) • expNegBeta H hH β`. -/
theorem neg_inv_smul_logOneSubOp_le_fermi (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q < 0) (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    ((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z ≤ (z : ℂ) • expNegBeta H hH β := by
  have hv : ValidQuonRegion (minSpectrum H) q β z := ⟨hβ, hz, Or.inl hq.le⟩
  rw [logOneSubOp_def, expNegBeta_def, ← map_smul, ← map_smul]
  refine pvm_integral_real_le H hH _ _
    (fun t => (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (fun t => z * Real.exp (-β * max t (minSpectrum H)))
    (fun t => by
      rw [TauCeti.BoundedBorelFunction.smul_apply, logOneSubSymbol_apply hv t,
        ← Complex.ofReal_mul])
    (fun t => by
      rw [TauCeti.BoundedBorelFunction.smul_apply, expNegBetaSymbol_apply hβ t,
        ← Complex.ofReal_mul])
    (fun t => neg_inv_mul_log_one_sub_le_fermi hv hq t)

/-- Loewner upper bound for Bose-like quons (`0 < q`):
`((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z` is bounded above by
`((z / (1 - z * q * Real.exp (-β * minSpectrum H)) : ℝ) : ℂ) • expNegBeta H hH β`. -/
theorem neg_inv_smul_logOneSubOp_le_bose (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : 0 < q) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hr : z * q * Real.exp (-β * minSpectrum H) < 1) :
    ((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z ≤
      ((z / (1 - z * q * Real.exp (-β * minSpectrum H)) : ℝ) : ℂ) • expNegBeta H hH β := by
  have hv : ValidQuonRegion (minSpectrum H) q β z := ⟨hβ, hz, Or.inr hr⟩
  rw [logOneSubOp_def, expNegBeta_def, ← map_smul, ← map_smul]
  refine pvm_integral_real_le H hH _ _
    (fun t => (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (fun t => (z / (1 - z * q * Real.exp (-β * minSpectrum H))) *
      Real.exp (-β * max t (minSpectrum H)))
    (fun t => by
      rw [TauCeti.BoundedBorelFunction.smul_apply, logOneSubSymbol_apply hv t,
        ← Complex.ofReal_mul])
    (fun t => by
      rw [TauCeti.BoundedBorelFunction.smul_apply, expNegBetaSymbol_apply hβ t,
        ← Complex.ofReal_mul])
    (fun t => neg_inv_mul_log_one_sub_le_bose hv hq hr t)

/-- Under `IsGibbsTraceClass H hH β`, `((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z` is trace class. -/
theorem neg_inv_smul_logOneSubOp_mem_traceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q ≠ 0) (hv : ValidQuonRegion (minSpectrum H) q β z)
    (htc : IsGibbsTraceClass H hH β) :
    (((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule := by
  have hnonneg := neg_inv_smul_logOneSubOp_nonneg H hH hq hv
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le hnonneg
      (neg_inv_smul_logOneSubOp_le_fermi H hH hqn hv.1 hv.2.1)
      (Submodule.smul_mem _ (z : ℂ) htc)
  · have hr : z * q * Real.exp (-β * minSpectrum H) < 1 := by
      rcases hv.2.2 with hle | hlt
      · exact (not_le_of_gt hqp hle).elim
      · exact hlt
    exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le hnonneg
      (neg_inv_smul_logOneSubOp_le_bose H hH hqp hv.1 hv.2.1 hr)
      (Submodule.smul_mem _ ((z / (1 - z * q * Real.exp (-β * minSpectrum H)) : ℝ) : ℂ) htc)

/-- Under `IsGibbsTraceClass H hH β`, `logOneSubOp H hH q β z` itself is trace class. -/
theorem logOneSubOp_mem_traceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q ≠ 0) (hv : ValidQuonRegion (minSpectrum H) q β z)
    (htc : IsGibbsTraceClass H hH β) :
    logOneSubOp H hH q β z ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule := by
  have h := Submodule.smul_mem _ ((-q : ℝ) : ℂ)
    (neg_inv_smul_logOneSubOp_mem_traceClass H hH hq hv htc)
  have hcancel : ((-q : ℝ) : ℂ) • (((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z) =
      logOneSubOp H hH q β z := by
    rw [smul_smul, ← Complex.ofReal_mul]
    simp [mul_inv_cancel₀ hq]
  rwa [hcancel] at h

/-- Eigenbasis trace series for `(-(q⁻¹) : ℂ) • logOneSubOp H hH q β z`. -/
theorem neg_inv_div_q_trace_logOneSubOp_eq_tsum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ} (hq : q ≠ 0)
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    -(logOneSubOp H hH q β z).operatorTrace.re / q =
      ∑' k : κ, -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := by
  have hsmul : -(logOneSubOp H hH q β z).operatorTrace.re / q =
      ((((-q⁻¹ : ℝ) : ℂ) • logOneSubOp H hH q β z).operatorTrace).re := by
    rw [ContinuousLinearMap.operatorTrace_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hsmul, logOneSubOp_def, ← map_smul]
  rw [pvm_integral_real_operatorTrace_eq_tsum hH b hev _
    (fun t => (-q⁻¹) * Real.log (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (fun t => by
      rw [TauCeti.BoundedBorelFunction.smul_apply, logOneSubSymbol_apply hv t,
        ← Complex.ofReal_mul])
    (fun t => neg_inv_mul_log_one_sub_nonneg hv hq t)]
  refine tsum_congr fun k => ?_
  rw [max_eq_left (hmin k)]
  ring

private def quonNumSymbol (m q β z : ℝ) : TauCeti.BoundedBorelFunction ℝ := by
  classical
  exact if hv : ValidQuonRegion m q β z then
    TauCeti.BoundedBorelFunction.ofFunction
      (fun t : ℝ =>
        ((z * Real.exp (-β * max t m) / (1 - z * q * Real.exp (-β * max t m)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.max continuous_const)))).div
          (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.max continuous_const)))))
          (fun t => (one_sub_mul_exp_pos_of_valid hv t).ne'))).measurable
      ⟨z * Real.exp (-β * m) / min 1 (1 - z * q * Real.exp (-β * m)),
        div_nonneg (mul_nonneg hv.2.1 (Real.exp_pos _).le)
          (one_sub_mul_exp_bounds_of_valid hv 0).1.le,
        fun t => by
          have hb := one_sub_mul_exp_bounds_of_valid hv t
          have hexp_le : Real.exp (-β * max t m) ≤ Real.exp (-β * m) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonpos_left (le_max_right t m) (neg_nonpos.mpr hv.1)
          have hnn : 0 ≤ z * Real.exp (-β * max t m) /
              (1 - z * q * Real.exp (-β * max t m)) :=
            div_nonneg (mul_nonneg hv.2.1 (Real.exp_pos _).le) (hb.1.trans_le hb.2.1).le
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
          exact div_le_div₀ (mul_nonneg hv.2.1 (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hexp_le hv.2.1) hb.1 hb.2.1⟩
  else 0

private lemma quonNumSymbol_apply {m q β z : ℝ} (hv : ValidQuonRegion m q β z) (t : ℝ) :
    quonNumSymbol m q β z t =
      ((z * Real.exp (-β * max t m) / (1 - z * q * Real.exp (-β * max t m)) : ℝ) : ℂ) := by
  classical
  dsimp [quonNumSymbol]
  rw [dite_eq_left hv, TauCeti.BoundedBorelFunction.ofFunction_apply]

private lemma quonNumSymbol_of_not_valid {m q β z : ℝ} (hv : ¬ ValidQuonRegion m q β z) :
    quonNumSymbol m q β z = 0 := by
  classical
  dsimp [quonNumSymbol]
  exact dite_eq_right hv

/-- The quon occupation-number operator $(z^{-1} e^{\beta H} - q)^{-1} =
z e^{-\beta H} (I - z q e^{-\beta H})^{-1} : \mathcal{H} \to_L \mathcal{H}$ (`0` outside
`ValidQuonRegion`). -/
def quonNumOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).integral (quonNumSymbol (minSpectrum H) q β z)

private theorem quonNumOp_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    quonNumOp H hH q β z =
      (H.realSpectralPVM hH).integral (quonNumSymbol (minSpectrum H) q β z) := by
  unfold quonNumOp; rfl

/-- `quonNumOp H hH q β z` is self-adjoint. -/
theorem isSelfAdjoint_quonNumOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    IsSelfAdjoint (quonNumOp H hH q β z) := by
  rw [quonNumOp_def]
  by_cases hv : ValidQuonRegion (minSpectrum H) q β z
  · exact pvm_integral_real_isSelfAdjoint H hH _
      (fun t => z * Real.exp (-β * max t (minSpectrum H)) /
        (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
      (quonNumSymbol_apply hv)
  · rw [quonNumSymbol_of_not_valid hv, map_zero]
    simp

/-- `quonNumOp H hH q β z` is positive in `ValidQuonRegion`. -/
theorem isPositive_quonNumOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    (quonNumOp H hH q β z).IsPositive := by
  rw [quonNumOp_def]
  exact pvm_integral_real_isPositive H hH _
    (fun t => z * Real.exp (-β * max t (minSpectrum H)) /
      (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (quonNumSymbol_apply hv)
    (fun t => div_nonneg (mul_nonneg hv.2.1 (Real.exp_pos _).le)
      (one_sub_mul_exp_pos_of_valid hv t).le)

/-- `0 ≤ quonNumOp H hH q β z` in the Loewner order. -/
theorem nonneg_quonNumOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    0 ≤ quonNumOp H hH q β z :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_quonNumOp H hH hv)

/-- At `q = 0` (`0 ≤ β`, `0 ≤ z`), `quonNumOp H hH 0 β z = (z : ℂ) • expNegBeta H hH β`. -/
theorem quonNumOp_zero_eq (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β z : ℝ}
    (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    quonNumOp H hH 0 β z = (z : ℂ) • expNegBeta H hH β := by
  have hv : ValidQuonRegion (minSpectrum H) 0 β z := ⟨hβ, hz, Or.inl le_rfl⟩
  rw [quonNumOp_def, expNegBeta_def, ← map_smul]
  congr 1
  ext t
  rw [quonNumSymbol_apply hv t, TauCeti.BoundedBorelFunction.smul_apply,
    expNegBetaSymbol_apply hβ t, ← Complex.ofReal_mul]
  simp

/-- Eigenbasis action of `quonNumOp`. -/
theorem quonNumOp_eigenbasis {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) (k : κ) :
    quonNumOp H hH q β z (b k) =
      ((z * Real.exp (-β * lam k) / (1 - z * q * Real.exp (-β * lam k)) : ℝ) : ℂ) • b k := by
  rw [quonNumOp_def, pvm_integral_real_eigenbasis hH b hev _
    (fun t => z * Real.exp (-β * max t (minSpectrum H)) /
      (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (quonNumSymbol_apply hv) k, max_eq_left (hmin k)]

/-- Under `IsGibbsTraceClass H hH β`, `quonNumOp H hH q β z` is trace class. -/
theorem quonNumOp_mem_traceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    quonNumOp H hH q β z ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule := by
  let B : ℝ := min 1 (1 - z * q * Real.exp (-β * minSpectrum H))
  have hB : 0 < B := (one_sub_mul_exp_bounds_of_valid hv 0).1
  have hle : quonNumOp H hH q β z ≤ ((z / B : ℝ) : ℂ) • expNegBeta H hH β := by
    rw [quonNumOp_def, expNegBeta_def, ← map_smul]
    refine pvm_integral_real_le H hH _ _
      (fun t => z * Real.exp (-β * max t (minSpectrum H)) /
        (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
      (fun t => (z / B) * Real.exp (-β * max t (minSpectrum H)))
      (quonNumSymbol_apply hv)
      (fun t => by
        rw [TauCeti.BoundedBorelFunction.smul_apply, expNegBetaSymbol_apply hv.1 t,
          ← Complex.ofReal_mul])
      fun t => ?_
    have hb := one_sub_mul_exp_bounds_of_valid hv t
    rw [div_mul_eq_mul_div, mul_comm (z : ℝ)]
    rw [mul_comm (Real.exp _) z]
    exact div_le_div_of_nonneg_left (mul_nonneg hv.2.1 (Real.exp_pos _).le) hB hb.2.1
  exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (nonneg_quonNumOp H hH hv) hle (Submodule.smul_mem _ ((z / B : ℝ) : ℂ) htc)

/-- Bose grand partition function `Z_1 = exp (-Tr ln(I - z e^{-β H}))`. -/
@[expose]
def grandPartitionBose (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) : ℝ :=
  Real.exp (-(logOneSubOp H hH 1 β z).operatorTrace.re)

/-- Definitional unfolding of `grandPartitionBose`. -/
theorem grandPartitionBose_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    grandPartitionBose H hH β z = Real.exp (-(logOneSubOp H hH 1 β z).operatorTrace.re) := rfl

/-- Fermi grand partition function `Z_{-1} = exp (Tr ln(I + z e^{-β H}))`. -/
@[expose]
def grandPartitionFermi (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) : ℝ :=
  Real.exp ((logOneSubOp H hH (-1) β z).operatorTrace.re)

/-- Definitional unfolding of `grandPartitionFermi`. -/
theorem grandPartitionFermi_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    grandPartitionFermi H hH β z = Real.exp ((logOneSubOp H hH (-1) β z).operatorTrace.re) := rfl

/-- Boltzmann grand partition function `Z_0 = exp (z * Tr(e^{-β H}))`. -/
@[expose]
def grandPartitionBoltzmann (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) : ℝ :=
  Real.exp (z * partitionFunc H hH β)

/-- Definitional unfolding of `grandPartitionBoltzmann`. -/
theorem grandPartitionBoltzmann_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    grandPartitionBoltzmann H hH β z = Real.exp (z * partitionFunc H hH β) := rfl

/-- Unified grand partition function $Z_q(\beta, z)$ for all $q \in [-1, 1]$: equals $Z_0$ at
$q = 0$ and $\exp(-\mathrm{Tr}\ln(I - z q e^{-\beta H}) / q)$ for $q \neq 0$. -/
@[expose]
def grandPartition (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) : ℝ :=
  if q = 0 then Real.exp (z * partitionFunc H hH β)
  else Real.exp (-(logOneSubOp H hH q β z).operatorTrace.re / q)

/-- Definitional unfolding of `grandPartition`. -/
theorem grandPartition_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    grandPartition H hH q β z =
      if q = 0 then Real.exp (z * partitionFunc H hH β)
      else Real.exp (-(logOneSubOp H hH q β z).operatorTrace.re / q) := rfl

@[simp]
theorem grandPartition_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    grandPartition H hH 0 β z = grandPartitionBoltzmann H hH β z := by
  simp [grandPartition_def, grandPartitionBoltzmann_def]

@[simp]
theorem grandPartition_one (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    grandPartition H hH 1 β z = grandPartitionBose H hH β z := by
  simp [grandPartition_def, grandPartitionBose_def]

@[simp]
theorem grandPartition_neg_one (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    grandPartition H hH (-1) β z = grandPartitionFermi H hH β z := by
  simp [grandPartition_def, grandPartitionFermi_def]

theorem grandPartition_pos (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    0 < grandPartition H hH q β z := by
  rw [grandPartition_def]
  split_ifs <;> exact Real.exp_pos _

/-- Bose-like rescaling `Z_q(β, z) = (Z_1(β, z * q))^{1/q}` for `0 < q`. -/
theorem grandPartition_eq_bose_rescale (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : 0 < q) :
    grandPartition H hH q β z = (grandPartitionBose H hH β (z * q)) ^ q⁻¹ := by
  rw [grandPartition_def, ite_eq_right hq.ne', grandPartitionBose_def]
  have hlog : logOneSubOp H hH 1 β (z * q) = logOneSubOp H hH q β z := by
    simpa [div_self hq.ne'] using logOneSubOp_rescale H hH q hq
  rw [hlog, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1

/-- Fermi-like rescaling `Z_q(β, z) = (Z_{-1}(β, z * |q|))^{1/|q|}` for `q < 0`. -/
theorem grandPartition_eq_fermi_rescale (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q < 0) :
    grandPartition H hH q β z = (grandPartitionFermi H hH β (z * (-q))) ^ (-q)⁻¹ := by
  rw [grandPartition_def, ite_eq_right hq.ne, grandPartitionFermi_def]
  have hnegq : 0 < -q := neg_pos.mpr hq
  have hlog : logOneSubOp H hH (-1) β (z * (-q)) = logOneSubOp H hH q β z := by
    simpa [div_neg, div_self hq.ne] using logOneSubOp_rescale H hH q hnegq
  rw [hlog, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- `1 ≤ grandPartition H hH q β z` in `ValidQuonRegion`. -/
theorem one_le_grandPartition (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    1 ≤ grandPartition H hH q β z := by
  rw [grandPartition_def]
  split_ifs with hq
  · exact Real.one_le_exp (mul_nonneg hv.2.1 (partitionFunc_nonneg H hH hv.1))
  · have hpos := (neg_inv_smul_logOneSubOp_isPositive H hH hq hv).re_operatorTrace_nonneg
    rw [RCLike.re_to_complex, ContinuousLinearMap.operatorTrace_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos
    have hnn : 0 ≤ -(logOneSubOp H hH q β z).operatorTrace.re / q := by
      have heq : -(logOneSubOp H hH q β z).operatorTrace.re / q =
          (-q⁻¹) * (logOneSubOp H hH q β z).operatorTrace.re := by ring
      linarith
    exact Real.one_le_exp hnn

/-- Eigenbasis expansion of `Real.log (grandPartition H hH q β z)` for all `q`. -/
theorem log_grandPartition_eq_tsum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    Real.log (grandPartition H hH q β z) =
      if q = 0 then z * ∑' k : κ, Real.exp (-β * lam k)
      else ∑' k : κ, -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := by
  rw [grandPartition_def]
  split_ifs with hq
  · rw [Real.log_exp, partitionFunc_eq_tsum hH b hev hmin hv.1]
  · rw [Real.log_exp, neg_inv_div_q_trace_logOneSubOp_eq_tsum hH b hev hmin hq hv]

/-- Distinct-eigenvalue expansion of `Real.log (grandPartition H hH q β z)` for `q ≠ 0`. -/
theorem log_grandPartition_eq_tsum_spectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β z : ℝ} (hq : q ≠ 0) (hv : ValidQuonRegion (minSpectrum H) q β z)
    (htc : IsGibbsTraceClass H hH β) :
    Real.log (grandPartition H hH q β z) =
      ∑' ε : realSpectrum H,
        -(multiplicity H hH ε.1 : ℝ) * Real.log (1 - z * q * Real.exp (-β * ε.1)) / q := by
  obtain ⟨κ, b, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hmem := neg_inv_smul_logOneSubOp_mem_traceClass H hH hq hv htc
  have hsum : Summable (fun k : κ => -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q) := by
    have hdiag := ContinuousLinearMap.summable_re_inner_of_mem_traceClass hmem b
    refine hdiag.congr fun k => ?_
    rw [smul_apply, logOneSubOp_eigenbasis hH b hev hmin hv k,
      smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k,
      RCLike.re_to_complex, ← Complex.ofReal_mul]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    ring
  rw [log_grandPartition_eq_tsum hH b hev hmin hv, ite_eq_right hq]
  rw [tsum_eigenbasis_eq_tsum_realSpectrum hH b hlim hev
    (g := fun ε => -(Real.log (1 - z * q * Real.exp (-β * ε))) / q) hsum]
  exact tsum_congr fun ε => by ring

/-- Landau grand potential $\Omega_q(\beta, z) = -\beta^{-1} \ln Z_q(\beta, z)$. -/
@[expose]
def landauPotential (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) : ℝ :=
  -(β⁻¹) * Real.log (grandPartition H hH q β z)

/-- Definitional unfolding of `landauPotential`. -/
theorem landauPotential_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    landauPotential H hH q β z = -(β⁻¹) * Real.log (grandPartition H hH q β z) := rfl

/-- Single-level occupation number $n_q(\varepsilon) = g / (z^{-1} e^{\beta \varepsilon} - q)$. -/
@[expose]
def occNumSingle (q β z : ℝ) (g : ℕ) (ε : ℝ) : ℝ :=
  (g : ℝ) / (z⁻¹ * Real.exp (β * ε) - q)

/-- Definitional unfolding of `occNumSingle`. -/
theorem occNumSingle_def (q β z : ℝ) (g : ℕ) (ε : ℝ) :
    occNumSingle q β z g ε = (g : ℝ) / (z⁻¹ * Real.exp (β * ε) - q) := rfl

/-- When `0 < z`, `occNumSingle q β z g ε = g * z * exp(-β ε) / (1 - z q exp(-β ε))`. -/
theorem occNumSingle_eq_mul_exp_neg (q β : ℝ) {z : ℝ} (hz : 0 < z) (g : ℕ) (ε : ℝ) :
    occNumSingle q β z g ε =
      (g : ℝ) * (z * Real.exp (-β * ε) / (1 - z * q * Real.exp (-β * ε))) := by
  rw [occNumSingle_def, neg_mul, Real.exp_neg]
  have he : Real.exp (β * ε) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hz.ne', he]

/-- Occupation number of energy level `ε` for operator `H`:
`n_q(ε) = multiplicity H hH ε / (z⁻¹ e^{β ε} - q)`. -/
@[expose]
def occNum (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z ε : ℝ) : ℝ :=
  occNumSingle q β z (multiplicity H hH ε) ε

/-- Definitional unfolding of `occNum`. -/
theorem occNum_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z ε : ℝ) :
    occNum H hH q β z ε = occNumSingle q β z (multiplicity H hH ε) ε := rfl

/-- Total expected particle number $N = \mathrm{Tr}((z^{-1} e^{\beta H} - q)^{-1})$. -/
@[expose]
def totalNum (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) : ℝ :=
  (quonNumOp H hH q β z).operatorTrace.re

/-- Definitional unfolding of `totalNum`. -/
theorem totalNum_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β z : ℝ) :
    totalNum H hH q β z = (quonNumOp H hH q β z).operatorTrace.re := rfl

/-- Nonnegativity of `totalNum` in `ValidQuonRegion`. -/
theorem totalNum_nonneg (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {q β z : ℝ}
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    0 ≤ totalNum H hH q β z :=
  (isPositive_quonNumOp H hH hv).re_operatorTrace_nonneg

/-- For `q = 0`, `totalNum H hH 0 β z = z * partitionFunc H hH β`. -/
theorem totalNum_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β z : ℝ}
    (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    totalNum H hH 0 β z = z * partitionFunc H hH β := by
  rw [totalNum_def, quonNumOp_zero_eq H hH hβ hz, ContinuousLinearMap.operatorTrace_smul,
    partitionFunc_def]
  simp

/-- Eigenbasis sum formula `totalNum H hH q β z = ∑' k, (z⁻¹ exp(β lam k) - q)⁻¹`. -/
theorem totalNum_eq_tsum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β : ℝ} {z : ℝ} (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) :
    totalNum H hH q β z = ∑' k : κ, (z⁻¹ * Real.exp (β * lam k) - q)⁻¹ := by
  rw [totalNum_def, quonNumOp_def, pvm_integral_real_operatorTrace_eq_tsum hH b hev _
    (fun t => z * Real.exp (-β * max t (minSpectrum H)) /
      (1 - z * q * Real.exp (-β * max t (minSpectrum H))))
    (quonNumSymbol_apply hv)
    (fun t => div_nonneg (mul_nonneg hv.2.1 (Real.exp_pos _).le)
      (one_sub_mul_exp_pos_of_valid hv t).le)]
  refine tsum_congr fun k => ?_
  rw [max_eq_left (hmin k), neg_mul, Real.exp_neg]
  have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hz.ne', he]

/-- Distinct-eigenvalue spectral sum `totalNum H hH q β z = ∑' ε : realSpectrum H, occNum ... ε.1`.
-/
theorem totalNum_eq_tsum_occNum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β z : ℝ} (hz : 0 < z) (hv : ValidQuonRegion (minSpectrum H) q β z)
    (htc : IsGibbsTraceClass H hH β) :
    totalNum H hH q β z = ∑' ε : realSpectrum H, occNum H hH q β z ε.1 := by
  obtain ⟨κ, b, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hmem := quonNumOp_mem_traceClass H hH hv htc
  have hsum : Summable (fun k : κ => (z⁻¹ * Real.exp (β * lam k) - q)⁻¹) := by
    have hdiag := ContinuousLinearMap.summable_re_inner_of_mem_traceClass hmem b
    refine hdiag.congr fun k => ?_
    rw [quonNumOp_eigenbasis hH b hev hmin hv k, inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 k, RCLike.re_to_complex]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re,
      neg_mul, Real.exp_neg]
    have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hz.ne', he]
  rw [totalNum_eq_tsum hH b hev hmin hz hv,
    tsum_eigenbasis_eq_tsum_realSpectrum hH b hlim hev
      (g := fun ε => (z⁻¹ * Real.exp (β * ε) - q)⁻¹) hsum]
  exact tsum_congr fun ε => by rw [occNum_def, occNumSingle_def, div_eq_mul_inv]

end QuonOperators

end Papers.arxiv_2209_05884
