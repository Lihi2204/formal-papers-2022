module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04827.Algorithm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Asymptotic Convergence, Subsequential Stationarity, and Finite Termination

Establishes the asymptotic convergence theory of De Marchi's adaptive nonmonotone proximal gradient
(`NMPG`) algorithm (`arXiv:2211.04827`) on any complete real inner product space `X` under the
blanket assumptions `(A1)-(A3)`:

1. **Asymptotic descent properties**: monotone convergence of `{Φ_k}` from above and convergence of
   `{φ(x^k)}` to the same finite limit `φ_⋆ ≥ inf φ`, square-summability of scaled step
   displacements `∑ (1 / γ_k) ‖x^k - x^{k-1}‖² < ∞`, and vanishing step lengths
   `‖x^k - x^{k-1}‖ → 0`.
2. **Vanishing fixed-point residual and stepsize lower bound**: along any convergent subsequence
   `x^{K j} → x^⋆`, the proximal displacement ratio satisfies
   `(1 / γ_{K j}) ‖x^{K j} - x^{K j - 1}‖ → 0`; if `∇f` is locally Lipschitz around `x^⋆`, then
   `{γ_{K j}}` is uniformly bounded away from `0`.
3. **Subsequential M-stationarity and finite termination**: if either `g` is continuous relative to
   `effDom g` or `∇f` is locally Lipschitz, then every cluster point `x^⋆` of `{x^k}` is
   M-stationary for `f + g` and satisfies `φ(x^⋆) = φ_⋆`; moreover, under existence of a cluster
   point, the stopping criterion is met in finitely many iterations for every `ε > 0`.

## Main declarations

* `Papers.arxiv_2211_04827.NMPGTrace.φLim`:
  asymptotic merit limit `⨅ k, trace.Φ k`.
* `Papers.arxiv_2211_04827.NMPGTrace.Φ_tendsto_and_ge`,
  `Papers.arxiv_2211_04827.NMPGTrace.tendsto_compositeObj_and_Φ`,
  `Papers.arxiv_2211_04827.NMPGTrace.sum_div_gamma_norm_sq_le`,
  `Papers.arxiv_2211_04827.NMPGTrace.summable_div_gamma_norm_sq`,
  `Papers.arxiv_2211_04827.NMPGTrace.tendsto_norm_succ_sub_zero`,
  `Papers.arxiv_2211_04827.NMPGTrace.asymptotic_properties`:
  convergence of `φ(x^k)` and `Φ_k`, summability, and vanishing steps.
* `Papers.arxiv_2211_04827.NMPGTrace.tendsto_inv_gamma_norm_sub_of_subseq`,
  `Papers.arxiv_2211_04827.NMPGTrace.tendsto_inv_gamma_norm_sub_of_mapClusterPt`,
  `Papers.arxiv_2211_04827.NMPGTrace.exists_pos_le_gamma_of_subseq`:
  vanishing proximal residual ratio and stepsize lower bound under local Lipschitzness of `∇f`.
* Within `Papers.arxiv_2211_04827.NMPGTrace`:
  `NMPGTrace.isMStationary_and_compositeObj_eq_of_subseq_gContinuous`,
  `NMPGTrace.isMStationary_and_compositeObj_eq_of_subseq_locallyLipschitz`,
  `NMPGTrace.subseqStationarity`, `NMPGTrace.finiteTermination_of_clusterPt`:
  subsequential M-stationarity, objective limit identification, and finite termination.

## Source correspondence

Read against `TeX/Text/NmConvergence.tex` and
`TeX/Text/AdditionalMaterial.tex`:

* Lemma `thm:asymp` (`thm:asymp:cost`, `thm:asymp:summable`, `thm:asymp:diff_x`,
  `eq:NMPG:asymp:summable`): `Φ_tendsto_and_ge`, `tendsto_compositeObj_and_Φ`,
  `sum_div_gamma_norm_sq_le`, `summable_div_gamma_norm_sq`, `tendsto_norm_succ_sub_zero`,
  `tendsto_norm_sub_prev_zero`, `asymptotic_properties`.
* Lemma `thm:asymp:fpr`: `tendsto_inv_gamma_norm_sub_of_subseq`,
  `tendsto_inv_gamma_norm_sub_of_mapClusterPt`.
* Corollary `cor:gammaLocalLipschitz`: `exists_pos_le_gamma_of_subseq`.
* Theorem `thm:NMPG:subseqStationarity` (`ass:subseqStationarity:gContinuous`,
  `ass:subseqStationarity:fLocallyLipschitz`):
  `isMStationary_and_compositeObj_eq_of_subseq_gContinuous`,
  `isMStationary_and_compositeObj_eq_of_subseq_locallyLipschitz`, `subseqStationarity`.
* Theorem `thm:finiteTermination`: `finiteTermination_of_clusterPt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_04827

namespace NMPGTrace

section AsymptoticProperties

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

/-- Limiting merit value `φ_⋆ := ⨅ k, trace.Φ k` along an infinite `NMPG` trace. -/
def φLim (trace : NMPGTrace params f g x0) : ℝ := ⨅ k : ℕ, trace.Φ k

/-- Definitional unfolding of `NMPGTrace.φLim`. -/
theorem φLim_def (trace : NMPGTrace params f g x0) :
    trace.φLim = ⨅ k : ℕ, trace.Φ k := rfl

/-- The range of the merit sequence `trace.Φ` is bounded below by `inf φ`. -/
theorem bddBelow_range_Φ (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    BddBelow (Set.range trace.Φ) :=
  ⟨(⨅ x : X, TauCeti.erealCompositeObj f g x).toReal, by
    rintro _ ⟨k, rfl⟩
    exact trace.iInf_toReal_le_Φ hg_prop hφ_inf k⟩

/-- The limiting merit value `trace.φLim` is bounded below by `inf φ`. -/
theorem iInf_toReal_le_φLim (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    (⨅ x : X, TauCeti.erealCompositeObj f g x).toReal ≤ trace.φLim :=
  le_ciInf (trace.iInf_toReal_le_Φ hg_prop hφ_inf)

/-- The monitoring sequence `trace.Φ` dominates `trace.φLim` at every step. -/
theorem φLim_le_Φ (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) (k : ℕ) :
    trace.φLim ≤ trace.Φ k :=
  ciInf_le (trace.bddBelow_range_Φ hg_prop hφ_inf) k

/-- Monotone convergence of `trace.Φ` from above to `trace.φLim`. -/
theorem tendsto_Φ_φLim (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Tendsto trace.Φ atTop (𝓝 trace.φLim) :=
  tendsto_atTop_ciInf trace.Φ_antitone (trace.bddBelow_range_Φ hg_prop hφ_inf)

/-- Any limit of `trace.Φ` equals `trace.φLim`. -/
theorem eq_φLim_of_tendsto_Φ (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {φStar : ℝ} (hlim : Tendsto trace.Φ atTop (𝓝 φStar)) :
    φStar = trace.φLim :=
  tendsto_nhds_unique hlim (trace.tendsto_Φ_φLim hg_prop hφ_inf)

/-- Convergence of the decreasing monitoring sequence `{Φ_k}` to a finite value `φStar ≥ inf φ`
from above. -/
theorem Φ_tendsto_and_ge (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    ∃ φStar : ℝ, (⨅ x : X, TauCeti.erealCompositeObj f g x).toReal ≤ φStar ∧
      Tendsto trace.Φ atTop (𝓝 φStar) ∧ ∀ k : ℕ, φStar ≤ trace.Φ k :=
  ⟨trace.φLim, trace.iInf_toReal_le_φLim hg_prop hφ_inf,
    trace.tendsto_Φ_φLim hg_prop hφ_inf, trace.φLim_le_Φ hg_prop hφ_inf⟩

/-- Convergence of the composite objective `{φ(x^k)}` to `trace.φLim`. -/
theorem tendsto_compositeObj_φLim (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop (𝓝 trace.φLim) := by
  have hΦ_lim := trace.tendsto_Φ_φLim hg_prop hφ_inf
  have hΦ_succ : Tendsto (fun k ↦ trace.Φ (k + 1)) atTop (𝓝 trace.φLim) :=
    (tendsto_add_atTop_iff_nat 1).2 hΦ_lim
  have hdiff : Tendsto (fun k ↦ trace.Φ (k + 1) - trace.Φ k) atTop (𝓝 0) := by
    simpa only [sub_self] using hΦ_succ.sub hΦ_lim
  have hdiv : Tendsto (fun k ↦ (trace.Φ (k + 1) - trace.Φ k) / trace.p (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (hdiff.norm.div_const params.pMin |>.congr (fun _ ↦ rfl)
      |>.trans_eq (by simp))
    have hp_pos : 0 < trace.p (k + 1) := params.pMin_pos.trans_le (trace.p_bounds (k + 1)).1
    rw [norm_div, Real.norm_of_nonneg hp_pos.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) params.pMin_pos (trace.p_bounds (k + 1)).1
  have hsucc : Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x (k + 1))) atTop
      (𝓝 trace.φLim) := by
    have hsum : Tendsto (fun k ↦ (trace.Φ (k + 1) - trace.Φ k) / trace.p (k + 1) + trace.Φ k)
        atTop (𝓝 (0 + trace.φLim)) := hdiv.add hΦ_lim
    rw [zero_add] at hsum
    refine hsum.congr fun k ↦ ?_
    have hp_pos : 0 < trace.p (k + 1) := params.pMin_pos.trans_le (trace.p_bounds (k + 1)).1
    have hΦ_eq := trace.Φ_succ_eq k
    field_simp [hp_pos.ne']
    linarith
  exact (tendsto_add_atTop_iff_nat 1).1 hsucc

/-- Convergence of both `{φ(x^k)}` and `{Φ_k}` to a common finite limit `φStar ≥ inf φ`. -/
theorem tendsto_compositeObj_and_Φ (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    ∃ φStar : ℝ, (⨅ x : X, TauCeti.erealCompositeObj f g x).toReal ≤ φStar ∧
      Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop (𝓝 φStar) ∧
      Tendsto trace.Φ atTop (𝓝 φStar) ∧ ∀ k : ℕ, φStar ≤ trace.Φ k :=
  ⟨trace.φLim, trace.iInf_toReal_le_φLim hg_prop hφ_inf,
    trace.tendsto_compositeObj_φLim hg_prop hφ_inf,
    trace.tendsto_Φ_φLim hg_prop hφ_inf, trace.φLim_le_Φ hg_prop hφ_inf⟩

/-- Finite-horizon bound on scaled squared step norms relative to any lower bound `φStar` of `Φ`:
`∑_{j=0}^{k-1} (1 / γ_{j+1}) ‖x^{j+1} - x^j‖² ≤ 2 (Φ_0 - φStar) / (p_min (1 - α_max))`. -/
theorem sum_div_gamma_norm_sq_le (trace : NMPGTrace params f g x0)
    {φStar : ℝ} (hφStar : ∀ k : ℕ, φStar ≤ trace.Φ k) (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2 ≤
      2 * (trace.Φ 0 - φStar) / (params.pMin * (1 - params.αMax)) := by
  have h1α : 0 < 1 - params.αMax := params.one_sub_αMax_pos
  have hc_pos : 0 < params.pMin * (1 - params.αMax) / 2 := by
    have := params.pMin_pos
    positivity
  have hterm : ∀ j : ℕ,
      (params.pMin * (1 - params.αMax) / 2) *
        ((1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2) ≤
        trace.Φ j - trace.Φ (j + 1) := fun j ↦ by
    have hγ_pos : 0 < trace.γ (j + 1) := trace.γ_pos (j + 1)
    have hsd := (trace.sufficient_decrease (Nat.succ_pos j)).2
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsd
    have hδ := nmpgDelta_ge_of_le (trace.α_bounds (j + 1)).2 hγ_pos (trace.x j) (trace.x (j + 1))
    rw [← trace.δ_succ j] at hδ
    have hδ_nonneg : 0 ≤ (1 - params.αMax) / (2 * trace.γ (j + 1)) *
        ‖trace.x (j + 1) - trace.x j‖ ^ 2 := by positivity
    have hp_mul : params.pMin * ((1 - params.αMax) / (2 * trace.γ (j + 1)) *
        ‖trace.x (j + 1) - trace.x j‖ ^ 2) ≤ trace.p (j + 1) * trace.δ (j + 1) :=
      mul_le_mul (trace.p_bounds (j + 1)).1 hδ hδ_nonneg
        (params.pMin_pos.le.trans (trace.p_bounds (j + 1)).1)
    have heq : (params.pMin * (1 - params.αMax) / 2) *
        ((1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2) =
        params.pMin * ((1 - params.αMax) / (2 * trace.γ (j + 1)) *
          ‖trace.x (j + 1) - trace.x j‖ ^ 2) := by ring
    linarith
  have hsum_le :
      (params.pMin * (1 - params.αMax) / 2) *
        ∑ j ∈ Finset.range k, (1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2 ≤
        trace.Φ 0 - trace.Φ k := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range k, (params.pMin * (1 - params.αMax) / 2) *
            ((1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2)
        ≤ ∑ j ∈ Finset.range k, (trace.Φ j - trace.Φ (j + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = trace.Φ 0 - trace.Φ k := Finset.sum_range_sub' trace.Φ k
  have hle_diff : trace.Φ 0 - trace.Φ k ≤ trace.Φ 0 - φStar :=
    sub_le_sub_left (hφStar k) (trace.Φ 0)
  have hdiv :
      ∑ j ∈ Finset.range k, (1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2 ≤
        (trace.Φ 0 - φStar) / (params.pMin * (1 - params.αMax) / 2) :=
    (le_div_iff₀' hc_pos).2 (hsum_le.trans hle_diff)
  refine hdiv.trans_eq ?_
  field_simp [params.pMin_pos.ne', h1α.ne']

/-- Summability of scaled squared step displacements
`∑_{j ∈ ℕ} (1 / γ_{j+1}) ‖x^{j+1} - x^j‖² < ∞`. -/
theorem summable_div_gamma_norm_sq (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Summable (fun j : ℕ ↦ (1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2) :=
  summable_of_sum_range_le
    (fun j ↦ mul_nonneg (one_div_nonneg.2 (trace.γ_pos (j + 1)).le) (sq_nonneg _))
    (trace.sum_div_gamma_norm_sq_le (trace.φLim_le_Φ hg_prop hφ_inf))

/-- Indexed form of summability: `∑_{k ∈ ℕ} (1 / γ_k) ‖x^k - x^{k-1}‖² < ∞`. -/
theorem summable_div_gamma_norm_sub_prev (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Summable (fun k : ℕ ↦ (1 / trace.γ k) * ‖trace.x k - trace.x (k - 1)‖ ^ 2) :=
  (summable_nat_add_iff 1).1 (by
    simpa only [Nat.add_sub_cancel] using trace.summable_div_gamma_norm_sq hg_prop hφ_inf)

/-- Vanishing step length `‖x^{k+1} - x^k‖ → 0`. -/
theorem tendsto_norm_succ_sub_zero (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Tendsto (fun k ↦ ‖trace.x (k + 1) - trace.x k‖) atTop (𝓝 0) := by
  have hsum_lim :
      Tendsto (fun k : ℕ ↦ (1 / trace.γ (k + 1)) * ‖trace.x (k + 1) - trace.x k‖ ^ 2)
        atTop (𝓝 0) :=
    (trace.summable_div_gamma_norm_sq hg_prop hφ_inf).tendsto_atTop_zero
  have hsq_lim : Tendsto (fun k : ℕ ↦ ‖trace.x (k + 1) - trace.x k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hsum_lim.const_mul params.γMax)
    have hγ_pos : 0 < trace.γ (k + 1) := trace.γ_pos (k + 1)
    have hγ_le : trace.γ (k + 1) ≤ params.γMax := trace.γ_le_γMax (k + 1)
    have h1 : 1 ≤ params.γMax * (1 / trace.γ (k + 1)) := by
      rw [mul_one_div, le_div_iff₀ hγ_pos, one_mul]
      exact hγ_le
    calc ‖trace.x (k + 1) - trace.x k‖ ^ 2
        = 1 * ‖trace.x (k + 1) - trace.x k‖ ^ 2 := (one_mul _).symm
      _ ≤ (params.γMax * (1 / trace.γ (k + 1))) * ‖trace.x (k + 1) - trace.x k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = params.γMax * ((1 / trace.γ (k + 1)) * ‖trace.x (k + 1) - trace.x k‖ ^ 2) := by ring
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

/-- Vanishing step length indexed by predecessor: `‖x^k - x^{k-1}‖ → 0`. -/
theorem tendsto_norm_sub_prev_zero (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Tendsto (fun k : ℕ ↦ ‖trace.x k - trace.x (k - 1)‖) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).1 (by
    simpa only [Nat.add_sub_cancel] using trace.tendsto_norm_succ_sub_zero hg_prop hφ_inf)

/-- Along any divergent index sequence `K : ℕ → ℕ` with `x^{K j} → xStar`, the predecessor
subsequence also converges: `x^{K j - 1} → xStar`. -/
theorem tendsto_prev_of_subseq (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar)) :
    Tendsto (fun j ↦ trace.x (K j - 1)) atTop (𝓝 xStar) := by
  have hdiff_zero : Tendsto (fun j ↦ trace.x (K j) - trace.x (K j - 1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      ((trace.tendsto_norm_sub_prev_zero hg_prop hφ_inf).comp hK)
  have hsub := hxK.sub hdiff_zero
  rw [sub_zero] at hsub
  exact hsub.congr fun j ↦ by abel

/-- Combined asymptotic convergence properties of an infinite `NMPG` trace: convergence of
`{φ(x^k)}` and `{Φ_k}` to a common finite limit `φStar ≥ inf φ`, summability of
`{(1 / γ_{j+1}) ‖x^{j+1} - x^j‖²}`, and `‖x^{k+1} - x^k‖ → 0`. -/
theorem asymptotic_properties (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    ∃ φStar : ℝ, (⨅ x : X, TauCeti.erealCompositeObj f g x).toReal ≤ φStar ∧
      Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop (𝓝 φStar) ∧
      Tendsto trace.Φ atTop (𝓝 φStar) ∧ (∀ k : ℕ, φStar ≤ trace.Φ k) ∧
      Summable (fun j : ℕ ↦ (1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖trace.x (k + 1) - trace.x k‖) atTop (𝓝 0) :=
  ⟨trace.φLim, trace.iInf_toReal_le_φLim hg_prop hφ_inf,
    trace.tendsto_compositeObj_φLim hg_prop hφ_inf,
    trace.tendsto_Φ_φLim hg_prop hφ_inf,
    trace.φLim_le_Φ hg_prop hφ_inf,
    trace.summable_div_gamma_norm_sq hg_prop hφ_inf,
    trace.tendsto_norm_succ_sub_zero hg_prop hφ_inf⟩

end AsymptoticProperties

section VanishingResidualAndStepsize

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

private lemma exists_hasDerivAt_eq_slope_line {f : X → ℝ} (hf : ContDiff ℝ 1 f) (a b : X) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ⟪gradient f (a + t • (b - a)), b - a⟫ = f b - f a := by
  let seg : ℝ → X := fun t ↦ a + t • (b - a)
  have hderiv : ∀ t : ℝ, HasDerivAt (f ∘ seg) (⟪gradient f (seg t), b - a⟫) t := fun t ↦ by
    have hf_diff : DifferentiableAt ℝ f (seg t) := (hf.differentiable one_ne_zero) (seg t)
    have hseg : HasDerivAt seg (b - a) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (b - a)).const_add a
    have hcomp := hf_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hseg
    simpa only [InnerProductSpace.toDual_apply_apply] using hcomp
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (f ∘ seg)
    (fun t ↦ ⟪gradient f (seg t), b - a⟫) zero_lt_one
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  refine ⟨t, ht, ?_⟩
  simpa only [Function.comp_apply, seg, one_smul, zero_smul, add_zero, sub_zero, div_one,
    add_sub_cancel] using hslope

private lemma predecessor_vanishing_gamma_bounds (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    {m : ℕ → ℕ} {xStar : X}
    (hxm : Tendsto (fun j ↦ trace.x (m j)) atTop (𝓝 xStar))
    (hγm : Tendsto (fun j ↦ trace.γ (m j + 1)) atTop (𝓝 0)) :
    ∃ ξ : ℕ → X, Tendsto ξ atTop (𝓝 xStar) ∧
      ∀ᶠ j in atTop,
        0 < (trace.step (m j)).backtrackCount ∧
        0 < (trace.step (m j)).γHat ∧
        (trace.step (m j)).xHat ≠ trace.x (m j) ∧
        ‖trace.x (m j + 1) - trace.x (m j)‖ ≤ ‖(trace.step (m j)).xHat - trace.x (m j)‖ ∧
        ‖ξ j - trace.x (m j)‖ ≤ ‖(trace.step (m j)).xHat - trace.x (m j)‖ ∧
        (params.αMin / (2 * (trace.step (m j)).γHat)) *
            ‖(trace.step (m j)).xHat - trace.x (m j)‖ ≤
          ‖gradient f (trace.x (m j)) - gradient f (ξ j)‖ := by
  let s := fun j ↦ trace.step (m j)
  let xPrev := fun j ↦ trace.x (m j)
  let xCurr := fun j ↦ trace.x (m j + 1)
  let γHat := fun j ↦ (s j).γHat
  let xHat := fun j ↦ (s j).xHat
  let αHat := fun j ↦ (s j).αHat
  have hbt : ∀ᶠ j in atTop, 0 < (s j).backtrackCount := by
    filter_upwards [hγm.eventually (Iio_mem_nhds params.γMin_pos)] with j hj
    exact (s j).backtrackCount_pos_of_γ_lt hj
  have hγHat_pos : ∀ᶠ j in atTop, 0 < γHat j :=
    hbt.mono fun j hj ↦ ((s j).predecessor_spec hj).1
  have hγHat_tend : Tendsto γHat atTop (𝓝 0) := by
    refine squeeze_zero' (hγHat_pos.mono fun _ h ↦ h.le) ?_
      (by simpa only [zero_div] using hγm.div_const params.βMin)
    filter_upwards [hbt] with j hj
    exact ((s j).predecessor_spec hj).2.2.2.1
  obtain ⟨γb, hγb_pos, b, hb_min⟩ := isHighOrderProxBounded_two_iff_exists_bddBelow.1 hg_prox
  have hxHat_diff_sq : ∀ᶠ j in atTop,
      (1 / (2 * γHat j) - 1 / γb) * ‖xHat j - xPrev j‖ ^ 2 ≤
        (trace.Φ 0 - f (xPrev j) - b + ‖xPrev j‖ ^ 2 / γb) +
          ‖gradient f (xPrev j)‖ * ‖xHat j - xPrev j‖ := by
    filter_upwards [hbt] with j hj
    obtain ⟨hγHat_j, _, _, _, _, _, _, _, hxHat_mem, _⟩ := (s j).predecessor_spec hj
    obtain ⟨hxPrev_dom, hxPrev_bot⟩ := trace.x_mem_effDom hg_prop (m j)
    have hxHat_bot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hxHat_mem
    have hxHat_top := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hxHat_mem
    have hprox_le := proxOp2_toReal_le_self hγHat_j hxHat_mem hxPrev_bot hxPrev_dom
    have hsub := (trace.mem_sublevel_and_effDom hg_prop (m j)).2.2.1
    rw [← trace.Φ_zero, TauCeti.compositeObj_def] at hsub
    have hmin_hat := hb_min (xHat j)
    rw [← EReal.coe_toReal hxHat_top hxHat_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_hat
    have hnorm_hat : ‖xHat j‖ ^ 2 ≤ 2 * ‖xHat j - xPrev j‖ ^ 2 + 2 * ‖xPrev j‖ ^ 2 := by
      have htri : ‖xHat j‖ ≤ ‖xHat j - xPrev j‖ + ‖xPrev j‖ := by
        simpa only [sub_add_cancel] using norm_add_le (xHat j - xPrev j) (xPrev j)
      have hsq : ‖xHat j‖ ^ 2 ≤ (‖xHat j - xPrev j‖ + ‖xPrev j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖xHat j - xPrev j‖ - ‖xPrev j‖)]
    have hhat_div : ‖xHat j‖ ^ 2 / (2 * γb) ≤
        ‖xHat j - xPrev j‖ ^ 2 / γb + ‖xPrev j‖ ^ 2 / γb := by
      have hdiv := div_le_div_of_nonneg_right hnorm_hat (by positivity : (0 : ℝ) ≤ 2 * γb)
      refine hdiv.trans_eq ?_
      ring
    have hcs : -⟪gradient f (xPrev j), xHat j - xPrev j⟫ ≤
        ‖gradient f (xPrev j)‖ * ‖xHat j - xPrev j‖ := by
      have h := abs_real_inner_le_norm (gradient f (xPrev j)) (xHat j - xPrev j)
      linarith [(neg_le_abs _).trans h]
    have hlhs : (1 / (2 * γHat j) - 1 / γb) * ‖xHat j - xPrev j‖ ^ 2 =
        ‖xHat j - xPrev j‖ ^ 2 / (2 * γHat j) - ‖xHat j - xPrev j‖ ^ 2 / γb := by ring
    linarith
  let C₀ : ℝ := |trace.Φ 0 - f xStar - b + ‖xStar‖ ^ 2 / γb| + 1
  let G₀ : ℝ := ‖gradient f xStar‖ + 1
  let K₀ : ℝ := C₀ + G₀ + 1
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hG₀_nonneg : 0 ≤ G₀ := by positivity
  have hK₀_pos : 0 < K₀ := by positivity
  have hC_lim : Tendsto (fun j ↦ trace.Φ 0 - f (xPrev j) - b + ‖xPrev j‖ ^ 2 / γb)
      atTop (𝓝 (trace.Φ 0 - f xStar - b + ‖xStar‖ ^ 2 / γb)) :=
    (((tendsto_const_nhds.sub (hf.continuous.tendsto xStar |>.comp hxm)).sub tendsto_const_nhds).add
      (((continuous_norm.pow 2 |>.div_const γb).tendsto xStar).comp hxm))
  have hG_lim : Tendsto (fun j ↦ ‖gradient f (xPrev j)‖) atTop (𝓝 ‖gradient f xStar‖) :=
    ((hf.continuous_gradient one_ne_zero).norm.tendsto xStar).comp hxm
  have hxHat_sq_zero : Tendsto (fun j ↦ ‖xHat j - xPrev j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa only [mul_zero] using hγHat_tend.const_mul (4 * K₀))
    filter_upwards [hxHat_diff_sq, hγHat_pos,
      hC_lim.eventually (Iio_mem_nhds (show trace.Φ 0 - f xStar - b + ‖xStar‖ ^ 2 / γb < C₀ by
        dsimp only [C₀]; linarith [le_abs_self (trace.Φ 0 - f xStar - b + ‖xStar‖ ^ 2 / γb)])),
      hG_lim.eventually (Iio_mem_nhds (show ‖gradient f xStar‖ < G₀ by dsimp only [G₀]; linarith)),
      hγHat_tend.eventually (Iic_mem_nhds (show (0 : ℝ) < γb / 4 by positivity)),
      hγHat_tend.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (4 * K₀) by positivity))]
      with j hquad hγj hC_j hG_j hγ_quarter hγ_K
    have hcoeff : 1 / (4 * γHat j) ≤ 1 / (2 * γHat j) - 1 / γb := by
      have hsub_eq : 1 / (2 * γHat j) - 1 / (4 * γHat j) = 1 / (4 * γHat j) := by
        field_simp [hγj.ne']; ring
      have hdiv : 1 / γb ≤ 1 / (4 * γHat j) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hA : 1 / (4 * γHat j) * ‖xHat j - xPrev j‖ ^ 2 ≤ C₀ + G₀ * ‖xHat j - xPrev j‖ := by
      have h1 : 1 / (4 * γHat j) * ‖xHat j - xPrev j‖ ^ 2 ≤
          (1 / (2 * γHat j) - 1 / γb) * ‖xHat j - xPrev j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      have h2 : (trace.Φ 0 - f (xPrev j) - b + ‖xPrev j‖ ^ 2 / γb) +
          ‖gradient f (xPrev j)‖ * ‖xHat j - xPrev j‖ ≤ C₀ + G₀ * ‖xHat j - xPrev j‖ := by
        gcongr
      exact h1.trans (hquad.trans h2)
    have hd_lt : ‖xHat j - xPrev j‖ < 1 := by
      by_contra hd_ge
      push Not at hd_ge
      have hd_pos : 0 < ‖xHat j - xPrev j‖ := lt_of_lt_of_le zero_lt_one hd_ge
      have hlin : C₀ + G₀ * ‖xHat j - xPrev j‖ ≤ K₀ * ‖xHat j - xPrev j‖ := by
        have hC_mul : C₀ ≤ C₀ * ‖xHat j - xPrev j‖ :=
          le_mul_of_one_le_right hC₀_nonneg hd_ge
        dsimp only [K₀]
        nlinarith
      have hmul : 1 / (4 * γHat j) * ‖xHat j - xPrev j‖ ≤ K₀ := by
        nlinarith [hA.trans hlin]
      have hlt_one : 4 * K₀ * γHat j < 1 := by
        rw [lt_div_iff₀ (by positivity)] at hγ_K
        linarith
      have hle_prod : ‖xHat j - xPrev j‖ ≤ 4 * K₀ * γHat j := by
        have h4 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 4 * γHat j)
        have heq1 : 1 / (4 * γHat j) * ‖xHat j - xPrev j‖ * (4 * γHat j) =
            ‖xHat j - xPrev j‖ := by
          field_simp [hγj.ne']
        nlinarith
      linarith
    have hbound : 1 / (4 * γHat j) * ‖xHat j - xPrev j‖ ^ 2 ≤ K₀ := by
      have h2 : C₀ + G₀ * ‖xHat j - xPrev j‖ ≤ K₀ := by
        dsimp only [K₀]
        nlinarith [norm_nonneg (xHat j - xPrev j)]
      exact hA.trans h2
    have h4 := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ 4 * γHat j)
    have heq2 : 1 / (4 * γHat j) * ‖xHat j - xPrev j‖ ^ 2 * (4 * γHat j) =
        ‖xHat j - xPrev j‖ ^ 2 := by
      field_simp [hγj.ne']
    linarith
  have hxHat_norm_zero : Tendsto (fun j ↦ ‖xHat j - xPrev j‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hxHat_sq_zero
  have hmvt : ∀ j : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ⟪gradient f (xPrev j + t • (xHat j - xPrev j)), xHat j - xPrev j⟫ =
        f (xHat j) - f (xPrev j) :=
    fun j ↦ exists_hasDerivAt_eq_slope_line hf (xPrev j) (xHat j)
  choose t ht_mem ht_eq using hmvt
  let ξ := fun j ↦ xPrev j + t j • (xHat j - xPrev j)
  have hξ_bound : ∀ j, ‖ξ j - xPrev j‖ ≤ ‖xHat j - xPrev j‖ := fun j ↦ by
    have ht0 : 0 ≤ t j := (ht_mem j).1.le
    have ht1 : t j ≤ 1 := (ht_mem j).2.le
    rw [show ξ j - xPrev j = t j • (xHat j - xPrev j) by dsimp [ξ]; abel,
      norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have hξ_lim : Tendsto ξ atTop (𝓝 xStar) := by
    have hdiff : Tendsto (fun j ↦ ξ j - xPrev j) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hξ_bound hxHat_norm_zero)
    have hsum := hxm.add hdiff
    rw [add_zero] at hsum
    exact hsum.congr fun j ↦ by dsimp only [xPrev]; abel
  refine ⟨ξ, hξ_lim, ?_⟩
  filter_upwards [hbt] with j hj
  obtain ⟨hγHat_j, hγ_eq, _, _, hαMin_le, _, _, hβMax_le, hxHat_mem, hls_rej⟩ :=
    (s j).predecessor_spec hj
  have hxHat_ne : xHat j ≠ xPrev j := by
    intro heq
    have hdelta0 : nmpgDelta (αHat j) (γHat j) (xPrev j) (xHat j) = 0 := by
      simp [nmpgDelta_def, heq]
    dsimp only [αHat, γHat, xHat, xPrev] at hdelta0
    rw [hdelta0, sub_zero] at hls_rej
    have hheq : (s j).xHat = trace.x (m j) := heq
    rw [hheq] at hls_rej
    exact hls_rej.not_ge (trace.compositeObj_le_Φ (m j))
  have hxCurr_mem : xCurr j ∈ VariationalAnalysis.highOrderProxOp g 2 (s j).γ
      (xPrev j - (s j).γ • gradient f (xPrev j)) :=
    trace.x_succ_mem_proxOp (m j)
  have hxCurr_le : ‖xCurr j - xPrev j‖ ≤ ‖xHat j - xPrev j‖ := by
    have hxCurr_bot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hxCurr_mem
    have hxCurr_top := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hxCurr_mem
    have hxHat_bot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hxHat_mem
    have hxHat_top := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hxHat_mem
    have h1 := proxOp2_toReal_ineq_of_mem (s j).γ_pos hxCurr_mem hxHat_bot hxHat_top
    have h2 := proxOp2_toReal_ineq_of_mem hγHat_j hxHat_mem hxCurr_bot hxCurr_top
    have hγ_lt_γHat : (s j).γ < γHat j := by
      calc (s j).γ = (s j).βHat * γHat j := hγ_eq
        _ ≤ params.βMax * γHat j := mul_le_mul_of_nonneg_right hβMax_le hγHat_j.le
        _ < 1 * γHat j := mul_lt_mul_of_pos_right params.βMax_lt_one hγHat_j
        _ = γHat j := one_mul _
    have hcoef_pos : 0 < 1 / (2 * (s j).γ) - 1 / (2 * γHat j) := by
      have hdiv : 1 / (2 * γHat j) < 1 / (2 * (s j).γ) :=
        one_div_lt_one_div_of_lt (mul_pos two_pos (s j).γ_pos)
          (mul_lt_mul_of_pos_left hγ_lt_γHat two_pos)
      linarith
    have hsq_mul : (1 / (2 * (s j).γ) - 1 / (2 * γHat j)) * ‖xCurr j - xPrev j‖ ^ 2 ≤
        (1 / (2 * (s j).γ) - 1 / (2 * γHat j)) * ‖xHat j - xPrev j‖ ^ 2 := by
      have heqL : (1 / (2 * (s j).γ) - 1 / (2 * γHat j)) * ‖xCurr j - xPrev j‖ ^ 2 =
          ‖xCurr j - xPrev j‖ ^ 2 / (2 * (s j).γ) - ‖xCurr j - xPrev j‖ ^ 2 / (2 * γHat j) := by
        ring
      have heqR : (1 / (2 * (s j).γ) - 1 / (2 * γHat j)) * ‖xHat j - xPrev j‖ ^ 2 =
          ‖xHat j - xPrev j‖ ^ 2 / (2 * (s j).γ) - ‖xHat j - xPrev j‖ ^ 2 / (2 * γHat j) := by
        ring
      linarith
    have hsq : ‖xCurr j - xPrev j‖ ^ 2 ≤ ‖xHat j - xPrev j‖ ^ 2 :=
      le_of_mul_le_mul_left hsq_mul hcoef_pos
    have habs := sq_le_sq.1 hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hgrad_bound : (params.αMin / (2 * γHat j)) * ‖xHat j - xPrev j‖ ≤
      ‖gradient f (xPrev j) - gradient f (ξ j)‖ := by
    obtain ⟨hxPrev_dom, hxPrev_bot⟩ := trace.x_mem_effDom hg_prop (m j)
    have hprox_le := proxOp2_toReal_le_self hγHat_j hxHat_mem hxPrev_bot hxPrev_dom
    have hcomp_le := trace.compositeObj_le_Φ (m j)
    have hα_delta :
        nmpgDelta (αHat j) (γHat j) (xPrev j) (xHat j) ≤
          ((1 - params.αMin) / (2 * γHat j)) * ‖xHat j - xPrev j‖ ^ 2 :=
      nmpgDelta_le_of_ge hαMin_le hγHat_j (xPrev j) (xHat j)
    have hmvt_j : f (xHat j) - f (xPrev j) = ⟪gradient f (ξ j), xHat j - xPrev j⟫ :=
      (ht_eq j).symm
    have hinner_diff : ⟪gradient f (xPrev j) - gradient f (ξ j), xHat j - xPrev j⟫ =
        ⟪gradient f (xPrev j), xHat j - xPrev j⟫ - ⟪gradient f (ξ j), xHat j - xPrev j⟫ :=
      inner_sub_left _ _ _
    have hcomb : (params.αMin / (2 * γHat j)) * ‖xHat j - xPrev j‖ ^ 2 ≤
        ⟪gradient f (ξ j) - gradient f (xPrev j), xHat j - xPrev j⟫ := by
      have hneg : ⟪gradient f (ξ j) - gradient f (xPrev j), xHat j - xPrev j⟫ =
          -⟪gradient f (xPrev j) - gradient f (ξ j), xHat j - xPrev j⟫ := by
        rw [← inner_neg_left, neg_sub]
      rw [TauCeti.compositeObj_def] at hls_rej
      rw [TauCeti.compositeObj_def] at hcomp_le
      have hdiff_eq : (params.αMin / (2 * γHat j)) * ‖xHat j - xPrev j‖ ^ 2 =
          ‖xHat j - xPrev j‖ ^ 2 / (2 * γHat j) -
            ((1 - params.αMin) / (2 * γHat j)) * ‖xHat j - xPrev j‖ ^ 2 := by
        ring
      linarith
    have hcs : ⟪gradient f (ξ j) - gradient f (xPrev j), xHat j - xPrev j⟫ ≤
        ‖gradient f (xPrev j) - gradient f (ξ j)‖ * ‖xHat j - xPrev j‖ := by
      rw [norm_sub_rev]
      exact real_inner_le_norm _ _
    have hd_pos : 0 < ‖xHat j - xPrev j‖ := norm_pos_iff.2 (sub_ne_zero.2 hxHat_ne)
    have hmul_le : (params.αMin / (2 * γHat j)) * ‖xHat j - xPrev j‖ * ‖xHat j - xPrev j‖ ≤
        ‖gradient f (xPrev j) - gradient f (ξ j)‖ * ‖xHat j - xPrev j‖ := by
      nlinarith [hcomb.trans hcs]
    exact le_of_mul_le_mul_right hmul_le hd_pos
  exact ⟨hj, hγHat_j, hxHat_ne, hxCurr_le, hξ_bound j, hgrad_bound⟩

/-- Vanishing proximal residual ratio along any convergent subsequence `x^{K j} → x^⋆`:
`(1 / γ_{K j}) ‖x^{K j} - x^{K j - 1}‖ → 0`. -/
theorem tendsto_inv_gamma_norm_sub_of_subseq (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {K : ℕ → ℕ} (hK : StrictMono K) {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar)) :
    Tendsto (fun j ↦ (1 / trace.γ (K j)) * ‖trace.x (K j) - trace.x (K j - 1)‖)
      atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ j in atTop, 1 ≤ K j ∧
      ε₀ ≤ (1 / trace.γ (K j)) * ‖trace.x (K j) - trace.x (K j - 1)‖ := by
    refine Filter.frequently_atTop.2 fun N ↦ ?_
    obtain ⟨j, hjN, hj_dist⟩ := hfreq (max N 1)
    have hj1 : 1 ≤ j := (le_max_right N 1).trans hjN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (one_div_nonneg.2 (trace.γ_pos _).le)
      (norm_nonneg _))] at hj_dist
    exact ⟨j, (le_max_left N 1).trans hjN, hj1.trans (hK.id_le j), hj_dist⟩
  obtain ⟨σ, hσ_mono, hσ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq'
  let m : ℕ → ℕ := fun n ↦ K (σ n) - 1
  have hm_succ : ∀ n, m n + 1 = K (σ n) := fun n ↦ Nat.sub_add_cancel (hσ_prop n).1
  have hdiff_lim : Tendsto (fun n ↦ ‖trace.x (m n + 1) - trace.x (m n)‖) atTop (𝓝 0) := by
    have hcomp := (trace.tendsto_norm_sub_prev_zero hg_prop hφ_inf).comp
      (hK.comp hσ_mono).tendsto_atTop
    exact hcomp.congr fun n ↦ by dsimp only [Function.comp_apply, m]; rw [hm_succ n]
  have hγm : Tendsto (fun n ↦ trace.γ (m n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (trace.γ_pos (m n + 1)).le) (fun n ↦ ?_)
      (by simpa only [zero_div] using hdiff_lim.div_const ε₀)
    have hpos := trace.γ_pos (m n + 1)
    have hge : ε₀ ≤ (1 / trace.γ (m n + 1)) * ‖trace.x (m n + 1) - trace.x (m n)‖ := by
      simpa only [m, hm_succ n, Nat.add_sub_cancel] using (hσ_prop n).2
    rw [one_div_mul_eq_div, le_div_iff₀ hpos] at hge
    exact (le_div_iff₀' hε₀).2 hge
  have hxm : Tendsto (fun n ↦ trace.x (m n)) atTop (𝓝 xStar) :=
    trace.tendsto_prev_of_subseq hg_prop hφ_inf (hK.comp hσ_mono).tendsto_atTop
      (hxK.comp hσ_mono.tendsto_atTop)
  obtain ⟨ξ, hξ_lim, hev⟩ := predecessor_vanishing_gamma_bounds trace hf hg_prop hg_prox hxm hγm
  have hgrad_zero : Tendsto (fun n ↦ ‖gradient f (trace.x (m n)) - gradient f (ξ n)‖)
      atTop (𝓝 0) := by
    have hcont := (hf.continuous_gradient one_ne_zero).tendsto xStar
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      ((hcont.comp hxm).sub (hcont.comp hξ_lim)).norm
  have hratio_zero : Tendsto
      (fun n ↦ (1 / trace.γ (m n + 1)) * ‖trace.x (m n + 1) - trace.x (m n)‖) atTop (𝓝 0) := by
    have hα_pos := params.αMin_pos
    have hβ_pos := params.βMin_pos
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (one_div_nonneg.2 (trace.γ_pos _).le) (norm_nonneg _))
      ?_ (by simpa only [mul_zero] using hgrad_zero.const_mul (2 / (params.αMin * params.βMin)))
    filter_upwards [hev] with n ⟨hbt, hγHat_pos, _, hxCurr_le, _, hgrad_bd⟩
    obtain ⟨_, hγ_eq, _, _, _, _, hβMin_le, _, _, _⟩ := (trace.step (m n)).predecessor_spec hbt
    have hγ_ge : params.βMin * (trace.step (m n)).γHat ≤ trace.γ (m n + 1) := by
      change params.βMin * (trace.step (m n)).γHat ≤ (trace.step (m n)).γ
      rw [hγ_eq]
      exact mul_le_mul_of_nonneg_right hβMin_le hγHat_pos.le
    have hinv_le : 1 / trace.γ (m n + 1) ≤ 1 / (params.βMin * (trace.step (m n)).γHat) :=
      one_div_le_one_div_of_le (mul_pos hβ_pos hγHat_pos) hγ_ge
    calc (1 / trace.γ (m n + 1)) * ‖trace.x (m n + 1) - trace.x (m n)‖
        ≤ (1 / (params.βMin * (trace.step (m n)).γHat)) *
            ‖(trace.step (m n)).xHat - trace.x (m n)‖ :=
          mul_le_mul hinv_le hxCurr_le (norm_nonneg _)
            (one_div_nonneg.2 (mul_pos hβ_pos hγHat_pos).le)
      _ = (2 / (params.αMin * params.βMin)) *
            ((params.αMin / (2 * (trace.step (m n)).γHat)) *
              ‖(trace.step (m n)).xHat - trace.x (m n)‖) := by
          field_simp [hα_pos.ne', hβ_pos.ne', hγHat_pos.ne']
      _ ≤ (2 / (params.αMin * params.βMin)) * ‖gradient f (trace.x (m n)) - gradient f (ξ n)‖ :=
          mul_le_mul_of_nonneg_left hgrad_bd (by positivity)
  obtain ⟨n, hn⟩ := (hratio_zero.eventually (Iio_mem_nhds hε₀)).exists
  have hge : ε₀ ≤ (1 / trace.γ (m n + 1)) * ‖trace.x (m n + 1) - trace.x (m n)‖ := by
    simpa only [m, hm_succ n, Nat.add_sub_cancel] using (hσ_prop n).2
  linarith

/-- Cluster-point form: every cluster point `xStar` of `trace.x` admits a subsequence `K` with
`x^{K j} → xStar` and `(1 / γ_{K j}) ‖x^{K j} - x^{K j - 1}‖ → 0`. -/
theorem tendsto_inv_gamma_norm_sub_of_mapClusterPt (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {xStar : X} (hxStar : MapClusterPt xStar atTop trace.x) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar) ∧
      Tendsto (fun j ↦ (1 / trace.γ (K j)) * ‖trace.x (K j) - trace.x (K j - 1)‖)
        atTop (𝓝 0) := by
  obtain ⟨K, hK, hxK⟩ := hxStar.tendsto_subseq
  exact ⟨K, hK, hxK,
    trace.tendsto_inv_gamma_norm_sub_of_subseq hf hg_prop hg_prox hφ_inf hK hxK⟩

/-- Under local Lipschitz continuity of `∇f` near a subsequential limit `xStar`, the stepsizes
`{γ_{K j}}` remain uniformly bounded away from zero. -/
theorem exists_pos_le_gamma_of_subseq (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {K : ℕ → ℕ} (hK : StrictMono K) {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar))
    (hgrad_lip : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 xStar, LipschitzOnWith L (gradient f) U) :
    ∃ γStar > (0 : ℝ), ∀ j : ℕ, γStar ≤ trace.γ (K j) := by
  have hev_pos : ∃ γStar > (0 : ℝ), ∀ᶠ j in atTop, γStar ≤ trace.γ (K j) := by
    by_contra hnot
    push Not at hnot
    have hex_sub : ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ n : ℕ, 1 ≤ K (σ n) ∧ trace.γ (K (σ n)) < 1 / ((n : ℝ) + 1) := by
      have h0 : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ K k ∧ trace.γ (K k) < 1 / ((0 : ℝ) + 1) := by
        have hfreq := hnot 1 (by norm_num)
        rw [Filter.frequently_atTop] at hfreq
        obtain ⟨k, hk1, hk2⟩ := hfreq 1
        exact ⟨k, hk1, hk1.trans (hK.id_le k), by simpa using hk2⟩
      choose k₀ _ hk₀_K hk₀_lt using h0
      have hstep : ∀ prev n : ℕ, ∃ k : ℕ,
          prev < k ∧ 1 ≤ K k ∧ trace.γ (K k) < 1 / ((n : ℝ) + 1) := fun prev n ↦ by
        have hfreq := hnot (1 / ((n : ℝ) + 1)) (by positivity)
        rw [Filter.frequently_atTop] at hfreq
        obtain ⟨k, hk1, hk2⟩ := hfreq (max prev 1 + 1)
        have h1k : 1 ≤ k := by omega
        exact ⟨k, by omega, h1k.trans (hK.id_le k), hk2⟩
      let seq : ℕ → ℕ := Nat.rec k₀ fun n prev ↦ (hstep prev (n + 1)).choose
      have hseq_lt : ∀ n : ℕ, seq n < seq (n + 1) := fun n ↦
        (hstep (seq n) (n + 1)).choose_spec.1
      have hseq_prop : ∀ n : ℕ, 1 ≤ K (seq n) ∧ trace.γ (K (seq n)) < 1 / ((n : ℝ) + 1) := by
        intro n
        cases n with
        | zero =>
          have hseq0 : seq 0 = k₀ := rfl
          rw [hseq0, Nat.cast_zero]
          exact ⟨hk₀_K, hk₀_lt⟩
        | succ n => exact (hstep (seq n) (n + 1)).choose_spec.2
      exact ⟨seq, strictMono_nat_of_lt_succ hseq_lt, hseq_prop⟩
    obtain ⟨σ, hσ_mono, hσ_prop⟩ := hex_sub
    let m : ℕ → ℕ := fun n ↦ K (σ n) - 1
    have hm_succ : ∀ n, m n + 1 = K (σ n) := fun n ↦ Nat.sub_add_cancel (hσ_prop n).1
    have hγm : Tendsto (fun n ↦ trace.γ (m n + 1)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (trace.γ_pos (m n + 1)).le)
        (fun n ↦ (hm_succ n ▸ (hσ_prop n).2).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat)
    have hxm : Tendsto (fun n ↦ trace.x (m n)) atTop (𝓝 xStar) :=
      trace.tendsto_prev_of_subseq hg_prop hφ_inf (hK.comp hσ_mono).tendsto_atTop
        (hxK.comp hσ_mono.tendsto_atTop)
    obtain ⟨ξ, hξ_lim, hev⟩ := predecessor_vanishing_gamma_bounds trace hf hg_prop hg_prox hxm hγm
    obtain ⟨L, U, hU, hLip⟩ := hgrad_lip
    have hγHat_tend : Tendsto (fun n ↦ (trace.step (m n)).γHat) atTop (𝓝 0) := by
      refine squeeze_zero' (hev.mono fun _ h ↦ h.2.1.le) ?_
        (by simpa only [zero_div] using hγm.div_const params.βMin)
      filter_upwards [hev] with n ⟨hbt, _, _, _, _, _⟩
      exact ((trace.step (m n)).predecessor_spec hbt).2.2.2.1
    have hcontra : ∀ᶠ n in atTop,
        params.αMin / (2 * (trace.step (m n)).γHat) ≤ (L : ℝ) := by
      filter_upwards [hev, hxm.eventually hU, hξ_lim.eventually hU] with n
        ⟨_, _, hxHat_ne, _, hξ_bd, hgrad_bd⟩ hx_U hξ_U
      have hlip_dist : ‖gradient f (trace.x (m n)) - gradient f (ξ n)‖ ≤
          (L : ℝ) * ‖trace.x (m n) - ξ n‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul (trace.x (m n)) hx_U (ξ n) hξ_U
      have hle_hat : ‖gradient f (trace.x (m n)) - gradient f (ξ n)‖ ≤
          (L : ℝ) * ‖(trace.step (m n)).xHat - trace.x (m n)‖ :=
        hlip_dist.trans (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) L.coe_nonneg)
      have hd_pos : 0 < ‖(trace.step (m n)).xHat - trace.x (m n)‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 hxHat_ne)
      exact le_of_mul_le_mul_right (hgrad_bd.trans hle_hat) hd_pos
    have hlt_eventually : ∀ᶠ n in atTop, (L : ℝ) < params.αMin / (2 * (trace.step (m n)).γHat) := by
      have hα_pos := params.αMin_pos
      have hδ_pos : 0 < params.αMin / (2 * ((L : ℝ) + 1)) := by positivity
      filter_upwards [hev, hγHat_tend.eventually (Iio_mem_nhds hδ_pos)] with n
        ⟨_, hγHat_pos, _, _, _, _⟩ hγ_lt
      have hmul : 2 * ((L : ℝ) + 1) * (trace.step (m n)).γHat < params.αMin := by
        rw [lt_div_iff₀ (by positivity)] at hγ_lt
        linarith
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hγHat_pos]
    obtain ⟨n, hn1, hn2⟩ := (hcontra.and hlt_eventually).exists
    linarith
  obtain ⟨γ₀, hγ₀_pos, hev⟩ := hev_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  let γMinPrefix : ℝ := (Finset.range (N + 1)).inf' hne (fun j ↦ trace.γ (K j))
  have hprefix_pos : 0 < γMinPrefix :=
    (Finset.lt_inf'_iff hne).2 fun j _ ↦ trace.γ_pos (K j)
  refine ⟨min γ₀ γMinPrefix, lt_min hγ₀_pos hprefix_pos, fun j ↦ ?_⟩
  by_cases hj : j < N + 1
  · exact (min_le_right _ _).trans (Finset.inf'_le (fun i ↦ trace.γ (K i)) (Finset.mem_range.2 hj))
  · exact (min_le_left _ _).trans (hN j (by omega))

end VanishingResidualAndStepsize

section SubsequentialStationarityAndTermination

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

private lemma mem_effDom_of_subseq (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g) {K : ℕ → ℕ} {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar)) :
    xStar ∈ effDom g ∧ g xStar ≠ ⊥ := by
  refine ⟨?_, hg_prop.ne_bot xStar⟩
  let M : ℝ := trace.Φ 0 - f xStar + 1
  have hf_lim : Tendsto (fun j ↦ f (trace.x (K j))) atTop (𝓝 (f xStar)) :=
    (hf.continuous.tendsto xStar).comp hxK
  have hev : ∀ᶠ j in atTop, g (trace.x (K j)) ≤ (M : EReal) := by
    filter_upwards [hf_lim.eventually (Ioi_mem_nhds (show f xStar - 1 < f xStar by linarith))]
      with j hf_gt
    obtain ⟨hj_dom, hj_bot, hj_le, _⟩ := trace.mem_sublevel_and_effDom hg_prop (K j)
    rw [TauCeti.compositeObj_def, ← trace.Φ_zero] at hj_le
    rw [← EReal.coe_toReal hj_dom hj_bot, EReal.coe_le_coe_iff]
    dsimp only [M]
    linarith
  have hcl : IsClosed {y : X | g y ≤ (M : EReal)} := hg_lsc.isClosed_preimage (M : EReal)
  have hle : g xStar ≤ (M : EReal) := hcl.mem_of_tendsto hxK hev
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M) hle

private lemma subseqStationarity_of_tendsto_g (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {K : ℕ → ℕ} (hK : StrictMono K) {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar))
    (hxStar_dom : xStar ∈ effDom g)
    (hg_lim : Tendsto (fun j ↦ (g (trace.x (K j))).toReal) atTop (𝓝 (g xStar).toReal)) :
    IsMStationary (TauCeti.erealCompositeObj f g) xStar ∧
      TauCeti.compositeObj f g xStar = trace.φLim ∧
      Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop
        (𝓝 (TauCeti.compositeObj f g xStar)) ∧
      Tendsto trace.Φ atTop (𝓝 (TauCeti.compositeObj f g xStar)) := by
  have hobj_sub : Tendsto (fun j ↦ TauCeti.compositeObj f g (trace.x (K j))) atTop
      (𝓝 (TauCeti.compositeObj f g xStar)) :=
    ((hf.continuous.tendsto xStar).comp hxK).add hg_lim
  have hobj_eq : TauCeti.compositeObj f g xStar = trace.φLim :=
    tendsto_nhds_unique hobj_sub
      ((trace.tendsto_compositeObj_φLim hg_prop hφ_inf).comp hK.tendsto_atTop)
  have hK1_ge : ∀ j : ℕ, 1 ≤ K (j + 1) := fun j ↦ (Nat.succ_pos j).trans_le (hK.id_le (j + 1))
  let m : ℕ → ℕ := fun j ↦ K (j + 1) - 1
  have hm_succ : ∀ j : ℕ, m j + 1 = K (j + 1) := fun j ↦ Nat.sub_add_cancel (hK1_ge j)
  let u : ℕ → X := fun j ↦ trace.x (K (j + 1))
  let d : ℕ → X := fun j ↦
    (1 / trace.γ (m j + 1)) • (trace.x (m j) - u j) - gradient f (trace.x (m j))
  have hd_frechet : ∀ j : ℕ,
      d j ∈ VariationalAnalysis.innerFrechetSubdiff g (u j) := fun j ↦ by
    have hmem := (mem_innerFrechetSubdiff_of_mem_proxOp (trace.γ_pos (m j + 1))
      (trace.x_succ_mem_proxOp (m j))).2
    simpa only [d, u, hm_succ j] using hmem
  have hd_lim_sub : Tendsto (fun j ↦ (1 / trace.γ (m j + 1)) • (trace.x (m j) - u j))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hfpr := (trace.tendsto_inv_gamma_norm_sub_of_subseq hf hg_prop hg_prox hφ_inf hK hxK).comp
      (tendsto_add_atTop_nat 1)
    refine hfpr.congr fun j ↦ ?_
    dsimp only [Function.comp_apply, u, m]
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (trace.γ_pos _).le),
      norm_sub_rev, hm_succ j]
  have hm_lim : Tendsto (fun j ↦ trace.x (m j)) atTop (𝓝 xStar) :=
    (trace.tendsto_prev_of_subseq hg_prop hφ_inf hK.tendsto_atTop hxK).comp
      (tendsto_add_atTop_nat 1)
  have hd_lim : Tendsto d atTop (𝓝 (-gradient f xStar)) := by
    have hgrad_lim : Tendsto (fun j ↦ gradient f (trace.x (m j))) atTop (𝓝 (gradient f xStar)) :=
      ((hf.continuous_gradient one_ne_zero).tendsto xStar).comp hm_lim
    simpa only [zero_sub] using hd_lim_sub.sub hgrad_lim
  have hg_stat : -gradient f xStar ∈ VariationalAnalysis.innerLimitingSubdiff g xStar := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hg_prop.ne_bot xStar) hxStar_dom
      (fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff g (u j) (hd_frechet j))
      (hxK.comp (tendsto_add_atTop_nat 1))
      (hg_lim.comp (tendsto_add_atTop_nat 1))
      (((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).continuous.tendsto (-gradient f xStar)).comp hd_lim)
  have hstat : IsMStationary (TauCeti.erealCompositeObj f g) xStar := by
    rw [isMStationary_iff, mem_innerLimitingSubdiff_erealCompositeObj_iff (hf.contDiffAt)]
    simpa only [zero_sub] using hg_stat
  refine ⟨hstat, hobj_eq, ?_, ?_⟩
  · rw [hobj_eq]
    exact trace.tendsto_compositeObj_φLim hg_prop hφ_inf
  · rw [hobj_eq]
    exact trace.tendsto_Φ_φLim hg_prop hφ_inf

/-- Subsequential M-stationarity and objective limit identification when `g` is continuous
relative to its effective domain `effDom g`. -/
theorem isMStationary_and_compositeObj_eq_of_subseq_gContinuous
    (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hg_cont : ContinuousOn g (effDom g))
    {xStar : X} (hxStar : MapClusterPt xStar atTop trace.x) :
    IsMStationary (TauCeti.erealCompositeObj f g) xStar ∧
      TauCeti.compositeObj f g xStar = trace.φLim ∧
      Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop
        (𝓝 (TauCeti.compositeObj f g xStar)) ∧
      Tendsto trace.Φ atTop (𝓝 (TauCeti.compositeObj f g xStar)) := by
  obtain ⟨K, hK, hxK_comp⟩ := hxStar.tendsto_subseq
  have hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar) := hxK_comp
  obtain ⟨hxStar_dom, hxStar_bot⟩ := trace.mem_effDom_of_subseq hf hg_prop hg_lsc hxK
  have hxK_within : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝[effDom g] xStar) :=
    tendsto_nhdsWithin_iff.2
      ⟨hxK, Eventually.of_forall fun j ↦ (trace.x_mem_effDom hg_prop (K j)).1⟩
  have hg_ereal_lim : Tendsto (fun j ↦ g (trace.x (K j))) atTop (𝓝 (g xStar)) :=
    (hg_cont xStar hxStar_dom).tendsto.comp hxK_within
  have hg_lim : Tendsto (fun j ↦ (g (trace.x (K j))).toReal) atTop (𝓝 (g xStar).toReal) :=
    (EReal.tendsto_toReal hxStar_dom hxStar_bot).comp hg_ereal_lim
  exact trace.subseqStationarity_of_tendsto_g hf hg_prop hg_prox hφ_inf hK hxK hxStar_dom hg_lim

/-- Subsequential M-stationarity and objective limit identification when `∇f` is locally Lipschitz
continuous. -/
theorem isMStationary_and_compositeObj_eq_of_subseq_locallyLipschitz
    (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hgrad_loc : LocallyLipschitz (gradient f))
    {xStar : X} (hxStar : MapClusterPt xStar atTop trace.x) :
    IsMStationary (TauCeti.erealCompositeObj f g) xStar ∧
      TauCeti.compositeObj f g xStar = trace.φLim ∧
      Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop
        (𝓝 (TauCeti.compositeObj f g xStar)) ∧
      Tendsto trace.Φ atTop (𝓝 (TauCeti.compositeObj f g xStar)) := by
  obtain ⟨K, hK, hxK_comp⟩ := hxStar.tendsto_subseq
  have hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar) := hxK_comp
  obtain ⟨hxStar_dom, hxStar_bot⟩ := trace.mem_effDom_of_subseq hf hg_prop hg_lsc hxK
  obtain ⟨γStar, hγStar_pos, hγStar_le⟩ :=
    trace.exists_pos_le_gamma_of_subseq hf hg_prop hg_prox hφ_inf hK hxK (hgrad_loc xStar)
  have hm_lim : Tendsto (fun j ↦ trace.x (K j - 1)) atTop (𝓝 xStar) :=
    trace.tendsto_prev_of_subseq hg_prop hφ_inf hK.tendsto_atTop hxK
  have hrhs_lim : Tendsto (fun j ↦
      ⟪gradient f (trace.x (K j - 1)), xStar - trace.x (K j)⟫ +
        ‖xStar - trace.x (K j - 1)‖ ^ 2 / (2 * γStar)) atTop (𝓝 0) := by
    have hgrad_m : Tendsto (fun j ↦ gradient f (trace.x (K j - 1))) atTop
        (𝓝 (gradient f xStar)) :=
      ((hf.continuous_gradient one_ne_zero).tendsto xStar).comp hm_lim
    have hx_sub : Tendsto (fun j ↦ xStar - trace.x (K j)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := xStar)).sub hxK
    have h1 : Tendsto (fun j ↦ ⟪gradient f (trace.x (K j - 1)), xStar - trace.x (K j)⟫)
        atTop (𝓝 0) := by
      simpa only [inner_zero_right] using hgrad_m.inner hx_sub
    have h2 : Tendsto (fun j ↦ ‖xStar - trace.x (K j - 1)‖ ^ 2 / (2 * γStar)) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div] using
        (((tendsto_const_nhds (x := xStar)).sub hm_lim).norm.pow 2).div_const (2 * γStar)
    simpa only [add_zero] using h1.add h2
  have hg_lim : Tendsto (fun j ↦ (g (trace.x (K j))).toReal) atTop (𝓝 (g xStar).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_low : ∀ᶠ j in atTop, (g xStar).toReal - ε < (g (trace.x (K j))).toReal := by
      have hlt : (((g xStar).toReal - ε : ℝ) : EReal) < g xStar := by
        conv_rhs => rw [← EReal.coe_toReal hxStar_dom hxStar_bot]
        rw [EReal.coe_lt_coe_iff]
        linarith
      filter_upwards [hxK.eventually (hg_lsc xStar _ hlt)] with j hj
      obtain ⟨hj_dom, hj_bot⟩ := trace.x_mem_effDom hg_prop (K j)
      change (((g xStar).toReal - ε : ℝ) : EReal) < g (trace.x (K j)) at hj
      rwa [← EReal.coe_toReal hj_dom hj_bot, EReal.coe_lt_coe_iff] at hj
    have hev_ge1 : ∀ᶠ j in atTop, 1 ≤ K j :=
      eventually_atTop.2 ⟨1, fun j hj ↦ hj.trans (hK.id_le j)⟩
    have hev_high : ∀ᶠ j in atTop, (g (trace.x (K j))).toReal < (g xStar).toReal + ε := by
      filter_upwards [hev_ge1, hrhs_lim.eventually (Iio_mem_nhds hε)] with j hj1 hrhs_lt
      let m := K j - 1
      have hm_succ : m + 1 = K j := Nat.sub_add_cancel hj1
      have hineq := proxOp2_toReal_ineq_of_mem (trace.γ_pos (m + 1)) (trace.x_succ_mem_proxOp m)
        hxStar_bot hxStar_dom
      rw [hm_succ] at hineq
      have hinner_eq :
          ⟪gradient f (trace.x m), xStar - trace.x m⟫ -
            ⟪gradient f (trace.x m), trace.x (K j) - trace.x m⟫ =
            ⟪gradient f (trace.x m), xStar - trace.x (K j)⟫ := by
        rw [← inner_sub_right]
        congr 1
        abel
      have hdrop : 0 ≤ ‖trace.x (K j) - trace.x m‖ ^ 2 / (2 * trace.γ (K j)) :=
        div_nonneg (sq_nonneg _) (mul_pos two_pos (trace.γ_pos (K j))).le
      have hgamma_div : ‖xStar - trace.x m‖ ^ 2 / (2 * trace.γ (K j)) ≤
          ‖xStar - trace.x m‖ ^ 2 / (2 * γStar) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos hγStar_pos)
          (mul_le_mul_of_nonneg_left (hγStar_le j) two_pos.le)
      dsimp only [m] at hineq hinner_eq hdrop hgamma_div
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_low.and hev_high)
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hN j hj).1], by linarith [(hN j hj).2]⟩
  exact trace.subseqStationarity_of_tendsto_g hf hg_prop hg_prox hφ_inf hK hxK hxStar_dom hg_lim

/-- Main subsequential convergence guarantee for `alg:NMPG`: whenever either `g` is continuous
relative to `effDom g` or `∇f` is locally Lipschitz, every cluster point `xStar` of `trace.x` is
M-stationary for `f + g` and satisfies `φ(xStar) = φ_⋆`. -/
theorem subseqStationarity (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hreg : ContinuousOn g (effDom g) ∨ LocallyLipschitz (gradient f))
    {xStar : X} (hxStar : MapClusterPt xStar atTop trace.x) :
    IsMStationary (TauCeti.erealCompositeObj f g) xStar ∧
      TauCeti.compositeObj f g xStar = trace.φLim ∧
      Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop
        (𝓝 (TauCeti.compositeObj f g xStar)) ∧
      Tendsto trace.Φ atTop (𝓝 (TauCeti.compositeObj f g xStar)) := by
  rcases hreg with hg_cont | hgrad_loc
  · exact trace.isMStationary_and_compositeObj_eq_of_subseq_gContinuous
      hf hg_prop hg_lsc hg_prox hφ_inf hg_cont hxStar
  · exact trace.isMStationary_and_compositeObj_eq_of_subseq_locallyLipschitz
      hf hg_prop hg_lsc hg_prox hφ_inf hgrad_loc hxStar

/-- Finite termination property: for any `ε > 0`, if the iterate sequence admits a cluster point,
then some iterate `trace.x k` (`k ≥ 1`) satisfies the `ε`-stopping criterion and is
`ε`-M-stationary for `f + g`. -/
theorem finiteTermination_of_clusterPt (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {ε : ℝ} (hε : 0 < ε) (hx_acc : ∃ xStar : X, MapClusterPt xStar atTop trace.x) :
    ∃ k : ℕ, 1 ≤ k ∧ nmpgResidual f (trace.x (k - 1)) (trace.γ k) (trace.x k) ≤ ε ∧
      IsEpsMStationary (TauCeti.erealCompositeObj f g) (trace.x k) ε := by
  obtain ⟨xStar, hxStar⟩ := hx_acc
  obtain ⟨K, hK, hxK, hfpr⟩ :=
    trace.tendsto_inv_gamma_norm_sub_of_mapClusterPt hf hg_prop hg_prox hφ_inf hxStar
  have hm_lim : Tendsto (fun j ↦ trace.x (K j - 1)) atTop (𝓝 xStar) :=
    trace.tendsto_prev_of_subseq hg_prop hφ_inf hK.tendsto_atTop hxK
  have hgrad_diff :
      Tendsto (fun j ↦ ‖gradient f (trace.x (K j - 1)) - gradient f (trace.x (K j))‖)
        atTop (𝓝 0) := by
    have hcont := (hf.continuous_gradient one_ne_zero).tendsto xStar
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      ((hcont.comp hm_lim).sub (hcont.comp hxK)).norm
  have hres_lim :
      Tendsto (fun j ↦ nmpgResidual f (trace.x (K j - 1)) (trace.γ (K j)) (trace.x (K j)))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ nmpgResidual_nonneg _ _ _ _) (fun j ↦ ?_)
      (by simpa only [add_zero] using hfpr.add hgrad_diff)
    rw [nmpgResidual_def]
    calc ‖(1 / trace.γ (K j)) • (trace.x (K j) - trace.x (K j - 1)) -
            gradient f (trace.x (K j)) + gradient f (trace.x (K j - 1))‖
        = ‖(1 / trace.γ (K j)) • (trace.x (K j) - trace.x (K j - 1)) +
            (gradient f (trace.x (K j - 1)) - gradient f (trace.x (K j)))‖ := by
          congr 1; abel
      _ ≤ ‖(1 / trace.γ (K j)) • (trace.x (K j) - trace.x (K j - 1))‖ +
            ‖gradient f (trace.x (K j - 1)) - gradient f (trace.x (K j))‖ := norm_add_le _ _
      _ = (1 / trace.γ (K j)) * ‖trace.x (K j) - trace.x (K j - 1)‖ +
            ‖gradient f (trace.x (K j - 1)) - gradient f (trace.x (K j))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (trace.γ_pos (K j)).le)]
  have hev_ge1 : ∀ᶠ j in atTop, 1 ≤ K j :=
    eventually_atTop.2 ⟨1, fun j hj ↦ hj.trans (hK.id_le j)⟩
  obtain ⟨j, hj1, hj_res⟩ := (hev_ge1.and (hres_lim.eventually (Iic_mem_nhds hε))).exists
  refine ⟨K j, hj1, hj_res, trace.isEpsMStationary_of_residual_le hj1
    ((hf.differentiable one_ne_zero) (trace.x (K j))) hj_res⟩

end SubsequentialStationarityAndTermination

end NMPGTrace

end Papers.arxiv_2211_04827
end
