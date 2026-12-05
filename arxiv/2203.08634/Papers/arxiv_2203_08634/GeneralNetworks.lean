module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08634.Models
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Generalized, Multi-Population, and Sparse QIF Network Mean-Field Models

Formalizes the extensions of the Montbrió–Pazó–Roxin (MPR) slow-fast excitability framework from
Sections 4 and 5 of Avitabile, Desroches, and Ermentrout (`arXiv:2203.08634v1`):
- the generalized single-population QIF mean-field system (`eq:oasgen`) with heterogeneous
  synaptic coupling `Γ`, electrical gap-junction coupling `g`, and spike asymmetry `a > 0`, its
  reduction to `eq:meanFieldGen` via `generalizedGamma` and `generalizedJ`, its five special-case
  network reductions, its critical manifold `S_0`, derivatives, and folded-singularity Jacobian;
- the `p`-population coupled QIF mean-field slow-fast system (`eq:meanFieldExtppop`), critical
  manifold constraints `Ψ_i(v_1, ..., v_p) + K δ_{ik} = 0`, reduced DAE (`eq:RSmeanFieldExtppop`),
  differentiated constraint equations, decoupled-row reduction (`eq:RSbismeanFieldExtppop`), and
  coupled Schur-complement reduction;
- the sparse QIF network (`eq:SparseNetw`) with Cauchy-sampled bounded integer degrees
  `γ_i = ⌊k_i⌋ χ_{[0, 2M]}(k_i)`, the heuristic approximate mean-field system
  (`eq:approxmeanField`), its critical manifold function `sparseMprPsi`, and its folded-singularity
  Jacobian determinant.

## Main declarations

- `Papers.«arxiv-2203.08634».generalizedGamma` and `Papers.«arxiv-2203.08634».generalizedJ`:
  effective coupling parameters `Γ / π - g` and `J + g * log a`.
- `Papers.«arxiv-2203.08634».IsGeneralQIFMeanFieldSol`,
  `Papers.«arxiv-2203.08634».IsReducedGeneralQIFSol`, and
  `Papers.«arxiv-2203.08634».isReducedGeneralQIFSol_of_general`: generalized single-population
  mean-field ODE (`eq:oasgen` and `eq:meanFieldGen`).
- `Papers.«arxiv-2203.08634».generalMprPsi`,
  `Papers.«arxiv-2203.08634».general_critical_algebraic_iff`, and
  `Papers.«arxiv-2203.08634».general_folded_singularity_jacobian_det`: critical manifold and
  folded-singularity linearization for `eq:meanFieldGen`.
- `Papers.«arxiv-2203.08634».IsMultiPopMeanFieldSol`, `Papers.«arxiv-2203.08634».multiPopPsi`,
  `Papers.«arxiv-2203.08634».IsMultiPopReducedDAESol`,
  `Papers.«arxiv-2203.08634».multiPop_reduced_constraint_deriv`,
  `Papers.«arxiv-2203.08634».multiPop_reduced_decoupled_row_eq`, and
  `Papers.«arxiv-2203.08634».multiPop_reduced_schur_deriv`: `p`-population coupled system
  (`eq:meanFieldExtppop`–`eq:RSbismeanFieldExtppop`).
- `Papers.«arxiv-2203.08634».sparseDegree`, `Papers.«arxiv-2203.08634».IsBinarySparseAdjacency`,
  `Papers.«arxiv-2203.08634».IsSparseQIFNetworkSol`,
  `Papers.«arxiv-2203.08634».IsSparseApproxMeanFieldSol`, `Papers.«arxiv-2203.08634».sparseMprPsi`,
  and `Papers.«arxiv-2203.08634».sparse_critical_algebraic_iff`: sparse QIF network
  (`eq:SparseNetw`) and heuristic mean-field system (`eq:approxmeanField`).

## Source correspondence

- `ade_excitability.tex` lines 890–950 (`eq:oasgen`, `eq:meanFieldGen`): generalized
  single-population mean-field model and critical manifold.
- `ade_excitability.tex` lines 953–1019 (`eq:meanFieldExtppop`–`eq:RSbismeanFieldExtppop`):
  `p`-population coupled QIF mean-field slow-fast reduction.
- `ade_excitability.tex` lines 1100–1173 (`eq:SparseNetw`, `eq:approxmeanField`): sparse QIF
  network and candidate approximate mean-field system.
-/

namespace Papers.arxiv_2203_08634

open Real

public section

noncomputable section

/-! ### Section 4.1: Generalized Single-Population QIF Mean-Field Model -/

/-- Effective generalized reciprocal-time coupling `Γ̃(Γ, g) = Γ / π - g`
(`ade_excitability.tex`, line 927). -/
@[expose] def generalizedGamma (Γ g : ℝ) : ℝ :=
  Γ / Real.pi - g

/-- Unfolding lemma for `generalizedGamma`. -/
theorem generalizedGamma_def :
    generalizedGamma = fun Γ g ↦ Γ / Real.pi - g :=
  rfl

/-- Evaluation lemma for `generalizedGamma`. -/
@[simp]
theorem generalizedGamma_apply (Γ g : ℝ) :
    generalizedGamma Γ g = Γ / Real.pi - g :=
  rfl

/-- Effective generalized synaptic coupling `J̃(J, g, a) = J + g * log a`
(`ade_excitability.tex`, line 928). -/
@[expose] def generalizedJ (J g a : ℝ) : ℝ :=
  J + g * Real.log a

/-- Unfolding lemma for `generalizedJ`. -/
theorem generalizedJ_def :
    generalizedJ = fun J g a ↦ J + g * Real.log a :=
  rfl

/-- Evaluation lemma for `generalizedJ`. -/
@[simp]
theorem generalizedJ_apply (J g a : ℝ) :
    generalizedJ J g a = J + g * Real.log a :=
  rfl

/-- Solution predicate on `S` for the generalized single-population QIF mean-field ODE system
(`eq:oasgen`, `ade_excitability.tex`, lines 891–898) with nonzero synaptic time constant `τ_s`. -/
def IsGeneralQIFMeanFieldSol (Δ J Γ g a τ_s ηBar A ε : ℝ)
    (r v s : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (Γ / Real.pi - g) * s t) t ∧
    HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + g * Real.log a) * s t +
      ηBar + slowForcing A ε t) t ∧
    HasDerivAt s ((-s t + r t) / τ_s) t

/-- Unfolding lemma for `IsGeneralQIFMeanFieldSol`. -/
theorem isGeneralQIFMeanFieldSol_iff (Δ J Γ g a τ_s ηBar A ε : ℝ)
    (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s S ↔
      ∀ t ∈ S,
        HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (Γ / Real.pi - g) * s t) t ∧
        HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + g * Real.log a) * s t +
          ηBar + slowForcing A ε t) t ∧
        HasDerivAt s ((-s t + r t) / τ_s) t :=
  Iff.rfl

/-- Multiplicative equivalence (`τ_s * s' = -s + r`) for `IsGeneralQIFMeanFieldSol`
(`eq:oasgen`, `ade_excitability.tex`, line 896) when `τ_s ≠ 0`. -/
theorem isGeneralQIFMeanFieldSol_iff_mul {Δ J Γ g a τ_s ηBar A ε : ℝ} (hτ : τ_s ≠ 0)
    (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s S ↔
      ∀ t ∈ S,
        HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (Γ / Real.pi - g) * s t) t ∧
        HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + g * Real.log a) * s t +
          ηBar + slowForcing A ε t) t ∧
        (∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t) := by
  rw [isGeneralQIFMeanFieldSol_iff]
  constructor
  · intro h t ht
    obtain ⟨hdr, hdv, hds⟩ := h t ht
    exact ⟨hdr, hdv, _, hds, mul_div_cancel₀ _ hτ⟩
  · intro h t ht
    obtain ⟨hdr, hdv, s', hds, hmul⟩ := h t ht
    have hs'_eq : s' = (-s t + r t) / τ_s :=
      (eq_div_iff_mul_eq hτ).mpr (by simpa [mul_comm] using hmul)
    exact ⟨hdr, hdv, hs'_eq ▸ hds⟩

/-- Solution predicate on `S` for the rewritten generalized single-population QIF mean-field ODE
(`eq:meanFieldGen`, `ade_excitability.tex`, lines 936–942). -/
def IsReducedGeneralQIFSol (Δ tildeGamma tildeJ τ_s ηBar A ε : ℝ)
    (r v s : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivAt r (Δ / Real.pi + 2 * r t * v t + tildeGamma * s t) t ∧
    HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + ηBar + tildeJ * s t +
      slowForcing A ε t) t ∧
    HasDerivAt s ((-s t + r t) / τ_s) t

/-- Unfolding lemma for `IsReducedGeneralQIFSol`. -/
theorem isReducedGeneralQIFSol_iff (Δ tildeGamma tildeJ τ_s ηBar A ε : ℝ)
    (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r v s S ↔
      ∀ t ∈ S,
        HasDerivAt r (Δ / Real.pi + 2 * r t * v t + tildeGamma * s t) t ∧
        HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + ηBar + tildeJ * s t +
          slowForcing A ε t) t ∧
        HasDerivAt s ((-s t + r t) / τ_s) t :=
  Iff.rfl

/-- Rewriting `eq:oasgen` via `generalizedGamma` and `generalizedJ` yields `eq:meanFieldGen`
(`ade_excitability.tex`, lines 926–942). -/
theorem isReducedGeneralQIFSol_of_general {Δ J Γ g a τ_s ηBar A ε : ℝ}
    {r v s : ℝ → ℝ} {S : Set ℝ}
    (h : IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s S) :
    IsReducedGeneralQIFSol Δ (generalizedGamma Γ g) (generalizedJ J g a) τ_s ηBar A ε r v s S := by
  intro t ht
  obtain ⟨hdr, hdv, hds⟩ := h t ht
  refine ⟨hdr, ?_, hds⟩
  simpa [generalizedJ_apply, add_assoc, add_left_comm, add_comm] using hdv

/-- Special case 1 (`ade_excitability.tex`, lines 904–908): when `Γ = 0`, `g = 0`, and `τ_s = 0`
(instantaneous synapses `0 * s' = -s + r`, i.e., `s = r`), `eq:oasgen` reduces to the 2D MPR ODE. -/
theorem generalQIF_case1_mpr_instantaneous {Δ J a ηBar A ε : ℝ}
    {r v : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (0 / Real.pi - 0) * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + 0 * Real.log a) * r t +
        ηBar + slowForcing A ε t) t) :
    ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + J * r t +
        ηBar + slowForcing A ε t) t := by
  intro t ht
  obtain ⟨hdr, hdv⟩ := h t ht
  refine ⟨?_, ?_⟩
  · simpa using hdr
  · simpa using hdv

/-- Special case 2, instantaneous 2D reduction (`ade_excitability.tex`, lines 909–910): when
`Γ ≠ 0`, `g = 0`, and `τ_s = 0` (`s = r`), `eq:oasgen` reduces to the 2D heterogeneous-coupling
MPR ODE. -/
theorem generalQIF_case2_hetero_coupling_instantaneous {Δ J Γ a ηBar A ε : ℝ}
    {r v : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (Γ / Real.pi - 0) * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + 0 * Real.log a) * r t +
        ηBar + slowForcing A ε t) t) :
    ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (Γ / Real.pi) * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + J * r t +
        ηBar + slowForcing A ε t) t := by
  intro t ht
  obtain ⟨hdr, hdv⟩ := h t ht
  refine ⟨?_, ?_⟩
  · simpa using hdr
  · simpa using hdv

/-- Special case 2, 3D generalization with `τ_s ≠ 0` (`ade_excitability.tex`, lines 909–910): when
`g = 0` and `τ_s ≠ 0`, `generalizedGamma Γ 0 = Γ / π` and `generalizedJ J 0 a = J`, together with
`τ_s * s' = -s + r`. -/
theorem generalQIF_case2_hetero_coupling {Δ J Γ a τ_s ηBar A ε : ℝ} (hτ : τ_s ≠ 0)
    {r v s : ℝ → ℝ} {S : Set ℝ}
    (h : IsGeneralQIFMeanFieldSol Δ J Γ 0 a τ_s ηBar A ε r v s S) :
    IsReducedGeneralQIFSol Δ (Γ / Real.pi) J τ_s ηBar A ε r v s S ∧
      ∀ t ∈ S, ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t := by
  have hred := isReducedGeneralQIFSol_of_general h
  refine ⟨by simpa [generalizedGamma_apply, generalizedJ_apply] using hred, ?_⟩
  exact fun t ht ↦ ((isGeneralQIFMeanFieldSol_iff_mul hτ r v s S).mp h t ht).2.2

/-- Special case 3 (`ade_excitability.tex`, lines 911–917): when `Γ = 0`, `g = 0`, and `τ_s ≠ 0`
(first-order fast or slow synapses), `eq:oasgen` reduces to `IsMPRMeanFieldSol` together with
`τ_s * s' = -s + r`. -/
theorem generalQIF_case3_synaptic_filter {Δ J a τ_s ηBar A ε : ℝ} (hτ : τ_s ≠ 0)
    {r v s : ℝ → ℝ} {S : Set ℝ}
    (h : IsGeneralQIFMeanFieldSol Δ J 0 0 a τ_s ηBar A ε r v s S) :
    IsMPRMeanFieldSol (Real.pi ^ 2) Δ J τ_s ηBar A ε r v s S ∧
      ∀ t ∈ S, ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t := by
  have hmul := (isGeneralQIFMeanFieldSol_iff_mul hτ r v s S).mp h
  rw [isGeneralQIFMeanFieldSol_iff] at h
  refine ⟨?_, fun t ht ↦ (hmul t ht).2.2⟩
  rw [isMPRMeanFieldSol_iff]
  intro t ht
  obtain ⟨hdr, hdv, hds⟩ := h t ht
  refine ⟨?_, ?_, hds⟩
  · simpa using hdr
  · simpa using hdv

/-- Special case 4, instantaneous 2D reduction (`ade_excitability.tex`, lines 918–919): when
`Γ = 0`, `a = 1`, and `τ_s = 0` (`s = r`), `eq:oasgen` reduces to the 2D electrically coupled
symmetric-spike QIF ODE. -/
theorem generalQIF_case4_electrical_symmetric_instantaneous {Δ J g ηBar A ε : ℝ}
    {r v : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (0 / Real.pi - g) * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + g * Real.log 1) * r t +
        ηBar + slowForcing A ε t) t) :
    ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t - g * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + J * r t +
        ηBar + slowForcing A ε t) t := by
  intro t ht
  obtain ⟨hdr, hdv⟩ := h t ht
  refine ⟨?_, ?_⟩
  · simpa [sub_eq_add_neg, add_assoc] using hdr
  · simpa [Real.log_one] using hdv

/-- Special case 4, 3D generalization with `τ_s ≠ 0` (`ade_excitability.tex`, lines 918–919): when
`Γ = 0`, `a = 1`, and `τ_s ≠ 0` (electrical gap-junction coupling with symmetric spikes),
`tildeGamma = -g` and `tildeJ = J`, together with `τ_s * s' = -s + r`. -/
theorem generalQIF_case4_electrical_symmetric {Δ J g τ_s ηBar A ε : ℝ} (hτ : τ_s ≠ 0)
    {r v s : ℝ → ℝ} {S : Set ℝ}
    (h : IsGeneralQIFMeanFieldSol Δ J 0 g 1 τ_s ηBar A ε r v s S) :
    IsReducedGeneralQIFSol Δ (-g) J τ_s ηBar A ε r v s S ∧
      ∀ t ∈ S, ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t := by
  have hred := isReducedGeneralQIFSol_of_general h
  refine ⟨by simpa [generalizedGamma_apply, generalizedJ_apply, Real.log_one] using hred, ?_⟩
  exact fun t ht ↦ ((isGeneralQIFMeanFieldSol_iff_mul hτ r v s S).mp h t ht).2.2

/-- Special case 5, instantaneous 2D reduction (`ade_excitability.tex`, lines 920–922): when
`Γ = 0` and `τ_s = 0` (`s = r`), `eq:oasgen` reduces to the 2D electrically coupled
asymmetric-spike QIF ODE. -/
theorem generalQIF_case5_electrical_asymmetric_instantaneous {Δ J g a ηBar A ε : ℝ}
    {r v : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t + (0 / Real.pi - g) * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + (J + g * Real.log a) * r t +
        ηBar + slowForcing A ε t) t) :
    ∀ t ∈ S,
      HasDerivAt r (Δ / Real.pi + 2 * r t * v t - g * r t) t ∧
      HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 +
        (J + g * Real.log a) * r t + ηBar + slowForcing A ε t) t := by
  intro t ht
  obtain ⟨hdr, hdv⟩ := h t ht
  refine ⟨?_, ?_⟩
  · simpa [sub_eq_add_neg, add_assoc] using hdr
  · exact hdv

/-- Special case 5, 3D generalization with `τ_s ≠ 0` (`ade_excitability.tex`,
lines 920–922): when `Γ = 0` and `τ_s ≠ 0` (electrical coupling with asymmetric spikes),
`tildeGamma = -g` and `tildeJ = J + g * log a`, together with `τ_s * s' = -s + r`. -/
theorem generalQIF_case5_electrical_asymmetric {Δ J g a τ_s ηBar A ε : ℝ}
    (hτ : τ_s ≠ 0)
    {r v s : ℝ → ℝ} {S : Set ℝ}
    (h : IsGeneralQIFMeanFieldSol Δ J 0 g a τ_s ηBar A ε r v s S) :
    IsReducedGeneralQIFSol Δ (-g) (J + g * Real.log a)
        τ_s ηBar A ε r v s S ∧
      ∀ t ∈ S, ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t := by
  have hred := isReducedGeneralQIFSol_of_general h
  refine ⟨by simpa [generalizedGamma_apply, generalizedJ_apply] using hred, ?_⟩
  exact fun t ht ↦ ((isGeneralQIFMeanFieldSol_iff_mul hτ r v s S).mp h t ht).2.2

/-- Critical manifold function `ψ(v) = v^2 - Δ^2 / (2*v + Γ̃)^2 - J̃ * Δ / (π * (2*v + Γ̃))`
for the generalized single-population mean-field model (`ade_excitability.tex`, line 946). -/
@[expose] def generalMprPsi (Δ tildeGamma tildeJ v : ℝ) : ℝ :=
  v ^ 2 - Δ ^ 2 / (2 * v + tildeGamma) ^ 2 - tildeJ * Δ / (Real.pi * (2 * v + tildeGamma))

/-- Unfolding lemma for `generalMprPsi`. -/
theorem generalMprPsi_def (Δ tildeGamma tildeJ : ℝ) :
    generalMprPsi Δ tildeGamma tildeJ =
      fun v ↦ v ^ 2 - Δ ^ 2 / (2 * v + tildeGamma) ^ 2 -
        tildeJ * Δ / (Real.pi * (2 * v + tildeGamma)) :=
  rfl

/-- Evaluation lemma for `generalMprPsi`. -/
@[simp]
theorem generalMprPsi_apply (Δ tildeGamma tildeJ v : ℝ) :
    generalMprPsi Δ tildeGamma tildeJ v =
      v ^ 2 - Δ ^ 2 / (2 * v + tildeGamma) ^ 2 -
        tildeJ * Δ / (Real.pi * (2 * v + tildeGamma)) :=
  rfl

/-- When `tildeGamma = 0`, `generalMprPsi` coincides with the canonical MPR critical manifold
function `mprPsi (π^2) Δ tildeJ v`. -/
theorem generalMprPsi_zero_gamma (Δ tildeJ v : ℝ) :
    generalMprPsi Δ 0 tildeJ v = mprPsi (Real.pi ^ 2) Δ tildeJ v := by
  rw [generalMprPsi_apply, mprPsi_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hv : v = 0
  · subst hv
    simp
  · field_simp [hpi, hv]
    ring

/-- Algebraic characterization of the critical manifold `S_0` of `eq:meanFieldGen`
(`ade_excitability.tex`, line 946) when `τ_s ≠ 0` and `2 * v + tildeGamma ≠ 0`. -/
theorem general_critical_algebraic_iff {Δ tildeGamma tildeJ τ_s r v s K : ℝ}
    (hτ : τ_s ≠ 0) (hv : 2 * v + tildeGamma ≠ 0) :
    (Δ / Real.pi + 2 * r * v + tildeGamma * s = 0 ∧
      v ^ 2 - Real.pi ^ 2 * r ^ 2 + K + tildeJ * s = 0 ∧
      (-s + r) / τ_s = 0) ↔
    (s = r ∧ r = -Δ / (Real.pi * (2 * v + tildeGamma)) ∧
      K + generalMprPsi Δ tildeGamma tildeJ v = 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨hr_eq, hv_eq, hs_eq⟩
    have hsr : s = r := by
      have hnum : -s + r = 0 := (div_eq_zero_iff.mp hs_eq).resolve_right hτ
      linarith
    have hr : r = -Δ / (Real.pi * (2 * v + tildeGamma)) := by
      have h1 : (2 * v + tildeGamma) * r = -Δ / Real.pi := by
        calc
          (2 * v + tildeGamma) * r =
              (Δ / Real.pi + 2 * r * v + tildeGamma * s) - Δ / Real.pi := by rw [hsr]; ring
          _ = 0 - Δ / Real.pi := by rw [hr_eq]
          _ = -Δ / Real.pi := by ring
      calc
        r = ((2 * v + tildeGamma) * r) / (2 * v + tildeGamma) := by field_simp [hv]
        _ = (-Δ / Real.pi) / (2 * v + tildeGamma) := by rw [h1]
        _ = -Δ / (Real.pi * (2 * v + tildeGamma)) := by field_simp [hpi, hv]
    refine ⟨hsr, hr, ?_⟩
    rw [generalMprPsi_apply, ← hv_eq, hsr, hr]
    field_simp [hpi, hv]
    ring
  · rintro ⟨hsr, hr, hK⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hsr, hr]
      field_simp [hpi, hv]
      ring
    · rw [generalMprPsi_apply] at hK
      have hK' : K = -(v ^ 2 - Δ ^ 2 / (2 * v + tildeGamma) ^ 2 -
          tildeJ * Δ / (Real.pi * (2 * v + tildeGamma))) := by linarith
      rw [hsr, hr, hK']
      field_simp [hpi, hv]
      ring
    · rw [hsr]
      simp

/-- First derivative `ψ'(v)` of `generalMprPsi`. -/
@[expose] def generalMprPsiDeriv (Δ tildeGamma tildeJ v : ℝ) : ℝ :=
  2 * v + 4 * Δ ^ 2 / (2 * v + tildeGamma) ^ 3 +
    2 * tildeJ * Δ / (Real.pi * (2 * v + tildeGamma) ^ 2)

/-- Unfolding lemma for `generalMprPsiDeriv`. -/
theorem generalMprPsiDeriv_def (Δ tildeGamma tildeJ : ℝ) :
    generalMprPsiDeriv Δ tildeGamma tildeJ =
      fun v ↦ 2 * v + 4 * Δ ^ 2 / (2 * v + tildeGamma) ^ 3 +
        2 * tildeJ * Δ / (Real.pi * (2 * v + tildeGamma) ^ 2) :=
  rfl

/-- Evaluation lemma for `generalMprPsiDeriv`. -/
@[simp]
theorem generalMprPsiDeriv_apply (Δ tildeGamma tildeJ v : ℝ) :
    generalMprPsiDeriv Δ tildeGamma tildeJ v =
      2 * v + 4 * Δ ^ 2 / (2 * v + tildeGamma) ^ 3 +
        2 * tildeJ * Δ / (Real.pi * (2 * v + tildeGamma) ^ 2) :=
  rfl

/-- Second derivative `ψ''(v)` of `generalMprPsi`. -/
@[expose] def generalMprPsiSecondDeriv (Δ tildeGamma tildeJ v : ℝ) : ℝ :=
  2 - 24 * Δ ^ 2 / (2 * v + tildeGamma) ^ 4 -
    8 * tildeJ * Δ / (Real.pi * (2 * v + tildeGamma) ^ 3)

/-- Unfolding lemma for `generalMprPsiSecondDeriv`. -/
theorem generalMprPsiSecondDeriv_def (Δ tildeGamma tildeJ : ℝ) :
    generalMprPsiSecondDeriv Δ tildeGamma tildeJ =
      fun v ↦ 2 - 24 * Δ ^ 2 / (2 * v + tildeGamma) ^ 4 -
        8 * tildeJ * Δ / (Real.pi * (2 * v + tildeGamma) ^ 3) :=
  rfl

/-- Evaluation lemma for `generalMprPsiSecondDeriv`. -/
@[simp]
theorem generalMprPsiSecondDeriv_apply (Δ tildeGamma tildeJ v : ℝ) :
    generalMprPsiSecondDeriv Δ tildeGamma tildeJ v =
      2 - 24 * Δ ^ 2 / (2 * v + tildeGamma) ^ 4 -
        8 * tildeJ * Δ / (Real.pi * (2 * v + tildeGamma) ^ 3) :=
  rfl

private theorem hasDerivAt_linear_shift (tildeGamma v : ℝ) :
    HasDerivAt (fun x ↦ 2 * x + tildeGamma) 2 v := by
  have h1 : HasDerivAt (fun x ↦ 2 * x) 2 v := by
    simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
  simpa using h1.add_const tildeGamma

/-- Differentiability of `generalMprPsi` away from the singular hyperplane `2 * v + Γ̃ = 0`. -/
theorem hasDerivAt_generalMprPsi {Δ tildeGamma tildeJ v : ℝ} (hv : 2 * v + tildeGamma ≠ 0) :
    HasDerivAt (generalMprPsi Δ tildeGamma tildeJ)
      (generalMprPsiDeriv Δ tildeGamma tildeJ v) v := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu : HasDerivAt (fun x ↦ 2 * x + tildeGamma) 2 v := hasDerivAt_linear_shift tildeGamma v
  have hv2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
    simpa using hasDerivAt_pow 2 v
  have hu2 : HasDerivAt (fun x ↦ (2 * x + tildeGamma) ^ 2) (2 * (2 * v + tildeGamma) * 2) v := by
    convert (hasDerivAt_pow 2 (2 * v + tildeGamma)).comp v hu using 1
    · rfl
    · ring
  have hinv2 : HasDerivAt (fun x ↦ ((2 * x + tildeGamma) ^ 2)⁻¹)
      (-(2 * (2 * v + tildeGamma) * 2) / ((2 * v + tildeGamma) ^ 2) ^ 2) v :=
    hu2.inv (pow_ne_zero 2 hv)
  have hinv1 : HasDerivAt (fun x ↦ (2 * x + tildeGamma)⁻¹) (-2 / (2 * v + tildeGamma) ^ 2) v :=
    hu.inv hv
  have hterm1 := hinv2.const_mul (Δ ^ 2)
  have hterm2 := hinv1.const_mul (tildeJ * Δ / Real.pi)
  have hcomb := (hv2.sub hterm1).sub hterm2
  convert hcomb using 1
  · ext x
    simp only [generalMprPsi_apply, Pi.sub_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [generalMprPsiDeriv_apply]
    field_simp [hpi, hv]
    ring

/-- Second derivative relation for `generalMprPsiDeriv` when `2 * v + Γ̃ ≠ 0`. -/
theorem hasDerivAt_generalMprPsiDeriv {Δ tildeGamma tildeJ v : ℝ} (hv : 2 * v + tildeGamma ≠ 0) :
    HasDerivAt (generalMprPsiDeriv Δ tildeGamma tildeJ)
      (generalMprPsiSecondDeriv Δ tildeGamma tildeJ v) v := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu : HasDerivAt (fun x ↦ 2 * x + tildeGamma) 2 v := hasDerivAt_linear_shift tildeGamma v
  have hv1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 v := by
    simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
  have hu3 : HasDerivAt (fun x ↦ (2 * x + tildeGamma) ^ 3)
      (3 * (2 * v + tildeGamma) ^ 2 * 2) v := by
    convert hu.pow 3 using 1
  have hu2 : HasDerivAt (fun x ↦ (2 * x + tildeGamma) ^ 2)
      (2 * (2 * v + tildeGamma) * 2) v := by
    convert hu.pow 2 using 1
    ring
  have hinv3 := hu3.inv (pow_ne_zero 3 hv)
  have hinv2 := hu2.inv (pow_ne_zero 2 hv)
  have hcomb := (hv1.add (hinv3.const_mul (4 * Δ ^ 2))).add
    (hinv2.const_mul (2 * tildeJ * Δ / Real.pi))
  convert hcomb using 1
  · ext x
    simp only [generalMprPsiDeriv_apply, Pi.add_apply, Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [generalMprPsiSecondDeriv_apply]
    field_simp [hpi, hv]
    ring

/-- Derivative of the desingularised `Q`-component `-ψ'(v) * (ηBar + ψ(v))` at a folded
singularity `v_star` where `ψ'(v_star) = 0`. -/
theorem hasDerivAt_general_drs_rhs {Δ tildeGamma tildeJ ηBar v_star : ℝ}
    (hv : 2 * v_star + tildeGamma ≠ 0)
    (hfold : generalMprPsiDeriv Δ tildeGamma tildeJ v_star = 0) :
    HasDerivAt
      (fun v ↦ -generalMprPsiDeriv Δ tildeGamma tildeJ v *
        (ηBar + generalMprPsi Δ tildeGamma tildeJ v))
      (-generalMprPsiSecondDeriv Δ tildeGamma tildeJ v_star *
        (ηBar + generalMprPsi Δ tildeGamma tildeJ v_star)) v_star := by
  have hd1 := (hasDerivAt_generalMprPsiDeriv (Δ := Δ) (tildeGamma := tildeGamma)
    (tildeJ := tildeJ) hv).neg
  have hd2 := (hasDerivAt_generalMprPsi (Δ := Δ) (tildeGamma := tildeGamma)
    (tildeJ := tildeJ) hv).const_add ηBar
  have hmul := hd1.mul hd2
  convert hmul using 1
  rw [hfold]
  ring

/-- Determinant of the Jacobian matrix of the desingularised reduced system of `eq:meanFieldGen`
at a folded singularity `(v_star, 0)`. -/
theorem general_folded_singularity_jacobian_det (Δ tildeGamma tildeJ ηBar v_star : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (0 : ℝ)
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => -generalMprPsiSecondDeriv Δ tildeGamma tildeJ v_star *
          (ηBar + generalMprPsi Δ tildeGamma tildeJ v_star)
      | ⟨1, _⟩, ⟨1, _⟩ => 0) =
      generalMprPsiSecondDeriv Δ tildeGamma tildeJ v_star *
        (ηBar + generalMprPsi Δ tildeGamma tildeJ v_star) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-! ### Section 4.2: `p`-Population Coupled QIF Mean-Field Slow-Fast System -/

/-- Solution predicate on `S` in slow time `τ` for the `p`-population coupled QIF mean-field
system (`eq:meanFieldExtppop`, `ade_excitability.tex`, lines 956–964), where population `k`
receives the slow oscillatory forcing `K` and unforced populations `i ≠ k` retain their baseline
current `ηBar i`. -/
def IsMultiPopMeanFieldSol {p : ℕ} (k : Fin p) (Δ tildeGamma τ_s ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (r v s : Fin p → ℝ → ℝ) (K Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    (∀ i : Fin p,
      HasDerivAt (r i) ((Δ i / Real.pi + 2 * r i τ * v i τ + tildeGamma i * s i τ) / ε) τ ∧
      HasDerivAt (v i) (((v i τ) ^ 2 - Real.pi ^ 2 * (r i τ) ^ 2 +
        ∑ j : Fin p, tildeJ i j * s j τ + (if i = k then K τ else ηBar i)) / ε) τ ∧
      HasDerivAt (s i) (((-s i τ + r i τ) / τ_s i) / ε) τ) ∧
    HasDerivAt K (Q τ) τ ∧
    HasDerivAt Q (-(K τ - ηBar k)) τ

/-- Unfolding lemma for `IsMultiPopMeanFieldSol`. -/
theorem isMultiPopMeanFieldSol_iff {p : ℕ} (k : Fin p) (Δ tildeGamma τ_s ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (r v s : Fin p → ℝ → ℝ) (K Q : ℝ → ℝ) (S : Set ℝ) :
    IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q S ↔
      ∀ τ ∈ S,
        (∀ i : Fin p,
          HasDerivAt (r i) ((Δ i / Real.pi + 2 * r i τ * v i τ + tildeGamma i * s i τ) / ε) τ ∧
          HasDerivAt (v i) (((v i τ) ^ 2 - Real.pi ^ 2 * (r i τ) ^ 2 +
            ∑ j : Fin p, tildeJ i j * s j τ + (if i = k then K τ else ηBar i)) / ε) τ ∧
          HasDerivAt (s i) (((-s i τ + r i τ) / τ_s i) / ε) τ) ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar k)) τ :=
  Iff.rfl

/-- Critical manifold constraint function `Ψ_i(v_1, ..., v_p)` for the `p`-population coupled
QIF mean-field system (`ade_excitability.tex`, lines 971–975), with baseline current `ηBar i`
included for unforced populations `i ≠ k`. -/
@[expose] def multiPopPsi {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (v : Fin p → ℝ) : ℝ :=
  (v i) ^ 2 - (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 2 + (if i = k then 0 else ηBar i) -
    ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j))

/-- Unfolding lemma for `multiPopPsi`. -/
theorem multiPopPsi_def {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    multiPopPsi k Δ tildeGamma ηBar tildeJ i =
      fun v ↦ (v i) ^ 2 - (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 2 +
        (if i = k then 0 else ηBar i) -
        ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j)) :=
  rfl

/-- Evaluation lemma for `multiPopPsi`. -/
@[simp]
theorem multiPopPsi_apply {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (v : Fin p → ℝ) :
    multiPopPsi k Δ tildeGamma ηBar tildeJ i v =
      (v i) ^ 2 - (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 2 +
        (if i = k then 0 else ηBar i) -
        ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j)) :=
  rfl

/-- Partial derivative `∂_{v_j} Ψ_i(v)` of the `i`-th critical manifold constraint with respect
to the `j`-th population membrane potential `v_j`. -/
@[expose] def multiPopPsiPartial {p : ℕ} (Δ tildeGamma : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) (v : Fin p → ℝ) : ℝ :=
  (if j = i then 2 * v i + 4 * (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 3 else 0) +
    2 * tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j) ^ 2)

/-- Unfolding lemma for `multiPopPsiPartial`. -/
theorem multiPopPsiPartial_def {p : ℕ} (Δ tildeGamma : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    multiPopPsiPartial Δ tildeGamma tildeJ i j =
      fun v ↦ (if j = i then 2 * v i + 4 * (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 3 else 0) +
        2 * tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j) ^ 2) :=
  rfl

/-- Evaluation lemma for `multiPopPsiPartial`. -/
@[simp]
theorem multiPopPsiPartial_apply {p : ℕ} (Δ tildeGamma : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) (v : Fin p → ℝ) :
    multiPopPsiPartial Δ tildeGamma tildeJ i j v =
      (if j = i then 2 * v i + 4 * (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 3 else 0) +
        2 * tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j) ^ 2) :=
  rfl

/-- On the diagonal `j = i`, `multiPopPsiPartial` agrees with the single-population derivative
`generalMprPsiDeriv` for population `i`. -/
theorem multiPopPsiPartial_diag {p : ℕ} (Δ tildeGamma : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (v : Fin p → ℝ) :
    multiPopPsiPartial Δ tildeGamma tildeJ i i v =
      generalMprPsiDeriv (Δ i) (tildeGamma i) (tildeJ i i) (v i) := by
  simp [multiPopPsiPartial_apply, generalMprPsiDeriv_apply]

/-- Algebraic equivalence defining the critical manifold `S_0` of `eq:meanFieldExtppop`
(`ade_excitability.tex`, lines 971–984) in the singular limit `ε = 0`. -/
theorem multiPop_critical_algebraic_iff {p : ℕ} (k : Fin p)
    (Δ tildeGamma τ_s ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    (r v s : Fin p → ℝ) (K : ℝ)
    (hτ : ∀ i : Fin p, τ_s i ≠ 0) (hv : ∀ i : Fin p, 2 * v i + tildeGamma i ≠ 0) :
    (∀ i : Fin p,
      Δ i / Real.pi + 2 * r i * v i + tildeGamma i * s i = 0 ∧
      (v i) ^ 2 - Real.pi ^ 2 * (r i) ^ 2 + ∑ j : Fin p, tildeJ i j * s j +
        (if i = k then K else ηBar i) = 0 ∧
      (-s i + r i) / τ_s i = 0) ↔
    (∀ i : Fin p,
      s i = r i ∧ r i = -Δ i / (Real.pi * (2 * v i + tildeGamma i)) ∧
      multiPopPsi k Δ tildeGamma ηBar tildeJ i v + (if i = k then K else 0) = 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have hsr : ∀ i : Fin p, s i = r i := fun i ↦ by
      have hnum : -s i + r i = 0 := (div_eq_zero_iff.mp (h i).2.2).resolve_right (hτ i)
      linarith
    have hr : ∀ i : Fin p, r i = -Δ i / (Real.pi * (2 * v i + tildeGamma i)) := fun i ↦ by
      have hvi := hv i
      have h1 : (2 * v i + tildeGamma i) * r i = -Δ i / Real.pi := by
        calc
          (2 * v i + tildeGamma i) * r i =
              (Δ i / Real.pi + 2 * r i * v i + tildeGamma i * s i) - Δ i / Real.pi := by
                rw [hsr i]; ring
          _ = 0 - Δ i / Real.pi := by rw [(h i).1]
          _ = -Δ i / Real.pi := by ring
      calc
        r i = ((2 * v i + tildeGamma i) * r i) / (2 * v i + tildeGamma i) := by field_simp [hvi]
        _ = (-Δ i / Real.pi) / (2 * v i + tildeGamma i) := by rw [h1]
        _ = -Δ i / (Real.pi * (2 * v i + tildeGamma i)) := by field_simp [hpi, hvi]
    intro i
    refine ⟨hsr i, hr i, ?_⟩
    have hvi := hv i
    have hsq_r : Real.pi ^ 2 * (r i) ^ 2 = (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 2 := by
      rw [hr i]
      field_simp [hpi, hvi]
    have hsum : ∑ j : Fin p, tildeJ i j * s j =
        -(∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsr j, hr j]
      ring
    have hfor : (if i = k then (0 : ℝ) else ηBar i) + (if i = k then K else 0) =
        if i = k then K else ηBar i := by
      split_ifs <;> ring
    calc
      multiPopPsi k Δ tildeGamma ηBar tildeJ i v + (if i = k then K else 0) =
          (v i) ^ 2 - Real.pi ^ 2 * (r i) ^ 2 + ∑ j : Fin p, tildeJ i j * s j +
            (if i = k then K else ηBar i) := by
        rw [multiPopPsi_apply, hsq_r, hsum, ← hfor]
        ring
      _ = 0 := (h i).2.1
  · intro h i
    obtain ⟨hsr_i, hr_i, hPsi_i⟩ := h i
    have hvi := hv i
    refine ⟨?_, ?_, ?_⟩
    · rw [hsr_i, hr_i]
      field_simp [hpi, hvi]
      ring
    · rw [multiPopPsi_apply] at hPsi_i
      have hsq_r : Real.pi ^ 2 * (-Δ i / (Real.pi * (2 * v i + tildeGamma i))) ^ 2 =
          (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 2 := by
        field_simp [hpi, hvi]
      have hsum : ∑ j : Fin p, tildeJ i j * s j =
          -(∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨hsr_j, hr_j, _⟩ := h j
        rw [hsr_j, hr_j]
        ring
      have hfor : (if i = k then (0 : ℝ) else ηBar i) + (if i = k then K else 0) =
          if i = k then K else ηBar i := by
        split_ifs <;> ring
      rw [hr_i, hsum]
      calc
        (v i) ^ 2 - Real.pi ^ 2 * (-Δ i / (Real.pi * (2 * v i + tildeGamma i))) ^ 2 +
            -(∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j))) +
            (if i = k then K else ηBar i) =
          (v i) ^ 2 - (Δ i) ^ 2 / (2 * v i + tildeGamma i) ^ 2 +
            (if i = k then 0 else ηBar i) -
            ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j + tildeGamma j)) +
            (if i = k then K else 0) := by
          rw [hsq_r, ← hfor]
          ring
        _ = 0 := hPsi_i
    · rw [hsr_i]
      simp

/-- Membership in the `p`-population critical manifold `S_0` (`ade_excitability.tex`,
lines 980–984). -/
def InMultiPopCriticalManifold {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) (K : ℝ) : Prop :=
  (∀ i : Fin p, 2 * v i + tildeGamma i ≠ 0) ∧
  ∀ i : Fin p, multiPopPsi k Δ tildeGamma ηBar tildeJ i v + (if i = k then K else 0) = 0

/-- Unfolding lemma for `InMultiPopCriticalManifold`. -/
theorem inMultiPopCriticalManifold_iff {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) (K : ℝ) :
    InMultiPopCriticalManifold k Δ tildeGamma ηBar tildeJ v K ↔
      (∀ i : Fin p, 2 * v i + tildeGamma i ≠ 0) ∧
      ∀ i : Fin p, multiPopPsi k Δ tildeGamma ηBar tildeJ i v + (if i = k then K else 0) = 0 :=
  Iff.rfl

/-- Reduced differential-algebraic slow subsystem on `S_0` (`eq:RSmeanFieldExtppop`,
`ade_excitability.tex`, lines 990–996). -/
def IsMultiPopReducedDAESol {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ → ℝ) (K Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    (∀ i : Fin p, 2 * v i τ + tildeGamma i ≠ 0) ∧
    (∀ i : Fin p,
      multiPopPsi k Δ tildeGamma ηBar tildeJ i (fun j ↦ v j τ) +
        (if i = k then K τ else 0) = 0) ∧
    HasDerivAt K (Q τ) τ ∧
    HasDerivAt Q (-(K τ - ηBar k)) τ

/-- Unfolding lemma for `IsMultiPopReducedDAESol`. -/
theorem isMultiPopReducedDAESol_iff {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ → ℝ) (K Q : ℝ → ℝ) (S : Set ℝ) :
    IsMultiPopReducedDAESol k Δ tildeGamma ηBar tildeJ v K Q S ↔
      ∀ τ ∈ S,
        (∀ i : Fin p, 2 * v i τ + tildeGamma i ≠ 0) ∧
        (∀ i : Fin p,
          multiPopPsi k Δ tildeGamma ηBar tildeJ i (fun j ↦ v j τ) +
            (if i = k then K τ else 0) = 0) ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar k)) τ :=
  Iff.rfl

/-- Chain rule along a differentiable curve `τ ↦ v · τ` for `multiPopPsi k ... i`. -/
theorem hasDerivAt_multiPopPsi_comp {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (i : Fin p)
    {v : Fin p → ℝ → ℝ} {v' : Fin p → ℝ} {τ : ℝ}
    (hv_ne : ∀ j : Fin p, 2 * v j τ + tildeGamma j ≠ 0)
    (hdv : ∀ j : Fin p, HasDerivAt (v j) (v' j) τ) :
    HasDerivAt (fun u ↦ multiPopPsi k Δ tildeGamma ηBar tildeJ i (fun j ↦ v j u))
      (∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ i j (fun m ↦ v m τ) * v' j) τ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hvi_ne := hv_ne i
  have hdvi := hdv i
  have hu_i : HasDerivAt (fun u ↦ 2 * v i u + tildeGamma i) (2 * v' i) τ := by
    simpa using (hdvi.const_mul (2 : ℝ)).add_const (tildeGamma i)
  have hsq_i : HasDerivAt (fun u ↦ (v i u) ^ 2) (2 * v i τ * v' i) τ := by
    convert (hasDerivAt_pow 2 (v i τ)).comp τ hdvi using 1
    · rfl
    · ring
  have hu2_i : HasDerivAt (fun u ↦ (2 * v i u + tildeGamma i) ^ 2)
      (2 * (2 * v i τ + tildeGamma i) * (2 * v' i)) τ := by
    convert (hasDerivAt_pow 2 (2 * v i τ + tildeGamma i)).comp τ hu_i using 1
    · rfl
    · ring
  have hinv2_i := (hu2_i.inv (pow_ne_zero 2 hvi_ne)).const_mul ((Δ i) ^ 2)
  have hdiag_part := (hsq_i.sub hinv2_i).add_const (if i = k then (0 : ℝ) else ηBar i)
  have hsum_part : HasDerivAt
      (fun u ↦ ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * v j u + tildeGamma j)))
      (∑ j : Fin p,
        (tildeJ i j * Δ j / Real.pi) * (-(2 * v' j) / (2 * v j τ + tildeGamma j) ^ 2)) τ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hvj_ne := hv_ne j
    have hu_j : HasDerivAt (fun u ↦ 2 * v j u + tildeGamma j) (2 * v' j) τ := by
      simpa using ((hdv j).const_mul (2 : ℝ)).add_const (tildeGamma j)
    have hinv_j := (hu_j.inv hvj_ne).const_mul (tildeJ i j * Δ j / Real.pi)
    convert hinv_j using 1
    ext u
    simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  convert hdiag_part.sub hsum_part using 1
  · ext u
    simp only [multiPopPsi_apply, Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]
  · have hite : (∑ j : Fin p,
        (if j = i then 2 * v i τ + 4 * (Δ i) ^ 2 / (2 * v i τ + tildeGamma i) ^ 3 else 0) *
          v' j) =
        (2 * v i τ + 4 * (Δ i) ^ 2 / (2 * v i τ + tildeGamma i) ^ 3) * v' i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp only [multiPopPsiPartial_apply, add_mul, Finset.sum_add_distrib, hite, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · field_simp [hvi_ne]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvj_ne := hv_ne j
      field_simp [hpi, hvj_ne]

/-- Differentiating the critical manifold constraint `Ψ_i(v(τ)) + K(τ) δ_{ik} = 0` along a
differentiable trajectory on `S_0` yields `∑_j ∂_{v_j} Ψ_i v'_j = 0` for `i ≠ k` and
`-(∑_j ∂_{v_j} Ψ_k v'_j) = Q(τ)` for `i = k`. -/
theorem multiPop_reduced_constraint_deriv {p : ℕ} (k : Fin p)
    (Δ tildeGamma ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    {v : Fin p → ℝ → ℝ} {v' : Fin p → ℝ} {K Q : ℝ → ℝ} {τ : ℝ}
    (hv_ne : ∀ j : Fin p, 2 * v j τ + tildeGamma j ≠ 0)
    (hdv : ∀ j : Fin p, HasDerivAt (v j) (v' j) τ)
    (hdK : HasDerivAt K (Q τ) τ) :
    (∀ i : Fin p, i ≠ k →
      (∀ᶠ u in nhds τ,
        multiPopPsi k Δ tildeGamma ηBar tildeJ i (fun j ↦ v j u) +
          (if i = k then K u else 0) = 0) →
      ∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ i j (fun m ↦ v m τ) * v' j = 0) ∧
    ((∀ᶠ u in nhds τ,
        multiPopPsi k Δ tildeGamma ηBar tildeJ k (fun j ↦ v j u) + K u = 0) →
      -(∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ k j (fun m ↦ v m τ) * v' j) = Q τ) := by
  refine ⟨?_, ?_⟩
  · intro i hik hconst
    have hpsi := hasDerivAt_multiPopPsi_comp k Δ tildeGamma ηBar tildeJ i hv_ne hdv
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhds τ]
        fun u ↦ multiPopPsi k Δ tildeGamma ηBar tildeJ i (fun j ↦ v j u) := by
      filter_upwards [hconst] with u hu
      simpa [hik] using hu.symm
    have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 τ := hasDerivAt_const τ (0 : ℝ)
    exact (hpsi.congr_of_eventuallyEq hev).unique hzero
  · intro hconst
    have hsum := (hasDerivAt_multiPopPsi_comp k Δ tildeGamma ηBar tildeJ k hv_ne hdv).add hdK
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhds τ]
        fun u ↦ multiPopPsi k Δ tildeGamma ηBar tildeJ k (fun j ↦ v j u) + K u := by
      filter_upwards [hconst] with u hu
      exact hu.symm
    have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 τ := hasDerivAt_const τ (0 : ℝ)
    have heq := (hsum.congr_of_eventuallyEq hev).unique hzero
    linarith

/-- Decoupled-row reduction (`eq:RSbismeanFieldExtppop`, `ade_excitability.tex`, line 1003): when
row `k` has no off-diagonal synaptic coupling (`tildeJ k j = 0` for `j ≠ k`), the differentiated
`k`-th constraint reduces directly to `-(∂_{v_k} Ψ_k(v)) * v'_k = Q(τ)`. -/
theorem multiPop_reduced_decoupled_row_eq {p : ℕ} (k : Fin p)
    (Δ tildeGamma ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    (hdec : ∀ j : Fin p, j ≠ k → tildeJ k j = 0)
    {v : Fin p → ℝ → ℝ} {v' : Fin p → ℝ} {K Q : ℝ → ℝ} {τ : ℝ}
    (hv_ne : ∀ j : Fin p, 2 * v j τ + tildeGamma j ≠ 0)
    (hdv : ∀ j : Fin p, HasDerivAt (v j) (v' j) τ)
    (hdK : HasDerivAt K (Q τ) τ)
    (hconst : ∀ᶠ u in nhds τ,
      multiPopPsi k Δ tildeGamma ηBar tildeJ k (fun j ↦ v j u) + K u = 0) :
    -(multiPopPsiPartial Δ tildeGamma tildeJ k k (fun m ↦ v m τ)) * v' k = Q τ := by
  have hraw :=
    (multiPop_reduced_constraint_deriv k Δ tildeGamma ηBar tildeJ hv_ne hdv hdK).2 hconst
  have hcollapse :
      (∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ k j (fun m ↦ v m τ) * v' j) =
      multiPopPsiPartial Δ tildeGamma tildeJ k k (fun m ↦ v m τ) * v' k := by
    refine Finset.sum_eq_single k ?_ ?_
    · intro j _ hjk
      simp [multiPopPsiPartial_apply, hjk, hdec j hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hcollapse] at hraw
  linarith

/-- General coupled Schur-complement reduction: when the `(p - 1)` off-diagonal velocities satisfy
`v'_j = c_j * v'_k` (with `c_k = 1`), the differentiated `k`-th constraint reduces to
`-(∂_{v_k} Ψ_k + ∑_{j ≠ k} ∂_{v_j} Ψ_k * c_j) * v'_k = Q(τ)`. -/
theorem multiPop_reduced_schur_deriv {p : ℕ} (k : Fin p)
    (Δ tildeGamma ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    {v : Fin p → ℝ → ℝ} {v' c : Fin p → ℝ} {K Q : ℝ → ℝ} {τ : ℝ}
    (hck : c k = 1)
    (hrel : ∀ j : Fin p, v' j = c j * v' k)
    (hv_ne : ∀ j : Fin p, 2 * v j τ + tildeGamma j ≠ 0)
    (hdv : ∀ j : Fin p, HasDerivAt (v j) (v' j) τ)
    (hdK : HasDerivAt K (Q τ) τ)
    (hconst : ∀ᶠ u in nhds τ,
      multiPopPsi k Δ tildeGamma ηBar tildeJ k (fun j ↦ v j u) + K u = 0) :
    -(multiPopPsiPartial Δ tildeGamma tildeJ k k (fun m ↦ v m τ) +
        ∑ j ∈ Finset.univ.erase k,
          multiPopPsiPartial Δ tildeGamma tildeJ k j (fun m ↦ v m τ) * c j) * v' k = Q τ := by
  have hraw :=
    (multiPop_reduced_constraint_deriv k Δ tildeGamma ηBar tildeJ hv_ne hdv hdK).2 hconst
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ multiPopPsiPartial Δ tildeGamma tildeJ k j (fun m ↦ v m τ) * v' j)
    (Finset.mem_univ k)
  have hfactor :
      (∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ k j (fun m ↦ v m τ) * v' j) =
      (multiPopPsiPartial Δ tildeGamma tildeJ k k (fun m ↦ v m τ) +
        ∑ j ∈ Finset.univ.erase k,
          multiPopPsiPartial Δ tildeGamma tildeJ k j (fun m ↦ v m τ) * c j) * v' k := by
    rw [← hsplit, hrel k, hck, one_mul, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrel j]
    ring
  rw [hfactor] at hraw
  linarith

/-! ### Section 5: Sparse QIF Network and Heuristic Mean-Field Slow-Fast System -/

/-- Bounded integer in-degree `γ_i = ⌊k_i⌋ χ_{[0, 2M]}(k_i)` of a neuron in the sparse QIF network
(`ade_excitability.tex`, line 1113). -/
@[expose] def sparseDegree (M : ℕ) (k : ℝ) : ℤ :=
  if 0 ≤ k ∧ k ≤ 2 * (M : ℝ) then Int.floor k else 0

/-- Unfolding lemma for `sparseDegree`. -/
theorem sparseDegree_def (M : ℕ) :
    sparseDegree M = fun k ↦ if 0 ≤ k ∧ k ≤ 2 * (M : ℝ) then Int.floor k else 0 :=
  rfl

/-- Evaluation lemma for `sparseDegree`. -/
@[simp]
theorem sparseDegree_apply (M : ℕ) (k : ℝ) :
    sparseDegree M k = if 0 ≤ k ∧ k ≤ 2 * (M : ℝ) then Int.floor k else 0 :=
  rfl

/-- `sparseDegree M k` always lies in `[0, 2M]`. -/
theorem sparseDegree_bounds (M : ℕ) (k : ℝ) :
    0 ≤ sparseDegree M k ∧ sparseDegree M k ≤ 2 * (M : ℤ) := by
  simp only [sparseDegree_apply]
  split_ifs with hk
  · refine ⟨Int.floor_nonneg.mpr hk.1, Int.floor_le_iff.mpr ?_⟩
    push_cast
    linarith [hk.2]
  · exact ⟨le_rfl, by positivity⟩

/-- Binary sparse adjacency matrix `W ∈ {0, 1}^{N × N}` whose `i`-th row has exactly
`sparseDegree M (k i)` ones (`ade_excitability.tex`, lines 1108–1125). -/
def IsBinarySparseAdjacency {N : ℕ} (M : ℕ) (W : Matrix (Fin N) (Fin N) ℝ)
    (k : Fin N → ℝ) : Prop :=
  (∀ i j : Fin N, W i j = 0 ∨ W i j = 1) ∧
  ∀ i : Fin N, ∑ j : Fin N, W i j = (sparseDegree M (k i) : ℝ)

/-- Unfolding lemma for `IsBinarySparseAdjacency`. -/
theorem isBinarySparseAdjacency_iff {N : ℕ} (M : ℕ) (W : Matrix (Fin N) (Fin N) ℝ)
    (k : Fin N → ℝ) :
    IsBinarySparseAdjacency M W k ↔
      (∀ i j : Fin N, W i j = 0 ∨ W i j = 1) ∧
      ∀ i : Fin N, ∑ j : Fin N, W i j = (sparseDegree M (k i) : ℝ) :=
  Iff.rfl

/-- Every row sum of a binary sparse adjacency matrix lies in `[0, 2M]`. -/
theorem sparseAdjacency_row_sum_bounds {N : ℕ} {M : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {k : Fin N → ℝ} (hW : IsBinarySparseAdjacency M W k) (i : Fin N) :
    0 ≤ ∑ j : Fin N, W i j ∧ ∑ j : Fin N, W i j ≤ 2 * (M : ℝ) := by
  rw [hW.2 i]
  obtain ⟨hlo, hhi⟩ := sparseDegree_bounds M (k i)
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Solution predicate on `S` between spike resets for the sparse QIF network (`eq:SparseNetw`,
`ade_excitability.tex`, lines 1101–1131) with `I(t) = A * √M * sin (ε * t)`. -/
def IsSparseQIFNetworkSol {N : ℕ} (M : ℕ) (J τ_s A ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ)
    (V s : Fin N → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin N,
    HasDerivAt (V i)
      ((V i t) ^ 2 + η i + slowForcing (A * Real.sqrt M) ε t +
        (J / ((N : ℝ) * Real.sqrt M)) * ∑ j : Fin N, W i j * s j t) t ∧
    HasDerivAt (s i) (-(s i t) / τ_s) t

/-- Unfolding lemma for `IsSparseQIFNetworkSol`. -/
theorem isSparseQIFNetworkSol_iff {N : ℕ} (M : ℕ) (J τ_s A ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ)
    (V s : Fin N → ℝ → ℝ) (S : Set ℝ) :
    IsSparseQIFNetworkSol M J τ_s A ε W η V s S ↔
      ∀ t ∈ S, ∀ i : Fin N,
        HasDerivAt (V i)
          ((V i t) ^ 2 + η i + slowForcing (A * Real.sqrt M) ε t +
            (J / ((N : ℝ) * Real.sqrt M)) * ∑ j : Fin N, W i j * s j t) t ∧
        HasDerivAt (s i) (-(s i t) / τ_s) t :=
  Iff.rfl

/-- Solution predicate on `S` in slow time `τ` for the heuristic approximate mean-field system
(`eq:approxmeanField`, `ade_excitability.tex`, lines 1139–1147). -/
def IsSparseApproxMeanFieldSol (M Δ Δ_γ J τ_s ηBar ε : ℝ)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    HasDerivAt r ((Δ / Real.pi + 2 * r τ * v τ + J * Δ_γ * s τ / Real.pi) / ε) τ ∧
    HasDerivAt v ((v τ ^ 2 + Real.sqrt M * (K τ + J * s τ) - (Real.pi * r τ) ^ 2) / ε) τ ∧
    HasDerivAt s (((-s τ + r τ) / τ_s) / ε) τ ∧
    HasDerivAt K (Q τ) τ ∧
    HasDerivAt Q (-(K τ - ηBar)) τ

/-- Unfolding lemma for `IsSparseApproxMeanFieldSol`. -/
theorem isSparseApproxMeanFieldSol_iff (M Δ Δ_γ J τ_s ηBar ε : ℝ)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) :
    IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q S ↔
      ∀ τ ∈ S,
        HasDerivAt r ((Δ / Real.pi + 2 * r τ * v τ + J * Δ_γ * s τ / Real.pi) / ε) τ ∧
        HasDerivAt v ((v τ ^ 2 + Real.sqrt M * (K τ + J * s τ) - (Real.pi * r τ) ^ 2) / ε) τ ∧
        HasDerivAt s (((-s τ + r τ) / τ_s) / ε) τ ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar)) τ :=
  Iff.rfl

/-- Fast-time rescaling (`τ = ε * t`, `ε ≠ 0`) embeds `eq:approxmeanField` with sinusoidal forcing
`K(ε * t) = ηBar + A * sin(ε * t)` into the generalized mean-field form `eq:meanFieldGen` with
`tildeGamma = J * Δ_γ / π` and `tildeJ = √M * J` (`ade_excitability.tex`, lines 1092–1094) when
`0 < M` and `τ_s ≠ 0`, together with the multiplicative synaptic form `τ_s * s' = -s + r`. -/
theorem isReducedGeneralQIFSol_of_sparseApprox {M Δ Δ_γ J τ_s ηBar A ε : ℝ}
    (hε : ε ≠ 0) (hM : 0 < M) (hτ : τ_s ≠ 0)
    {r v s K Q : ℝ → ℝ}
    (h : IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q Set.univ)
    (hK : ∀ t : ℝ, K (ε * t) = ηBar + slowForcing A ε t) :
    IsReducedGeneralQIFSol Δ (J * Δ_γ / Real.pi) (Real.sqrt M * J) τ_s
        (Real.sqrt M * ηBar) (Real.sqrt M * A) ε
        (fun t ↦ r (ε * t)) (fun t ↦ v (ε * t)) (fun t ↦ s (ε * t)) Set.univ ∧
      0 < Real.sqrt M ∧
      ∀ t : ℝ, ∃ s' : ℝ,
        HasDerivAt (fun u ↦ s (ε * u)) s' t ∧ τ_s * s' = -s (ε * t) + r (ε * t) := by
  have hsq_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsol : IsReducedGeneralQIFSol Δ (J * Δ_γ / Real.pi) (Real.sqrt M * J) τ_s
      (Real.sqrt M * ηBar) (Real.sqrt M * A) ε
      (fun t ↦ r (ε * t)) (fun t ↦ v (ε * t)) (fun t ↦ s (ε * t)) Set.univ := by
    intro t _
    obtain ⟨hdr, hdv, hds, _, _⟩ := h (ε * t) trivial
    have hlin : HasDerivAt (fun u : ℝ ↦ ε * u) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    refine ⟨?_, ?_, ?_⟩
    · have hr : HasDerivAt (fun u : ℝ ↦ r (ε * u))
          (((Δ / Real.pi + 2 * r (ε * t) * v (ε * t) +
              J * Δ_γ * s (ε * t) / Real.pi) / ε) * ε) t := by
        simpa [Function.comp_def] using hdr.comp t hlin
      convert hr using 1
      field_simp [hε]
    · have hv : HasDerivAt (fun u : ℝ ↦ v (ε * u))
          (((v (ε * t) ^ 2 + Real.sqrt M * (K (ε * t) + J * s (ε * t)) -
              (Real.pi * r (ε * t)) ^ 2) / ε) * ε) t := by
        simpa [Function.comp_def] using hdv.comp t hlin
      convert hv using 1
      rw [hK t]
      simp only [slowForcing_apply]
      field_simp [hε]
      ring
    · have hs : HasDerivAt (fun u : ℝ ↦ s (ε * u))
          ((((-s (ε * t) + r (ε * t)) / τ_s) / ε) * ε) t := by
        simpa [Function.comp_def] using hds.comp t hlin
      convert hs using 1
      field_simp [hε]
  refine ⟨hsol, hsq_pos, fun t ↦ ?_⟩
  exact ⟨_, (hsol t trivial).2.2, mul_div_cancel₀ _ hτ⟩

/-- Critical manifold function `K = sparseMprPsi M Δ Δ_γ J v` for the heuristic sparse mean-field
system (`eq:approxmeanField`, `ade_excitability.tex`, line 1164). -/
@[expose] def sparseMprPsi (M Δ Δ_γ J v : ℝ) : ℝ :=
  -((v ^ 2 - Δ ^ 2 / (2 * v + J * Δ_γ / Real.pi) ^ 2) / Real.sqrt M -
    J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi)))

/-- Unfolding lemma for `sparseMprPsi`. -/
theorem sparseMprPsi_def (M Δ Δ_γ J : ℝ) :
    sparseMprPsi M Δ Δ_γ J =
      fun v ↦ -((v ^ 2 - Δ ^ 2 / (2 * v + J * Δ_γ / Real.pi) ^ 2) / Real.sqrt M -
        J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi))) :=
  rfl

/-- Evaluation lemma for `sparseMprPsi`. -/
@[simp]
theorem sparseMprPsi_apply (M Δ Δ_γ J v : ℝ) :
    sparseMprPsi M Δ Δ_γ J v =
      -((v ^ 2 - Δ ^ 2 / (2 * v + J * Δ_γ / Real.pi) ^ 2) / Real.sqrt M -
        J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi))) :=
  rfl

/-- Scaling identity relating `sparseMprPsi` to `generalMprPsi` for `0 < M`. -/
theorem sparseMprPsi_eq_neg_generalMprPsi_div {M Δ Δ_γ J v : ℝ} (hM : 0 < M) :
    sparseMprPsi M Δ Δ_γ J v =
      -generalMprPsi Δ (J * Δ_γ / Real.pi) (Real.sqrt M * J) v / Real.sqrt M := by
  have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  simp only [sparseMprPsi_apply, generalMprPsi_apply]
  field_simp [hsq]

/-- Algebraic characterization of the critical manifold `S_0` of `eq:approxmeanField` when `ε = 0`,
`τ_s ≠ 0`, `0 < M`, and `2 * v + J * Δ_γ / π ≠ 0`. -/
theorem sparse_critical_algebraic_iff {M Δ Δ_γ J τ_s r v s K : ℝ}
    (hτ : τ_s ≠ 0) (hM : 0 < M) (hv : 2 * v + J * Δ_γ / Real.pi ≠ 0) :
    (Δ / Real.pi + 2 * r * v + J * Δ_γ * s / Real.pi = 0 ∧
      v ^ 2 + Real.sqrt M * (K + J * s) - (Real.pi * r) ^ 2 = 0 ∧
      (-s + r) / τ_s = 0) ↔
    (s = r ∧ r = -Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi)) ∧
      K - sparseMprPsi M Δ Δ_γ J v = 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  constructor
  · rintro ⟨hr_eq, hv_eq, hs_eq⟩
    have hsr : s = r := by
      have hnum : -s + r = 0 := (div_eq_zero_iff.mp hs_eq).resolve_right hτ
      linarith
    have hr : r = -Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi)) := by
      have h1 : (2 * v + J * Δ_γ / Real.pi) * r = -Δ / Real.pi := by
        calc
          (2 * v + J * Δ_γ / Real.pi) * r =
              (Δ / Real.pi + 2 * r * v + J * Δ_γ * s / Real.pi) - Δ / Real.pi := by
                rw [hsr]; ring
          _ = 0 - Δ / Real.pi := by rw [hr_eq]
          _ = -Δ / Real.pi := by ring
      calc
        r = ((2 * v + J * Δ_γ / Real.pi) * r) / (2 * v + J * Δ_γ / Real.pi) :=
          (mul_div_cancel_left₀ r hv).symm
        _ = (-Δ / Real.pi) / (2 * v + J * Δ_γ / Real.pi) := by rw [h1]
        _ = -Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi)) := by field_simp [hpi, hv]
    refine ⟨hsr, hr, ?_⟩
    rw [sparseMprPsi_apply]
    rw [hsr, hr] at hv_eq
    field_simp [hpi, hsq, hv] at hv_eq ⊢
    linear_combination hv_eq
  · rintro ⟨hsr, hr, hK⟩
    have hr' : r = -Δ / (Real.pi * v * 2 + J * Δ_γ) := by
      rw [hr]
      congr 1
      field_simp [hpi]
    have hden' : Real.pi * 2 * v + J * Δ_γ ≠ 0 := by
      intro h0
      apply hv
      field_simp [hpi]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hsr, hr']
      field_simp [hpi, hden']
      ring
    · rw [sparseMprPsi_apply] at hK
      rw [hsr, hr]
      field_simp [hpi, hsq, hv] at hK ⊢
      linear_combination hK
    · rw [hsr]
      simp

/-- First derivative `sparseMprPsiDeriv` with respect to `v`. -/
@[expose] def sparseMprPsiDeriv (M Δ Δ_γ J v : ℝ) : ℝ :=
  -(2 * v) / Real.sqrt M -
    4 * Δ ^ 2 / (Real.sqrt M * (2 * v + J * Δ_γ / Real.pi) ^ 3) -
    2 * J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi) ^ 2)

/-- Unfolding lemma for `sparseMprPsiDeriv`. -/
theorem sparseMprPsiDeriv_def (M Δ Δ_γ J : ℝ) :
    sparseMprPsiDeriv M Δ Δ_γ J =
      fun v ↦ -(2 * v) / Real.sqrt M -
        4 * Δ ^ 2 / (Real.sqrt M * (2 * v + J * Δ_γ / Real.pi) ^ 3) -
        2 * J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi) ^ 2) :=
  rfl

/-- Evaluation lemma for `sparseMprPsiDeriv`. -/
@[simp]
theorem sparseMprPsiDeriv_apply (M Δ Δ_γ J v : ℝ) :
    sparseMprPsiDeriv M Δ Δ_γ J v =
      -(2 * v) / Real.sqrt M -
        4 * Δ ^ 2 / (Real.sqrt M * (2 * v + J * Δ_γ / Real.pi) ^ 3) -
        2 * J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi) ^ 2) :=
  rfl

/-- Second derivative `sparseMprPsiSecondDeriv` with respect to `v`. -/
@[expose] def sparseMprPsiSecondDeriv (M Δ Δ_γ J v : ℝ) : ℝ :=
  -2 / Real.sqrt M +
    24 * Δ ^ 2 / (Real.sqrt M * (2 * v + J * Δ_γ / Real.pi) ^ 4) +
    8 * J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi) ^ 3)

/-- Unfolding lemma for `sparseMprPsiSecondDeriv`. -/
theorem sparseMprPsiSecondDeriv_def (M Δ Δ_γ J : ℝ) :
    sparseMprPsiSecondDeriv M Δ Δ_γ J =
      fun v ↦ -2 / Real.sqrt M +
        24 * Δ ^ 2 / (Real.sqrt M * (2 * v + J * Δ_γ / Real.pi) ^ 4) +
        8 * J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi) ^ 3) :=
  rfl

/-- Evaluation lemma for `sparseMprPsiSecondDeriv`. -/
@[simp]
theorem sparseMprPsiSecondDeriv_apply (M Δ Δ_γ J v : ℝ) :
    sparseMprPsiSecondDeriv M Δ Δ_γ J v =
      -2 / Real.sqrt M +
        24 * Δ ^ 2 / (Real.sqrt M * (2 * v + J * Δ_γ / Real.pi) ^ 4) +
        8 * J * Δ / (Real.pi * (2 * v + J * Δ_γ / Real.pi) ^ 3) :=
  rfl

/-- First derivative relation for `sparseMprPsi` when `0 < M` and `2 * v + J * Δ_γ / π ≠ 0`. -/
theorem hasDerivAt_sparseMprPsi {M Δ Δ_γ J v : ℝ}
    (hM : 0 < M) (hv : 2 * v + J * Δ_γ / Real.pi ≠ 0) :
    HasDerivAt (sparseMprPsi M Δ Δ_γ J) (sparseMprPsiDeriv M Δ Δ_γ J v) v := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hd := ((hasDerivAt_generalMprPsi (Δ := Δ) (tildeGamma := J * Δ_γ / Real.pi)
    (tildeJ := Real.sqrt M * J) hv).neg).div_const (Real.sqrt M)
  convert hd using 1
  · ext x
    exact sparseMprPsi_eq_neg_generalMprPsi_div hM
  · simp only [sparseMprPsiDeriv_apply, generalMprPsiDeriv_apply]
    field_simp [hpi, hsq, hv]
    ring

/-- Second derivative relation for `sparseMprPsiDeriv` when `0 < M` and
`2 * v + J * Δ_γ / π ≠ 0`. -/
theorem hasDerivAt_sparseMprPsiDeriv {M Δ Δ_γ J v : ℝ}
    (hM : 0 < M) (hv : 2 * v + J * Δ_γ / Real.pi ≠ 0) :
    HasDerivAt (sparseMprPsiDeriv M Δ Δ_γ J) (sparseMprPsiSecondDeriv M Δ Δ_γ J v) v := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hd := ((hasDerivAt_generalMprPsiDeriv (Δ := Δ) (tildeGamma := J * Δ_γ / Real.pi)
    (tildeJ := Real.sqrt M * J) hv).neg).div_const (Real.sqrt M)
  convert hd using 1
  · ext x
    simp only [Pi.neg_apply, sparseMprPsiDeriv_apply, generalMprPsiDeriv_apply]
    field_simp [hpi, hsq]
    ring
  · simp only [sparseMprPsiSecondDeriv_apply, generalMprPsiSecondDeriv_apply]
    field_simp [hpi, hsq, hv]
    ring

/-- Determinant of the Jacobian matrix of the desingularised reduced system of `eq:approxmeanField`
at a folded singularity `(v_star, 0)`. -/
theorem sparse_folded_singularity_jacobian_det (M Δ Δ_γ J ηBar v_star : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (0 : ℝ)
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => sparseMprPsiSecondDeriv M Δ Δ_γ J v_star *
          (ηBar - sparseMprPsi M Δ Δ_γ J v_star)
      | ⟨1, _⟩, ⟨1, _⟩ => 0) =
      -(sparseMprPsiSecondDeriv M Δ Δ_γ J v_star *
        (ηBar - sparseMprPsi M Δ Δ_γ J v_star)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

end

end

end Papers.arxiv_2203_08634
