module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Sobolev Space `H¹(0, 1)` and Cosine Orthonormal Eigenbasis

This module formalizes the Hilbert-space Sobolev spectral truncation bound and the `H¹(0, 1)`
singular-value and eigenbasis theorem from Felix Bartel, *Error Guarantees for Least Squares
Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436`, Subsection 4.1),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.sobolev_spectral_truncation_bound`,
  `Papers.arxiv_2204_04436.sobolev_bestApprox_truncation_bound`: spectral truncation bound.
* `Papers.arxiv_2204_04436.SobolevH1Unit`, `Papers.arxiv_2204_04436.sobolevH1GramOp`,
  `Papers.arxiv_2204_04436.isCompactOperator_sobolevH1ToL2`,
  `Papers.arxiv_2204_04436.isCompactOperator_sobolevH1GramOp`,
  `Papers.arxiv_2204_04436.sobolevH1GramOp_isSymmetric`: weak-derivative Hilbert space
  `H¹(0, 1)` via `TauCeti.W1p` and self-adjoint compact Gram operator `W = Id* ∘ Id`.
* `Papers.arxiv_2204_04436.σH1Sq`, `σH1Sq_def`, `Papers.arxiv_2204_04436.etaH1`,
  `Papers.arxiv_2204_04436.etaH1HilbertBasisL2`,
  `Papers.arxiv_2204_04436.etaH1HilbertBasisSobolev`,
  `Papers.arxiv_2204_04436.sobolevH1GramOp_eigenpair_iff`,
  `Papers.arxiv_2204_04436.h1_embedding_singular_values_and_basis`,
  `Papers.arxiv_2204_04436.h1_spectral_truncation_bound`: singular values, complete `L₂`- and
  `H¹`-orthonormal cosine eigenbasis, and `H¹` spectral truncation bound.

## Source correspondence

* `paper_expand.tex`: Subsection `\ref{subs:hs}`, `\eqref{eq:R}`,
  and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Sobolev Inner Products and Spectral Truncation Bound -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
def unitOpenInterval : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

@[simp]
theorem unitOpenInterval_coe : (unitOpenInterval : Set ℝ) = Set.Ioo (0 : ℝ) 1 := by rfl

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (unitOpenInterval : Set ℝ)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by rfl

local instance instFactOneLeTwoENNReal : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

private lemma lp_L2_eq_of_ae_eq {u v : Lp ℝ 2 unitIntervalMeasure}
    (h : (u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (v : ℝ → ℝ)) : u = v := by
  apply ext_inner_right ℝ
  intro w
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma norm_sum_sq_of_pairwise_orthog
    {𝕜 : Type*} [RCLike 𝕜] {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    {ι : Type*} (s : Finset ι) (v : ι → L)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : ⟪v a, ∑ i ∈ s, v i⟫_𝕜 = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        hv a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
      ih (fun i hi j hj hij ↦
        hv i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Spectral truncation error bound for a Hilbert space `H` continuously embedded in `L`:
if `e` is a Hilbert basis of `H` whose images `ι (e k)` are pairwise orthogonal in `L` with
`⟪ι (e k), ι (e l)⟫ = σ k ^ 2 * δ_{k,l}` for a positive antitone sequence `σ`, and
`η k = (σ k)⁻¹ • ι (e k)` is the normalized `L`-orthonormal system, then truncating at `m` modes
yields squared `L`-error equal to `∑' k, (‖⟪e (k + m), f⟫‖ * σ (k + m)) ^ 2` and bounded by
`‖f‖ ^ 2 * σ m ^ 2`. -/
theorem sobolev_spectral_truncation_bound
    {𝕜 : Type*} [RCLike 𝕜]
    {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    (ι : H →L[𝕜] L) (e : HilbertBasis ℕ 𝕜 H) (σ : ℕ → ℝ)
    (hσ_pos : ∀ k, 0 < σ k) (hσ_anti : Antitone σ)
    (h_orth : ∀ k l, ⟪ι (e k), ι (e l)⟫_𝕜 = if k = l then ((σ k : 𝕜) ^ 2) else 0)
    (f : H) (m : ℕ) :
    let η : ℕ → L := fun k ↦ ((σ k : 𝕜))⁻¹ • ι (e k)
    ‖ι f - ∑ k ∈ Finset.range m, ⟪η k, ι f⟫_𝕜 • η k‖ ^ 2 =
        (∑' k : ℕ, (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2) ∧
      ‖ι f - ∑ k ∈ Finset.range m, ⟪η k, ι f⟫_𝕜 • η k‖ ^ 2 ≤ ‖f‖ ^ 2 * σ m ^ 2 := by
  intro η
  have h_hasSum_H : HasSum (fun k : ℕ ↦ ⟪e k, f⟫_𝕜 • e k) f := by
    simpa [e.repr_apply_apply] using e.hasSum_repr f
  have h_hasSum_L : HasSum (fun k : ℕ ↦ ⟪e k, f⟫_𝕜 • ι (e k)) (ι f) := by
    simpa only [map_smul] using h_hasSum_H.mapL ι
  have h_proj_term : ∀ k : ℕ, ⟪η k, ι f⟫_𝕜 • η k = ⟪e k, f⟫_𝕜 • ι (e k) := by
    intro k
    have h_inner_sum : HasSum (fun l : ℕ ↦ ⟪η k, ⟪e l, f⟫_𝕜 • ι (e l)⟫_𝕜) ⟪η k, ι f⟫_𝕜 := by
      simpa only [innerSL_apply_apply] using (innerSL 𝕜 (η k)).hasSum h_hasSum_L
    have h_single : (fun l : ℕ ↦ ⟪η k, ⟪e l, f⟫_𝕜 • ι (e l)⟫_𝕜) =
        fun l : ℕ ↦ if l = k then ⟪e k, f⟫_𝕜 * (σ k : 𝕜) else 0 := by
      ext l
      simp only [η, inner_smul_left, inner_smul_right, h_orth k l, map_inv₀, RCLike.conj_ofReal]
      by_cases hlk : l = k
      · subst hlk
        have hσne : (σ l : 𝕜) ≠ 0 := by exact_mod_cast (hσ_pos l).ne'
        simp only [↓reduceIte]
        field_simp [hσne]
      · have hkl : k ≠ l := Ne.symm hlk
        simp [hlk, hkl]
    rw [h_single] at h_inner_sum
    have h_inner_eq : ⟪η k, ι f⟫_𝕜 = ⟪e k, f⟫_𝕜 * (σ k : 𝕜) :=
      h_inner_sum.unique (hasSum_ite_eq k (⟪e k, f⟫_𝕜 * (σ k : 𝕜)))
    have hσne : (σ k : 𝕜) ≠ 0 := by exact_mod_cast (hσ_pos k).ne'
    simp [η, h_inner_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hσne]
  have h_sum_eq : (∑ k ∈ Finset.range m, ⟪η k, ι f⟫_𝕜 • η k) =
      ∑ k ∈ Finset.range m, ⟪e k, f⟫_𝕜 • ι (e k) :=
    Finset.sum_congr rfl fun k _ ↦ h_proj_term k
  rw [h_sum_eq]
  set g : ℕ → L := fun k ↦ ⟪e (k + m), f⟫_𝕜 • ι (e (k + m))
  have h_tail : HasSum g (ι f - ∑ k ∈ Finset.range m, ⟪e k, f⟫_𝕜 • ι (e k)) :=
    (hasSum_nat_add_iff' m).mpr h_hasSum_L
  have h_norm_g : ∀ k : ℕ, ‖g k‖ ^ 2 = (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2 := by
    intro k
    have h_io : ‖ι (e (k + m))‖ ^ 2 = σ (k + m) ^ 2 := by
      have h1 := h_orth (k + m) (k + m)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1
    rw [norm_smul, mul_pow, h_io, mul_pow]
  have h_orth_g : Pairwise fun i j ↦ ⟪g i, g j⟫_𝕜 = 0 := by
    intro i j hij
    simp [g, inner_smul_left, inner_smul_right, h_orth (i + m) (j + m), hij]
  have h_partial_norm : ∀ N : ℕ,
      ‖∑ k ∈ Finset.range N, g k‖ ^ 2 =
        ∑ k ∈ Finset.range N, (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2 := by
    intro N
    rw [norm_sum_sq_of_pairwise_orthog (Finset.range N) g (fun i _ j _ hij ↦ h_orth_g hij)]
    exact Finset.sum_congr rfl fun k _ ↦ h_norm_g k
  have h_parseval : HasSum (fun n : ℕ ↦ ‖⟪e n, f⟫_𝕜‖ ^ 2) (‖f‖ ^ 2) := by
    have h1 := (RCLike.reCLM (K := 𝕜)).hasSum (e.hasSum_inner_mul_inner f f)
    have h2 : (fun b : ℕ ↦ RCLike.reCLM (⟪f, e b⟫_𝕜 * ⟪e b, f⟫_𝕜)) =
        fun n : ℕ ↦ ‖⟪e n, f⟫_𝕜‖ ^ 2 := by
      ext n
      simp only [RCLike.reCLM_apply, ← inner_conj_symm f (e n), RCLike.conj_mul,
        RCLike.re_ofReal_pow]
    have h3 : RCLike.reCLM (⟪f, f⟫_𝕜) = ‖f‖ ^ 2 := by
      simp only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
    rwa [h2, h3] at h1
  have h_coeff_summable : Summable (fun n : ℕ ↦ ‖⟪e n, f⟫_𝕜‖ ^ 2) := h_parseval.summable
  have h_shift_summable : Summable (fun k : ℕ ↦ ‖⟪e (k + m), f⟫_𝕜‖ ^ 2) :=
    (summable_nat_add_iff m).mpr h_coeff_summable
  have h_term_le : ∀ k : ℕ,
      (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2 ≤ ‖⟪e (k + m), f⟫_𝕜‖ ^ 2 * σ m ^ 2 := by
    intro k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hσ_pos (k + m)).le (hσ_anti (Nat.le_add_left m k)) 2) (sq_nonneg _)
  have h_rhs_summable : Summable (fun k : ℕ ↦ (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h_term_le (h_shift_summable.mul_right _)
  have h_tendsto_lhs :
      Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, g k‖ ^ 2) atTop
        (𝓝 (‖ι f - ∑ k ∈ Finset.range m, ⟪e k, f⟫_𝕜 • ι (e k)‖ ^ 2)) :=
    ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp
      h_tail.tendsto_sum_nat
  have h_tendsto_rhs :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2) atTop
        (𝓝 (∑' k : ℕ, (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2)) :=
    h_rhs_summable.hasSum.tendsto_sum_nat
  have h_eq :
      ‖ι f - ∑ k ∈ Finset.range m, ⟪e k, f⟫_𝕜 • ι (e k)‖ ^ 2 =
        ∑' k : ℕ, (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2 :=
    tendsto_nhds_unique h_tendsto_lhs (by simpa only [h_partial_norm] using h_tendsto_rhs)
  refine ⟨h_eq, h_eq.le.trans ?_⟩
  have h_tail_le_norm : (∑' k : ℕ, ‖⟪e (k + m), f⟫_𝕜‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    have h_split := h_coeff_summable.sum_add_tsum_nat_add m
    have h_nonneg : 0 ≤ ∑ i ∈ Finset.range m, ‖⟪e i, f⟫_𝕜‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h_tsum_eq : (∑' n : ℕ, ‖⟪e n, f⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2 := h_parseval.tsum_eq
    linarith
  calc
    (∑' k : ℕ, (‖⟪e (k + m), f⟫_𝕜‖ * σ (k + m)) ^ 2)
      ≤ ∑' k : ℕ, ‖⟪e (k + m), f⟫_𝕜‖ ^ 2 * σ m ^ 2 :=
        h_rhs_summable.tsum_le_tsum h_term_le (h_shift_summable.mul_right _)
    _ = (∑' k : ℕ, ‖⟪e (k + m), f⟫_𝕜‖ ^ 2) * σ m ^ 2 := tsum_mul_right
    _ ≤ ‖f‖ ^ 2 * σ m ^ 2 := mul_le_mul_of_nonneg_right h_tail_le_norm (sq_nonneg _)

/-- Best-approximation form of the spectral truncation bound on `V_m = span {η₀, …, η_{m-1}}`. -/
theorem sobolev_bestApprox_truncation_bound
    {𝕜 : Type*} [RCLike 𝕜]
    {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    (ι : H →L[𝕜] L) (e : HilbertBasis ℕ 𝕜 H) (σ : ℕ → ℝ)
    (hσ_pos : ∀ k, 0 < σ k) (hσ_anti : Antitone σ)
    (h_orth : ∀ k l, ⟪ι (e k), ι (e l)⟫_𝕜 = if k = l then ((σ k : 𝕜) ^ 2) else 0)
    (f : H) (m : ℕ) :
    let η : ℕ → L := fun k ↦ ((σ k : 𝕜))⁻¹ • ι (e k)
    let Vm : Submodule 𝕜 L := Submodule.span 𝕜 (η '' (Finset.range m : Set ℕ))
    (⨅ v : Vm, ‖ι f - (v : L)‖ ^ 2) ≤ ‖f‖ ^ 2 * σ m ^ 2 := by
  intro η Vm
  have hproj_mem : (∑ k ∈ Finset.range m, ⟪η k, ι f⟫_𝕜 • η k) ∈ Vm :=
    Submodule.sum_mem Vm fun k hk ↦
      Submodule.smul_mem Vm _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have h_bdd : BddBelow (Set.range fun v : Vm ↦ ‖ι f - (v : L)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
  exact (ciInf_le h_bdd ⟨_, hproj_mem⟩).trans
    (sobolev_spectral_truncation_bound ι e σ hσ_pos hσ_anti h_orth f m).2

/-! ### Weak-Derivative Sobolev Hilbert Space `H¹(0, 1)` -/

/-- The Hilbert space `H¹(0, 1)` equipped with `⟪u, v⟫_{L₂(0,1)} + ⟪u', v'⟫_{L₂(0,1)}`,
instantiated via `TauCeti.W1p volume unitOpenInterval 2`. -/
noncomputable abbrev SobolevH1Unit := TauCeti.W1p volume unitOpenInterval 2

theorem isComplete_sobolevH1Unit : CompleteSpace SobolevH1Unit :=
  inferInstance

/-- Continuous linear inclusion `Id : H¹(0, 1) → L₂(0, 1)`. -/
noncomputable def sobolevH1ToL2 : SobolevH1Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  TauCeti.W1p.valueL

theorem sobolevH1ToL2_def :
    (sobolevH1ToL2 : SobolevH1Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure) =
      TauCeti.W1p.valueL := by
  rfl

/-- Continuous linear weak-derivative projection `H¹(0, 1) → L₂(0, 1)`. -/
noncomputable def sobolevH1DerivL2 : SobolevH1Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  TauCeti.W1p.gradientL

theorem sobolevH1DerivL2_def :
    (sobolevH1DerivL2 : SobolevH1Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure) =
      TauCeti.W1p.gradientL := by
  rfl

theorem sobolevH1Unit_norm_sq (u : SobolevH1Unit) :
    ‖u‖ ^ 2 = ‖sobolevH1ToL2 u‖ ^ 2 + ‖sobolevH1DerivL2 u‖ ^ 2 := by
  have h := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (mu := volume) (Omega := unitOpenInterval) u
  have hv : TauCeti.W1p.value u = sobolevH1ToL2 u := by
    rw [sobolevH1ToL2_def, TauCeti.W1p.valueL_apply]
  have hg : TauCeti.W1p.gradient u = sobolevH1DerivL2 u := by
    rw [sobolevH1DerivL2_def, TauCeti.W1p.gradientL_apply]
  rw [hv, hg] at h
  exact h

theorem norm_sobolevH1ToL2_le (u : SobolevH1Unit) :
    ‖sobolevH1ToL2 u‖ ≤ ‖u‖ := by
  have hsq : ‖sobolevH1ToL2 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sobolevH1Unit_norm_sq u]
    linarith [sq_nonneg ‖sobolevH1DerivL2 u‖]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

theorem sobolevH1Unit_inner_eq (u v : SobolevH1Unit) :
    ⟪u, v⟫_ℝ = ⟪sobolevH1ToL2 u, sobolevH1ToL2 v⟫_ℝ +
      ⟪sobolevH1DerivL2 u, sobolevH1DerivL2 v⟫_ℝ := by
  have hplus := sobolevH1Unit_norm_sq (u + v)
  have hminus := sobolevH1Unit_norm_sq (u - v)
  rw [map_add, map_add] at hplus
  rw [map_sub, map_sub] at hminus
  have hpol : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : H),
      ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 = 4 * ⟪a, b⟫_ℝ := fun a b ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm b a]
    ring
  have h1 := hpol u v
  have h2 := hpol (sobolevH1ToL2 u) (sobolevH1ToL2 v)
  have h3 := hpol (sobolevH1DerivL2 u) (sobolevH1DerivL2 v)
  linarith

/-- Uniqueness of weak derivatives implies `Id : H¹(0, 1) → L₂(0, 1)` is injective. -/
theorem sobolevH1ToL2_injective : Function.Injective sobolevH1ToL2 := by
  intro u v huv
  refine TauCeti.W1p.ext_value (mu := volume) (Omega := unitOpenInterval) (p := 2) ?_
  rwa [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply]

/-- Weak-derivative relation `HasWeakLineDerivOn` on `(0, 1)` for `u : SobolevH1Unit`. -/
theorem sobolevH1_hasWeakLineDerivOn (u : SobolevH1Unit) :
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (sobolevH1ToL2 u : ℝ → ℝ) (sobolevH1DerivL2 u : ℝ → ℝ) 1 := by
  have h := (TauCeti.W1p.hasWeakFDerivOn (mu := volume) (Omega := unitOpenInterval) (p := 2)
    u).hasWeakLineDerivOn 1
  have hv : TauCeti.W1p.value u = sobolevH1ToL2 u := by
    rw [sobolevH1ToL2_def, TauCeti.W1p.valueL_apply]
  have hg : TauCeti.W1p.gradient u = sobolevH1DerivL2 u := by
    rw [sobolevH1DerivL2_def, TauCeti.W1p.gradientL_apply]
  have h' : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (TauCeti.W1p.value u : ℝ → ℝ) (TauCeti.W1p.gradient u : ℝ → ℝ) 1 := by
    refine h.congr_ae_deriv (.of_forall fun x ↦ ?_)
    simp
  rwa [hv, hg] at h'

private lemma ae_mem_Ioo_unitInterval :
    ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  exact ae_restrict_mem measurableSet_Ioo

private lemma intervalIntegral_congr_ae_unitInterval {f g : ℝ → ℝ}
    (h : f =ᵐ[unitIntervalMeasure] g) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  have h' : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := unitIntervalMeasure_def ▸ h
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo ha.1 hb.2
    have hrest : f =ᵐ[volume.restrict (Set.Ioo a b)] g :=
      ae_restrict_of_ae_restrict_of_subset hsub h'
    exact integral_congr_ae hrest
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a]
    congr 1
    rw [intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hsub : Set.Ioo b a ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hb.1 ha.2
    have hrest : f =ᵐ[volume.restrict (Set.Ioo b a)] g :=
      ae_restrict_of_ae_restrict_of_subset hsub h'
    exact integral_congr_ae hrest

private lemma intervalIntegral_abs_le_sqrt_mul_L2 (f : Lp ℝ 2 unitIntervalMeasure)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, |(f : ℝ → ℝ) x|) ≤ Real.sqrt (b - a) * ‖f‖ := by
  have hint_on : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← unitIntervalMeasure_def]
    exact (MeasureTheory.Lp.memLp f).integrable (by norm_num)
  have hint_on2 : IntegrableOn (fun x ↦ |(f : ℝ → ℝ) x| ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← unitIntervalMeasure_def]
    simpa [Real.norm_eq_abs] using (MeasureTheory.Lp.memLp f).integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hint_sq : IntervalIntegrable (fun x ↦ |(f : ℝ → ℝ) x| ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hint_on2.mono_set (Set.Ioo_subset_Ioo ha hb)).congr_set_ae
      MeasureTheory.Ioo_ae_eq_Ioc.symm
  have hint_abs : IntervalIntegrable (fun x ↦ |(f : ℝ → ℝ) x|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have h1 : IntegrableOn (fun x ↦ ‖(f : ℝ → ℝ) x‖) (Set.Ioo a b) volume :=
      Integrable.norm (hint_on.mono_set (Set.Ioo_subset_Ioo ha hb))
    simpa only [Real.norm_eq_abs] using h1.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
  have h_le : (∫ x in a..b, |(f : ℝ → ℝ) x|) ^ 2 ≤
      (b - a) * (∫ x in a..b, |(f : ℝ → ℝ) x| ^ 2) := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hpos : 0 < b - a := sub_pos.mpr hlt
    set I : ℝ := ∫ x in a..b, |(f : ℝ → ℝ) x|
    have hpoint : ∀ x, (0 : ℝ) ≤ (Real.sqrt (b - a) * |(f : ℝ → ℝ) x| -
        I / Real.sqrt (b - a)) ^ 2 := fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (Real.sqrt (b - a) * |(f : ℝ → ℝ) x| - I / Real.sqrt (b - a)) ^ 2) =
        fun x ↦ (b - a) * |(f : ℝ → ℝ) x| ^ 2 - (2 * I) * |(f : ℝ → ℝ) x| +
          I ^ 2 / (b - a) := by
      ext x
      have hsq1 : Real.sqrt (b - a) ^ 2 = b - a := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (b - a) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      field_simp [hne]
      rw [hsq1]
      ring
    have hi1 : IntervalIntegrable (fun x ↦ (b - a) * |(f : ℝ → ℝ) x| ^ 2) volume a b :=
      hint_sq.const_mul (b - a)
    have hi2 : IntervalIntegrable (fun x ↦ (2 * I) * |(f : ℝ → ℝ) x|) volume a b :=
      hint_abs.const_mul (2 * I)
    have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (I ^ 2 / (b - a) : ℝ)) volume a b :=
      intervalIntegrable_const
    have hnonneg : (0 : ℝ) ≤ ∫ x in a..b,
        ((b - a) * |(f : ℝ → ℝ) x| ^ 2 - (2 * I) * |(f : ℝ → ℝ) x| + I ^ 2 / (b - a)) := by
      rw [← hexp]
      exact intervalIntegral.integral_nonneg hab fun x _ ↦ hpoint x
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have h1 : (b - a) * (I ^ 2 / (b - a)) = I ^ 2 := mul_div_cancel₀ _ hpos.ne'
    change 0 ≤ (b - a) * (∫ x in a..b, |(f : ℝ → ℝ) x| ^ 2) - (2 * I) * I +
      (b - a) * (I ^ 2 / (b - a)) at hnonneg
    rw [h1] at hnonneg
    linarith
  have h2 : (∫ x in a..b, |(f : ℝ → ℝ) x| ^ 2) ≤ ‖f‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hnorm : ‖f‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, |(f : ℝ → ℝ) x| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      change (∫ x, ⟪(f : ℝ → ℝ) x, (f : ℝ → ℝ) x⟫_ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) = _
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [sq_abs]
    rw [hnorm]
    exact setIntegral_mono_set hint_on2 (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Ioo_subset_Ioo ha hb))
  have hsq_prod : (∫ x in a..b, |(f : ℝ → ℝ) x|) ^ 2 ≤ (Real.sqrt (b - a) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]
    exact h_le.trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab))
  exact le_of_sq_le_sq hsq_prod (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))

/-- Continuous representative `φ ∈ C([0, 1])` of `u ∈ H¹(0, 1)` with Hölder-`1/2` modulus
`|φ y - φ x| ≤ √|y - x| * ‖u'‖_{L₂}` and sup bound `|φ x| ≤ ‖u‖_{L₂} + ‖u'‖_{L₂}`. -/
theorem sobolevH1_exists_continuous_representative (u : SobolevH1Unit) :
    ∃ φ : ℝ → ℝ,
      Continuous φ ∧
      (sobolevH1ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |φ y - φ x| ≤ Real.sqrt |y - x| * ‖sobolevH1DerivL2 u‖) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ ‖sobolevH1ToL2 u‖ + ‖sobolevH1DerivL2 u‖) := by
  have hv_weak := sobolevH1_hasWeakLineDerivOn u
  have hv'_int : IntegrableOn (sobolevH1DerivL2 u : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← unitIntervalMeasure_def]
    exact (MeasureTheory.Lp.memLp (sobolevH1DerivL2 u)).integrable (by norm_num)
  obtain ⟨φ₀, hφ₀_cont, hφ₀_ae⟩ := hv_weak.exists_continuousOn_ae_eq hv'_int
  let φ : ℝ → ℝ := fun x ↦ φ₀ (Set.projIcc 0 1 zero_le_one x)
  have hφ_cont : Continuous φ :=
    hφ₀_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc 0 1 zero_le_one x).2
  have hφ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = φ₀ x := fun x hx ↦
    congrArg (fun y : Set.Icc (0 : ℝ) 1 ↦ φ₀ y.1) (Set.projIcc_of_mem zero_le_one hx)
  have hφ_ae : (sobolevH1ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ := by
    have hφ₀_ae' : (sobolevH1ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ₀ := hφ₀_ae
    filter_upwards [hφ₀_ae', ae_mem_Ioo_unitInterval] with x hx hx01
    exact hx.trans (hφ_eq x (Set.Ioo_subset_Icc_self hx01)).symm
  have hmod : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |φ y - φ x| ≤ Real.sqrt |y - x| * ‖sobolevH1DerivL2 u‖ := fun x hx y hy ↦ by
    have hftc : (∫ s in x..y, (sobolevH1DerivL2 u : ℝ → ℝ) s) = φ₀ y - φ₀ x :=
      hv_weak.integral_eq_sub hv'_int hφ₀_cont hφ₀_ae hx hy
    rw [hφ_eq x hx, hφ_eq y hy, ← hftc]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
        (intervalIntegral_abs_le_sqrt_mul_L2 (sobolevH1DerivL2 u) hx.1 hxy hy.2)
    · have hsym : (∫ s in x..y, (sobolevH1DerivL2 u : ℝ → ℝ) s) =
          -∫ s in y..x, (sobolevH1DerivL2 u : ℝ → ℝ) s :=
        intervalIntegral.integral_symm y x
      rw [hsym, abs_neg, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact (intervalIntegral.abs_integral_le_integral_abs hyx).trans
        (intervalIntegral_abs_le_sqrt_mul_L2 (sobolevH1DerivL2 u) hy.1 hyx hx.2)
  have hsup : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ ‖sobolevH1ToL2 u‖ + ‖sobolevH1DerivL2 u‖ :=
    fun x hx ↦ by
      have hint_φ : IntervalIntegrable φ volume 0 1 := hφ_cont.intervalIntegrable 0 1
      have hconst : (∫ _ in (0 : ℝ)..1, φ x) = φ x := by simp
      have hsub_int : (∫ y in (0 : ℝ)..1, (φ x - φ y)) = φ x - ∫ y in (0 : ℝ)..1, φ y := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint_φ, hconst]
      have htri : |φ x| ≤ |φ x - ∫ y in (0 : ℝ)..1, φ y| + |∫ y in (0 : ℝ)..1, φ y| := by
        calc |φ x| = |(φ x - ∫ y in (0 : ℝ)..1, φ y) + ∫ y in (0 : ℝ)..1, φ y| := by
              congr 1; ring
          _ ≤ |φ x - ∫ y in (0 : ℝ)..1, φ y| + |∫ y in (0 : ℝ)..1, φ y| := abs_add_le _ _
      have hterm1 : |φ x - ∫ y in (0 : ℝ)..1, φ y| ≤ ‖sobolevH1DerivL2 u‖ := by
        rw [← hsub_int]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        calc (∫ y in (0 : ℝ)..1, |φ x - φ y|) ≤ ∫ _ in (0 : ℝ)..1, ‖sobolevH1DerivL2 u‖ := by
              refine intervalIntegral.integral_mono_on zero_le_one
                (intervalIntegrable_const.sub hint_φ).abs
                intervalIntegrable_const fun y hy ↦ ?_
              have hdiff1 : |x - y| ≤ 1 := abs_sub_le_iff.mpr
                ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
              exact (hmod y hy x hx).trans
                (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hdiff1))
          _ = ‖sobolevH1DerivL2 u‖ := by simp
      have hterm2 : |∫ y in (0 : ℝ)..1, φ y| ≤ ‖sobolevH1ToL2 u‖ := by
        have hcongr : (∫ y in (0 : ℝ)..1, φ y) = ∫ y in (0 : ℝ)..1, (sobolevH1ToL2 u : ℝ → ℝ) y :=
          intervalIntegral_congr_ae_unitInterval hφ_ae.symm
            ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        rw [hcongr]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        simpa using intervalIntegral_abs_le_sqrt_mul_L2 (sobolevH1ToL2 u) le_rfl zero_le_one le_rfl
      linarith
  exact ⟨φ, hφ_cont, hφ_ae, hmod, hsup⟩

/-- Compactness of `Id : H¹(0, 1) → L₂(0, 1)` via Arzelà–Ascoli on `[0, 1]`. -/
theorem isCompactOperator_sobolevH1ToL2 : IsCompactOperator sobolevH1ToL2 := by
  change IsCompactOperator sobolevH1ToL2.toLinearMap
  rw [isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one]
  let extBCF : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ →L[ℝ]
      BoundedContinuousFunction ℝ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
          (⇑f ∘ Set.projIcc 0 1 zero_le_one) (f.continuous.comp continuous_projIcc) ‖f‖
          (fun _ ↦ f.norm_coe_le_norm _)
        map_add' := fun _ _ ↦ by apply BoundedContinuousFunction.ext; intro _; rfl
        map_smul' := fun _ _ ↦ by apply BoundedContinuousFunction.ext; intro _; rfl }
      1
      (fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [one_mul] using BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
          (f.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
          (norm_nonneg f) (fun x ↦ f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)))
  let toL2BCF : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ →L[ℝ]
      Lp ℝ 2 unitIntervalMeasure :=
    (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ).comp extBCF
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) :=
    {f | (∀ x, f x ∈ Set.Icc (-2 : ℝ) 2) ∧ ∀ x y, dist (f x) (f y) ≤ Real.sqrt (dist x y)}
  have hA_eq : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    refine fun ε hε ↦ ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy ⟨f, hf⟩ ↦ ?_⟩
    rw [dist_comm] at hy
    refine (hf.2 x₀ y).trans_lt ?_
    rw [Real.sqrt_lt' hε]
    exact hy
  have hK : IsCompact (toL2BCF '' closure A) :=
    (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-2 : ℝ) 2) isCompact_Icc A
      (fun f x hf ↦ hf.1 x) hA_eq).image toL2BCF.continuous
  refine ⟨toL2BCF '' closure A, hK, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hu_sq : ‖sobolevH1ToL2 u‖ ^ 2 + ‖sobolevH1DerivL2 u‖ ^ 2 ≤ 1 := by
    rw [← sobolevH1Unit_norm_sq u]
    exact pow_le_one₀ (norm_nonneg u) hu
  have hu0 : ‖sobolevH1ToL2 u‖ ≤ 1 :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖sobolevH1DerivL2 u‖]) zero_le_one
  have hu1 : ‖sobolevH1DerivL2 u‖ ≤ 1 :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖sobolevH1ToL2 u‖]) zero_le_one
  obtain ⟨φ, hφ_cont, hφ_ae, hφ_mod, hφ_sup⟩ := sobolevH1_exists_continuous_representative u
  let fu : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ φ x.1, hφ_cont.comp continuous_subtype_val⟩
  have hfu_mem : fu ∈ A := by
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h := hφ_sup x.1 x.2
      rw [abs_le] at h
      change φ x.1 ∈ Set.Icc (-2 : ℝ) 2
      exact ⟨by linarith, by linarith⟩
    · have h := (hφ_mod y.1 y.2 x.1 x.2).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu1)
      simpa [fu, Real.dist_eq, Subtype.dist_eq, abs_sub_comm] using h
  have hfu_eq : toL2BCF fu = sobolevH1ToL2 u := by
    apply lp_L2_eq_of_ae_eq
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF fu),
      hφ_ae, ae_mem_Ioo_unitInterval] with x hx1 hx2 hx01
    dsimp only [toL2BCF]
    rw [ContinuousLinearMap.comp_apply, hx1]
    change fu (Set.projIcc 0 1 zero_le_one x) = (sobolevH1ToL2 u : ℝ → ℝ) x
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx01)]
    exact hx2.symm
  exact ⟨fu, subset_closure hfu_mem, hfu_eq⟩

/-- The self-adjoint Gram operator `W = Id* ∘ Id : H¹(0, 1) →L[ℝ] H¹(0, 1)`. -/
noncomputable def sobolevH1GramOp : SobolevH1Unit →L[ℝ] SobolevH1Unit :=
  sobolevH1ToL2.adjoint.comp sobolevH1ToL2

theorem sobolevH1GramOp_def :
    sobolevH1GramOp = sobolevH1ToL2.adjoint.comp sobolevH1ToL2 := by rfl

theorem sobolevH1GramOp_inner (u v : SobolevH1Unit) :
    ⟪sobolevH1GramOp u, v⟫_ℝ = ⟪sobolevH1ToL2 u, sobolevH1ToL2 v⟫_ℝ := by
  rw [sobolevH1GramOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem isCompactOperator_sobolevH1GramOp : IsCompactOperator sobolevH1GramOp :=
  isCompactOperator_sobolevH1ToL2.clm_comp _

theorem sobolevH1GramOp_isSymmetric :
    (sobolevH1GramOp : SobolevH1Unit →ₗ[ℝ] SobolevH1Unit).IsSymmetric := fun u v ↦ by
  change ⟪sobolevH1GramOp u, v⟫_ℝ = ⟪u, sobolevH1GramOp v⟫_ℝ
  rw [sobolevH1GramOp_inner, real_inner_comm, ← sobolevH1GramOp_inner, real_inner_comm]

/-! ### Eigenbasis of `H¹(0, 1)` (Theorem 4.1) -/

/-- Squared singular values `σ_k² = 1 / (1 + π² k²)` of `Id : H¹(0, 1) ↪ L₂(0, 1)`. -/
noncomputable def σH1Sq (k : ℕ) : ℝ :=
  1 / (1 + (Real.pi * (k : ℝ)) ^ 2)

theorem σH1Sq_def : σH1Sq = fun k : ℕ ↦ 1 / (1 + (Real.pi * (k : ℝ)) ^ 2) := by rfl

@[simp]
theorem σH1Sq_apply (k : ℕ) : σH1Sq k = 1 / (1 + (Real.pi * (k : ℝ)) ^ 2) := by rfl

theorem σH1Sq_pos (k : ℕ) : 0 < σH1Sq k := by
  rw [σH1Sq_apply]
  positivity

theorem σH1Sq_antitone : Antitone σH1Sq := by
  intro j k hjk
  rw [σH1Sq_apply, σH1Sq_apply]
  gcongr

theorem σH1Sq_strictAnti : StrictAnti σH1Sq := by
  intro j k hjk
  rw [σH1Sq_apply, σH1Sq_apply]
  have hlt : (Real.pi * (j : ℝ)) ^ 2 < (Real.pi * (k : ℝ)) ^ 2 := by
    have hj : 0 ≤ Real.pi * (j : ℝ) := by positivity
    have hlt1 : Real.pi * (j : ℝ) < Real.pi * (k : ℝ) :=
      mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hjk) Real.pi_pos
    nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The `L₂((0, 1), dx)`-normalized cosine eigenfunctions of `H¹(0, 1)`:
`η₀(x) = 1` and `η_k(x) = √2 cos(π k x)` for `k ≥ 1`. -/
noncomputable def etaH1 (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x)

theorem etaH1_def :
    etaH1 = fun (k : ℕ) (x : ℝ) ↦
      if k = 0 then 1 else Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x) := by rfl

@[simp]
theorem etaH1_apply (k : ℕ) (x : ℝ) :
    etaH1 k x = if k = 0 then 1 else Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x) := by rfl

theorem etaH1_zero (x : ℝ) : etaH1 0 x = 1 := by simp [etaH1_apply]

theorem etaH1_of_ne_zero {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    etaH1 k x = Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x) := by
  simp [etaH1_apply, hk]

private lemma integral_cos_int_mul_pi_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x) = 0 := by
  have hm_real : Real.pi * (m : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm)
  let F : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (Real.pi * (m : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * (m : ℝ) * y) (Real.pi * (m : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi * (m : ℝ))
    have h2 := (Real.hasDerivAt_sin (Real.pi * (m : ℝ) * x)).comp x h1
    simpa [F, Function.comp_def, mul_div_cancel_right₀ _ hm_real] using
      h2.div_const (Real.pi * (m : ℝ))
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (Real.pi * (m : ℝ) * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (Real.pi * (m : ℝ) * x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [show F 1 = 0 by simp [F, mul_comm Real.pi, Real.sin_int_mul_pi],
    show F 0 = 0 by simp [F], sub_zero]

/-- `L₂((0, 1), dx)`-orthonormality of `{etaH1 k}_{k ∈ ℕ}`. -/
theorem etaH1_orthonormal_L2 (k l : ℕ) :
    (∫ x in (0 : ℝ)..1, etaH1 k x * etaH1 l x) = if k = l then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    by_cases hl : l = 0
    · subst hl; simp
    · have h0l : (0 : ℕ) ≠ l := Ne.symm hl
      simp only [etaH1_zero, etaH1_of_ne_zero hl, one_mul, h0l, ↓reduceIte]
      have hi : (∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (l : ℝ) * x)) = 0 := by
        simpa using integral_cos_int_mul_pi_zero (Int.natCast_ne_zero.mpr hl)
      rw [intervalIntegral.integral_const_mul, hi, mul_zero]
  · by_cases hl : l = 0
    · subst hl
      simp only [etaH1_of_ne_zero hk, etaH1_zero, mul_one, hk, ↓reduceIte]
      have hi : (∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (k : ℝ) * x)) = 0 := by
        simpa using integral_cos_int_mul_pi_zero (Int.natCast_ne_zero.mpr hk)
      rw [intervalIntegral.integral_const_mul, hi, mul_zero]
    · have hprod : ∀ x : ℝ, etaH1 k x * etaH1 l x =
          Real.cos (Real.pi * ((k + l : ℤ) : ℝ) * x) +
            Real.cos (Real.pi * (((k : ℤ) - (l : ℤ)) : ℝ) * x) := by
        intro x
        rw [etaH1_of_ne_zero hk, etaH1_of_ne_zero hl]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hc1 : Real.pi * ((k + l : ℤ) : ℝ) * x =
            Real.pi * (k : ℝ) * x + Real.pi * (l : ℝ) * x := by push_cast; ring
        have hc2 : Real.pi * (((k : ℤ) - (l : ℤ)) : ℝ) * x =
            Real.pi * (k : ℝ) * x - Real.pi * (l : ℝ) * x := by push_cast; ring
        rw [hc1, hc2, Real.cos_add, Real.cos_sub]
        calc
          Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x) *
              (Real.sqrt 2 * Real.cos (Real.pi * (l : ℝ) * x))
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (Real.pi * (k : ℝ) * x) * Real.cos (Real.pi * (l : ℝ) * x)) := by ring
          _ = 2 * (Real.cos (Real.pi * (k : ℝ) * x) * Real.cos (Real.pi * (l : ℝ) * x)) := by
              rw [hsq]
          _ = _ := by ring
      simp_rw [hprod]
      have hint1 : IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (Real.pi * ((k + l : ℤ) : ℝ) * x)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (Real.pi * (((k : ℤ) - (l : ℤ)) : ℝ) * x)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hint1 hint2]
      have hsum_ne : (k + l : ℤ) ≠ 0 := by omega
      rw [integral_cos_int_mul_pi_zero hsum_ne, zero_add]
      by_cases hkl : k = l
      · subst hkl; simp
      · have hdiff_ne : (k : ℤ) - (l : ℤ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkl)
        have hdiff_int := integral_cos_int_mul_pi_zero hdiff_ne
        push_cast at hdiff_int ⊢
        rw [hdiff_int, ite_eq_right_iff.mpr fun h ↦ absurd h hkl]

/-- Uniform boundedness of the `H¹(0, 1)` orthonormal basis: `|etaH1 k x| ≤ √2`. -/
theorem etaH1_abs_le_sqrt_two (k : ℕ) (x : ℝ) : |etaH1 k x| ≤ Real.sqrt 2 := by
  by_cases hk : k = 0
  · subst hk
    rw [etaH1_zero, abs_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [etaH1_of_ne_zero hk, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

private lemma hasDerivAt_etaH1 (k : ℕ) (x : ℝ) :
    HasDerivAt (etaH1 k)
      (if k = 0 then 0 else -Real.sqrt 2 * (Real.pi * (k : ℝ)) * Real.sin (Real.pi * (k : ℝ) * x))
      x := by
  by_cases hk : k = 0
  · subst hk
    simpa [etaH1_def] using hasDerivAt_const x (1 : ℝ)
  · have h_eq : etaH1 k = fun y ↦ Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * y) := by
      ext y; exact etaH1_of_ne_zero hk y
    rw [h_eq]
    simp only [hk, ↓reduceIte]
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * (k : ℝ) * y) (Real.pi * (k : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi * (k : ℝ))
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * y))
        (Real.sqrt 2 * (-Real.sin (Real.pi * (k : ℝ) * x) * (Real.pi * (k : ℝ)))) x := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_cos (Real.pi * (k : ℝ) * x)).comp x h1).const_mul (Real.sqrt 2)
    convert h2 using 1
    ring

theorem deriv_etaH1 (k : ℕ) (x : ℝ) :
    deriv (etaH1 k) x =
      if k = 0 then 0
      else -Real.sqrt 2 * (Real.pi * (k : ℝ)) * Real.sin (Real.pi * (k : ℝ) * x) :=
  (hasDerivAt_etaH1 k x).deriv

/-- Variational eigenvalue equation for `etaH1 k` in `H¹(0, 1)`:
`⟪η_k, φ⟫_{L₂} = σ_k² (⟪η_k, φ⟫_{L₂} + ⟪η_k', φ'⟫_{L₂})`. -/
theorem etaH1_variational_eigenvalue (k : ℕ) (φ φ' : ℝ → ℝ)
    (hφ_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hφ'_int : IntervalIntegrable φ' volume 0 1) :
    (∫ x in (0 : ℝ)..1, etaH1 k x * φ x) =
      σH1Sq k * ((∫ x in (0 : ℝ)..1, etaH1 k x * φ x) +
        ∫ x in (0 : ℝ)..1, deriv (etaH1 k) x * φ' x) := by
  by_cases hk : k = 0
  · subst hk
    simp [deriv_etaH1]
  · set ω : ℝ := Real.pi * (k : ℝ)
    let u : ℝ → ℝ := deriv (etaH1 k)
    let u' : ℝ → ℝ := fun x ↦ -(ω ^ 2) * etaH1 k x
    have hu_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have hu_eq : u = fun y ↦ -Real.sqrt 2 * ω * Real.sin (ω * y) := by
        ext y; simp [u, deriv_etaH1, hk, ω]
      rw [hu_eq]
      have h1 : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have h2 : HasDerivAt (fun y : ℝ ↦ -Real.sqrt 2 * ω * Real.sin (ω * y))
          (-Real.sqrt 2 * ω * (Real.cos (ω * x) * ω)) x := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_sin (ω * x)).comp x h1).const_mul (-Real.sqrt 2 * ω)
      convert h2 using 1
      change -(ω ^ 2) * etaH1 k x = _
      rw [etaH1_of_ne_zero hk]
      ring
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      have hcont : Continuous u' := by
        have heq : u' = fun x ↦ -(ω ^ 2) * (Real.sqrt 2 * Real.cos (ω * x)) := by
          ext x; change -(ω ^ 2) * etaH1 k x = _; rw [etaH1_of_ne_zero hk]
        rw [heq]; fun_prop
      exact hcont.intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hφ_deriv hu'_int hφ'_int
    have hu0 : u 0 = 0 := by simp [u, deriv_etaH1, hk]
    have hu1 : u 1 = 0 := by
      have hsin : Real.sin (Real.pi * (k : ℝ) * 1) = 0 := by
        rw [mul_one, mul_comm]; exact Real.sin_nat_mul_pi k
      change deriv (etaH1 k) 1 = 0
      rw [deriv_etaH1, ite_eq_right_iff.mpr fun h ↦ absurd h hk, hsin, mul_zero]
    rw [hu0, hu1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    have hu'_pull : (∫ x in (0 : ℝ)..1, u' x * φ x) =
        -(ω ^ 2) * ∫ x in (0 : ℝ)..1, etaH1 k x * φ x := by
      simp only [u', mul_assoc, intervalIntegral.integral_const_mul]
    have hibp' : (∫ x in (0 : ℝ)..1, deriv (etaH1 k) x * φ' x) =
        ω ^ 2 * ∫ x in (0 : ℝ)..1, etaH1 k x * φ x := by
      change (∫ x in (0 : ℝ)..1, u x * φ' x) = _
      linarith [hibp, hu'_pull]
    rw [hibp', σH1Sq_apply]
    have hpos : 1 + ω ^ 2 ≠ 0 := by positivity
    change _ = 1 / (1 + ω ^ 2) * (_ + ω ^ 2 * _)
    field_simp [hpos]

/-- The `k`-th cosine basis element lifted to `L₂((0, 1), dx)`. -/
noncomputable def etaH1Lp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (MemLp.of_bound
    (by
      by_cases hk : k = 0
      · subst hk; simpa [etaH1_def] using aestronglyMeasurable_const
      · have heq : etaH1 k = fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x) := by
          ext x; exact etaH1_of_ne_zero hk x
        rw [heq]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Real.sqrt 2)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact etaH1_abs_le_sqrt_two k x)).toLp (etaH1 k)

theorem etaH1Lp_coeFn (k : ℕ) : (etaH1Lp k : ℝ → ℝ) =ᵐ[unitIntervalMeasure] etaH1 k :=
  MemLp.coeFn_toLp _

theorem orthonormal_etaH1Lp : Orthonormal ℝ etaH1Lp := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [L2.inner_def]
  have h_ae : (fun x ↦ ⟪(etaH1Lp k : ℝ → ℝ) x, (etaH1Lp l : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ etaH1 k x * etaH1 l x := by
    filter_upwards [etaH1Lp_coeFn k, etaH1Lp_coeFn l] with x hxk hxl
    simp [hxk, hxl, mul_comm]
  rw [integral_congr_ae h_ae, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, etaH1_orthonormal_L2]

private lemma dense_span_etaH1_continuous :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ Real.cos (Real.pi * (k : ℝ) * x.1), by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure = ⊤ := by
  set cMap : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦
    ⟨fun x ↦ Real.cos (Real.pi * (k : ℝ) * x.1), by fun_prop⟩
  set S : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := Submodule.span ℝ (Set.range cMap)
  have h1_mem : (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ S := by
    have hc0 : cMap 0 = 1 := by ext x; simp [cMap]
    exact hc0 ▸ Submodule.subset_span ⟨0, rfl⟩
  have hmul_gen : ∀ j k : ℕ, cMap j * cMap k ∈ S := by
    intro j k
    have heq : cMap j * cMap k =
        (1 / 2 : ℝ) • cMap (j + k) + (1 / 2 : ℝ) • cMap (Int.natAbs ((j : ℤ) - (k : ℤ))) := by
      ext x
      change Real.cos (Real.pi * (j : ℝ) * x.1) * Real.cos (Real.pi * (k : ℝ) * x.1) =
        1 / 2 * Real.cos (Real.pi * ((j + k : ℕ) : ℝ) * x.1) +
          1 / 2 * Real.cos (Real.pi * ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) * x.1)
      have habs : Real.cos (Real.pi * ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) * x.1) =
          Real.cos (Real.pi * (j : ℝ) * x.1 - Real.pi * (k : ℝ) * x.1) := by
        rcases le_or_gt k j with hkj | hjk
        · have h1 : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) :=
            Int.natAbs_of_nonneg (by omega)
          have hn : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := by
            rw [← Int.cast_natCast, h1]; push_cast; rfl
          rw [hn]; ring_nf
        · have h1 : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by
            rw [← Int.natAbs_neg, neg_sub]
            exact Int.natAbs_of_nonneg (by omega)
          have hn : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
            rw [← Int.cast_natCast, h1]; push_cast; rfl
          rw [hn, ← Real.cos_neg]
          ring_nf
      have hadd : Real.pi * ((j + k : ℕ) : ℝ) * x.1 =
          Real.pi * (j : ℝ) * x.1 + Real.pi * (k : ℝ) * x.1 := by push_cast; ring
      rw [habs, hadd, Real.cos_add, Real.cos_sub]
      ring
    rw [heq]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨j + k, rfl⟩))
      (S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
  have hmul_mem : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, rfl⟩ g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨k, rfl⟩; exact hmul_gen j k
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact S.add_mem hu hv
      · intro a u _ hu; rw [mul_smul_comm]; exact S.smul_mem a hu
    · intro g _; simp
    · intro u v _ _ hu hv g hg; rw [add_mul]; exact S.add_mem (hu g hg) (hv g hg)
    · intro a u _ hu g hg; rw [smul_mul_assoc]; exact S.smul_mem a (hu g hg)
  let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { S with
      mul_mem' := fun {f g} hf hg ↦ hmul_mem f hf g hg
      algebraMap_mem' := fun r ↦ by
        have hr : algebraMap ℝ C(Set.Icc (0 : ℝ) 1, ℝ) r = r • (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) := by
          ext x; simp
        rw [hr]; exact S.smul_mem r h1_mem }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨⇑(cMap 1), ⟨cMap 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩, ?_⟩
    simp only [cMap, ContinuousMap.coe_mk, Nat.cast_one, mul_one]
    have hx_mem : Real.pi * x.1 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le x.2.1, mul_le_of_le_one_right Real.pi_pos.le x.2.2⟩
    have hy_mem : Real.pi * y.1 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le y.2.1, mul_le_of_le_one_right Real.pi_pos.le y.2.2⟩
    exact Real.strictAntiOn_cos.injOn.ne hx_mem hy_mem
      (fun hmul ↦ hxy (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero hmul)))
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  exact congrArg Subalgebra.toSubmodule htop

/-- The cosine family `{etaH1Lp k}_{k ∈ ℕ}` forms a complete `HilbertBasis` of `L₂((0, 1), dx)`. -/
noncomputable def etaH1HilbertBasisL2 : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_etaH1Lp <| by
    rw [Submodule.eq_bot_iff]
    intro g hg
    let extBCF : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
      LinearMap.mkContinuous
        { toFun := fun (f : C(Set.Icc (0 : ℝ) 1, ℝ)) ↦
            BoundedContinuousFunction.ofNormedAddCommGroup
              (⇑f ∘ Set.projIcc 0 1 zero_le_one)
              (f.continuous.comp continuous_projIcc) ‖f‖
              (fun x ↦ f.norm_coe_le_norm _)
          map_add' := fun f₁ f₂ ↦ by
            apply BoundedContinuousFunction.ext; intro x; rfl
          map_smul' := fun c f ↦ by
            apply BoundedContinuousFunction.ext; intro x; rfl }
        1
        (fun f ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          simpa only [one_mul] using BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
            (f.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
            (norm_nonneg f) (fun x ↦ f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)))
    let toL2 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
      (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ).comp extBCF
    have h_toL2_ae : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
        (toL2 f : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
          fun x ↦ f (Set.projIcc 0 1 zero_le_one x) := by
      intro f
      exact BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF f)
    set cMap : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦
      ⟨fun x ↦ Real.cos (Real.pi * (k : ℝ) * x.1), by fun_prop⟩
    have hg_cos : ∀ k : ℕ, ⟪toL2 (cMap k), g⟫_ℝ = 0 := by
      intro k
      have h0 : ⟪etaH1Lp k, g⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
      have h_mem_Ioo : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [unitIntervalMeasure_def]
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
        exact Set.Ioo_subset_Icc_self hx
      by_cases hk : k = 0
      · subst hk
        have h_inner_eq : ⟪toL2 (cMap 0), g⟫_ℝ = ⟪etaH1Lp 0, g⟫_ℝ := by
          rw [L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [h_toL2_ae (cMap 0), etaH1Lp_coeFn 0, h_mem_Ioo] with x hx1 hx2 hxm
          change ⟪(toL2 (cMap 0) : ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ =
            ⟪(etaH1Lp 0 : ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ
          rw [hx1, hx2, Set.projIcc_of_mem zero_le_one hxm]
          simp [cMap]
        rwa [h_inner_eq]
      · have h_inner_eq : Real.sqrt 2 * ⟪toL2 (cMap k), g⟫_ℝ = ⟪etaH1Lp k, g⟫_ℝ := by
          rw [← real_inner_smul_left, L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul (Real.sqrt 2) (toL2 (cMap k)), h_toL2_ae (cMap k),
            etaH1Lp_coeFn k, h_mem_Ioo] with x hxs hx1 hx2 hxm
          change ⟪((Real.sqrt 2 • toL2 (cMap k) : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) x,
            (g : ℝ → ℝ) x⟫_ℝ = ⟪(etaH1Lp k : ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ
          rw [hxs, Pi.smul_apply, smul_eq_mul, hx1, hx2, etaH1_of_ne_zero hk,
            Set.projIcc_of_mem zero_le_one hxm]
          simp [cMap]
        rw [h0] at h_inner_eq
        exact (mul_eq_zero.mp h_inner_eq).resolve_left
          (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    have h_orth_cont : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), ⟪toL2 f, g⟫_ℝ = 0 := by
      let kerSub : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
        LinearMap.ker ((innerSL ℝ g).toLinearMap.comp toL2.toLinearMap)
      have hker_closed : IsClosed (kerSub : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
        isClosed_eq ((innerSL ℝ g).continuous.comp toL2.continuous) continuous_const
      have hspan_le : Submodule.span ℝ (Set.range cMap) ≤ kerSub := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, kerSub, LinearMap.mem_ker, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        rw [real_inner_comm]
        exact hg_cos k
      intro f
      have hf_mem : f ∈ kerSub := by
        have hcl := Submodule.topologicalClosure_minimal _ hspan_le hker_closed
        rw [dense_span_etaH1_continuous] at hcl
        exact hcl trivial
      rw [real_inner_comm]
      exact hf_mem
    apply ext_inner_left ℝ
    intro h
    rw [inner_zero_right]
    have hdense : DenseRange ⇑(BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ) :=
      BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ (by norm_num)
    refine hdense.induction_on h (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) fun b ↦ ?_
    let fb : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ b x.1, b.continuous.comp continuous_subtype_val⟩
    have h_mem_Ioo : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
      exact Set.Ioo_subset_Icc_self hx
    have hb_inner :
        ⟪BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ b, g⟫_ℝ = ⟪toL2 fb, g⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ b,
        h_toL2_ae fb, h_mem_Ioo] with x hx1 hx2 hxm
      change ⟪((BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ b :
          Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ =
        ⟪(toL2 fb : ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ
      rw [hx1, hx2, Set.projIcc_of_mem zero_le_one hxm]
      rfl
    rw [hb_inner]
    exact h_orth_cont fb

/-- Weak derivative of `etaH1 k` lifted to `L₂((0, 1), dx)`. -/
noncomputable def etaH1DerivLp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (MemLp.of_bound
    (by
      by_cases hk : k = 0
      · subst hk
        have heq : deriv (etaH1 0) = fun _ ↦ 0 := by ext x; simp [deriv_etaH1]
        rw [heq]; exact aestronglyMeasurable_const
      · have heq : deriv (etaH1 k) =
            fun x ↦ -Real.sqrt 2 * (Real.pi * (k : ℝ)) * Real.sin (Real.pi * (k : ℝ) * x) := by
          ext x; simp [deriv_etaH1, hk]
        rw [heq]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Real.sqrt 2 * (Real.pi * (k : ℝ)))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, deriv_etaH1]
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte, neg_mul, abs_neg, abs_mul]
        have hpi_k : 0 ≤ Real.pi * (k : ℝ) := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k)
        rw [abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg Real.pi_pos.le,
          abs_of_nonneg (Nat.cast_nonneg k)]
        exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg 2) hpi_k)
          (Real.abs_sin_le_one _))).toLp
    (deriv (etaH1 k))

theorem etaH1DerivLp_coeFn (k : ℕ) :
    (etaH1DerivLp k : ℝ → ℝ) =ᵐ[unitIntervalMeasure] deriv (etaH1 k) :=
  MemLp.coeFn_toLp _

/-- The `k`-th cosine basis function lifted to the Sobolev Hilbert space `H¹(0, 1)`. -/
noncomputable def etaH1Sobolev (k : ℕ) : SobolevH1Unit :=
  TauCeti.W1p.mk (etaH1Lp k) (etaH1DerivLp k) (by
    have h_loc1 : LocallyIntegrableOn (etaH1 k) unitOpenInterval volume := by
      have hc : Continuous (etaH1 k) := by
        by_cases hk : k = 0
        · subst hk; simpa [etaH1_def] using continuous_const
        · have heq : etaH1 k = fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * x) := by
            ext x; exact etaH1_of_ne_zero hk x
          rw [heq]; fun_prop
      exact (hc.locallyIntegrable (μ := volume)).locallyIntegrableOn _
    have h_loc2 : LocallyIntegrableOn (deriv (etaH1 k)) unitOpenInterval volume := by
      have hc : Continuous (deriv (etaH1 k)) := by
        by_cases hk : k = 0
        · subst hk
          have heq : deriv (etaH1 0) = fun _ ↦ 0 := by ext x; simp [deriv_etaH1]
          rw [heq]; exact continuous_const
        · have heq : deriv (etaH1 k) =
              fun x ↦ -Real.sqrt 2 * (Real.pi * (k : ℝ)) * Real.sin (Real.pi * (k : ℝ) * x) := by
            ext x; simp [deriv_etaH1, hk]
          rw [heq]; fun_prop
      exact (hc.locallyIntegrable (μ := volume)).locallyIntegrableOn _
    have hw : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (etaH1 k) (deriv (etaH1 k)) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt h_loc1 h_loc2 fun x _ ↦ by
        simpa [deriv_etaH1] using (hasDerivAt_etaH1 k x).hasFDerivAt.hasLineDerivAt 1
    have hae1 : (etaH1 k) =ᵐ[volume.restrict unitOpenInterval] (etaH1Lp k : ℝ → ℝ) := by
      rw [unitOpenInterval_coe, ← unitIntervalMeasure_def]
      exact (etaH1Lp_coeFn k).symm
    have hae2 : deriv (etaH1 k) =ᵐ[volume.restrict unitOpenInterval]
        (etaH1DerivLp k : ℝ → ℝ) := by
      rw [unitOpenInterval_coe, ← unitIntervalMeasure_def]
      exact (etaH1DerivLp_coeFn k).symm
    have hw_lp : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
        (etaH1Lp k : ℝ → ℝ) (etaH1DerivLp k : ℝ → ℝ) 1 :=
      (hw.congr_ae hae1).congr_ae_deriv hae2
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsv : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
        (etaH1Lp k : ℝ → ℝ) (fun x : ℝ ↦ ((innerSL ℝ) ((etaH1DerivLp k : ℝ → ℝ) x)) v) (v • 1) :=
      (hw_lp.smul_direction v).congr_ae_deriv (.of_forall fun x ↦ by simp [smul_eq_mul])
    rwa [show v • (1 : ℝ) = v by simp] at hsv)

@[simp]
theorem sobolevH1ToL2_etaH1Sobolev (k : ℕ) :
    sobolevH1ToL2 (etaH1Sobolev k) = etaH1Lp k := by
  rw [sobolevH1ToL2_def, TauCeti.W1p.valueL_apply, etaH1Sobolev, TauCeti.W1p.value_mk]

@[simp]
theorem sobolevH1DerivL2_etaH1Sobolev (k : ℕ) :
    sobolevH1DerivL2 (etaH1Sobolev k) = etaH1DerivLp k := by
  rw [sobolevH1DerivL2_def, TauCeti.W1p.gradientL_apply, etaH1Sobolev, TauCeti.W1p.gradient_mk]

/-- Each `etaH1Sobolev k` is an eigenfunction of `W = Id* ∘ Id : H¹(0, 1) → H¹(0, 1)` with
eigenvalue `σH1Sq k`. -/
theorem sobolevH1GramOp_etaH1Sobolev (k : ℕ) :
    sobolevH1GramOp (etaH1Sobolev k) = σH1Sq k • etaH1Sobolev k := by
  apply ext_inner_right ℝ
  intro v
  rw [sobolevH1GramOp_inner, real_inner_smul_left, sobolevH1Unit_inner_eq,
    sobolevH1ToL2_etaH1Sobolev, sobolevH1DerivL2_etaH1Sobolev]
  -- Obtain continuous / AC representative φ of v
  have hv_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (sobolevH1ToL2 v : ℝ → ℝ) (sobolevH1DerivL2 v : ℝ → ℝ) 1 :=
    sobolevH1_hasWeakLineDerivOn v
  have hv'_int : IntegrableOn (sobolevH1DerivL2 v : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← unitIntervalMeasure_def]
    exact (MeasureTheory.Lp.memLp (sobolevH1DerivL2 v)).integrable (by norm_num)
  obtain ⟨φ, hφ_cont, hφ_ae⟩ := hv_weak.exists_continuousOn_ae_eq hv'_int
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    hv_weak.absolutelyContinuousOnInterval hv'_int hφ_cont hφ_ae zero_le_one
  have hφ_ae_deriv : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 →
      HasDerivAt φ ((sobolevH1DerivL2 v : ℝ → ℝ) x) x :=
    hv_weak.ae_hasDerivAt (hφ_cont.mono Set.Ioo_subset_Icc_self) hφ_ae zero_le_one
  have h_l2_eq : ⟪etaH1Lp k, sobolevH1ToL2 v⟫_ℝ = ∫ x in (0 : ℝ)..1, etaH1 k x * φ x := by
    rw [L2.inner_def]
    let vf : ℝ → ℝ := fun x ↦ (sobolevH1ToL2 v : ℝ → ℝ) x
    have hae : (fun x ↦ ⟪(etaH1Lp k : ℝ → ℝ) x, vf x⟫_ℝ) =ᵐ[unitIntervalMeasure]
        fun x ↦ etaH1 k x * φ x := by
      have hφ_ae' : vf =ᵐ[unitIntervalMeasure] φ := by
        rw [unitIntervalMeasure_def]; exact hφ_ae
      filter_upwards [etaH1Lp_coeFn k, hφ_ae'] with x hx1 hx2
      simp [vf, hx1, hx2, mul_comm]
    change (∫ x, ⟪(etaH1Lp k : ℝ → ℝ) x, vf x⟫_ℝ ∂unitIntervalMeasure) = _
    rw [integral_congr_ae hae, unitIntervalMeasure_def,
      setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  let vd : ℝ → ℝ := fun x ↦ (sobolevH1DerivL2 v : ℝ → ℝ) x
  have h_deriv_eq : ⟪etaH1DerivLp k, sobolevH1DerivL2 v⟫_ℝ =
      ∫ x in (0 : ℝ)..1, deriv (etaH1 k) x * vd x := by
    change (∫ x, ⟪(etaH1DerivLp k : ℝ → ℝ) x, vd x⟫_ℝ ∂unitIntervalMeasure) = _
    have hae : (fun x ↦ ⟪(etaH1DerivLp k : ℝ → ℝ) x, vd x⟫_ℝ) =ᵐ[unitIntervalMeasure]
        fun x ↦ deriv (etaH1 k) x * vd x := by
      filter_upwards [etaH1DerivLp_coeFn k] with x hx1
      simp [hx1, mul_comm]
    rw [integral_congr_ae hae, unitIntervalMeasure_def,
      setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  rw [h_l2_eq, h_deriv_eq]
  by_cases hk : k = 0
  · subst hk
    simp [deriv_etaH1]
  · set ω : ℝ := Real.pi * (k : ℝ)
    let u : ℝ → ℝ := deriv (etaH1 k)
    let u' : ℝ → ℝ := fun x ↦ -(ω ^ 2) * etaH1 k x
    have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
      intro x
      have hu_eq : u = fun y ↦ -Real.sqrt 2 * ω * Real.sin (ω * y) := by
        ext y; simp [u, deriv_etaH1, hk, ω]
      rw [hu_eq]
      have h1 : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have h2 : HasDerivAt (fun y : ℝ ↦ -Real.sqrt 2 * ω * Real.sin (ω * y))
          (-Real.sqrt 2 * ω * (Real.cos (ω * x) * ω)) x := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_sin (ω * x)).comp x h1).const_mul (-Real.sqrt 2 * ω)
      convert h2 using 1
      change -(ω ^ 2) * etaH1 k x = _
      rw [etaH1_of_ne_zero hk]
      ring
    have hu_cont : Continuous u := by
      have heq : u = fun y ↦ -Real.sqrt 2 * ω * Real.sin (ω * y) := by
        ext y; simp [u, deriv_etaH1, hk, ω]
      rw [heq]; fun_prop
    have hu'_cont : Continuous u' := by
      have heq : u' = fun y ↦ -(ω ^ 2) * (Real.sqrt 2 * Real.cos (ω * y)) := by
        ext y; change -(ω ^ 2) * etaH1 k y = _; rw [etaH1_of_ne_zero hk]
      rw [heq]; fun_prop
    have hu_loc : LocallyIntegrableOn u unitOpenInterval volume :=
      (hu_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn _
    have hu'_loc : LocallyIntegrableOn u' unitOpenInterval volume :=
      (hu'_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn _
    have hu_weak : TauCeti.HasWeakLineDerivOn volume unitOpenInterval u u' 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hu_loc hu'_loc fun x _ ↦ by
        simpa using (hu_deriv x).hasFDerivAt.hasLineDerivAt 1
    have hu'_int : IntegrableOn u' (Set.Ioo (0 : ℝ) 1) volume :=
      ((hu'_cont.intervalIntegrable (μ := volume) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
    have hu_ac : AbsolutelyContinuousOnInterval u 0 1 :=
      hu_weak.absolutelyContinuousOnInterval hu'_int hu_cont.continuousOn
        Filter.EventuallyEq.rfl zero_le_one
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hu_ac hφ_ac (Filter.Eventually.of_forall fun x _ ↦ hu_deriv x) hφ_ae_deriv
    have hu0 : u 0 = 0 := by simp [u, deriv_etaH1, hk]
    have hu1 : u 1 = 0 := by
      have hsin : Real.sin (Real.pi * (k : ℝ) * 1) = 0 := by
        rw [mul_one, mul_comm]; exact Real.sin_nat_mul_pi k
      change deriv (etaH1 k) 1 = 0
      rw [deriv_etaH1, ite_eq_right_iff.mpr fun h ↦ absurd h hk, hsin, mul_zero]
    rw [hu0, hu1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    have hu'_pull : (∫ x in (0 : ℝ)..1, u' x * φ x) =
        -(ω ^ 2) * ∫ x in (0 : ℝ)..1, etaH1 k x * φ x := by
      simp only [u', mul_assoc, intervalIntegral.integral_const_mul]
    have hibp' : (∫ x in (0 : ℝ)..1, deriv (etaH1 k) x * vd x) =
        ω ^ 2 * ∫ x in (0 : ℝ)..1, etaH1 k x * φ x := by
      change (∫ x in (0 : ℝ)..1, u x * vd x) = _
      linarith [hibp, hu'_pull]
    rw [hibp', σH1Sq_apply]
    have hpos : 1 + ω ^ 2 ≠ 0 := by positivity
    change _ = 1 / (1 + ω ^ 2) * (_ + ω ^ 2 * _)
    field_simp [hpos]

/-- Orthonormal eigenbasis `{√(σ_k²) η_k}_{k ∈ ℕ}` of the Sobolev Hilbert space `H¹(0, 1)`. -/
noncomputable def etaH1HilbertBasisSobolev : HilbertBasis ℕ ℝ SobolevH1Unit :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ Real.sqrt (σH1Sq k) • etaH1Sobolev k)
    (by
      rw [orthonormal_iff_ite]
      intro k l
      rw [real_inner_smul_left, real_inner_smul_right]
      have h1 := congrArg (⟪·, etaH1Sobolev l⟫_ℝ) (sobolevH1GramOp_etaH1Sobolev k)
      rw [sobolevH1GramOp_inner, real_inner_smul_left, sobolevH1ToL2_etaH1Sobolev,
        sobolevH1ToL2_etaH1Sobolev, orthonormal_iff_ite.mp orthonormal_etaH1Lp k l] at h1
      have hk_pos : σH1Sq k ≠ 0 := (σH1Sq_pos k).ne'
      have h_inner : ⟪etaH1Sobolev k, etaH1Sobolev l⟫_ℝ =
          if k = l then (σH1Sq k)⁻¹ else 0 := by
        by_cases hkl : k = l
        · subst hkl
          simp only [↓reduceIte] at h1 ⊢
          exact eq_inv_of_mul_eq_one_right h1.symm
        · simp only [hkl, ↓reduceIte] at h1 ⊢
          exact (mul_eq_zero.mp h1.symm).resolve_left hk_pos
      rw [h_inner]
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte]
        have hsq : Real.sqrt (σH1Sq k) * Real.sqrt (σH1Sq k) = σH1Sq k :=
          Real.mul_self_sqrt (σH1Sq_pos k).le
        calc
          Real.sqrt (σH1Sq k) * (Real.sqrt (σH1Sq k) * (σH1Sq k)⁻¹)
            = (Real.sqrt (σH1Sq k) * Real.sqrt (σH1Sq k)) * (σH1Sq k)⁻¹ := by ring
          _ = σH1Sq k * (σH1Sq k)⁻¹ := by rw [hsq]
          _ = 1 := mul_inv_cancel₀ hk_pos
      · simp [hkl])
    (by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hu_l2_orth : ∀ k : ℕ, ⟪etaH1Lp k, sobolevH1ToL2 u⟫_ℝ = 0 := by
        intro k
        have h_orth : ⟪Real.sqrt (σH1Sq k) • etaH1Sobolev k, u⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ u).mp hu _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [real_inner_smul_left] at h_orth
        have h_orth' : ⟪etaH1Sobolev k, u⟫_ℝ = 0 :=
          (mul_eq_zero.mp h_orth).resolve_left (Real.sqrt_ne_zero'.mpr (σH1Sq_pos k))
        rw [← sobolevH1ToL2_etaH1Sobolev, ← sobolevH1GramOp_inner,
          sobolevH1GramOp_etaH1Sobolev, real_inner_smul_left, h_orth', mul_zero]
      have hu_l2_zero : sobolevH1ToL2 u = 0 := by
        apply etaH1HilbertBasisL2.repr.injective
        ext k
        simp only [etaH1HilbertBasisL2.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        rw [show (etaH1HilbertBasisL2 k : Lp ℝ 2 unitIntervalMeasure) = etaH1Lp k from
          congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k]
        exact hu_l2_orth k
      exact sobolevH1ToL2_injective (hu_l2_zero.trans sobolevH1ToL2.map_zero.symm))

theorem etaH1HilbertBasisSobolev_apply (k : ℕ) :
    etaH1HilbertBasisSobolev k = Real.sqrt (σH1Sq k) • etaH1Sobolev k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- Complete eigenpair classification for `W = Id* ∘ Id : H¹(0, 1) → H¹(0, 1)`:
a non-zero `u ∈ H¹(0, 1)` satisfies `sobolevH1GramOp u = μ • u` if and only if `μ = σH1Sq k` and
`u` is a non-zero scalar multiple of `etaH1Sobolev k` for a unique `k : ℕ`. -/
theorem sobolevH1GramOp_eigenpair_iff {u : SobolevH1Unit} (hu : u ≠ 0) (μ : ℝ) :
    sobolevH1GramOp u = μ • u ↔
      ∃ k : ℕ, μ = σH1Sq k ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • etaH1Sobolev k := by
  constructor
  · intro heig
    let b := etaH1HilbertBasisSobolev
    have hb_coe : ∀ n : ℕ, b n = Real.sqrt (σH1Sq n) • etaH1Sobolev n :=
      etaH1HilbertBasisSobolev_apply
    have hexists : ∃ k : ℕ, ⟪b k, u⟫_ℝ ≠ 0 := by
      by_contra! hall
      apply hu
      apply b.repr.injective
      ext k
      simp [b.repr_apply_apply, hall k]
    obtain ⟨k, hk_ne⟩ := hexists
    have hcoeff : ∀ n : ℕ, (σH1Sq n - μ) * ⟪b n, u⟫_ℝ = 0 := by
      intro n
      have h1 : ⟪sobolevH1GramOp (b n), u⟫_ℝ = σH1Sq n * ⟪b n, u⟫_ℝ := by
        rw [hb_coe n, map_smul, sobolevH1GramOp_etaH1Sobolev, smul_comm,
          real_inner_smul_left, ← hb_coe n]
      have h2 : ⟪sobolevH1GramOp (b n), u⟫_ℝ = μ * ⟪b n, u⟫_ℝ := by
        rw [sobolevH1GramOp_inner, real_inner_comm, ← sobolevH1GramOp_inner, heig,
          real_inner_smul_left, real_inner_comm]
      linarith
    have hμ : μ = σH1Sq k := by
      have := (mul_eq_zero.mp (hcoeff k)).resolve_right hk_ne
      linarith
    subst hμ
    have hall_other : ∀ n : ℕ, n ≠ k → ⟪b n, u⟫_ℝ = 0 := by
      intro n hnk
      have hne_σ : σH1Sq n - σH1Sq k ≠ 0 := sub_ne_zero.mpr (σH1Sq_strictAnti.injective.ne hnk)
      exact (mul_eq_zero.mp (hcoeff n)).resolve_left hne_σ
    have hu_eq : u = ⟪b k, u⟫_ℝ • b k := by
      apply b.repr.injective
      ext n
      rw [b.repr_apply_apply, map_smul, b.repr_self]
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [hnk, hall_other n hnk]
    refine ⟨k, rfl, ⟪b k, u⟫_ℝ * Real.sqrt (σH1Sq k),
      mul_ne_zero hk_ne (Real.sqrt_ne_zero'.mpr (σH1Sq_pos k)), ?_⟩
    exact hu_eq.trans (by rw [hb_coe k, smul_smul])
  · rintro ⟨k, rfl, c, _, rfl⟩
    rw [map_smul, sobolevH1GramOp_etaH1Sobolev, smul_comm]

/-- Complete statement of the `H¹(0, 1)` singular-value and eigenbasis theorem:
`L₂`-orthonormality, variational and operator eigenvalue equations, completeness of the basis,
exhaustion of all eigenvalues/eigenfunctions, and uniform `√2` bound. -/
theorem h1_embedding_singular_values_and_basis :
    (∀ k l : ℕ, (∫ x in (0 : ℝ)..1, etaH1 k x * etaH1 l x) = if k = l then 1 else 0) ∧
    (∀ k : ℕ, sobolevH1GramOp (etaH1Sobolev k) = σH1Sq k • etaH1Sobolev k) ∧
    (∀ {u : SobolevH1Unit}, u ≠ 0 → ∀ μ : ℝ,
      sobolevH1GramOp u = μ • u ↔
        ∃ k : ℕ, μ = σH1Sq k ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • etaH1Sobolev k) ∧
    (∀ (k : ℕ) (x : ℝ), |etaH1 k x| ≤ Real.sqrt 2) :=
  ⟨etaH1_orthonormal_L2, sobolevH1GramOp_etaH1Sobolev,
    fun hu μ ↦ sobolevH1GramOp_eigenpair_iff hu μ, etaH1_abs_le_sqrt_two⟩

/-- Spectral truncation error bound `\eqref{eq:R}` for the `H¹(0, 1)` eigenbasis. -/
theorem h1_spectral_truncation_bound (f : SobolevH1Unit) (m : ℕ) :
    let Vm : Submodule ℝ (Lp ℝ 2 unitIntervalMeasure) :=
      Submodule.span ℝ (etaH1Lp '' (Finset.range m : Set ℕ))
    ‖sobolevH1ToL2 f - ∑ k ∈ Finset.range m, ⟪etaH1Lp k, sobolevH1ToL2 f⟫_ℝ • etaH1Lp k‖ ^ 2 =
        (∑' k : ℕ, (‖⟪etaH1HilbertBasisSobolev (k + m), f⟫_ℝ‖ *
          Real.sqrt (σH1Sq (k + m))) ^ 2) ∧
      ‖sobolevH1ToL2 f - ∑ k ∈ Finset.range m, ⟪etaH1Lp k, sobolevH1ToL2 f⟫_ℝ • etaH1Lp k‖ ^ 2 ≤
        ‖f‖ ^ 2 * σH1Sq m ∧
      (⨅ v : Vm, ‖sobolevH1ToL2 f - (v : Lp ℝ 2 unitIntervalMeasure)‖ ^ 2) ≤
        ‖f‖ ^ 2 * σH1Sq m := by
  let σ : ℕ → ℝ := fun k ↦ Real.sqrt (σH1Sq k)
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ Real.sqrt_pos.mpr (σH1Sq_pos k)
  have hσ_anti : Antitone σ := fun j k hjk ↦ Real.sqrt_le_sqrt (σH1Sq_antitone hjk)
  have h_η : ∀ k : ℕ,
      (σ k)⁻¹ • sobolevH1ToL2 (etaH1HilbertBasisSobolev k) = etaH1Lp k := by
    intro k
    rw [etaH1HilbertBasisSobolev_apply, map_smul, sobolevH1ToL2_etaH1Sobolev, smul_smul]
    change ((σ k)⁻¹ * σ k) • etaH1Lp k = etaH1Lp k
    rw [inv_mul_cancel₀ (hσ_pos k).ne', one_smul]
  have h_η_fun :
      (fun k : ℕ ↦ (σ k)⁻¹ • sobolevH1ToL2 (etaH1HilbertBasisSobolev k)) =
        etaH1Lp := funext h_η
  have h_orth : ∀ k l : ℕ,
      ⟪sobolevH1ToL2 (etaH1HilbertBasisSobolev k),
        sobolevH1ToL2 (etaH1HilbertBasisSobolev l)⟫_ℝ =
        if k = l then σ k ^ 2 else 0 := by
    intro k l
    rw [etaH1HilbertBasisSobolev_apply, etaH1HilbertBasisSobolev_apply, map_smul, map_smul,
      sobolevH1ToL2_etaH1Sobolev, sobolevH1ToL2_etaH1Sobolev,
      real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp orthonormal_etaH1Lp k l]
    by_cases hkl : k = l
    · subst hkl; simp [σ, sq]
    · simp [hkl]
  have hspec := sobolev_spectral_truncation_bound sobolevH1ToL2 etaH1HilbertBasisSobolev σ
    hσ_pos hσ_anti h_orth f m
  have hbest := sobolev_bestApprox_truncation_bound sobolevH1ToL2 etaH1HilbertBasisSobolev σ
    hσ_pos hσ_anti h_orth f m
  dsimp only at hspec hbest
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hspec hbest
  rw [h_η_fun] at hbest
  simp_rw [h_η] at hspec
  rw [show σ m ^ 2 = σH1Sq m from Real.sq_sqrt (σH1Sq_pos m).le] at hspec hbest
  exact ⟨hspec.1, hspec.2, hbest⟩

end Papers.arxiv_2204_04436
