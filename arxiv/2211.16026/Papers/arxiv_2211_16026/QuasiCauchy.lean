module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibel Ersan,
"A variation of continuity in $n$-normed spaces", arXiv:2211.16026 (v1),
https://arxiv.org/abs/2211.16026. Original paper copyright (c) 2022 Sibel Ersan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Normed.NNormedSpace.InnerProduct
public import Papers.arxiv_2211_16026.Defs

import PaperLib.Analysis.Normed.NNormedSpace.Topology

/-!
# `s`-Quasi-Cauchy Sequences, `Δ_s(X)`, and `s`-Ward Compactness in `n`-Normed Spaces

This module formalizes the topological sequence equivalences, quantifier-order counterexamples,
positive-threshold and 1-based shift characterizations, `s`-quasi-Cauchy inclusion hierarchy,
linear space structure `Δ_s(X)`, `s`-ward compactness permanence properties, and the equivalence
between total boundedness and `s`-ward compactness from Sections 1 and 2 of Sibel Ersan,
*A variation of continuity in $n$-normed spaces*, `arXiv:2211.16026v1`.

## Main declarations

- `Papers.arxiv_2211_16026.isNNormConvergentTo_iff_tendsto`,
  `Papers.arxiv_2211_16026.isNNormCauchySeq_iff_cauchySeq`,
  `Papers.arxiv_2211_16026.completeSpace_iff_forall_isNNormCauchySeq_converges`,
  `Papers.arxiv_2211_16026.completeSpace_iff_isNBanachSpace`: coordinatewise `n`-norm sequence
  equivalences and first-countable `n`-Banach completeness (`IsNBanachSpace`).
- `Papers.arxiv_2211_16026.isNNormConvergentTo_iff_exists_pos`,
  `Papers.arxiv_2211_16026.isNNormCauchySeq_iff_exists_pos`,
  `Papers.arxiv_2211_16026.isSQuasiCauchy_iff_eps_pos`,
  `Papers.arxiv_2211_16026.isNNormConvergentTo_shift_iff`,
  `Papers.arxiv_2211_16026.isNNormCauchySeq_shift_iff`,
  `Papers.arxiv_2211_16026.isSQuasiCauchy_shift_iff`: positive-threshold and 1-based shift lemmas.
- `Papers.arxiv_2211_16026.not_uniform_aux_convergent_pos_inv_smul`,
  `Papers.arxiv_2211_16026.not_uniform_aux_cauchy_pos_inv_smul`,
  `Papers.arxiv_2211_16026.euclidean2HarmonicSeq_converges_and_not_uniform_aux`: harmonic-ray
  convergence and swapped quantifier-order refutations on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2211_16026.isSQuasiCauchy_iff_tendsto_fwdDiff`,
  `Papers.arxiv_2211_16026.IsQuasiCauchy.isSQuasiCauchy`,
  `Papers.arxiv_2211_16026.exists_isSQuasiCauchy_not_isQuasiCauchy`,
  `Papers.arxiv_2211_16026.cauchySeq_isSQuasiCauchy`,
  `Papers.arxiv_2211_16026.sQuasiCauchySubmodule`: inclusion hierarchy and vector space `Δ_s(X)`.
- `Papers.arxiv_2211_16026.IsSWardCompact.mono`, `Papers.arxiv_2211_16026.IsSWardCompact.union`,
  `Papers.arxiv_2211_16026.totallyBounded_isSWardCompact`,
  `Papers.arxiv_2211_16026.IsSWardCompact.totallyBounded`,
  `Papers.arxiv_2211_16026.totallyBounded_iff_isSWardCompact`: `s`-ward compactness permanence,
  Lemma 2.1, and Theorem 2.2.

## Formalization Notes

One statement note applies to Definitions 1.2–1.3 in `main.tex`
(see `Papers/arxiv_2211_16026/README.md`, `## Formalization Notes`): Equations (3)–(4) place
`∀ μ₁, …, μ_{n-1} ∈ X` after `∃ k̃` / `∃ t₀`, forcing eventual constancy. `IsNNormConvergentTo`
and `IsNNormCauchySeq` quantify `μ` outside `∀ ε > 0, ∃ k₀`, while
`not_uniform_aux_convergent_pos_inv_smul` and `not_uniform_aux_cauchy_pos_inv_smul` refute the
swapped order even for `0 < k₀` / `0 < t₀`.
-/

public section

namespace Papers.arxiv_2211_16026

open scoped BigOperators Topology Uniformity
open PaperLib
open NNorm NNormedSpace

/-! ### Section 1 equivalences and quantifier-order counterexamples -/

section SeqEquivalences

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- Equivalence between `IsNNormConvergentTo n x ζ` and filter convergence `x → ζ` in the
canonical locally convex topology of `X`. -/
theorem isNNormConvergentTo_iff_tendsto {x : ℕ → X} {ζ : X} :
    IsNNormConvergentTo n x ζ ↔ Filter.Tendsto x Filter.atTop (𝓝 ζ) := by
  rw [isNNormConvergentTo_def]; exact (tendsto_atTop_nhds_iff (n := n)).symm

/-- Equivalence between `IsNNormCauchySeq n x` and `CauchySeq x` in the canonical additive-group
uniformity of `X`. -/
theorem isNNormCauchySeq_iff_cauchySeq {x : ℕ → X} :
    IsNNormCauchySeq n x ↔ CauchySeq x := by
  rw [isNNormCauchySeq_def]; exact (cauchySeq_iff (n := n)).symm

/-- In a first-countable `n`-normed space, uniform completeness (`CompleteSpace X`) is equivalent
to `n`-Banach sequential completeness: every `n`-norm Cauchy sequence converges in `X`. -/
theorem completeSpace_iff_forall_isNNormCauchySeq_converges [FirstCountableTopology X] :
    CompleteSpace X ↔
      ∀ x : ℕ → X, IsNNormCauchySeq n x → ∃ ζ : X, IsNNormConvergentTo n x ζ := by
  rw [completeSpace_iff_forall_cauchySeq_tendsto]
  refine forall_congr' fun x ↦ imp_congr (isNNormCauchySeq_iff_cauchySeq (n := n)).symm ?_
  exact exists_congr fun ζ ↦ (isNNormConvergentTo_iff_tendsto (n := n)).symm

/-- In a first-countable `n`-normed space, `CompleteSpace X` matches `IsNBanachSpace n X`. -/
theorem completeSpace_iff_isNBanachSpace [FirstCountableTopology X] :
    CompleteSpace X ↔ IsNBanachSpace n X := by
  rw [isNBanachSpace_def]; exact completeSpace_iff_forall_isNNormCauchySeq_converges (n := n)

/-- Positive-integer threshold characterization of `IsNNormConvergentTo`. -/
theorem isNNormConvergentTo_iff_exists_pos {x : ℕ → X} {ζ : X} :
    IsNNormConvergentTo n x ζ ↔
      ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
        ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, nnorm (n := n) (nnormCons (x k - ζ) μ) < ε := by
  rw [isNNormConvergentTo_def]
  exact forall₃_congr fun μ ε _ ↦
    ⟨fun ⟨k₀, hk₀⟩ ↦ ⟨max k₀ 1, by omega, fun k hk ↦ hk₀ k (le_trans (le_max_left k₀ 1) hk)⟩,
      fun ⟨k₀, _, hk₀⟩ ↦ ⟨k₀, hk₀⟩⟩

/-- Positive-integer threshold characterization of `IsNNormCauchySeq`. -/
theorem isNNormCauchySeq_iff_exists_pos {x : ℕ → X} :
    IsNNormCauchySeq n x ↔
      ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
        ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ k ≥ t₀, ∀ m ≥ t₀,
          nnorm (n := n) (nnormCons (x k - x m) μ) < ε := by
  rw [isNNormCauchySeq_def]
  exact forall₃_congr fun μ ε _ ↦
    ⟨fun ⟨t₀, ht₀⟩ ↦ ⟨max t₀ 1, by omega, fun k hk m hm ↦
      ht₀ k (le_trans (le_max_left t₀ 1) hk) m (le_trans (le_max_left t₀ 1) hm)⟩,
      fun ⟨t₀, _, ht₀⟩ ↦ ⟨t₀, ht₀⟩⟩

/-- `1`-based index shift invariance of `IsNNormConvergentTo`. -/
theorem isNNormConvergentTo_shift_iff {x : ℕ → X} {ζ : X} :
    IsNNormConvergentTo n (fun k ↦ x (k + 1)) ζ ↔ IsNNormConvergentTo n x ζ := by
  simp only [isNNormConvergentTo_iff_tendsto, Filter.tendsto_add_atTop_iff_nat]

/-- `1`-based index shift invariance of `IsNNormCauchySeq`. -/
theorem isNNormCauchySeq_shift_iff {x : ℕ → X} :
    IsNNormCauchySeq n (fun k ↦ x (k + 1)) ↔ IsNNormCauchySeq n x := by
  rw [isNNormCauchySeq_def, isNNormCauchySeq_def]
  refine forall₃_congr fun μ ε _ ↦ ⟨fun ⟨t₀, ht₀⟩ ↦ ⟨t₀ + 1, fun k hk m hm ↦ ?_⟩,
    fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun k hk m hm ↦ ht₀ (k + 1) (by omega) (m + 1) (by omega)⟩⟩
  have hk1 : k - 1 + 1 = k := by omega
  have hm1 : m - 1 + 1 = m := by omega
  rw [← hk1, ← hm1]; exact ht₀ (k - 1) (by omega) (m - 1) (by omega)

/-- For any vector `v : X`, the harmonic ray `k ↦ (k + 1)⁻¹ • v` converges to `0` in the `n`-norm
topology. -/
theorem isNNormConvergentTo_inv_smul {v : X} :
    IsNNormConvergentTo n (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • v) 0 := by
  rw [isNNormConvergentTo_iff_tendsto_nnorm]
  intro μ
  have hfun : (fun k : ℕ ↦ nnorm (n := n) (nnormCons (((k + 1 : ℝ)⁻¹) • v - 0) μ)) =
      fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * nnorm (n := n) (nnormCons v μ) := by
    ext k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [sub_zero, nnorm_nnormCons_smul, abs_of_pos (inv_pos.mpr hpos)]
  rw [hfun]
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
    (nnorm (n := n) (nnormCons v μ))

/-- For any vector `v : X`, the harmonic ray `k ↦ (k + 1)⁻¹ • v` is Cauchy in the `n`-norm
sense. -/
theorem isNNormCauchySeq_inv_smul {v : X} :
    IsNNormCauchySeq n (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • v) :=
  (isNNormCauchySeq_iff_cauchySeq (n := n)).mpr
    (((isNNormConvergentTo_iff_tendsto (n := n)).mp
      (isNNormConvergentTo_inv_smul (n := n))).cauchySeq)

/-- For any nonzero vector `v ≠ 0`, the harmonic ray `k ↦ (k + 1)⁻¹ • v` violates the
uniform-in-`μ` convergence condition `∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ μ, ‖x_k - 0, μ‖ < ε`. -/
theorem not_uniform_aux_convergent_inv_smul {v : X} (hv : v ≠ 0) :
    ¬ (∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ μ : Fin (n - 1) → X,
        nnorm (n := n) (nnormCons (((k + 1 : ℝ)⁻¹) • v - 0) μ) < ε) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((uniform_aux_tendsto_iff_eventually_eq (n := n)).mp h)
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact hv ((smul_eq_zero.mp (hN N le_rfl)).resolve_left (inv_ne_zero hpos.ne'))

/-- Even with positive threshold `0 < k₀`, the swapped quantifier order for convergence fails
along `k ↦ (k + 1)⁻¹ • v` for any `v ≠ 0`. -/
theorem not_uniform_aux_convergent_pos_inv_smul {v : X} (hv : v ≠ 0) :
    ¬ (∀ ε > 0, ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ μ : Fin (n - 1) → X,
        nnorm (n := n) (nnormCons (((k + 1 : ℝ)⁻¹) • v - 0) μ) < ε) := fun h ↦
  not_uniform_aux_convergent_inv_smul (n := n) hv fun ε hε ↦
    let ⟨k₀, _, hk₀⟩ := h ε hε; ⟨k₀, hk₀⟩

/-- For any nonzero vector `v ≠ 0`, the harmonic ray `k ↦ (k + 1)⁻¹ • v` violates the
uniform-in-`μ` Cauchy condition `∀ ε > 0, ∃ t₀, ∀ k ≥ t₀, ∀ m ≥ t₀, ∀ μ, ‖x_k - x_m, μ‖ < ε`. -/
theorem not_uniform_aux_cauchy_inv_smul {v : X} (hv : v ≠ 0) :
    ¬ (∀ ε > 0, ∃ t₀ : ℕ, ∀ k ≥ t₀, ∀ m ≥ t₀, ∀ μ : Fin (n - 1) → X,
        nnorm (n := n) (nnormCons (((k + 1 : ℝ)⁻¹) • v - ((m + 1 : ℝ)⁻¹) • v) μ) < ε) := by
  intro h
  obtain ⟨ζ, hζ⟩ := (uniform_aux_cauchy_iff_eventually_const (n := n)).mp h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hζ
  have hdiff : (((N + 1 : ℝ)⁻¹ - ((N + 1 : ℕ) + 1 : ℝ)⁻¹)) • v = 0 := by
    rw [sub_smul, hN N le_rfl, hN (N + 1) (Nat.le_succ N), sub_self]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : ((N : ℝ) + 1) < ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hinv_lt : (((N + 1 : ℕ) : ℝ) + 1)⁻¹ < ((N : ℝ) + 1)⁻¹ := inv_strictAnti₀ hpos hlt
  exact hv ((smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hinv_lt.ne'))

/-- Even with positive threshold `0 < t₀`, the swapped quantifier order for Cauchyness fails
along `k ↦ (k + 1)⁻¹ • v` for any `v ≠ 0`. -/
theorem not_uniform_aux_cauchy_pos_inv_smul {v : X} (hv : v ≠ 0) :
    ¬ (∀ ε > 0, ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ k ≥ t₀, ∀ m ≥ t₀, ∀ μ : Fin (n - 1) → X,
        nnorm (n := n) (nnormCons (((k + 1 : ℝ)⁻¹) • v - ((m + 1 : ℝ)⁻¹) • v) μ) < ε) := fun h ↦
  not_uniform_aux_cauchy_inv_smul (n := n) hv fun ε hε ↦
    let ⟨t₀, _, ht₀⟩ := h ε hε; ⟨t₀, ht₀⟩

end SeqEquivalences

/-- Concrete harmonic sequence `k ↦ ((k + 1)⁻¹, 0)` along the first standard basis vector in the
planar Gram `2`-normed space `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidean2HarmonicSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((k + 1 : ℝ)⁻¹) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `euclidean2HarmonicSeq`. -/
theorem euclidean2HarmonicSeq_def (k : ℕ) :
    euclidean2HarmonicSeq k = ((k + 1 : ℝ)⁻¹) • EuclideanSpace.single 0 (1 : ℝ) := by rfl

@[simp, grind =]
theorem euclidean2HarmonicSeq_apply (k : ℕ) (i : Fin 2) :
    euclidean2HarmonicSeq k i = if i = 0 then (k + 1 : ℝ)⁻¹ else 0 := by
  simp [euclidean2HarmonicSeq]

/-- Concrete planar realization on `EuclideanSpace ℝ (Fin 2)`: `euclidean2HarmonicSeq` converges
to `0` and is Cauchy for the Gram `2`-norm, while failing both uniform-in-`μ` quantifier
conditions. -/
theorem euclidean2HarmonicSeq_converges_and_not_uniform_aux :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsNNormConvergentTo 2 euclidean2HarmonicSeq 0 ∧
      IsNNormCauchySeq 2 euclidean2HarmonicSeq ∧
      ¬ (∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ μ : Fin 1 → EuclideanSpace ℝ (Fin 2),
          nnorm (n := 2) (nnormCons (euclidean2HarmonicSeq k - 0) μ) < ε) ∧
      ¬ (∀ ε > 0, ∃ t₀ : ℕ, ∀ k ≥ t₀, ∀ m ≥ t₀, ∀ μ : Fin 1 → EuclideanSpace ℝ (Fin 2),
          nnorm (n := 2) (nnormCons (euclidean2HarmonicSeq k - euclidean2HarmonicSeq m) μ) <
            ε) := by
  let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  exact ⟨isNNormConvergentTo_inv_smul (n := 2), isNNormCauchySeq_inv_smul (n := 2),
    not_uniform_aux_convergent_inv_smul (n := 2) he0,
    not_uniform_aux_cauchy_inv_smul (n := 2) he0⟩

/-! ### `s`-Quasi-Cauchy characterizations, hierarchy, and the vector space `Δ_s(X)` -/

section QuasiCauchyHierarchy

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- A sequence `x : ℕ → X` is `s`-quasi-Cauchy if and only if its step-`s` forward difference
`fwdDiff s x` converges to `0` in the canonical topology of `X`. -/
theorem isSQuasiCauchy_iff_tendsto_fwdDiff {s : ℕ} {x : ℕ → X} :
    IsSQuasiCauchy n s x ↔ Filter.Tendsto (fwdDiff s x) Filter.atTop (𝓝 0) := by
  rw [isSQuasiCauchy_def, tendsto_nhds_iff (n := n)]; simp only [sub_zero]

/-- Positive-integer threshold characterization of `IsSQuasiCauchy`. -/
theorem isSQuasiCauchy_iff_eps_pos {s : ℕ} {x : ℕ → X} :
    IsSQuasiCauchy n s x ↔
      ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
        ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, nnorm (n := n) (nnormCons (fwdDiff s x k) μ) < ε := by
  rw [isSQuasiCauchy_iff_eps]
  exact forall₃_congr fun μ ε _ ↦
    ⟨fun ⟨k₀, hk₀⟩ ↦ ⟨max k₀ 1, by omega, fun k hk ↦ hk₀ k (le_trans (le_max_left k₀ 1) hk)⟩,
      fun ⟨k₀, _, hk₀⟩ ↦ ⟨k₀, hk₀⟩⟩

/-- `1`-based index shift invariance of `IsSQuasiCauchy`. -/
theorem isSQuasiCauchy_shift_iff {s : ℕ} {x : ℕ → X} :
    IsSQuasiCauchy n s (fun k ↦ x (k + 1)) ↔ IsSQuasiCauchy n s x := by
  rw [isSQuasiCauchy_iff_tendsto_fwdDiff, isSQuasiCauchy_iff_tendsto_fwdDiff]
  have hshift : fwdDiff s (fun k ↦ x (k + 1)) = fun k ↦ fwdDiff s x (k + 1) := by
    ext k; simp [Nat.add_right_comm]
  rw [hshift, Filter.tendsto_add_atTop_iff_nat]

/-- Every quasi-Cauchy (`1`-quasi-Cauchy) sequence in an `n`-normed space is `s`-quasi-Cauchy for
every step `s : ℕ`, via the telescoping sum `Δ_s x_k = ∑_{j < s} Δ_1 x_{k + j}`. -/
theorem IsQuasiCauchy.isSQuasiCauchy {x : ℕ → X} (hx : IsQuasiCauchy n x) (s : ℕ) :
    IsSQuasiCauchy n s x := by
  have hx' : Filter.Tendsto (fwdDiff 1 x) Filter.atTop (𝓝 0) :=
    (isSQuasiCauchy_iff_tendsto_fwdDiff (n := n) (s := 1)).mp hx
  rw [isSQuasiCauchy_iff_tendsto_fwdDiff, funext (fwdDiff_eq_sum s x)]
  induction s with
  | zero => simp [tendsto_const_nhds]
  | succ s ih =>
    simp_rw [Finset.sum_range_succ]
    simpa using ih.add (hx'.comp (Filter.tendsto_add_atTop_nat s))

/-- For every step `2 ≤ s`, there exists an `s`-quasi-Cauchy sequence in `X` that is not
quasi-Cauchy (`1`-quasi-Cauchy), witnessing strictness of the `s`-quasi-Cauchy inclusion. -/
theorem exists_isSQuasiCauchy_not_isQuasiCauchy {s : ℕ} (hs : 2 ≤ s) :
    ∃ x : ℕ → X, IsSQuasiCauchy n s x ∧ ¬ IsQuasiCauchy n x := by
  obtain ⟨v, hv⟩ := NNormedSpace.exists_linearIndependent (n := n) (X := X)
  let v₀ : X := v ⟨0, pos (n := n) (X := X)⟩
  have hv₀ : v₀ ≠ 0 := hv.ne_zero _
  let x : ℕ → X := fun k ↦ if k % s = 0 then v₀ else 0
  refine ⟨x, ?_, ?_⟩
  · rw [isSQuasiCauchy_iff_tendsto_fwdDiff]
    have hper : fwdDiff s x = 0 := by ext k; simp [x, Nat.add_mod_right]
    rw [hper]
    exact tendsto_const_nhds
  · intro hqc
    have ht : Filter.Tendsto (fwdDiff 1 x) Filter.atTop (𝓝 0) :=
      (isSQuasiCauchy_iff_tendsto_fwdDiff (n := n)).mp hqc
    have hmono : StrictMono (fun m : ℕ ↦ m * s) :=
      fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab (by omega)
    have hsub : Filter.Tendsto (fun m : ℕ ↦ fwdDiff 1 x (m * s)) Filter.atTop (𝓝 0) :=
      ht.comp hmono.tendsto_atTop
    have heval : (fun m : ℕ ↦ fwdDiff 1 x (m * s)) = fun _ : ℕ ↦ -v₀ := by
      ext m
      have hm0 : (m * s) % s = 0 := Nat.mul_mod_left m s
      have hm1 : (m * s + 1) % s = 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      simp [x, hm0, hm1]
    rw [heval] at hsub
    let _ : T2Space X := t2Space (n := n) (X := X)
    exact hv₀ (neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hsub))

/-- Every Cauchy sequence in an `n`-normed space is `s`-quasi-Cauchy for any step `s : ℕ`. -/
theorem cauchySeq_isSQuasiCauchy {x : ℕ → X} (hx : CauchySeq x) (s : ℕ) :
    IsSQuasiCauchy n s x := by
  rw [isSQuasiCauchy_iff_eps]
  intro μ ε hε
  obtain ⟨t₀, ht₀⟩ := (cauchySeq_iff (n := n)).mp hx μ ε hε
  exact ⟨t₀, fun k hk ↦ ht₀ (k + s) (Nat.le_add_right_of_le hk) k hk⟩

/-- Every `IsNNormCauchySeq` sequence is `s`-quasi-Cauchy for any step `s : ℕ`. -/
theorem IsNNormCauchySeq.isSQuasiCauchy {x : ℕ → X} (hx : IsNNormCauchySeq n x) (s : ℕ) :
    IsSQuasiCauchy n s x :=
  cauchySeq_isSQuasiCauchy ((isNNormCauchySeq_iff_cauchySeq (n := n)).mp hx) s

/-- Every convergent sequence in an `n`-normed space is `s`-quasi-Cauchy for any step `s : ℕ`. -/
theorem tendsto_isSQuasiCauchy {x : ℕ → X} {ζ : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 ζ)) (s : ℕ) :
    IsSQuasiCauchy n s x :=
  cauchySeq_isSQuasiCauchy hx.cauchySeq s

/-- Every `IsNNormConvergentTo` sequence is `s`-quasi-Cauchy for any step `s : ℕ`. -/
theorem IsNNormConvergentTo.isSQuasiCauchy {x : ℕ → X} {ζ : X}
    (hx : IsNNormConvergentTo n x ζ) (s : ℕ) :
    IsSQuasiCauchy n s x :=
  tendsto_isSQuasiCauchy ((isNNormConvergentTo_iff_tendsto (n := n)).mp hx) s

/-- The sequence of partial sums `N ↦ ∑ i ∈ Finset.range N, a i` of any convergent series in an
`n`-normed space is `s`-quasi-Cauchy for every step `s : ℕ`. -/
theorem hasSum_isSQuasiCauchy_partialSums {a : ℕ → X} {ζ : X} (ha : HasSum a ζ) (s : ℕ) :
    IsSQuasiCauchy n s (fun N ↦ ∑ i ∈ Finset.range N, a i) :=
  tendsto_isSQuasiCauchy ha.tendsto_sum_nat s

/-- The sum of two `s`-quasi-Cauchy sequences in an `n`-normed space is `s`-quasi-Cauchy. -/
theorem IsSQuasiCauchy.add {s : ℕ} {x y : ℕ → X}
    (hx : IsSQuasiCauchy n s x) (hy : IsSQuasiCauchy n s y) :
    IsSQuasiCauchy n s (x + y) := by
  rw [isSQuasiCauchy_iff_tendsto_fwdDiff] at hx hy ⊢
  rw [show fwdDiff s (x + y) =
    fun k ↦ fwdDiff s x k + fwdDiff s y k from funext (fwdDiff_add s x y)]
  simpa using hx.add hy

/-- Negation preserves `s`-quasi-Cauchyness in an `n`-normed space. -/
theorem IsSQuasiCauchy.neg {s : ℕ} {x : ℕ → X} (hx : IsSQuasiCauchy n s x) :
    IsSQuasiCauchy n s (-x) := by
  rw [isSQuasiCauchy_iff_tendsto_fwdDiff] at hx ⊢
  rw [show fwdDiff s (-x) = fun k ↦ -fwdDiff s x k from funext (fwdDiff_neg s x)]
  simpa using hx.neg

/-- Subtraction preserves `s`-quasi-Cauchyness in an `n`-normed space. -/
theorem IsSQuasiCauchy.sub {s : ℕ} {x y : ℕ → X}
    (hx : IsSQuasiCauchy n s x) (hy : IsSQuasiCauchy n s y) :
    IsSQuasiCauchy n s (x - y) := by
  rw [isSQuasiCauchy_iff_tendsto_fwdDiff] at hx hy ⊢
  rw [show fwdDiff s (x - y) =
    fun k ↦ fwdDiff s x k - fwdDiff s y k from funext (fwdDiff_sub s x y)]
  simpa using hx.sub hy

/-- Real scalar multiplication preserves `s`-quasi-Cauchyness in an `n`-normed space. -/
theorem IsSQuasiCauchy.smul {s : ℕ} {x : ℕ → X} (c : ℝ) (hx : IsSQuasiCauchy n s x) :
    IsSQuasiCauchy n s (c • x) := by
  rw [isSQuasiCauchy_def] at hx ⊢; intro μ
  have hsmul : (fun k ↦ nnorm (n := n) (nnormCons (fwdDiff s (c • x) k) μ)) =
      fun k ↦ |c| * nnorm (n := n) (nnormCons (fwdDiff s x k) μ) := by
    ext k; rw [fwdDiff_smul, nnorm_nnormCons_smul]
  rw [hsmul]; simpa using (hx μ).const_mul |c|

end QuasiCauchyHierarchy

/-- The real vector space `Δ_s(X)` of all `s`-quasi-Cauchy sequences in an `n`-normed space `X`,
realized as an `ℝ`-submodule of `ℕ → X`. -/
def sQuasiCauchySubmodule (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) :
    Submodule ℝ (ℕ → X) where
  carrier := {x : ℕ → X | IsSQuasiCauchy n s x}
  zero_mem' := isSQuasiCauchy_const s 0
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.smul c

section SubmoduleAPI

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- Definitional carrier characterization of `sQuasiCauchySubmodule`. -/
theorem sQuasiCauchySubmodule_def (s : ℕ) :
    (sQuasiCauchySubmodule n X s : Set (ℕ → X)) = {x : ℕ → X | IsSQuasiCauchy n s x} := by rfl

@[simp, grind =]
theorem mem_sQuasiCauchySubmodule {s : ℕ} {x : ℕ → X} :
    x ∈ sQuasiCauchySubmodule n X s ↔ IsSQuasiCauchy n s x := by rfl

end SubmoduleAPI

/-! ### `s`-Ward compactness permanence, Lemma 2.1, and Theorem 2.2 -/

private lemma exists_cauchySeq_subseq_of_totallyBounded {X : Type*} [AddGroup X]
    [UniformSpace X] [IsUniformAddGroup X] [FirstCountableTopology X]
    {A : Set X} (hA : TotallyBounded A) {x : ℕ → X} (hx : ∀ k, x k ∈ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ) := by
  have : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hf_le : Filter.map x Filter.atTop ≤ Filter.principal A :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hx))
  obtain ⟨c, hc_le, hc_cauchy⟩ :=
    totallyBounded_iff_filter.mp hA (Filter.map x Filter.atTop) Filter.map_neBot hf_le
  obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (𝓤 X)
  choose S hSc hSV using fun r ↦
    (cauchy_iff.mp hc_cauchy).2 (V r) (hV.toHasBasis.mem_of_mem trivial)
  let T : ℕ → Set X := fun r ↦ ⋂ j ∈ Finset.range (r + 1), S j
  have hTc : ∀ r, T r ∈ c := fun r ↦
    (Finset.iInter_mem_sets (Finset.range (r + 1))).mpr fun j _ ↦ hSc j
  have hTS : ∀ r, T r ⊆ S r := fun r z hz ↦ by
    simp only [T, Set.mem_iInter, Finset.mem_range] at hz; exact hz r (Nat.lt_succ_self r)
  have hT_anti : Antitone T := fun r₁ r₂ hr z hz ↦ by
    simp only [T, Set.mem_iInter, Finset.mem_range] at hz ⊢
    exact fun j hj ↦ hz j (Nat.lt_of_lt_of_le hj (Nat.add_le_add_right hr 1))
  have hTV : ∀ r, T r ×ˢ T r ⊆ V r := fun r _ hp ↦ hSV r ⟨hTS r hp.1, hTS r hp.2⟩
  have hfreq : ∀ r, ∃ᶠ k in Filter.atTop, x k ∈ T r := by
    intro r hnot
    have hcompl : (T r)ᶜ ∈ c := hc_le hnot
    obtain ⟨w, hw1, hw2⟩ := hc_cauchy.1.nonempty_of_mem (Filter.inter_mem (hTc r) hcompl)
    exact hw2 hw1
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨φ, hφ_mono, hV.toHasBasis.cauchySeq_iff.mpr fun N _ ↦ ⟨N, fun k hk m hm ↦ ?_⟩⟩
  exact hTV N ⟨hT_anti hk (hφ_mem k), hT_anti hm (hφ_mem m)⟩

section SWardCompactness

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- Every subset `B ⊆ A` of an `s`-ward compact set `A` is `s`-ward compact. -/
theorem IsSWardCompact.mono {s : ℕ} {A B : Set X}
    (hA : IsSWardCompact n s A) (hBA : B ⊆ A) : IsSWardCompact n s B := by
  rw [isSWardCompact_def] at hA ⊢; exact fun x hxB ↦ hA x fun k ↦ hBA (hxB k)

/-- Every ward compact (`1`-ward compact) subset of an `n`-normed space is `s`-ward compact for
any step `s : ℕ`. -/
theorem IsWardCompact.isSWardCompact {A : Set X} (hA : IsWardCompact n A) (s : ℕ) :
    IsSWardCompact n s A := by
  change IsSWardCompact n 1 A at hA
  rw [isSWardCompact_def] at hA ⊢
  intro x hxA; obtain ⟨φ, hφ, hqc⟩ := hA x hxA; exact ⟨φ, hφ, IsQuasiCauchy.isSQuasiCauchy hqc s⟩

/-- The union of two `s`-ward compact subsets of an `n`-normed space is `s`-ward compact. -/
theorem IsSWardCompact.union {s : ℕ} {A B : Set X}
    (hA : IsSWardCompact n s A) (hB : IsSWardCompact n s B) :
    IsSWardCompact n s (A ∪ B) := by
  rw [isSWardCompact_def] at hA hB ⊢
  intro x hxAB
  have hfreq : (∃ᶠ k in Filter.atTop, x k ∈ A) ∨ (∃ᶠ k in Filter.atTop, x k ∈ B) := by
    rw [← Filter.frequently_or_distrib]; exact (Filter.Eventually.of_forall hxAB).frequently
  rcases hfreq with hfreqA | hfreqB
  · obtain ⟨ψ, hψ_mono, hψA⟩ := Filter.extraction_of_frequently_atTop hfreqA
    obtain ⟨φ, hφ_mono, hqc⟩ := hA (x ∘ ψ) hψA
    exact ⟨ψ ∘ φ, hψ_mono.comp hφ_mono, hqc⟩
  · obtain ⟨ψ, hψ_mono, hψB⟩ := Filter.extraction_of_frequently_atTop hfreqB
    obtain ⟨φ, hφ_mono, hqc⟩ := hB (x ∘ ψ) hψB
    exact ⟨ψ ∘ φ, hψ_mono.comp hφ_mono, hqc⟩

/-- Any finite indexed union of `s`-ward compact subsets of an `n`-normed space is `s`-ward
compact. -/
theorem isSWardCompact_biUnion {ι : Type*} (F : Finset ι) {P : ι → Set X} {s : ℕ}
    (hP : ∀ i ∈ F, IsSWardCompact n s (P i)) :
    IsSWardCompact n s (⋃ i ∈ F, P i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [isSWardCompact_empty]
  | insert a F' _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hP a (Finset.mem_insert_self a F')).union
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

/-- Every sequentially compact subset of an `n`-normed space is `s`-ward compact for any step
`s : ℕ`. -/
theorem isSeqCompact_isSWardCompact {A : Set X} (hA : IsSeqCompact A) (s : ℕ) :
    IsSWardCompact n s A := by
  rw [isSWardCompact_def]; intro x hxA; obtain ⟨_, _, φ, hφ, hlim⟩ := hA hxA
  exact ⟨φ, hφ, tendsto_isSQuasiCauchy hlim s⟩

/-- In a first-countable `n`-normed space, every sequence in a totally bounded subset `A` admits an
`s`-quasi-Cauchy subsequence for every step `s : ℕ`. -/
theorem totallyBounded_exists_isSQuasiCauchy_subseq [FirstCountableTopology X]
    {A : Set X} (hA : TotallyBounded A) (s : ℕ) {x : ℕ → X} (hx : ∀ k, x k ∈ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSQuasiCauchy n s (x ∘ φ) := by
  obtain ⟨φ, hφ, hcauchy⟩ := exists_cauchySeq_subseq_of_totallyBounded hA hx
  exact ⟨φ, hφ, cauchySeq_isSQuasiCauchy hcauchy s⟩

/-- In a first-countable `n`-normed space, every totally bounded subset `A` is `s`-ward compact for
any step `s : ℕ`. -/
theorem totallyBounded_isSWardCompact [FirstCountableTopology X]
    {A : Set X} (hA : TotallyBounded A) (s : ℕ) :
    IsSWardCompact n s A := by
  rw [isSWardCompact_def]; exact fun _ hx ↦ totallyBounded_exists_isSQuasiCauchy_subseq hA s hx

/-- Every `s`-ward compact subset of an `n`-normed space with positive step `0 < s` is totally
bounded (without requiring first countability). -/
theorem IsSWardCompact.totallyBounded {s : ℕ} (hs : 0 < s) {A : Set X}
    (hA : IsSWardCompact n s A) :
    TotallyBounded A := by
  rw [isSWardCompact_def] at hA
  intro d hd
  by_contra! hnot
  have hex : ∀ t : Set X, t.Finite → ∃ x ∈ A, ∀ y ∈ t, (x, y) ∉ d := by
    intro t ht
    obtain ⟨x, hxA, hxd⟩ := Set.not_subset.mp (hnot t ht)
    rw [Set.mem_iUnion₂] at hxd; push Not at hxd
    exact ⟨x, hxA, fun y hy ↦ hxd y hy⟩
  obtain ⟨u, u_in, hu⟩ : ∃ u : ℕ → X, (∀ k, u k ∈ A) ∧ ∀ k m, m < k → (u k, u m) ∉ d := by
    simpa only [forall_and, Set.forall_mem_image, Set.mem_Iio] using
      Set.seq_of_forall_finite_exists hex
  obtain ⟨φ, hφ, hqc⟩ := hA u u_in
  have htend : Filter.Tendsto (fwdDiff s (u ∘ φ)) Filter.atTop (𝓝 0) :=
    (isSQuasiCauchy_iff_tendsto_fwdDiff (n := n)).mp hqc
  rw [uniformity_eq_comap_nhds_zero_swapped] at hd
  obtain ⟨W, hW, hWd⟩ := Filter.mem_comap.mp hd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hW)
  exact hu (φ (N + s)) (φ N) (hφ (Nat.lt_add_of_pos_right hs)) (hWd (hN N le_rfl))

/-- In a first-countable `n`-normed space, a subset `A` is totally bounded if and only if `A` is
`s`-ward compact for a given positive integer `0 < s`. -/
theorem totallyBounded_iff_isSWardCompact [FirstCountableTopology X] {s : ℕ} (hs : 0 < s)
    {A : Set X} :
    TotallyBounded A ↔ IsSWardCompact n s A :=
  ⟨fun hA ↦ totallyBounded_isSWardCompact hA s, fun hA ↦ hA.totallyBounded hs⟩

/-- In a first-countable `n`-normed space, a subset `A` is totally bounded if and only if `A` is
`s`-ward compact for every positive integer `0 < s`. -/
theorem totallyBounded_iff_forall_isSWardCompact [FirstCountableTopology X] {A : Set X} :
    TotallyBounded A ↔ ∀ s : ℕ, 0 < s → IsSWardCompact n s A :=
  ⟨fun hA s _ ↦ totallyBounded_isSWardCompact hA s, fun h ↦ (h 1 one_pos).totallyBounded one_pos⟩

/-- Every subset of an `n`-normed space is `0`-ward compact, whereas `Set.univ : Set X` is never
totally bounded (confirming sharpness of `0 < s` in `IsSWardCompact.totallyBounded`). -/
theorem isSWardCompact_zero_step (A : Set X) : IsSWardCompact n 0 A := by
  rw [isSWardCompact_def]; exact fun x _ ↦ ⟨id, strictMono_id, isSQuasiCauchy_zero_step (x ∘ id)⟩

end SWardCompactness

/-- The full ambient space `Set.univ : Set X` of an `n`-normed space is not totally bounded, since
auxiliary seminorms are unbounded along any nonzero ray. -/
theorem not_totallyBounded_univ {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] :
    ¬ TotallyBounded (Set.univ : Set X) := by
  intro huniv
  obtain ⟨v, hv⟩ := NNormedSpace.exists_linearIndependent (n := n) (X := X)
  let v₀ : X := v ⟨0, pos (n := n) (X := X)⟩
  obtain ⟨μ, hμ⟩ := exists_nnorm_nnormCons_pos_of_ne_zero (n := n) (hv.ne_zero _)
  let U : SetRel X X := {p : X × X | nnorm (n := n) (nnormCons (p.1 - p.2) μ) < 1}
  have hU : U ∈ 𝓤 X := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    refine Filter.mem_comap.mpr
      ⟨((NNormedSpace.toNNorm (n := n) (X := X)).seminorm μ).ball 0 1,
        Seminorm.ball_mem_nhds (continuous_seminorm (n := n) μ) one_pos, fun p hp ↦ ?_⟩
    simpa [U, Seminorm.mem_ball_zero] using hp
  obtain ⟨t, ht_fin, ht_cov⟩ := huniv U hU
  classical
  let f : X → ℝ := fun y ↦ nnorm (n := n) (nnormCons y μ)
  let M : ℝ := 1 + ∑ y ∈ ht_fin.toFinset, f y
  have hf_nonneg : ∀ y, 0 ≤ f y := fun _ ↦ nnorm_nonneg _
  have hM_gt : ∀ y ∈ t, f y + 1 ≤ M + 1 := fun y hy ↦ by
    have hle : f y ≤ ∑ z ∈ ht_fin.toFinset, f z :=
      Finset.single_le_sum (fun z _ ↦ hf_nonneg z) (ht_fin.mem_toFinset.mpr hy)
    linarith
  have hM1_pos : 0 < M + 1 := by
    have hsum_nn : 0 ≤ ∑ z ∈ ht_fin.toFinset, f z := Finset.sum_nonneg fun z _ ↦ hf_nonneg z
    linarith [show M = 1 + ∑ z ∈ ht_fin.toFinset, f z from rfl]
  let c : ℝ := (M + 1) / f v₀
  have hc_pos : 0 < c := div_pos hM1_pos hμ
  obtain ⟨y, hy_t, hcy⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ (c • v₀)))
  have hlt : nnorm (n := n) (nnormCons (c • v₀ - y) μ) < 1 := hcy
  have htri : f (c • v₀) ≤ nnorm (n := n) (nnormCons (c • v₀ - y) μ) + f y := by
    have h := nnorm_nnormCons_add_le (c • v₀ - y) y μ; rwa [sub_add_cancel] at h
  have hfc : f (c • v₀) = M + 1 := by
    simp only [f, nnorm_nnormCons_smul, abs_of_pos hc_pos, c]; exact div_mul_cancel₀ (M + 1) hμ.ne'
  linarith [hM_gt y hy_t]

end Papers.arxiv_2211_16026
