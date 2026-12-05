module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Juárez-Xochitemol, Edgar Chávez,
   "Quantum jumbled pattern matching", arXiv:2203.00164, https://arxiv.org/abs/2203.00164.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2203_00164.Parikh

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Quantum Pattern Matching and Mateus–Omar Initial Preparation

This module formalizes Section 4 of *Quantum jumbled pattern matching* (`arXiv:2203.00164`,
`main.tex:178–260`): Hamming distance (`main.tex:185–187`, reusing Mathlib's `hammingDist`),
pattern matching with at most `k` differences (`main.tex:188–190`), closest pattern matching
(Definition 3, `main.tex:191–194`), the Mateus–Omar sliding-window initial
superposition Eq. (1) (`main.tex:199–207`), the symbol query function Eq. (2) and
unitary phase oracle Eq. (3) (`main.tex:211–223`), the Grover diffusion operator `D_N`
(`main.tex:231–237`), and the sliding-window subspace reflection intertwining with `D_{N - M + 1}`.

## Main definitions

* `Papers.arxiv_2203_00164.hammingDistance`: Hamming distance on fixed-length strings (reusing
  `hammingDist`).
* `Papers.arxiv_2203_00164.kDifferencesMatches`: starting indices whose window has Hamming
  distance at most `k` from a query pattern (`main.tex:188–190`).
* `Papers.arxiv_2203_00164.minHammingDist`, `Papers.arxiv_2203_00164.IsClosestPatternMatch`:
  closest pattern matching (`main.tex:191–194`).
* `Papers.arxiv_2203_00164.mateusInitialState`, `Papers.arxiv_2203_00164.windowSubspace`,
  `Papers.arxiv_2203_00164.windowEmbed`: the sliding-window superposition Eq. (1) and
  isometric embedding of the `(N - M + 1)`-dimensional window subspace into `ℋ^{⊗ M}`.
* `Papers.arxiv_2203_00164.letterQueryFn`, `Papers.arxiv_2203_00164.letterPhaseOracle`:
  the symbol oracle Eq. (2)–Eq. (3).
* `Papers.arxiv_2203_00164.uniformState`, `Papers.arxiv_2203_00164.groverDiffusion`,
  `Papers.arxiv_2203_00164.firstRegisterDiffusion`,
  `Papers.arxiv_2203_00164.windowDiffusion`: diffusion operators on `ℋ` and `ℋ^{⊗ M}`.

## Main results

* `Papers.arxiv_2203_00164.isClosestPatternMatch_iff_min_kDifferences`: equivalence between
  closest pattern matching (Definition 3) and minimal `k` in `k`-differences matching
  (Definition 2).
* `Papers.arxiv_2203_00164.finrank_windowSubspace` and
  `Papers.arxiv_2203_00164.norm_mateusInitialState`: the sliding-window subspace has dimension
  `N - M + 1` and `|ψ₀⟩` has unit norm for `1 ≤ M ≤ N`.
* `Papers.arxiv_2203_00164.letterPhaseOracle_ket`: `U_σ |k⟩ = (-1)^{f_σ(k)} |k⟩`.
* `Papers.arxiv_2203_00164.windowDiffusion_windowEmbed`: exact intertwining of the window
  subspace diffusion with `groverDiffusion (N - M + 1)`.
* `Papers.arxiv_2203_00164.not_mem_windowSubspace_firstRegisterDiffusion_mateusInitialState`:
  concrete witness at `N = 3, M = 2` showing that `D_N ⊗ I^{M-1}` (`main.tex:230`) does not
  preserve the sliding-window subspace.
-/

public section

namespace Papers.arxiv_2203_00164

open Finset Cslib.Quantum

section HammingAndCPM

variable {α : Type*}

/-- **Definition 1 (Hamming Distance)** (`main.tex:185–187`):
the number of positions where two same-length strings `u, v : Fin M → α` differ, reusing
Mathlib's `hammingDist`. -/
abbrev hammingDistance {M : ℕ} [DecidableEq α] (u v : Fin M → α) : ℕ :=
  hammingDist u v

/-- **Definition 2 (Pattern Matching with at most `k` differences)**
(`main.tex:188–190`): all starting indices `i : Fin (N - M + 1)`
whose length-`M` substring in `w` has Hamming distance at most `k` from `p`. -/
def kDifferencesMatches [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) (k : ℕ) : Finset (Fin (N - M + 1)) :=
  univ.filter fun i ↦ hammingDistance (windowVec w hMN i) p ≤ k

/-- Membership characterization for `kDifferencesMatches`. -/
theorem mem_kDifferencesMatches_iff [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) (k : ℕ) (i : Fin (N - M + 1)) :
    i ∈ kDifferencesMatches w p hMN k ↔ hammingDistance (windowVec w hMN i) p ≤ k := by
  simp [kDifferencesMatches]

/-- `kDifferencesMatches` is monotone in the error threshold `k`. -/
@[gcongr]
theorem kDifferencesMatches_mono [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kDifferencesMatches w p hMN k₁ ⊆ kDifferencesMatches w p hMN k₂ := by
  intro i hi
  rw [mem_kDifferencesMatches_iff] at hi ⊢
  exact hi.trans hk

/-- With `k = 0` differences, `kDifferencesMatches` selects exact pattern occurrences. -/
theorem mem_kDifferencesMatches_zero_iff [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) (i : Fin (N - M + 1)) :
    i ∈ kDifferencesMatches w p hMN 0 ↔ windowVec w hMN i = p := by
  rw [mem_kDifferencesMatches_iff, Nat.le_zero, hammingDist_eq_zero]

/-- The minimum Hamming distance achieved between pattern `p` and any length-`M` substring of `w`.
-/
def minHammingDist [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) : ℕ :=
  (univ.image fun i : Fin (N - M + 1) ↦ hammingDistance (windowVec w hMN i) p).min'
    (Finset.image_nonempty.mpr ⟨⟨0, Nat.succ_pos _⟩, mem_univ _⟩)

/-- Every window has Hamming distance at least `minHammingDist w p hMN` from `p`. -/
theorem minHammingDist_le [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) (i : Fin (N - M + 1)) :
    minHammingDist w p hMN ≤ hammingDistance (windowVec w hMN i) p :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

/-- There exists a window achieving `minHammingDist w p hMN`. -/
theorem exists_hammingDistance_eq_minHammingDist [DecidableEq α] {N M : ℕ} (w : Fin N → α)
    (p : Fin M → α) (hMN : M ≤ N) :
    ∃ i : Fin (N - M + 1), hammingDistance (windowVec w hMN i) p = minHammingDist w p hMN := by
  have hmem := min'_mem
    (univ.image fun i : Fin (N - M + 1) ↦ hammingDistance (windowVec w hMN i) p)
    (Finset.image_nonempty.mpr ⟨⟨0, Nat.succ_pos _⟩, mem_univ _⟩)
  obtain ⟨i, _, hi⟩ := mem_image.mp hmem
  exact ⟨i, hi⟩

/-- **Definition 3 (Closest Pattern Matching)** (`main.tex:191–194`):
window index `i` achieves the minimum
Hamming distance to `p` across all length-`M` substrings of `w`. -/
def IsClosestPatternMatch [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) (i : Fin (N - M + 1)) : Prop :=
  hammingDistance (windowVec w hMN i) p = minHammingDist w p hMN

/-- Every text/pattern pair with `M ≤ N` admits at least one closest pattern match. -/
theorem exists_isClosestPatternMatch [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) :
    ∃ i : Fin (N - M + 1), IsClosestPatternMatch w p hMN i :=
  exists_hammingDistance_eq_minHammingDist w p hMN

/-- Equivalent universal characterization of closest pattern matching. -/
theorem isClosestPatternMatch_iff_le_all [DecidableEq α] {N M : ℕ} (w : Fin N → α) (p : Fin M → α)
    (hMN : M ≤ N) (i : Fin (N - M + 1)) :
    IsClosestPatternMatch w p hMN i ↔
      ∀ j : Fin (N - M + 1),
        hammingDistance (windowVec w hMN i) p ≤ hammingDistance (windowVec w hMN j) p := by
  constructor
  · intro hi j
    rw [hi]
    exact minHammingDist_le w p hMN j
  · intro hle
    obtain ⟨j, hj⟩ := exists_hammingDistance_eq_minHammingDist w p hMN
    exact le_antisymm (hj ▸ hle j) (minHammingDist_le w p hMN i)

/-- Equivalence connecting Definition 3 to Definition 2:
`i` is a closest pattern match iff `i` belongs to `kDifferencesMatches` at the minimal threshold
`k = minHammingDist w p hMN` for which the set is nonempty. -/
theorem isClosestPatternMatch_iff_min_kDifferences [DecidableEq α] {N M : ℕ} (w : Fin N → α)
    (p : Fin M → α) (hMN : M ≤ N) (i : Fin (N - M + 1)) :
    IsClosestPatternMatch w p hMN i ↔
      i ∈ kDifferencesMatches w p hMN (minHammingDist w p hMN) ∧
        ∀ k < minHammingDist w p hMN, kDifferencesMatches w p hMN k = ∅ := by
  have hempty : ∀ k < minHammingDist w p hMN, kDifferencesMatches w p hMN k = ∅ := by
    intro k hk
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_kDifferencesMatches_iff] at hj
    exact (minHammingDist_le w p hMN j).not_gt (hj.trans_lt hk)
  constructor
  · intro hi
    exact ⟨(mem_kDifferencesMatches_iff w p hMN _ i).mpr hi.le, hempty⟩
  · intro ⟨hi, _⟩
    rw [mem_kDifferencesMatches_iff] at hi
    exact le_antisymm hi (minHammingDist_le w p hMN i)

end HammingAndCPM

section MateusPreparation

/-- The tuple of `M` consecutive text positions `(k, k + 1, ..., k + M - 1)` for a window
starting at `k : Fin (N - M + 1)` (`main.tex:203`). -/
def windowTuple {N M : ℕ} (hMN : M ≤ N) (k : Fin (N - M + 1)) : Fin M → Fin N :=
  fun j ↦ ⟨k.1 + j.1, by omega⟩

/-- Coordinate formula for `windowTuple`. -/
theorem windowTuple_apply {N M : ℕ} (hMN : M ≤ N) (k : Fin (N - M + 1)) (j : Fin M) :
    windowTuple hMN k j = ⟨k.1 + j.1, by omega⟩ := by
  rfl

/-- For `1 ≤ M ≤ N`, distinct starting indices produce distinct sliding-window index tuples. -/
theorem windowTuple_injective {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Function.Injective (windowTuple hMN) := by
  intro k₁ k₂ h
  have h0 := congrFun h ⟨0, hM⟩
  simp only [windowTuple_apply, Nat.add_zero] at h0
  exact Fin.ext (congrArg (Fin.val (n := N)) h0)

/-- The computational basis ket `|k, k + 1, ..., k + M - 1⟩` in `ℋ^{⊗ M}`
(`main.tex:203`). -/
noncomputable def windowKet {N M : ℕ} (hMN : M ≤ N) (k : Fin (N - M + 1)) :
    EuclideanSpace ℂ (Fin M → Fin N) :=
  ket (windowTuple hMN k)

/-- The `N - M + 1` sliding-window basis states form an orthonormal family in `ℋ^{⊗ M}`
whenever `1 ≤ M ≤ N`. -/
theorem orthonormal_windowKet {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Orthonormal ℂ (windowKet hMN) := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [windowKet, dotProduct, Pi.star_apply, RCLike.star_def, ket_apply]
  have hsum :
      ∑ x : Fin M → Fin N,
          (if x = windowTuple hMN k₂ then (1 : ℂ) else 0) *
            starRingEnd ℂ (if x = windowTuple hMN k₁ then (1 : ℂ) else 0) =
        if windowTuple hMN k₁ = windowTuple hMN k₂ then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single (windowTuple hMN k₁)]
    · by_cases h : windowTuple hMN k₁ = windowTuple hMN k₂ <;> simp [h]
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (mem_univ _) h
  rw [hsum]
  by_cases h : k₁ = k₂
  · simp [h]
  · have hne : windowTuple hMN k₁ ≠ windowTuple hMN k₂ :=
      fun heq ↦ h (windowTuple_injective hM hMN heq)
    simp [h, hne]

/-- The sliding-window subspace `span {|k, k + 1, ..., k + M - 1⟩} ⊆ ℋ^{⊗ M}`
(`main.tex:207`). -/
noncomputable def windowSubspace (N M : ℕ) (hMN : M ≤ N) :
    Submodule ℂ (EuclideanSpace ℂ (Fin M → Fin N)) :=
  Submodule.span ℂ (Set.range (windowKet hMN))

/-- The sliding-window subspace has complex dimension `N - M + 1`
(`main.tex:207`). -/
theorem finrank_windowSubspace {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Module.finrank ℂ (windowSubspace N M hMN) = N - M + 1 := by
  have hli : LinearIndependent ℂ (windowKet hMN) := (orthonormal_windowKet hM hMN).linearIndependent
  rw [windowSubspace, finrank_span_eq_card hli, Fintype.card_fin]

/-- The Mateus–Omar initial sliding-window superposition (Eq. (1),
`main.tex:199–205`):
`|ψ₀⟩ = (1 / √(N - M + 1)) ∑_{k=0}^{N-M} |k, k+1, ..., k+M-1⟩ ∈ ℋ^{⊗ M}`. -/
noncomputable def mateusInitialState (N M : ℕ) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin M → Fin N) :=
  (((Real.sqrt (N - M + 1))⁻¹ : ℝ) : ℂ) • ∑ k : Fin (N - M + 1), windowKet hMN k

/-- The Mateus–Omar initial superposition lies in the sliding-window subspace. -/
theorem mateusInitialState_mem_windowSubspace {N M : ℕ} (hMN : M ≤ N) :
    mateusInitialState N M hMN ∈ windowSubspace N M hMN := by
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩

/-- The Mateus–Omar initial superposition Eq. (1) is a unit vector for `1 ≤ M ≤ N`. -/
theorem norm_mateusInitialState {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ‖mateusInitialState N M hMN‖ = 1 := by
  have hKpos : (0 : ℝ) < (N - M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsum : ‖∑ k : Fin (N - M + 1), windowKet hMN k‖ ^ 2 = (N - M + 1 : ℕ) := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ)]
    · simp only [(orthonormal_windowKet hM hMN).1, one_pow, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    · intro i _ j _ hij
      exact (orthonormal_windowKet hM hMN).2 hij
  have hsq : ‖mateusInitialState N M hMN‖ ^ 2 = 1 := by
    rw [mateusInitialState, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, hsum, Nat.cast_add, Nat.cast_sub hMN, Nat.cast_one]
    have hpos' : (0 : ℝ) < (N : ℝ) - (M : ℝ) + 1 := by
      have : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
      linarith
    rw [Real.sq_sqrt hpos'.le, inv_mul_cancel₀ hpos'.ne']
  nlinarith [norm_nonneg (mateusInitialState N M hMN)]

/-- The uniform superposition `|ψ⟩ = (1 / √N) ∑_i |i⟩` in `ℋ = ℂ^{Fin N}`
(`main.tex:236`). -/
noncomputable def uniformState (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • ∑ i : Fin N, ket i

/-- Coordinate value of `uniformState N`. -/
theorem uniformState_apply (N : ℕ) (i : Fin N) :
    (uniformState N).ofLp i = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
  simp only [uniformState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ absurd (mem_univ _) h)]
  simp

/-- `uniformState N` has unit norm for `0 < N`. -/
theorem norm_uniformState {N : ℕ} (hN : 0 < N) : ‖uniformState N‖ = 1 := by
  have hsq : ‖uniformState N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  nlinarith [norm_nonneg (uniformState N)]

/-- The isometric embedding of the `(N - M + 1)`-dimensional window-index Hilbert space into
`ℋ^{⊗ M}` mapping `|k⟩ ↦ |k, k + 1, ..., k + M - 1⟩` (`main.tex:203–207`). -/
noncomputable def windowEmbed {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin (N - M + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M → Fin N) where
  toLinearMap :=
    { toFun := fun φ ↦ ∑ k : Fin (N - M + 1), φ.ofLp k • windowKet hMN k
      map_add' := fun φ ψ ↦ by
        simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c φ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sum] }
  norm_map' := fun φ ↦ by
    have hsq : ‖∑ k : Fin (N - M + 1), φ.ofLp k • windowKet hMN k‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ),
        EuclideanSpace.norm_sq_eq]
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, (orthonormal_windowKet hM hMN).1 k, mul_one]
      · intro i _ j _ hij
        rw [inner_smul_left, inner_smul_right, (orthonormal_windowKet hM hMN).2 hij, mul_zero,
          mul_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `windowEmbed` maps computational basis ket `|k⟩` to `|k, k + 1, ..., k + M - 1⟩`. -/
theorem windowEmbed_ket {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (k : Fin (N - M + 1)) :
    windowEmbed hM hMN (ket k) = windowKet hMN k := by
  change ∑ j : Fin (N - M + 1), (ket k).ofLp j • windowKet hMN j = windowKet hMN k
  rw [Finset.sum_eq_single k]
  · simp [ket_apply]
  · intro j _ hj
    simp [ket_apply, hj]
  · intro h
    exact absurd (mem_univ _) h

/-- `windowEmbed` maps the uniform superposition on `N - M + 1` indices to the Mateus–Omar
initial superposition Eq. (1). -/
theorem windowEmbed_uniformState {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    windowEmbed hM hMN (uniformState (N - M + 1)) = mateusInitialState N M hMN := by
  change ∑ k : Fin (N - M + 1), (uniformState (N - M + 1)).ofLp k • windowKet hMN k =
    mateusInitialState N M hMN
  simp only [uniformState_apply, mateusInitialState, ← smul_sum]
  congr 3
  rw [Nat.cast_add, Nat.cast_sub hMN, Nat.cast_one]

/-- The image of `windowEmbed` is precisely `windowSubspace N M hMN`. -/
theorem range_windowEmbed {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    LinearMap.range (windowEmbed hM hMN).toLinearMap = windowSubspace N M hMN := by
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    change ∑ k : Fin (N - M + 1), φ.ofLp k • windowKet hMN k ∈ windowSubspace N M hMN
    exact Submodule.sum_mem (windowSubspace N M hMN) fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · rw [windowSubspace, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨ket k, windowEmbed_ket hM hMN k⟩

/-- The symbol query function `f_σ(i)` (Eq. (2),
`main.tex:211–218`): `true` (`1`) if the `i`-th letter of text
`w` is `σ`, and `false` (`0`) otherwise. -/
def letterQueryFn {α : Type*} [DecidableEq α] {N : ℕ} (w : Fin N → α) (σ : α) : Fin N → Bool :=
  fun i ↦ decide (w i = σ)

/-- The unitary phase-shifting query operator `U_σ |k⟩ = (-1)^{f_σ(k)} |k⟩` (Eq. (3),
`main.tex:220–223`). -/
noncomputable def letterPhaseOracle {α : Type*} [DecidableEq α] {N : ℕ} (w : Fin N → α) (σ : α) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv :=
    { toFun := fun φ ↦
        WithLp.toLp 2 fun i ↦ (if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i
      invFun := fun φ ↦
        WithLp.toLp 2 fun i ↦ (if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i
      map_add' := fun φ ψ ↦ by
        ext i
        simp [mul_add]
      map_smul' := fun c φ ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := fun φ ↦ by
        ext i
        change (if letterQueryFn w σ i then (-1 : ℂ) else 1) *
          ((if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i) = φ.ofLp i
        split_ifs <;> ring
      right_inv := fun φ ↦ by
        ext i
        change (if letterQueryFn w σ i then (-1 : ℂ) else 1) *
          ((if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i) = φ.ofLp i
        split_ifs <;> ring }
  norm_map' := fun φ ↦ by
    have hsq :
        ‖WithLp.toLp 2 (fun i ↦
          (if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i)‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun i _ ↦ ?_
      change ‖(if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i‖ ^ 2 = ‖φ.ofLp i‖ ^ 2
      rw [norm_mul]
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `letterPhaseOracle`. -/
theorem letterPhaseOracle_apply {α : Type*} [DecidableEq α] {N : ℕ} (w : Fin N → α) (σ : α)
    (φ : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (letterPhaseOracle w σ φ).ofLp i =
      (if letterQueryFn w σ i then (-1 : ℂ) else 1) * φ.ofLp i := by
  rfl

/-- Eq. (3) (`main.tex:222`): `U_σ |k⟩ = (-1)^{f_σ(k)} |k⟩`. -/
theorem letterPhaseOracle_ket {α : Type*} [DecidableEq α] {N : ℕ} (w : Fin N → α) (σ : α)
    (k : Fin N) :
    letterPhaseOracle w σ (ket k) =
      (if letterQueryFn w σ k then (-1 : ℂ) else 1) • ket k := by
  ext i
  simp only [letterPhaseOracle_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

/-- `letterPhaseOracle` is involutive (`U_σ² = I`). -/
theorem letterPhaseOracle_involutive {α : Type*} [DecidableEq α] {N : ℕ} (w : Fin N → α) (σ : α)
    (φ : EuclideanSpace ℂ (Fin N)) :
    letterPhaseOracle w σ (letterPhaseOracle w σ φ) = φ := by
  ext i
  simp only [letterPhaseOracle_apply]
  split_ifs <;> ring

/-- The Grover diffusion operator `D_N = 2 |ψ⟩⟨ψ| - I` on `ℋ = ℂ^{Fin N}`
(`main.tex:231–237`). -/
noncomputable def groverDiffusion (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  (ℂ ∙ uniformState N).reflection

/-- `groverDiffusion N` acts by inversion about the mean:
`(D_N φ)_i = (2 / N) ∑_j φ_j - φ_i`. -/
theorem groverDiffusion_apply {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (groverDiffusion N φ).ofLp i = 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, φ.ofLp j) - φ.ofLp i := by
  rw [groverDiffusion, Submodule.reflection_apply, Submodule.starProjection_singleton,
    norm_uniformState hN]
  simp only [one_pow, PiLp.sub_apply, PiLp.smul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, uniformState_apply, smul_eq_mul, nsmul_eq_mul,
    dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt N : ℂ))⁻¹ * ((Real.sqrt N : ℂ))⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  rw [← sum_mul]
  push_cast
  rw [div_one]
  linear_combination (2 * ∑ j : Fin N, φ.ofLp j) * hsq

/-- `groverDiffusion N` is involutive (`D_N² = I`). -/
theorem groverDiffusion_involutive (N : ℕ) (φ : EuclideanSpace ℂ (Fin N)) :
    groverDiffusion N (groverDiffusion N φ) = φ :=
  Submodule.reflection_involutive _ φ

/-- The operator `D_N ⊗ I^{M-1}` on `ℋ^{⊗ M}` (`main.tex:230`),
applying `groverDiffusion N` on the first register `0 : Fin M` while leaving the remaining `M - 1`
registers unchanged. -/
noncomputable def firstRegisterDiffusion (N M : ℕ) (hM : 0 < M) :
    EuclideanSpace ℂ (Fin M → Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M → Fin N) where
  toLinearEquiv :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun x ↦
        (groverDiffusion N (WithLp.toLp 2 fun a ↦ φ.ofLp (Function.update x ⟨0, hM⟩ a))).ofLp
          (x ⟨0, hM⟩)
      invFun := fun φ ↦ WithLp.toLp 2 fun x ↦
        (groverDiffusion N (WithLp.toLp 2 fun a ↦ φ.ofLp (Function.update x ⟨0, hM⟩ a))).ofLp
          (x ⟨0, hM⟩)
      map_add' := fun φ ψ ↦ by
        ext x
        have hslice :
            (WithLp.toLp 2 fun a : Fin N ↦ (φ + ψ).ofLp (Function.update x ⟨0, hM⟩ a)) =
              (WithLp.toLp 2 fun a : Fin N ↦ φ.ofLp (Function.update x ⟨0, hM⟩ a)) +
              (WithLp.toLp 2 fun a : Fin N ↦ ψ.ofLp (Function.update x ⟨0, hM⟩ a)) := by
          ext a; rfl
        change (groverDiffusion N (WithLp.toLp 2 fun a ↦
            (φ + ψ).ofLp (Function.update x ⟨0, hM⟩ a))).ofLp (x ⟨0, hM⟩) = _
        rw [hslice, map_add]
        rfl
      map_smul' := fun c φ ↦ by
        ext x
        have hslice :
            (WithLp.toLp 2 fun a : Fin N ↦ (c • φ).ofLp (Function.update x ⟨0, hM⟩ a)) =
              c • (WithLp.toLp 2 fun a : Fin N ↦ φ.ofLp (Function.update x ⟨0, hM⟩ a)) := by
          ext a; rfl
        change (groverDiffusion N (WithLp.toLp 2 fun a ↦
            (c • φ).ofLp (Function.update x ⟨0, hM⟩ a))).ofLp (x ⟨0, hM⟩) = _
        rw [hslice, map_smul]
        rfl
      left_inv := fun φ ↦ by
        ext x
        have hslice :
            (WithLp.toLp 2 fun a : Fin N ↦
              (groverDiffusion N (WithLp.toLp 2 fun b ↦
                φ.ofLp (Function.update (Function.update x ⟨0, hM⟩ a) ⟨0, hM⟩ b))).ofLp
                (Function.update x ⟨0, hM⟩ a ⟨0, hM⟩)) =
              groverDiffusion N (WithLp.toLp 2 fun b ↦ φ.ofLp (Function.update x ⟨0, hM⟩ b)) := by
          ext a
          simp
        simp only [WithLp.ofLp_toLp, hslice, groverDiffusion_involutive]
        simp [Function.update_eq_self]
      right_inv := fun φ ↦ by
        ext x
        have hslice :
            (WithLp.toLp 2 fun a : Fin N ↦
              (groverDiffusion N (WithLp.toLp 2 fun b ↦
                φ.ofLp (Function.update (Function.update x ⟨0, hM⟩ a) ⟨0, hM⟩ b))).ofLp
                (Function.update x ⟨0, hM⟩ a ⟨0, hM⟩)) =
              groverDiffusion N (WithLp.toLp 2 fun b ↦ φ.ofLp (Function.update x ⟨0, hM⟩ b)) := by
          ext a
          simp
        simp only [WithLp.ofLp_toLp, hslice, groverDiffusion_involutive]
        simp [Function.update_eq_self] }
  norm_map' := fun φ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    let e : (Fin (m + 1) → Fin N) ≃ Fin N × (Fin m → Fin N) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, tail⟩ ↦ by
          ext <;> simp }
    have hsq :
        ‖WithLp.toLp 2 (fun x : Fin (m + 1) → Fin N ↦
          (groverDiffusion N (WithLp.toLp 2 fun a ↦
            φ.ofLp (Function.update x ⟨0, hM⟩ a))).ofLp (x ⟨0, hM⟩))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun tail _ ↦ ?_
      have hupd_eq : ∀ a : Fin N,
          (fun b : Fin N ↦ φ.ofLp (Function.update (e.symm (a, tail)) ⟨0, hM⟩ b)) =
            (fun b : Fin N ↦ φ.ofLp (e.symm (b, tail))) := by
        intro a
        funext b
        refine congrArg (fun y ↦ φ.ofLp y) ?_
        funext i
        refine Fin.cases ?_ ?_ i
        · change Function.update (Fin.cons (α := fun _ ↦ Fin N) a tail) 0 b 0 =
            Fin.cons (α := fun _ ↦ Fin N) b tail 0
          simp
        · intro j
          change Function.update (Fin.cons (α := fun _ ↦ Fin N) a tail) 0 b j.succ =
            Fin.cons (α := fun _ ↦ Fin N) b tail j.succ
          simp
      have hval : ∀ a : Fin N, (e.symm (a, tail)) ⟨0, hM⟩ = a := fun a ↦
        Fin.cons_zero (α := fun _ ↦ Fin N) a tail
      have hnorm := congrArg (fun r : ℝ ↦ r ^ 2)
        ((groverDiffusion N).norm_map (WithLp.toLp 2 fun b : Fin N ↦ φ.ofLp (e.symm (b, tail))))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
      convert hnorm using 2 with a
      · change ‖(groverDiffusion N (WithLp.toLp 2 fun b ↦
            φ.ofLp (Function.update (e.symm (a, tail)) ⟨0, hM⟩ b))).ofLp
            ((e.symm (a, tail)) ⟨0, hM⟩)‖ ^ 2 = _
        rw [hupd_eq a, hval a]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `firstRegisterDiffusion`. -/
theorem firstRegisterDiffusion_apply (N M : ℕ) (hM : 0 < M)
    (φ : EuclideanSpace ℂ (Fin M → Fin N)) (x : Fin M → Fin N) :
    (firstRegisterDiffusion N M hM φ).ofLp x =
      (groverDiffusion N (WithLp.toLp 2 fun a ↦ φ.ofLp (Function.update x ⟨0, hM⟩ a))).ofLp
        (x ⟨0, hM⟩) := by
  rfl

/-- Concrete witness clarifying `main.tex:230`: for `N = 3, M = 2`,
applying `D_N ⊗ I^{M-1}` (`firstRegisterDiffusion 3 2`) to the Mateus–Omar initial state `|ψ₀⟩`
yields nonzero amplitude on the non-window basis state `|1, 1⟩`, hence does not preserve
`windowSubspace 3 2`. -/
theorem not_mem_windowSubspace_firstRegisterDiffusion_mateusInitialState :
    firstRegisterDiffusion 3 2 (by omega) (mateusInitialState 3 2 (by omega)) ∉
      windowSubspace 3 2 (by omega) := by
  let x₁₁ : Fin 2 → Fin 3 := ![1, 1]
  have hnotwin : ∀ k : Fin (3 - 2 + 1), windowTuple (by omega : 2 ≤ 3) k ≠ x₁₁ := by
    intro k h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [windowTuple_apply, x₁₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    have h0' : k.1 = 1 := by simpa using congrArg Fin.val h0
    have h1' : k.1 + 1 = 1 := by simpa using congrArg Fin.val h1
    omega
  have hzero_of_mem : ∀ ψ ∈ windowSubspace 3 2 (by omega), ψ.ofLp x₁₁ = 0 := by
    intro ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨k, rfl⟩
      simp [windowKet, ket_apply, (hnotwin k).symm]
    · rfl
    · intro u v _ _ hu hv
      simp [PiLp.add_apply, hu, hv]
    · intro c u _ hu
      simp [PiLp.smul_apply, hu]
  intro hmem
  have hzero := hzero_of_mem _ hmem
  have hne : (firstRegisterDiffusion 3 2 (by omega)
      (mateusInitialState 3 2 (by omega))).ofLp x₁₁ ≠ 0 := by
    rw [firstRegisterDiffusion_apply, groverDiffusion_apply (by omega : 0 < 3)]
    have hval : ∀ a : Fin 3,
        (mateusInitialState 3 2 (by omega)).ofLp (Function.update x₁₁ ⟨0, by omega⟩ a) =
          if a = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
      intro a
      simp only [mateusInitialState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        windowKet, ket_apply, smul_eq_mul]
      rw [Fin.sum_univ_two]
      have hneq1 : Function.update x₁₁ ⟨0, by omega⟩ a ≠ windowTuple (by omega : 2 ≤ 3) 1 := by
        intro heq
        have h1 := congrFun heq 1
        simp [x₁₁, windowTuple_apply] at h1
      have heq0 :
          Function.update x₁₁ ⟨0, by omega⟩ a = windowTuple (by omega : 2 ≤ 3) 0 ↔ a = 0 := by
        constructor
        · intro heq
          have h0 := congrFun heq 0
          simpa [x₁₁, windowTuple_apply] using h0
        · intro ha
          subst ha
          funext j
          fin_cases j <;> decide
      simp only [hneq1, ↓reduceIte, add_zero, heq0]
      split_ifs
      · norm_num
      · simp
    simp only [hval, Fin.sum_univ_three]
    have hx0 : x₁₁ ⟨0, by omega⟩ = 1 := rfl
    rw [hx0]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, add_zero, sub_zero,
      show (2 : Fin 3) ≠ 0 by decide]
    have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    exact mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero h3) hsqrt)
  exact hne hzero

/-- The reflection about the Mateus–Omar initial state `|ψ₀⟩` on `ℋ^{⊗ M}`, which restricts on
`windowSubspace N M hMN` to the Grover diffusion operator `D_{N - M + 1}`. -/
noncomputable def windowDiffusion (N M : ℕ) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin M → Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M → Fin N) :=
  (ℂ ∙ mateusInitialState N M hMN).reflection

/-- `windowDiffusion` intertwines `windowEmbed` with `groverDiffusion (N - M + 1)`:
on the sliding-window subspace, diffusing about `|ψ₀⟩` acts identically to `D_{N - M + 1}` on the
`(N - M + 1)` window indices. -/
theorem windowDiffusion_windowEmbed {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (φ : EuclideanSpace ℂ (Fin (N - M + 1))) :
    windowDiffusion N M hMN (windowEmbed hM hMN φ) =
      windowEmbed hM hMN (groverDiffusion (N - M + 1) φ) := by
  rw [windowDiffusion, groverDiffusion, Submodule.reflection_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    norm_mateusInitialState hM hMN, norm_uniformState (Nat.succ_pos _)]
  rw [← windowEmbed_uniformState hM hMN, LinearIsometry.inner_map_map]
  simp only [one_pow, map_sub, map_smul, map_nsmul]

end MateusPreparation

end Papers.arxiv_2203_00164
