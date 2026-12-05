module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.TwoProjectorBound
public import Papers.arxiv_2206_15292.QuantumUnionBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Stronger Detectability Lemma

This module formalizes Section 3 of Zhu, Li, and Chen (`arXiv:2206.15292v1`)
under standard Lean axioms: the detectability parameters `\mathcal{A}_k`, `g_k`, `g`, `s`,
`\zeta_j`, `\zeta`, and `\tilde{g}`; the improved detectability lemma and its unconditional energy
form; the orthogonal-complement detectability chain; the reduced complement projectors `\bar{Q}_k`
and operator-norm detectability bound; coarse-grained matching-product reductions; and the `q = 1`
commuting ground-state boundary counterexample.

## Main declarations

- `nonCommuteBefore`, `nonCommuteBeforeCount`, `nonCommuteDegree`, `maxNonUnitSingular`,
  `maxPairwiseNonUnitSingular`, `detectabilityZetaAt`, `detectabilityZeta`, `detectabilityTildeG`:
  detectability parameters and their hierarchy `0 ≤ ζ ≤ s² g̃ ≤ s² g² ≤ g²` and `0 ≤ s < 1`.
- `detectabilitySuffix`, `norm_proj_detectability_le`, `norm_sq_proj_detectability_le`,
  `detectability_energy_le_sub_norm_sq`, `detectability_energy_le`: suffix vectors `\varphi_j`,
  commutator-filtered two-projector telescoping bound, Cauchy–Schwarz projector expectation bound,
  and unconditional energy bound `Re ⟨φ, H φ⟩ ≤ ζ (‖ψ‖² - ‖φ‖²)`.
- `detectability_lemma_zeta`, `detectability_lemma`: the four-step detectability inequality chain
  under `0 < ε_φ + ζ` and under `0 < ε_φ`.
- `exists_commuting_groundState_detectability_boundary`: genuine-carrier counterexample on `ℂ²`
  (`q = 1`, `P_0 = |0⟩⟨0|`, `ψ = |1⟩`) showing that when `ψ` lies in the zero-energy ground space
  of commuting projectors (`ε_φ = 0`, `ζ = g̃ = g = 0`), `‖φ‖² = 1` whereas the formal
  denominators `ε_φ + ζ`, ..., `ε_φ + g²` vanish.
- `spectralGap_pos_of_ne_groundSpace`, `spectralGap_pos_iff_groundProjector_ne_one`,
  `detectability_orth_groundSpace`: positivity of the spectral gap when `Q_0 ≠ 1` and the
  four-step detectability chain on `(ham.groundSpace)ᗮ`.
- `reducedComplementProj`, `isOrthProj_reducedComplementProj`, `reducedComplementProj_eq_sub`,
  `norm_sq_prod_reducedComplementProj_le`, `norm_sq_prod_coarseComplementProj_le`: reduced
  complement projectors `\bar{Q}_k = (1 - Q_0)(1 - P_k)(1 - Q_0)` and operator-norm detectability
  bounds for ordered and coarse-grained matching products.

## Source correspondence

- `\label{lem:DL}`, `\label{eq:scrAkgk}`
  (`EVGS.tex`): `nonCommuteBefore`, `nonCommuteBeforeCount`,
  `nonCommuteDegree`, `maxNonUnitSingular`, `detectabilityZetaAt`, `detectabilityZeta`,
  `detectabilityTildeG`, `detectability_lemma_zeta`, `detectability_lemma`.
- `\label{eq:DLO}` (`EVGS.tex`): `detectability_orth_groundSpace`.
- `\label{lem:DLnorm}`, `\label{eq:DLnorm}` (`EVGS.tex`):
  `reducedComplementProj`, `isOrthProj_reducedComplementProj`, `reducedComplementProj_eq_sub`,
  `norm_sq_prod_reducedComplementProj_le`, `norm_sq_prod_coarseComplementProj_le`.
- `\label{sec:lem:DLproof}`, `\label{eq:DLproof}`
  (`EVGS.tex`): `detectabilitySuffix`,
  `norm_proj_detectability_le`, `norm_sq_proj_detectability_le`, `detectability_energy_le`.

## Formalization Notes

In Lemma 1 (`\label{lem:DL}`, Eq. `\label{eq:DL}` of `arXiv:2206.15292v1`), dividing the proved
unconditional inequality `(ε_φ + ζ) ‖φ‖² ≤ ζ` by `ε_φ + ζ` requires `0 < ε_φ + ζ` (and `0 < ε_φ`
for the full four-step chain when `ζ = g̃ = g = 0`): if `ψ` is a normalized zero-energy ground
state of commuting projectors (for example `q = 1`, `P_0 = |0⟩⟨0|`, `ψ = |1⟩` on `ℂ²`), then
`φ = ψ ≠ 0` has `‖φ‖² = 1` while `ε_φ = 0` and `ζ = g̃ = g = 0`, so every denominator in Eq. (9)
vanishes (`exists_commuting_groundState_detectability_boundary`). Requiring `0 < ε_φ` (automatic
whenever `φ` has positive energy, as in Eq. `\label{eq:DLO}` and Lemma 2 where `ε_φ ≥ γ > 0`)
makes all four denominators strictly positive (`detectability_lemma`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2206_15292

section DetectabilityParameters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Indices `j < k` whose projector `P j` does not commute with `P k`. -/
noncomputable def nonCommuteBefore {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (k : Fin q) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun j : Fin q ↦ j < k ∧ P j * P k ≠ P k * P j

/-- Membership characterization for `nonCommuteBefore P k`. -/
@[simp]
theorem mem_nonCommuteBefore {q : ℕ} {P : Fin q → (H →L[ℂ] H)} {k j : Fin q} :
    j ∈ nonCommuteBefore P k ↔ j < k ∧ P j * P k ≠ P k * P j := by
  classical
  rw [nonCommuteBefore]
  simp

/-- Number `g_k = #(nonCommuteBefore P k)` of preceding projectors not commuting with `P k`. -/
noncomputable def nonCommuteBeforeCount {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (k : Fin q) : ℕ :=
  #(nonCommuteBefore P k)

/-- Definitional unfolding of `nonCommuteBeforeCount`. -/
lemma nonCommuteBeforeCount_def {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    nonCommuteBeforeCount P = fun k ↦ #(nonCommuteBefore P k) := by
  rfl

/-- Evaluation of `nonCommuteBeforeCount P k`. -/
@[simp]
theorem nonCommuteBeforeCount_apply {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (k : Fin q) :
    nonCommuteBeforeCount P k = #(nonCommuteBefore P k) := by
  rfl

/-- Maximum non-commutation degree `g = max_j #{k ≠ j | P j * P k ≠ P k * P j}` of an indexed
family of operators `P : Fin q → (H →L[ℂ] H)`. -/
noncomputable def nonCommuteDegree {q : ℕ} (P : Fin q → (H →L[ℂ] H)) : ℕ := by
  classical
  exact Finset.univ.sup fun j : Fin q ↦
    #{k ∈ (Finset.univ : Finset (Fin q)) | k ≠ j ∧ P j * P k ≠ P k * P j}

private lemma nonCommuteIndex_eq_sup {ι : Type*} [Fintype ι] [CompleteSpace H]
    (ham : FrustrationFreeHam ι H) :
    ham.nonCommuteIndex = by
      classical
      exact Finset.univ.sup fun k : ι ↦
        #{j ∈ (Finset.univ : Finset ι) |
          j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j} := by
  rfl

/-- For a frustration-free Hamiltonian `ham` indexed by `Fin q`, `nonCommuteDegree ham.proj`
coincides with `ham.nonCommuteIndex`. -/
theorem nonCommuteDegree_eq_nonCommuteIndex [CompleteSpace H] {q : ℕ}
    (ham : FrustrationFreeHam (Fin q) H) :
    nonCommuteDegree ham.proj = ham.nonCommuteIndex := by
  classical
  rw [nonCommuteDegree, nonCommuteIndex_eq_sup]
  congr 1 with j
  apply congrArg Finset.card
  ext k
  simp [ne_comm]

/-- Each preceding non-commuting count `g_k` is bounded by `nonCommuteDegree P`. -/
theorem nonCommuteBeforeCount_le_nonCommuteDegree {q : ℕ} (P : Fin q → (H →L[ℂ] H))
    (k : Fin q) : nonCommuteBeforeCount P k ≤ nonCommuteDegree P := by
  classical
  rw [nonCommuteBeforeCount_apply, nonCommuteDegree]
  have hsub : nonCommuteBefore P k ⊆
      Finset.univ.filter (fun j : Fin q ↦ j ≠ k ∧ P k * P j ≠ P j * P k) := by
    intro j hj
    rw [mem_nonCommuteBefore] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1.ne, hj.2.symm⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.le_sup (f := fun j : Fin q ↦
      #{i ∈ (Finset.univ : Finset (Fin q)) | i ≠ j ∧ P j * P i ≠ P i * P j}) (Finset.mem_univ k))

private lemma card_mem_nonCommuteBefore_le {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (j : Fin q) :
    #(Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k)) ≤ nonCommuteDegree P := by
  classical
  rw [nonCommuteDegree]
  have hsub : Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k) ⊆
      Finset.univ.filter (fun k : Fin q ↦ k ≠ j ∧ P j * P k ≠ P k * P j) := by
    intro k hk
    have hj := mem_nonCommuteBefore.mp (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj.1.ne', hj.2⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.le_sup (f := fun i : Fin q ↦
      #{k ∈ (Finset.univ : Finset (Fin q)) | k ≠ i ∧ P i * P k ≠ P k * P i}) (Finset.mem_univ j))

/-- Maximum non-unit singular value `s = max_{j < k} nonUnitSingularBound (P j) (P k)` across
ordered pairs `j < k` (`0` when no pair `j < k` exists). -/
noncomputable def maxNonUnitSingular [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) : ℝ :=
  let S := (Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 < p.2
  if h : S.Nonempty then
    S.sup' h fun p ↦ nonUnitSingularBound (P p.1) (P p.2)
  else 0

/-- Definitional unfolding of `maxNonUnitSingular`. -/
lemma maxNonUnitSingular_def [FiniteDimensional ℂ H] {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    maxNonUnitSingular P =
      if h : ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 < p.2).Nonempty then
        ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 < p.2).sup' h
          fun p ↦ nonUnitSingularBound (P p.1) (P p.2)
      else 0 := by
  rfl

/-- `maxNonUnitSingular P` is nonnegative. -/
@[simp]
theorem maxNonUnitSingular_nonneg [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) : 0 ≤ maxNonUnitSingular P := by
  rw [maxNonUnitSingular_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (nonUnitSingularBound_nonneg (P p.1) (P p.2)).trans
      (Finset.le_sup' (fun p : Fin q × Fin q ↦ nonUnitSingularBound (P p.1) (P p.2)) hp)
  · exact le_rfl

/-- Upper-bound characterization of `maxNonUnitSingular P` for `0 ≤ C`. -/
theorem maxNonUnitSingular_le_iff [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) {C : ℝ} (hC : 0 ≤ C) :
    maxNonUnitSingular P ≤ C ↔
      ∀ j k : Fin q, j < k → nonUnitSingularBound (P j) (P k) ≤ C := by
  rw [maxNonUnitSingular_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H j k hjk ↦ H (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩),
      fun H p hp ↦ H p.1 p.2 (Finset.mem_filter.mp hp).2⟩
  · exact ⟨fun _ j k hjk ↦
      absurd ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩ h, fun _ ↦ hC⟩

/-- For every `j < k`, `nonUnitSingularBound (P j) (P k) ≤ maxNonUnitSingular P`. -/
theorem nonUnitSingularBound_le_maxNonUnitSingular [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) {j k : Fin q} (hjk : j < k) :
    nonUnitSingularBound (P j) (P k) ≤ maxNonUnitSingular P :=
  (maxNonUnitSingular_le_iff P (maxNonUnitSingular_nonneg P)).mp le_rfl j k hjk

/-- Order-independent maximum non-unit singular value across all distinct pairs `i ≠ j` of a
finite indexed family `P : ι → (H →L[ℂ] H)` (`0` when fewer than two indices exist). -/
noncomputable def maxPairwiseNonUnitSingular {ι : Type*} [Fintype ι] [FiniteDimensional ℂ H]
    (P : ι → (H →L[ℂ] H)) : ℝ := by
  classical
  let S := (Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2
  exact if h : S.Nonempty then
    S.sup' h fun p ↦ nonUnitSingularBound (P p.1) (P p.2)
  else 0

/-- `maxPairwiseNonUnitSingular P` is nonnegative. -/
@[simp]
theorem maxPairwiseNonUnitSingular_nonneg {ι : Type*} [Fintype ι] [FiniteDimensional ℂ H]
    (P : ι → (H →L[ℂ] H)) : 0 ≤ maxPairwiseNonUnitSingular P := by
  classical
  rw [maxPairwiseNonUnitSingular]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (nonUnitSingularBound_nonneg (P p.1) (P p.2)).trans
      (Finset.le_sup' (fun p : ι × ι ↦ nonUnitSingularBound (P p.1) (P p.2)) hp)
  · exact le_rfl

/-- Upper-bound characterization of `maxPairwiseNonUnitSingular P` for `0 ≤ C`. -/
theorem maxPairwiseNonUnitSingular_le_iff {ι : Type*} [Fintype ι] [FiniteDimensional ℂ H]
    (P : ι → (H →L[ℂ] H)) {C : ℝ} (hC : 0 ≤ C) :
    maxPairwiseNonUnitSingular P ≤ C ↔
      ∀ i j : ι, i ≠ j → nonUnitSingularBound (P i) (P j) ≤ C := by
  classical
  rw [maxPairwiseNonUnitSingular]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H i j hij ↦ H (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩),
      fun H p hp ↦ H p.1 p.2 (Finset.mem_filter.mp hp).2⟩
  · exact ⟨fun _ i j hij ↦
      absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ h, fun _ ↦ hC⟩

/-- For distinct `i ≠ j`, `nonUnitSingularBound (P i) (P j) ≤ maxPairwiseNonUnitSingular P`. -/
theorem nonUnitSingularBound_le_maxPairwiseNonUnitSingular {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ H] (P : ι → (H →L[ℂ] H)) {i j : ι} (hij : i ≠ j) :
    nonUnitSingularBound (P i) (P j) ≤ maxPairwiseNonUnitSingular P :=
  (maxPairwiseNonUnitSingular_le_iff P (maxPairwiseNonUnitSingular_nonneg P)).mp le_rfl i j hij

/-- Reindexing `P` along an equivalence `e : α ≃ β` preserves `maxPairwiseNonUnitSingular`. -/
theorem maxPairwiseNonUnitSingular_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    [FiniteDimensional ℂ H] (P : β → (H →L[ℂ] H)) (e : α ≃ β) :
    maxPairwiseNonUnitSingular (P ∘ e) = maxPairwiseNonUnitSingular P := by
  apply le_antisymm
  · rw [maxPairwiseNonUnitSingular_le_iff _ (maxPairwiseNonUnitSingular_nonneg P)]
    intro a₁ a₂ hne
    exact nonUnitSingularBound_le_maxPairwiseNonUnitSingular P (e.injective.ne hne)
  · rw [maxPairwiseNonUnitSingular_le_iff _ (maxPairwiseNonUnitSingular_nonneg (P ∘ e))]
    intro b₁ b₂ hne
    have h := nonUnitSingularBound_le_maxPairwiseNonUnitSingular (P ∘ e) (e.symm.injective.ne hne)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

/-- Weighted squared non-unit singular sum `\zeta_j` at index `j : Fin q`. -/
noncomputable def detectabilityZetaAt [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) (j : Fin q) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
    (nonCommuteBeforeCount P k : ℝ) * (nonUnitSingularBound (P j) (P k)) ^ 2

/-- Definitional unfolding of `detectabilityZetaAt`. -/
lemma detectabilityZetaAt_def [FiniteDimensional ℂ H] {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    detectabilityZetaAt P = fun j ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
        (nonCommuteBeforeCount P k : ℝ) * (nonUnitSingularBound (P j) (P k)) ^ 2 := by
  rfl

/-- Evaluation of `detectabilityZetaAt P j`. -/
@[simp]
theorem detectabilityZetaAt_apply [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) (j : Fin q) :
    detectabilityZetaAt P j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
        (nonCommuteBeforeCount P k : ℝ) * (nonUnitSingularBound (P j) (P k)) ^ 2 := by
  rfl

/-- `detectabilityZetaAt P j` is nonnegative. -/
theorem detectabilityZetaAt_nonneg [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) (j : Fin q) : 0 ≤ detectabilityZetaAt P j := by
  rw [detectabilityZetaAt_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Detectability parameter `\zeta = max_j \zeta_j` (`0` when `q = 0`). -/
noncomputable def detectabilityZeta [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) : ℝ :=
  if h : (Finset.univ : Finset (Fin q)).Nonempty then
    Finset.univ.sup' h (detectabilityZetaAt P)
  else 0

/-- Definitional unfolding of `detectabilityZeta`. -/
lemma detectabilityZeta_def [FiniteDimensional ℂ H] {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    detectabilityZeta P =
      if h : (Finset.univ : Finset (Fin q)).Nonempty then
        Finset.univ.sup' h (detectabilityZetaAt P)
      else 0 := by
  rfl

/-- `detectabilityZeta P` is nonnegative. -/
@[simp]
theorem detectabilityZeta_nonneg [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) : 0 ≤ detectabilityZeta P := by
  rw [detectabilityZeta_def]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (detectabilityZetaAt_nonneg P j).trans (Finset.le_sup' (detectabilityZetaAt P) hj)
  · exact le_rfl

/-- For every `j : Fin q`, `detectabilityZetaAt P j ≤ detectabilityZeta P`. -/
theorem detectabilityZetaAt_le_detectabilityZeta [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) (j : Fin q) :
    detectabilityZetaAt P j ≤ detectabilityZeta P := by
  rw [detectabilityZeta_def]
  split_ifs with h
  · exact Finset.le_sup' (detectabilityZetaAt P) (Finset.mem_univ j)
  · exact absurd ⟨j, Finset.mem_univ j⟩ h

/-- Combinatorial detectability parameter `\tilde{g} = max_j ∑_{k | j ∈ \mathcal{A}_k} g_k`
(`0` when `q = 0`). -/
noncomputable def detectabilityTildeG {q : ℕ} (P : Fin q → (H →L[ℂ] H)) : ℕ :=
  Finset.univ.sup fun j : Fin q ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
      nonCommuteBeforeCount P k

/-- Definitional unfolding of `detectabilityTildeG`. -/
lemma detectabilityTildeG_def {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    detectabilityTildeG P =
      Finset.univ.sup fun j : Fin q ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
          nonCommuteBeforeCount P k := by
  rfl

/-- Upper bound `\zeta_j ≤ s² g̃` at each index `j : Fin q`. -/
theorem detectabilityZetaAt_le_sq_mul_tildeG [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) (j : Fin q) :
    detectabilityZetaAt P j ≤ (maxNonUnitSingular P) ^ 2 * (detectabilityTildeG P : ℝ) := by
  rw [detectabilityZetaAt_apply]
  let gfn : Fin q → ℕ := fun i ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ i ∈ nonCommuteBefore P k),
      nonCommuteBeforeCount P k
  have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
        (nonCommuteBeforeCount P k : ℝ) * (nonUnitSingularBound (P j) (P k)) ^ 2 ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
        (nonCommuteBeforeCount P k : ℝ) * (maxNonUnitSingular P) ^ 2 := by
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hjk : j < k := (mem_nonCommuteBefore.mp (Finset.mem_filter.mp hk).2).1
    exact pow_le_pow_left₀ (nonUnitSingularBound_nonneg _ _)
      (nonUnitSingularBound_le_maxNonUnitSingular P hjk) 2
  have h2 : gfn j ≤ detectabilityTildeG P := by
    rw [detectabilityTildeG_def]
    exact Finset.le_sup (f := gfn) (Finset.mem_univ j)
  have h2R : (∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k),
      (nonCommuteBeforeCount P k : ℝ)) ≤ (detectabilityTildeG P : ℝ) := by
    exact_mod_cast h2
  rw [← Finset.sum_mul, mul_comm _ ((maxNonUnitSingular P) ^ 2)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2R (sq_nonneg _))

/-- Parameter inequality `\zeta ≤ s² g̃`. -/
theorem detectabilityZeta_le_sq_mul_tildeG [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) :
    detectabilityZeta P ≤ (maxNonUnitSingular P) ^ 2 * (detectabilityTildeG P : ℝ) := by
  rw [detectabilityZeta_def]
  split_ifs with h
  · exact (Finset.sup'_le_iff h _).mpr fun j _ ↦ detectabilityZetaAt_le_sq_mul_tildeG P j
  · exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Parameter inequality `g̃ ≤ g²` in `ℕ`. -/
theorem detectabilityTildeG_le_sq {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    detectabilityTildeG P ≤ (nonCommuteDegree P) ^ 2 := by
  rw [detectabilityTildeG_def]
  refine Finset.sup_le fun j _ ↦ ?_
  let S := Finset.univ.filter (fun k : Fin q ↦ j ∈ nonCommuteBefore P k)
  calc
    ∑ k ∈ S, nonCommuteBeforeCount P k ≤ ∑ _k ∈ S, nonCommuteDegree P :=
      Finset.sum_le_sum fun k _ ↦ nonCommuteBeforeCount_le_nonCommuteDegree P k
    _ = #S * nonCommuteDegree P := by simp
    _ ≤ nonCommuteDegree P * nonCommuteDegree P :=
      Nat.mul_le_mul_right _ (card_mem_nonCommuteBefore_le P j)
    _ = (nonCommuteDegree P) ^ 2 := (sq _).symm

/-- Real-cast parameter inequality `(g̃ : ℝ) ≤ (g : ℝ)²`. -/
theorem detectabilityTildeG_cast_le_sq {q : ℕ} (P : Fin q → (H →L[ℂ] H)) :
    (detectabilityTildeG P : ℝ) ≤ (nonCommuteDegree P : ℝ) ^ 2 := by
  exact_mod_cast detectabilityTildeG_le_sq P

/-- Parameter inequality `s² g̃ ≤ s² g²`. -/
theorem sq_maxNonUnitSingular_mul_tildeG_le [FiniteDimensional ℂ H] {q : ℕ}
    (P : Fin q → (H →L[ℂ] H)) :
    (maxNonUnitSingular P) ^ 2 * (detectabilityTildeG P : ℝ) ≤
      (maxNonUnitSingular P) ^ 2 * (nonCommuteDegree P : ℝ) ^ 2 :=
  mul_le_mul_of_nonneg_left (detectabilityTildeG_cast_le_sq P) (sq_nonneg _)

end DetectabilityParameters

section OrthProjParameters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- When every `P k` is an orthogonal projector, `maxNonUnitSingular P < 1`. -/
theorem maxNonUnitSingular_lt_one {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) : maxNonUnitSingular P < 1 := by
  rw [maxNonUnitSingular_def]
  split_ifs with h
  · exact (Finset.sup'_lt_iff h).mpr fun p _ ↦ nonUnitSingularBound_lt_one (hP p.1) (hP p.2)
  · exact zero_lt_one

/-- When every `P i` is an orthogonal projector, `maxPairwiseNonUnitSingular P < 1`. -/
theorem maxPairwiseNonUnitSingular_lt_one {ι : Type*} [Fintype ι] {P : ι → (H →L[ℂ] H)}
    (hP : ∀ i, IsOrthProj (P i)) : maxPairwiseNonUnitSingular P < 1 := by
  classical
  rw [maxPairwiseNonUnitSingular]
  split_ifs with h
  · exact (Finset.sup'_lt_iff h).mpr fun p _ ↦ nonUnitSingularBound_lt_one (hP p.1) (hP p.2)
  · exact zero_lt_one

/-- For orthogonal projectors `P : Fin q → (H →L[ℂ] H)`, `maxPairwiseNonUnitSingular P` agrees
with `maxNonUnitSingular P` by symmetry of `nonUnitSingularBound`. -/
theorem maxPairwiseNonUnitSingular_eq_maxNonUnitSingular {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) :
    maxPairwiseNonUnitSingular P = maxNonUnitSingular P := by
  apply le_antisymm
  · rw [maxPairwiseNonUnitSingular_le_iff P (maxNonUnitSingular_nonneg P)]
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact nonUnitSingularBound_le_maxNonUnitSingular P hlt
    · rw [nonUnitSingularBound_symm (hP j) (hP k)]
      exact nonUnitSingularBound_le_maxNonUnitSingular P hgt
  · rw [maxNonUnitSingular_le_iff P (maxPairwiseNonUnitSingular_nonneg P)]
    intro j k hlt
    exact nonUnitSingularBound_le_maxPairwiseNonUnitSingular P hlt.ne

/-- Parameter inequality `s² g² ≤ g²` for orthogonal projectors. -/
theorem sq_maxNonUnitSingular_mul_sq_nonCommuteDegree_le {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) :
    (maxNonUnitSingular P) ^ 2 * (nonCommuteDegree P : ℝ) ^ 2 ≤
      (nonCommuteDegree P : ℝ) ^ 2 := by
  have hs0 : 0 ≤ maxNonUnitSingular P := maxNonUnitSingular_nonneg P
  have hs1 : maxNonUnitSingular P ≤ 1 := (maxNonUnitSingular_lt_one hP).le
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

end OrthProjParameters

section SuffixAndLemma1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Suffix vector `\varphi_j = (1 - P_j) ⋯ (1 - P_{q-1}) ψ` for `j : Fin (q + 1)`, interpolating
between `\varphi_0 = φ` and `\varphi_q = ψ`. -/
def detectabilitySuffix {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (ψ : H) (j : Fin (q + 1)) : H :=
  prodListOp ((List.ofFn (fun k : Fin q ↦ 1 - P k)).drop j.val) ψ

/-- Definitional unfolding of `detectabilitySuffix`. -/
lemma detectabilitySuffix_def {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (ψ : H) :
    detectabilitySuffix P ψ = fun j ↦
      prodListOp ((List.ofFn (fun k : Fin q ↦ 1 - P k)).drop j.val) ψ := by
  rfl

/-- At `j = 0`, `detectabilitySuffix P ψ 0` equals the full complement-product vector `φ`. -/
@[simp]
theorem detectabilitySuffix_zero {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (ψ : H) :
    detectabilitySuffix P ψ 0 = prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ := by
  simp [detectabilitySuffix]

/-- At `j = Fin.last q`, `detectabilitySuffix P ψ (Fin.last q)` equals `ψ`. -/
@[simp]
theorem detectabilitySuffix_last {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (ψ : H) :
    detectabilitySuffix P ψ (Fin.last q) = ψ := by
  rw [detectabilitySuffix, Fin.val_last, List.drop_eq_nil_of_le (by simp),
    prodListOp_nil, one_apply_eq_self]

private lemma drop_ofFn_succ {α : Type*} {q : ℕ} (f : Fin q → α) (j : Fin q) :
    (List.ofFn f).drop j.val = f j :: (List.ofFn f).drop (j.val + 1) := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
    rw [List.ofFn_succ]
    exact Fin.cases rfl (fun i ↦ by simpa using ih (fun k ↦ f k.succ) i) j

/-- One-step recurrence `\varphi_j = (1 - P_j) \varphi_{j+1}` for `j : Fin q`. -/
@[simp]
theorem detectabilitySuffix_castSucc {q : ℕ} (P : Fin q → (H →L[ℂ] H)) (ψ : H) (j : Fin q) :
    detectabilitySuffix P ψ j.castSucc = (1 - P j) (detectabilitySuffix P ψ j.succ) := by
  rw [detectabilitySuffix, detectabilitySuffix, Fin.val_castSucc, Fin.val_succ,
    drop_ofFn_succ (fun k : Fin q ↦ 1 - P k) j, prodListOp_cons, mul_apply_eq_comp]

private lemma sum_fin_succ_sub_castSucc {q : ℕ} (f : Fin (q + 1) → ℝ) :
    ∑ j : Fin q, (f j.succ - f j.castSucc) = f (Fin.last q) - f 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin q, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last q).castSucc - f 0 := by simpa using ih (fun i ↦ f i.castSucc)
    rw [hcast, Fin.succ_last]
    ring

private lemma div_add_mono_right {c a b : ℝ} (hc : 0 ≤ c) (hca : 0 < c + a) (hab : a ≤ b) :
    a / (c + a) ≤ b / (c + b) := by
  rw [div_le_div_iff₀ hca (by linarith)]; nlinarith

section CompleteSuffix

variable [CompleteSpace H]

/-- At `j = k`, `P k` annihilates `detectabilitySuffix P ψ k.castSucc`. -/
theorem proj_detectabilitySuffix_self {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) (k : Fin q) :
    P k (detectabilitySuffix P ψ k.castSucc) = 0 := by
  rw [detectabilitySuffix_castSucc]
  change (P k * (1 - P k)) (detectabilitySuffix P ψ k.succ) = 0
  have hzero : P k * (1 - P k) = 0 := by rw [mul_sub, mul_one, (hP k).2, sub_self]
  rw [hzero, zero_apply]

/-- When `P j` and `P k` commute, moving `P k` past `1 - P j` does not increase the norm. -/
theorem norm_proj_detectabilitySuffix_le_of_comm {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) {j k : Fin q} (hcomm : P j * P k = P k * P j) :
    ‖P k (detectabilitySuffix P ψ j.castSucc)‖ ≤ ‖P k (detectabilitySuffix P ψ j.succ)‖ := by
  rw [detectabilitySuffix_castSucc]
  have heq : P k ((1 - P j) (detectabilitySuffix P ψ j.succ)) =
      (1 - P j) (P k (detectabilitySuffix P ψ j.succ)) := by
    change (P k * (1 - P j)) _ = ((1 - P j) * P k) _
    rw [mul_sub, mul_one, sub_mul, one_mul, hcomm]
  rw [heq]
  exact (hP j).one_sub.norm_apply_le _

/-- Telescoping Pythagorean identity `∑_j ‖P j (\varphi_{j+1})‖² = ‖ψ‖² - ‖φ‖²`. -/
theorem sum_norm_sq_proj_detectabilitySuffix {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) :
    ∑ j : Fin q, ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 =
      ‖ψ‖ ^ 2 - ‖prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ‖ ^ 2 := by
  have hstep : ∀ j : Fin q, ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 =
      ‖detectabilitySuffix P ψ j.succ‖ ^ 2 - ‖detectabilitySuffix P ψ j.castSucc‖ ^ 2 := by
    intro j
    have hpyth := (hP j).norm_sq_add_norm_sq_one_sub (detectabilitySuffix P ψ j.succ)
    rw [← detectabilitySuffix_castSucc] at hpyth
    linarith
  simp_rw [hstep]
  rw [sum_fin_succ_sub_castSucc (fun i ↦ ‖detectabilitySuffix P ψ i‖ ^ 2),
    detectabilitySuffix_last, detectabilitySuffix_zero]

section FiniteSuffix

variable [FiniteDimensional ℂ H]

/-- Two-projector step inequality on suffix vectors:
`‖P k (\varphi_j)‖ ≤ ‖P k (\varphi_{j+1})‖ + s_{jk} * ‖P j (\varphi_{j+1})‖`. -/
theorem norm_proj_detectabilitySuffix_step {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) (j k : Fin q) :
    ‖P k (detectabilitySuffix P ψ j.castSucc)‖ ≤
      ‖P k (detectabilitySuffix P ψ j.succ)‖ +
        nonUnitSingularBound (P j) (P k) * ‖P j (detectabilitySuffix P ψ j.succ)‖ := by
  rw [detectabilitySuffix_castSucc, nonUnitSingularBound_symm (hP j) (hP k)]
  exact norm_proj_mul_one_sub_le (hP k) (hP j) (detectabilitySuffix P ψ j.succ)

private lemma norm_proj_detectabilitySuffix_le_sum_filter {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) (k : Fin q) :
    ∀ d : ℕ, (hd : d ≤ k.val) →
      ‖P k (detectabilitySuffix P ψ ⟨k.val - d, by omega⟩)‖ ≤
        ∑ j ∈ (nonCommuteBefore P k).filter (fun j ↦ k.val - d ≤ j.val),
          nonUnitSingularBound (P j) (P k) * ‖P j (detectabilitySuffix P ψ j.succ)‖
  | 0, _ => by
    have heq : (⟨k.val - 0, by omega⟩ : Fin (q + 1)) = k.castSucc := by ext; simp
    rw [heq, proj_detectabilitySuffix_self hP ψ k, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (nonUnitSingularBound_nonneg _ _) (norm_nonneg _)
  | d + 1, hd => by
    let m := k.val - (d + 1)
    have hm_lt : m < k.val := by omega
    let j₀ : Fin q := ⟨m, hm_lt.trans k.isLt⟩
    have hcast : (⟨k.val - (d + 1), by omega⟩ : Fin (q + 1)) = j₀.castSucc := rfl
    have hsucc : (⟨k.val - d, by omega⟩ : Fin (q + 1)) = j₀.succ := by
      ext; change k.val - d = m + 1; omega
    have ih := norm_proj_detectabilitySuffix_le_sum_filter hP ψ k d (by omega)
    rw [hsucc, show k.val - d = m + 1 by omega] at ih
    rw [hcast, show k.val - (d + 1) = m from rfl]
    by_cases hcomm : P j₀ * P k = P k * P j₀
    · have hnotmem : j₀ ∉ nonCommuteBefore P k := fun h ↦ (mem_nonCommuteBefore.mp h).2 hcomm
      have hfilt : (nonCommuteBefore P k).filter (fun j ↦ m ≤ j.val) =
          (nonCommuteBefore P k).filter (fun j ↦ m + 1 ≤ j.val) := by
        ext j; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hj, hmj⟩ ↦ ⟨hj, ?_⟩, fun ⟨hj, hmj⟩ ↦ ⟨hj, by omega⟩⟩
        have hjne : j.val ≠ m := fun hval ↦ hnotmem (by convert hj; ext; exact hval.symm)
        omega
      rw [hfilt]
      exact (norm_proj_detectabilitySuffix_le_of_comm hP ψ hcomm).trans ih
    · have hmem : j₀ ∈ nonCommuteBefore P k := mem_nonCommuteBefore.mpr ⟨hm_lt, hcomm⟩
      have hfilt : (nonCommuteBefore P k).filter (fun j ↦ m ≤ j.val) =
          insert j₀ ((nonCommuteBefore P k).filter (fun j ↦ m + 1 ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hj, hmj⟩ ↦ (eq_or_lt_of_le hmj).elim
            (fun hval ↦ Or.inl (Fin.ext hval.symm)) (fun hlt ↦ Or.inr ⟨hj, hlt⟩),
          fun h ↦ h.elim (fun hjeq ↦ hjeq ▸ ⟨hmem, le_rfl⟩) (fun ⟨hj, hmj⟩ ↦ ⟨hj, by omega⟩)⟩
      have hnot_succ : j₀ ∉ (nonCommuteBefore P k).filter (fun j ↦ m + 1 ≤ j.val) := by simp [j₀]
      rw [hfilt, Finset.sum_insert hnot_succ]
      linarith [norm_proj_detectabilitySuffix_step hP ψ j₀ k]

/-- Commutator-filtered telescoping bound:
`‖P k φ‖ ≤ ∑_{j ∈ \mathcal{A}_k} s_{jk} ‖P j (\varphi_{j+1})‖`. -/
theorem norm_proj_detectability_le {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) (k : Fin q) :
    ‖P k (prodListOp (List.ofFn (fun i : Fin q ↦ 1 - P i)) ψ)‖ ≤
      ∑ j ∈ nonCommuteBefore P k,
        nonUnitSingularBound (P j) (P k) * ‖P j (detectabilitySuffix P ψ j.succ)‖ := by
  have h := norm_proj_detectabilitySuffix_le_sum_filter hP ψ k k.val le_rfl
  have h0 : (⟨k.val - k.val, by omega⟩ : Fin (q + 1)) = 0 := by ext; simp
  have hfilt : (nonCommuteBefore P k).filter (fun j ↦ k.val - k.val ≤ j.val) =
      nonCommuteBefore P k := by ext j; simp
  rwa [h0, detectabilitySuffix_zero, hfilt] at h

/-- Cauchy–Schwarz bound on `\langle φ, P_k φ \rangle = ‖P_k φ‖²`:
`‖P k φ‖² ≤ g_k ∑_{j ∈ \mathcal{A}_k} s_{jk}² ‖P j (\varphi_{j+1})‖²`. -/
theorem norm_sq_proj_detectability_le {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) (k : Fin q) :
    ‖P k (prodListOp (List.ofFn (fun i : Fin q ↦ 1 - P i)) ψ)‖ ^ 2 ≤
      (nonCommuteBeforeCount P k : ℝ) *
        ∑ j ∈ nonCommuteBefore P k,
          (nonUnitSingularBound (P j) (P k)) ^ 2 *
            ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 := by
  let S := nonCommuteBefore P k
  let f : Fin q → ℝ := fun j ↦
    nonUnitSingularBound (P j) (P k) * ‖P j (detectabilitySuffix P ψ j.succ)‖
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_proj_detectability_le hP ψ k) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  refine h1.trans (hcs.trans_eq ?_)
  rw [nonCommuteBeforeCount_apply]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2)

/-- Unconditional homogeneous energy inequality:
`Re ⟨φ, (∑_k P_k) φ⟩ ≤ ζ (‖ψ‖² - ‖φ‖²)` for every `ψ : H`. -/
theorem detectability_energy_le_sub_norm_sq {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) (ψ : H) :
    let φ := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ
    Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) ≤
      detectabilityZeta P * (‖ψ‖ ^ 2 - ‖φ‖ ^ 2) := by
  intro φ
  have hsum_re : Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) =
      ∑ k : Fin q, ‖P k φ‖ ^ 2 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ ((hP k).norm_sq_eq_re_inner φ).symm
  have hswap :
      (∑ k : Fin q, (nonCommuteBeforeCount P k : ℝ) *
        ∑ j ∈ nonCommuteBefore P k,
          (nonUnitSingularBound (P j) (P k)) ^ 2 *
            ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2) =
      ∑ j : Fin q, detectabilityZetaAt P j * ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 := by
    calc
      (∑ k : Fin q, (nonCommuteBeforeCount P k : ℝ) *
          ∑ j ∈ nonCommuteBefore P k,
            (nonUnitSingularBound (P j) (P k)) ^ 2 *
              ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2) =
          ∑ k : Fin q, ∑ j : Fin q,
            if j ∈ nonCommuteBefore P k then
              (nonCommuteBeforeCount P k : ℝ) * ((nonUnitSingularBound (P j) (P k)) ^ 2 *
                ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2)
            else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.filter_univ_mem (nonCommuteBefore P k), Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all
      _ = ∑ j : Fin q, ∑ k : Fin q,
            if j ∈ nonCommuteBefore P k then
              (nonCommuteBeforeCount P k : ℝ) * ((nonUnitSingularBound (P j) (P k)) ^ 2 *
                ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2)
            else 0 := Finset.sum_comm
      _ = ∑ j : Fin q, detectabilityZetaAt P j * ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, detectabilityZetaAt_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  calc
    Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) = ∑ k : Fin q, ‖P k φ‖ ^ 2 := hsum_re
    _ ≤ ∑ k : Fin q, (nonCommuteBeforeCount P k : ℝ) *
          ∑ j ∈ nonCommuteBefore P k,
            (nonUnitSingularBound (P j) (P k)) ^ 2 *
              ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ norm_sq_proj_detectability_le hP ψ k
    _ = ∑ j : Fin q, detectabilityZetaAt P j * ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 :=
      hswap
    _ ≤ ∑ j : Fin q, detectabilityZeta P * ‖P j (detectabilitySuffix P ψ j.succ)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (detectabilityZetaAt_le_detectabilityZeta P j) (sq_nonneg _)
    _ = detectabilityZeta P * (‖ψ‖ ^ 2 - ‖φ‖ ^ 2) := by
      rw [← Finset.mul_sum, sum_norm_sq_proj_detectabilitySuffix hP ψ]

/-- Unconditional energy inequality for sub-normalized vectors `‖ψ‖ ≤ 1`:
`Re ⟨φ, (∑_k P_k) φ⟩ ≤ ζ (1 - ‖φ‖²)`. -/
theorem detectability_energy_le {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) {ψ : H} (hψ : ‖ψ‖ ≤ 1) :
    let φ := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ
    Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) ≤
      detectabilityZeta P * (1 - ‖φ‖ ^ 2) := by
  intro φ
  have hsq : ‖ψ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ψ]
  exact (detectability_energy_le_sub_norm_sq hP ψ).trans
    (mul_le_mul_of_nonneg_left (by linarith) (detectabilityZeta_nonneg P))

/-- Detectability lemma under `0 < ε_φ + ζ`: all four denominators are strictly positive and the
full four-step chain holds. -/
theorem detectability_lemma_zeta {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) {ψ : H} (hψ : ‖ψ‖ = 1)
    (hφ : prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ ≠ 0)
    (hdenom : 0 <
      Complex.re (inner ℂ (prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ)
          ((∑ k : Fin q, P k) (prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ))) /
        ‖prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ‖ ^ 2 +
      detectabilityZeta P) :
    let φ := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ
    let ε := Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) / ‖φ‖ ^ 2
    let ζ := detectabilityZeta P
    let s := maxNonUnitSingular P
    let gtilde := (detectabilityTildeG P : ℝ)
    let g := (nonCommuteDegree P : ℝ)
    ‖φ‖ ^ 2 ≤ ζ / (ε + ζ) ∧
      ζ / (ε + ζ) ≤ (s ^ 2 * gtilde) / (ε + s ^ 2 * gtilde) ∧
      (s ^ 2 * gtilde) / (ε + s ^ 2 * gtilde) ≤ (s ^ 2 * g ^ 2) / (ε + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (ε + s ^ 2 * g ^ 2) ≤ g ^ 2 / (ε + g ^ 2) := by
  intro φ ε ζ s gtilde g
  have hφ_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
  have hre_nn : 0 ≤ Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [← (hP k).norm_sq_eq_re_inner φ]; exact sq_nonneg _
  have hε_nn : 0 ≤ ε := div_nonneg hre_nn hφ_pos.le
  have henergy : ε * ‖φ‖ ^ 2 ≤ ζ * (1 - ‖φ‖ ^ 2) := by
    rw [div_mul_cancel₀ _ hφ_pos.ne']
    exact detectability_energy_le hP hψ.le
  have h1 : ‖φ‖ ^ 2 ≤ ζ / (ε + ζ) := (le_div_iff₀ hdenom).mpr (by linarith)
  have hle1 : ζ ≤ s ^ 2 * gtilde := detectabilityZeta_le_sq_mul_tildeG P
  have hle2 : s ^ 2 * gtilde ≤ s ^ 2 * g ^ 2 := sq_maxNonUnitSingular_mul_tildeG_le P
  have hle3 : s ^ 2 * g ^ 2 ≤ g ^ 2 := sq_maxNonUnitSingular_mul_sq_nonCommuteDegree_le hP
  exact ⟨h1, div_add_mono_right hε_nn hdenom hle1,
    div_add_mono_right hε_nn (by linarith) hle2,
    div_add_mono_right hε_nn (by linarith) hle3⟩

/-- Stronger detectability lemma: for any normalized state `ψ` (`‖ψ‖ = 1`) whose
complement-product vector `φ` is nonzero and has positive energy expectation `0 < ε_φ`, all four
bounds `‖φ‖² ≤ ζ / (ε_φ + ζ) ≤ (s² g̃) / (ε_φ + s² g̃) ≤ (s² g²) / (ε_φ + s² g²) ≤ g² / (ε_φ + g²)`
hold with strictly positive denominators. -/
theorem detectability_lemma {q : ℕ} {P : Fin q → (H →L[ℂ] H)}
    (hP : ∀ k, IsOrthProj (P k)) {ψ : H} (hψ : ‖ψ‖ = 1)
    (hφ : prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ ≠ 0)
    (hpos : 0 <
      Complex.re (inner ℂ (prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ)
          ((∑ k : Fin q, P k) (prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ))) /
        ‖prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ‖ ^ 2) :
    let φ := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - P k)) ψ
    let ε := Complex.re (inner ℂ φ ((∑ k : Fin q, P k) φ)) / ‖φ‖ ^ 2
    let ζ := detectabilityZeta P
    let s := maxNonUnitSingular P
    let gtilde := (detectabilityTildeG P : ℝ)
    let g := (nonCommuteDegree P : ℝ)
    ‖φ‖ ^ 2 ≤ ζ / (ε + ζ) ∧
      ζ / (ε + ζ) ≤ (s ^ 2 * gtilde) / (ε + s ^ 2 * gtilde) ∧
      (s ^ 2 * gtilde) / (ε + s ^ 2 * gtilde) ≤ (s ^ 2 * g ^ 2) / (ε + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (ε + s ^ 2 * g ^ 2) ≤ g ^ 2 / (ε + g ^ 2) :=
  detectability_lemma_zeta hP hψ hφ (add_pos_of_pos_of_nonneg hpos (detectabilityZeta_nonneg P))

end FiniteSuffix

end CompleteSuffix

end SuffixAndLemma1

section BoundaryCounterexample

/-- Genuine-carrier boundary counterexample on `ℂ²` (`q = 1`, `P 0 = |0⟩⟨0|`, `ψ = |1⟩`): when `ψ`
is a normalized zero-energy ground state of commuting projectors, `φ = ψ ≠ 0` satisfies
`‖φ‖² = 1` whereas `ε_φ = 0` and `ζ = g̃ = g = 0`, so every formal denominator `ε_φ + ζ`, ...,
`ε_φ + g²` vanishes (and every formal ratio in Lean evaluates to `0 < 1`). -/
theorem exists_commuting_groundState_detectability_boundary :
    ∃ (P : Fin 1 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ψ : EuclideanSpace ℂ (Fin 2)), (∀ k, IsOrthProj (P k)) ∧ ‖ψ‖ = 1 ∧
      let φ := prodListOp (List.ofFn (fun k : Fin 1 ↦ 1 - P k)) ψ
      let ε := Complex.re (inner ℂ φ ((∑ k : Fin 1, P k) φ)) / ‖φ‖ ^ 2
      φ ≠ 0 ∧ ‖φ‖ ^ 2 = 1 ∧ ε = 0 ∧ detectabilityZeta P = 0 ∧ detectabilityTildeG P = 0 ∧
      nonCommuteDegree P = 0 ∧ ε + (nonCommuteDegree P : ℝ) ^ 2 = 0 ∧
      ¬ (‖φ‖ ^ 2 ≤ detectabilityZeta P / (ε + detectabilityZeta P)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {b 0}
  let P : Fin 1 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun _ ↦ U.starProjection
  have he₁_orth : b 1 ∈ Uᗮ :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (b.inner_eq_zero (by decide))
  have hP₀_e₁ : U.starProjection (b 1) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff U).mpr he₁_orth
  have he₁_norm : ‖b 1‖ = 1 := b.norm_eq_one 1
  have hφ_eq : prodListOp (List.ofFn (fun k : Fin 1 ↦ 1 - P k)) (b 1) = b 1 := by
    rw [List.ofFn_succ, List.ofFn_zero, prodListOp_singleton]; simp [P, hP₀_e₁]
  have hg0 : nonCommuteDegree P = 0 := by
    classical
    rw [nonCommuteDegree]
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Nat.zero_le _)
    have hempty : Finset.univ.filter (fun k : Fin 1 ↦ k ≠ j ∧ P j * P k ≠ P k * P j) = ∅ := by
      ext k; simp [Fin.eq_zero k, Fin.eq_zero j]
    simp [hempty]
  have hgtilde0 : detectabilityTildeG P = 0 := by
    have hle := detectabilityTildeG_le_sq P; rw [hg0] at hle; omega
  have hzeta0 : detectabilityZeta P = 0 := le_antisymm
    ((detectabilityZeta_le_sq_mul_tildeG P).trans_eq (by rw [hgtilde0]; simp))
    (detectabilityZeta_nonneg P)
  refine ⟨P, b 1, fun _ ↦ isOrthProj_starProjection U, he₁_norm, ?_⟩
  dsimp only; rw [hφ_eq]
  have he₁_ne : b 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
  have hε0 : Complex.re (inner ℂ (b 1) ((∑ k : Fin 1, P k) (b 1))) / ‖b 1‖ ^ 2 = 0 := by
    simp [P, hP₀_e₁]
  exact ⟨he₁_ne, by rw [he₁_norm]; norm_num, hε0, hzeta0, hgtilde0, hg0,
    by rw [hε0, hg0]; norm_num, by rw [hε0, hzeta0, he₁_norm]; norm_num⟩

end BoundaryCounterexample

section FrustrationFreeComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma prodListOp_ofFn_flatten_map {α : Type*} {m : ℕ} (es : Fin m → List α)
    (f : α → (H →L[ℂ] H)) :
    prodListOp (List.ofFn (fun l : Fin m ↦ prodListOp ((es l).map f))) =
      prodListOp (((List.ofFn es).flatten).map f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.map_append, prodListOp_cons,
      prodListOp_append, ih (fun l ↦ es l.succ)]

private noncomputable def equivOfNodupCover {ι : Type*} {L : List ι}
    (hnd : L.Nodup) (hcov : ∀ i : ι, i ∈ L) : Fin L.length ≃ ι :=
  Equiv.ofBijective (fun j : Fin L.length ↦ L[j.val])
    ⟨fun _ _ heq ↦ Fin.ext ((hnd.getElem_inj_iff).mp heq),
      fun i ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hcov i)
        exact ⟨⟨k, hk⟩, rfl⟩⟩

private lemma list_ofFn_getElem_map {α β : Type*} (L : List α) (g : α → β) :
    List.ofFn (fun j : Fin L.length ↦ g L[j.val]) = L.map g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    rw [List.ofFn_succ, List.map_cons, ← ih]
    rfl

private lemma prodListOp_sandwiched_mul {P : H →L[ℂ] H} (hP : P * P = P)
    (Bs : List (H →L[ℂ] H)) (hcomm : ∀ B ∈ Bs, Commute P B) :
    prodListOp (Bs.map (fun B ↦ P * B * P)) * P = P * prodListOp Bs * P := by
  induction Bs with
  | nil => simp [hP]
  | cons B Bs ih =>
    rw [List.map_cons, prodListOp_cons, prodListOp_cons, mul_assoc,
      ih (fun C hC ↦ hcomm C (List.mem_cons_of_mem B hC))]
    have hPB : Commute P B := hcomm B List.mem_cons_self
    calc
      (P * B * P) * (P * prodListOp Bs * P) = P * B * (P * P) * prodListOp Bs * P := by
        simp only [mul_assoc]
      _ = P * (B * P) * prodListOp Bs * P := by rw [hP]; simp only [mul_assoc]
      _ = (P * P) * (B * prodListOp Bs) * P := by rw [← hPB.eq]; simp only [mul_assoc]
      _ = P * (B * prodListOp Bs) * P := by rw [hP]

private lemma prodListOp_sandwiched_eq {P : H →L[ℂ] H} (hP : P * P = P)
    {Bs : List (H →L[ℂ] H)} (hBs : Bs ≠ []) (hcomm : ∀ B ∈ Bs, Commute P B) :
    prodListOp (Bs.map (fun B ↦ P * B * P)) = P * prodListOp Bs * P := by
  have hright : prodListOp (Bs.map (fun B ↦ P * B * P)) * P =
      prodListOp (Bs.map (fun B ↦ P * B * P)) := by
    rw [← List.dropLast_append_getLast hBs, List.map_append, List.map_singleton,
      prodListOp_append, prodListOp_singleton, mul_assoc, mul_assoc, hP]
  rw [← hright, prodListOp_sandwiched_mul hP Bs hcomm]

section CompleteOnly

variable [CompleteSpace H]

/-- Each complement projector `1 - ham.proj k` preserves `(ham.groundSpace)ᗮ`. -/
theorem one_sub_proj_mem_groundSpace_orthogonal {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (k : ι) {x : H} (hx : x ∈ ham.groundSpaceᗮ) :
    (1 - ham.proj k) x ∈ ham.groundSpaceᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hku : ham.proj k u = 0 := (Submodule.mem_iInf _).mp hu k
  have h1ku : (1 - ham.proj k) u = u := by rw [sub_apply, one_apply_eq_self, hku, sub_zero]
  rw [← (ham.isOrthProj_proj k).one_sub.1.adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, h1ku, hx u hu]

/-- Any ordered product of complement projectors `1 - ham.proj k` preserves
`(ham.groundSpace)ᗮ`. -/
theorem prodListOp_one_sub_proj_mem_groundSpace_orthogonal {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (ks : List ι) {x : H} (hx : x ∈ ham.groundSpaceᗮ) :
    prodListOp (ks.map (fun k ↦ 1 - ham.proj k)) x ∈ ham.groundSpaceᗮ := by
  induction ks with
  | nil => simpa using hx
  | cons k ks ih =>
    rw [List.map_cons, prodListOp_cons, mul_apply_eq_comp]
    exact one_sub_proj_mem_groundSpace_orthogonal ham k ih

/-- Reindexing `ham : FrustrationFreeHam ι H` along an equivalence `e : α ≃ ι`. -/
def FrustrationFreeHam.reindex {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) : FrustrationFreeHam α H where
  proj a := ham.proj (e a)
  isOrthProj_proj a := ham.isOrthProj_proj (e a)
  nontrivial_groundSpace := by
    rw [e.iInf_comp (g := fun i : ι ↦ (ham.proj i).ker)]
    exact ham.nontrivial_groundSpace

/-- Projector evaluation for a reindexed frustration-free Hamiltonian. -/
@[simp]
theorem FrustrationFreeHam.reindex_proj {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) (a : α) :
    (ham.reindex e).proj a = ham.proj (e a) := by rfl

/-- Reindexing preserves the total Hamiltonian operator `ham.op`. -/
@[simp]
theorem FrustrationFreeHam.reindex_op {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) : (ham.reindex e).op = ham.op := by
  exact e.sum_comp ham.proj

/-- Reindexing preserves the ground-state subspace `ham.groundSpace`. -/
@[simp]
theorem FrustrationFreeHam.reindex_groundSpace {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) : (ham.reindex e).groundSpace = ham.groundSpace := by
  exact e.iInf_comp (g := fun i : ι ↦ (ham.proj i).ker)

private lemma op_def {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    ham.op = ∑ k : ι, ham.proj k := rfl

private lemma groundSpace_def {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    ham.groundSpace = ⨅ k : ι, (ham.proj k).ker := rfl

private lemma spectralGap_def {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    ham.spectralGap =
      sInf {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue ham.op.toLinearMap (μ : ℂ)} := rfl

/-- Reindexing preserves the spectral gap `ham.spectralGap`. -/
@[simp]
theorem FrustrationFreeHam.reindex_spectralGap {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) :
    (ham.reindex e).spectralGap = ham.spectralGap := by
  rw [spectralGap_def, spectralGap_def, FrustrationFreeHam.reindex_op]

/-- Reindexing preserves the non-commutation index `ham.nonCommuteIndex`. -/
@[simp]
theorem FrustrationFreeHam.reindex_nonCommuteIndex {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) :
    (ham.reindex e).nonCommuteIndex = ham.nonCommuteIndex := by
  classical
  rw [nonCommuteIndex_eq_sup, nonCommuteIndex_eq_sup]
  let f : ι → ℕ := fun k ↦
    #{j ∈ (Finset.univ : Finset ι) | j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}
  let f' : α → ℕ := fun a ↦
    #{b ∈ (Finset.univ : Finset α) | b ≠ a ∧
      (ham.reindex e).proj b * (ham.reindex e).proj a ≠
        (ham.reindex e).proj a * (ham.reindex e).proj b}
  change Finset.univ.sup f' = Finset.univ.sup f
  have hfeq : ∀ a : α, f' a = f (e a) := fun a ↦ by
    refine Finset.card_bij (fun b _ ↦ e b) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro b hb; rcases Finset.mem_filter.mp hb with ⟨_, hne, hnc⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.ne hne, hnc⟩
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨_, hne, hnc⟩
      refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply j⟩
      · intro h; exact hne (by rw [← h, e.apply_symm_apply])
      · simpa using hnc
  refine le_antisymm (Finset.sup_le fun a _ ↦ hfeq a ▸ Finset.le_sup (Finset.mem_univ (e a)))
    (Finset.sup_le fun i _ ↦ ?_)
  have h := Finset.le_sup (f := f') (Finset.mem_univ (e.symm i))
  rwa [hfeq (e.symm i), e.apply_symm_apply] at h

private lemma commute_one_sub_prodListOp_map {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) {a : ι} {as : List ι}
    (hcomm : ∀ j ∈ as, Commute (ham.proj a) (ham.proj j)) :
    Commute (1 - ham.proj a) (prodListOp (as.map (fun i ↦ 1 - ham.proj i))) := by
  induction as with
  | nil => exact Commute.one_right _
  | cons b bs ih =>
    rw [List.map_cons, prodListOp_cons]
    exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      (hcomm b List.mem_cons_self))).mul_right (ih fun j hj ↦ hcomm j (List.mem_cons_of_mem b hj))

end CompleteOnly

section FrustrationFreeDetectability

variable [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma groundProjector_def {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    ham.groundProjector = ham.groundSpace.starProjection := rfl

/-- Reindexing preserves the ground-state orthogonal projector `ham.groundProjector`. -/
@[simp]
theorem FrustrationFreeHam.reindex_groundProjector {α ι : Type*} [Fintype α] [Fintype ι]
    (ham : FrustrationFreeHam ι H) (e : α ≃ ι) :
    (ham.reindex e).groundProjector = ham.groundProjector := by
  rw [groundProjector_def, groundProjector_def]
  congr 1
  exact FrustrationFreeHam.reindex_groundSpace ham e

/-- If `(ham.groundSpace)ᗮ ≠ ⊥`, the finite-dimensional frustration-free Hamiltonian `ham` has
strictly positive spectral gap `0 < ham.spectralGap`. -/
theorem spectralGap_pos_of_ne_groundSpace {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (horth : ham.groundSpaceᗮ ≠ ⊥) :
    0 < ham.spectralGap := by
  set n := Module.finrank ℂ H
  have hsa : IsSelfAdjoint ham.op := by
    change star ham.op = ham.op
    rw [op_def, star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (ham.isOrthProj_proj k).1.star_eq
  have hsym : (ham.op : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    refine _root_.eigenvalue_nonneg_of_nonneg
      (hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i) fun u ↦ ?_
    change 0 ≤ Complex.re (inner ℂ u (ham.op u))
    rw [op_def]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [← (ham.isOrthProj_proj k).norm_sq_eq_re_inner]; exact sq_nonneg _
  have hzero_ground : ∀ i : Fin n, lam i = 0 → b i ∈ ham.groundSpace := fun i hli ↦ by
    have heig : ham.op (b i) = (lam i : ℂ) • b i :=
      hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
    rw [hli, Complex.ofReal_zero, zero_smul] at heig
    have hinner : Complex.re (inner ℂ (b i) (ham.op (b i))) = 0 := by rw [heig]; simp
    rw [op_def] at hinner
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum] at hinner
    rw [groundSpace_def, Submodule.mem_iInf]
    intro k
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ Complex.re (inner ℂ (b i) (ham.proj j (b i))) := fun j _ ↦ by
      rw [← (ham.isOrthProj_proj j).norm_sq_eq_re_inner]; exact sq_nonneg _
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hinner k (Finset.mem_univ k)
    rwa [← (ham.isOrthProj_proj k).norm_sq_eq_re_inner, sq_eq_zero_iff, norm_eq_zero] at hk0
  obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i : Fin n, b.repr v i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (by rw [← b.sum_repr v]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i])
  have hlam_i₀_ne : lam i₀ ≠ 0 := fun h0 ↦
    hi₀_ne (by rw [OrthonormalBasis.repr_apply_apply]; exact hv_orth (b i₀) (hzero_ground i₀ h0))
  have hlam_i₀_pos : 0 < lam i₀ := lt_of_le_of_ne (hlam_nn i₀) (Ne.symm hlam_i₀_ne)
  let F : Finset ℝ := (Finset.univ.filter (fun i : Fin n ↦ 0 < lam i)).image lam
  have hF_ne : F.Nonempty := ⟨lam i₀, Finset.mem_image.mpr
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_i₀_pos⟩, rfl⟩⟩
  have hmin_pos : 0 < F.min' hF_ne := (Finset.lt_min'_iff F hF_ne).mpr fun μ hμ ↦ by
    rcases Finset.mem_image.mp hμ with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
  have hS_ne : {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue ham.op.toLinearMap (μ : ℂ)}.Nonempty :=
    ⟨lam i₀, hlam_i₀_pos, hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i₀⟩
  refine hmin_pos.trans_le (le_csInf hS_ne fun μ hμ ↦ ?_)
  obtain ⟨i, hi⟩ := hsym.exists_eigenvalues_eq (rfl : Module.finrank ℂ H = n) hμ.2
  have hiR : lam i = μ := Complex.ofReal_injective hi
  exact Finset.min'_le F μ (Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiR.symm ▸ hμ.1⟩, hiR⟩)

/-- On a finite-dimensional Hilbert space, `0 < ham.spectralGap` if and only if
`ham.groundProjector ≠ 1`. -/
theorem spectralGap_pos_iff_groundProjector_ne_one {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) : 0 < ham.spectralGap ↔ ham.groundProjector ≠ 1 := by
  constructor
  · intro hpos hQ1
    have hop0 : ham.op = 0 := ContinuousLinearMap.ext fun x ↦ by
      have hx : x ∈ ham.groundSpace := by
        have hmem := ham.groundSpace.starProjection_apply_mem x
        change ham.groundProjector x ∈ ham.groundSpace at hmem
        rwa [hQ1, one_apply_eq_self] at hmem
      rw [op_def]
      simp only [FunLike.coe_sum, Finset.sum_apply, zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ (Submodule.mem_iInf _).mp hx k
    have hempty :
        {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue ham.op.toLinearMap (μ : ℂ)} = ∅ := by
      ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hμ heig
      obtain ⟨v, hv_mem, hv_ne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp heig)
      have hv_eq : ham.op v = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv_mem
      rw [hop0, zero_apply] at hv_eq
      rcases smul_eq_zero.mp hv_eq.symm with hμ0 | hv0
      · exact hμ.ne' (Complex.ofReal_injective hμ0)
      · exact hv_ne hv0
    rw [spectralGap_def, hempty, Real.sInf_empty] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    refine spectralGap_pos_of_ne_groundSpace ham fun hbot ↦ hne (ContinuousLinearMap.ext fun x ↦ ?_)
    have horth_mem : (1 - ham.groundProjector) x ∈ ham.groundSpaceᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [sub_apply, one_apply_eq_self]
      exact Submodule.inner_right_of_mem_orthogonal hu
        (ham.groundSpace.sub_starProjection_mem_orthogonal x)
    rw [hbot, Submodule.mem_bot, sub_apply, one_apply_eq_self, sub_eq_zero] at horth_mem
    exact horth_mem.symm

/-- Homogeneous orthogonal-complement detectability inequality: for every `x ∈ (ham.groundSpace)ᗮ`
when `ham.groundProjector ≠ 1`, `‖φ‖² ≤ (ζ / (γ + ζ)) ‖x‖²`. -/
theorem norm_sq_prod_one_sub_orth_le_mul {q : ℕ} (ham : FrustrationFreeHam (Fin q) H)
    (hne : ham.groundProjector ≠ 1) {x : H} (hx : x ∈ ham.groundSpaceᗮ) :
    ‖prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k)) x‖ ^ 2 ≤
      (detectabilityZeta ham.proj / (ham.spectralGap + detectabilityZeta ham.proj)) *
        ‖x‖ ^ 2 := by
  set φ := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k)) x
  set γ := ham.spectralGap
  set ζ := detectabilityZeta ham.proj
  have hγ : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hdenom : 0 < γ + ζ := add_pos_of_pos_of_nonneg hγ (detectabilityZeta_nonneg ham.proj)
  have hφ_orth : φ ∈ ham.groundSpaceᗮ := by
    have hmap : List.ofFn (fun k : Fin q ↦ 1 - ham.proj k) =
        (List.ofFn id).map (fun k ↦ 1 - ham.proj k) := by rw [List.map_ofFn]; rfl
    change prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k)) x ∈ _
    rw [hmap]
    exact prodListOp_one_sub_proj_mem_groundSpace_orthogonal ham (List.ofFn id) hx
  have hgap := ham.spectralGap_mul_norm_sq_le hφ_orth
  have henergy : Complex.re (inner ℂ φ (ham.op φ)) ≤ ζ * (‖x‖ ^ 2 - ‖φ‖ ^ 2) :=
    detectability_energy_le_sub_norm_sq ham.isOrthProj_proj x
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
  linarith

private lemma detectability_gap_ratio_chain {q : ℕ} (ham : FrustrationFreeHam (Fin q) H)
    (hγ : 0 < ham.spectralGap) :
    let γ := ham.spectralGap
    let ζ := detectabilityZeta ham.proj
    let s := maxNonUnitSingular ham.proj
    let gtilde := (detectabilityTildeG ham.proj : ℝ)
    let g := (nonCommuteDegree ham.proj : ℝ)
    ζ / (γ + ζ) ≤ (s ^ 2 * gtilde) / (γ + s ^ 2 * gtilde) ∧
      (s ^ 2 * gtilde) / (γ + s ^ 2 * gtilde) ≤ (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ≤ g ^ 2 / (γ + g ^ 2) := by
  intro γ ζ s gtilde g
  have hdenom : 0 < γ + ζ := add_pos_of_pos_of_nonneg hγ (detectabilityZeta_nonneg ham.proj)
  exact ⟨div_add_mono_right hγ.le hdenom (detectabilityZeta_le_sq_mul_tildeG ham.proj),
    div_add_mono_right hγ.le (by linarith [detectabilityZeta_le_sq_mul_tildeG ham.proj])
      (sq_maxNonUnitSingular_mul_tildeG_le ham.proj),
    div_add_mono_right hγ.le (by linarith [detectabilityZeta_le_sq_mul_tildeG ham.proj,
        sq_maxNonUnitSingular_mul_tildeG_le ham.proj])
      (sq_maxNonUnitSingular_mul_sq_nonCommuteDegree_le ham.isOrthProj_proj)⟩

/-- Orthogonal-complement detectability chain: for any `ψ ∈ (ham.groundSpace)ᗮ` with `‖ψ‖ ≤ 1`
when `ham.groundProjector ≠ 1`, `φ = (1 - P_0) ⋯ (1 - P_{q-1}) ψ` lies in `(ham.groundSpace)ᗮ`
and satisfies all four bounds
`‖φ‖² ≤ ζ / (γ + ζ) ≤ (s² g̃) / (γ + s² g̃) ≤ (s² g²) / (γ + s² g²) ≤ g² / (γ + g²)`. -/
theorem detectability_orth_groundSpace {q : ℕ} (ham : FrustrationFreeHam (Fin q) H)
    (hne : ham.groundProjector ≠ 1) {ψ : H} (hψ_orth : ψ ∈ ham.groundSpaceᗮ)
    (hψ_norm : ‖ψ‖ ≤ 1) :
    let φ := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k)) ψ
    let γ := ham.spectralGap; let ζ := detectabilityZeta ham.proj
    let s := maxNonUnitSingular ham.proj; let gtilde := (detectabilityTildeG ham.proj : ℝ)
    let g := (nonCommuteDegree ham.proj : ℝ)
    φ ∈ ham.groundSpaceᗮ ∧ ‖φ‖ ^ 2 ≤ ζ / (γ + ζ) ∧
      ζ / (γ + ζ) ≤ (s ^ 2 * gtilde) / (γ + s ^ 2 * gtilde) ∧
      (s ^ 2 * gtilde) / (γ + s ^ 2 * gtilde) ≤ (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ≤ g ^ 2 / (γ + g ^ 2) := by
  intro φ γ ζ s gtilde g
  have hγ : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hdenom : 0 < γ + ζ := add_pos_of_pos_of_nonneg hγ (detectabilityZeta_nonneg ham.proj)
  have hφ_orth : φ ∈ ham.groundSpaceᗮ := by
    have hmap : List.ofFn (fun k : Fin q ↦ 1 - ham.proj k) =
        (List.ofFn id).map (fun k ↦ 1 - ham.proj k) := by rw [List.map_ofFn]; rfl
    change prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k)) ψ ∈ _
    rw [hmap]
    exact prodListOp_one_sub_proj_mem_groundSpace_orthogonal ham (List.ofFn id) hψ_orth
  have hsq_ψ : ‖ψ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ψ]
  have h1 : ‖φ‖ ^ 2 ≤ ζ / (γ + ζ) :=
    (norm_sq_prod_one_sub_orth_le_mul ham hne hψ_orth).trans
      ((mul_le_mul_of_nonneg_left hsq_ψ
        (div_nonneg (detectabilityZeta_nonneg ham.proj) hdenom.le)).trans_eq (mul_one _))
  exact ⟨hφ_orth, h1, detectability_gap_ratio_chain ham hγ⟩

/-- Reduced complement projector `\bar{Q}_k = (1 - Q_0)(1 - P_k)(1 - Q_0)`. -/
noncomputable def reducedComplementProj {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (k : ι) : H →L[ℂ] H :=
  (1 - ham.groundProjector) * (1 - ham.proj k) * (1 - ham.groundProjector)

/-- Definitional unfolding of `reducedComplementProj`. -/
lemma reducedComplementProj_def {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    reducedComplementProj ham = fun k ↦
      (1 - ham.groundProjector) * (1 - ham.proj k) * (1 - ham.groundProjector) := by
  rfl

/-- Evaluation of `reducedComplementProj ham k`. -/
@[simp]
theorem reducedComplementProj_apply {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H)
    (k : ι) : reducedComplementProj ham k =
      (1 - ham.groundProjector) * (1 - ham.proj k) * (1 - ham.groundProjector) := by
  rfl

private lemma groundProjector_mul_proj {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (k : ι) :
    ham.groundProjector * ham.proj k = 0 :=
  (ham.commute_proj_groundProjector k).symm.eq.trans (ham.proj_mul_groundProjector k)

/-- `reducedComplementProj ham k` equals `(1 - ham.proj k) - ham.groundProjector`. -/
theorem reducedComplementProj_eq_sub {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H)
    (k : ι) : reducedComplementProj ham k = (1 - ham.proj k) - ham.groundProjector := by
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  rw [reducedComplementProj_apply]
  calc
    (1 - ham.groundProjector) * (1 - ham.proj k) * (1 - ham.groundProjector) =
        1 - ham.proj k - 2 • ham.groundProjector +
          ham.groundProjector * ham.proj k + ham.proj k * ham.groundProjector +
          ham.groundProjector * ham.groundProjector -
          ham.groundProjector * ham.proj k * ham.groundProjector := by noncomm_ring
    _ = 1 - ham.proj k - 2 • ham.groundProjector + 0 + 0 + ham.groundProjector - 0 := by
      rw [ham.proj_mul_groundProjector k, groundProjector_mul_proj ham k, hQ0.2, zero_mul]
    _ = (1 - ham.proj k) - ham.groundProjector := by abel

/-- Each `reducedComplementProj ham k` is an orthogonal projector. -/
theorem isOrthProj_reducedComplementProj {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H)
    (k : ι) : IsOrthProj (reducedComplementProj ham k) := by
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  have hcomm : Commute (1 - ham.groundProjector) (1 - ham.proj k) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      (ham.commute_proj_groundProjector k).symm)
  have heq : reducedComplementProj ham k = (1 - ham.groundProjector) * (1 - ham.proj k) := by
    rw [reducedComplementProj_apply, mul_assoc, ← hcomm.eq, ← mul_assoc, hQ0.one_sub.2]
  exact heq ▸ hQ0.one_sub.mul_of_commute (ham.isOrthProj_proj k).one_sub hcomm

private lemma commute_one_sub_groundProjector_prodListOp {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (ks : List ι) :
    Commute (1 - ham.groundProjector) (prodListOp (ks.map (fun k ↦ 1 - ham.proj k))) := by
  induction ks with
  | nil => exact Commute.one_right _
  | cons k ks ih =>
    rw [List.map_cons, prodListOp_cons]
    exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      (ham.commute_proj_groundProjector k).symm)).mul_right ih

private lemma prodListOp_reducedComplementProj_eq {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) {ks : List ι} (hks : ks ≠ []) :
    prodListOp (ks.map (reducedComplementProj ham)) =
      (1 - ham.groundProjector) * prodListOp (ks.map (fun k ↦ 1 - ham.proj k)) *
        (1 - ham.groundProjector) := by
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  have hne_map : ks.map (fun k ↦ 1 - ham.proj k) ≠ [] := by simpa using hks
  have hmap : ks.map (reducedComplementProj ham) =
      (ks.map (fun k ↦ 1 - ham.proj k)).map
        (fun B ↦ (1 - ham.groundProjector) * B * (1 - ham.groundProjector)) := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact prodListOp_sandwiched_eq hQ0.one_sub.2 hne_map fun B hB ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      (ham.commute_proj_groundProjector k).symm)

/-- Operator-norm detectability bound for reduced complement projectors `\bar{Q}_k`: when
`ham.groundProjector ≠ 1`, `‖\bar{Q}_0 ⋯ \bar{Q}_{q-1}‖² ≤ ζ / (γ + ζ)` together with the chain
up to `≤ g² / (γ + g²)`. -/
theorem norm_sq_prod_reducedComplementProj_le {q : ℕ} (ham : FrustrationFreeHam (Fin q) H)
    (hne : ham.groundProjector ≠ 1) :
    let T := prodListOp (List.ofFn (reducedComplementProj ham))
    let γ := ham.spectralGap; let ζ := detectabilityZeta ham.proj
    let s := maxNonUnitSingular ham.proj; let gtilde := (detectabilityTildeG ham.proj : ℝ)
    let g := (nonCommuteDegree ham.proj : ℝ)
    ‖T‖ ^ 2 ≤ ζ / (γ + ζ) ∧
      ζ / (γ + ζ) ≤ (s ^ 2 * gtilde) / (γ + s ^ 2 * gtilde) ∧
      (s ^ 2 * gtilde) / (γ + s ^ 2 * gtilde) ≤ (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ≤ g ^ 2 / (γ + g ^ 2) := by
  intro T γ ζ s gtilde g
  have hq0 : q ≠ 0 := by
    rintro rfl
    refine hne (ContinuousLinearMap.ext fun x ↦ ?_)
    have hx : x ∈ ham.groundSpace := by rw [groundSpace_def]; simp
    exact ham.groundSpace.eq_starProjection_of_mem_of_inner_eq_zero hx fun _ _ ↦ by simp
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  have hγ : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hζ : 0 ≤ ζ := detectabilityZeta_nonneg ham.proj
  have hdenom : 0 < γ + ζ := by linarith
  have hratio_nn : 0 ≤ ζ / (γ + ζ) := div_nonneg hζ hdenom.le
  have hlist_ne : (List.ofFn id : List (Fin q)) ≠ [] := fun hnil ↦ by
    have hlen := congrArg List.length hnil; simp [hq0] at hlen
  have hT_eq : T = (1 - ham.groundProjector) *
      prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k)) * (1 - ham.groundProjector) := by
    have hm1 : List.ofFn (reducedComplementProj ham) =
        (List.ofFn id).map (reducedComplementProj ham) := by rw [List.map_ofFn]; rfl
    have hm2 : List.ofFn (fun k : Fin q ↦ 1 - ham.proj k) =
        (List.ofFn id).map (fun k ↦ 1 - ham.proj k) := by rw [List.map_ofFn]; rfl
    change prodListOp (List.ofFn (reducedComplementProj ham)) = _
    rw [hm1, hm2]
    exact prodListOp_reducedComplementProj_eq ham hlist_ne
  set r := Real.sqrt (ζ / (γ + ζ))
  have hr_sq : r ^ 2 = ζ / (γ + ζ) := Real.sq_sqrt hratio_nn
  have hT_le_r : ‖T‖ ≤ r := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
    let y := (1 - ham.groundProjector) x
    let B := prodListOp (List.ofFn (fun k : Fin q ↦ 1 - ham.proj k))
    have hy_orth : y ∈ ham.groundSpaceᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      change inner ℂ u ((1 - ham.groundSpace.starProjection) x) = 0
      rw [sub_apply, one_apply_eq_self]
      exact Submodule.inner_right_of_mem_orthogonal hu
        (ham.groundSpace.sub_starProjection_mem_orthogonal x)
    have hTx : T x = (1 - ham.groundProjector) (B y) := by rw [hT_eq]; rfl
    have hsq_Tx : ‖T x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
      calc
        ‖T x‖ ^ 2 ≤ ‖B y‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hTx ▸ hQ0.one_sub.norm_apply_le (B y)) 2
        _ ≤ (ζ / (γ + ζ)) * ‖y‖ ^ 2 := norm_sq_prod_one_sub_orth_le_mul ham hne hy_orth
        _ ≤ (ζ / (γ + ζ)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hQ0.one_sub.norm_apply_le x) 2) hratio_nn
        _ = (r * ‖x‖) ^ 2 := by rw [mul_pow, hr_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq_Tx
  exact ⟨hr_sq ▸ pow_le_pow_left₀ (norm_nonneg _) hT_le_r 2, detectability_gap_ratio_chain ham hγ⟩

private lemma prodListOp_one_sub_mul_groundProjector {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (es : List ι) :
    prodListOp (es.map (fun i ↦ 1 - ham.proj i)) * ham.groundProjector =
      ham.groundProjector := by
  induction es with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, prodListOp_cons, mul_assoc, ih, sub_mul, one_mul,
      ham.proj_mul_groundProjector a, sub_zero]

/-- When local projectors in a list `es : List ι` pairwise commute, their complement product
`PiOp = ∏_{i ∈ es} (1 - P_i)` is an orthogonal projector, `(1 - Q_0) PiOp (1 - Q_0) = PiOp - Q_0`,
and `PiOp - Q_0` is also an orthogonal projector. -/
theorem coarseProjector_sub_groundProjector {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (es : List ι)
    (hcomm : ∀ i ∈ es, ∀ j ∈ es, Commute (ham.proj i) (ham.proj j)) :
    let PiOp := prodListOp (es.map (fun i ↦ 1 - ham.proj i))
    IsOrthProj PiOp ∧
      (1 - ham.groundProjector) * PiOp * (1 - ham.groundProjector) =
        PiOp - ham.groundProjector ∧
      IsOrthProj (PiOp - ham.groundProjector) := by
  intro PiOp
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  have hPi_orth : IsOrthProj PiOp := by
    change IsOrthProj (prodListOp (es.map (fun i ↦ 1 - ham.proj i)))
    induction es with
    | nil => exact isOrthProj_one
    | cons a as ih =>
      rw [List.map_cons, prodListOp_cons]
      exact (ham.isOrthProj_proj a).one_sub.mul_of_commute
        (ih fun i hi j hj ↦ hcomm i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))
        (commute_one_sub_prodListOp_map ham fun j hj ↦
          hcomm a List.mem_cons_self j (List.mem_cons_of_mem a hj))
  have hcomm_Q0 : Commute (1 - ham.groundProjector) PiOp :=
    commute_one_sub_groundProjector_prodListOp ham es
  have hmul_1Q0 : (1 - ham.groundProjector) * PiOp * (1 - ham.groundProjector) =
      (1 - ham.groundProjector) * PiOp := by
    rw [mul_assoc, ← hcomm_Q0.eq, ← mul_assoc, hQ0.one_sub.2]
  have hsub_eq : (1 - ham.groundProjector) * PiOp = PiOp - ham.groundProjector := by
    have hQ0_Pi : ham.groundProjector * PiOp = ham.groundProjector := by
      calc
        ham.groundProjector * PiOp = star ham.groundProjector * star PiOp := by
          rw [hQ0.1.star_eq, hPi_orth.1.star_eq]
        _ = star (PiOp * ham.groundProjector) := (star_mul _ _).symm
        _ = ham.groundProjector := by
          rw [prodListOp_one_sub_mul_groundProjector ham es, hQ0.1.star_eq]
    rw [sub_mul, one_mul, hQ0_Pi]
  exact ⟨hPi_orth, hmul_1Q0.trans hsub_eq, hsub_eq ▸ hQ0.one_sub.mul_of_commute hPi_orth hcomm_Q0⟩

/-- Coarse-grained matching-product detectability bound over any duplicate-free block cover
`es : Fin m → List ι` of `ι`: the product of `(1 - Q_0) Pi_l (1 - Q_0)` equals
`\bar{Q}_{e(0)} ⋯ \bar{Q}_{e(q-1)}` for the flattened enumeration `e`, hence satisfies the
order-independent `s² g²` and `g²` bounds for `ham`. -/
theorem norm_sq_prod_coarseComplementProj_list_le {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (hne : ham.groundProjector ≠ 1)
    {m : ℕ} (es : Fin m → List ι)
    (hnd : ((List.ofFn es).flatten).Nodup)
    (hcov : ∀ i : ι, i ∈ (List.ofFn es).flatten) :
    let PiBar : Fin m → (H →L[ℂ] H) := fun l ↦
      (1 - ham.groundProjector) *
        prodListOp ((es l).map (fun i ↦ 1 - ham.proj i)) *
        (1 - ham.groundProjector)
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    ‖prodListOp (List.ofFn PiBar)‖ ^ 2 ≤ (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ≤ g ^ 2 / (γ + g ^ 2) := by
  intro PiBar γ s g
  let L := (List.ofFn es).flatten
  have hι_ne : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    refine hne (ContinuousLinearMap.ext fun x ↦ ?_)
    have hx : x ∈ ham.groundSpace :=
      (Submodule.mem_iInf _).mpr fun i ↦ hempty.elim i
    exact ham.groundSpace.eq_starProjection_of_mem_of_inner_eq_zero hx fun _ _ ↦ by simp
  obtain ⟨i₀⟩ := hι_ne
  have hL_ne : L ≠ [] := List.ne_nil_of_mem (hcov i₀)
  have hm_ne : m ≠ 0 := by rintro rfl; simp [L] at hL_ne
  have hBs_ne : (List.ofFn (fun l : Fin m ↦
      prodListOp ((es l).map (fun i ↦ 1 - ham.proj i)))) ≠ [] := fun hnil ↦ by
    have hlen := congrArg List.length hnil; simp [hm_ne] at hlen
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  have hmap_bar : List.ofFn PiBar =
      (List.ofFn (fun l : Fin m ↦ prodListOp ((es l).map (fun i ↦ 1 - ham.proj i)))).map
        (fun B ↦ (1 - ham.groundProjector) * B * (1 - ham.groundProjector)) := by
    rw [List.map_ofFn]; rfl
  have hcomm_Bs : ∀ B ∈ List.ofFn (fun l : Fin m ↦
      prodListOp ((es l).map (fun i ↦ 1 - ham.proj i))),
      Commute (1 - ham.groundProjector) B := by
    intro B hB; obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hB
    exact commute_one_sub_groundProjector_prodListOp ham (es l)
  have hprod_eq : prodListOp (List.ofFn PiBar) =
      prodListOp (L.map (reducedComplementProj ham)) := by
    rw [hmap_bar, prodListOp_sandwiched_eq hQ0.one_sub.2 hBs_ne hcomm_Bs,
      prodListOp_ofFn_flatten_map, ← prodListOp_reducedComplementProj_eq ham hL_ne]
  let e : Fin L.length ≃ ι := equivOfNodupCover hnd hcov
  let ham' := ham.reindex e
  have hne' : ham'.groundProjector ≠ 1 := by simpa [ham'] using hne
  have hred_eq : List.ofFn (reducedComplementProj ham') = L.map (reducedComplementProj ham) := by
    have hcongr : reducedComplementProj ham' =
        fun j : Fin L.length ↦ reducedComplementProj ham L[j.val] := by
      ext j x
      rw [reducedComplementProj_apply, reducedComplementProj_apply,
        FrustrationFreeHam.reindex_groundProjector]
      rfl
    rw [hcongr, list_ofFn_getElem_map]
  have hdl := norm_sq_prod_reducedComplementProj_le ham' hne'
  have hs_eq : maxNonUnitSingular ham'.proj = s := by
    rw [← maxPairwiseNonUnitSingular_eq_maxNonUnitSingular ham'.isOrthProj_proj]
    exact maxPairwiseNonUnitSingular_comp_equiv ham.proj e
  have hg_eq : (nonCommuteDegree ham'.proj : ℝ) = g := by
    rw [nonCommuteDegree_eq_nonCommuteIndex ham', FrustrationFreeHam.reindex_nonCommuteIndex]
  have hγ_eq : ham'.spectralGap = γ := FrustrationFreeHam.reindex_spectralGap ham e
  rw [hprod_eq, ← hred_eq]
  rcases hdl with ⟨h1, h2, h3, h4⟩
  have h13 : ‖prodListOp (List.ofFn (reducedComplementProj ham'))‖ ^ 2 ≤
      (maxNonUnitSingular ham'.proj ^ 2 * (nonCommuteDegree ham'.proj : ℝ) ^ 2) /
        (ham'.spectralGap +
          maxNonUnitSingular ham'.proj ^ 2 * (nonCommuteDegree ham'.proj : ℝ) ^ 2) :=
    (h1.trans h2).trans h3
  have h4' :
      (maxNonUnitSingular ham'.proj ^ 2 * (nonCommuteDegree ham'.proj : ℝ) ^ 2) /
        (ham'.spectralGap +
          maxNonUnitSingular ham'.proj ^ 2 * (nonCommuteDegree ham'.proj : ℝ) ^ 2) ≤
      (nonCommuteDegree ham'.proj : ℝ) ^ 2 /
        (ham'.spectralGap + (nonCommuteDegree ham'.proj : ℝ) ^ 2) := h4
  rw [hs_eq, hg_eq, hγ_eq] at h13 h4'
  exact ⟨h13, h4'⟩

/-- Coarse-grained matching-product detectability bound for any pairwise-disjoint `Finset` cover
`M : Fin m → Finset ι` of `ι`. -/
theorem norm_sq_prod_coarseComplementProj_le {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (hne : ham.groundProjector ≠ 1)
    {m : ℕ} {M : Fin m → Finset ι}
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂))
    (hcov : ∀ i : ι, ∃ l : Fin m, i ∈ M l)
    {PiOp : Fin m → (H →L[ℂ] H)}
    (hPi : ∀ l : Fin m, ∃ es : List ι, es.Nodup ∧ (∀ i, i ∈ es ↔ i ∈ M l) ∧
      PiOp l = prodListOp (es.map (fun i ↦ 1 - ham.proj i))) :
    let PiBar : Fin m → (H →L[ℂ] H) := fun l ↦
      (1 - ham.groundProjector) * PiOp l * (1 - ham.groundProjector)
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    ‖prodListOp (List.ofFn PiBar)‖ ^ 2 ≤ (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ∧
      (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) ≤ g ^ 2 / (γ + g ^ 2) := by
  intro PiBar γ s g
  let es : Fin m → List ι := fun l ↦ Classical.choose (hPi l)
  have hes_nd : ∀ l, (es l).Nodup := fun l ↦ (Classical.choose_spec (hPi l)).1
  have hes_mem : ∀ l i, i ∈ es l ↔ i ∈ M l := fun l i ↦ (Classical.choose_spec (hPi l)).2.1 i
  have hes_eq : ∀ l, PiOp l = prodListOp ((es l).map (fun i ↦ 1 - ham.proj i)) :=
    fun l ↦ (Classical.choose_spec (hPi l)).2.2
  have hflat_nd : ((List.ofFn es).flatten).Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun xs hxs ↦ ?_, List.pairwise_ofFn.mpr fun l₁ l₂ hlt ↦ List.disjoint_left.mpr
      fun i hi₁ hi₂ ↦ Finset.disjoint_left.mp (hdisj hlt.ne) ((hes_mem l₁ i).mp hi₁)
        ((hes_mem l₂ i).mp hi₂)⟩
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hxs
    exact hes_nd l
  have hflat_cov : ∀ i : ι, i ∈ (List.ofFn es).flatten := fun i ↦ by
    obtain ⟨l, hl⟩ := hcov i
    exact List.mem_flatten.mpr ⟨es l, List.mem_ofFn.mpr ⟨l, rfl⟩, (hes_mem l i).mpr hl⟩
  have hbar_eq : PiBar = fun l ↦
      (1 - ham.groundProjector) * prodListOp ((es l).map (fun i ↦ 1 - ham.proj i)) *
        (1 - ham.groundProjector) :=
    funext fun l ↦ by dsimp only [PiBar]; rw [hes_eq l]
  rw [hbar_eq]
  exact norm_sq_prod_coarseComplementProj_list_le ham hne es hflat_nd hflat_cov

end FrustrationFreeDetectability

end FrustrationFreeComplete

end Papers.arxiv_2206_15292
