module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v1),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2207_02664.SignedHypergraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Courant–Fischer Min–Max Principle and Normalized Laplacian Specialization

This module formalizes the full Courant–Fischer min–max and max–min variational characterizations
for self-adjoint linear operators on finite-dimensional real inner product spaces together with
their specialization to the normalized Laplacian `SignedHypergraph.normLaplacian` on finite simple
signed hypergraphs under standard Lean axioms.

## Main declarations

- `innerRayleighQuotient`: the Rayleigh quotient `⟪A g, g⟫_ℝ / ⟪g, g⟫_ℝ` on a real inner product
  space `E`.
- `eigenvalues_eq_sInf_sSup_innerRayleighQuotient`,
  `eigenvalues_eq_sSup_sInf_innerRayleighQuotient`: subspace min–max and max–min formulas for the
  sorted eigenvalues `hA.eigenvalues hn k` of a symmetric linear operator `A : E →ₗ[ℝ] E`.
- `finrank_span_eigenvectorBasis_ge`, `sSup_innerRayleighQuotient_span_eigenvectorBasis_ge`,
  `apply_eq_smul_of_mem_span_eigenvectorBasis_ge`, `finrank_span_eigenvectorBasis_le`,
  `sInf_innerRayleighQuotient_span_eigenvectorBasis_le`,
  `apply_eq_smul_of_mem_span_eigenvectorBasis_le`: realizing eigenbasis subspaces and eigenvector
  equality characterizations.
- `eigenvalues_eq_sInf_innerRayleighQuotient_orthog_gt`,
  `eigenvalues_eq_sSup_innerRayleighQuotient_orthog_lt`: orthogonal-complement variational
  formulas and `innerRayleighQuotient_le_eigenvalues_zero`,
  `eigenvalues_last_le_innerRayleighQuotient`, `eigenvalues_zero_eq_sSup_innerRayleighQuotient`,
  `eigenvalues_last_eq_sInf_innerRayleighQuotient` for global Rayleigh extrema.
- `SignedHypergraph.rayleighQuotient`, `SignedHypergraph.rayleighQuotient_eq_symmNormLaplacian`,
  `SignedHypergraph.eigenvalues_eq_minMaxFunctional`,
  `SignedHypergraph.eigenvalues_eq_maxMinFunctional`,
  `SignedHypergraph.eigenvalues_zero_le_rayleighQuotient`,
  `SignedHypergraph.rayleighQuotient_le_eigenvalues_last`: degree-weighted Rayleigh quotient and
  Courant–Fischer variational characterizations for `SignedHypergraph.normLaplacian`.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v1`):
  - Theorem 2.9 (`\label{2.9}`, lines 167–181): `innerRayleighQuotient`,
    `eigenvalues_eq_sInf_sSup_innerRayleighQuotient`,
    `eigenvalues_eq_sSup_sInf_innerRayleighQuotient`,
    `finrank_span_eigenvectorBasis_ge`, `sSup_innerRayleighQuotient_span_eigenvectorBasis_ge`,
    `apply_eq_smul_of_mem_span_eigenvectorBasis_ge`, `finrank_span_eigenvectorBasis_le`,
    `sInf_innerRayleighQuotient_span_eigenvectorBasis_le`,
    `apply_eq_smul_of_mem_span_eigenvectorBasis_le`,
    `eigenvalues_eq_sInf_innerRayleighQuotient_orthog_gt`,
    `eigenvalues_eq_sSup_innerRayleighQuotient_orthog_lt`,
    `innerRayleighQuotient_le_eigenvalues_zero`, `eigenvalues_last_le_innerRayleighQuotient`,
    `eigenvalues_zero_eq_sSup_innerRayleighQuotient`,
    `eigenvalues_last_eq_sInf_innerRayleighQuotient`,
    `SignedHypergraph.rayleighQuotient`,
    `SignedHypergraph.eigenvalues_eq_minMaxFunctional`,
    `SignedHypergraph.eigenvalues_eq_maxMinFunctional`,
    `SignedHypergraph.eigenvalues_zero_le_rayleighQuotient`,
    `SignedHypergraph.rayleighQuotient_le_eigenvalues_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset InnerProductSpace Matrix

/-! ### 1. General Inner-Product-Space Courant–Fischer Min–Max Principle -/

section RayleighBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Rayleigh quotient `⟪A g, g⟫_ℝ / ⟪g, g⟫_ℝ` of a linear operator `A : E →ₗ[ℝ] E` at a
vector `g : E` in a real inner product space. -/
noncomputable def innerRayleighQuotient (A : E →ₗ[ℝ] E) (g : E) : ℝ :=
  ⟪A g, g⟫_ℝ / ⟪g, g⟫_ℝ

/-- Unapplied definitional unfolding of `innerRayleighQuotient`. -/
theorem innerRayleighQuotient_def (A : E →ₗ[ℝ] E) :
    innerRayleighQuotient A = fun g ↦ ⟪A g, g⟫_ℝ / ⟪g, g⟫_ℝ := by rfl

/-- Applied definitional unfolding of `innerRayleighQuotient`. -/
@[simp, grind =]
theorem innerRayleighQuotient_apply (A : E →ₗ[ℝ] E) (g : E) :
    innerRayleighQuotient A g = ⟪A g, g⟫_ℝ / ⟪g, g⟫_ℝ := by rfl

/-- At `0`, the Rayleigh quotient evaluates to `0`. -/
theorem innerRayleighQuotient_zero (A : E →ₗ[ℝ] E) :
    innerRayleighQuotient A 0 = 0 := by
  simp

/-- Scale invariance of `innerRayleighQuotient` under nonzero real scalars. -/
theorem innerRayleighQuotient_smul (A : E →ₗ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (g : E) :
    innerRayleighQuotient A (c • g) = innerRayleighQuotient A g := by
  simp only [innerRayleighQuotient_apply, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  calc
    c * (c * ⟪A g, g⟫_ℝ) / (c * (c * ⟪g, g⟫_ℝ))
        = (c * c) * ⟪A g, g⟫_ℝ / ((c * c) * ⟪g, g⟫_ℝ) := by ring
    _ = ⟪A g, g⟫_ℝ / ⟪g, g⟫_ℝ := mul_div_mul_left _ _ hc2

/-- On a unit vector `‖g‖ = 1`, `innerRayleighQuotient A g` equals `⟪A g, g⟫_ℝ`. -/
theorem innerRayleighQuotient_eq_inner_of_norm_eq_one (A : E →ₗ[ℝ] E) {g : E} (hg : ‖g‖ = 1) :
    innerRayleighQuotient A g = ⟪A g, g⟫_ℝ := by
  rw [innerRayleighQuotient_apply, real_inner_self_eq_norm_sq, hg, one_pow, div_one]

/-- On any nonzero eigenvector `A g = μ • g`, the Rayleigh quotient equals `μ`. -/
theorem innerRayleighQuotient_of_eigenvector {A : E →ₗ[ℝ] E} {g : E} {μ : ℝ}
    (hg : g ≠ 0) (heig : A g = μ • g) :
    innerRayleighQuotient A g = μ := by
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  rw [innerRayleighQuotient_apply, heig, real_inner_smul_left, mul_div_assoc,
    div_self hpos.ne', mul_one]

end RayleighBasic

section InnerProductCourantFischer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

private lemma span_ge_eq_spanIndices (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (k : Fin n) :
    Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j}) =
      (hA.eigenvectorBasis hn).spanIndices (Finset.Ici k : Set (Fin n)) := by
  rw [← OrthonormalBasis.spanIndices_eq_span]
  congr 1
  ext j
  simp

private lemma span_le_eq_spanIndices (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (k : Fin n) :
    Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k}) =
      (hA.eigenvectorBasis hn).spanIndices (Finset.Iic k : Set (Fin n)) := by
  rw [← OrthonormalBasis.spanIndices_eq_span]
  congr 1
  ext j
  simp

/-- At the `k`-th orthonormal basis eigenvector `hA.eigenvectorBasis hn k`, the Rayleigh quotient
equals `hA.eigenvalues hn k`. -/
theorem innerRayleighQuotient_eigenvectorBasis (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (k : Fin n) :
    innerRayleighQuotient A (hA.eigenvectorBasis hn k) = hA.eigenvalues hn k := by
  refine innerRayleighQuotient_of_eigenvector ?_ (hA.apply_eigenvectorBasis hn k)
  exact (hA.eigenvectorBasis hn).orthonormal.ne_zero k

/-- Global Rayleigh upper bound: for every nonzero `g : E`, `innerRayleighQuotient A g` is at most
the largest eigenvalue `hA.eigenvalues hn ⟨0, hn0⟩`. -/
theorem innerRayleighQuotient_le_eigenvalues_zero (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hn0 : 0 < n) {g : E} (hg : g ≠ 0) :
    innerRayleighQuotient A g ≤ hA.eigenvalues hn ⟨0, hn0⟩ := by
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  rw [innerRayleighQuotient_apply, div_le_iff₀ hpos, real_inner_self_eq_norm_sq]
  have hsum := hA.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn g
  simp only [RCLike.re_to_real] at hsum
  have hparseval : ‖g‖ ^ 2 = ∑ i : Fin n, ‖(hA.eigenvectorBasis hn).repr g i‖ ^ 2 := by
    simp_rw [(hA.eigenvectorBasis hn).repr_apply_apply]
    exact ((hA.eigenvectorBasis hn).sum_sq_norm_inner_right g).symm
  rw [hsum, hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (⟨0, hn0⟩ : Fin n) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1)
  exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hle) (sq_nonneg _)

/-- Global Rayleigh lower bound: for every nonzero `g : E`, `innerRayleighQuotient A g` is at
least the smallest eigenvalue `hA.eigenvalues hn ⟨n - 1, _⟩`. -/
theorem eigenvalues_last_le_innerRayleighQuotient (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hn0 : 0 < n) {g : E} (hg : g ≠ 0) :
    hA.eigenvalues hn ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ ≤ innerRayleighQuotient A g := by
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  rw [innerRayleighQuotient_apply, le_div_iff₀ hpos, real_inner_self_eq_norm_sq]
  have hsum := hA.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn g
  simp only [RCLike.re_to_real] at hsum
  have hparseval : ‖g‖ ^ 2 = ∑ i : Fin n, ‖(hA.eigenvectorBasis hn).repr g i‖ ^ 2 := by
    simp_rw [(hA.eigenvectorBasis hn).repr_apply_apply]
    exact ((hA.eigenvectorBasis hn).sum_sq_norm_inner_right g).symm
  rw [hsum, hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : i ≤ (⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ : Fin n) := by
    change i.1 ≤ n - 1
    have := i.2
    omega
  exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hle) (sq_nonneg _)

private lemma bddAbove_innerRayleighQuotient_subspace (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (W : Submodule ℝ E) :
    BddAbove {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, -, hg, rfl⟩
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact False.elim (hg (hsub.elim g 0))
  · refine ⟨hA.eigenvalues hn ⟨0, hn0⟩, ?_⟩
    rintro _ ⟨g, -, hg, rfl⟩
    exact innerRayleighQuotient_le_eigenvalues_zero hn hA hn0 hg

private lemma bddBelow_innerRayleighQuotient_subspace (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (W : Submodule ℝ E) :
    BddBelow {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, -, hg, rfl⟩
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact False.elim (hg (hsub.elim g 0))
  · refine ⟨hA.eigenvalues hn ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩, ?_⟩
    rintro _ ⟨g, -, hg, rfl⟩
    exact eigenvalues_last_le_innerRayleighQuotient hn hA hn0 hg

/-- The largest eigenvalue `hA.eigenvalues hn ⟨0, hn0⟩` is the global supremum of the Rayleigh
quotient over all nonzero vectors in `E`. -/
theorem eigenvalues_zero_eq_sSup_innerRayleighQuotient (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hn0 : 0 < n) :
    hA.eigenvalues hn ⟨0, hn0⟩ =
      sSup {q : ℝ | ∃ g : E, g ≠ 0 ∧ innerRayleighQuotient A g = q} := by
  let k₀ : Fin n := ⟨0, hn0⟩
  let g₀ : E := hA.eigenvectorBasis hn k₀
  have hg₀ : g₀ ≠ 0 := (hA.eigenvectorBasis hn).orthonormal.ne_zero k₀
  have hmem : hA.eigenvalues hn k₀ ∈ {q : ℝ | ∃ g : E, g ≠ 0 ∧ innerRayleighQuotient A g = q} :=
    ⟨g₀, hg₀, innerRayleighQuotient_eigenvectorBasis hn hA k₀⟩
  have hup : ∀ q ∈ {q : ℝ | ∃ g : E, g ≠ 0 ∧ innerRayleighQuotient A g = q},
      q ≤ hA.eigenvalues hn k₀ := by
    rintro _ ⟨g, hg, rfl⟩
    exact innerRayleighQuotient_le_eigenvalues_zero hn hA hn0 hg
  exact le_antisymm (le_csSup ⟨hA.eigenvalues hn k₀, hup⟩ hmem)
    (csSup_le ⟨hA.eigenvalues hn k₀, hmem⟩ hup)

/-- The smallest eigenvalue `hA.eigenvalues hn ⟨n - 1, _⟩` is the global infimum of the Rayleigh
quotient over all nonzero vectors in `E`. -/
theorem eigenvalues_last_eq_sInf_innerRayleighQuotient (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hn0 : 0 < n) :
    hA.eigenvalues hn ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ =
      sInf {q : ℝ | ∃ g : E, g ≠ 0 ∧ innerRayleighQuotient A g = q} := by
  let k₁ : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  let g₁ : E := hA.eigenvectorBasis hn k₁
  have hg₁ : g₁ ≠ 0 := (hA.eigenvectorBasis hn).orthonormal.ne_zero k₁
  have hmem : hA.eigenvalues hn k₁ ∈ {q : ℝ | ∃ g : E, g ≠ 0 ∧ innerRayleighQuotient A g = q} :=
    ⟨g₁, hg₁, innerRayleighQuotient_eigenvectorBasis hn hA k₁⟩
  have hlow : ∀ q ∈ {q : ℝ | ∃ g : E, g ≠ 0 ∧ innerRayleighQuotient A g = q},
      hA.eigenvalues hn k₁ ≤ q := by
    rintro _ ⟨g, hg, rfl⟩
    exact eigenvalues_last_le_innerRayleighQuotient hn hA hn0 hg
  exact le_antisymm (le_csInf ⟨hA.eigenvalues hn k₁, hmem⟩ hlow)
    (csInf_le ⟨hA.eigenvalues hn k₁, hlow⟩ hmem)

/-- The trailing eigenbasis span `span {b_j | k ≤ j}` has dimension `n - k.1`. -/
theorem finrank_span_eigenvectorBasis_ge (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (k : Fin n) :
    Module.finrank ℝ (Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j})) =
      n - k.1 := by
  rw [span_ge_eq_spanIndices hn hA k, (hA.eigenvectorBasis hn).finrank_spanIndices, Fin.card_Ici]

/-- On `span {b_j | k ≤ j} \ {0}`, the Rayleigh quotient is bounded above by
`hA.eigenvalues hn k`. -/
theorem innerRayleighQuotient_le_of_mem_span_eigenvectorBasis_ge (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) {g : E}
    (hgW : g ∈ Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j})) (hg : g ≠ 0) :
    innerRayleighQuotient A g ≤ hA.eigenvalues hn k := by
  rw [span_ge_eq_spanIndices hn hA k] at hgW
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  rw [innerRayleighQuotient_apply, div_le_iff₀ hpos, real_inner_self_eq_norm_sq]
  have hle := hA.re_inner_apply_self_le_of_mem_spanIndices hn
    (c := hA.eigenvalues hn k)
    (fun j hj ↦ hA.eigenvalues_antitone hn (Finset.mem_Ici.mp hj)) hgW
  simpa only [RCLike.re_to_real] using hle

/-- The maximum (supremum) of `innerRayleighQuotient A` over nonzero vectors in
`span {b_j | k ≤ j}` equals `hA.eigenvalues hn k` and is attained at
`hA.eigenvectorBasis hn k`. -/
theorem sSup_innerRayleighQuotient_span_eigenvectorBasis_ge (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) :
    sSup {q : ℝ | ∃ g ∈ Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j}),
      g ≠ 0 ∧ innerRayleighQuotient A g = q} = hA.eigenvalues hn k := by
  set W := Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j})
  let b := hA.eigenvectorBasis hn
  have hbW : b k ∈ W := Submodule.subset_span ⟨k, Set.mem_ofPred.mpr le_rfl, rfl⟩
  have hb0 : b k ≠ 0 := b.orthonormal.ne_zero k
  have hmem : hA.eigenvalues hn k ∈ {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} :=
    ⟨b k, hbW, hb0, innerRayleighQuotient_eigenvectorBasis hn hA k⟩
  have hup : ∀ q ∈ {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q},
      q ≤ hA.eigenvalues hn k := by
    rintro _ ⟨g, hgW, hg0, rfl⟩
    exact innerRayleighQuotient_le_of_mem_span_eigenvectorBasis_ge hn hA k hgW hg0
  exact le_antisymm (csSup_le ⟨hA.eigenvalues hn k, hmem⟩ hup)
    (le_csSup ⟨hA.eigenvalues hn k, hup⟩ hmem)

/-- Any nonzero vector `g ∈ span {b_j | k ≤ j}` attaining `innerRayleighQuotient A g =
hA.eigenvalues hn k` is an eigenvector of `A` with eigenvalue `hA.eigenvalues hn k`. -/
theorem apply_eq_smul_of_mem_span_eigenvectorBasis_ge (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) {g : E}
    (hgW : g ∈ Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j})) (hg : g ≠ 0)
    (heq : innerRayleighQuotient A g = hA.eigenvalues hn k) :
    A g = (hA.eigenvalues hn k) • g := by
  set b := hA.eigenvectorBasis hn
  rw [span_ge_eq_spanIndices hn hA k] at hgW
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  have hinner : ⟪A g, g⟫_ℝ = hA.eigenvalues hn k * ‖g‖ ^ 2 := by
    rw [innerRayleighQuotient_apply, div_eq_iff hpos.ne', real_inner_self_eq_norm_sq] at heq
    exact heq
  have hsumA := hA.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn g
  simp only [RCLike.re_to_real] at hsumA
  have hparseval : ‖g‖ ^ 2 = ∑ j : Fin n, ‖b.repr g j‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact (b.sum_sq_norm_inner_right g).symm
  have hdiff :
      ∑ j : Fin n, (hA.eigenvalues hn k - hA.eigenvalues hn j) * ‖b.repr g j‖ ^ 2 = 0 := by
    have : ∑ j : Fin n, (hA.eigenvalues hn k - hA.eigenvalues hn j) * ‖b.repr g j‖ ^ 2 =
        hA.eigenvalues hn k * ‖g‖ ^ 2 - ⟪A g, g⟫_ℝ := by
      rw [hsumA, hparseval, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (hA.eigenvalues hn k - hA.eigenvalues hn j) * ‖b.repr g j‖ ^ 2 := by
    intro j _
    by_cases hkj : k ≤ j
    · exact mul_nonneg (sub_nonneg.mpr (hA.eigenvalues_antitone hn hkj)) (sq_nonneg _)
    · have hj0 : b.repr g j = 0 :=
        b.repr_eq_zero_of_mem_spanIndices hgW (by simp [hkj])
      simp [hj0]
  have hcoeff : ∀ j : Fin n,
      b.repr g j * hA.eigenvalues hn j = b.repr g j * hA.eigenvalues hn k := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with hsub | hsq
    · rw [sub_eq_zero.mp hsub]
    · have hj0 : b.repr g j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      simp [hj0]
  conv_lhs => rw [← b.sum_repr g]
  conv_rhs => rw [← b.sum_repr g]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hA.apply_eigenvectorBasis hn j, smul_smul, smul_smul,
    mul_comm (hA.eigenvalues hn k)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hcoeff j]

/-- The leading eigenbasis span `span {b_j | j ≤ k}` has dimension `k.1 + 1`. -/
theorem finrank_span_eigenvectorBasis_le (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (k : Fin n) :
    Module.finrank ℝ (Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k})) =
      k.1 + 1 := by
  rw [span_le_eq_spanIndices hn hA k, (hA.eigenvectorBasis hn).finrank_spanIndices, Fin.card_Iic]

/-- On `span {b_j | j ≤ k} \ {0}`, the Rayleigh quotient is bounded below by
`hA.eigenvalues hn k`. -/
theorem le_innerRayleighQuotient_of_mem_span_eigenvectorBasis_le (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) {g : E}
    (hgW : g ∈ Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k})) (hg : g ≠ 0) :
    hA.eigenvalues hn k ≤ innerRayleighQuotient A g := by
  rw [span_le_eq_spanIndices hn hA k] at hgW
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  rw [innerRayleighQuotient_apply, le_div_iff₀ hpos, real_inner_self_eq_norm_sq]
  have hle := hA.le_re_inner_apply_self_of_mem_spanIndices hn
    (c := hA.eigenvalues hn k)
    (fun j hj ↦ hA.eigenvalues_antitone hn (Finset.mem_Iic.mp hj)) hgW
  simpa only [RCLike.re_to_real] using hle

/-- The minimum (infimum) of `innerRayleighQuotient A` over nonzero vectors in
`span {b_j | j ≤ k}` equals `hA.eigenvalues hn k` and is attained at
`hA.eigenvectorBasis hn k`. -/
theorem sInf_innerRayleighQuotient_span_eigenvectorBasis_le (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) :
    sInf {q : ℝ | ∃ g ∈ Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k}),
      g ≠ 0 ∧ innerRayleighQuotient A g = q} = hA.eigenvalues hn k := by
  set W := Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k})
  let b := hA.eigenvectorBasis hn
  have hbW : b k ∈ W := Submodule.subset_span ⟨k, Set.mem_ofPred.mpr le_rfl, rfl⟩
  have hb0 : b k ≠ 0 := b.orthonormal.ne_zero k
  have hmem : hA.eigenvalues hn k ∈ {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} :=
    ⟨b k, hbW, hb0, innerRayleighQuotient_eigenvectorBasis hn hA k⟩
  have hlow : ∀ q ∈ {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q},
      hA.eigenvalues hn k ≤ q := by
    rintro _ ⟨g, hgW, hg0, rfl⟩
    exact le_innerRayleighQuotient_of_mem_span_eigenvectorBasis_le hn hA k hgW hg0
  exact le_antisymm (csInf_le ⟨hA.eigenvalues hn k, hlow⟩ hmem)
    (le_csInf ⟨hA.eigenvalues hn k, hmem⟩ hlow)

/-- Any nonzero vector `g ∈ span {b_j | j ≤ k}` attaining `innerRayleighQuotient A g =
hA.eigenvalues hn k` is an eigenvector of `A` with eigenvalue `hA.eigenvalues hn k`. -/
theorem apply_eq_smul_of_mem_span_eigenvectorBasis_le (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) {g : E}
    (hgW : g ∈ Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k})) (hg : g ≠ 0)
    (heq : innerRayleighQuotient A g = hA.eigenvalues hn k) :
    A g = (hA.eigenvalues hn k) • g := by
  set b := hA.eigenvectorBasis hn
  rw [span_le_eq_spanIndices hn hA k] at hgW
  have hpos : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hg
  have hinner : ⟪A g, g⟫_ℝ = hA.eigenvalues hn k * ‖g‖ ^ 2 := by
    rw [innerRayleighQuotient_apply, div_eq_iff hpos.ne', real_inner_self_eq_norm_sq] at heq
    exact heq
  have hsumA := hA.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn g
  simp only [RCLike.re_to_real] at hsumA
  have hparseval : ‖g‖ ^ 2 = ∑ j : Fin n, ‖b.repr g j‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact (b.sum_sq_norm_inner_right g).symm
  have hdiff :
      ∑ j : Fin n, (hA.eigenvalues hn j - hA.eigenvalues hn k) * ‖b.repr g j‖ ^ 2 = 0 := by
    have : ∑ j : Fin n, (hA.eigenvalues hn j - hA.eigenvalues hn k) * ‖b.repr g j‖ ^ 2 =
        ⟪A g, g⟫_ℝ - hA.eigenvalues hn k * ‖g‖ ^ 2 := by
      rw [hsumA, hparseval, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (hA.eigenvalues hn j - hA.eigenvalues hn k) * ‖b.repr g j‖ ^ 2 := by
    intro j _
    by_cases hjk : j ≤ k
    · exact mul_nonneg (sub_nonneg.mpr (hA.eigenvalues_antitone hn hjk)) (sq_nonneg _)
    · have hj0 : b.repr g j = 0 :=
        b.repr_eq_zero_of_mem_spanIndices hgW (by simp [hjk])
      simp [hj0]
  have hcoeff : ∀ j : Fin n,
      b.repr g j * hA.eigenvalues hn j = b.repr g j * hA.eigenvalues hn k := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with hsub | hsq
    · rw [sub_eq_zero.mp hsub]
    · have hj0 : b.repr g j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      simp [hj0]
  conv_lhs => rw [← b.sum_repr g]
  conv_rhs => rw [← b.sum_repr g]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hA.apply_eigenvectorBasis hn j, smul_smul, smul_smul,
    mul_comm (hA.eigenvalues hn k)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hcoeff j]

/-- Orthogonal-complement minimum characterization: `hA.eigenvalues hn k` is the infimum of
`innerRayleighQuotient A g` over nonzero vectors `g` orthogonal to `b_j` for all `j > k`. -/
theorem eigenvalues_eq_sInf_innerRayleighQuotient_orthog_gt (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) :
    hA.eigenvalues hn k =
      sInf {q : ℝ | ∃ g : E, g ≠ 0 ∧
        (∀ j : Fin n, k < j → ⟪g, hA.eigenvectorBasis hn j⟫_ℝ = 0) ∧
        innerRayleighQuotient A g = q} := by
  rw [← sInf_innerRayleighQuotient_span_eigenvectorBasis_le hn hA k]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hgW, hg0, rfl⟩
    rw [span_le_eq_spanIndices hn hA k, (hA.eigenvectorBasis hn).mem_spanIndices_iff] at hgW
    refine ⟨g, hg0, fun j hkj ↦ ?_, rfl⟩
    have hj := hgW j (by simp [not_le_of_gt hkj])
    rw [(hA.eigenvectorBasis hn).repr_apply_apply, real_inner_comm] at hj
    exact hj
  · rintro ⟨g, hg0, horth, rfl⟩
    refine ⟨g, ?_, hg0, rfl⟩
    rw [span_le_eq_spanIndices hn hA k, (hA.eigenvectorBasis hn).mem_spanIndices_iff]
    intro j hj
    have hkj : k < j := lt_of_not_ge (by simpa using hj)
    rw [(hA.eigenvectorBasis hn).repr_apply_apply, real_inner_comm]
    exact horth j hkj

/-- Orthogonal-complement maximum characterization: `hA.eigenvalues hn k` is the supremum of
`innerRayleighQuotient A g` over nonzero vectors `g` orthogonal to `b_l` for all `l < k`. -/
theorem eigenvalues_eq_sSup_innerRayleighQuotient_orthog_lt (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) :
    hA.eigenvalues hn k =
      sSup {q : ℝ | ∃ g : E, g ≠ 0 ∧
        (∀ l : Fin n, l < k → ⟪g, hA.eigenvectorBasis hn l⟫_ℝ = 0) ∧
        innerRayleighQuotient A g = q} := by
  rw [← sSup_innerRayleighQuotient_span_eigenvectorBasis_ge hn hA k]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hgW, hg0, rfl⟩
    rw [span_ge_eq_spanIndices hn hA k, (hA.eigenvectorBasis hn).mem_spanIndices_iff] at hgW
    refine ⟨g, hg0, fun l hlk ↦ ?_, rfl⟩
    have hl := hgW l (by simp [not_le_of_gt hlk])
    rw [(hA.eigenvectorBasis hn).repr_apply_apply, real_inner_comm] at hl
    exact hl
  · rintro ⟨g, hg0, horth, rfl⟩
    refine ⟨g, ?_, hg0, rfl⟩
    rw [span_ge_eq_spanIndices hn hA k, (hA.eigenvectorBasis hn).mem_spanIndices_iff]
    intro l hl
    have hlk : l < k := lt_of_not_ge (by simpa using hl)
    rw [(hA.eigenvectorBasis hn).repr_apply_apply, real_inner_comm]
    exact horth l hlk

/-- **Courant–Fischer subspace min–max theorem**: the `k`-th eigenvalue (in decreasing order) of a
symmetric operator `A : E →ₗ[ℝ] E` equals the minimum over `(n - k.1)`-dimensional subspaces `W`
of the maximum of `innerRayleighQuotient A` on `W \ {0}`. -/
theorem eigenvalues_eq_sInf_sSup_innerRayleighQuotient (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) :
    hA.eigenvalues hn k =
      sInf {r : ℝ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = n - k.1 ∧
        sSup {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} = r} := by
  set Wmin := Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j})
  set Wmax := Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k})
  have hmem : hA.eigenvalues hn k ∈
      {r : ℝ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = n - k.1 ∧
        sSup {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} = r} :=
    ⟨Wmin, finrank_span_eigenvectorBasis_ge hn hA k,
      sSup_innerRayleighQuotient_span_eigenvectorBasis_ge hn hA k⟩
  have hlow : ∀ r ∈ {r : ℝ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = n - k.1 ∧
      sSup {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} = r},
      hA.eigenvalues hn k ≤ r := by
    rintro _ ⟨W, hWdim, rfl⟩
    have hlt : Module.finrank ℝ E < Module.finrank ℝ W + Module.finrank ℝ Wmax := by
      rw [hn, hWdim, finrank_span_eigenvectorBasis_le hn hA k]
      have := k.2
      omega
    obtain ⟨z, hz, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.inf_ne_bot_of_finrank_lt hlt)
    obtain ⟨hzW, hzWmax⟩ := Submodule.mem_inf.mp hz
    exact (le_innerRayleighQuotient_of_mem_span_eigenvectorBasis_le hn hA k hzWmax hz0).trans
      (le_csSup (bddAbove_innerRayleighQuotient_subspace hn hA W) ⟨z, hzW, hz0, rfl⟩)
  exact le_antisymm (le_csInf ⟨hA.eigenvalues hn k, hmem⟩ hlow)
    (csInf_le ⟨hA.eigenvalues hn k, hlow⟩ hmem)

/-- **Courant–Fischer subspace max–min theorem**: the `k`-th eigenvalue (in decreasing order) of a
symmetric operator `A : E →ₗ[ℝ] E` equals the maximum over `(k.1 + 1)`-dimensional subspaces `W`
of the minimum of `innerRayleighQuotient A` on `W \ {0}`. -/
theorem eigenvalues_eq_sSup_sInf_innerRayleighQuotient (hn : Module.finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (k : Fin n) :
    hA.eigenvalues hn k =
      sSup {r : ℝ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k.1 + 1 ∧
        sInf {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} = r} := by
  set Wmin := Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | k ≤ j})
  set Wmax := Submodule.span ℝ ((hA.eigenvectorBasis hn) '' {j : Fin n | j ≤ k})
  have hmem : hA.eigenvalues hn k ∈
      {r : ℝ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k.1 + 1 ∧
        sInf {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} = r} :=
    ⟨Wmax, finrank_span_eigenvectorBasis_le hn hA k,
      sInf_innerRayleighQuotient_span_eigenvectorBasis_le hn hA k⟩
  have hup : ∀ r ∈ {r : ℝ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k.1 + 1 ∧
      sInf {q : ℝ | ∃ g ∈ W, g ≠ 0 ∧ innerRayleighQuotient A g = q} = r},
      r ≤ hA.eigenvalues hn k := by
    rintro _ ⟨W, hWdim, rfl⟩
    have hlt : Module.finrank ℝ E < Module.finrank ℝ W + Module.finrank ℝ Wmin := by
      rw [hn, hWdim, finrank_span_eigenvectorBasis_ge hn hA k]
      have := k.2
      omega
    obtain ⟨z, hz, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.inf_ne_bot_of_finrank_lt hlt)
    obtain ⟨hzW, hzWmin⟩ := Submodule.mem_inf.mp hz
    exact (csInf_le (bddBelow_innerRayleighQuotient_subspace hn hA W) ⟨z, hzW, hz0, rfl⟩).trans
      (innerRayleighQuotient_le_of_mem_span_eigenvectorBasis_ge hn hA k hzWmin hz0)
  exact le_antisymm (le_csSup ⟨hA.eigenvalues hn k, hup⟩ hmem)
    (csSup_le ⟨hA.eigenvalues hn k, hmem⟩ hup)

end InnerProductCourantFischer

/-! ### 2. Specialization to `SignedHypergraph.normLaplacian` -/

namespace SignedHypergraph

section ScalingEquiv

variable {V : Type*}

/-- Degree square-root scaling `f ↦ D^{1/2} f` as a linear equivalence `(V → ℝ) ≃ₗ[ℝ] (V → ℝ)`
when every vertex has positive degree. -/
noncomputable def scaleToSymmLinearEquiv (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) where
  toFun := Γ.scaleToSymm
  invFun := Γ.scaleFromSymm
  map_add' f g := by ext v; simp [scaleToSymm_def]; ring
  map_smul' c f := Γ.scaleToSymm_smul c f
  left_inv := Γ.scaleFromSymm_scaleToSymm hdeg
  right_inv := Γ.scaleToSymm_scaleFromSymm hdeg

/-- Applied evaluation of `SignedHypergraph.scaleToSymmLinearEquiv`. -/
@[simp, grind =]
theorem scaleToSymmLinearEquiv_apply (Γ : SignedHypergraph V) (hdeg : ∀ v : V, 0 < Γ.degree v)
    (g : V → ℝ) :
    Γ.scaleToSymmLinearEquiv hdeg g = Γ.scaleToSymm g := by rfl

/-- Applied evaluation of the inverse of `SignedHypergraph.scaleToSymmLinearEquiv`. -/
@[simp, grind =]
theorem scaleToSymmLinearEquiv_symm_apply (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (g : V → ℝ) :
    (Γ.scaleToSymmLinearEquiv hdeg).symm g = Γ.scaleFromSymm g := by rfl

end ScalingEquiv

section HypergraphCourantFischer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree-weighted Rayleigh quotient `⟨g, L g⟩ / ⟨g, g⟩` of the normalized Laplacian
`Γ.normLaplacian` on a signed hypergraph `Γ`. -/
noncomputable def rayleighQuotient (Γ : SignedHypergraph V) (g : V → ℝ) : ℝ :=
  Γ.weightedInner g (Γ.normLaplacian *ᵥ g) / Γ.weightedInner g g

/-- Unapplied definitional unfolding of `SignedHypergraph.rayleighQuotient`. -/
theorem rayleighQuotient_def (Γ : SignedHypergraph V) :
    Γ.rayleighQuotient = fun g ↦ Γ.weightedInner g (Γ.normLaplacian *ᵥ g) / Γ.weightedInner g g :=
  by rfl

/-- Applied definitional unfolding of `SignedHypergraph.rayleighQuotient`. -/
@[simp, grind =]
theorem rayleighQuotient_apply (Γ : SignedHypergraph V) (g : V → ℝ) :
    Γ.rayleighQuotient g = Γ.weightedInner g (Γ.normLaplacian *ᵥ g) / Γ.weightedInner g g := by
  rfl

/-- At `0`, `Γ.rayleighQuotient` evaluates to `0`. -/
theorem rayleighQuotient_zero (Γ : SignedHypergraph V) : Γ.rayleighQuotient 0 = 0 := by
  simp

/-- Scale invariance of `Γ.rayleighQuotient` under nonzero real scalars. -/
theorem rayleighQuotient_smul (Γ : SignedHypergraph V) {c : ℝ} (hc : c ≠ 0) (g : V → ℝ) :
    Γ.rayleighQuotient (c • g) = Γ.rayleighQuotient g := by
  have hmul : Γ.normLaplacian *ᵥ (c • g) = c • (Γ.normLaplacian *ᵥ g) :=
    Matrix.mulVec_smul Γ.normLaplacian c g
  rw [rayleighQuotient_apply, rayleighQuotient_apply, hmul, Γ.weightedInner_smul_left,
    Γ.weightedInner_smul_right, Γ.weightedInner_smul_left, Γ.weightedInner_smul_right]
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  calc
    c * (c * Γ.weightedInner g (Γ.normLaplacian *ᵥ g)) / (c * (c * Γ.weightedInner g g))
        = (c * c) * Γ.weightedInner g (Γ.normLaplacian *ᵥ g) /
            ((c * c) * Γ.weightedInner g g) := by ring
    _ = Γ.weightedInner g (Γ.normLaplacian *ᵥ g) / Γ.weightedInner g g :=
        mul_div_mul_left _ _ hc2

/-- Under positive vertex degrees, the degree-weighted Rayleigh quotient of `Γ.normLaplacian` at
`g` coincides with the standard Euclidean Rayleigh quotient of `Γ.symmNormLaplacian` at
`Γ.scaleToSymm g`. -/
theorem rayleighQuotient_eq_symmNormLaplacian (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (g : V → ℝ) :
    Γ.rayleighQuotient g = Matrix.rayleighQuotient Γ.symmNormLaplacian (Γ.scaleToSymm g) := by
  rw [rayleighQuotient_apply, Matrix.rayleighQuotient_def,
    Γ.symmNormLaplacian_mulVec_scaleToSymm hdeg, Γ.dotProduct_scaleToSymm,
    Γ.dotProduct_scaleToSymm]

/-- On any nonzero eigenfunction `Γ.normLaplacian *ᵥ g = μ • g` under positive vertex degrees,
`Γ.rayleighQuotient g = μ`. -/
theorem rayleighQuotient_of_eigenvector (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {g : V → ℝ} {μ : ℝ} (hg : g ≠ 0)
    (heig : Γ.normLaplacian *ᵥ g = μ • g) :
    Γ.rayleighQuotient g = μ := by
  have hpos : 0 < Γ.weightedInner g g := Γ.weightedInner_self_pos hdeg hg
  rw [rayleighQuotient_apply, heig, Γ.weightedInner_smul_right, mul_div_assoc,
    div_self hpos.ne', mul_one]

/-- **Courant–Fischer min–max characterization for `SignedHypergraph.normLaplacian`**: under
positive vertex degrees, the `k`-th ascending eigenvalue `Γ.eigenvalues k` equals the min–max
functional of `Γ.rayleighQuotient` over `(k.1 + 1)`-dimensional subspaces of `V → ℝ`. -/
theorem eigenvalues_eq_minMaxFunctional (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (k : Fin (Fintype.card V)) :
    Γ.eigenvalues k = Matrix.minMaxFunctional Γ.rayleighQuotient (k.1 + 1) := by
  let e := Γ.scaleToSymmLinearEquiv hdeg
  have hcomp : Matrix.rayleighQuotient Γ.symmNormLaplacian ∘ e = Γ.rayleighQuotient := by
    ext g
    exact (Γ.rayleighQuotient_eq_symmNormLaplacian hdeg g).symm
  have hmap : (⊤ : Submodule ℝ (V → ℝ)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  have htrans :=
    Matrix.minMaxSubspaceFunctional_map_linearEquiv
      (Matrix.rayleighQuotient Γ.symmNormLaplacian) e ⊤ (k.1 + 1)
  rw [hmap, hcomp, Matrix.minMaxSubspaceFunctional_top, Matrix.minMaxSubspaceFunctional_top]
    at htrans
  rw [Γ.eigenvalues_def, Γ.isHermitian_symmNormLaplacian.eigenvaluesInc_eq_minMaxFunctional k,
    htrans]

/-- **Courant–Fischer max–min characterization for `SignedHypergraph.normLaplacian`**: under
positive vertex degrees, the `k`-th ascending eigenvalue `Γ.eigenvalues k` equals the max–min
functional of `Γ.rayleighQuotient` over `(|V| - k.1)`-dimensional subspaces of `V → ℝ`. -/
theorem eigenvalues_eq_maxMinFunctional (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (k : Fin (Fintype.card V)) :
    Γ.eigenvalues k = Matrix.maxMinFunctional Γ.rayleighQuotient (Fintype.card V - k.1) := by
  let e := Γ.scaleToSymmLinearEquiv hdeg
  have hcomp : Matrix.rayleighQuotient Γ.symmNormLaplacian ∘ e = Γ.rayleighQuotient := by
    ext g
    exact (Γ.rayleighQuotient_eq_symmNormLaplacian hdeg g).symm
  have hmap : (⊤ : Submodule ℝ (V → ℝ)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  have htrans :=
    Matrix.maxMinSubspaceFunctional_map_linearEquiv
      (Matrix.rayleighQuotient Γ.symmNormLaplacian) e ⊤ (Fintype.card V - k.1)
  rw [hmap, hcomp, Matrix.maxMinSubspaceFunctional_top, Matrix.maxMinSubspaceFunctional_top]
    at htrans
  rw [Γ.eigenvalues_def,
    Γ.isHermitian_symmNormLaplacian.eigenvaluesInc_eq_maxMinFunctional k, htrans]

/-- Global Rayleigh lower bound for `SignedHypergraph.normLaplacian`: for every nonzero function
`g : V → ℝ`, `Γ.eigenvalues 0 ≤ Γ.rayleighQuotient g`. -/
theorem eigenvalues_zero_le_rayleighQuotient [Nonempty V] (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {g : V → ℝ} (hg : g ≠ 0) :
    Γ.eigenvalues ⟨0, Fintype.card_pos⟩ ≤ Γ.rayleighQuotient g := by
  have hsg : Γ.scaleToSymm g ≠ 0 := by
    intro h0
    apply hg
    rw [← Γ.scaleFromSymm_scaleToSymm hdeg g, h0]
    ext v
    simp [scaleFromSymm_def]
  rw [Γ.eigenvalues_def, Γ.rayleighQuotient_eq_symmNormLaplacian hdeg g]
  exact Γ.isHermitian_symmNormLaplacian.eigenvaluesInc_zero_le_rayleighQuotient hsg

/-- Global Rayleigh upper bound for `SignedHypergraph.normLaplacian`: for every nonzero function
`g : V → ℝ`, `Γ.rayleighQuotient g ≤ Γ.eigenvalues (|V| - 1)`. -/
theorem rayleighQuotient_le_eigenvalues_last [Nonempty V] (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {g : V → ℝ} (hg : g ≠ 0) :
    Γ.rayleighQuotient g ≤
      Γ.eigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hsg : Γ.scaleToSymm g ≠ 0 := by
    intro h0
    apply hg
    rw [← Γ.scaleFromSymm_scaleToSymm hdeg g, h0]
    ext v
    simp [scaleFromSymm_def]
  rw [Γ.eigenvalues_def, Γ.rayleighQuotient_eq_symmNormLaplacian hdeg g]
  exact Γ.isHermitian_symmNormLaplacian.rayleighQuotient_le_eigenvaluesInc_last hsg

end HypergraphCourantFischer

end SignedHypergraph

end Papers.arxiv_2207_02664
