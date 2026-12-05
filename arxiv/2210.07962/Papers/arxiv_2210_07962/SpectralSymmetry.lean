module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Duttweiler, Sally W. Thurston, Anthony
   Almudevar, "Spectral Bayesian Network Theory", arXiv:2210.07962 (v1),
   https://arxiv.org/abs/2210.07962. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.ConferenceMatrix
public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Additive Eigenvalue Symmetry and Counterexample Algebra (`arXiv:2210.07962v1`)

This module develops the matrix-spectral, combinatorial, and counterexample foundations for
Theorem 3 of *Spectral Bayesian Network Theory* (`arXiv:2210.07962v1`) in
`namespace Papers.arxiv_2210_07962` under standard Lean axioms:

1. **Additive eigenvalue symmetry of real symmetric matrices**:
   ordered-spectrum reflection symmetry `IsSpectrumSymmetricAbout` and set-level eigenvalue
   reflection symmetry `IsSetEigenvalueSymmetricAbout`, sorted eigenvalue reversal formulas for
   `-C` and `1 - C` (`eigenvalues₀_neg`, `eigenvalues₀_one_sub`), equivalence between symmetry
   about `1` of `1 - C` and about `0` of `C` (`isSpectrumSymmetricAbout_one_sub_iff_zero`),
   signed-diagonal similarity and bipartite-support criteria
   (`isSpectrumSymmetricAbout_zero_of_neg_eq_inv_diagonal_mul_mul`,
   `exists_sign_diagonal_similarity_of_isBipartite_support`,
   `isSpectrumSymmetricAbout_zero_of_isBipartite_support`,
   `isSpectrumSymmetricAbout_one_sub_of_isBipartite_support`), odd power trace vanishing
   (`IsSpectrumSymmetricAbout.trace_pow_eq_zero_of_odd`), and the `Fin 7` multiplicity-sharpness
   counterexample (`exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero`).
2. **Bipartite odd-walk converse, `|V| ≤ 4` triangle system, and `Fin 6` Paley counterexample**:
   König odd-walk-free bipartiteness criterion
   (`isBipartite_of_forall_odd_adjMatrix_pow_diag_eq_zero`), triangle product vanishing from
   `diag(C^3) = 0` when `Fintype.card V ≤ 4`
   (`mul_mul_mul_eq_zero_of_cube_diag_eq_zero_of_card_le_four`), and the exact rational `Fin 6`
   Paley conference counterexample (`paleyConferenceSix`, `paleyDagWeightSix`, `paleyErrVarSix`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2210_07962`:

- `IsSpectrumSymmetricAbout`, `IsSetEigenvalueSymmetricAbout`,
  `IsSpectrumSymmetricAbout.isSetEigenvalueSymmetricAbout`, `eigenvalues₀_neg`,
  `eigenvalues₀_one_sub`, `isSpectrumSymmetricAbout_one_sub_iff_zero`,
  `isSpectrumSymmetricAbout_zero_of_neg_eq_inv_diagonal_mul_mul`,
  `exists_sign_diagonal_similarity_of_isBipartite_support`,
  `isSpectrumSymmetricAbout_zero_of_isBipartite_support`,
  `isSpectrumSymmetricAbout_one_sub_of_isBipartite_support`,
  `IsSpectrumSymmetricAbout.trace_pow_eq_zero_of_odd`,
  `exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero`
- `isBipartite_of_forall_odd_adjMatrix_pow_diag_eq_zero`,
  `mul_mul_mul_eq_zero_of_cube_diag_eq_zero_of_card_le_four`, `paleyConferenceSix`,
  `paleyDagWeightSix`, `paleyErrVarSix`, `paleyDagWeightSix_ne_zero_iff`, `paleyErrVarSix_pos`,
  `isSymm_paleyConferenceSix`, `isHermitian_paleyConferenceSix`, `paleyConferenceSix_diag`,
  `paleyConferenceSix_ne_zero_of_ne`, `paleyConferenceSix_sq`,
  `one_sub_paleyDagWeightSix_mul_diagonal_inv_mul_transpose`,
  `smul_paleyConferenceSix_pow_diag_eq_zero_of_odd`, `isHermitian_third_smul_paleyConferenceSix`,
  `isSpectrumSymmetricAbout_zero_paleyConferenceSix`,
  `isSpectrumSymmetricAbout_zero_third_smul_paleyConferenceSix`,
  `isSpectrumSymmetricAbout_one_one_sub_third_smul_paleyConferenceSix`

## Source correspondence

`main.tex`:
- Section 2.2 (line 193) and Appendix B.4 (, lines 771–826):
  Section 1 and Section 2.

## Formalization notes

- **Section 4.2, Theorem 3(b) (, `main.tex:471`, `805–826`,
  `arXiv:2210.07962v1`)**:
  1. *Multiplicity vs. set-level symmetry*: line 193 defines eigenvalue symmetry without
     multiplicity, whereas lines 809–814 sum $\lambda_1^s + \dots + \lambda_p^s = 0$ with
     multiplicity; `exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero`
     refutes odd-moment vanishing under set-level symmetry alone on `Fin 7`.
  2. *Weighted odd-walk cancellation on $|V| \ge 6$*: line 825 asserts $\mathrm{diag}(C(G_{ST})^s)
     = 0$ for all odd $s$ plus Assumption 1 forces $\mathrm{diag}(A_M^s) = 0$. On `Fin 6`,
     `paleyConferenceSix`, `paleyDagWeightSix`, and `paleyErrVarSix` realize a complete-DAG
     precision matrix $I - \frac{1}{3} S$ satisfying Assumptions 1 and 2 with spectrum symmetric
     about $1$ and non-bipartite moral graph $K_6$;
     `mul_mul_mul_eq_zero_of_cube_diag_eq_zero_of_card_le_four` shows no counterexample exists for
     $|V| \le 4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07962

open Matrix SimpleGraph
open scoped Finset

/-! ### 1. Additive Eigenvalue Symmetry of Real Symmetric Matrices -/

section SpectrumSymmetry
variable {V : Type*} [Fintype V] [DecidableEq V] {B C : Matrix V V ℝ}

/-- Multiplicity-preserving additive reflection symmetry of the ordered spectrum of a real
symmetric matrix `B` about `a : ℝ`: for every index `k`, `λ_k + λ_{p - 1 - k} = 2 a`. -/
@[expose]
def IsSpectrumSymmetricAbout (hB : B.IsHermitian) (a : ℝ) : Prop :=
  ∀ k : Fin (Fintype.card V), hB.eigenvalues₀ k + hB.eigenvalues₀ k.rev = 2 * a

/-- Definitional unfolding of `IsSpectrumSymmetricAbout`. -/
lemma isSpectrumSymmetricAbout_def (hB : B.IsHermitian) (a : ℝ) :
    IsSpectrumSymmetricAbout hB a =
      ∀ k : Fin (Fintype.card V), hB.eigenvalues₀ k + hB.eigenvalues₀ k.rev = 2 * a := rfl

/-- Ordered-spectrum symmetry about `a` in terms of decreasingly sorted eigenvalues. -/
@[simp, grind =]
theorem isSpectrumSymmetricAbout_iff {hB : B.IsHermitian} {a : ℝ} :
    IsSpectrumSymmetricAbout hB a ↔
      ∀ k : Fin (Fintype.card V), hB.eigenvalues₀ k + hB.eigenvalues₀ k.rev = 2 * a := .rfl

/-- Set-level additive eigenvalue symmetry of a real symmetric matrix `B` about `a : ℝ`: whenever
`r` is an eigenvalue of `B`, `2 * a - r` is also an eigenvalue of `B`. -/
@[expose]
def IsSetEigenvalueSymmetricAbout (hB : B.IsHermitian) (a : ℝ) : Prop :=
  ∀ r : ℝ, (∃ i : V, hB.eigenvalues i = r) → ∃ j : V, hB.eigenvalues j = 2 * a - r

/-- Definitional unfolding of `IsSetEigenvalueSymmetricAbout`. -/
lemma isSetEigenvalueSymmetricAbout_def (hB : B.IsHermitian) (a : ℝ) :
    IsSetEigenvalueSymmetricAbout hB a =
      ∀ r : ℝ, (∃ i : V, hB.eigenvalues i = r) → ∃ j : V, hB.eigenvalues j = 2 * a - r := rfl

/-- Set-level eigenvalue symmetry about `a` in terms of eigenvalue existence. -/
@[simp, grind =]
theorem isSetEigenvalueSymmetricAbout_iff {hB : B.IsHermitian} {a : ℝ} :
    IsSetEigenvalueSymmetricAbout hB a ↔
      ∀ r : ℝ, (∃ i : V, hB.eigenvalues i = r) → ∃ j : V, hB.eigenvalues j = 2 * a - r := .rfl

/-- Multiplicity-preserving ordered-spectrum symmetry about `a` implies set-level eigenvalue
symmetry about `a`. -/
theorem IsSpectrumSymmetricAbout.isSetEigenvalueSymmetricAbout {hB : B.IsHermitian} {a : ℝ}
    (hsym : IsSpectrumSymmetricAbout hB a) : IsSetEigenvalueSymmetricAbout hB a := by
  intro r ⟨i, hi⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hk : hB.eigenvalues₀ (e.symm i) = r := by
    rw [← IsHermitian.eigenvalues_apply_equivOfCardEq hB, e.apply_symm_apply, hi]
  refine ⟨e (e.symm i).rev, ?_⟩
  rw [IsHermitian.eigenvalues_apply_equivOfCardEq hB]
  linarith [isSpectrumSymmetricAbout_iff.mp hsym (e.symm i)]

private lemma eigenvalues₀_eq_of_charpoly_eq_real {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]

private lemma eigenvalues₀_eq_of_charpoly_prod_real {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {μ : Fin (Fintype.card V) → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ i))) :
    hM.eigenvalues₀ = μ := by
  have hroots : M.charpoly.roots.map RCLike.re = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

/-- Negating a real symmetric matrix reverses and negates its decreasingly sorted eigenvalues. -/
theorem eigenvalues₀_neg (hC : C.IsHermitian) (k : Fin (Fintype.card V)) :
    hC.neg.eigenvalues₀ k = -hC.eigenvalues₀ k.rev := by
  rw [← hC.neg.eigenvaluesInc_rev_eq_eigenvalues₀ k, hC.eigenvaluesInc_neg,
    Fin.rev_rev, hC.eigenvaluesInc_def]

/-- Subtracting a real symmetric matrix `C` from the identity reverses its decreasingly sorted
eigenvalues via `λ_k(1 - C) = 1 - λ_{p - 1 - k}(C)`. -/
theorem eigenvalues₀_one_sub (hC : C.IsHermitian) (k : Fin (Fintype.card V)) :
    (isHermitian_one.sub hC).eigenvalues₀ k = 1 - hC.eigenvalues₀ k.rev := by
  let μ : Fin (Fintype.card V) → ℝ := fun r ↦ 1 - hC.eigenvalues₀ r.rev
  have hanti : Antitone μ := fun r s hrs ↦
    sub_le_sub_left (hC.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs)) 1
  have hchar : (1 - C).charpoly =
      ∏ r : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ r)) := by
    have h1 := hC.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : ℝ)
    simp only [one_smul, one_mul, Unitary.conjStarAlgAut_apply] at h1
    rw [h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem hC.eigenvectorUnitary.2, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    let e0 : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let e : V ≃ Fin (Fintype.card V) := e0.symm.trans Fin.revPerm
    refine Fintype.prod_equiv e _ _ fun j ↦ ?_
    have hj : hC.eigenvalues j = hC.eigenvalues₀ (e0.symm j) := by
      simpa only [e0, Equiv.apply_symm_apply] using
        (IsHermitian.eigenvalues_apply_equivOfCardEq hC (e0.symm j))
    simp [e, e0, μ, hj]
  exact congrFun (eigenvalues₀_eq_of_charpoly_prod_real (isHermitian_one.sub hC) hanti hchar) k

/-- The ordered spectrum of `1 - C` is symmetric about `1` if and only if the ordered spectrum of
`C` is symmetric about `0`. -/
@[grind =]
theorem isSpectrumSymmetricAbout_one_sub_iff_zero (hC : C.IsHermitian) :
    IsSpectrumSymmetricAbout (isHermitian_one.sub hC) 1 ↔ IsSpectrumSymmetricAbout hC 0 := by
  rw [isSpectrumSymmetricAbout_iff, isSpectrumSymmetricAbout_iff]
  refine forall_congr' fun k ↦ ?_
  rw [eigenvalues₀_one_sub hC k, eigenvalues₀_one_sub hC k.rev, Fin.rev_rev]
  constructor <;> intro h <;> linarith

private lemma diagonal_mul_self_of_sign {s : V → ℝ} (hs : ∀ v, s v = 1 ∨ s v = -1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext v; rcases hs v with hv | hv <;> simp [hv]

private lemma inv_diagonal_of_sign {s : V → ℝ} (hs : ∀ v, s v = 1 ∨ s v = -1) :
    (Matrix.diagonal s)⁻¹ = Matrix.diagonal s :=
  Matrix.inv_eq_right_inv (diagonal_mul_self_of_sign hs)

/-- **Signed-diagonal similarity criterion**: if `s : V → ℝ` takes values in `{1, -1}` and
`-C = (Matrix.diagonal s)⁻¹ * C * Matrix.diagonal s`, then the ordered spectrum of `C` is
additively symmetric about `0`. -/
theorem isSpectrumSymmetricAbout_zero_of_neg_eq_inv_diagonal_mul_mul (hC : C.IsHermitian)
    {s : V → ℝ} (hs : ∀ v, s v = 1 ∨ s v = -1)
    (hsim : -C = (Matrix.diagonal s)⁻¹ * C * Matrix.diagonal s) :
    IsSpectrumSymmetricAbout hC 0 := by
  rw [inv_diagonal_of_sign hs] at hsim
  have hchar : (-C).charpoly = C.charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      diagonal_mul_self_of_sign hs, Matrix.one_mul]
  have heq := eigenvalues₀_eq_of_charpoly_eq_real hC.neg hC hchar
  rw [isSpectrumSymmetricAbout_iff]; intro k
  have hk := congrFun heq k; rw [eigenvalues₀_neg hC k] at hk; linarith

/-- If a matrix `C : Matrix V V ℝ` has zero diagonal and its off-diagonal nonzero entries are
supported on the edges of a bipartite simple graph `G`, then there exists a `±1` diagonal sign
vector `s : V → ℝ` such that `-C = (Matrix.diagonal s)⁻¹ * C * Matrix.diagonal s`. -/
theorem exists_sign_diagonal_similarity_of_isBipartite_support {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hdiag : ∀ v, C v v = 0)
    (hsupp : ∀ u v, u ≠ v → C u v ≠ 0 → G.Adj u v) :
    ∃ s : V → ℝ,
      (∀ v, s v = 1 ∨ s v = -1) ∧ -C = (Matrix.diagonal s)⁻¹ * C * Matrix.diagonal s := by
  obtain ⟨col⟩ := hbip
  let s : V → ℝ := fun v ↦ if col v = 0 then 1 else -1
  have hs : ∀ v, s v = 1 ∨ s v = -1 := fun v ↦ by dsimp [s]; split_ifs <;> simp
  refine ⟨s, hs, ?_⟩
  rw [inv_diagonal_of_sign hs]; ext u v
  rw [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; simp [hdiag u]
  · by_cases hc : C u v = 0
    · simp [hc]
    · have hne_col : col u ≠ col v := col.valid (hsupp u v huv hc)
      have hmul : s u * s v = -1 := by
        dsimp [s]
        rcases eq_or_ne (col u) 0 with hu0 | hu0 <;> rcases eq_or_ne (col v) 0 with hv0 | hv0
        · exact absurd (hu0.trans hv0.symm) hne_col
        · simp [hu0, hv0]
        · simp [hu0, hv0]
        · exact absurd (by omega : col u = col v) hne_col
      calc -C u v = (s u * s v) * C u v := by rw [hmul]; ring
        _ = s u * C u v * s v := by ring

/-- If a real symmetric matrix `C` has its nonzero entries supported on the edges of a bipartite
simple graph `G`, then its ordered spectrum is additively symmetric about `0`. -/
theorem isSpectrumSymmetricAbout_zero_of_isBipartite_support (hC : C.IsHermitian)
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hsupp : ∀ u v, C u v ≠ 0 → G.Adj u v) :
    IsSpectrumSymmetricAbout hC 0 := by
  have hdiag : ∀ v, C v v = 0 := fun v ↦
    Classical.not_not.mp fun hc ↦ G.loopless.irrefl v (hsupp v v hc)
  obtain ⟨s, hs, hsim⟩ :=
    exists_sign_diagonal_similarity_of_isBipartite_support hbip hdiag fun u v _ ↦ hsupp u v
  exact isSpectrumSymmetricAbout_zero_of_neg_eq_inv_diagonal_mul_mul hC hs hsim

/-- If a real symmetric matrix `C` has its nonzero entries supported on the edges of a bipartite
simple graph `G`, then the ordered spectrum of `1 - C` is additively symmetric about `1`. -/
theorem isSpectrumSymmetricAbout_one_sub_of_isBipartite_support (hC : C.IsHermitian)
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hsupp : ∀ u v, C u v ≠ 0 → G.Adj u v) :
    IsSpectrumSymmetricAbout (isHermitian_one.sub hC) 1 :=
  (isSpectrumSymmetricAbout_one_sub_iff_zero hC).mpr
    (isSpectrumSymmetricAbout_zero_of_isBipartite_support hC hbip hsupp)

/-- **Odd spectral moment vanishing**: if the ordered spectrum of a real symmetric matrix `C` is
additively symmetric about `0`, then `(C ^ s).trace = 0` for every odd exponent `s : ℕ`. -/
theorem IsSpectrumSymmetricAbout.trace_pow_eq_zero_of_odd {hC : C.IsHermitian}
    (hsym : IsSpectrumSymmetricAbout hC 0) {s : ℕ} (hs : Odd s) :
    (C ^ s).trace = 0 := by
  have htr : (C ^ s).trace = ∑ j : V, hC.eigenvalues j ^ s := by
    simpa using hC.trace_pow_eq_sum_eigenvalues_pow s
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hreindex : ∑ j : V, hC.eigenvalues j ^ s =
      ∑ k : Fin (Fintype.card V), hC.eigenvalues₀ k ^ s := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [IsHermitian.eigenvalues_apply_equivOfCardEq hC]
  rw [htr, hreindex]
  have hrev : ∑ k : Fin (Fintype.card V), hC.eigenvalues₀ k ^ s =
      ∑ k : Fin (Fintype.card V), hC.eigenvalues₀ k.rev ^ s :=
    (Equiv.sum_comp Fin.revPerm fun k ↦ hC.eigenvalues₀ k ^ s).symm
  have hneg : ∑ k : Fin (Fintype.card V), hC.eigenvalues₀ k.rev ^ s =
      -∑ k : Fin (Fintype.card V), hC.eigenvalues₀ k ^ s := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : hC.eigenvalues₀ k.rev = -hC.eigenvalues₀ k := by
      linarith [isSpectrumSymmetricAbout_iff.mp hsym k]
    rw [hk, hs.neg_pow]
  linarith

/-- **Multiplicity-sharpness counterexample on `Fin 7`**: the diagonal matrix
`diag(2, -2, -2, 1, 1, 1, -1)` has zero trace and set-level eigenvalue symmetry about `0`, yet
`(B ^ 3).trace = -6 ≠ 0`, so its ordered spectrum is not symmetric about `0` with multiplicity. -/
theorem exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero :
    ∃ (B : Matrix (Fin 7) (Fin 7) ℝ) (hB : B.IsHermitian),
      B.trace = 0 ∧ IsSetEigenvalueSymmetricAbout hB 0 ∧
        (B ^ 3).trace = -6 ∧ (B ^ 3).trace ≠ 0 ∧ ¬ IsSpectrumSymmetricAbout hB 0 := by
  let d : Fin 7 → ℝ := ![2, -2, -2, 1, 1, 1, -1]
  let B : Matrix (Fin 7) (Fin 7) ℝ := Matrix.diagonal d
  have hB : B.IsHermitian := Matrix.isHermitian_diagonal d
  have hmult : Multiset.map hB.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have hroots := hB.roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at hroots
    · simpa [Function.comp_def] using hroots.symm
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hrange : ∀ r : ℝ, (∃ i : Fin 7, hB.eigenvalues i = r) ↔ ∃ j : Fin 7, d j = r := fun r ↦ by
    have hmem : (r ∈ Multiset.map hB.eigenvalues Finset.univ.val) ↔
        (r ∈ Multiset.map d Finset.univ.val) := by rw [hmult]
    simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] using hmem
  have htr : B.trace = 0 := by rw [Matrix.trace_diagonal, Fin.sum_univ_seven]; norm_num [d]
  have hset : IsSetEigenvalueSymmetricAbout hB 0 := by
    rw [isSetEigenvalueSymmetricAbout_iff]
    intro r hr; rw [hrange] at hr ⊢; obtain ⟨i, rfl⟩ := hr; fin_cases i
    exacts [⟨1, by norm_num [d]⟩, ⟨0, by norm_num [d]⟩, ⟨0, by norm_num [d]⟩,
      ⟨6, by norm_num [d]⟩, ⟨6, by norm_num [d]⟩, ⟨6, by norm_num [d]⟩, ⟨3, by norm_num [d]⟩]
  have hcube : (B ^ 3).trace = -6 := by
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_seven]; norm_num [d]
  have hne : (B ^ 3).trace ≠ 0 := by rw [hcube]; norm_num
  exact ⟨B, hB, htr, hset, hcube, hne, fun hsym ↦ hne (hsym.trace_pow_eq_zero_of_odd ⟨1, rfl⟩)⟩

end SpectrumSymmetry

/-! ### 2. Bipartite Odd-Walk Converse, `|V| ≤ 4` Triangle System, and `Fin 6` Paley Algebra -/

section OddWalkConverse

/-- **Odd-walk-free adjacency matrix criterion for bipartiteness**: if every odd power of the real
adjacency matrix `G.adjMatrix ℝ` of a finite simple graph `G` has zero diagonal, then `G` is
bipartite. -/
theorem isBipartite_of_forall_odd_adjMatrix_pow_diag_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ s : ℕ, Odd s → ∀ v : V, (G.adjMatrix ℝ ^ s) v v = 0) :
    G.IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even]
  intro u w; by_contra hnot_even
  have hzero : (G.adjMatrix ℝ ^ w.length) u u = 0 :=
    hodd w.length (Nat.not_even_iff_odd.mp hnot_even) u
  rw [G.adjMatrix_pow_apply_eq_card_walk] at hzero
  have hcard_zero : Fintype.card {p : G.Walk u u | p.length = w.length} = 0 :=
    Nat.cast_eq_zero.mp hzero
  have hpos : 0 < Fintype.card {p : G.Walk u u | p.length = w.length} :=
    @Fintype.card_pos _ _ ⟨⟨w, rfl⟩⟩
  omega

end OddWalkConverse

section SmallCardTriangleSystem

private lemma cube_diag_eq_two_mul_of_univ_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsSymm) (hdiag : ∀ v, C v v = 0)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (huniv : (Finset.univ : Finset V) = {a, b, c}) :
    (C ^ 3) a a = 2 * (C a b * C b c * C c a) := by
  have hnot_ab : a ∉ ({b, c} : Finset V) := by simp [hab, hca.symm]
  have hnot_bc : b ∉ ({c} : Finset V) := by simp [hbc]
  rw [pow_three, Matrix.mul_apply, huniv]
  simp only [Matrix.mul_apply, huniv, Finset.sum_insert hnot_ab, Finset.sum_insert hnot_bc,
    Finset.sum_singleton, hdiag]
  rw [hC.apply a c, hC.apply c b, hC.apply b a]; ring

private lemma cube_diag_eq_two_mul_sum_of_univ_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsSymm) (hdiag : ∀ v, C v v = 0)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : (Finset.univ : Finset V) = {a, b, c, d}) :
    (C ^ 3) a a =
      2 * (C a b * C b c * C c a + C a b * C b d * C d a + C a c * C c d * C d a) := by
  have hnot_a : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, had]
  have hnot_b : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
  have hnot_c : c ∉ ({d} : Finset V) := by simp [hcd]
  rw [pow_three, Matrix.mul_apply, huniv]
  simp only [Matrix.mul_apply, huniv, Finset.sum_insert hnot_a, Finset.sum_insert hnot_b,
    Finset.sum_insert hnot_c, Finset.sum_singleton, hdiag]
  rw [hC.apply a c, hC.apply a d, hC.apply c b, hC.apply d b, hC.apply d c, hC.apply b a]; ring

/-- **Four-vertex triangle vanishing theorem**: for any symmetric real matrix `C` with zero diagonal
on a finite vertex set `V` of cardinality at most `4`, if `(C ^ 3) v v = 0` for every `v : V`, then
every cyclic triple product `C i j * C j k * C k i` vanishes. -/
theorem mul_mul_mul_eq_zero_of_cube_diag_eq_zero_of_card_le_four {V : Type*} [Fintype V]
    [DecidableEq V] {C : Matrix V V ℝ} (hC : C.IsSymm) (hdiag : ∀ v, C v v = 0)
    (hcard : Fintype.card V ≤ 4) (hcube : ∀ v, (C ^ 3) v v = 0) (i j k : V) :
    C i j * C j k * C k i = 0 := by
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  by_cases hjk : j = k
  · subst hjk; simp [hdiag j]
  by_cases hki : k = i
  · subst hki; simp [hdiag k]
  have hik : i ≠ k := Ne.symm hki
  let S₃ : Finset V := {i, j, k}
  have hcard₃ : S₃.card = 3 := by simp [S₃, hij, hik, hjk]
  have h3le : 3 ≤ Fintype.card V := hcard₃ ▸ Finset.card_le_univ S₃
  rcases eq_or_lt_of_le h3le with h3eq | h3lt
  · have huniv : (Finset.univ : Finset V) = {i, j, k} :=
      (Finset.eq_univ_of_card S₃ (hcard₃.trans h3eq)).symm
    have h0 := hcube i
    rw [cube_diag_eq_two_mul_of_univ_eq_three hC hdiag hij hjk hki huniv] at h0; linarith
  · have h4eq : Fintype.card V = 4 := by omega
    have hlt_univ : S₃.card < (Finset.univ : Finset V).card := by
      rw [hcard₃, Finset.card_univ, h4eq]; omega
    obtain ⟨l, _, hl_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hli : l ≠ i := fun h ↦ hl_not (by simp [S₃, h])
    have hlj : l ≠ j := fun h ↦ hl_not (by simp [S₃, h])
    have hlk : l ≠ k := fun h ↦ hl_not (by simp [S₃, h])
    have huniv_l : (Finset.univ : Finset V) = {l, i, j, k} := by
      refine (Finset.eq_univ_of_card {l, i, j, k} ?_).symm
      rw [Finset.card_insert_of_notMem hl_not, hcard₃, h4eq]
    have huniv_i : (Finset.univ : Finset V) = {i, j, k, l} := by rw [huniv_l]; ext x; simp; tauto
    have huniv_j : (Finset.univ : Finset V) = {j, i, k, l} := by rw [huniv_l]; ext x; simp; tauto
    have huniv_k : (Finset.univ : Finset V) = {k, i, j, l} := by rw [huniv_l]; ext x; simp; tauto
    have eq_i := hcube i
    rw [cube_diag_eq_two_mul_sum_of_univ_eq_four hC hdiag hij hik (Ne.symm hli) hjk (Ne.symm hlj)
      (Ne.symm hlk) huniv_i] at eq_i
    have eq_j := hcube j
    rw [cube_diag_eq_two_mul_sum_of_univ_eq_four hC hdiag (Ne.symm hij) hjk (Ne.symm hlj) hik
      (Ne.symm hli) (Ne.symm hlk) huniv_j] at eq_j
    have eq_k := hcube k
    rw [cube_diag_eq_two_mul_sum_of_univ_eq_four hC hdiag hki (Ne.symm hjk) (Ne.symm hlk) hij
      (Ne.symm hli) (Ne.symm hlj) huniv_k] at eq_k
    have eq_l := hcube l
    rw [cube_diag_eq_two_mul_sum_of_univ_eq_four hC hdiag hli hlj hlk hij hik hjk huniv_l] at eq_l
    simp only [hC.apply j i, hC.apply k i, hC.apply k j, hC.apply l i, hC.apply l j,
      hC.apply l k] at eq_i eq_j eq_k eq_l
    have hcomb : 6 * (C i j * C j k * C k i) =
        2 * (C j i * C k j * C k i + C j i * C l j * C l i + C k i * C l k * C l i) +
        2 * (C j i * C k i * C k j + C j i * C l i * C l j + C k j * C l k * C l j) +
        2 * (C k i * C j i * C k j + C k i * C l i * C l k + C k j * C l j * C l k) -
        2 * (2 * (C l i * C j i * C l j + C l i * C k i * C l k + C l j * C k j * C l k)) := by
      rw [hC.apply i j, hC.apply j k]; ring
    rw [eq_i, eq_j, eq_k, eq_l] at hcomb; linarith

end SmallCardTriangleSystem

section PaleySixCounterexample

/-- The `6 × 6` symmetric Paley conference matrix `S` on `Fin 6`: `0` on the diagonal, `+1` on
off-diagonal border entries (`i = 0` or `j = 0`), and on `{1, 2, 3, 4, 5}` equal to `+1` on the
`5`-cycle differences `(i - j) mod 5 ∈ {1, 4}` and `-1` on the non-adjacent differences `{2, 3}`. -/
@[expose]
def paleyConferenceSix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (Matrix.paleyConferenceSign i j : ℝ)

/-- Definitional unfolding of `paleyConferenceSix`. -/
lemma paleyConferenceSix_def :
    paleyConferenceSix = Matrix.of fun i j ↦ (Matrix.paleyConferenceSign i j : ℝ) := rfl

/-- Entrywise formula for `paleyConferenceSix i j`. -/
@[simp, grind =]
theorem paleyConferenceSix_apply (i j : Fin 6) :
    paleyConferenceSix i j = (Matrix.paleyConferenceSign i j : ℝ) := rfl

/-- Strictly upper-triangular rational DAG weight function `B : Fin 6 → Fin 6 → ℝ` whose Cholesky
factor `(I - B) diag(paleyErrVarSix)⁻¹ (I - B)ᵀ` equals `I - (1 / 3) • paleyConferenceSix`. -/
@[expose]
def paleyDagWeightSix : Fin 6 → Fin 6 → ℝ :=
  ![![0, 1 / 3, 1 / 4, 2 / 5, 1 / 2, 1 / 3],
    ![0, 0, 1 / 4, -3 / 5, -1 / 4, 1 / 3],
    ![0, 0, 0, 2 / 5, -1 / 2, -1 / 3],
    ![0, 0, 0, 0, 1 / 4, -1 / 3],
    ![0, 0, 0, 0, 0, 1 / 3],
    ![0, 0, 0, 0, 0, 0]]

/-- Error variance vector `![9/4, 2, 15/8, 6/5, 9/8, 1]` on `Fin 6` for the rational Cholesky
realization of `I - (1 / 3) • paleyConferenceSix`. -/
@[expose]
def paleyErrVarSix : Fin 6 → ℝ := ![9 / 4, 2, 15 / 8, 6 / 5, 9 / 8, 1]

/-- Definitional unfolding of `paleyErrVarSix`. -/
lemma paleyErrVarSix_def : paleyErrVarSix = ![9 / 4, 2, 15 / 8, 6 / 5, 9 / 8, 1] := rfl

/-- The Paley DAG weight `paleyDagWeightSix i j` is nonzero if and only if `i < j`. -/
theorem paleyDagWeightSix_ne_zero_iff (i j : Fin 6) :
    paleyDagWeightSix i j ≠ 0 ↔ i < j := by
  fin_cases i <;> fin_cases j <;> norm_num [paleyDagWeightSix]

/-- Every error variance entry `paleyErrVarSix k` is strictly positive. -/
theorem paleyErrVarSix_pos (k : Fin 6) : 0 < paleyErrVarSix k := by
  fin_cases k <;> norm_num [paleyErrVarSix]

/-- The `6 × 6` Paley conference matrix `paleyConferenceSix` is symmetric. -/
theorem isSymm_paleyConferenceSix : paleyConferenceSix.IsSymm := by
  have hsymm : ∀ i j : Fin 6, Matrix.paleyConferenceSign j i = Matrix.paleyConferenceSign i j := by
    decide
  ext i j; simp [paleyConferenceSix_apply, hsymm i j]

/-- Hermiticity of `paleyConferenceSix` over `ℝ`. -/
theorem isHermitian_paleyConferenceSix : paleyConferenceSix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_paleyConferenceSix

/-- Every diagonal entry of `paleyConferenceSix` vanishes. -/
@[grind =]
theorem paleyConferenceSix_diag (i : Fin 6) : paleyConferenceSix i i = 0 := by
  rw [paleyConferenceSix_apply, Matrix.paleyConferenceSign_self, Int.cast_zero]

/-- Every off-diagonal entry of `paleyConferenceSix` is nonzero (`±1`). -/
theorem paleyConferenceSix_ne_zero_of_ne {i j : Fin 6} (hij : i ≠ j) :
    paleyConferenceSix i j ≠ 0 := by
  have hne : ∀ i j : Fin 6, i ≠ j → Matrix.paleyConferenceSign i j ≠ 0 := by decide
  rw [paleyConferenceSix_apply, Int.cast_ne_zero]
  exact hne i j hij

/-- Conference matrix orthogonality identity on `Fin 6`: `paleyConferenceSix ^ 2 = 5 • 1`. -/
theorem paleyConferenceSix_sq :
    paleyConferenceSix ^ 2 = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  have hsymm : ∀ i j : Fin 6, Matrix.paleyConferenceSign j i = Matrix.paleyConferenceSign i j := by
    decide
  have hconj : Matrix.paleyConferenceMatrixᴴ = Matrix.paleyConferenceMatrix := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.paleyConferenceMatrix_apply, hsymm i j]
  have hsq_ij (i j : Fin 6) :
      Complex.ofReal ((paleyConferenceSix ^ 2) i j) =
        Complex.ofReal (((5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) i j) := by
    calc Complex.ofReal ((paleyConferenceSix ^ 2) i j)
      _ = (Matrix.paleyConferenceMatrix * Matrix.paleyConferenceMatrixᴴ) i j := by
          rw [sq, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Complex.ofReal_mul, hconj, paleyConferenceSix_apply, paleyConferenceSix_apply,
            Matrix.paleyConferenceMatrix_apply, Matrix.paleyConferenceMatrix_apply,
            Complex.ofReal_intCast, Complex.ofReal_intCast]
      _ = ((5 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) i j := by
          rw [Matrix.paleyConferenceMatrix_mul_conjTranspose]
      _ = Complex.ofReal (((5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) i j) := by
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          split_ifs <;> simp
  ext i j
  exact Complex.ofReal_injective (hsq_ij i j)

/-- **Exact rational Cholesky identity for the `Fin 6` Paley counterexample**:
`(1 - B) * diag(paleyErrVarSix⁻¹) * (1 - B)ᵀ = 1 - (1 / 3) • paleyConferenceSix`. -/
theorem one_sub_paleyDagWeightSix_mul_diagonal_inv_mul_transpose :
    (1 - Matrix.of paleyDagWeightSix) *
        Matrix.diagonal (fun k ↦ (paleyErrVarSix k)⁻¹) *
        (1 - Matrix.of paleyDagWeightSix)ᵀ =
      1 - (1 / 3 : ℝ) • paleyConferenceSix := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [paleyDagWeightSix, paleyErrVarSix, paleyConferenceSix_apply,
      Matrix.paleyConferenceSign_def]

/-- Every odd power of `(1 / 3 : ℝ) • paleyConferenceSix` has identically zero diagonal. -/
theorem smul_paleyConferenceSix_pow_diag_eq_zero_of_odd {s : ℕ} (hs : Odd s) (i : Fin 6) :
    (((1 / 3 : ℝ) • paleyConferenceSix) ^ s) i i = 0 := by
  obtain ⟨m, rfl⟩ := hs
  have hpow : paleyConferenceSix ^ (2 * m + 1) = ((5 : ℝ) ^ m) • paleyConferenceSix := by
    rw [pow_add, pow_one, pow_mul, paleyConferenceSix_sq, smul_pow, one_pow,
      Matrix.smul_mul, Matrix.one_mul]
  rw [smul_pow, hpow, smul_smul, Matrix.smul_apply, paleyConferenceSix_diag, smul_zero]

/-- Hermiticity of `(1 / 3 : ℝ) • paleyConferenceSix` over `ℝ`. -/
theorem isHermitian_third_smul_paleyConferenceSix :
    ((1 / 3 : ℝ) • paleyConferenceSix).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
  exact congrArg ((1 / 3 : ℝ) • ·) isSymm_paleyConferenceSix

private lemma isSpectrumSymmetricAbout_zero_of_sq_eq_smul_one_fin_six
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (htr : M.trace = 0) (hsq : M ^ 2 = (c ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) :
    IsSpectrumSymmetricAbout hM 0 := by
  have heig_sq : ∀ j : Fin 6, hM.eigenvalues j ^ 2 = c ^ 2 := fun j ↦ by
    let v : Fin 6 → ℝ := ⇑(hM.eigenvectorBasis j)
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hM.eigenvectorBasis.orthonormal.ne_zero j))
    have h1 : (M ^ 2 *ᵥ v) idx = hM.eigenvalues j ^ 2 * v idx := by
      rw [sq, ← Matrix.mulVec_mulVec, hM.mulVec_eigenvectorBasis j, Matrix.mulVec_smul,
        hM.mulVec_eigenvectorBasis j, smul_smul, ← sq, Pi.smul_apply, smul_eq_mul]
    have h2 : (M ^ 2 *ᵥ v) idx = c ^ 2 * v idx := by
      rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_right_cancel₀ hidx (h1.symm.trans h2)
  let f : Fin 6 → Fin (Fintype.card (Fin 6)) := Fin.cast (Fintype.card_fin 6).symm
  let lam : Fin 6 → ℝ := fun r ↦ hM.eigenvalues₀ (f r)
  have hlam_anti : Antitone lam := fun r s hrs ↦
    hM.eigenvalues₀_antitone (by simpa [f] using hrs)
  have hlam_or : ∀ r : Fin 6, lam r = c ∨ lam r = -c := fun r ↦ by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    dsimp [lam]; rw [← IsHermitian.eigenvalues_apply_equivOfCardEq hM]; exact heig_sq _
  have hlam_bnd : ∀ r : Fin 6, -c ≤ lam r ∧ lam r ≤ c := fun r ↦ by
    rcases hlam_or r with hr | hr <;> rw [hr] <;> constructor <;> linarith
  have hsum : ∑ r : Fin 6, lam r = 0 := by
    have htr_sum : M.trace = ∑ j : Fin 6, hM.eigenvalues j := by
      simpa using hM.trace_pow_eq_sum_eigenvalues_pow 1
    rw [htr] at htr_sum
    let e : Fin 6 ≃ Fin 6 :=
      (Fin.castOrderIso (Fintype.card_fin 6).symm).toEquiv.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6))))
    calc ∑ r : Fin 6, lam r
        = ∑ r : Fin 6, hM.eigenvalues (e r) :=
          Finset.sum_congr rfl fun r _ ↦
            (IsHermitian.eigenvalues_apply_equivOfCardEq hM (f r)).symm
      _ = ∑ j : Fin 6, hM.eigenvalues j := e.sum_comp hM.eigenvalues
      _ = 0 := htr_sum.symm
  rw [Fin.sum_univ_six] at hsum
  have hlam2 : lam 2 = c := by
    rcases hlam_or 2 with h2 | h2
    · exact h2
    · exfalso
      have h3 : lam 3 ≤ -c := (hlam_anti (by decide : (2 : Fin 6) ≤ 3)).trans_eq h2
      have h4 : lam 4 ≤ -c := (hlam_anti (by decide : (2 : Fin 6) ≤ 4)).trans_eq h2
      have h5 : lam 5 ≤ -c := (hlam_anti (by decide : (2 : Fin 6) ≤ 5)).trans_eq h2
      linarith [(hlam_bnd 0).2, (hlam_bnd 1).2]
  have hlam0 : lam 0 = c := le_antisymm (hlam_bnd 0).2 (hlam2 ▸ hlam_anti (by decide))
  have hlam1 : lam 1 = c := le_antisymm (hlam_bnd 1).2 (hlam2 ▸ hlam_anti (by decide))
  have hlam3 : lam 3 = -c := by
    rcases hlam_or 3 with h3 | h3
    · exfalso; linarith [(hlam_bnd 4).1, (hlam_bnd 5).1]
    · exact h3
  have hlam4 : lam 4 = -c := le_antisymm (hlam3 ▸ hlam_anti (by decide)) (hlam_bnd 4).1
  have hlam5 : lam 5 = -c := le_antisymm (hlam3 ▸ hlam_anti (by decide)) (hlam_bnd 5).1
  have hrev_pair : ∀ r : Fin 6, lam r + lam r.rev = 2 * 0 := fun r ↦ by
    fin_cases r <;> first
      | (change lam 0 + lam 5 = 2 * 0; linarith) | (change lam 1 + lam 4 = 2 * 0; linarith)
      | (change lam 2 + lam 3 = 2 * 0; linarith) | (change lam 3 + lam 2 = 2 * 0; linarith)
      | (change lam 4 + lam 1 = 2 * 0; linarith) | (change lam 5 + lam 0 = 2 * 0; linarith)
  rw [isSpectrumSymmetricAbout_iff]; intro k
  let k6 : Fin 6 := Fin.cast (Fintype.card_fin 6) k
  have hk_eq : k = f k6 := by ext; rfl
  have hkrev_eq : (f k6).rev = f k6.rev := by ext; simp [f, Fin.rev]
  rw [hk_eq, hkrev_eq]; exact hrev_pair k6

/-- The ordered spectrum of `paleyConferenceSix` is additively symmetric about `0` (`+√5` with
multiplicity `3` and `-√5` with multiplicity `3`). -/
theorem isSpectrumSymmetricAbout_zero_paleyConferenceSix :
    IsSpectrumSymmetricAbout isHermitian_paleyConferenceSix 0 := by
  refine isSpectrumSymmetricAbout_zero_of_sq_eq_smul_one_fin_six isHermitian_paleyConferenceSix
    (c := Real.sqrt 5) (Real.sqrt_pos.mpr (by norm_num)) (by simp [Matrix.trace]) ?_
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), paleyConferenceSix_sq]

/-- The ordered spectrum of `(1 / 3 : ℝ) • paleyConferenceSix` is additively symmetric about `0`. -/
theorem isSpectrumSymmetricAbout_zero_third_smul_paleyConferenceSix :
    IsSpectrumSymmetricAbout isHermitian_third_smul_paleyConferenceSix 0 := by
  refine isSpectrumSymmetricAbout_zero_of_sq_eq_smul_one_fin_six
    isHermitian_third_smul_paleyConferenceSix (c := Real.sqrt 5 / 3)
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) (by simp [Matrix.trace]) ?_
  rw [smul_pow, paleyConferenceSix_sq, smul_smul]; congr 1
  rw [div_pow (Real.sqrt 5) 3 2, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]; norm_num

/-- The ordered spectrum of `1 - (1 / 3 : ℝ) • paleyConferenceSix` is additively symmetric about
`1`. -/
theorem isSpectrumSymmetricAbout_one_one_sub_third_smul_paleyConferenceSix :
    IsSpectrumSymmetricAbout (isHermitian_one.sub isHermitian_third_smul_paleyConferenceSix) 1 :=
  (isSpectrumSymmetricAbout_one_sub_iff_zero isHermitian_third_smul_paleyConferenceSix).mpr
    isSpectrumSymmetricAbout_zero_third_smul_paleyConferenceSix

end PaleySixCounterexample

end Papers.arxiv_2210_07962

end

end
