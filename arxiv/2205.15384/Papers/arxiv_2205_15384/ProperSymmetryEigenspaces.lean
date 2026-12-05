module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2205_15384.LowDimensionsCriteria

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Proper Symmetries and Eigenspaces of 3-Dimensional Continued Fractions

This module formalizes Section 3 of I. A. Tlyustangelov,
*Proper symmetries of 3-dimensional continued fractions* (`arXiv:2205.15384v1`), under standard
Lean axioms:
- **Lemma 1**: no symmetry `G ∈ Sym_ℤ(CF(l))` distinct from `±Iₙ` can
  have a rational eigenvalue on `l 0`.
- **Lemma 2**: for every palindromic symmetry `G` of an algebraic 3-dimensional
  continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃`, its induced line permutation `σ_G` has no fixed
  points and, after renumbering the subspaces, equals either `(1, 2)(3, 4)` or `(1, 2, 3, 4)`
  (hence `ord(σ_G) ∈ {2, 4}`).
- **Corollary 1**: defining `G' = G²` when `ord(σ_G) = 4` and `G' = G` when
  `ord(σ_G) = 2` yields a palindromic symmetry `G'` with `ord(σ_{G'}) = 2`.
- **Lemma 3** and its 4-cycle companion: eigenvalue-product criteria for
  `IsProperSymmetry` in dimension `4`.
- **Corollary 2**: `G` is a proper symmetry if and only if `G'` is a
  proper symmetry.
- **Lemma 4**: every proper symmetry `G` with `ord(σ_G) = 2`
  satisfies `G² = I₄`, `tr(G) = 0`, `det(G) = 1`, `χ_G(X) = (X - 1)²(X + 1)²`, and decomposes
  `ℝ⁴` into four `1`-dimensional rational `G`-invariant eigenlines (two for `+1`, two for `-1`).

## Main declarations

* `Papers.arxiv_2205_15384.not_mem_rat_of_eigenvalue_symGroup`: irrationality of eigenvalues of
  nontrivial symmetries (Lemma 1).
* `Papers.arxiv_2205_15384.permOfSym_eq_one_of_apply_eq`,
  `Papers.arxiv_2205_15384.permOfSym_apply_ne_self_of_isPalindromicSymmetry`: Galois derangement
  property of palindromic symmetries.
* `Papers.arxiv_2205_15384.permTwoTwo`, `Papers.arxiv_2205_15384.permSwapPairs`,
  `Papers.arxiv_2205_15384.permFourCycle`,
  `Papers.arxiv_2205_15384.exists_perm_conj_permOfSym_four`,
  `Papers.arxiv_2205_15384.exists_renumbering_permOfSym_four`, and
  `Papers.arxiv_2205_15384.orderOf_permOfSym_eq_two_or_four`: normal forms and orders of `σ_G`
  in dimension `4` (Lemma 2).
* `Papers.arxiv_2205_15384.reducedPalindromicSym`,
  `Papers.arxiv_2205_15384.isPalindromicSymmetry_reducedPalindromicSym`, and
  `Papers.arxiv_2205_15384.orderOf_permOfSym_reducedPalindromicSym_eq_two`: reduction of any
  palindromic symmetry to order `2` (Corollary 1).
* `Papers.arxiv_2205_15384.isProperSymmetry_iff_mul_eq_one_of_swap_matrix`,
  `Papers.arxiv_2205_15384.isProperSymmetry_iff_prod_eq_one_of_fourCycle_matrix`, and
  `Papers.arxiv_2205_15384.isProperSymmetry_iff_reducedPalindromicSym`: eigenvalue-product
  characterizations and order-reduction equivalence for proper symmetries (Lemma 3, Corollary 2).
* `Papers.arxiv_2205_15384.order_two_proper_invariants`,
  `Papers.arxiv_2205_15384.IsRationalSubspace`, and
  `Papers.arxiv_2205_15384.exists_rational_eigenlines_of_isProperSymmetry_order_two`: algebraic
  invariants and rational eigenline decomposition (Lemma 4).

## Source correspondence

* Section 3, lines 350–503:
  Lemma 1, Lemma 2, Corollary 1,
  Equations (2)–(3),
  Lemma 3, Corollary 2, and
  Lemma 4.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Canonical permutations in `S₄` and decidable derangement classification -/

/-- The canonical double transposition `(1, 2)(3, 4)` (`0 ↔ 1`, `2 ↔ 3`) on `Fin 4`
(Lemma 2, ). -/
def permTwoTwo : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- Unfolding lemma for `permTwoTwo`. -/
theorem permTwoTwo_def : permTwoTwo = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  rfl

/-- The double transposition `(1, 3)(2, 4)` (`0 ↔ 2`, `1 ↔ 3`) on `Fin 4`, matching the block
form of Equation (3). -/
def permSwapPairs : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- Unfolding lemma for `permSwapPairs`. -/
theorem permSwapPairs_def : permSwapPairs = Equiv.swap 0 2 * Equiv.swap 1 3 := by
  rfl

/-- The canonical `4`-cycle `(1, 2, 3, 4)` (`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`) on `Fin 4`
(Lemma 2, , and Equation (2), ). -/
def permFourCycle : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1

/-- Unfolding lemma for `permFourCycle`. -/
theorem permFourCycle_def :
    permFourCycle = Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 := by
  rfl

/-- Action of `permTwoTwo` on `0`. -/
@[simp] theorem permTwoTwo_zero : permTwoTwo 0 = 1 := by decide
/-- Action of `permTwoTwo` on `1`. -/
@[simp] theorem permTwoTwo_one : permTwoTwo 1 = 0 := by decide
/-- Action of `permTwoTwo` on `2`. -/
@[simp] theorem permTwoTwo_two : permTwoTwo 2 = 3 := by decide
/-- Action of `permTwoTwo` on `3`. -/
@[simp] theorem permTwoTwo_three : permTwoTwo 3 = 2 := by decide

/-- Action of `permSwapPairs` on `0`. -/
@[simp] theorem permSwapPairs_zero : permSwapPairs 0 = 2 := by decide
/-- Action of `permSwapPairs` on `1`. -/
@[simp] theorem permSwapPairs_one : permSwapPairs 1 = 3 := by decide
/-- Action of `permSwapPairs` on `2`. -/
@[simp] theorem permSwapPairs_two : permSwapPairs 2 = 0 := by decide
/-- Action of `permSwapPairs` on `3`. -/
@[simp] theorem permSwapPairs_three : permSwapPairs 3 = 1 := by decide

/-- Action of `permFourCycle` on `0`. -/
@[simp] theorem permFourCycle_zero : permFourCycle 0 = 1 := by decide
/-- Action of `permFourCycle` on `1`. -/
@[simp] theorem permFourCycle_one : permFourCycle 1 = 2 := by decide
/-- Action of `permFourCycle` on `2`. -/
@[simp] theorem permFourCycle_two : permFourCycle 2 = 3 := by decide
/-- Action of `permFourCycle` on `3`. -/
@[simp] theorem permFourCycle_three : permFourCycle 3 = 0 := by decide

private theorem derangement_fin_four_conj :
    ∀ σ : Equiv.Perm (Fin 4), (∀ i : Fin 4, σ i ≠ i) →
      ∃ τ : Equiv.Perm (Fin 4),
        τ⁻¹ * σ * τ = permTwoTwo ∨ τ⁻¹ * σ * τ = permFourCycle := by
  decide

private theorem derangement_fin_four_conj_swapPairs :
    ∀ σ : Equiv.Perm (Fin 4), (∀ i : Fin 4, σ i ≠ i) →
      ∃ τ : Equiv.Perm (Fin 4),
        τ⁻¹ * σ * τ = permSwapPairs ∨ τ⁻¹ * σ * τ = permFourCycle := by
  decide

private theorem permTwoTwo_sq : permTwoTwo ^ 2 = 1 := by decide
private theorem permTwoTwo_ne_one : permTwoTwo ≠ 1 := by decide
private theorem permSwapPairs_sq : permSwapPairs ^ 2 = 1 := by decide
private theorem permSwapPairs_ne_one : permSwapPairs ≠ 1 := by decide
private theorem permFourCycle_pow_four : permFourCycle ^ 4 = 1 := by decide
private theorem permFourCycle_ne_one : permFourCycle ≠ 1 := by decide
private theorem permFourCycle_sq_eq : permFourCycle ^ 2 = permSwapPairs := by decide
private theorem permFourCycle_cube_ne_one : permFourCycle ^ 3 ≠ 1 := by decide

noncomputable section

/-! ### Lemma 1: irrationality of eigenvalues of nontrivial symmetries -/

/-- General line-indexed form of Lemma 1: if `G ∈ symGroup l` is
distinct from `±Iₙ` and scales a nonzero vector `v ∈ l i₀` by `μ`, then `μ ∉ ℚ`. -/
theorem not_mem_rat_of_eigenvalue_symGroup_line {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symGroup l)
    (hG_ne : G ≠ 1 ∧ G ≠ -1) {i₀ : Fin n} {v : Fin n → ℝ} (hv : v ∈ l i₀) (hv_ne : v ≠ 0)
    {μ : ℝ} (hGv : glLinearEquiv G v = μ • v) :
    ¬ ∃ q : ℚ, (q : ℝ) = μ := by
  have hGv_ne : glLinearEquiv G v ≠ 0 := (glLinearEquiv G).map_ne_zero_iff.mpr hv_ne
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hGv_ne (by rw [hGv, h0, zero_smul])
  have hmap_mem : v ∈ l (permOfSym hl ⟨G, hG⟩ i₀) := by
    have h1 : glLinearEquiv G v ∈ l (permOfSym hl ⟨G, hG⟩ i₀) := by
      rw [← map_eq_apply_permOfSym hl ⟨G, hG⟩ i₀]
      exact Submodule.mem_map_of_mem hv
    have h2 := Submodule.smul_mem (l (permOfSym hl ⟨G, hG⟩ i₀)) μ⁻¹ h1
    rwa [hGv, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
  exact rational_eigen_ne (pos_of_isHyperbolicGL hl.choose_spec.1) hl hG_ne
    (permOfSym hl ⟨G, hG⟩ i₀) hmap_mem hv_ne hGv

/-- Lemma 1: if `G ∈ Sym_ℤ(CF(l))` is distinct from `±Iₙ` and scales a
nonzero vector `v ∈ l 0` by `μ`, then `μ` is irrational (`μ ∉ ℚ`). -/
theorem not_mem_rat_of_eigenvalue_symGroup {n : ℕ} [NeZero n]
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symGroup l)
    (hG_ne : G ≠ 1 ∧ G ≠ -1) {v : Fin n → ℝ} (hv : v ∈ l 0) (hv_ne : v ≠ 0)
    {μ : ℝ} (hGv : glLinearEquiv G v = μ • v) :
    ¬ ∃ q : ℚ, (q : ℝ) = μ :=
  not_mem_rat_of_eigenvalue_symGroup_line hl hG hG_ne hv hv_ne hGv

/-! ### Galois equivariance, derangements, and Lemma 2 -/

/-- Equivariance of `permOfSym` under permuting the subspace indices `l ↦ l ∘ τ`. -/
theorem permOfSym_comp_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : symGroup l) (τ : Equiv.Perm (Fin n)) :
    permOfSym ((isAlgebraicCF_comp_perm_iff l τ).mpr hl)
      ⟨G.1, (symGroup_comp_perm l τ).symm ▸ G.2⟩ =
      τ⁻¹ * permOfSym hl G * τ := by
  apply permOfSym_eq_of_forall_map_eq
  intro i
  change Submodule.map (glLinearEquiv G.1).toLinearMap (l (τ i)) =
    l (τ ((τ⁻¹ * permOfSym hl G * τ) i))
  rw [map_eq_apply_permOfSym hl G (τ i)]
  simp [Equiv.Perm.mul_apply]

/-- Galois equivariance of `symGroup l`: if a symmetry `G ∈ symGroup l` fixes even a single
eigenline `l i₀` (`permOfSym hl G i₀ = i₀`), then it fixes every eigenline (`permOfSym hl G = 1`,
so `G` is a Dirichlet symmetry). -/
theorem permOfSym_eq_one_of_apply_eq {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    (G : symGroup l) {i₀ : Fin n} (hi₀ : permOfSym hl G i₀ = i₀) :
    permOfSym hl G = 1 := by
  have hl_orig := hl
  rcases hl with ⟨A, hA, hAl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (pos_of_isHyperbolicGL hA).ne'
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let l' : Fin (m + 1) → Submodule ℝ (Fin (m + 1) → ℝ) := l ∘ τ
  have hAl' : IsEigenspaceFamily A l' := hAl.comp_perm τ
  have hl'_dim : ∀ j, Module.finrank ℝ (l' j) = 1 :=
    (isSpanningLineFamily_iff.mp (isEigenspaceFamily_iff.mp hAl').1).1
  obtain ⟨α, hα_mem, _⟩ := existsUnique_cons_one_mem_line hA hAl' 0
  obtain ⟨_, _, _, _, ⟨σ, hσ0, hσ_line⟩⟩ := eigenbasis_of_isHyperbolicGL hA hAl' hα_mem
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α)
  let bK : Fin (m + 1) → K :=
    Fin.cons 1 (fun k ↦ ⟨α k, IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩⟩)
  let v : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun j s ↦ σ j (bK s)
  have hv_cons : ∀ j : Fin (m + 1),
      v j = Fin.cons (1 : ℝ)
        (fun k ↦ σ j ⟨α k, IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩⟩) := by
    intro j
    ext s
    exact Fin.cases (map_one (σ j)) (fun _ ↦ rfl) s
  have hv_line : ∀ j : Fin (m + 1), l' j = Submodule.span ℝ {v j} := fun j ↦ by
    rw [hv_cons j]; exact hσ_line j
  have hv0_eq : ∀ s : Fin (m + 1), v 0 s = (bK s : ℝ) := fun s ↦ by
    change σ 0 (bK s) = (bK s : ℝ); rw [hσ0]; rfl
  have hmap0 : Submodule.map (glLinearEquiv G.1).toLinearMap (l' 0) = l' 0 := by
    change Submodule.map (glLinearEquiv G.1).toLinearMap (l (τ 0)) = l (τ 0)
    rw [Equiv.swap_apply_left 0 i₀, map_eq_apply_permOfSym hl_orig G i₀, hi₀]
  have hGv0_mem : glLinearEquiv G.1 (v 0) ∈ Submodule.span ℝ {v 0} := by
    rw [← hv_line 0, ← hmap0]
    exact Submodule.mem_map_of_mem (hv_line 0 ▸ Submodule.subset_span rfl)
  rw [Submodule.mem_span_singleton] at hGv0_mem
  rcases hGv0_mem with ⟨μ, hμ_smul⟩
  have hGv0 : glLinearEquiv G.1 (v 0) = μ • v 0 := hμ_smul.symm
  let μK : K := ∑ r : Fin (m + 1), (G.1.1 0 r : K) * bK r
  have hμ_eq : (μK : ℝ) = μ := by
    have h0 := congr_fun hGv0 0
    rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct] at h0
    have hv00 : v 0 0 = 1 := by rw [hv_cons 0]; rfl
    rw [Pi.smul_apply, hv00, smul_eq_mul, mul_one] at h0
    calc (μK : ℝ) = ∑ r : Fin (m + 1), ((G.1.1 0 r : ℤ) : ℝ) * (bK r : ℝ) := by simp [μK]
      _ = ∑ r : Fin (m + 1), ((G.1.1 0 r : ℤ) : ℝ) * v 0 r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hv0_eq r]
      _ = μ := h0
  have hrelK : ∀ s : Fin (m + 1),
      ∑ r : Fin (m + 1), (G.1.1 s r : K) * bK r = μK * bK s := by
    intro s
    apply K.val.injective
    have hs := congr_fun hGv0 s
    rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hμ_eq,
      hv0_eq s] at hs
    calc K.val (∑ r : Fin (m + 1), (G.1.1 s r : K) * bK r)
        = ∑ r : Fin (m + 1), ((G.1.1 s r : ℤ) : ℝ) * v 0 r := by simp [hv0_eq]
      _ = (μK : ℝ) * (bK s : ℝ) := hs
      _ = K.val (μK * bK s) := by simp
  have hmap_l' : ∀ j : Fin (m + 1),
      Submodule.map (glLinearEquiv G.1).toLinearMap (l' j) = l' j := by
    intro j
    have hGvj : glLinearEquiv G.1 (v j) = (σ j μK) • v j := by
      ext s
      have hs := congr_arg (σ j) (hrelK s)
      rw [map_sum, map_mul] at hs
      rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      calc ∑ r : Fin (m + 1), ((G.1.1 s r : ℤ) : ℝ) * v j r
          = ∑ r : Fin (m + 1), σ j ((G.1.1 s r : K) * bK r) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, map_intCast]
        _ = σ j μK * v j s := hs
    have hvj_ne : v j ≠ 0 := fun h0 ↦ by
      have h00 := congr_fun h0 0; rw [hv_cons j] at h00; exact one_ne_zero h00
    have hGvj_ne : glLinearEquiv G.1 (v j) ≠ 0 :=
      (glLinearEquiv G.1).map_ne_zero_iff.mpr hvj_ne
    have hGvj_mem : glLinearEquiv G.1 (v j) ∈ l' j := by
      rw [hv_line j, hGvj]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hmap_span : Submodule.map (glLinearEquiv G.1).toLinearMap (l' j) =
        Submodule.span ℝ {glLinearEquiv G.1 (v j)} := by
      rw [hv_line j, Submodule.map_span, Set.image_singleton]; rfl
    rw [hmap_span]
    exact span_singleton_eq_of_finrank_eq_one (hl'_dim j) hGvj_mem hGvj_ne
  apply permOfSym_eq_of_forall_map_eq hl_orig G
  intro i
  simpa [l', τ] using hmap_l' (τ.symm i)

/-- Every palindromic symmetry `G` of an algebraic continued fraction acts without fixed points on
the eigenlines `l 0, …, l (n - 1)`. -/
theorem permOfSym_apply_ne_self_of_isPalindromicSymmetry {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : IsPalindromicSymmetry hl G)
    (i : Fin n) :
    permOfSym hl ⟨G, hG.1⟩ i ≠ i := by
  intro hfix
  exact hG.2 ⟨hG.1, permOfSym_eq_one_of_apply_eq hl ⟨G, hG.1⟩ hfix⟩

/-- Lemma 2, conjugation form: for any palindromic symmetry `G` of an algebraic
3-dimensional continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃`, `σ_G` is conjugate in `S₄` to
`permTwoTwo` (`(1, 2)(3, 4)`) or `permFourCycle` (`(1, 2, 3, 4)`). -/
theorem exists_perm_conj_permOfSym_four
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G) :
    ∃ τ : Equiv.Perm (Fin 4),
      τ⁻¹ * permOfSym hl ⟨G, hG.1⟩ * τ = permTwoTwo ∨
        τ⁻¹ * permOfSym hl ⟨G, hG.1⟩ * τ = permFourCycle :=
  derangement_fin_four_conj (permOfSym hl ⟨G, hG.1⟩)
    (permOfSym_apply_ne_self_of_isPalindromicSymmetry hl hG)

/-- Lemma 2, subspace-renumbering form: for any palindromic symmetry `G` of
`CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃`, there exists a renumbering `l ∘ τ` of the four subspaces under which
`σ_G` equals `(1, 2)(3, 4)` (`permTwoTwo`) or `(1, 2, 3, 4)` (`permFourCycle`). -/
theorem exists_renumbering_permOfSym_four
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G) :
    ∃ τ : Equiv.Perm (Fin 4),
      permOfSym ((isAlgebraicCF_comp_perm_iff l τ).mpr hl)
        ⟨G, (symGroup_comp_perm l τ).symm ▸ hG.1⟩ = permTwoTwo ∨
      permOfSym ((isAlgebraicCF_comp_perm_iff l τ).mpr hl)
        ⟨G, (symGroup_comp_perm l τ).symm ▸ hG.1⟩ = permFourCycle := by
  obtain ⟨τ, hτ⟩ := exists_perm_conj_permOfSym_four hl hG
  refine ⟨τ, ?_⟩
  rwa [permOfSym_comp_perm hl ⟨G, hG.1⟩ τ]

private theorem orderOf_permTwoTwo : orderOf permTwoTwo = 2 :=
  orderOf_eq_prime permTwoTwo_sq permTwoTwo_ne_one

private theorem orderOf_permFourCycle : orderOf permFourCycle = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨permFourCycle_pow_four, fun m hm_lt hm_pos ↦ ?_⟩
  interval_cases m
  · simpa using permFourCycle_ne_one
  · rw [permFourCycle_sq_eq]; exact permSwapPairs_ne_one
  · exact permFourCycle_cube_ne_one

private theorem orderOf_conj_perm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    orderOf (τ⁻¹ * σ * τ) = orderOf σ := by
  simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj τ⁻¹) σ

/-- For any palindromic symmetry `G` in dimension `4`, the induced permutation `σ_G` has order `2`
or `4` (Lemma 2, ). -/
theorem orderOf_permOfSym_eq_two_or_four
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G) :
    orderOf (permOfSym hl ⟨G, hG.1⟩) = 2 ∨ orderOf (permOfSym hl ⟨G, hG.1⟩) = 4 := by
  obtain ⟨τ, h2 | h4⟩ := exists_perm_conj_permOfSym_four hl hG
  · left; rw [← orderOf_conj_perm (permOfSym hl ⟨G, hG.1⟩) τ, h2, orderOf_permTwoTwo]
  · right; rw [← orderOf_conj_perm (permOfSym hl ⟨G, hG.1⟩) τ, h4, orderOf_permFourCycle]

/-! ### Corollary 1: reduction to order-2 palindromic symmetries -/

/-- For a symmetry `G ∈ symGroup l` in dimension `4`, `reducedPalindromicSym hl G hG` equals
`G ^ 2` when `ord(σ_G) = 4` and `G` otherwise (Corollary 1, ). -/
def reducedPalindromicSym {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hG : G ∈ symGroup l) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  if orderOf (permOfSym hl ⟨G, hG⟩) = 4 then G ^ 2 else G

/-- Unfolding lemma for `reducedPalindromicSym`. -/
theorem reducedPalindromicSym_def {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hG : G ∈ symGroup l) :
    reducedPalindromicSym hl G hG =
      if orderOf (permOfSym hl ⟨G, hG⟩) = 4 then G ^ 2 else G := by
  rfl

/-- `reducedPalindromicSym hl G hG` belongs to `symGroup l`. -/
theorem reducedPalindromicSym_mem_symGroup {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hG : G ∈ symGroup l) :
    reducedPalindromicSym hl G hG ∈ symGroup l := by
  rw [reducedPalindromicSym_def]
  split_ifs
  · exact (symGroup l).pow_mem hG 2
  · exact hG

/-- Induced permutation of `reducedPalindromicSym hl G hG`. -/
theorem permOfSym_reducedPalindromicSym {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hG : G ∈ symGroup l) :
    permOfSym hl ⟨reducedPalindromicSym hl G hG, reducedPalindromicSym_mem_symGroup hl G hG⟩ =
      if orderOf (permOfSym hl ⟨G, hG⟩) = 4 then (permOfSym hl ⟨G, hG⟩) ^ 2
      else permOfSym hl ⟨G, hG⟩ := by
  by_cases h4 : orderOf (permOfSym hl ⟨G, hG⟩) = 4
  · have hsub : (⟨reducedPalindromicSym hl G hG, reducedPalindromicSym_mem_symGroup hl G hG⟩ :
        symGroup l) = (⟨G, hG⟩ : symGroup l) ^ 2 := by
      ext1; simp [reducedPalindromicSym_def, h4]
    simp only [h4, ↓reduceIte, hsub]
    exact (permOfSymHom hl).map_pow ⟨G, hG⟩ 2
  · have hsub : (⟨reducedPalindromicSym hl G hG, reducedPalindromicSym_mem_symGroup hl G hG⟩ :
        symGroup l) = ⟨G, hG⟩ := by
      ext1; simp [reducedPalindromicSym_def, h4]
    simp only [h4, ↓reduceIte, hsub]

/-- Corollary 1, permutation order: for any palindromic symmetry `G` in
dimension `4`, `G' = reducedPalindromicSym hl G hG.1` induces a line permutation of order `2`. -/
theorem orderOf_permOfSym_reducedPalindromicSym_eq_two
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G) :
    orderOf (permOfSym hl
      ⟨reducedPalindromicSym hl G hG.1, reducedPalindromicSym_mem_symGroup hl G hG.1⟩) = 2 := by
  rw [permOfSym_reducedPalindromicSym]
  rcases orderOf_permOfSym_eq_two_or_four hl hG with h2 | h4
  · rw [h2]
    simpa using h2
  · simp only [h4, ↓reduceIte, orderOf_pow' _ (by decide : 2 ≠ 0)]
    norm_num

/-- Corollary 1, palindromicity: for any palindromic symmetry `G` in
dimension `4`, `G' = reducedPalindromicSym hl G hG.1` is a palindromic symmetry. -/
theorem isPalindromicSymmetry_reducedPalindromicSym
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G) :
    IsPalindromicSymmetry hl (reducedPalindromicSym hl G hG.1) := by
  rw [isPalindromicSymmetry_iff]
  refine ⟨reducedPalindromicSym_mem_symGroup hl G hG.1, fun h1 ↦ ?_⟩
  have hord := orderOf_permOfSym_reducedPalindromicSym_eq_two hl hG
  rw [h1, orderOf_one] at hord
  omega

/-! ### Lemma 3 & Corollary 2 -/

private theorem repr_ne_zero_of_mem_kleinSail {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {v : Fin n → (Fin n → ℝ)} (hv : ∀ i, v i ∈ l i ∧ v i ≠ 0)
    {C : Set (Fin n → ℝ)} (hC : C ∈ simplicialCones l)
    {x : Fin n → ℝ} (hx : x ∈ kleinSail C) :
    let hl_span := (isEigenspaceFamily_iff.mp hl.choose_spec.2).1
    ∀ i : Fin n, (hl_span.basisOfVectors v hv).repr x i ≠ 0 := by
  intro hl_span i
  have hC_irr : IsIrrationalSimplicialCone C :=
    isIrrationalSimplicialCone_of_eigenspaceFamily hl.choose_spec.1 hl.choose_spec.2 hC
  have hx_int : x ∈ interior C := kleinSail_subset_interior_of_isIrrational hC_irr hx
  rw [mem_simplicialCones_iff] at hC
  rcases hC with ⟨w, hw, rfl⟩
  let bw := hl_span.basisOfVectors w hw
  have hC_eq : simplicialCone w = simplicialCone bw := by
    congr 1; funext j; exact (hl_span.basisOfVectors_apply w hw j).symm
  rw [hC_eq, mem_interior_simplicialCone_iff] at hx_int
  let b := hl_span.basisOfVectors v hv
  have hwi_mem : w i ∈ Submodule.span ℝ {v i} := by
    rw [span_singleton_eq_of_finrank_eq_one ((isSpanningLineFamily_iff.mp hl_span).1 i)
      (hv i).1 (hv i).2]
    exact (hw i).1
  rw [Submodule.mem_span_singleton] at hwi_mem
  rcases hwi_mem with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ (hw i).2 (by rw [← hc, h0, zero_smul])
  have hx_sum := (bw.sum_repr x).symm
  have hbw_repr_i : b.repr (bw i) i = c := by
    have h1 : bw i = c • b i := by
      rw [hl_span.basisOfVectors_apply w hw i, hl_span.basisOfVectors_apply v hv i, ← hc]
    rw [h1, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same]
  have hbw_repr_ne : ∀ j : Fin n, j ≠ i → b.repr (bw j) i = 0 := by
    intro j hj
    have hwj_mem : w j ∈ Submodule.span ℝ {v j} := by
      rw [span_singleton_eq_of_finrank_eq_one ((isSpanningLineFamily_iff.mp hl_span).1 j)
        (hv j).1 (hv j).2]
      exact (hw j).1
    rw [Submodule.mem_span_singleton] at hwj_mem
    rcases hwj_mem with ⟨d, hd⟩
    have h1 : bw j = d • b j := by
      rw [hl_span.basisOfVectors_apply w hw j, hl_span.basisOfVectors_apply v hv j, ← hd]
    rw [h1, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_of_ne hj.symm]
  have hrepr_eq : b.repr x i = bw.repr x i * c := by
    conv_lhs => rw [hx_sum, ← b.coord_apply]
    rw [map_sum]
    simp only [map_smul, b.coord_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [hbw_repr_i]
    · intro j _ hji; rw [hbw_repr_ne j hji, mul_zero]
    · exact fun hi_univ ↦ absurd (Finset.mem_univ i) hi_univ
  rw [hrepr_eq]
  exact mul_ne_zero (hx_int i).ne' hc_ne

private theorem isProperSymmetry_of_fixed_nonzero_comb
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G)
    (v : Fin 4 → (Fin 4 → ℝ)) (hv : ∀ i, v i ∈ l i ∧ v i ≠ 0)
    (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0)
    (hfix : glLinearEquiv G (∑ i : Fin 4, r i • v i) = ∑ i : Fin 4, r i • v i) :
    IsProperSymmetry hl G := by
  let hl_span := (isEigenspaceFamily_iff.mp hl.choose_spec.2).1
  let sgn (t : ℝ) : ℝ := if 0 < t then 1 else -1
  have hsgn_ne : ∀ t : ℝ, sgn t ≠ 0 := fun t ↦ by dsimp [sgn]; split_ifs <;> norm_num
  let v' : Fin 4 → (Fin 4 → ℝ) := fun i ↦ sgn (r i) • v i
  have hv' : ∀ i, v' i ∈ l i ∧ v' i ≠ 0 := fun i ↦
    ⟨Submodule.smul_mem _ _ (hv i).1, smul_ne_zero (hsgn_ne (r i)) (hv i).2⟩
  let b' := hl_span.basisOfVectors v' hv'
  have hb' : ∀ i, b' i = v' i := fun i ↦ hl_span.basisOfVectors_apply v' hv' i
  have hsum_eq : (∑ i : Fin 4, r i • v i) = ∑ i : Fin 4, |r i| • b' i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb' i]
    dsimp [v', sgn]
    rw [smul_smul]
    congr 1
    split_ifs with hpos
    · rw [abs_of_pos hpos, mul_one]
    · have hneg : r i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hr i)
      rw [abs_of_neg hneg, mul_neg_one, neg_neg]
  refine (isProperSymmetry_iff hl G).mpr
    ⟨hG, exists_fixed_point_on_sail_of_eigenvec_one (by decide) hl hG.1 hfix
      ⟨b', fun i ↦ (hb' i).symm ▸ (hv' i).1, fun i ↦ ?_⟩⟩
  rw [hsum_eq, congr_fun (b'.repr_sum_self fun j ↦ |r j|) i]
  exact abs_pos.mpr (hr i)

/-- Lemma 3: if `G` is a palindromic symmetry of `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃`
whose matrix in a basis `(v₀, v₁, v₂, v₃)` (`vᵢ ∈ lᵢ \ {0}`) has the order-`2` block form `(3)`,
then `G` is a proper symmetry if and only if
`μ₁ * μ₃ = 1 ∧ μ₂ * μ₄ = 1`. -/
theorem isProperSymmetry_iff_mul_eq_one_of_swap_matrix
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G)
    (v : Fin 4 → (Fin 4 → ℝ)) (hv : ∀ i, v i ∈ l i ∧ v i ≠ 0)
    {μ₁ μ₂ μ₃ μ₄ : ℝ}
    (hG0 : glLinearEquiv G (v 0) = μ₃ • v 2)
    (hG1 : glLinearEquiv G (v 1) = μ₄ • v 3)
    (hG2 : glLinearEquiv G (v 2) = μ₁ • v 0)
    (hG3 : glLinearEquiv G (v 3) = μ₂ • v 1) :
    IsProperSymmetry hl G ↔ μ₁ * μ₃ = 1 ∧ μ₂ * μ₄ = 1 := by
  let hl_span := (isEigenspaceFamily_iff.mp hl.choose_spec.2).1
  let b := hl_span.basisOfVectors v hv
  have hb : ∀ i, b i = v i := fun i ↦ hl_span.basisOfVectors_apply v hv i
  constructor
  · rintro ⟨_, C, hC, x, hx_sail, hx_fix⟩
    have hc_ne : ∀ i, b.repr x i ≠ 0 := repr_ne_zero_of_mem_kleinSail hl hv hC hx_sail
    have hx_sum : x =
        b.repr x 0 • v 0 + b.repr x 1 • v 1 + b.repr x 2 • v 2 + b.repr x 3 • v 3 := by
      have hs := (b.sum_repr x).symm
      rw [Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3] at hs
      simpa [add_assoc] using hs
    have hGx : glLinearEquiv G x =
        (b.repr x 2 * μ₁) • b 0 + (b.repr x 3 * μ₂) • b 1 +
          (b.repr x 0 * μ₃) • b 2 + (b.repr x 1 * μ₄) • b 3 := by
      conv_lhs => rw [hx_sum]
      simp only [map_add, map_smul, hG0, hG1, hG2, hG3, smul_smul, hb]
      abel
    have hcomb : (b.repr x 2 * μ₁) • b 0 + (b.repr x 3 * μ₂) • b 1 +
          (b.repr x 0 * μ₃) • b 2 + (b.repr x 1 * μ₄) • b 3 =
        b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 + b.repr x 3 • b 3 := by
      rw [← hGx, hx_fix]; simpa [hb] using hx_sum
    have h0 : b.repr x 2 * μ₁ = b.repr x 0 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 0) hcomb
    have h1 : b.repr x 3 * μ₂ = b.repr x 1 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 1) hcomb
    have h2 : b.repr x 0 * μ₃ = b.repr x 2 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 2) hcomb
    have h3 : b.repr x 1 * μ₄ = b.repr x 3 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 3) hcomb
    refine ⟨mul_left_cancel₀ (hc_ne 0) ?_, mul_left_cancel₀ (hc_ne 1) ?_⟩
    · calc b.repr x 0 * (μ₁ * μ₃) = (b.repr x 0 * μ₃) * μ₁ := by ring
        _ = b.repr x 2 * μ₁ := by rw [h2]
        _ = b.repr x 0 * 1 := by rw [h0, mul_one]
    · calc b.repr x 1 * (μ₂ * μ₄) = (b.repr x 1 * μ₄) * μ₂ := by ring
        _ = b.repr x 3 * μ₂ := by rw [h3]
        _ = b.repr x 1 * 1 := by rw [h1, mul_one]
  · rintro ⟨h13, h24⟩
    refine isProperSymmetry_of_fixed_nonzero_comb hl hG v hv ![1, 1, μ₃, μ₄] ?_ ?_
    · intro i
      fin_cases i <;> dsimp
      · exact one_ne_zero
      · exact one_ne_zero
      · exact right_ne_zero_of_mul_eq_one h13
      · exact right_ne_zero_of_mul_eq_one h24
    · rw [Fin.sum_univ_four]
      dsimp
      rw [one_smul, one_smul, map_add, map_add, map_add, map_smul, map_smul,
        hG0, hG1, hG2, hG3, smul_smul, smul_smul,
        mul_comm μ₃ μ₁, h13, mul_comm μ₄ μ₂, h24, one_smul, one_smul]
      abel

/-- `4`-cycle companion to Lemma 3 (Equation (2), , lines 439–440): if `G`
is a palindromic symmetry of `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` whose matrix in `(v₀, v₁, v₂, v₃)` has the
`4`-cycle form `(2)`, then `G` is proper if and only if `μ₁ * μ₂ * μ₃ * μ₄ = 1`. -/
theorem isProperSymmetry_iff_prod_eq_one_of_fourCycle_matrix
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G)
    (v : Fin 4 → (Fin 4 → ℝ)) (hv : ∀ i, v i ∈ l i ∧ v i ≠ 0)
    {μ₁ μ₂ μ₃ μ₄ : ℝ}
    (hG0 : glLinearEquiv G (v 0) = μ₂ • v 1)
    (hG1 : glLinearEquiv G (v 1) = μ₃ • v 2)
    (hG2 : glLinearEquiv G (v 2) = μ₄ • v 3)
    (hG3 : glLinearEquiv G (v 3) = μ₁ • v 0) :
    IsProperSymmetry hl G ↔ μ₁ * μ₂ * μ₃ * μ₄ = 1 := by
  let hl_span := (isEigenspaceFamily_iff.mp hl.choose_spec.2).1
  let b := hl_span.basisOfVectors v hv
  have hb : ∀ i, b i = v i := fun i ↦ hl_span.basisOfVectors_apply v hv i
  constructor
  · rintro ⟨_, C, hC, x, hx_sail, hx_fix⟩
    have hc_ne : ∀ i, b.repr x i ≠ 0 := repr_ne_zero_of_mem_kleinSail hl hv hC hx_sail
    have hx_sum : x =
        b.repr x 0 • v 0 + b.repr x 1 • v 1 + b.repr x 2 • v 2 + b.repr x 3 • v 3 := by
      have hs := (b.sum_repr x).symm
      rw [Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3] at hs
      simpa [add_assoc] using hs
    have hGx : glLinearEquiv G x =
        (b.repr x 3 * μ₁) • b 0 + (b.repr x 0 * μ₂) • b 1 +
          (b.repr x 1 * μ₃) • b 2 + (b.repr x 2 * μ₄) • b 3 := by
      conv_lhs => rw [hx_sum]
      simp only [map_add, map_smul, hG0, hG1, hG2, hG3, smul_smul, hb]
      abel
    have hcomb : (b.repr x 3 * μ₁) • b 0 + (b.repr x 0 * μ₂) • b 1 +
          (b.repr x 1 * μ₃) • b 2 + (b.repr x 2 * μ₄) • b 3 =
        b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 + b.repr x 3 • b 3 := by
      rw [← hGx, hx_fix]; simpa [hb] using hx_sum
    have h0 : b.repr x 3 * μ₁ = b.repr x 0 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 0) hcomb
    have h1 : b.repr x 0 * μ₂ = b.repr x 1 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 1) hcomb
    have h2 : b.repr x 1 * μ₃ = b.repr x 2 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 2) hcomb
    have h3 : b.repr x 2 * μ₄ = b.repr x 3 := by
      simpa [b.repr_self] using congr_arg (fun y ↦ b.repr y 3) hcomb
    refine mul_left_cancel₀ (hc_ne 0) ?_
    calc b.repr x 0 * (μ₁ * μ₂ * μ₃ * μ₄) = (((b.repr x 0 * μ₂) * μ₃) * μ₄) * μ₁ := by ring
      _ = b.repr x 3 * μ₁ := by rw [h1, h2, h3]
      _ = b.repr x 0 * 1 := by rw [h0, mul_one]
  · intro hprod
    refine isProperSymmetry_of_fixed_nonzero_comb hl hG v hv
      ![1, μ₂, μ₂ * μ₃, μ₂ * μ₃ * μ₄] ?_ ?_
    · intro i
      fin_cases i <;> dsimp
      · exact one_ne_zero
      · exact fun h0 ↦ by simp [h0] at hprod
      · intro h0
        have : μ₁ * (μ₂ * μ₃) * μ₄ = 1 := by linarith
        simp [h0] at this
      · intro h0
        have : μ₁ * (μ₂ * μ₃ * μ₄) = 1 := by linarith
        simp [h0] at this
    · rw [Fin.sum_univ_four]
      dsimp
      rw [one_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        hG0, hG1, hG2, hG3, smul_smul, smul_smul, smul_smul]
      have h1 : (μ₂ * μ₃ * μ₄) * μ₁ = 1 := by linarith
      rw [h1, one_smul]
      abel

/-- `IsPalindromicSymmetry` is invariant under permuting the subspace indices `l ↦ l ∘ τ`. -/
theorem isPalindromicSymmetry_comp_perm_iff {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    (τ : Equiv.Perm (Fin n)) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsPalindromicSymmetry ((isAlgebraicCF_comp_perm_iff l τ).mpr hl) G ↔
      IsPalindromicSymmetry hl G := by
  have hdir :
      IsDirichletSymmetry ((isAlgebraicCF_comp_perm_iff l τ).mpr hl) G ↔
        IsDirichletSymmetry hl G := by
    rw [isDirichletSymmetry_iff, isDirichletSymmetry_iff, symGroup_comp_perm]
    refine and_congr Iff.rfl ⟨fun h i ↦ ?_, fun h i ↦ h (τ i)⟩
    simpa using h (τ.symm i)
  rw [isPalindromicSymmetry_def, isPalindromicSymmetry_def, symGroup_comp_perm, hdir]

/-- `IsProperSymmetry` is invariant under permuting the subspace indices `l ↦ l ∘ τ`. -/
theorem isProperSymmetry_comp_perm_iff {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    (τ : Equiv.Perm (Fin n)) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperSymmetry ((isAlgebraicCF_comp_perm_iff l τ).mpr hl) G ↔
      IsProperSymmetry hl G := by
  rw [isProperSymmetry_iff, isProperSymmetry_iff, isPalindromicSymmetry_comp_perm_iff,
    continuedFraction_comp_perm]

/-- Corollary 2: a palindromic symmetry `G` of `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃`
is proper if and only if its order-`2` reduction `G' = reducedPalindromicSym hl G hG.1` is
proper. -/
theorem isProperSymmetry_iff_reducedPalindromicSym
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry hl G) :
    IsProperSymmetry hl G ↔
      IsProperSymmetry hl (reducedPalindromicSym hl G hG.1) := by
  by_cases h4 : orderOf (permOfSym hl ⟨G, hG.1⟩) = 4
  · have hred : reducedPalindromicSym hl G hG.1 = G ^ 2 := by
      rw [reducedPalindromicSym_def]; simp only [h4, ↓reduceIte]
    have hG2_pal : IsPalindromicSymmetry hl (G ^ 2) :=
      hred ▸ isPalindromicSymmetry_reducedPalindromicSym hl hG
    rw [hred]
    obtain ⟨τ, hτ⟩ := exists_perm_conj_permOfSym_four hl hG
    have hτ4 : τ⁻¹ * permOfSym hl ⟨G, hG.1⟩ * τ = permFourCycle := by
      rcases hτ with hτ2 | hτ4
      · exfalso
        have hord := orderOf_conj_perm (permOfSym hl ⟨G, hG.1⟩) τ
        rw [hτ2, orderOf_permTwoTwo, h4] at hord
        omega
      · exact hτ4
    let hl' := (isAlgebraicCF_comp_perm_iff l τ).mpr hl
    have hG'_pal : IsPalindromicSymmetry hl' G :=
      (isPalindromicSymmetry_comp_perm_iff hl τ G).mpr hG
    have hG2'_pal : IsPalindromicSymmetry hl' (G ^ 2) :=
      (isPalindromicSymmetry_comp_perm_iff hl τ (G ^ 2)).mpr hG2_pal
    have hperm_l' : permOfSym hl' ⟨G, hG'_pal.1⟩ = permFourCycle :=
      (permOfSym_comp_perm hl ⟨G, hG.1⟩ τ).trans hτ4
    let hl'_span := (isEigenspaceFamily_iff.mp hl'.choose_spec.2).1
    choose v hv using hl'_span.exists_ne_zero_mem
    let b := hl'_span.basisOfVectors v hv
    have hb_mem : ∀ i, b i ∈ (l ∘ τ) i := fun i ↦ by
      rw [hl'_span.basisOfVectors_apply v hv i]; exact (hv i).1
    have hb_pair : ∀ i, b i ∈ (l ∘ τ) i ∧ b i ≠ 0 := fun i ↦ ⟨hb_mem i, b.ne_zero i⟩
    obtain ⟨μ₂, _, hG0⟩ := prod_ne_zero_of_isAlgebraicCF hl' hG'_pal.1 b hb_mem 0
    obtain ⟨μ₃, _, hG1⟩ := prod_ne_zero_of_isAlgebraicCF hl' hG'_pal.1 b hb_mem 1
    obtain ⟨μ₄, _, hG2⟩ := prod_ne_zero_of_isAlgebraicCF hl' hG'_pal.1 b hb_mem 2
    obtain ⟨μ₁, _, hG3⟩ := prod_ne_zero_of_isAlgebraicCF hl' hG'_pal.1 b hb_mem 3
    rw [hperm_l', permFourCycle_zero] at hG0
    rw [hperm_l', permFourCycle_one] at hG1
    rw [hperm_l', permFourCycle_two] at hG2
    rw [hperm_l', permFourCycle_three] at hG3
    have hG2_0 : glLinearEquiv (G ^ 2) (b 0) = (μ₂ * μ₃) • b 2 := by
      rw [sq, glLinearEquiv_mul_apply, hG0, map_smul, hG1, smul_smul]
    have hG2_1 : glLinearEquiv (G ^ 2) (b 1) = (μ₃ * μ₄) • b 3 := by
      rw [sq, glLinearEquiv_mul_apply, hG1, map_smul, hG2, smul_smul]
    have hG2_2 : glLinearEquiv (G ^ 2) (b 2) = (μ₄ * μ₁) • b 0 := by
      rw [sq, glLinearEquiv_mul_apply, hG2, map_smul, hG3, smul_smul]
    have hG2_3 : glLinearEquiv (G ^ 2) (b 3) = (μ₁ * μ₂) • b 1 := by
      rw [sq, glLinearEquiv_mul_apply, hG3, map_smul, hG0, smul_smul]
    rw [← isProperSymmetry_comp_perm_iff hl τ G,
      ← isProperSymmetry_comp_perm_iff hl τ (G ^ 2),
      isProperSymmetry_iff_prod_eq_one_of_fourCycle_matrix hl' hG'_pal b hb_pair
        hG0 hG1 hG2 hG3,
      isProperSymmetry_iff_mul_eq_one_of_swap_matrix hl' hG2'_pal b hb_pair
        hG2_0 hG2_1 hG2_2 hG2_3]
    exact ⟨fun hprod ↦ ⟨by linarith, by linarith⟩, fun ⟨h13, _⟩ ↦ by linarith⟩
  · rw [reducedPalindromicSym_def]
    simp only [h4, ↓reduceIte]

/-! ### Algebraic invariants of order-2 proper symmetries & Lemma 4 -/

private theorem basis_matrix_det_ne_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    (Matrix.of fun i j ↦ b j i).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hu0
  ext j
  have hsum : ∑ k : Fin n, u k • b k = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congr_fun hu i
  exact (Fintype.linearIndependent_iff.mp b.linearIndependent u hsum) j

/-- Every proper symmetry `F` of `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` whose induced line permutation has
order `2` satisfies `F ^ 2 = 1`, `tr(F) = 0`, `det(F) = 1`, and
`χ_F(X) = (X - 1)² (X + 1)²` (Section 3, Lemma 4 proof, lines 486–496). -/
theorem order_two_proper_invariants
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {F : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hF : IsProperSymmetry hl F)
    (hord : orderOf (permOfSym hl ⟨F, hF.1.1⟩) = 2) :
    F ^ 2 = 1 ∧ Matrix.trace F.1 = 0 ∧ F.1.det = 1 ∧
      (F.1.map (Int.cast : ℤ → ℝ)).charpoly =
        (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
  obtain ⟨τ, hτ⟩ := derangement_fin_four_conj_swapPairs (permOfSym hl ⟨F, hF.1.1⟩)
    (permOfSym_apply_ne_self_of_isPalindromicSymmetry hl hF.1)
  have hτ2 : τ⁻¹ * permOfSym hl ⟨F, hF.1.1⟩ * τ = permSwapPairs := by
    rcases hτ with hswap | h4
    · exact hswap
    · exfalso
      have hord' := orderOf_conj_perm (permOfSym hl ⟨F, hF.1.1⟩) τ
      rw [h4, orderOf_permFourCycle, hord] at hord'
      omega
  let hl' := (isAlgebraicCF_comp_perm_iff l τ).mpr hl
  have hF' : IsProperSymmetry hl' F := (isProperSymmetry_comp_perm_iff hl τ F).mpr hF
  have hperm_l' : permOfSym hl' ⟨F, hF'.1.1⟩ = permSwapPairs :=
    (permOfSym_comp_perm hl ⟨F, hF.1.1⟩ τ).trans hτ2
  let hl'_span := (isEigenspaceFamily_iff.mp hl'.choose_spec.2).1
  choose v hv using hl'_span.exists_ne_zero_mem
  let b := hl'_span.basisOfVectors v hv
  have hb_mem : ∀ i, b i ∈ (l ∘ τ) i := fun i ↦ by
    rw [hl'_span.basisOfVectors_apply v hv i]; exact (hv i).1
  have hb_pair : ∀ i, b i ∈ (l ∘ τ) i ∧ b i ≠ 0 := fun i ↦ ⟨hb_mem i, b.ne_zero i⟩
  obtain ⟨μ₃, _, hF0⟩ := prod_ne_zero_of_isAlgebraicCF hl' hF'.1.1 b hb_mem 0
  obtain ⟨μ₄, _, hF1⟩ := prod_ne_zero_of_isAlgebraicCF hl' hF'.1.1 b hb_mem 1
  obtain ⟨μ₁, hμ₁_ne, hF2⟩ := prod_ne_zero_of_isAlgebraicCF hl' hF'.1.1 b hb_mem 2
  obtain ⟨μ₂, hμ₂_ne, hF3⟩ := prod_ne_zero_of_isAlgebraicCF hl' hF'.1.1 b hb_mem 3
  rw [hperm_l', permSwapPairs_zero] at hF0
  rw [hperm_l', permSwapPairs_one] at hF1
  rw [hperm_l', permSwapPairs_two] at hF2
  rw [hperm_l', permSwapPairs_three] at hF3
  obtain ⟨h13, h24⟩ := (isProperSymmetry_iff_mul_eq_one_of_swap_matrix hl' hF'.1 b hb_pair
    hF0 hF1 hF2 hF3).mp hF'
  have hFsq_b : ∀ i : Fin 4, glLinearEquiv (F ^ 2) (b i) = b i := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [sq, glLinearEquiv_mul_apply, hF0, map_smul, hF2, smul_smul, mul_comm, h13, one_smul]
    · rw [sq, glLinearEquiv_mul_apply, hF1, map_smul, hF3, smul_smul, mul_comm, h24, one_smul]
    · rw [sq, glLinearEquiv_mul_apply, hF2, map_smul, hF0, smul_smul, h13, one_smul]
    · rw [sq, glLinearEquiv_mul_apply, hF3, map_smul, hF1, smul_smul, h24, one_smul]
  have hFsq_eq_one : F ^ 2 = 1 := by
    have hlin : (glLinearEquiv (F ^ 2)).toLinearMap = LinearMap.id :=
      b.ext fun i ↦ by simpa using hFsq_b i
    apply Units.ext
    ext i j
    have hij := congr_fun (LinearMap.congr_fun hlin (Pi.single j (1 : ℝ))) i
    change glLinearEquiv (F ^ 2) (Pi.single j (1 : ℝ)) i =
      (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i at hij
    rw [glLinearEquiv_apply, Matrix.mulVec_single_one] at hij
    change (F ^ 2).1 i j = (1 : Matrix (Fin 4) (Fin 4) ℤ) i j
    apply Int.cast_injective (α := ℝ)
    by_cases heq : i = j
    · subst heq; simpa using hij
    · simpa [Matrix.one_apply, heq, Pi.single_apply] using hij
  let e : Fin 4 → (Fin 4 → ℝ) :=
    ![μ₁ • b 0 + b 2, μ₂ • b 1 + b 3, μ₁ • b 0 - b 2, μ₂ • b 1 - b 3]
  have he_span : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    have hb_in : ∀ k : Fin 4, b k ∈ Submodule.span ℝ (Set.range e) := by
      intro k
      have he0 : e 0 ∈ Submodule.span ℝ (Set.range e) := Submodule.subset_span ⟨0, rfl⟩
      have he1 : e 1 ∈ Submodule.span ℝ (Set.range e) := Submodule.subset_span ⟨1, rfl⟩
      have he2 : e 2 ∈ Submodule.span ℝ (Set.range e) := Submodule.subset_span ⟨2, rfl⟩
      have he3 : e 3 ∈ Submodule.span ℝ (Set.range e) := Submodule.subset_span ⟨3, rfl⟩
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have h0 : b 0 = (2 * μ₁)⁻¹ • (e 0 + e 2) := by
          dsimp [e]
          have hsum : (μ₁ • b 0 + b 2) + (μ₁ • b 0 - b 2) = (2 * μ₁) • b 0 := by
            ext r; simp; ring
          rw [hsum, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ₁_ne), one_smul]
        rw [h0]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ he0 he2)
      · have h1 : b 1 = (2 * μ₂)⁻¹ • (e 1 + e 3) := by
          dsimp [e]
          have hsum : (μ₂ • b 1 + b 3) + (μ₂ • b 1 - b 3) = (2 * μ₂) • b 1 := by
            ext r; simp; ring
          rw [hsum, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ₂_ne), one_smul]
        rw [h1]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ he1 he3)
      · have h2 : b 2 = (2 : ℝ)⁻¹ • (e 0 - e 2) := by
          dsimp [e]
          have hsub : (μ₁ • b 0 + b 2) - (μ₁ • b 0 - b 2) = (2 : ℝ) • b 2 := by
            ext r; simp; ring
          rw [hsub, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        rw [h2]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ he0 he2)
      · have h3 : b 3 = (2 : ℝ)⁻¹ • (e 1 - e 3) := by
          dsimp [e]
          have hsub : (μ₂ • b 1 + b 3) - (μ₂ • b 1 - b 3) = (2 : ℝ) • b 3 := by
            ext r; simp; ring
          rw [hsub, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        rw [h3]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ he1 he3)
    intro x _
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hb_in k)
  let be : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    basisOfTopLeSpanOfCardEqFinrank e he_span (by simp)
  have hbe : ∀ j, be j = e j := fun j ↦ by simp [be, coe_basisOfTopLeSpanOfCardEqFinrank]
  let Bmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ be j i
  have hB_det : Bmat.det ≠ 0 := basis_matrix_det_ne_zero be
  let diagSign : Fin 4 → ℝ := ![1, 1, -1, -1]
  let Dmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal diagSign
  let FR : Matrix (Fin 4) (Fin 4) ℝ := F.1.map (Int.cast : ℤ → ℝ)
  have hFe : ∀ j : Fin 4, glLinearEquiv F (be j) = diagSign j • be j := by
    intro j
    rw [hbe j]
    fin_cases j <;> dsimp [e, diagSign]
    · rw [one_smul, map_add, map_smul, hF0, hF2, smul_smul, h13, one_smul]; abel
    · rw [one_smul, map_add, map_smul, hF1, hF3, smul_smul, h24, one_smul]; abel
    · rw [neg_one_smul, map_sub, map_smul, hF0, hF2, smul_smul, h13, one_smul]; abel
    · rw [neg_one_smul, map_sub, map_smul, hF1, hF3, smul_smul, h24, one_smul]; abel
  have hconj : FR * Bmat = Bmat * Dmat := by
    ext i j
    have hi := congr_fun (hFe j) i
    rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    have hlhs : (FR * Bmat) i j = ∑ k : Fin 4, FR i k * be j k := by simp [Bmat, Matrix.mul_apply]
    have hrhs : (Bmat * Dmat) i j = diagSign j * be j i := by simp [Bmat, Dmat, mul_comm]
    rw [hlhs, hrhs]; exact hi
  have hunit : IsUnit Bmat.det := isUnit_iff_ne_zero.mpr hB_det
  have hFR_eq : FR = Bmat * Dmat * Bmat⁻¹ := by
    calc FR = FR * (Bmat * Bmat⁻¹) := by rw [Matrix.mul_nonsing_inv Bmat hunit, Matrix.mul_one]
      _ = (FR * Bmat) * Bmat⁻¹ := (Matrix.mul_assoc FR Bmat Bmat⁻¹).symm
      _ = Bmat * Dmat * Bmat⁻¹ := by rw [hconj]
  have htr : Matrix.trace F.1 = 0 := by
    apply Int.cast_injective (α := ℝ)
    have htr_cast : ((Matrix.trace F.1 : ℤ) : ℝ) = Matrix.trace FR := by simp [FR, Matrix.trace]
    rw [htr_cast, hFR_eq, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul Bmat hunit,
      Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_four]
    norm_num [diagSign]
  have hdet : F.1.det = 1 := by
    apply Int.cast_injective (α := ℝ)
    have hdet_cast : ((F.1.det : ℤ) : ℝ) = FR.det := by
      simpa [FR] using (RingHom.map_det (Int.castRingHom ℝ) F.1)
    have hmul_det := congr_arg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four] at hmul_det
    have hD_det : diagSign 0 * diagSign 1 * diagSign 2 * diagSign 3 = 1 := by norm_num [diagSign]
    rw [hD_det, mul_one] at hmul_det
    have hFR_det : FR.det = 1 := mul_right_cancel₀ hB_det (hmul_det.trans (one_mul Bmat.det).symm)
    simpa using hdet_cast.trans hFR_det
  have hchar : FR.charpoly = (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
    rw [hFR_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Bmat hunit, Matrix.one_mul, Matrix.charpoly_diagonal,
      Fin.prod_univ_four]
    dsimp [diagSign]
    simp only [map_one, map_neg]
    ring
  exact ⟨hFsq_eq_one, htr, hdet, hchar⟩

/-- A real subspace `W ≤ ℝⁿ` is rational if the integer points `ℤⁿ ∩ W` form a `ℤ`-lattice of rank
equal to `dim_ℝ W` (Section 3, Lemma 4, and Section 4, line 601). -/
def IsRationalSubspace {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  Module.finrank ℤ ↥(intLattice n ⊓ W.restrictScalars ℤ) = Module.finrank ℝ W

/-- Unfolding lemma for `IsRationalSubspace`. -/
theorem isRationalSubspace_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    IsRationalSubspace W =
      (Module.finrank ℤ ↥(intLattice n ⊓ W.restrictScalars ℤ) = Module.finrank ℝ W) := by
  rfl

/-- Convert a `ℤ`-basis of `Fin n → ℤ` into a matrix in `GLₙ(ℤ)` whose columns are the basis
vectors. -/
def glOfZBasis {n : ℕ} (bM : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Matrix.GeneralLinearGroup (Fin n) ℤ :=
  let M_mat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ bM j i
  let M_inv : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j k ↦ bM.repr (Pi.single k 1) j
  have hmul1 : M_mat * M_inv = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    have hrepr := congr_fun (bM.sum_repr (Pi.single k (1 : ℤ))) i
    rw [Finset.sum_apply] at hrepr
    calc ∑ j : Fin n, M_mat i j * M_inv j k
        = ∑ j : Fin n, (bM.repr (Pi.single k 1) j • bM j) i :=
          Finset.sum_congr rfl fun j _ ↦ by simp [M_mat, M_inv, mul_comm]
      _ = (Pi.single k (1 : ℤ) : Fin n → ℤ) i := hrepr
      _ = (1 : Matrix (Fin n) (Fin n) ℤ) i k := by
          by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
  have hmul2 : M_inv * M_mat = 1 := by
    ext j m
    rw [Matrix.mul_apply]
    have hvec : bM m = ∑ k : Fin n, bM m k • (Pi.single k 1 : Fin n → ℤ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hrepr := congr_arg (fun w ↦ bM.repr w j) hvec
    rw [bM.repr_self, map_sum] at hrepr
    calc ∑ k : Fin n, M_inv j k * M_mat k m
        = ∑ k : Fin n, (bM.repr (bM m k • Pi.single k 1)) j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          simp [M_mat, M_inv, mul_comm]
      _ = (Finsupp.single m (1 : ℤ)) j := by simpa [Finsupp.sum_fintype] using hrepr.symm
      _ = (1 : Matrix (Fin n) (Fin n) ℤ) j m := by
          by_cases hjm : j = m <;> simp [Matrix.one_apply, hjm]
  ⟨M_mat, M_inv, hmul1, hmul2⟩

/-- Entrywise evaluation of `glOfZBasis bM`. -/
@[simp]
theorem glOfZBasis_apply {n : ℕ} (bM : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i j : Fin n) :
    (glOfZBasis bM).1 i j = bM j i := by
  rfl

private def realBasisOfZBasis {n : ℕ} (bM : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map (glLinearEquiv (glOfZBasis bM)).toLinearEquiv

private theorem realBasisOfZBasis_apply {n : ℕ} (bM : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (j : Fin n) :
    realBasisOfZBasis bM j = intCastVec (bM j) := by
  ext i
  simp [realBasisOfZBasis, Pi.basisFun_apply]

private theorem isRationalSubspace_span_zBasis {n : ℕ}
    (bM : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (j : Fin n) :
    Module.finrank ℝ (Submodule.span ℝ {intCastVec (bM j)}) = 1 ∧
      IsRationalSubspace (Submodule.span ℝ {intCastVec (bM j)}) := by
  let L : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {intCastVec (bM j)}
  have hv_ne : intCastVec (bM j) ≠ 0 := intCastVec_eq_zero_iff.not.mpr (bM.ne_zero j)
  have hdim : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
  refine ⟨hdim, ?_⟩
  rw [IsRationalSubspace, hdim]
  let WZ : Submodule ℤ (Fin n → ℝ) := intLattice n ⊓ L.restrictScalars ℤ
  have hmem0 : intCastVec (bM j) ∈ WZ := ⟨⟨bM j, rfl⟩, Submodule.subset_span rfl⟩
  have hWZ_eq : ∀ x ∈ WZ, ∃ c : ℤ, c • intCastVec (bM j) = x := by
    rintro x ⟨⟨w, rfl⟩, hxL⟩
    change intCastVec w ∈ L at hxL
    rw [Submodule.mem_span_singleton] at hxL
    rcases hxL with ⟨r, hr⟩
    let bR := realBasisOfZBasis bM
    have hw_sum : intCastVec w = ∑ k : Fin n, (bM.repr w k : ℝ) • bR k := by
      have hw := (bM.sum_repr w).symm
      calc intCastVec w = intCastVec (∑ k : Fin n, bM.repr w k • bM k) := by rw [← hw]
        _ = ∑ k : Fin n, (bM.repr w k : ℝ) • bR k := by
          ext i; dsimp [bR]; simp [realBasisOfZBasis_apply, Finset.sum_apply]
    have hr_bR : r • intCastVec (bM j) = r • bR j := by dsimp [bR]; rw [realBasisOfZBasis_apply]
    have heq_repr : ∀ k : Fin n, (bM.repr w k : ℝ) = if j = k then r else 0 := by
      intro k
      have h1 := congr_arg (fun y ↦ bR.repr y k) ((hw_sum.symm.trans hr.symm).trans hr_bR)
      rw [congr_fun (bR.repr_sum_self fun m ↦ (bM.repr w m : ℝ)) k,
        map_smul, bR.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply] at h1
      exact h1
    have hw_single : w = bM.repr w j • bM j := by
      conv_lhs => rw [← bM.sum_repr w]
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        have hk0 : (bM.repr w k : ℝ) = 0 := by simpa [hkj.symm] using heq_repr k
        have hkZ : bM.repr w k = 0 := by exact_mod_cast hk0
        rw [hkZ, zero_smul]
      · exact fun hj_u ↦ absurd (Finset.mem_univ j) hj_u
    refine ⟨bM.repr w j, ?_⟩
    change bM.repr w j • intCastVec (bM j) = intCastVec w
    conv_rhs => rw [hw_single]
    ext i; simp
  let eZ : (Fin 1 → ℤ) ≃ₗ[ℤ] WZ :=
    { toFun := fun f ↦ ⟨f 0 • intCastVec (bM j), Submodule.smul_mem WZ (f 0) hmem0⟩
      map_add' := fun f g ↦ Subtype.ext (add_smul (f 0) (g 0) _)
      map_smul' := fun c f ↦ Subtype.ext (mul_smul c (f 0) _)
      invFun := fun x _ ↦ (hWZ_eq x.1 x.2).choose
      left_inv := fun f ↦ by
        ext k
        fin_cases k
        dsimp only
        let hs := Submodule.smul_mem WZ (f 0) hmem0
        have hspec : (hWZ_eq (f 0 • intCastVec (bM j)) hs).choose • intCastVec (bM j) =
            f 0 • intCastVec (bM j) := (hWZ_eq (f 0 • intCastVec (bM j)) hs).choose_spec
        have hdiff : ((hWZ_eq (f 0 • intCastVec (bM j)) hs).choose - f 0) •
            intCastVec (bM j) = 0 := by rw [sub_smul, hspec, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hv_ne)
      right_inv := fun x ↦ Subtype.ext (hWZ_eq x.1 x.2).choose_spec }
  let bWZ : Module.Basis (Fin 1) ℤ WZ := (Pi.basisFun ℤ (Fin 1)).map eZ
  rw [Module.finrank_eq_card_basis bWZ, Fintype.card_fin]

/-- For any `4 × 4` integer involution `M` (`M * M = 1`) of trace `0`, `ker_ℤ(M - I)` has rank `2`
and admits a `ℤ`-basis of `ℤ⁴` whose first two vectors are fixed by `M`. -/
theorem exists_zBasis_ker_sub_one_of_sq_eq_one_trace_zero
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hM_sq : M * M = 1) (htr : Matrix.trace M = 0) :
    ∃ bM : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ),
      M *ᵥ bM 0 = bM 0 ∧ M *ᵥ bM 1 = bM 1 := by
  let N_pos : Submodule ℤ (Fin 4 → ℤ) := LinearMap.ker (Matrix.mulVecLin (M - 1))
  let N_neg : Submodule ℤ (Fin 4 → ℤ) := LinearMap.ker (Matrix.mulVecLin (M + 1))
  obtain ⟨n_pos, snf_pos⟩ := N_pos.smithNormalForm (Pi.basisFun ℤ (Fin 4))
  obtain ⟨n_neg, snf_neg⟩ := N_neg.smithNormalForm (Pi.basisFun ℤ (Fin 4))
  have hpos_fix : ∀ i : Fin n_pos, M *ᵥ snf_pos.bM (snf_pos.f i) = snf_pos.bM (snf_pos.f i) := by
    intro i
    have hai_ne : snf_pos.a i ≠ 0 := fun h0 ↦
      snf_pos.bN.ne_zero i (Subtype.ext (by rw [snf_pos.snf i, h0, zero_smul, Submodule.coe_zero]))
    have hker : (M - 1) *ᵥ (snf_pos.bN i : Fin 4 → ℤ) = 0 :=
      LinearMap.mem_ker.mp (snf_pos.bN i).2
    rw [snf_pos.snf i, Matrix.mulVec_smul] at hker
    have hzero : (M - 1) *ᵥ snf_pos.bM (snf_pos.f i) = 0 := by
      ext r; exact (mul_eq_zero.mp (congr_fun hker r)).resolve_left hai_ne
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero
  have hneg_fix : ∀ j : Fin n_neg,
      M *ᵥ snf_neg.bM (snf_neg.f j) = -snf_neg.bM (snf_neg.f j) := by
    intro j
    have haj_ne : snf_neg.a j ≠ 0 := fun h0 ↦
      snf_neg.bN.ne_zero j (Subtype.ext (by rw [snf_neg.snf j, h0, zero_smul, Submodule.coe_zero]))
    have hker : (M + 1) *ᵥ (snf_neg.bN j : Fin 4 → ℤ) = 0 :=
      LinearMap.mem_ker.mp (snf_neg.bN j).2
    rw [snf_neg.snf j, Matrix.mulVec_smul] at hker
    have hzero : (M + 1) *ᵥ snf_neg.bM (snf_neg.f j) = 0 := by
      ext r; exact (mul_eq_zero.mp (congr_fun hker r)).resolve_left haj_ne
    rwa [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg] at hzero
  let u_pos : Fin n_pos → (Fin 4 → ℝ) := fun i ↦ intCastVec (snf_pos.bM (snf_pos.f i))
  let u_neg : Fin n_neg → (Fin 4 → ℝ) := fun j ↦ intCastVec (snf_neg.bM (snf_neg.f j))
  have hu_pos_li : LinearIndependent ℝ u_pos := by
    have heq : u_pos = realBasisOfZBasis snf_pos.bM ∘ snf_pos.f := by
      ext i r; simp [u_pos, realBasisOfZBasis_apply]
    rw [heq]
    exact (realBasisOfZBasis snf_pos.bM).linearIndependent.comp snf_pos.f snf_pos.f.injective
  have hu_neg_li : LinearIndependent ℝ u_neg := by
    have heq : u_neg = realBasisOfZBasis snf_neg.bM ∘ snf_neg.f := by
      ext j r; simp [u_neg, realBasisOfZBasis_apply]
    rw [heq]
    exact (realBasisOfZBasis snf_neg.bM).linearIndependent.comp snf_neg.f snf_neg.f.injective
  let MR : Matrix (Fin 4) (Fin 4) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMR_pos : ∀ i : Fin n_pos, MR *ᵥ u_pos i = u_pos i := fun i ↦ by
    ext r
    simpa [MR, u_pos, Matrix.mulVec, dotProduct] using
      congr_arg (Int.cast : ℤ → ℝ) (congr_fun (hpos_fix i) r)
  have hMR_neg : ∀ j : Fin n_neg, MR *ᵥ u_neg j = -u_neg j := fun j ↦ by
    ext r
    simpa [MR, u_neg, Matrix.mulVec, dotProduct] using
      congr_arg (Int.cast : ℤ → ℝ) (congr_fun (hneg_fix j) r)
  let u_sum : Fin n_pos ⊕ Fin n_neg → (Fin 4 → ℝ) := Sum.elim u_pos u_neg
  have hu_sum_li : LinearIndependent ℝ u_sum := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    dsimp [u_sum] at hc
    have hMR_c := congr_arg (MR *ᵥ ·) hc
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum] at hMR_c
    have h1 : ∑ i : Fin n_pos, MR *ᵥ (c (Sum.inl i) • u_pos i) =
        ∑ i : Fin n_pos, c (Sum.inl i) • u_pos i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hMR_pos i]
    have h2 : ∑ j : Fin n_neg, MR *ᵥ (c (Sum.inr j) • u_neg j) =
        -(∑ j : Fin n_neg, c (Sum.inr j) • u_neg j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, hMR_neg j, smul_neg]
    rw [h1, h2] at hMR_c
    have hpos_zero : ∑ i : Fin n_pos, c (Sum.inl i) • u_pos i = 0 := by
      have h2sum : (2 : ℝ) • ∑ i : Fin n_pos, c (Sum.inl i) • u_pos i = 0 := by
        ext r
        have hr1 := congr_fun hc r
        have hr2 := congr_fun hMR_c r
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul]
          at hr1 hr2 ⊢
        linarith
      exact (smul_eq_zero.mp h2sum).resolve_left two_ne_zero
    have hneg_zero : ∑ j : Fin n_neg, c (Sum.inr j) • u_neg j = 0 := by
      rwa [hpos_zero, zero_add] at hc
    rintro (i | j)
    · exact Fintype.linearIndependent_iff.mp hu_pos_li (fun k ↦ c (Sum.inl k)) hpos_zero i
    · exact Fintype.linearIndependent_iff.mp hu_neg_li (fun k ↦ c (Sum.inr k)) hneg_zero j
  have hu_sum_span : Submodule.span ℝ (Set.range u_sum) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hstd : ∀ k : Fin 4, Pi.single k (1 : ℝ) ∈ Submodule.span ℝ (Set.range u_sum) := by
      intro k
      let ek : Fin 4 → ℤ := Pi.single k 1
      let xp : Fin 4 → ℤ := ek + M *ᵥ ek
      let xn : Fin 4 → ℤ := ek - M *ᵥ ek
      have hxp_mem : xp ∈ N_pos := by
        rw [LinearMap.mem_ker]
        change (M - 1) *ᵥ (ek + M *ᵥ ek) = 0
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          hM_sq, Matrix.one_mulVec]; abel
      have hxn_mem : xn ∈ N_neg := by
        rw [LinearMap.mem_ker]
        change (M + 1) *ᵥ (ek - M *ᵥ ek) = 0
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          hM_sq, Matrix.one_mulVec]; abel
      have hxp_span : intCastVec xp ∈ Submodule.span ℝ (Set.range u_sum) := by
        let coeff : Fin n_pos → ℤ := fun i ↦ snf_pos.bN.repr ⟨xp, hxp_mem⟩ i * snf_pos.a i
        have hcoe : xp = ∑ i : Fin n_pos, coeff i • snf_pos.bM (snf_pos.f i) := by
          have hc := congr_arg Subtype.val (snf_pos.bN.sum_repr ⟨xp, hxp_mem⟩).symm
          change xp = _ at hc
          rw [Submodule.coe_sum] at hc
          refine hc.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Submodule.coe_smul_of_tower, snf_pos.snf, smul_smul]
        have hcast : intCastVec xp = ∑ i : Fin n_pos, (coeff i : ℝ) • u_pos i := by
          conv_lhs => rw [hcoe]
          ext r; simp [u_pos, Finset.sum_apply]
        rw [hcast]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have hxn_span : intCastVec xn ∈ Submodule.span ℝ (Set.range u_sum) := by
        let coeff : Fin n_neg → ℤ := fun j ↦ snf_neg.bN.repr ⟨xn, hxn_mem⟩ j * snf_neg.a j
        have hcoe : xn = ∑ j : Fin n_neg, coeff j • snf_neg.bM (snf_neg.f j) := by
          have hc := congr_arg Subtype.val (snf_neg.bN.sum_repr ⟨xn, hxn_mem⟩).symm
          change xn = _ at hc
          rw [Submodule.coe_sum] at hc
          refine hc.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Submodule.coe_smul_of_tower, snf_neg.snf, smul_smul]
        have hcast : intCastVec xn = ∑ j : Fin n_neg, (coeff j : ℝ) • u_neg j := by
          conv_lhs => rw [hcoe]
          ext r; simp [u_neg, Finset.sum_apply]
        rw [hcast]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      have h2ek : Pi.single k (1 : ℝ) = (2 : ℝ)⁻¹ • (intCastVec xp + intCastVec xn) := by
        ext r
        have hadd : xp r + xn r = 2 * ek r := by simp [xp, xn]; ring
        have hcast_r : (xp r : ℝ) + (xn r : ℝ) = 2 * (ek r : ℝ) := by exact_mod_cast hadd
        have hek_r : (ek r : ℝ) = (Pi.single k (1 : ℝ) : Fin 4 → ℝ) r := by
          by_cases hrk : r = k <;> simp [ek, hrk]
        simp only [Pi.smul_apply, Pi.add_apply, intCastVec_apply, smul_eq_mul, hcast_r, hek_r]
        ring
      rw [h2ek]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hxp_span hxn_span)
    have hx_eq : x = ∑ k : Fin 4, x k • Pi.single k (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hstd k)
  let b_sum : Module.Basis (Fin n_pos ⊕ Fin n_neg) ℝ (Fin 4 → ℝ) :=
    Module.Basis.mk hu_sum_li (le_of_eq hu_sum_span.symm)
  have hb_sum : ∀ idx, b_sum idx = u_sum idx :=
    fun idx ↦ Module.Basis.mk_apply hu_sum_li (le_of_eq hu_sum_span.symm) idx
  have hsum_card : n_pos + n_neg = 4 := by
    have hfin := Module.finrank_eq_card_basis b_sum
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hfin
    exact hfin.symm
  let e_fin : Fin 4 ≃ Fin n_pos ⊕ Fin n_neg :=
    (Fintype.equivFinOfCardEq (by simp [hsum_card])).symm
  let b4 : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := b_sum.reindex e_fin.symm
  let Bmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r s ↦ b4 s r
  have hB_det : Bmat.det ≠ 0 := basis_matrix_det_ne_zero b4
  let signFn : Fin 4 → ℝ := fun s ↦
    match e_fin s with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  have hconj : MR * Bmat = Bmat * Matrix.diagonal signFn := by
    ext r s
    have hb4s : b4 s = u_sum (e_fin s) := by simp [b4, hb_sum]
    have hact : MR *ᵥ b4 s = signFn s • b4 s := by
      rw [hb4s]
      cases h : e_fin s with
      | inl i => simpa [signFn, h, u_sum] using hMR_pos i
      | inr j => simpa [signFn, h, u_sum] using hMR_neg j
    have hr := congr_fun hact r
    rw [Pi.smul_apply, smul_eq_mul] at hr
    have hlhs : (MR * Bmat) r s = (MR *ᵥ b4 s) r := by
      simp [Bmat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hrhs : (Bmat * Matrix.diagonal signFn) r s = signFn s * b4 s r := by
      simp [Bmat, mul_comm]
    rw [hlhs, hrhs]; exact hr
  have hunit : IsUnit Bmat.det := isUnit_iff_ne_zero.mpr hB_det
  have htr_eq : (n_pos : ℝ) - (n_neg : ℝ) = 0 := by
    have hMR_eq : MR = Bmat * Matrix.diagonal signFn * Bmat⁻¹ := by
      calc MR = MR * (Bmat * Bmat⁻¹) := by rw [Matrix.mul_nonsing_inv Bmat hunit, Matrix.mul_one]
        _ = (MR * Bmat) * Bmat⁻¹ := (Matrix.mul_assoc MR Bmat Bmat⁻¹).symm
        _ = Bmat * Matrix.diagonal signFn * Bmat⁻¹ := by rw [hconj]
    have htr_MR : Matrix.trace MR = 0 := by
      have hc : Matrix.trace MR = ((Matrix.trace M : ℤ) : ℝ) := by simp [MR, Matrix.trace]
      rw [hc, htr, Int.cast_zero]
    rw [hMR_eq, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul Bmat hunit, Matrix.one_mul,
      Matrix.trace_diagonal] at htr_MR
    have hsum_sign : ∑ s : Fin 4, signFn s = (n_pos : ℝ) - (n_neg : ℝ) := by
      have hev := Equiv.sum_comp e_fin (fun x : Fin n_pos ⊕ Fin n_neg ↦
        match x with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => -1)
      dsimp only [signFn]
      rw [hev, Fintype.sum_sum_type]
      simp [sub_eq_add_neg]
    rwa [hsum_sign] at htr_MR
  have hn_pos_eq : n_pos = 2 := by
    have hdiff : (n_pos : ℤ) - (n_neg : ℤ) = 0 := by exact_mod_cast htr_eq
    omega
  subst hn_pos_eq
  let i₀ : Fin 4 := snf_pos.f 0
  let i₁ : Fin 4 := snf_pos.f 1
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (snf_pos.f.injective h)
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
  let j₁ : Fin 4 := τ₁.symm i₁
  have hj₁_ne : j₁ ≠ 0 := by
    intro h0
    have h1 : τ₁ j₁ = τ₁ 0 := congr_arg τ₁ h0
    simp only [j₁, Equiv.apply_symm_apply, τ₁, Equiv.swap_apply_left] at h1
    exact hi₀₁ h1.symm
  let perm4 : Equiv.Perm (Fin 4) := (Equiv.swap 1 j₁).trans τ₁
  have hperm0 : perm4 0 = i₀ := by
    change τ₁ (Equiv.swap 1 j₁ 0) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj₁_ne.symm]
    exact Equiv.swap_apply_left 0 i₀
  have hperm1 : perm4 1 = i₁ := by
    change τ₁ (Equiv.swap 1 j₁ 1) = i₁
    rw [Equiv.swap_apply_left]
    exact Equiv.apply_symm_apply τ₁ i₁
  let bM' : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ) := snf_pos.bM.reindex perm4.symm
  refine ⟨bM', ?_, ?_⟩
  · have h0 : bM' 0 = snf_pos.bM i₀ := by simp [bM', Equiv.symm_symm, hperm0]
    rw [h0]; exact hpos_fix 0
  · have h1 : bM' 1 = snf_pos.bM i₁ := by simp [bM', Equiv.symm_symm, hperm1]
    rw [h1]; exact hpos_fix 1

/-- Lemma 4: for any proper symmetry `G` of
`CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` with `ord(σ_G) = 2`, there exist four `1`-dimensional rational
subspaces `l1_pos, l2_pos, l1_neg, l2_neg` of `ℝ⁴` mapped to themselves by `G`, spanning `ℝ⁴`,
with `l1_pos, l2_pos` corresponding to eigenvalue `+1` and `l1_neg, l2_neg` corresponding to
eigenvalue `-1`. -/
theorem exists_rational_eigenlines_of_isProperSymmetry_order_two
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperSymmetry hl G)
    (hord : orderOf (permOfSym hl ⟨G, hG.1.1⟩) = 2) :
    ∃ l1_pos l2_pos l1_neg l2_neg : Submodule ℝ (Fin 4 → ℝ),
      Module.finrank ℝ l1_pos = 1 ∧ IsRationalSubspace l1_pos ∧
      Module.finrank ℝ l2_pos = 1 ∧ IsRationalSubspace l2_pos ∧
      Module.finrank ℝ l1_neg = 1 ∧ IsRationalSubspace l1_neg ∧
      Module.finrank ℝ l2_neg = 1 ∧ IsRationalSubspace l2_neg ∧
      Submodule.map (glLinearEquiv G).toLinearMap l1_pos = l1_pos ∧
      Submodule.map (glLinearEquiv G).toLinearMap l2_pos = l2_pos ∧
      Submodule.map (glLinearEquiv G).toLinearMap l1_neg = l1_neg ∧
      Submodule.map (glLinearEquiv G).toLinearMap l2_neg = l2_neg ∧
      l1_pos ⊔ l2_pos ⊔ l1_neg ⊔ l2_neg = ⊤ ∧
      (∀ x ∈ l1_pos, glLinearEquiv G x = x) ∧
      (∀ x ∈ l2_pos, glLinearEquiv G x = x) ∧
      (∀ x ∈ l1_neg, glLinearEquiv G x = -x) ∧
      (∀ x ∈ l2_neg, glLinearEquiv G x = -x) := by
  obtain ⟨hG_sq, htr, _, _⟩ := order_two_proper_invariants hl hG hord
  have hM_sq : G.1 * G.1 = 1 := by simpa [sq] using congr_arg Units.val hG_sq
  have hneg_sq : (-G.1) * (-G.1) = 1 := by rw [neg_mul_neg]; exact hM_sq
  have hneg_tr : Matrix.trace (-G.1) = 0 := by rw [Matrix.trace_neg, htr, neg_zero]
  obtain ⟨bPos, hPos0, hPos1⟩ := exists_zBasis_ker_sub_one_of_sq_eq_one_trace_zero hM_sq htr
  obtain ⟨bNeg, hNeg0, hNeg1⟩ := exists_zBasis_ker_sub_one_of_sq_eq_one_trace_zero hneg_sq hneg_tr
  let u₀ := intCastVec (bPos 0)
  let u₁ := intCastVec (bPos 1)
  let w₀ := intCastVec (bNeg 0)
  let w₁ := intCastVec (bNeg 1)
  have hGu₀ : glLinearEquiv G u₀ = u₀ := by rw [glLinearEquiv_intCastVec, hPos0]
  have hGu₁ : glLinearEquiv G u₁ = u₁ := by rw [glLinearEquiv_intCastVec, hPos1]
  have hGw₀ : glLinearEquiv G w₀ = -w₀ := by
    have h1 : G.1 *ᵥ bNeg 0 = -bNeg 0 := by
      have := hNeg0; rw [Matrix.neg_mulVec] at this; exact neg_eq_iff_eq_neg.mp this
    rw [glLinearEquiv_intCastVec, h1, intCastVec_neg]
  have hGw₁ : glLinearEquiv G w₁ = -w₁ := by
    have h1 : G.1 *ᵥ bNeg 1 = -bNeg 1 := by
      have := hNeg1; rw [Matrix.neg_mulVec] at this; exact neg_eq_iff_eq_neg.mp this
    rw [glLinearEquiv_intCastVec, h1, intCastVec_neg]
  let l1_pos : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {u₀}
  let l2_pos : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {u₁}
  let l1_neg : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {w₀}
  let l2_neg : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {w₁}
  obtain ⟨hd1p, hr1p⟩ := isRationalSubspace_span_zBasis bPos 0
  obtain ⟨hd2p, hr2p⟩ := isRationalSubspace_span_zBasis bPos 1
  obtain ⟨hd1n, hr1n⟩ := isRationalSubspace_span_zBasis bNeg 0
  obtain ⟨hd2n, hr2n⟩ := isRationalSubspace_span_zBasis bNeg 1
  have hmap_pos : ∀ {u : Fin 4 → ℝ}, glLinearEquiv G u = u →
      Submodule.map (glLinearEquiv G).toLinearMap (Submodule.span ℝ {u}) =
        Submodule.span ℝ {u} := by
    intro u hGu
    rw [Submodule.map_span, Set.image_singleton]
    change Submodule.span ℝ {glLinearEquiv G u} = Submodule.span ℝ {u}
    rw [hGu]
  have hmap_neg : ∀ {w : Fin 4 → ℝ}, glLinearEquiv G w = -w →
      Submodule.map (glLinearEquiv G).toLinearMap (Submodule.span ℝ {w}) =
        Submodule.span ℝ {w} := by
    intro w hGw
    rw [Submodule.map_span, Set.image_singleton]
    change Submodule.span ℝ {glLinearEquiv G w} = Submodule.span ℝ {w}
    rw [hGw, ← Set.neg_singleton, Submodule.span_neg]
  have hli_pos : LinearIndependent ℝ ![u₀, u₁] := by
    have heq : (![u₀, u₁] : Fin 2 → (Fin 4 → ℝ)) = realBasisOfZBasis bPos ∘ ![0, 1] := by
      ext i r; fin_cases i <;> simp [u₀, u₁, realBasisOfZBasis_apply]
    rw [heq]
    exact (realBasisOfZBasis bPos).linearIndependent.comp ![0, 1] (by decide)
  have hli_neg : LinearIndependent ℝ ![w₀, w₁] := by
    have heq : (![w₀, w₁] : Fin 2 → (Fin 4 → ℝ)) = realBasisOfZBasis bNeg ∘ ![0, 1] := by
      ext i r; fin_cases i <;> simp [w₀, w₁, realBasisOfZBasis_apply]
    rw [heq]
    exact (realBasisOfZBasis bNeg).linearIndependent.comp ![0, 1] (by decide)
  let vec4 : Fin 4 → (Fin 4 → ℝ) := ![u₀, u₁, w₀, w₁]
  have hli4 : LinearIndependent ℝ vec4 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    dsimp [vec4] at hc
    have hGc := congr_arg (glLinearEquiv G) hc
    rw [map_zero, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hGu₀, hGu₁, hGw₀, hGw₁, smul_neg, smul_neg] at hGc
    have hp : c 0 • u₀ + c 1 • u₁ = 0 := by
      have h2 : (2 : ℝ) • (c 0 • u₀ + c 1 • u₁) = 0 := by
        ext r
        have hr1 := congr_fun hc r
        have hr2 := congr_fun hGc r
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
          at hr1 hr2 ⊢
        linarith
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hn : c 2 • w₀ + c 3 • w₁ = 0 := by
      have hp' : c 0 • u₀ + c 1 • u₁ + (c 2 • w₀ + c 3 • w₁) = 0 := by simpa [add_assoc] using hc
      rwa [hp, zero_add] at hp'
    have hp' : ∑ k : Fin 2, (![c 0, c 1] k) • (![u₀, u₁] k) = 0 := by
      rw [Fin.sum_univ_two]; exact hp
    have hn' : ∑ k : Fin 2, (![c 2, c 3] k) • (![w₀, w₁] k) = 0 := by
      rw [Fin.sum_univ_two]; exact hn
    intro i
    fin_cases i <;> dsimp only
    · exact Fintype.linearIndependent_iff.mp hli_pos ![c 0, c 1] hp' 0
    · exact Fintype.linearIndependent_iff.mp hli_pos ![c 0, c 1] hp' 1
    · exact Fintype.linearIndependent_iff.mp hli_neg ![c 2, c 3] hn' 0
    · exact Fintype.linearIndependent_iff.mp hli_neg ![c 2, c 3] hn' 1
  have hsup_top : l1_pos ⊔ l2_pos ⊔ l1_neg ⊔ l2_neg = ⊤ := by
    have hspan_top : Submodule.span ℝ (Set.range vec4) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli4, Fintype.card_fin, Module.finrank_fin_fun]
    apply top_unique
    rw [← hspan_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp [vec4]
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.subset_span rfl)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.subset_span rfl)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  refine ⟨l1_pos, l2_pos, l1_neg, l2_neg,
    hd1p, hr1p, hd2p, hr2p, hd1n, hr1n, hd2n, hr2n,
    hmap_pos hGu₀, hmap_pos hGu₁, hmap_neg hGw₀, hmap_neg hGw₁,
    hsup_top, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [map_smul, hGu₀]
  · intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [map_smul, hGu₁]
  · intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [map_smul, hGw₀, smul_neg]
  · intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [map_smul, hGw₁, smul_neg]

end

end Papers.arxiv_2205_15384
