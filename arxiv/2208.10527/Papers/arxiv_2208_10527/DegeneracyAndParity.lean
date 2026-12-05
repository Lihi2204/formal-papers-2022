module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10527.LatticeModel

/-!
# Degeneracy Crossings and Spatial Inversion Parity

Formalizes the degeneracy structure and inversion-parity selection rules of the open tight-binding
chain with nearest- and next-nearest-neighbor hopping.

## Main declarations

- `nnnChain_eigenspace_finrank_le_two`, `nnnChain_eigenspace_finrank_eq_two_iff`,
  `nnnChain_deg_basis_eigenvectors_and_span`,
  `not_three_consec_basicTetranacci_neg_two_zero_of_double_root`: upper bound `finrank ≤ 2`,
  three-zero degeneracy criterion, spanning basis, and impossibility of double-root degeneracies.
- `crossingPairs`, `crossingPairsEquivParam`, `crossingPairs_card`,
  `nnnChainMatrix_finrank_eq_two_iff_crossing`, `nnnChainMatrix_finrank_eq_two_of_crossingPair`:
  trigonometric crossing characterization, half-angle `(n, l)` bijection, and exact crossing count.
- `inversionMatrix`, `inversionMatrix_mul_self`, `inversionMatrix_mul_nnnChainMatrix_mul`,
  `nnnChain_simple_eigenvector_inversion_parity`: spatial inversion symmetry and eigenvector parity.
- `chainEigenSeq_eq_of_basicTetranacci_ne_zero`, `nnnChain_adjugate_eigenvectors`,
  `parity_quantization_relation`, `branch_mul_parity_eq_neg_one`: conditional and unconditional
  eigenvector formulas and the parity-branch law `s_Q * σI = -1`.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`, Sections 4.2–4.3, Figs. 2–3,
  eqs. (54)–(59)).

## Formalization Notes

- `Tetranacci.tex:857–862` (following eq. (58), `eq: eigenvector non degenerate case`) asserts
  that `T_{-2}(N + 1)` and `T_{-2}(N + 2)` are both nonzero in the non-degenerate case; repaired
  via conditional `chainEigenSeq_eq_of_basicTetranacci_ne_zero` and unconditional
  `nnnChain_adjugate_eigenvectors` (counterexample in `Errata.lean`).
-/
public section

namespace Papers.arxiv_2208_10527

open Polynomial
open scoped Matrix

private lemma map_basicTetranacci {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (ζ η : R) (i j : ℤ) : f (basicTetranacci ζ η i j) = basicTetranacci (f ζ) (f η) i j := by
  have h1 : IsSymTetranacci (f ζ) (f η) (fun k ↦ f (basicTetranacci ζ η i k)) := by
    rw [isSymTetranacci_iff]; intro k
    simpa [map_add, map_sub, map_mul] using congrArg f (basicTetranacci_add_two ζ η i k)
  exact h1.eq_of_eq_init (basicTetranacci_isSymTetranacci (f ζ) (f η) i)
    (by simp [apply_ite f]) (by simp [apply_ite f]) (by simp [apply_ite f])
    (by simp [apply_ite f]) j

/-! ### Degenerate Eigenvalues and Crossing Count -/

section DegenerateEigenvalues

/-- Every eigenspace of the open tight-binding chain over any field has dimension at most `2`. -/
theorem nnnChain_eigenspace_finrank_le_two {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (μ t₁ : K) {t₂ : K} (ht₂ : t₂ ≠ 0) (E : K) :
    Module.finrank K (Module.End.eigenspace
      (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E) ≤ 2 := by
  rw [nnnChain_eigenspace_finrank_eq hN μ t₁ ht₂ E]
  exact (Submodule.finrank_le _).trans (by simp)

/-- Every eigenspace of `nnnChainMatrix N μ t₁ t₂` has dimension at most `2` (`N ≥ 1`, `t₂ ≠ 0`). -/
theorem nnnChainMatrix_eigenspace_finrank_le_two {N : ℕ} (hN : 1 ≤ N) (μ t₁ : ℝ) {t₂ : ℝ}
    (ht₂ : t₂ ≠ 0) (E : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix N μ t₁ t₂)) E) ≤ 2 := by
  rw [nnnChainMatrix_def]; exact nnnChain_eigenspace_finrank_le_two hN μ t₁ ht₂ E

private lemma boundaryMatrix2_eq_zero_iff {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) :
    boundaryMatrix2 ζ η N = 0 ↔
      basicTetranacci ζ η (-2) ((N : ℤ) + 1) = 0 ∧
        basicTetranacci ζ η (-2) ((N : ℤ) + 2) = 0 ∧
        basicTetranacci ζ η (-2) ((N : ℤ) + 3) = 0 := by
  rw [boundaryMatrix2_def, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.zero_apply, basicTetranacci_one_eq, neg_eq_zero,
    show ((N : ℤ) + 1) + 1 = (N : ℤ) + 2 by ring,
    show ((N : ℤ) + 2) + 1 = (N : ℤ) + 3 by ring]
  tauto

/-- An eigenspace of the open chain is two-dimensional iff `T_{-2}` vanishes at `N + 1`, `N + 2`,
and `N + 3`. -/
theorem nnnChain_eigenspace_finrank_eq_two_iff {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (μ t₁ : K) {t₂ : K} (ht₂ : t₂ ≠ 0) (E : K) :
    Module.finrank K (Module.End.eigenspace
      (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E) = 2 ↔
      basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 1) = 0 ∧
        basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 2) = 0 ∧
        basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 3) = 0 := by
  rw [nnnChain_eigenspace_finrank_eq hN μ t₁ ht₂ E, ← boundaryMatrix2_eq_zero_iff]
  refine ⟨fun h ↦ Matrix.toLin'.injective <|
    (LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans (by simp)))).trans
      (map_zero _).symm,
    fun h ↦ by rw [h, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]⟩

/-- When `T_{-2}` vanishes at `N + 1`, `N + 2`, and `N + 3`, the vectors `j ↦ T_{-2}(j + 1)` and
`j ↦ -T_{-2}(j + 2)` form a linearly independent spanning basis of the `E`-eigenspace. -/
theorem nnnChain_deg_basis_eigenvectors_and_span {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0)
    (h1 : basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 1) = 0)
    (h2 : basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 2) = 0)
    (h3 : basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 3) = 0) :
    let ζ := -(E + μ) / t₂
    let η := -t₁ / t₂
    let ψ₁ : Fin N → K := fun j ↦ basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1)
    let ψ₂ : Fin N → K := fun j ↦ -basicTetranacci ζ η (-2) ((j.1 : ℤ) + 2)
    boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ₁ = E • ψ₁ ∧
      boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ₂ = E • ψ₂ ∧
      LinearIndependent K ![ψ₁, ψ₂] ∧
      ∀ ψ : Fin N → K, boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ →
        ψ = chainEigenSeq N μ t₁ t₂ E ψ (-2) • ψ₁ + chainEigenSeq N μ t₁ t₂ E ψ 1 • ψ₂ := by
  intro ζ η ψ₁ ψ₂
  have heig1 : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ₁ = E • ψ₁ := by
    rw [nnnChain_mulVec_eq_smul_iff_exists_symTetranacci hN ht₂]
    refine ⟨1, 0, fun j ↦ by simp [ψ₁, ζ, η, symTetranacci_eq_sum_basicTetranacci],
      by simp only [symTetranacci_eq_sum_basicTetranacci, one_mul, zero_mul, add_zero]; exact h1,
      by simp only [symTetranacci_eq_sum_basicTetranacci, one_mul, zero_mul, add_zero]; exact h2⟩
  have heig2 : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ₂ = E • ψ₂ := by
    rw [nnnChain_mulVec_eq_smul_iff_exists_symTetranacci hN ht₂]
    refine ⟨0, 1, fun j ↦ by
        simp [ψ₂, ζ, η, symTetranacci_eq_sum_basicTetranacci, basicTetranacci_one_eq,
          show ((j.1 : ℤ) + 1) + 1 = (j.1 : ℤ) + 2 by ring],
      by simp only [symTetranacci_eq_sum_basicTetranacci, zero_mul, one_mul, zero_add,
          basicTetranacci_one_eq, show ((N : ℤ) + 1) + 1 = (N : ℤ) + 2 by ring, neg_eq_zero]
         exact h2,
      by simp only [symTetranacci_eq_sum_basicTetranacci, zero_mul, one_mul, zero_add,
          basicTetranacci_one_eq, show ((N : ℤ) + 2) + 1 = (N : ℤ) + 3 by ring, neg_eq_zero]
         exact h3⟩
  have hspan : ∀ ψ : Fin N → K,
      boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ →
      ψ = chainEigenSeq N μ t₁ t₂ E ψ (-2) • ψ₁ + chainEigenSeq N μ t₁ t₂ E ψ 1 • ψ₂ := by
    intro ψ hψ; obtain ⟨hval, _, _⟩ := (nnnChain_mulVec_eq_smul_iff_chainEigenSeq hN ht₂ ψ).mp hψ
    ext j
    have hexp := (chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ).eq_sum_basicTetranacci
      ((j.1 : ℤ) + 1)
    simp only [chainEigenSeq_neg_one, chainEigenSeq_zero, zero_mul, add_zero,
      basicTetranacci_one_eq, show ((j.1 : ℤ) + 1) + 1 = (j.1 : ℤ) + 2 by ring] at hexp
    rw [hval j, hexp]; simp [ψ₁, ψ₂, ζ, η]
  have hli : LinearIndependent K ![ψ₁, ψ₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • ψ₁ + c 1 • ψ₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hseq : ∀ k : ℤ, symTetranacci ζ η (c 0) 0 0 (c 1) k = 0 := by
      have h2val : symTetranacci ζ η (c 0) 0 0 (c 1) 2 = 0 := by
        rw [symTetranacci_eq_sum_basicTetranacci, basicTetranacci_one_eq]
        simp only [zero_mul, add_zero, show (2 : ℤ) + 1 = 3 by ring]
        by_cases hN2 : 2 ≤ N
        · have h := congrFun hsum ⟨1, hN2⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ψ₁, ψ₂,
            Nat.cast_one, show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) + 2 = 3 by ring] at h
          linear_combination h
        · obtain rfl : N = 1 := by omega
          have h1' : basicTetranacci ζ η (-2) 2 = 0 := by simpa [ζ, η] using h1
          have h2' : basicTetranacci ζ η (-2) 3 = 0 := by simpa [ζ, η] using h2
          rw [h1', h2']; ring
      refine (symTetranacci_isSymTetranacci ζ η (c 0) 0 0 (c 1)).eq_of_eq_four_consec
        (isSymTetranacci_zero ζ η) (-1) fun k ↦ ?_
      fin_cases k
      · simp
      · simp
      · change symTetranacci ζ η (c 0) 0 0 (c 1) ((-1 : ℤ) + (2 : ℕ)) = 0
        rw [show (-1 : ℤ) + (2 : ℕ) = 1 by ring, symTetranacci_eq_sum_basicTetranacci,
          basicTetranacci_one_eq]
        have h := congrFun hsum ⟨0, hN⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ψ₁, ψ₂,
          Nat.cast_zero, zero_add] at h
        simp only [zero_mul, add_zero, show (1 : ℤ) + 1 = 2 by ring]; linear_combination h
      · change symTetranacci ζ η (c 0) 0 0 (c 1) ((-1 : ℤ) + (3 : ℕ)) = 0
        rw [show (-1 : ℤ) + (3 : ℕ) = 2 by ring]; exact h2val
    intro i; fin_cases i
    · simpa using hseq (-2)
    · simpa using hseq 1
  exact ⟨heig1, heig2, hli, hspan⟩

private lemma complex_double_root_trig_formula {ζ η S θ : ℂ} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hcos : 2 * Complex.cos θ = S) (j : ℤ) :
    -2 * Complex.sin θ ^ 3 * basicTetranacci ζ η (-2) j =
      Complex.cos θ * Complex.sin ((j : ℂ) * θ) -
        (j : ℂ) * Complex.sin θ * Complex.cos ((j : ℂ) * θ) := by
  have hsq := congrArg (Complex.sin θ * ·) (sq_sub_four_mul_basicTetranacci_neg_two hη hS j)
  have hSsq : S ^ 2 - 4 = -4 * Complex.sin θ ^ 2 := by
    rw [← hcos]; linear_combination 4 * Complex.sin_sq_add_cos_sq θ
  have hp := genFibPoly_two_mul_complex_cos_mul_sin θ (j + 1)
  have hm := genFibPoly_two_mul_complex_cos_mul_sin θ (j - 1)
  rw [hcos, show (((j + 1 : ℤ) : ℂ) * θ) = (j : ℂ) * θ + θ by push_cast; ring,
    Complex.sin_add] at hp
  rw [hcos, show (((j - 1 : ℤ) : ℂ) * θ) = (j : ℂ) * θ - θ by push_cast; ring,
    Complex.sin_sub] at hm
  rw [hSsq] at hsq
  linear_combination (hsq + (1 - (j : ℂ)) * hp + (1 + (j : ℂ)) * hm) / 2

/-- In the double-root regime `S₁ = S₂ = S` over `ℂ`, `T_{-2}` cannot vanish at three consecutive
indices `N + 1, N + 2, N + 3` for any `N ≥ 1`. -/
theorem not_three_consec_basicTetranacci_neg_two_zero_of_double_root_complex {N : ℕ} (hN : 1 ≤ N)
    {ζ η S : ℂ} (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    ¬ (basicTetranacci ζ η (-2) ((N : ℤ) + 1) = 0 ∧
        basicTetranacci ζ η (-2) ((N : ℤ) + 2) = 0 ∧
        basicTetranacci ζ η (-2) ((N : ℤ) + 3) = 0) := by
  rintro ⟨h1, h2, h3⟩
  by_cases hS4 : S ^ 2 = 4
  · have hq := twelve_mul_basicTetranacci_neg_two hη hS hS4 ((N : ℤ) + 1)
    rw [h1, mul_zero, genFibPoly_eq_degenerate_of_sq two_ne_zero hS4] at hq
    have hS0 : S ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hS4; norm_num at hS4
    have hN1_ne : (((N : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : (N : ℤ) + 1 ≠ 0)
    have hsq_ne : (1 : ℂ) - (((N : ℤ) + 1 : ℤ) : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by nlinarith : (1 : ℤ) - ((N : ℤ) + 1) ^ 2 ≠ 0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hS0 hsq_ne) hN1_ne)
      (zpow_ne_zero _ (div_ne_zero hS0 two_ne_zero)) (by linear_combination -hq)
  · obtain ⟨θ, hcos⟩ := exists_two_cos_eq_complex S
    have hsin : Complex.sin θ ≠ 0 := fun hs ↦ hS4 <| by
      have hsc := Complex.sin_sq_add_cos_sq θ
      rw [hs, zero_pow two_ne_zero, zero_add] at hsc
      rw [← hcos]; linear_combination 4 * hsc
    set M : ℂ := (N : ℂ) + 2
    have hM0 : M ≠ 0 := by
      simpa [M] using (Nat.cast_ne_zero.mpr (by omega : N + 2 ≠ 0) : ((N + 2 : ℕ) : ℂ) ≠ 0)
    have e1 := complex_double_root_trig_formula hη hS hcos ((N : ℤ) + 1)
    have e2 := complex_double_root_trig_formula hη hS hcos ((N : ℤ) + 2)
    have e3 := complex_double_root_trig_formula hη hS hcos ((N : ℤ) + 3)
    rw [h1, mul_zero, show (((N : ℤ) + 1 : ℤ) : ℂ) = M - 1 by push_cast; simp [M]; ring,
      sub_one_mul, Complex.sin_sub, Complex.cos_sub] at e1
    rw [h2, mul_zero, show (((N : ℤ) + 2 : ℤ) : ℂ) = M by push_cast; simp [M]] at e2
    rw [h3, mul_zero, show (((N : ℤ) + 3 : ℤ) : ℂ) = M + 1 by push_cast; simp [M]; ring,
      add_one_mul, Complex.sin_add, Complex.cos_add] at e3
    have hsinM : Complex.sin (M * θ) = 0 :=
      (mul_eq_zero.mp (show 2 * M * Complex.sin θ ^ 2 * Complex.sin (M * θ) = 0 by
        linear_combination e1 - e3)).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hM0) (pow_ne_zero 2 hsin))
    have hcosM : Complex.cos (M * θ) = 0 := by
      rw [hsinM, mul_zero, zero_sub, eq_comm, neg_eq_zero] at e2
      exact (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hM0 hsin)
    have h1eq := Complex.sin_sq_add_cos_sq (M * θ)
    rw [hsinM, hcosM] at h1eq; norm_num at h1eq

/-- In the double-root regime `S₁ = S₂ = S` over `ℝ`, `T_{-2}` cannot vanish at three consecutive
indices `N + 1, N + 2, N + 3` for any `N ≥ 1`. -/
theorem not_three_consec_basicTetranacci_neg_two_zero_of_double_root {N : ℕ} (hN : 1 ≤ N)
    {ζ η S : ℝ} (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    ¬ (basicTetranacci ζ η (-2) ((N : ℤ) + 1) = 0 ∧
        basicTetranacci ζ η (-2) ((N : ℤ) + 2) = 0 ∧
        basicTetranacci ζ η (-2) ((N : ℤ) + 3) = 0) := by
  rintro ⟨h1, h2, h3⟩
  refine not_three_consec_basicTetranacci_neg_two_zero_of_double_root_complex hN
    (ζ := (ζ : ℂ)) (η := (η : ℂ)) (S := (S : ℂ))
    (by exact_mod_cast hη) (by exact_mod_cast hS) ⟨?_, ?_, ?_⟩
  · simpa [map_basicTetranacci Complex.ofRealHom] using congrArg Complex.ofRealHom h1
  · simpa [map_basicTetranacci Complex.ofRealHom] using congrArg Complex.ofRealHom h2
  · simpa [map_basicTetranacci Complex.ofRealHom] using congrArg Complex.ofRealHom h3

/-- Complete complex root characterization of `genFibPoly S K = 0` (`1 ≤ K`): all roots are real
and equal to `2 * cos (n * π / K)` for `1 ≤ n ≤ K - 1`. -/
theorem genFibPoly_complex_eq_zero_iff_exists_cos {K : ℕ} (hK : 1 ≤ K) (S : ℂ) :
    genFibPoly S (K : ℤ) = 0 ↔
      ∃ n ∈ Finset.Icc 1 (K - 1), S = ((2 * Real.cos ((n : ℝ) * Real.pi / (K : ℝ)) : ℝ) : ℂ) := by
  let p : ℂ[X] := Chebyshev.S ℂ ((K - 1 : ℕ) : ℤ)
  have hp (y : ℂ) : genFibPoly y (K : ℤ) = p.eval y := by
    rw [genFibPoly_def, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega]
  have hcomp : p.comp (2 * X) = Chebyshev.U ℂ ((K - 1 : ℕ) : ℤ) := Chebyshev.S_comp_two_mul_X ℂ _
  have hp0 : p ≠ 0 :=
    fun h ↦ Chebyshev.U_ne_zero ℂ ((K - 1 : ℕ) : ℤ) (by omega) (by rw [← hcomp, h, zero_comp])
  let f : ℕ → ℂ := fun n ↦ ((2 * Real.cos ((n : ℝ) * Real.pi / (K : ℝ)) : ℝ) : ℂ)
  let R0 := (Finset.Icc 1 (K - 1)).image f
  have hsub : R0 ⊆ p.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, mem_roots hp0, Polynomial.IsRoot.def, ← hp]
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    have hr := (genFibPoly_eq_zero_iff_exists_cos hK _).mpr ⟨n, hn, rfl⟩
    simpa [f, map_genFibPoly Complex.ofRealHom] using congrArg Complex.ofRealHom hr
  have hinj : Set.InjOn f (Finset.Icc 1 (K - 1)) := fun a ha b hb h ↦
    genFibPoly_cos_roots_injOn K ha hb (Complex.ofReal_injective h)
  have hcard : p.roots.toFinset.card ≤ R0.card := (Multiset.toFinset_card_le _).trans <|
    (card_roots' p).trans_eq <| by
      rw [← mul_one p.natDegree, ← show (2 * X : ℂ[X]).natDegree = 1 by
        rw [show (2 * X : ℂ[X]) = C 2 * X by rw [map_ofNat], natDegree_C_mul_X _ two_ne_zero],
        ← natDegree_comp, hcomp, Chebyshev.natDegree_U_natCast, show K - 1 =
        (Finset.Icc 1 (K - 1)).card by rw [Nat.card_Icc]; omega,
        ← Finset.card_image_of_injOn hinj]
  rw [hp, ← Polynomial.IsRoot.def, ← mem_roots hp0, ← Multiset.mem_toFinset,
    ← Finset.eq_of_subset_of_card_le hsub hcard, Finset.mem_image]
  simp [f, eq_comm]

private lemma genFibPoly_two_mul_cos_pred {M n : ℕ} (h1 : 1 ≤ n) (h2 : n < M) :
    genFibPoly (2 * Real.cos ((n : ℝ) * Real.pi / (M : ℝ))) ((M : ℤ) - 1) =
      (-1 : ℝ) ^ (n + 1) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hsin : Real.sin ((n : ℝ) * Real.pi / M) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hMp)
      ((div_lt_iff₀ hMp).mpr
        (by nlinarith [Real.pi_pos, show (n : ℝ) < M by exact_mod_cast h2]))).ne'
  apply mul_right_cancel₀ hsin
  rw [genFibPoly_two_mul_real_cos_mul_sin,
    show (((M : ℤ) - 1 : ℤ) : ℝ) * ((n : ℝ) * Real.pi / M) =
      (n : ℝ) * Real.pi - (n : ℝ) * Real.pi / M by push_cast; field_simp [hMp.ne'],
    Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub, pow_succ]
  ring

/-- The finite set of ordered same-parity integer pairs `(n₁, n₂)` with `1 ≤ n₂ < n₁ ≤ N + 1`
indexing all two-fold eigenvalue crossings of the `N`-site open chain. -/
def crossingPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (N + 1) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦ p.2 < p.1 ∧ p.1 % 2 = p.2 % 2

theorem crossingPairs_def (N : ℕ) :
    crossingPairs N =
      (Finset.Icc 1 (N + 1) ×ˢ Finset.Icc 1 (N + 1)).filter
        fun p ↦ p.2 < p.1 ∧ p.1 % 2 = p.2 % 2 := by
  rw [crossingPairs]

@[simp]
theorem mem_crossingPairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ crossingPairs N ↔ 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ N + 1 ∧ p.1 % 2 = p.2 % 2 := by
  rw [crossingPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The `η ≥ 0` half-angle crossing parameters `(n, l)` with `2 ≤ n ≤ (N + 2) / 2` and
`1 ≤ l < n`. -/
def crossingParamPos (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 ((N + 2) / 2) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦ p.2 < p.1

theorem crossingParamPos_def (N : ℕ) :
    crossingParamPos N =
      (Finset.Icc 2 ((N + 2) / 2) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦ p.2 < p.1 := by
  rw [crossingParamPos]

@[simp]
theorem mem_crossingParamPos {N : ℕ} {p : ℕ × ℕ} :
    p ∈ crossingParamPos N ↔ 2 ≤ p.1 ∧ p.1 ≤ (N + 2) / 2 ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
  rw [crossingParamPos_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The `η < 0` reflected half-angle crossing parameters `(n, l)` with `2 ≤ n ≤ (N + 1) / 2` and
`1 ≤ l < n`, excluding the `η = 0` fixed points for even `N`. -/
def crossingParamNeg (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 ((N + 1) / 2) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦ p.2 < p.1

theorem crossingParamNeg_def (N : ℕ) :
    crossingParamNeg N =
      (Finset.Icc 2 ((N + 1) / 2) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦ p.2 < p.1 := by
  rw [crossingParamNeg]

@[simp]
theorem mem_crossingParamNeg {N : ℕ} {p : ℕ × ℕ} :
    p ∈ crossingParamNeg N ↔ 2 ≤ p.1 ∧ p.1 ≤ (N + 1) / 2 ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
  rw [crossingParamNeg_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- Explicit bijection between `crossingPairs N` and the disjoint union of the `η ≥ 0` and
reflected `η < 0` half-angle crossing parameter sets. -/
def crossingPairsEquivParam (N : ℕ) :
    {p // p ∈ crossingPairs N} ≃ {p // p ∈ crossingParamPos N} ⊕ {p // p ∈ crossingParamNeg N} where
  toFun p :=
    if h : p.1.1 + p.1.2 ≤ N + 2 then
      Sum.inl ⟨((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2), by
        have hp := mem_crossingPairs.mp p.2; rw [mem_crossingParamPos]; omega⟩
    else
      Sum.inr ⟨(N + 2 - (p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2), by
        have hp := mem_crossingPairs.mp p.2; rw [mem_crossingParamNeg]; omega⟩
  invFun
    | Sum.inl q => ⟨(q.1.1 + q.1.2, q.1.1 - q.1.2), by
        have hq := mem_crossingParamPos.mp q.2; rw [mem_crossingPairs]; omega⟩
    | Sum.inr q => ⟨(N + 2 - q.1.1 + q.1.2, N + 2 - q.1.1 - q.1.2), by
        have hq := mem_crossingParamNeg.mp q.2; rw [mem_crossingPairs]; omega⟩
  left_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
    have hp' := mem_crossingPairs.mp hp
    dsimp only at hp' ⊢
    split_ifs <;> (apply Subtype.ext; apply Prod.ext <;> dsimp only <;> omega)
  right_inv
    | Sum.inl ⟨⟨n, l⟩, hq⟩ => by
      have hq' := mem_crossingParamPos.mp hq
      dsimp only at hq' ⊢
      split_ifs with h
      · apply congrArg Sum.inl; apply Subtype.ext; apply Prod.ext <;> dsimp only <;> omega
      · omega
    | Sum.inr ⟨⟨n, l⟩, hq⟩ => by
      have hq' := mem_crossingParamNeg.mp hq
      dsimp only at hq' ⊢
      split_ifs with h
      · omega
      · apply congrArg Sum.inr; apply Subtype.ext; apply Prod.ext <;> dsimp only <;> omega

/-- Product-to-sum identity expressing `η` in terms of the half-angle crossing parameters
`(n, l)`. -/
theorem crossing_eta_product_to_sum (M n l : ℕ) (hle : l ≤ n) :
    2 * Real.cos (((n + l : ℕ) : ℝ) * Real.pi / (M : ℝ)) +
        2 * Real.cos (((n - l : ℕ) : ℝ) * Real.pi / (M : ℝ)) =
      4 * Real.cos ((n : ℝ) * Real.pi / (M : ℝ)) * Real.cos ((l : ℝ) * Real.pi / (M : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_sub hle,
    show ((n : ℝ) + l) * Real.pi / M = (n : ℝ) * Real.pi / M + (l : ℝ) * Real.pi / M by ring,
    show ((n : ℝ) - l) * Real.pi / M = (n : ℝ) * Real.pi / M - (l : ℝ) * Real.pi / M by ring,
    Real.cos_add, Real.cos_sub]
  ring

private lemma card_tri_pairs (K : ℕ) :
    ((Finset.Icc 2 K ×ˢ Finset.Icc 1 (2 * K)).filter fun p : ℕ × ℕ ↦ p.2 < p.1).card =
      K * (K - 1) / 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
    have heq :
        ((Finset.Icc 2 (m + 1) ×ˢ Finset.Icc 1 (2 * (m + 1))).filter fun q : ℕ × ℕ ↦ q.2 < q.1) =
        ((Finset.Icc 2 m ×ˢ Finset.Icc 1 (2 * m)).filter fun q : ℕ × ℕ ↦ q.2 < q.1) ∪
          (Finset.Icc 1 m).image fun l ↦ (m + 1, l) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image]
      constructor
      · intro h
        by_cases hm : p.1 ≤ m
        · exact Or.inl ⟨⟨⟨h.1.1.1, hm⟩, ⟨h.1.2.1, by omega⟩⟩, h.2⟩
        · exact Or.inr ⟨p.2, ⟨h.1.2.1, by omega⟩, Prod.ext (by omega) rfl⟩
      · rintro (h | ⟨l, hl, rfl⟩)
        · exact ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1, by omega⟩⟩, h.2⟩
        · exact ⟨⟨⟨by omega, le_rfl⟩, ⟨hl.1, by omega⟩⟩, by omega⟩
    have hdisj : Disjoint
        ((Finset.Icc 2 m ×ˢ Finset.Icc 1 (2 * m)).filter fun q : ℕ × ℕ ↦ q.2 < q.1)
        ((Finset.Icc 1 m).image fun l ↦ (m + 1, l)) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image] at h1 h2
      rcases h2 with ⟨_, _, rfl⟩; omega
    rw [heq, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Icc,
      Nat.add_sub_cancel]
    obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self m)
    have hq2 : (m + 1) * m = 2 * (q + m) := by
      cases m with
      | zero => simp at hq; simp [hq]
      | succ k => simp only [Nat.add_sub_cancel] at hq; linarith
    rw [hq, hq2]; omega

/-- Exact count of two-fold eigenvalue crossings: `N^2 / 4` for even `N` and `(N^2 - 1) / 4` for
odd `N`. -/
theorem crossingPairs_card (N : ℕ) :
    (crossingPairs N).card = if Even N then N ^ 2 / 4 else (N ^ 2 - 1) / 4 := by
  have hcard : (crossingPairs N).card = (crossingParamPos N).card + (crossingParamNeg N).card := by
    simpa [Fintype.card_coe, Fintype.card_sum] using Fintype.card_congr (crossingPairsEquivParam N)
  have hpos : (crossingParamPos N).card = ((N + 2) / 2) * ((N + 2) / 2 - 1) / 2 := by
    rw [← card_tri_pairs ((N + 2) / 2)]
    congr 1; ext p
    simp only [mem_crossingParamPos, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
  have hneg : (crossingParamNeg N).card = ((N + 1) / 2) * ((N + 1) / 2 - 1) / 2 := by
    rw [← card_tri_pairs ((N + 1) / 2)]
    congr 1; ext p
    simp only [mem_crossingParamNeg, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
  rw [hcard, hpos, hneg]
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [hev, ↓reduceIte, show (k + k + 2) / 2 = k + 1 by omega,
      show (k + k + 1) / 2 = k by omega, Nat.add_sub_cancel]
    obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self k)
    have hq1 : (k + 1) * k = 2 * (q + k) := by
      cases k with | zero => simp at hq; simp [hq] | succ m => simp at hq; linarith
    have hsq : (k + k) ^ 2 = 4 * (2 * q + k) := by
      cases k with | zero => simp at hq; simp [hq] | succ m => simp at hq; nlinarith
    rw [hq, hq1, hsq]; omega
  · have hodd : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
    simp only [hodd, ↓reduceIte, show (2 * k + 1 + 2) / 2 = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.add_sub_cancel]
    obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (k + 1))
    simp only [Nat.add_sub_cancel] at hq
    have hsq : (2 * k + 1) ^ 2 - 1 = 4 * ((k + 1) * k) := by
      have : (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by ring
      omega
    rw [hq, hsq]; omega

/-- Exact trigonometric crossing characterization: an eigenvalue `E` of `nnnChainMatrix N μ t₁ t₂`
(`N ≥ 1`, `t₂ ≠ 0`) has two-fold degeneracy iff `(η, ζ)` arises from a pair `(n₁, n₂)` in
`crossingPairs N` with `S₁ = 2 cos (n₁ π / (N + 2))` and `S₂ = 2 cos (n₂ π / (N + 2))`. -/
theorem nnnChainMatrix_finrank_eq_two_iff_crossing {N : ℕ} (hN : 1 ≤ N) {μ t₁ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix N μ t₁ t₂)) E) = 2 ↔
      ∃ p ∈ crossingPairs N,
        2 * Real.cos ((p.1 : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ)) +
            2 * Real.cos ((p.2 : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ)) = -t₁ / t₂ ∧
          (2 * Real.cos ((p.1 : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ))) *
              (2 * Real.cos ((p.2 : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ))) =
            -(-(E + μ) / t₂ + 2) := by
  rw [nnnChainMatrix_def, nnnChain_eigenspace_finrank_eq_two_iff hN μ t₁ ht₂ E]
  set ζ := -(E + μ) / t₂
  set η := -t₁ / t₂
  set M : ℕ := N + 2
  have hM : 1 ≤ M := by omega
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc1 : basicTetranacci (ζ : ℂ) (η : ℂ) (-2) ((N : ℤ) + 1) = 0 := by
      simpa [map_basicTetranacci Complex.ofRealHom] using congrArg Complex.ofRealHom h1
    have hc2 : basicTetranacci (ζ : ℂ) (η : ℂ) (-2) ((N : ℤ) + 2) = 0 := by
      simpa [map_basicTetranacci Complex.ofRealHom] using congrArg Complex.ofRealHom h2
    have hc3 : basicTetranacci (ζ : ℂ) (η : ℂ) (-2) ((N : ℤ) + 3) = 0 := by
      simpa [map_basicTetranacci Complex.ofRealHom] using congrArg Complex.ofRealHom h3
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = (η : ℂ) ^ 2 + 4 * ((ζ : ℂ) + 2) := by
      by_cases hz : (η : ℂ) ^ 2 + 4 * ((ζ : ℂ) + 2) = 0
      · exact ⟨0, by simp [hz]⟩
      · refine ⟨Complex.exp (Complex.log ((η : ℂ) ^ 2 + 4 * ((ζ : ℂ) + 2)) / 2), ?_⟩
        rw [← Complex.exp_nat_mul, Nat.cast_ofNat,
          show 2 * (Complex.log _ / 2) = Complex.log _ by ring, Complex.exp_log hz]
    set S₁ : ℂ := ((η : ℂ) + w) / 2
    set S₂ : ℂ := ((η : ℂ) - w) / 2
    have hadd : S₁ + S₂ = (η : ℂ) := by dsimp [S₁, S₂]; ring
    have hmul : S₁ * S₂ = -((ζ : ℂ) + 2) := by dsimp [S₁, S₂]; linear_combination -hw / 4
    have hne : S₁ ≠ S₂ := fun heq ↦
      not_three_consec_basicTetranacci_neg_two_zero_of_double_root_complex hN
        (S := S₁) (by linear_combination hadd + heq)
        (vieta_quad_roots_eval hadd hmul).1 ⟨hc1, hc2, hc3⟩
    have hd1 := sub_mul_basicTetranacci_neg_two hadd hmul ((N : ℤ) + 1)
    have hd2 := sub_mul_basicTetranacci_neg_two hadd hmul ((N : ℤ) + 2)
    have hd3 := sub_mul_basicTetranacci_neg_two hadd hmul ((N : ℤ) + 3)
    rw [hc1, mul_zero] at hd1; rw [hc2, mul_zero] at hd2; rw [hc3, mul_zero] at hd3
    have heq1 : genFibPoly S₁ ((M : ℤ) - 1) = genFibPoly S₂ ((M : ℤ) - 1) := by
      rw [show (M : ℤ) - 1 = (N : ℤ) + 1 by omega]; linear_combination hd1
    have heq2 : genFibPoly S₁ (M : ℤ) = genFibPoly S₂ (M : ℤ) := by
      rw [show (M : ℤ) = (N : ℤ) + 2 by omega]; linear_combination hd2
    have heq3 : genFibPoly S₁ ((M : ℤ) + 1) = genFibPoly S₂ ((M : ℤ) + 1) := by
      rw [show (M : ℤ) + 1 = (N : ℤ) + 3 by omega]; linear_combination hd3
    have hr1 := genFibPoly_add_one S₁ (M : ℤ); have hr2 := genFibPoly_add_one S₂ (M : ℤ)
    have hphi1 : genFibPoly S₁ (M : ℤ) = 0 := by
      have h0 : (S₁ - S₂) * genFibPoly S₁ (M : ℤ) = 0 := by
        have hstep : (S₁ - S₂) * genFibPoly S₁ (M : ℤ) =
            (genFibPoly S₁ ((M : ℤ) + 1) - genFibPoly S₂ ((M : ℤ) + 1)) +
              (genFibPoly S₁ ((M : ℤ) - 1) - genFibPoly S₂ ((M : ℤ) - 1)) -
              S₂ * (genFibPoly S₁ (M : ℤ) - genFibPoly S₂ (M : ℤ)) := by
          rw [hr1, hr2]; ring
        rw [hstep, heq1, heq2, heq3]; ring
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
    obtain ⟨a, ha, hSa⟩ := (genFibPoly_complex_eq_zero_iff_exists_cos hM S₁).mp hphi1
    obtain ⟨b, hb, hSb⟩ := (genFibPoly_complex_eq_zero_iff_exists_cos hM S₂).mp
      (heq2.symm.trans hphi1)
    rw [Finset.mem_Icc] at ha hb
    have hab_ne : a ≠ b := fun h ↦ hne (by rw [hSa, hSb, h])
    have hpar : a % 2 = b % 2 := by
      have hpa := genFibPoly_two_mul_cos_pred (M := M) ha.1 (by omega)
      have hpb := genFibPoly_two_mul_cos_pred (M := M) hb.1 (by omega)
      rw [hSa, hSb] at heq1
      change genFibPoly (Complex.ofRealHom _) _ = genFibPoly (Complex.ofRealHom _) _ at heq1
      rw [← map_genFibPoly, ← map_genFibPoly] at heq1
      have hreal : (-1 : ℝ) ^ (a + 1) = (-1 : ℝ) ^ (b + 1) := by
        rw [← hpa, ← hpb]; exact Complex.ofReal_injective heq1
      have hpow_mod (k : ℕ) : (-1 : ℝ) ^ (k + 1) = if k % 2 = 0 then -1 else 1 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hk
          simp [hq, pow_succ, pow_mul]
        · obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
          simp [hk, show k + 1 = 2 * (q + 1) by omega, pow_mul]
      rw [hpow_mod, hpow_mod] at hreal
      split_ifs at hreal with h1' h2' <;> first | omega | norm_num at hreal
    have haddR : 2 * Real.cos ((a : ℝ) * Real.pi / M) + 2 * Real.cos ((b : ℝ) * Real.pi / M) =
        η := Complex.ofReal_injective (by simpa [hSa, hSb] using hadd)
    have hmulR : (2 * Real.cos ((a : ℝ) * Real.pi / M)) * (2 * Real.cos ((b : ℝ) * Real.pi / M)) =
        -(ζ + 2) := Complex.ofReal_injective (by simpa [hSa, hSb] using hmul)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨(b, a), mem_crossingPairs.mpr ⟨ha.1, hlt, by omega, hpar.symm⟩,
        by linarith, by linarith⟩
    · exact ⟨(a, b), mem_crossingPairs.mpr ⟨hb.1, hgt, by omega, hpar⟩, haddR, hmulR⟩
  · rintro ⟨p, hp, hadd, hmul⟩
    obtain ⟨hp2, hlt, hp1, hpar⟩ := mem_crossingPairs.mp hp
    set S₁ := 2 * Real.cos ((p.1 : ℝ) * Real.pi / (M : ℝ))
    set S₂ := 2 * Real.cos ((p.2 : ℝ) * Real.pi / (M : ℝ))
    have hne : S₁ ≠ S₂ := fun h ↦ (ne_of_gt hlt) (genFibPoly_cos_roots_injOn M
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨hp2, by omega⟩) h)
    have hphi1 : genFibPoly S₁ (M : ℤ) = 0 :=
      (genFibPoly_eq_zero_iff_exists_cos hM S₁).mpr
        ⟨p.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hphi2 : genFibPoly S₂ (M : ℤ) = 0 :=
      (genFibPoly_eq_zero_iff_exists_cos hM S₂).mpr ⟨p.2, Finset.mem_Icc.mpr ⟨hp2, by omega⟩, rfl⟩
    have hpred : genFibPoly S₁ ((M : ℤ) - 1) = genFibPoly S₂ ((M : ℤ) - 1) := by
      rw [genFibPoly_two_mul_cos_pred (M := M) (by omega) (by omega),
        genFibPoly_two_mul_cos_pred (M := M) hp2 (by omega)]
      rcases Nat.mod_two_eq_zero_or_one p.1 with h0 | h1
      · obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero (by omega : p.2 % 2 = 0)
        rw [hq1, hq2, pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
      · obtain ⟨q1, hq1⟩ : ∃ q1, p.1 = 2 * q1 + 1 := ⟨p.1 / 2, by omega⟩
        obtain ⟨q2, hq2⟩ : ∃ q2, p.2 = 2 * q2 + 1 := ⟨p.2 / 2, by omega⟩
        rw [show p.1 + 1 = 2 * (q1 + 1) by omega, show p.2 + 1 = 2 * (q2 + 1) by omega,
          pow_mul, pow_mul]; norm_num
    have hsucc : genFibPoly S₁ ((M : ℤ) + 1) = genFibPoly S₂ ((M : ℤ) + 1) := by
      rw [genFibPoly_add_one, genFibPoly_add_one, hphi1, hphi2, hpred]; ring
    have hzero (j : ℤ) (hj : genFibPoly S₁ j = genFibPoly S₂ j) :
        basicTetranacci ζ η (-2) j = 0 := by
      have hd := sub_mul_basicTetranacci_neg_two hadd hmul j
      rw [hj, sub_self] at hd
      exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)
    exact ⟨hzero ((N : ℤ) + 1)
        (by rw [show (N : ℤ) + 1 = (M : ℤ) - 1 by simp [M]; ring]; exact hpred),
      hzero ((N : ℤ) + 2)
        (by rw [show (N : ℤ) + 2 = (M : ℤ) by simp [M]]; exact hphi1.trans hphi2.symm),
      hzero ((N : ℤ) + 3)
        (by rw [show (N : ℤ) + 3 = (M : ℤ) + 1 by simp [M]; ring]; exact hsucc)⟩

/-- Every two-fold degenerate eigenvalue of `nnnChainMatrix N μ t₁ t₂` (`N ≥ 1`, `t₂ ≠ 0`) has
strictly positive discriminant and two distinct real roots `S₁, S₂ ∈ (-2, 2)`. -/
theorem nnnChainMatrix_finrank_eq_two_roots_real_strict {N : ℕ} (hN : 1 ≤ N) {μ t₁ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0)
    (hdeg : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix N μ t₁ t₂)) E) =
      2) :
    0 < (-t₁ / t₂) ^ 2 + 4 * (-(E + μ) / t₂ + 2) ∧
      ∃ S₁ S₂ : ℝ, S₁ + S₂ = -t₁ / t₂ ∧ S₁ * S₂ = -(-(E + μ) / t₂ + 2) ∧
        |S₁| < 2 ∧ |S₂| < 2 ∧ S₁ ≠ S₂ := by
  obtain ⟨p, hp, hadd, hmul⟩ := (nnnChainMatrix_finrank_eq_two_iff_crossing hN ht₂).mp hdeg
  obtain ⟨hp2, hlt, hp1, _⟩ := mem_crossingPairs.mp hp
  set M : ℕ := N + 2
  set S₁ := 2 * Real.cos ((p.1 : ℝ) * Real.pi / (M : ℝ))
  set S₂ := 2 * Real.cos ((p.2 : ℝ) * Real.pi / (M : ℝ))
  have hne : S₁ ≠ S₂ := fun h ↦ (ne_of_gt hlt) (genFibPoly_cos_roots_injOn M
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨hp2, by omega⟩) h)
  have hlt2 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < M) :
      |2 * Real.cos ((n : ℝ) * Real.pi / (M : ℝ))| < 2 := by
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hltM : (n : ℝ) < M := by exact_mod_cast h2
    have hsin := Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos hnp Real.pi_pos) hMp)
      ((div_lt_iff₀ hMp).mpr (by nlinarith [Real.pi_pos, hltM]))
    have hcsq : Real.cos ((n : ℝ) * Real.pi / M) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi / M), sq_pos_of_pos hsin]
    have habs : |Real.cos ((n : ℝ) * Real.pi / M)| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  exact ⟨by rw [← (vieta_quad_factors hadd hmul).1]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
    S₁, S₂, hadd, hmul, hlt2 p.1 (by omega) (by omega), hlt2 p.2 hp2 (by omega), hne⟩

/-- Converse crossing construction: every pair `p ∈ crossingPairs N` yields a genuine two-fold
degenerate eigenvalue of `nnnChainMatrix N μ t₁ t₂`. -/
theorem nnnChainMatrix_finrank_eq_two_of_crossingPair {N : ℕ} (hN : 1 ≤ N) (μ : ℝ) {t₂ : ℝ}
    (ht₂ : t₂ ≠ 0) {p : ℕ × ℕ} (hp : p ∈ crossingPairs N) :
    let S₁ := 2 * Real.cos ((p.1 : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ))
    let S₂ := 2 * Real.cos ((p.2 : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ))
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (nnnChainMatrix N μ (-t₂ * (S₁ + S₂)) t₂)) (-μ + t₂ * (2 + S₁ * S₂))) = 2 := by
  intro S₁ S₂
  exact (nnnChainMatrix_finrank_eq_two_iff_crossing hN ht₂).mpr
    ⟨p, hp, by dsimp only [S₁, S₂]; field_simp [ht₂],
      by dsimp only [S₁, S₂]; field_simp [ht₂]; ring⟩

end DegenerateEigenvalues

/-! ### Spatial Inversion Symmetry and Parity-Branch Law -/

section InversionSymmetry

/-- The `N × N` spatial inversion (anti-diagonal exchange) matrix `ℐ_{ij} = δ_{i + j + 1, N}`. -/
def inversionMatrix {R : Type*} [Zero R] [One R] (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = N then 1 else 0

theorem inversionMatrix_def {R : Type*} [Zero R] [One R] (N : ℕ) :
    inversionMatrix (R := R) N = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = N then 1 else 0 := by
  rw [inversionMatrix]

@[simp]
theorem inversionMatrix_apply {R : Type*} [Zero R] [One R] (N : ℕ) (i j : Fin N) :
    inversionMatrix (R := R) N i j = if i.1 + j.1 + 1 = N then 1 else 0 := by
  rw [inversionMatrix_def, Matrix.of_apply]

/-- Action of `inversionMatrix N` on a vector reverses its entries. -/
@[simp]
theorem inversionMatrix_mulVec {R : Type*} [Semiring R] (N : ℕ) (ψ : Fin N → R) (i : Fin N) :
    (inversionMatrix (R := R) N *ᵥ ψ) i = ψ ⟨N - 1 - i.1, by omega⟩ := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.sum_eq_single ⟨N - 1 - i.1, by omega⟩ (fun j _ hj ↦ ?_)
    (absurd (Finset.mem_univ _))).trans ?_
  · rw [inversionMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp only; have := i.2; have := j.2; omega))
        hj, zero_mul]
  · simp [show i.1 + (N - 1 - i.1) + 1 = N by omega]

/-- The inversion matrix is involutory: `ℐ * ℐ = 1`. -/
theorem inversionMatrix_mul_self {R : Type*} [Semiring R] (N : ℕ) :
    inversionMatrix (R := R) N * inversionMatrix N = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_eq_single ⟨N - 1 - i.1, by omega⟩ (fun k _ hk ↦ ?_)
    (absurd (Finset.mem_univ _))).trans ?_
  · rw [inversionMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp only; have := i.2; have := k.2; omega))
        hk, zero_mul]
  · simp only [inversionMatrix_apply, show i.1 + (N - 1 - i.1) + 1 = N by omega, ↓reduceIte,
      one_mul]
    congr 1; exact propext ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by cases h; omega⟩

/-- The inversion matrix is symmetric: `ℐᵀ = ℐ`. -/
theorem inversionMatrix_transpose {R : Type*} [Zero R] [One R] (N : ℕ) :
    (inversionMatrix (R := R) N)ᵀ = inversionMatrix N := by
  ext i j; simp only [Matrix.transpose_apply, inversionMatrix_apply, add_comm i.1 j.1]

/-- The open tight-binding Hamiltonian commutes with spatial inversion: `ℐ H ℐ = H`. -/
theorem inversionMatrix_mul_nnnChain_mul {R : Type*} [CommRing R] (N : ℕ) (μ t₁ t₂ : R) :
    inversionMatrix N * boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 * inversionMatrix N =
      boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 := by
  have hmul : ∀ (M : Matrix (Fin N) (Fin N) R) (i j : Fin N),
      ((inversionMatrix (R := R) N * M * inversionMatrix N : Matrix (Fin N) (Fin N) R) i j) =
        M ⟨N - 1 - i.1, by omega⟩ ⟨N - 1 - j.1, by omega⟩ := fun M i j ↦ by
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single ⟨N - 1 - j.1, by omega⟩ (fun k _ hk ↦ ?_)
      (absurd (Finset.mem_univ _))).trans ?_
    · rw [inversionMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd
          (Fin.ext (by dsimp only; have := j.2; have := k.2; omega)) hk, mul_zero]
    · simp only [inversionMatrix_apply, show N - 1 - j.1 + j.1 + 1 = N by omega, ↓reduceIte,
        mul_one, Matrix.mul_apply]
      refine (Finset.sum_eq_single ⟨N - 1 - i.1, by omega⟩ (fun k _ hk ↦ ?_)
        (absurd (Finset.mem_univ _))).trans ?_
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd
          (Fin.ext (by dsimp only; have := i.2; have := k.2; omega)) hk, zero_mul]
      · simp [show i.1 + (N - 1 - i.1) + 1 = N by omega]
  ext i j; rw [hmul, boundaryPerturbedToeplitz_zero_zero]
  set i' : Fin N := ⟨N - 1 - i.1, by omega⟩
  set j' : Fin N := ⟨N - 1 - j.1, by omega⟩
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · by_cases hd : j.1 - i.1 ≤ 2
    · rw [Matrix.bandedToeplitz_apply_lower _ _ _ (by dsimp [i', j']; omega)
          (by dsimp [i', j']; omega),
        Matrix.bandedToeplitz_apply_upper _ _ _ hij hd]
      congr 1; exact Fin.ext (by dsimp [i', j']; omega)
    · rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (by dsimp [i', j']; omega),
        Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (by omega)]
  · obtain rfl : i = j := Fin.ext hij
    rw [show i' = j' from rfl, Matrix.bandedToeplitz_apply_self, Matrix.bandedToeplitz_apply_self]
  · by_cases hd : i.1 - j.1 ≤ 2
    · rw [Matrix.bandedToeplitz_apply_upper _ _ _ (by dsimp [i', j']; omega)
          (by dsimp [i', j']; omega),
        Matrix.bandedToeplitz_apply_lower _ _ _ hij hd]
      congr 1; exact Fin.ext (by dsimp [i', j']; omega)
    · rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (by dsimp [i', j']; omega),
        Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (by omega)]

/-- Real-matrix specialization of spatial inversion symmetry: `ℐ * H * ℐ = H`. -/
theorem inversionMatrix_mul_nnnChainMatrix_mul (N : ℕ) (μ t₁ t₂ : ℝ) :
    inversionMatrix N * nnnChainMatrix N μ t₁ t₂ * inversionMatrix N =
      nnnChainMatrix N μ t₁ t₂ := by
  rw [nnnChainMatrix_def]; exact inversionMatrix_mul_nnnChain_mul N μ t₁ t₂

/-- Every eigenvector `ψ` of a non-degenerate (`finrank = 1`) eigenvalue has definite spatial
inversion parity `σI ∈ {1, -1}`, both on `Fin N` and on its full two-sided `chainEigenSeq`
extension `ξ (N + 1 - j) = σI * ξ j`. -/
theorem nnnChain_simple_eigenvector_inversion_parity {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0)
    (hsimple : Module.finrank K (Module.End.eigenspace
      (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E) = 1)
    {ψ : Fin N → K} (hψ0 : ψ ≠ 0)
    (hψ : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ) :
    ∃ σI : K, (σI = 1 ∨ σI = -1) ∧
      inversionMatrix N *ᵥ ψ = σI • ψ ∧
      (∀ j : Fin N, ψ ⟨N - 1 - j.1, by omega⟩ = σI * ψ j) ∧
      ∀ j : ℤ, chainEigenSeq N μ t₁ t₂ E ψ ((N : ℤ) + 1 - j) =
        σI * chainEigenSeq N μ t₁ t₂ E ψ j := by
  let H := boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0
  let W := Module.End.eigenspace (Matrix.toLin' H) E
  have hcomm : inversionMatrix N * H = H * inversionMatrix N := by
    calc inversionMatrix N * H
        = inversionMatrix N * H * (inversionMatrix N * inversionMatrix N) := by
          rw [inversionMatrix_mul_self, Matrix.mul_one]
      _ = (inversionMatrix N * H * inversionMatrix N) * inversionMatrix N := by
          simp only [Matrix.mul_assoc]
      _ = H * inversionMatrix N := by rw [inversionMatrix_mul_nnnChain_mul]
  have hIψ_mem : inversionMatrix N *ᵥ ψ ∈ W := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hcomm,
      ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul]
  let v : W := ⟨ψ, by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hψ⟩
  have hv0 : v ≠ 0 := fun h ↦ hψ0 (by simpa [v] using congrArg Subtype.val h)
  have htop : Submodule.span K ({v} : Set W) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv0).trans hsimple.symm)
  obtain ⟨σI, hσI⟩ := Submodule.mem_span_singleton.mp
    (show (⟨inversionMatrix N *ᵥ ψ, hIψ_mem⟩ : W) ∈ Submodule.span K ({v} : Set W) by
      rw [htop]; trivial)
  have hIeq : inversionMatrix N *ᵥ ψ = σI • ψ := (congrArg Subtype.val hσI).symm
  have hsq : σI ^ 2 = 1 := smul_left_injective K hψ0 <| by
    calc (σI ^ 2) • ψ = σI • (inversionMatrix N *ᵥ ψ) := by rw [sq, mul_smul, ← hIeq]
      _ = (inversionMatrix N * inversionMatrix N) *ᵥ ψ := by
          rw [← Matrix.mulVec_smul, ← hIeq, Matrix.mulVec_mulVec]
      _ = (1 : K) • ψ := by rw [inversionMatrix_mul_self, Matrix.one_mulVec, one_smul]
  have hentry : ∀ j : Fin N, ψ ⟨N - 1 - j.1, by omega⟩ = σI * ψ j := fun j ↦ by
    simpa [inversionMatrix_mulVec, Pi.smul_apply, smul_eq_mul] using congrFun hIeq j
  obtain ⟨hvals, hN1, hN2⟩ := (nnnChain_mulVec_eq_smul_iff_chainEigenSeq hN ht₂ ψ).mp hψ
  let ξ := chainEigenSeq N μ t₁ t₂ E ψ
  have hξ_rev : ∀ j : ℤ, ξ ((N : ℤ) + 1 - j) = σI * ξ j := by
    refine ((chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ).reflect
      ((N : ℤ) + 1)).eq_of_eq_four_consec
      ((chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ).smul σI) (-1) fun k ↦ ?_
    fin_cases k
    · change ξ ((N : ℤ) + 1 - (-1)) = σI * ξ (-1)
      dsimp [ξ]
      rw [show (N : ℤ) + 1 - (-1) = (N : ℤ) + 2 by ring, hN2, chainEigenSeq_neg_one, mul_zero]
    · change ξ ((N : ℤ) + 1 - 0) = σI * ξ 0
      dsimp [ξ]
      rw [sub_zero, hN1, chainEigenSeq_zero, mul_zero]
    · change ξ ((N : ℤ) + 1 - 1) = σI * ξ 1
      dsimp [ξ]
      rw [show (N : ℤ) + 1 - 1 = (((⟨N - 1, by omega⟩ : Fin N).1 : ℤ) + 1) by simp; omega,
        ← hvals ⟨N - 1, by omega⟩, chainEigenSeq_one hN]
      simpa using hentry ⟨0, hN⟩
    · change ξ ((N : ℤ) + 1 - 2) = σI * ξ 2
      dsimp [ξ]
      by_cases hN2' : 2 ≤ N
      · rw [show (N : ℤ) + 1 - 2 = (((⟨N - 2, by omega⟩ : Fin N).1 : ℤ) + 1) by simp; omega,
          ← hvals ⟨N - 2, by omega⟩, chainEigenSeq_two_of_two_le hN2']
        simpa [show N - 1 - 1 = N - 2 by omega] using hentry ⟨1, hN2'⟩
      · obtain rfl : N = 1 := by omega
        have h2z : chainEigenSeq 1 μ t₁ t₂ E ψ 2 = 0 := by simpa using hN1
        rw [show ((1 : ℕ) : ℤ) + 1 - 2 = 0 by ring, chainEigenSeq_zero, h2z, mul_zero]
  exact ⟨σI, sq_eq_one_iff.mp hsq, hIeq, hentry, hξ_rev⟩

/-- Conditional eigenvector formula when `T_{-2}(N + 2) ≠ 0`: every eigenvector extension `ξ` is a
scalar multiple of `j ↦ T_{-2}(j) * T_{-2}(N + 2) - T_{-2}(N + 1) * T_{-2}(j + 1)`. -/
theorem chainEigenSeq_eq_of_basicTetranacci_ne_zero {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0) {ψ : Fin N → K}
    (hψ : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ)
    (hT : basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) ((N : ℤ) + 2) ≠ 0) (j : ℤ) :
    let ζ := -(E + μ) / t₂
    let η := -t₁ / t₂
    let ξ := chainEigenSeq N μ t₁ t₂ E ψ
    ξ j = (ξ (-2) / basicTetranacci ζ η (-2) ((N : ℤ) + 2)) *
      (basicTetranacci ζ η (-2) j * basicTetranacci ζ η (-2) ((N : ℤ) + 2) -
        basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η (-2) (j + 1)) := by
  intro ζ η ξ
  obtain ⟨_, hN1, _⟩ := (nnnChain_mulVec_eq_smul_iff_chainEigenSeq hN ht₂ ψ).mp hψ
  change ξ ((N : ℤ) + 1) = 0 at hN1
  have hexp (k : ℤ) : ξ k = ξ (-2) * basicTetranacci ζ η (-2) k -
      ξ 1 * basicTetranacci ζ η (-2) (k + 1) := by
    have h := (chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ).eq_sum_basicTetranacci k
    simp only [chainEigenSeq_neg_one, chainEigenSeq_zero, zero_mul, add_zero,
      basicTetranacci_one_eq] at h
    linear_combination h
  have hrel := hexp ((N : ℤ) + 1)
  rw [hN1, show ((N : ℤ) + 1) + 1 = (N : ℤ) + 2 by ring] at hrel
  have hg1 : ξ 1 = ξ (-2) * basicTetranacci ζ η (-2) ((N : ℤ) + 1) /
      basicTetranacci ζ η (-2) ((N : ℤ) + 2) := (eq_div_iff hT).mpr (by linear_combination hrel)
  have hT' : basicTetranacci ζ η (-2) ((N : ℤ) + 2) ≠ 0 := hT
  rw [hexp j, hg1]; field_simp [hT']

/-- Unconditional denominator-free spanning pair of eigenvectors: whenever `boundaryDet = 0`, both
adjugate combinations `u₁` and `u₂` are eigenvectors, and in the non-degenerate (`finrank = 1`)
case at least one is nonzero and spans the eigenspace. -/
theorem nnnChain_adjugate_eigenvectors {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0)
    (hdet : boundaryDet (-(E + μ) / t₂) (-t₁ / t₂) N = 0) :
    let ζ := -(E + μ) / t₂
    let η := -t₁ / t₂
    let u₁ : Fin N → K := fun j ↦
      basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) * basicTetranacci ζ η (-2) ((N : ℤ) + 2) -
        basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 2)
    let u₂ : Fin N → K := fun j ↦
      basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) * basicTetranacci ζ η (-2) ((N : ℤ) + 3) -
        basicTetranacci ζ η (-2) ((N : ℤ) + 2) * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 2)
    boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ u₁ = E • u₁ ∧
      boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ u₂ = E • u₂ ∧
      (Module.finrank K (Module.End.eigenspace
        (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E) = 1 →
        (u₁ ≠ 0 ∨ u₂ ≠ 0) ∧
        ∀ ψ : Fin N → K, boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ →
          ∃ c₁ c₂ : K, ψ = c₁ • u₁ + c₂ • u₂) := by
  intro ζ η u₁ u₂
  have hdet' : basicTetranacci ζ η (-2) ((N : ℤ) + 2) ^ 2 -
      basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η (-2) ((N : ℤ) + 3) = 0 := by
    rwa [boundaryDet_eq] at hdet
  have hmk (a b : K) (hN1 : a * basicTetranacci ζ η (-2) ((N : ℤ) + 1) -
      b * basicTetranacci ζ η (-2) ((N : ℤ) + 2) = 0)
      (hN2 : a * basicTetranacci ζ η (-2) ((N : ℤ) + 2) -
      b * basicTetranacci ζ η (-2) ((N : ℤ) + 3) = 0) :
      boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ
        (fun j : Fin N ↦ a * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) -
          b * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 2)) =
        E • (fun j : Fin N ↦ a * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) -
          b * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 2)) := by
    rw [nnnChain_mulVec_eq_smul_iff_exists_symTetranacci hN ht₂]
    refine ⟨a, b, fun j ↦ by
        rw [symTetranacci_eq_sum_basicTetranacci, basicTetranacci_one_eq]
        simp only [zero_mul, add_zero, show ((j.1 : ℤ) + 1) + 1 = (j.1 : ℤ) + 2 by ring]; ring,
      by rw [symTetranacci_eq_sum_basicTetranacci, basicTetranacci_one_eq]
         simp only [zero_mul, add_zero, show ((N : ℤ) + 1) + 1 = (N : ℤ) + 2 by ring]
         linear_combination hN1,
      by rw [symTetranacci_eq_sum_basicTetranacci, basicTetranacci_one_eq]
         simp only [zero_mul, add_zero, show ((N : ℤ) + 2) + 1 = (N : ℤ) + 3 by ring]
         linear_combination hN2⟩
  have hu₁ : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ u₁ = E • u₁ := by
    convert hmk (basicTetranacci ζ η (-2) ((N : ℤ) + 2)) (basicTetranacci ζ η (-2) ((N : ℤ) + 1))
      (by ring) (by linear_combination hdet') using 2 <;> ext j <;> dsimp [u₁] <;> ring
  have hu₂ : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ u₂ = E • u₂ := by
    convert hmk (basicTetranacci ζ η (-2) ((N : ℤ) + 3)) (basicTetranacci ζ η (-2) ((N : ℤ) + 2))
      (by linear_combination -hdet') (by ring) using 2 <;> ext j <;> dsimp [u₂] <;> ring
  refine ⟨hu₁, hu₂, fun hsimple ↦ ?_⟩
  have hnz : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra hboth; push Not at hboth; obtain ⟨h01, h02⟩ := hboth
    have hcoeff (a b : K) (hN1 : a * basicTetranacci ζ η (-2) ((N : ℤ) + 1) -
        b * basicTetranacci ζ η (-2) ((N : ℤ) + 2) = 0)
        (hzero : ∀ j : Fin N, a * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) -
          b * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 2) = 0) : a = 0 ∧ b = 0 := by
      let ξ := symTetranacci ζ η a 0 0 b
      have hξ (k : ℤ) : ξ k = a * basicTetranacci ζ η (-2) k -
          b * basicTetranacci ζ η (-2) (k + 1) := by
        dsimp [ξ]; rw [symTetranacci_eq_sum_basicTetranacci, basicTetranacci_one_eq]; ring
      have hz2 : ξ 2 = 0 := by
        by_cases hN2 : 2 ≤ N
        · simpa [hξ, show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) + 2 = 3 by ring,
            show (2 : ℤ) + 1 = 3 by ring] using hzero ⟨1, hN2⟩
        · obtain rfl : N = 1 := by omega
          simpa [hξ, show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) + 2 = 3 by ring,
            show (2 : ℤ) + 1 = 3 by ring] using hN1
      have hz := (symTetranacci_isSymTetranacci ζ η a 0 0 b).eq_of_eq_four_consec
        (isSymTetranacci_zero ζ η) (-1) fun k ↦ by
          fin_cases k
          · simp
          · simp
          · change ξ ((-1 : ℤ) + (2 : ℕ)) = 0
            rw [show (-1 : ℤ) + (2 : ℕ) = 1 by ring, hξ]
            simpa [show (1 : ℤ) + 1 = 2 by ring] using hzero ⟨0, hN⟩
          · change ξ ((-1 : ℤ) + (3 : ℕ)) = 0
            rw [show (-1 : ℤ) + (3 : ℕ) = 2 by ring]; exact hz2
      exact ⟨by simpa [ξ] using hz (-2), by simpa [ξ] using hz 1⟩
    have hc1 := hcoeff (basicTetranacci ζ η (-2) ((N : ℤ) + 2))
      (basicTetranacci ζ η (-2) ((N : ℤ) + 1)) (by ring) fun j ↦ by
        have := congrFun h01 j; dsimp [u₁] at this; linear_combination this
    have hc2 := hcoeff (basicTetranacci ζ η (-2) ((N : ℤ) + 3))
      (basicTetranacci ζ η (-2) ((N : ℤ) + 2)) (by linear_combination -hdet') fun j ↦ by
        have := congrFun h02 j; dsimp [u₂] at this; linear_combination this
    have h2eq := (nnnChain_eigenspace_finrank_eq_two_iff hN μ t₁ ht₂ E).mpr ⟨hc1.2, hc1.1, hc2.1⟩
    omega
  refine ⟨hnz, fun ψ hψ ↦ ?_⟩
  let H := boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0
  let W := Module.End.eigenspace (Matrix.toLin' H) E
  have hsp (u : Fin N → K) (hu : H *ᵥ u = E • u) (hu0 : u ≠ 0) : ∃ c : K, ψ = c • u := by
    let v : W := ⟨u, by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hu⟩
    have hv0 : v ≠ 0 := fun h ↦ hu0 (by simpa [v] using congrArg Subtype.val h)
    have htop := Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton hv0).trans hsimple.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨ψ, by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hψ⟩ : W) ∈
        Submodule.span K ({v} : Set W) by rw [htop]; trivial)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  rcases hnz with h1 | h2
  · obtain ⟨c, hc⟩ := hsp u₁ hu₁ h1; exact ⟨c, 0, by simp [hc]⟩
  · obtain ⟨c, hc⟩ := hsp u₂ hu₂ h2; exact ⟨0, c, by simp [hc]⟩

private lemma complex_sin_ne_zero_of_two_cos_ne_pm_two {θ S : ℂ} (hc : 2 * Complex.cos θ = S)
    (h2 : S ≠ 2) (hn2 : S ≠ -2) : Complex.sin θ ≠ 0 := fun hs ↦ by
  have h := Complex.sin_sq_add_cos_sq θ; rw [hs, zero_pow two_ne_zero, zero_add] at h
  rcases mul_eq_zero.mp (show (S - 2) * (S + 2) = 0 by rw [← hc]; linear_combination 4 * h) with
    h' | h'
  · exact h2 (sub_eq_zero.mp h')
  · exact hn2 (eq_neg_of_add_eq_zero_left h')

/-- Fundamental parity-quantization identity: for any nonzero open-boundary symmetric Tetranacci
solution over `ℂ` of definite spatial inversion parity `σI ∈ {1, -1}` in the non-degenerate root
regime (`S₁ ≠ S₂`, `S_{1,2} ≠ ±2`), the standing-wave half-angles `θ₊ = (θ₁ + θ₂)/2` and
`θ₋ = (θ₁ - θ₂)/2` obey `sin((N + 2) θ₊) sin(θ₋) + σI sin(θ₊) sin((N + 2) θ₋) = 0`. -/
theorem parity_quantization_relation {N : ℕ} {ζ η S₁ S₂ θ₁ θ₂ σI : ℂ} {ξ : ℤ → ℂ}
    (hξ : IsSymTetranacci ζ η ξ) (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2))
    (hne : S₁ ≠ S₂) (hS1_ne2 : S₁ ≠ 2) (hS1_neg2 : S₁ ≠ -2)
    (hS2_ne2 : S₂ ≠ 2) (hS2_neg2 : S₂ ≠ -2)
    (hcos1 : 2 * Complex.cos θ₁ = S₁) (hcos2 : 2 * Complex.cos θ₂ = S₂)
    (hσ : σI = 1 ∨ σI = -1) (hξ_nz : ∃ j : ℤ, ξ j ≠ 0)
    (hm1 : ξ (-1) = 0) (h0 : ξ 0 = 0)
    (hinv : ∀ j : ℤ, ξ ((N : ℤ) + 1 - j) = σI * ξ j) :
    let M : ℂ := (N : ℂ) + 2
    Complex.sin (M * ((θ₁ + θ₂) / 2)) * Complex.sin ((θ₁ - θ₂) / 2) +
      σI * Complex.sin ((θ₁ + θ₂) / 2) * Complex.sin (M * ((θ₁ - θ₂) / 2)) = 0 := by
  intro M; set g1 := ξ 1; set g2 := ξ (-2)
  have hgnz : g1 ≠ 0 ∨ g2 ≠ 0 := by
    by_contra h; push Not at h; rcases hξ_nz with ⟨j, hj⟩
    exact hj (hξ.eq_of_eq_init (isSymTetranacci_zero ζ η) h.2 hm1 h0 h.1 j)
  have hsin1 := complex_sin_ne_zero_of_two_cos_ne_pm_two hcos1 hS1_ne2 hS1_neg2
  have hsin2 := complex_sin_ne_zero_of_two_cos_ne_pm_two hcos2 hS2_ne2 hS2_neg2
  let v₁ : ℤ → ℂ := fun j ↦ g1 * genFibPoly S₁ (j + 1) - g2 * genFibPoly S₁ j
  let v₂ : ℤ → ℂ := fun j ↦ g2 * genFibPoly S₂ j - g1 * genFibPoly S₂ (j + 1)
  have hsum (j : ℤ) : (S₁ - S₂) * ξ j = v₁ j + v₂ j := by
    have h := hξ.sub_mul_eq_genFibPoly hadd hmul j
    rw [hm1, h0] at h; dsimp [v₁, v₂, g1, g2]; linear_combination h
  have hv_rec (S a b : ℂ) (j : ℤ) :
      (a * genFibPoly S (j + 1 + 1) + b * genFibPoly S (j + 1)) -
        S * (a * genFibPoly S (j + 1) + b * genFibPoly S j) +
        (a * genFibPoly S (j - 1 + 1) + b * genFibPoly S (j - 1)) = 0 := by
    have ha := genFibPoly_add_one S (j + 1); have hb := genFibPoly_add_one S j
    rw [show j + 1 - 1 = j by ring] at ha; rw [show j - 1 + 1 = j by ring]
    linear_combination a * ha + b * hb
  have hv1_eq (j : ℤ) : v₁ j = ξ (j + 1) - S₂ * ξ j + ξ (j - 1) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    have r1 := hv_rec S₁ g1 (-g2) j; have r2 := hv_rec S₂ (-g1) g2 j
    have s1 := hsum (j + 1); have s0 := hsum j; have sm1 := hsum (j - 1)
    dsimp [v₁, v₂] at s1 s0 sm1 ⊢
    linear_combination -s1 + S₂ * s0 - sm1 - r1 - r2
  have hv2_eq (j : ℤ) : v₂ j = -(ξ (j + 1) - S₁ * ξ j + ξ (j - 1)) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    have r1 := hv_rec S₁ g1 (-g2) j; have r2 := hv_rec S₂ (-g1) g2 j
    have s1 := hsum (j + 1); have s0 := hsum j; have sm1 := hsum (j - 1)
    dsimp [v₁, v₂] at s1 s0 sm1 ⊢
    linear_combination s1 - S₁ * s0 + sm1 + r1 + r2
  have hv1_inv (j : ℤ) : v₁ ((N : ℤ) + 1 - j) = σI * v₁ j := by
    rw [hv1_eq, hv1_eq, show (N : ℤ) + 1 - j + 1 = (N : ℤ) + 1 - (j - 1) by ring,
      show (N : ℤ) + 1 - j - 1 = (N : ℤ) + 1 - (j + 1) by ring,
      hinv (j - 1), hinv j, hinv (j + 1)]; ring
  have hv2_inv (j : ℤ) : v₂ ((N : ℤ) + 1 - j) = σI * v₂ j := by
    rw [hv2_eq, hv2_eq, show (N : ℤ) + 1 - j + 1 = (N : ℤ) + 1 - (j - 1) by ring,
      show (N : ℤ) + 1 - j - 1 = (N : ℤ) + 1 - (j + 1) by ring,
      hinv (j - 1), hinv j, hinv (j + 1)]; ring
  have heq_sin (θ S : ℂ) (hcos : 2 * Complex.cos θ = S) (hsin : Complex.sin θ ≠ 0)
      (h0_r : g1 * genFibPoly S ((N : ℤ) + 2) - g2 * genFibPoly S ((N : ℤ) + 1) = σI * g1)
      (hm1_r : g1 * genFibPoly S ((N : ℤ) + 3) - g2 * genFibPoly S ((N : ℤ) + 2) = σI * g2) :
      (σI = 1 → g1 * Complex.cos ((M + 1) / 2 * θ) - g2 * Complex.cos ((M - 1) / 2 * θ) = 0) ∧
      (σI = -1 → g1 * Complex.sin ((M + 1) / 2 * θ) - g2 * Complex.sin ((M - 1) / 2 * θ) = 0) := by
    have p1 := genFibPoly_two_mul_complex_cos_mul_sin θ ((N : ℤ) + 1)
    have p2 := genFibPoly_two_mul_complex_cos_mul_sin θ ((N : ℤ) + 2)
    have p3 := genFibPoly_two_mul_complex_cos_mul_sin θ ((N : ℤ) + 3)
    rw [hcos, show (((N : ℤ) + 1 : ℤ) : ℂ) * θ = (M - 1) * θ by dsimp [M]; push_cast; ring] at p1
    rw [hcos, show (((N : ℤ) + 2 : ℤ) : ℂ) * θ = M * θ by dsimp [M]; push_cast; ring] at p2
    rw [hcos, show (((N : ℤ) + 3 : ℤ) : ℂ) * θ = (M + 1) * θ by dsimp [M]; push_cast; ring] at p3
    have eA : g1 * (Complex.sin (M * θ) - σI * Complex.sin θ) -
        g2 * Complex.sin ((M - 1) * θ) = 0 := by
      linear_combination Complex.sin θ * h0_r - g1 * p2 + g2 * p1
    have eB : g1 * Complex.sin ((M + 1) * θ) -
        g2 * (Complex.sin (M * θ) + σI * Complex.sin θ) = 0 := by
      linear_combination Complex.sin θ * hm1_r - g1 * p3 + g2 * p2
    set α := (M + 1) / 2 * θ; set β := (M - 1) / 2 * θ
    have hadd' : M * θ = α + β := by dsimp [α, β]; ring
    have hsub' : θ = α - β := by dsimp [α, β]; ring
    have hM1 : (M - 1) * θ = 2 * β := by dsimp [β]; ring
    have hM3 : (M + 1) * θ = 2 * α := by dsimp [α]; ring
    have hsd : Complex.sin θ = Complex.sin α * Complex.cos β - Complex.cos α * Complex.sin β := by
      rw [hsub', Complex.sin_sub]
    constructor
    · rintro rfl
      rw [hM1, hadd', hsub', Complex.sin_add, Complex.sin_sub, Complex.sin_two_mul] at eA
      rw [hM3, hadd', hsub', Complex.sin_add, Complex.sin_sub, Complex.sin_two_mul] at eB
      by_cases hsβ : Complex.sin β = 0
      · exact (mul_eq_zero.mp (show 2 * Complex.sin α *
          (g1 * Complex.cos α - g2 * Complex.cos β) = 0 by linear_combination eB)).resolve_left
          (mul_ne_zero two_ne_zero fun h ↦ hsin (by rw [hsd, h, hsβ]; ring))
      · exact (mul_eq_zero.mp (show 2 * Complex.sin β *
          (g1 * Complex.cos α - g2 * Complex.cos β) = 0 by linear_combination eA)).resolve_left
          (mul_ne_zero two_ne_zero hsβ)
    · rintro rfl
      rw [hM1, hadd', hsub', Complex.sin_add, Complex.sin_sub, Complex.sin_two_mul] at eA
      rw [hM3, hadd', hsub', Complex.sin_add, Complex.sin_sub, Complex.sin_two_mul] at eB
      by_cases hcβ : Complex.cos β = 0
      · exact (mul_eq_zero.mp (show 2 * Complex.cos α *
          (g1 * Complex.sin α - g2 * Complex.sin β) = 0 by linear_combination eB)).resolve_left
          (mul_ne_zero two_ne_zero fun h ↦ hsin (by rw [hsd, h, hcβ]; ring))
      · exact (mul_eq_zero.mp (show 2 * Complex.cos β *
          (g1 * Complex.sin α - g2 * Complex.sin β) = 0 by linear_combination eA)).resolve_left
          (mul_ne_zero two_ne_zero hcβ)
  have hr1 := heq_sin θ₁ S₁ hcos1 hsin1
    (by have h := hv1_inv 0; dsimp [v₁] at h
        simp only [sub_zero, show ((N : ℤ) + 1) + 1 = (N : ℤ) + 2 by ring,
          genFibPoly_zero, genFibPoly_one, mul_zero, mul_one, sub_zero] at h
        exact h)
    (by have h := hv1_inv (-1); dsimp [v₁] at h
        simp only [show (N : ℤ) + 1 - (-1) = (N : ℤ) + 2 by ring,
          show ((N : ℤ) + 2) + 1 = (N : ℤ) + 3 by ring,
          genFibPoly_neg_one, genFibPoly_zero, mul_neg_one, mul_zero, zero_sub] at h
        linear_combination h)
  have hr2 := heq_sin θ₂ S₂ hcos2 hsin2
    (by have h := hv2_inv 0; dsimp [v₂] at h
        simp only [sub_zero, show ((N : ℤ) + 1) + 1 = (N : ℤ) + 2 by ring,
          genFibPoly_zero, genFibPoly_one, mul_zero, mul_one, zero_sub] at h
        linear_combination -h)
    (by have h := hv2_inv (-1); dsimp [v₂] at h
        simp only [show (N : ℤ) + 1 - (-1) = (N : ℤ) + 2 by ring,
          show ((N : ℤ) + 2) + 1 = (N : ℤ) + 3 by ring,
          genFibPoly_neg_one, genFibPoly_zero, mul_neg_one, mul_zero, sub_zero] at h
        linear_combination -h)
  set θp := (θ₁ + θ₂) / 2; set θm := (θ₁ - θ₂) / 2
  have hdet0 {a1 b1 a2 b2 : ℂ} (e1 : g1 * a1 - g2 * b1 = 0) (e2 : g1 * a2 - g2 * b2 = 0) :
      a1 * b2 - b1 * a2 = 0 := by
    rcases hgnz with h | h
    · exact (mul_eq_zero.mp (show g1 * (a1 * b2 - b1 * a2) = 0 by
        linear_combination b2 * e1 - b1 * e2)).resolve_left h
    · exact (mul_eq_zero.mp (show g2 * (a1 * b2 - b1 * a2) = 0 by
        linear_combination a2 * e1 - a1 * e2)).resolve_left h
  have c1 : (M + 1) / 2 * θ₁ = (M * θp + θm) / 2 + (M * θm + θp) / 2 := by dsimp [θp, θm]; ring
  have c2 : (M - 1) / 2 * θ₂ = (M * θp + θm) / 2 - (M * θm + θp) / 2 := by dsimp [θp, θm]; ring
  have c3 : (M - 1) / 2 * θ₁ = (M * θp - θm) / 2 + (M * θm - θp) / 2 := by dsimp [θp, θm]; ring
  have c4 : (M + 1) / 2 * θ₂ = (M * θp - θm) / 2 - (M * θm - θp) / 2 := by dsimp [θp, θm]; ring
  rcases hσ with rfl | rfl
  · have hdet := hdet0 (hr1.1 rfl) (hr2.1 rfl)
    have hprod (x y : ℂ) : 2 * (Complex.cos (x / 2 + y / 2) * Complex.cos (x / 2 - y / 2)) =
        Complex.cos x + Complex.cos y := by
      have h (A B : ℂ) : 2 * (Complex.cos A * Complex.cos B) =
          Complex.cos (A + B) + Complex.cos (A - B) := by
        rw [Complex.cos_add, Complex.cos_sub]; ring
      simpa [show (x / 2 + y / 2) + (x / 2 - y / 2) = x by ring,
        show (x / 2 + y / 2) - (x / 2 - y / 2) = y by ring] using h (x / 2 + y / 2) (x / 2 - y / 2)
    have h1 := hprod (M * θp + θm) (M * θm + θp); have h2 := hprod (M * θp - θm) (M * θm - θp)
    rw [← c1, ← c2, Complex.cos_add, Complex.cos_add] at h1
    rw [← c3, ← c4, Complex.cos_sub, Complex.cos_sub] at h2
    linear_combination (h1 - h2 - 2 * hdet) / 2
  · have hdet := hdet0 (hr1.2 rfl) (hr2.2 rfl)
    have hprod (x y : ℂ) : 2 * (Complex.sin (x / 2 + y / 2) * Complex.sin (x / 2 - y / 2)) =
        Complex.cos y - Complex.cos x := by
      have h (A B : ℂ) : 2 * (Complex.sin A * Complex.sin B) =
          Complex.cos (A - B) - Complex.cos (A + B) := by
        rw [Complex.cos_add, Complex.cos_sub]; ring
      simpa [show (x / 2 + y / 2) + (x / 2 - y / 2) = x by ring,
        show (x / 2 + y / 2) - (x / 2 - y / 2) = y by ring] using h (x / 2 + y / 2) (x / 2 - y / 2)
    have h1 := hprod (M * θp + θm) (M * θm + θp); have h2 := hprod (M * θp - θm) (M * θm - θp)
    rw [← c1, ← c2, Complex.cos_add, Complex.cos_add] at h1
    rw [← c3, ← c4, Complex.cos_sub, Complex.cos_sub] at h2
    linear_combination -(h1 - h2 - 2 * hdet) / 2

/-- Parity-branch law `s_Q * σI = -1`: for every non-degenerate (`finrank = 1`) eigenvalue of
`nnnChainMatrix N μ t₁ t₂` in the distinct non-exceptional root regime (`S₁ ≠ S₂`, `S_{1,2} ≠ ±2`),
the quantization branch sign `s_Q` and spatial inversion parity `σI` satisfy `s_Q * σI = -1`. -/
theorem branch_mul_parity_eq_neg_one {N : ℕ} (hN : 1 ≤ N) {μ t₁ t₂ E σI : ℝ} (ht₂ : t₂ ≠ 0)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix N μ t₁ t₂))
      E) = 1)
    {ψ : Fin N → ℝ} (hψ0 : ψ ≠ 0) (hψ : nnnChainMatrix N μ t₁ t₂ *ᵥ ψ = E • ψ)
    (hσ_val : σI = 1 ∨ σI = -1) (hI : inversionMatrix N *ᵥ ψ = σI • ψ)
    {S₁ S₂ θ₁ θ₂ sQ : ℂ}
    (hadd : S₁ + S₂ = ((-t₁ / t₂ : ℝ) : ℂ)) (hmul : S₁ * S₂ = -((-(E + μ) / t₂ : ℝ) + 2 : ℂ))
    (hne : S₁ ≠ S₂) (hS1_ne2 : S₁ ≠ 2) (hS1_neg2 : S₁ ≠ -2)
    (hS2_ne2 : S₂ ≠ 2) (hS2_neg2 : S₂ ≠ -2)
    (hcos1 : 2 * Complex.cos θ₁ = S₁) (hcos2 : 2 * Complex.cos θ₂ = S₂)
    (hbranch :
      Complex.sin (((N : ℂ) + 2) * ((θ₁ + θ₂) / 2)) / Complex.sin ((θ₁ + θ₂) / 2) =
        sQ * (Complex.sin (((N : ℂ) + 2) * ((θ₁ - θ₂) / 2)) / Complex.sin ((θ₁ - θ₂) / 2))) :
    sQ * (σI : ℂ) = -1 ∧ sQ = -(σI : ℂ) := by
  rw [nnnChainMatrix_def] at hsimple hψ
  obtain ⟨σI', _, hI', _, hξ_inv⟩ :=
    nnnChain_simple_eigenvector_inversion_parity hN ht₂ hsimple hψ0 hψ
  have hσ_eq : σI = σI' := smul_left_injective ℝ hψ0 (hI.symm.trans hI')
  subst hσ_eq
  let ξR := chainEigenSeq N μ t₁ t₂ E ψ
  let ξC : ℤ → ℂ := fun j ↦ (ξR j : ℂ)
  have hξC_tet : IsSymTetranacci ((-(E + μ) / t₂ : ℝ) : ℂ) ((-t₁ / t₂ : ℝ) : ℂ) ξC := by
    rw [isSymTetranacci_iff]; intro j
    dsimp [ξC, ξR]
    exact_mod_cast (isSymTetranacci_iff _ _ _).mp (chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ) j
  have hξC_nz : ∃ j : ℤ, ξC j ≠ 0 := by
    obtain ⟨hvals, _, _⟩ := (nnnChain_mulVec_eq_smul_iff_chainEigenSeq hN ht₂ ψ).mp hψ
    have ⟨k, hk⟩ : ∃ k : Fin N, ψ k ≠ 0 := by
      by_contra h; push Not at h; exact hψ0 (_root_.funext h)
    exact ⟨(k.1 : ℤ) + 1, by
      dsimp [ξC, ξR]; rw [← hvals k]; exact Complex.ofReal_ne_zero.mpr hk⟩
  have hrel := parity_quantization_relation (N := N) (σI := (σI : ℂ)) hξC_tet hadd hmul hne
    hS1_ne2 hS1_neg2 hS2_ne2 hS2_neg2 hcos1 hcos2 (by rcases hσ_val with rfl | rfl <;> simp)
    hξC_nz (by dsimp [ξC, ξR]; rw [chainEigenSeq_neg_one]; simp)
    (by dsimp [ξC, ξR]; rw [chainEigenSeq_zero]; simp)
    (fun j ↦ by dsimp [ξC, ξR]; exact_mod_cast hξ_inv j)
  dsimp only at hrel
  set M : ℂ := (N : ℂ) + 2; set θp := (θ₁ + θ₂) / 2; set θm := (θ₁ - θ₂) / 2
  have hsinp : Complex.sin θp ≠ 0 := by
    simpa [θp] using sin_kPlus_ne_zero (d := 1) hne (by simpa using hcos1) (by simpa using hcos2)
  have hsinm : Complex.sin θm ≠ 0 := by
    simpa [θm] using sin_kMinus_ne_zero (d := 1) hne (by simpa using hcos1) (by simpa using hcos2)
  have hsin1 := complex_sin_ne_zero_of_two_cos_ne_pm_two hcos1 hS1_ne2 hS1_neg2
  have hsin2 := complex_sin_ne_zero_of_two_cos_ne_pm_two hcos2 hS2_ne2 hS2_neg2
  have hnotboth : ¬ (Complex.sin (M * θp) = 0 ∧ Complex.sin (M * θm) = 0) := by
    rintro ⟨hp0, hm0⟩
    have hM1 : M * θ₁ = M * θp + M * θm := by dsimp [θp, θm]; ring
    have hM2 : M * θ₂ = M * θp - M * θm := by dsimp [θp, θm]; ring
    have hs1 : Complex.sin (M * θ₁) = 0 := by rw [hM1, Complex.sin_add, hp0, hm0]; ring
    have hs2 : Complex.sin (M * θ₂) = 0 := by rw [hM2, Complex.sin_sub, hp0, hm0]; ring
    have hc_eq : Complex.cos (M * θ₁) = Complex.cos (M * θ₂) := by
      rw [hM1, hM2, Complex.cos_add, Complex.cos_sub, hp0, hm0]; ring
    have hphi_eq (k : ℤ) (hk : genFibPoly S₁ k = genFibPoly S₂ k) :
        basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) k = 0 := by
      apply Complex.ofReal_injective
      change Complex.ofRealHom (basicTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (-2) k) = 0
      rw [map_basicTetranacci Complex.ofRealHom]
      have hd := sub_mul_basicTetranacci_neg_two hadd hmul k
      rw [hk, sub_self] at hd
      exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)
    have hphiM (S θ : ℂ) (hc : 2 * Complex.cos θ = S) (hs : Complex.sin θ ≠ 0)
        (hsM : Complex.sin (M * θ) = 0) :
        genFibPoly S ((N : ℤ) + 2) = 0 ∧ genFibPoly S ((N : ℤ) + 1) = -Complex.cos (M * θ) ∧
          genFibPoly S ((N : ℤ) + 3) = Complex.cos (M * θ) := by
      have p1 := genFibPoly_two_mul_complex_cos_mul_sin θ ((N : ℤ) + 1)
      have p2 := genFibPoly_two_mul_complex_cos_mul_sin θ ((N : ℤ) + 2)
      have p3 := genFibPoly_two_mul_complex_cos_mul_sin θ ((N : ℤ) + 3)
      rw [hc, show (((N : ℤ) + 1 : ℤ) : ℂ) * θ = M * θ - θ by push_cast; simp [M]; ring,
        Complex.sin_sub, hsM] at p1
      rw [hc, show (((N : ℤ) + 2 : ℤ) : ℂ) * θ = M * θ by push_cast; simp [M], hsM] at p2
      rw [hc, show (((N : ℤ) + 3 : ℤ) : ℂ) * θ = M * θ + θ by push_cast; simp [M]; ring,
        Complex.sin_add, hsM] at p3
      exact ⟨(mul_eq_zero.mp p2).resolve_right hs,
        mul_right_cancel₀ hs (by linear_combination p1),
        mul_right_cancel₀ hs (by linear_combination p3)⟩
    obtain ⟨a2, a1, a3⟩ := hphiM S₁ θ₁ hcos1 hsin1 hs1
    obtain ⟨b2, b1, b3⟩ := hphiM S₂ θ₂ hcos2 hsin2 hs2
    have h2eq := (nnnChain_eigenspace_finrank_eq_two_iff hN μ t₁ ht₂ E).mpr
      ⟨hphi_eq _ (by rw [a1, b1, hc_eq]), hphi_eq _ (a2.trans b2.symm),
       hphi_eq _ (by rw [a3, b3, hc_eq])⟩
    omega
  have hsinMm : Complex.sin (M * θm) ≠ 0 := fun hm0 ↦ by
    rw [hm0, mul_zero, add_zero] at hrel
    exact hnotboth ⟨(mul_eq_zero.mp hrel).resolve_right hsinm, hm0⟩
  have hdiv : Complex.sin (M * θp) / Complex.sin θp =
      -(σI : ℂ) * (Complex.sin (M * θm) / Complex.sin θm) := by
    field_simp [hsinp, hsinm]; linear_combination hrel
  have hsQ_eq : sQ = -(σI : ℂ) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show (sQ + (σI : ℂ)) *
      (Complex.sin (M * θm) / Complex.sin θm) = 0 by
        linear_combination hdiv - hbranch)).resolve_right
      (div_ne_zero hsinMm hsinm))
  exact ⟨by rw [hsQ_eq]; rcases hσ_val with rfl | rfl <;> norm_num, hsQ_eq⟩

end InversionSymmetry

end Papers.arxiv_2208_10527
