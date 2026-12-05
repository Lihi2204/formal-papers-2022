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

public import Papers.arxiv_2205_15384.LowDimensions
public import Papers.arxiv_2205_15384.Symmetries

import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Low-Dimensional Proper Symmetry Criterion (Proposition 2)

This module formalizes Proposition 2 from Section 1 of
I. A. Tlyustangelov, *Proper symmetries of 3-dimensional continued fractions*
(`arXiv:2205.15384v1`), under standard Lean axioms:
- In dimension `n = 2` (1-dimensional continued fractions), `CF(l₁, l₂) ∈ 𝔘₁` has a proper
  palindromic symmetry if and only if there exists a quadratic algebraic number `ω` (with real
  conjugate `ω'`) such that `(1, α) ~ (1, ω)` and `ω + ω' ∈ {0, 1}`.

It also exports reusable helper lemmas for rational-eigenvalue exclusion, fixed points on Klein
sails along interior vectors, `GLₙ(ℤ)` inversion, and real embeddings of algebraic roots, used in
the 2-dimensional continued fraction criterion (Proposition 3).

## Main declarations

* `Papers.arxiv_2205_15384.hasProperPalindromicSymmetry_two_dim_iff`: 1-dimensional proper
  symmetry criterion (Proposition 2, ).

## Source correspondence

* Section 1, Proposition 2:
  `hasProperPalindromicSymmetry_two_dim_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Helper lemmas for trace-0 / trace-1 matrices and Klein sail fixed points -/

/-- Every symmetry `G ∈ Sym_ℤ(CF(l))` sends any nonzero vector in `lᵢ` to a nonzero scalar
multiple of a basis vector in `l_{σ_G(i)}`. -/
theorem prod_ne_zero_of_isAlgebraicCF {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symGroup l)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (hb : ∀ i, b i ∈ l i) :
    ∀ i, ∃ μ : ℝ, μ ≠ 0 ∧ glLinearEquiv G (b i) = μ • b (permOfSym hl ⟨G, hG⟩ i) := by
  intro i
  have hmem : glLinearEquiv G (b i) ∈ l (permOfSym hl ⟨G, hG⟩ i) := by
    rw [← map_eq_apply_permOfSym hl ⟨G, hG⟩ i]
    exact Submodule.mem_map_of_mem (hb i)
  have ⟨A, _, hAl⟩ := hl
  have hspan_dim := (isSpanningLineFamily_iff.mp (isEigenspaceFamily_iff.mp hAl).1).1
    (permOfSym hl ⟨G, hG⟩ i)
  have hb_ne := b.ne_zero (permOfSym hl ⟨G, hG⟩ i)
  have hsp : Submodule.span ℝ {b (permOfSym hl ⟨G, hG⟩ i)} = l (permOfSym hl ⟨G, hG⟩ i) :=
    span_singleton_eq_of_finrank_eq_one hspan_dim (hb _) hb_ne
  rw [← hsp, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨μ, hμ⟩
  refine ⟨μ, ?_, hμ.symm⟩
  intro hμ0
  rw [hμ0, zero_smul] at hμ
  exact b.ne_zero i ((glLinearEquiv G).map_eq_zero_iff.mp hμ.symm)

/-- Irrationality of eigenvalues of `G ≠ ±I` on invariant lines: no matrix `G ∈ GLₙ(ℤ) \ {±I}` can
have a rational eigenvalue on an invariant line `l_{j₀}` of an algebraic continued fraction
`CF(l)`. -/
theorem rational_eigen_ne {n : ℕ} (hn : 0 < n)
    {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hG_ne : G ≠ 1 ∧ G ≠ -1) (j₀ : Fin n) {v : Fin n → ℝ} (hv0 : v ∈ l j₀) (hv_ne : v ≠ 0)
    {μ : ℝ} (hGv : glLinearEquiv G v = μ • v) :
    ¬ ∃ q : ℚ, (q : ℝ) = μ := by
  rintro ⟨q, rfl⟩
  have ⟨A, hA, hAl⟩ := hl
  obtain ⟨_, hAv⟩ := exists_eigenvalue_of_mem_invt_line A
    ((isSpanningLineFamily_iff.mp (isEigenspaceFamily_iff.mp hAl).1).1 j₀)
    ((isEigenspaceFamily_iff.mp hAl).2 j₀) hv0 hv_ne
  have hli := linearIndependent_rat_of_eigenvector_isHyperbolicGL hA hv_ne hAv
  let GM : Matrix (Fin n) (Fin n) ℚ := G.1.map (Int.cast : ℤ → ℚ)
  let N : Matrix (Fin n) (Fin n) ℚ := GM - q • (1 : Matrix (Fin n) (Fin n) ℚ)
  have hN_zero : N = 0 := by
    ext i j
    have hi := congr_fun hGv i
    rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct] at hi
    have hsum : ∑ k : Fin n, (N i k : ℝ) * v k = 0 := by
      have hsub : (∑ k : Fin n, ((G.1 i k : ℤ) : ℝ) * v k) - (q : ℝ) * v i = 0 := by
        simpa [Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mpr hi
      have hterm : ∑ k : Fin n, (N i k : ℝ) * v k =
          ∑ k : Fin n, (((G.1 i k : ℤ) : ℝ) * v k -
            (if i = k then (q : ℝ) * v k else 0)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [N, GM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Rat.cast_sub]
        split_ifs with hik <;> simp [hik]; ring
      rw [hterm, Finset.sum_sub_distrib]
      simpa using hsub
    exact Fintype.linearIndependent_iff.mp hli (fun k ↦ N i k)
      (by simpa [Algebra.smul_def] using hsum) j
  have hGM_eq : GM = q • (1 : Matrix (Fin n) (Fin n) ℚ) := sub_eq_zero.mp hN_zero
  have hdet_q : q ^ n = 1 ∨ q ^ n = -1 := by
    have hdetGM : GM.det = 1 ∨ GM.det = -1 := by
      have hu : IsUnit G.1.det := Matrix.isUnit_det_of_invertible G.1
      have hdet_cast : GM.det = (G.1.det : ℚ) := by
        simpa [GM] using (RingHom.map_det (Int.castRingHom ℚ) G.1).symm
      rw [hdet_cast]
      rcases Int.isUnit_iff.mp hu with h1 | hm1
      · left; exact_mod_cast h1
      · right; exact_mod_cast hm1
    have hdet_diag : GM.det = q ^ n := by
      rw [hGM_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact hdet_diag ▸ hdetGM
  have hq_pm : q = 1 ∨ q = -1 := by
    have hq_sq : (q ^ 2) ^ n = 1 := by
      rcases hdet_q with h1 | hm1
      · calc (q ^ 2) ^ n = (q ^ n) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [h1]
          _ = 1 := one_pow 2
      · calc (q ^ 2) ^ n = (q ^ n) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [hm1]
          _ = 1 := by norm_num
    have hq2_le : q ^ 2 = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (q ^ 2) ^ n < 1 := pow_lt_one₀ (sq_nonneg q) hlt hn.ne'
        linarith
      · have h1 : 1 < (q ^ 2) ^ n := one_lt_pow₀ hgt hn.ne'
        linarith
    rcases sq_eq_one_iff.mp hq2_le with h1 | hm1
    · exact Or.inl h1
    · exact Or.inr hm1
  rcases hq_pm with rfl | rfl
  · apply hG_ne.1
    ext i j
    have hij := congr_fun (congr_fun hGM_eq i) j
    by_cases heq : i = j
    · subst heq
      simp only [GM, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at hij
      have hij' : ((G.1 i i : ℤ) : ℚ) = (1 : ℚ) := hij
      have hi : G.1 i i = 1 := by exact_mod_cast hij'
      change G.1 i i = (1 : Matrix (Fin n) (Fin n) ℤ) i i
      simp [hi]
    · simp only [GM, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, heq, ↓reduceIte,
        smul_eq_mul, mul_zero] at hij
      have hij' : ((G.1 i j : ℤ) : ℚ) = (0 : ℚ) := hij
      have hi : G.1 i j = 0 := by exact_mod_cast hij'
      change G.1 i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j
      simp [hi, heq]
  · apply hG_ne.2
    ext i j
    have hij := congr_fun (congr_fun hGM_eq i) j
    by_cases heq : i = j
    · subst heq
      simp only [GM, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at hij
      have hij' : ((G.1 i i : ℤ) : ℚ) = (-1 : ℚ) := hij
      have hi : G.1 i i = -1 := by exact_mod_cast hij'
      simp [hi]
    · simp only [GM, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, heq, ↓reduceIte,
        smul_eq_mul, mul_zero] at hij
      have hij' : ((G.1 i j : ℤ) : ℚ) = (0 : ℚ) := hij
      have hi : G.1 i j = 0 := by exact_mod_cast hij'
      simp [hi, heq]

/-- Any symmetry fixing a vector in the interior of a simplicial cone of `CF(l)` fixes a
scaled representative lying on the corresponding Klein sail of `CF(l)`. -/
theorem exists_fixed_point_on_sail_of_eigenvec_one {n : ℕ} (hn : 0 < n)
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (_hG : G ∈ symGroup l)
    {x₀ : Fin n → ℝ} (hx₀_fix : glLinearEquiv G x₀ = x₀)
    (hx₀_nonneg : ∃ (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)),
      (∀ i, b i ∈ l i) ∧ ∀ i, 0 < b.repr x₀ i) :
    ∃ x ∈ continuedFraction l, glLinearEquiv G x = x := by
  rcases hx₀_nonneg with ⟨b, hb, hpos⟩
  let C : Set (Fin n → ℝ) := simplicialCone b
  have hC_mem : C ∈ simplicialCones l := by
    rw [mem_simplicialCones_iff]
    exact ⟨b, fun i ↦ ⟨hb i, b.ne_zero i⟩, rfl⟩
  have hC_irr : IsIrrationalSimplicialCone C := by
    rcases hl with ⟨A, hA, hAl⟩
    exact isIrrationalSimplicialCone_of_eigenspaceFamily hA hAl hC_mem
  have hx₀_int : x₀ ∈ interior C := by
    rw [mem_interior_simplicialCone_iff]
    exact hpos
  obtain ⟨t, _, ht_mem⟩ := exists_mem_kleinSail_of_interior_ray hn hC_irr hx₀_int
  refine ⟨t • x₀, mem_continuedFraction_iff.mpr ⟨C, hC_mem, ht_mem⟩, ?_⟩
  rw [map_smul, hx₀_fix]

/-! ### Dimension 2 (1-dimensional continued fractions, Proposition 2) -/

private theorem two_dim_sym_mat_of_proper {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin 2) ℤ}
    (hG : IsProperSymmetry hl G) :
    ∃ (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)) (μ₁ μ₂ : ℝ),
      (∀ i, b i ∈ l i) ∧ μ₁ * μ₂ = 1 ∧
      glLinearEquiv G (b 0) = μ₂ • b 1 ∧ glLinearEquiv G (b 1) = μ₁ • b 0 := by
  rcases hG with ⟨⟨hG_sym, hG_ndir⟩, C, hC, x, hx_sail, hx_fix⟩
  have hperm_ne : permOfSym hl ⟨G, hG_sym⟩ ≠ 1 := fun h1 ↦ hG_ndir ⟨hG_sym, h1⟩
  have hperm_swap : permOfSym hl ⟨G, hG_sym⟩ = Equiv.swap 0 1 := by
    have hfin : ∀ σ : Equiv.Perm (Fin 2), σ ≠ 1 → σ = Equiv.swap 0 1 := by decide
    exact hfin _ hperm_ne
  rcases hl with ⟨A, hA, hAl⟩
  rw [mem_simplicialCones_iff] at hC
  rcases hC with ⟨v, hv, rfl⟩
  let b := (isEigenspaceFamily_iff.mp hAl).1.basisOfVectors v hv
  have hb : ∀ i, b i ∈ l i := fun i ↦ by simpa [b] using (hv i).1
  have hC_eq : simplicialCone v = simplicialCone b := by
    congr 1; funext i; exact (IsSpanningLineFamily.basisOfVectors_apply _ v hv i).symm
  have hC_irr : IsIrrationalSimplicialCone (simplicialCone b) :=
    isIrrationalSimplicialCone_of_eigenspaceFamily hA hAl
      (mem_simplicialCones_iff.mpr ⟨b, fun i ↦ ⟨hb i, b.ne_zero i⟩, rfl⟩)
  have hx_int : x ∈ interior (simplicialCone b) :=
    kleinSail_subset_interior_of_isIrrational hC_irr (hC_eq ▸ hx_sail)
  have hx_pos : ∀ i, 0 < b.repr x i := (mem_interior_simplicialCone_iff b x).mp hx_int
  rcases prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym b hb 0 with ⟨μ₂, _, hG0⟩
  rcases prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym b hb 1 with ⟨μ₁, _, hG1⟩
  rw [hperm_swap] at hG0 hG1
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hG0 hG1
  have hx_eq : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
    have hsum := b.sum_repr x
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm
  have hGx : glLinearEquiv G x = (b.repr x 1 * μ₁) • b 0 + (b.repr x 0 * μ₂) • b 1 := by
    conv_lhs => rw [hx_eq]
    rw [map_add, map_smul, map_smul, hG0, hG1, smul_smul, smul_smul, add_comm]
  have hcomb' : (b.repr x 1 * μ₁) • b 0 + (b.repr x 0 * μ₂) • b 1 =
      b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
    calc (b.repr x 1 * μ₁) • b 0 + (b.repr x 0 * μ₂) • b 1 = glLinearEquiv G x := hGx.symm
      _ = x := hx_fix
      _ = b.repr x 0 • b 0 + b.repr x 1 • b 1 := hx_eq
  have hc0 : b.repr x 1 * μ₁ = b.repr x 0 := by
    have h := congr_arg (fun y ↦ b.repr y 0) hcomb'
    simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      b.repr_self] using h
  have hc1 : b.repr x 0 * μ₂ = b.repr x 1 := by
    have h := congr_arg (fun y ↦ b.repr y 1) hcomb'
    simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      b.repr_self] using h
  have hprod : μ₁ * μ₂ = 1 := by
    have h0_pos : 0 < b.repr x 0 := hx_pos 0
    have hmul : b.repr x 0 * (μ₁ * μ₂) = b.repr x 0 * 1 := by
      calc
        b.repr x 0 * (μ₁ * μ₂) = (b.repr x 0 * μ₂) * μ₁ := by ring
        _ = b.repr x 1 * μ₁ := by rw [hc1]
        _ = b.repr x 0 * 1 := by rw [hc0, mul_one]
    exact mul_left_cancel₀ h0_pos.ne' hmul
  exact ⟨b, μ₁, μ₂, hb, hprod, hG0, hG1⟩

/-- Construct an element of `GLₙ(ℤ)` from a matrix and its explicit inverse matrix. -/
def glOfIntInv {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * M_inv = 1) (h2 : M_inv * M = 1) : Matrix.GeneralLinearGroup (Fin n) ℤ :=
  ⟨M, M_inv, h1, h2⟩

/-- Underlying matrix of `glOfIntInv M M_inv h1 h2`. -/
@[simp, grind =]
theorem glOfIntInv_val {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * M_inv = 1) (h2 : M_inv * M = 1) :
    (glOfIntInv M M_inv h1 h2).1 = M := rfl

private def sym2Zero : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  glOfIntInv ![![1, 0], ![0, -1]] ![![1, 0], ![0, -1]] (by decide) (by decide)

private def sym2One : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  glOfIntInv ![![1, 0], ![1, -1]] ![![1, 0], ![1, -1]] (by decide) (by decide)

@[simp]
private theorem sym2Zero_val : sym2Zero.1 = ![![1, 0], ![0, -1]] := rfl

@[simp]
private theorem sym2One_val : sym2One.1 = ![![1, 0], ![1, -1]] := rfl

private theorem sym2Zero_mulVec (x : ℝ) :
    glLinearEquiv sym2Zero (![1, x] : Fin 2 → ℝ) = ![1, -x] := by
  ext i
  rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sym2Zero_val]
  fin_cases i
  · change ((![![1, 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * 1 +
      ((![![1, 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * x = 1
    norm_num
  · change ((![![1, 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * 1 +
      ((![![1, 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) * x = -x
    norm_num

private theorem sym2One_mulVec (x : ℝ) :
    glLinearEquiv sym2One (![1, x] : Fin 2 → ℝ) = ![1, 1 - x] := by
  ext i
  rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sym2One_val]
  fin_cases i
  · change ((![![1, 0], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * 1 +
      ((![![1, 0], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * x = 1
    norm_num
  · change ((![![1, 0], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * 1 +
      ((![![1, 0], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) * x = 1 - x
    norm_num; ring

private def shear2 (m : ℤ) : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  glOfIntInv ![![1, m], ![0, 1]] ![![1, -m], ![0, 1]]
    (by
      ext i j
      change ∑ k : Fin 2, (![![1, m], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ) i k *
        (![![1, -m], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ) k j = _
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp)
    (by
      ext i j
      change ∑ k : Fin 2, (![![1, -m], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ) i k *
        (![![1, m], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ) k j = _
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp)

@[simp]
private theorem shear2_val (m : ℤ) : (shear2 m).1 = ![![1, m], ![0, 1]] := rfl

private theorem exists_primitive_fixed_vec_two (G : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (htr : G.1 0 0 + G.1 1 1 = 0) (hdet : G.1.det = -1) :
    ∃ u : Fin 2 → ℤ, Int.gcd (u 0) (u 1) = 1 ∧ G.1 *ᵥ u = u := by
  let a := G.1 0 0
  let b := G.1 0 1
  let c := G.1 1 0
  have hd : G.1 1 1 = -a := by omega
  have hdet' : -a * a - b * c = -1 := by
    have := hdet
    rw [Matrix.det_fin_two, hd] at this
    nlinarith
  let v : Fin 2 → ℤ := if b ≠ 0 ∨ 1 - a ≠ 0 then ![b, 1 - a] else ![1 + a, c]
  have hv_ne : v ≠ 0 := by
    intro h0
    by_cases h1 : b ≠ 0 ∨ 1 - a ≠ 0
    · simp only [v, h1, ↓reduceIte] at h0
      rcases h1 with hb | ha
      · exact hb (congr_fun h0 0)
      · exact ha (congr_fun h0 1)
    · simp only [v, h1, ↓reduceIte] at h0
      have ha1 : 1 - a = 0 := not_not.mp (not_or.mp h1).2
      have h00 : 1 + a = 0 := congr_fun h0 0
      omega
  have hv_fix : G.1 *ᵥ v = v := by
    by_cases h1 : b ≠ 0 ∨ 1 - a ≠ 0 <;> simp only [v, h1, ↓reduceIte]
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, hd]; nlinarith
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a]; nlinarith
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, hd]; ring
  let g_nat : ℕ := Int.gcd (v 0) (v 1)
  have hg_nat_pos : 0 < g_nat := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    apply hv_ne
    ext i; fin_cases i <;> [exact h0.1; exact h0.2]
  let g : ℤ := (g_nat : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hg_nat_pos
  let u : Fin 2 → ℤ := fun i ↦ v i / g
  have hdv0 : g ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
  have hdv1 : g ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
  have hu_eq : g • u = v := by
    ext i; fin_cases i
    · exact Int.mul_ediv_cancel' hdv0
    · exact Int.mul_ediv_cancel' hdv1
  have hu_gcd : Int.gcd (u 0) (u 1) = 1 := by
    have hmul : g_nat = g_nat * Int.gcd (u 0) (u 1) := by
      have h1 : Int.gcd (v 0) (v 1) = Int.gcd (g * u 0) (g * u 1) := by
        congr 1 <;> [exact (Int.mul_ediv_cancel' hdv0).symm; exact (Int.mul_ediv_cancel' hdv1).symm]
      rw [Int.gcd_mul_left] at h1
      simpa [g_nat, g, Int.natAbs_natCast] using h1
    exact ((Nat.mul_eq_left hg_nat_pos.ne').mp hmul.symm)
  have hu_fix : G.1 *ᵥ u = u := by
    have hgv : G.1 *ᵥ (g • u) = g • u := hu_eq ▸ hv_fix
    rw [Matrix.mulVec_smul] at hgv
    ext i
    have hi := congr_fun hgv i
    exact mul_left_cancel₀ hg_pos.ne' hi
  exact ⟨u, hu_gcd, hu_fix⟩

private theorem exists_normal_form_involution_two (G : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (htr : G.1 0 0 + G.1 1 1 = 0) (hdet : G.1.det = -1) :
    ∃ X : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      X⁻¹ * G * X = sym2Zero ∨ X⁻¹ * G * X = sym2One := by
  obtain ⟨u, hu_gcd, hu_fix⟩ := exists_primitive_fixed_vec_two G htr hdet
  let x : ℤ := Int.gcdA (u 0) (u 1)
  let y : ℤ := Int.gcdB (u 0) (u 1)
  have hbez : (u 0) * x + (u 1) * y = 1 := by
    have h := Int.gcd_eq_gcd_ab (u 0) (u 1)
    rw [hu_gcd] at h
    exact h.symm
  let P_mat : Matrix (Fin 2) (Fin 2) ℤ := ![![u 0, -y], ![u 1, x]]
  let P_inv : Matrix (Fin 2) (Fin 2) ℤ := ![![x, y], ![-u 1, u 0]]
  have hPP1 : P_mat * P_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [P_mat, P_inv]; linarith)
  have hPP2 : P_inv * P_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [P_mat, P_inv]; linarith)
  let P := glOfIntInv P_mat P_inv hPP1 hPP2
  let B := P⁻¹ * G * P
  have hB0 : B.1 *ᵥ ![1, 0] = ![1, 0] := by
    have hP0 : P.1 *ᵥ ![1, 0] = u := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change P_mat i 0 * 1 + P_mat i 1 * 0 = u i
      fin_cases i <;> simp [P_mat]
    have h1 : G.1 *ᵥ (P.1 *ᵥ ![1, 0]) = P.1 *ᵥ ![1, 0] := by rw [hP0, hu_fix]
    have h2 : (P⁻¹).1 *ᵥ (G.1 *ᵥ (P.1 *ᵥ ![1, 0])) = (P⁻¹).1 *ᵥ (P.1 *ᵥ ![1, 0]) :=
      congr_arg ((P⁻¹).1 *ᵥ ·) h1
    simpa [B, Matrix.mulVec_mulVec, mul_assoc] using h2
  have hB_col0 : B.1 0 0 = 1 ∧ B.1 1 0 = 0 := by
    have h0 : B.1 0 0 * 1 + B.1 0 1 * 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hB0 0
    have h1 : B.1 1 0 * 1 + B.1 1 1 * 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hB0 1
    exact ⟨by linarith, by linarith⟩
  have hB_det : B.1.det = -1 := by
    have hmul : B.1.det = (P⁻¹).1.det * G.1.det * P.1.det := by
      simp [B, Matrix.det_mul, mul_assoc]
    have hPinv : (P⁻¹).1.det * P.1.det = 1 := by
      rw [← Matrix.det_mul]
      change (P⁻¹ * P).1.det = 1
      simp
    calc B.1.det = ((P⁻¹).1.det * P.1.det) * G.1.det := by rw [hmul]; ring
      _ = 1 * (-1) := by rw [hPinv, hdet]
      _ = -1 := by norm_num
  have hB11 : B.1 1 1 = -1 := by
    have := hB_det
    rw [Matrix.det_fin_two, hB_col0.1, hB_col0.2] at this
    linarith
  let k : ℤ := B.1 0 1
  have hB_eq : B.1 = ![![1, k], ![0, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hB_col0.1, hB_col0.2, hB11, k]
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨P * shear2 (-m), Or.inl ?_⟩
    have hBU : B * shear2 (-m) = shear2 (-m) * sym2Zero := by
      apply Units.ext
      change B.1 * (shear2 (-m)).1 = (shear2 (-m)).1 * sym2Zero.1
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hB_eq, hm, shear2_val, sym2Zero_val]
      fin_cases i <;> fin_cases j <;> simp
    calc (P * shear2 (-m))⁻¹ * G * (P * shear2 (-m)) =
          (shear2 (-m))⁻¹ * B * shear2 (-m) := by simp [B, mul_inv_rev, mul_assoc]
      _ = (shear2 (-m))⁻¹ * (B * shear2 (-m)) := by rw [mul_assoc]
      _ = (shear2 (-m))⁻¹ * (shear2 (-m) * sym2Zero) := by rw [hBU]
      _ = sym2Zero := by group
  · let Z := glOfIntInv ![![0, 1], ![1, -2]] ![![2, 1], ![1, 0]] (by decide) (by decide)
    refine ⟨P * shear2 (-m) * Z, Or.inr ?_⟩
    have hBUZ : B * (shear2 (-m) * Z) = (shear2 (-m) * Z) * sym2One := by
      apply Units.ext
      change B.1 * ((shear2 (-m)).1 * Z.1) = ((shear2 (-m)).1 * Z.1) * sym2One.1
      have hZval : Z.1 = ![![0, 1], ![1, -2]] := rfl
      have hUZ : (shear2 (-m)).1 * Z.1 = ![![-m, 1 + 2 * m], ![1, -2]] := by
        ext i j
        change ∑ l : Fin 2, (shear2 (-m)).1 i l * Z.1 l j = _
        rw [Fin.sum_univ_two, shear2_val, hZval]
        fin_cases i <;> fin_cases j <;> simp
        ring
      rw [hUZ, hB_eq, hm, sym2One_val]
      ext i j
      change ∑ l : Fin 2, (![![1, 2 * m + 1], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℤ) i l *
          (![![-m, 1 + 2 * m], ![1, -2]] : Matrix (Fin 2) (Fin 2) ℤ) l j =
        ∑ l : Fin 2, (![![-m, 1 + 2 * m], ![1, -2]] : Matrix (Fin 2) (Fin 2) ℤ) i l *
          (![![1, 0], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ) l j
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    calc (P * shear2 (-m) * Z)⁻¹ * G * (P * shear2 (-m) * Z) =
          (shear2 (-m) * Z)⁻¹ * B * (shear2 (-m) * Z) := by simp [B, mul_inv_rev, mul_assoc]
      _ = (shear2 (-m) * Z)⁻¹ * (B * (shear2 (-m) * Z)) := by rw [mul_assoc]
      _ = (shear2 (-m) * Z)⁻¹ * ((shear2 (-m) * Z) * sym2One) := by rw [hBUZ]
      _ = sym2One := by group

private theorem two_dim_trace_det_of_proper {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin 2) ℤ}
    (hG : IsProperSymmetry hl G) :
    G.1 0 0 + G.1 1 1 = 0 ∧ G.1.det = -1 := by
  obtain ⟨b, μ₁, μ₂, _, hprod, hG0, hG1⟩ := two_dim_sym_mat_of_proper hl hG
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j ↦ b j i)
  have hB_det : Bmat.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hu0
    ext j
    have hsum : ∑ k : Fin 2, u k • b k = 0 := by
      ext i
      simpa [Bmat, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm] using congr_fun hu i
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent u hsum) j
  let M_swap : Matrix (Fin 2) (Fin 2) ℝ := ![![0, μ₁], ![μ₂, 0]]
  have hconj : (G.1.map (Int.cast : ℤ → ℝ)) * Bmat = Bmat * M_swap := by
    ext i j; fin_cases j
    · have hi := congr_fun hG0 i
      rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct] at hi
      have hlhs : ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) i 0 =
          ∑ k : Fin 2, ((G.1 i k : ℤ) : ℝ) * b 0 k := by
        simp [Bmat, Matrix.mul_apply]
      have hrhs : (Bmat * M_swap) i 0 = μ₂ * b 1 i := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [Bmat, M_swap, mul_comm]
      change ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) i 0 = (Bmat * M_swap) i 0
      rw [hlhs, hrhs]
      exact hi
    · have hi := congr_fun hG1 i
      rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct] at hi
      have hlhs : ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) i 1 =
          ∑ k : Fin 2, ((G.1 i k : ℤ) : ℝ) * b 1 k := by
        simp [Bmat, Matrix.mul_apply]
      have hrhs : (Bmat * M_swap) i 1 = μ₁ * b 0 i := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [Bmat, M_swap, mul_comm]
      change ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) i 1 = (Bmat * M_swap) i 1
      rw [hlhs, hrhs]
      exact hi
  have hunit : IsUnit Bmat.det := isUnit_iff_ne_zero.mpr hB_det
  have htr : Matrix.trace (G.1.map (Int.cast : ℤ → ℝ)) = 0 := by
    have hconj' : Bmat⁻¹ * ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) =
        Bmat⁻¹ * (Bmat * M_swap) := congr_arg (Bmat⁻¹ * ·) hconj
    rw [← Matrix.mul_assoc Bmat⁻¹ Bmat M_swap, Matrix.nonsing_inv_mul Bmat hunit,
      Matrix.one_mul] at hconj'
    have htr_cyc : Matrix.trace (Bmat⁻¹ * ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat)) =
        Matrix.trace (G.1.map (Int.cast : ℤ → ℝ)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv Bmat hunit,
        Matrix.one_mul]
    rw [← htr_cyc, hconj']
    rw [Matrix.trace, Fin.sum_univ_two]
    change M_swap 0 0 + M_swap 1 1 = 0
    simp [M_swap]
  have hdetR : ((G.1.det : ℤ) : ℝ) = -1 := by
    have hmul_det := congr_arg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul] at hmul_det
    have hdetG : (G.1.map (Int.cast : ℤ → ℝ)).det = ((G.1.det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) G.1).symm
    have hdet2 : M_swap.det = -1 := by
      rw [Matrix.det_fin_two]
      change 0 * 0 - μ₁ * μ₂ = -1
      linarith
    rw [hdetG, hdet2] at hmul_det
    have hcan : ((G.1.det : ℤ) : ℝ) = -1 := by
      have hmul' : ((G.1.det : ℤ) : ℝ) * Bmat.det = (-1) * Bmat.det := by linarith
      exact mul_right_cancel₀ hB_det hmul'
    exact hcan
  exact ⟨Int.cast_injective (α := ℝ) (by simpa [Matrix.trace, Fin.sum_univ_two] using htr),
    Int.cast_injective (α := ℝ) (by exact_mod_cast hdetR)⟩

/-- Push forward an algebraic relation `aeval x p = 0` over `ℚ` along a field embedding
`σ : K →+* ℝ`. -/
theorem aeval_ringHom_eq_zero {K : Type*} [Field K] [CharZero K]
    (σ : K →+* ℝ) {x : K} {p : Polynomial ℚ} (hx : Polynomial.aeval x p = 0) :
    Polynomial.aeval (σ x) p = 0 := by
  have h1 := congr_arg σ hx
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] at h1
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  change (p.sum fun e a ↦ algebraMap ℚ ℝ a * σ x ^ e) = 0
  have h2 : (p.sum fun e a ↦ algebraMap ℚ ℝ a * σ x ^ e) =
      σ (p.sum fun e a ↦ algebraMap ℚ K a * x ^ e) := by
    rw [Polynomial.sum, Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_mul, map_pow]
    congr 1
    exact (DFunLike.congr_fun
      (RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℝ)) (p.coeff e)).symm
  rw [h2, h1, map_zero]

private theorem two_dim_forward {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)}
    (hl : IsAlgebraicCF l) {α : ℝ} (hα : (![1, α] : Fin 2 → ℝ) ∈ l 0)
    (hprop : ∃ G : Matrix.GeneralLinearGroup (Fin 2) ℤ, IsProperSymmetry hl G) :
    ∃ (ω ω' : ℝ) (p : Polynomial ℚ),
      Irreducible p ∧ p.natDegree = 2 ∧
      Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ ω ≠ ω' ∧
      VecEquiv ![1, α] ![1, ω] ∧ (ω + ω' = 0 ∨ ω + ω' = 1) := by
  rcases hprop with ⟨G, hG⟩
  obtain ⟨htr_int, hdet⟩ := two_dim_trace_det_of_proper hl hG
  obtain ⟨X, hX⟩ := exists_normal_form_involution_two G htr_int hdet
  let l' := mapLineFamily X⁻¹ l
  have hl' : IsAlgebraicCF l' := (isAlgebraicCF_mapLineFamily_iff X⁻¹ l).mpr hl
  rcases hl' with ⟨A', hA', hAl'⟩
  have hA'l'_span := (isEigenspaceFamily_iff.mp hAl').1
  have hperm_ne : permOfSym hl ⟨G, hG.1.1⟩ ≠ 1 := fun h1 ↦ hG.1.2 ⟨hG.1.1, h1⟩
  have hperm_swap : permOfSym hl ⟨G, hG.1.1⟩ = Equiv.swap 0 1 := by
    have hfin : ∀ σ : Equiv.Perm (Fin 2), σ ≠ 1 → σ = Equiv.swap 0 1 := by decide
    exact hfin _ hperm_ne
  have hv_mem0 : glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) ∈ l' 0 := by
    change glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) ∈ mapLineFamily X⁻¹ l 0
    rw [mapLineFamily_apply]
    exact Submodule.mem_map_of_mem hα
  have hv_ne0 : glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := (glLinearEquiv X⁻¹).map_eq_zero_iff.mp h0
    simpa using congr_fun h1 0
  obtain ⟨_, hAv⟩ := exists_eigenvalue_of_mem_invt_line A'
    ((isSpanningLineFamily_iff.mp hA'l'_span).1 0) ((isEigenspaceFamily_iff.mp hAl').2 0)
    hv_mem0 hv_ne0
  have hcoord0 : glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) 0 ≠ 0 :=
    coord_ne_zero_of_eigenvector_isHyperbolicGL hA' hv_ne0 hAv 0
  let c₀ := glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) 0
  let ω : ℝ := c₀⁻¹ * glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) 1
  have hvec_ω : (![1, ω] : Fin 2 → ℝ) = c₀⁻¹ • glLinearEquiv X⁻¹ (![1, α] : Fin 2 → ℝ) := by
    ext i; fin_cases i
    · change 1 = c₀⁻¹ * c₀
      rw [inv_mul_cancel₀ hcoord0]
    · simp [ω]
  have hω_mem : (![1, ω] : Fin 2 → ℝ) ∈ l' 0 := by
    rw [hvec_ω]
    exact Submodule.smul_mem _ _ hv_mem0
  have hvec_equiv : VecEquiv ![1, α] ![1, ω] :=
    ⟨X⁻¹, c₀, hcoord0, by rw [hvec_ω, smul_smul, mul_inv_cancel₀ hcoord0, one_smul]⟩
  have hω_cons : (Fin.cons (1 : ℝ) ![ω] : Fin 2 → ℝ) ∈ l' 0 := by
    convert hω_mem using 1
    ext i; fin_cases i <;> rfl
  have heig := eigenbasis_of_isHyperbolicGL hA' hAl' hω_cons
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range (![ω] : Fin 1 → ℝ))
  rcases heig with ⟨hNF, _, hdeg, _, ⟨σ, hσ0, hσ_line⟩⟩
  have _ : FiniteDimensional ℚ K := hNF.to_finiteDimensional
  let ωK : K := ⟨ω, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
  let ω' : ℝ := σ 1 ωK
  let p : Polynomial ℚ := minpoly ℚ ωK
  have hirr : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral ωK)
  have hωK_root : Polynomial.aeval ωK p = 0 := minpoly.aeval ℚ ωK
  have hω_root : Polynomial.aeval ω p = 0 := aeval_ringHom_eq_zero K.val.toRingHom hωK_root
  have hω'_root : Polynomial.aeval ω' p = 0 := aeval_ringHom_eq_zero (σ 1) hωK_root
  have hline0 : l' 0 = Submodule.span ℝ {![1, ω]} := by
    have h0 := hσ_line 0
    rw [hσ0] at h0
    have hvec0 : (Fin.cons (1 : ℝ) fun j : Fin 1 ↦ K.val.toRingHom ⟨![ω] j,
        IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩) = ![1, ω] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec0] at h0
  have hline1 : l' 1 = Submodule.span ℝ {![1, ω']} := by
    have h0 := hσ_line 1
    have hvec1 : (Fin.cons (1 : ℝ) fun j : Fin 1 ↦ (σ 1) ⟨![ω] j,
        IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩) = ![1, ω'] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec1] at h0
  have hω_ne : ω ≠ ω' := by
    intro heq
    have hl01 : l' 0 = l' 1 := by rw [hline0, hline1, heq]
    exact (by decide : (0 : Fin 2) ≠ 1) (hA'l'_span.injective hl01)
  have hdeg_p : p.natDegree = 2 := by
    have hle : p.natDegree ≤ 2 := by
      have hfin_eq : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ωK} : Set K)) = p.natDegree :=
        IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ωK)
      have hfin_le : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ωK} : Set K)) ≤
          Module.finrank ℚ K :=
        Submodule.finrank_le (IntermediateField.adjoin ℚ ({ωK} : Set K)).toSubmodule
      have hdeg2 : Module.finrank ℚ K = 2 := hdeg
      omega
    have hge : 2 ≤ p.natDegree := by
      have hpR_ne : (p.map (algebraMap ℚ ℝ)) ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
      have hcard : ({ω, ω'} : Finset ℝ).card ≤ (p.map (algebraMap ℚ ℝ)).natDegree := by
        refine le_trans (Finset.card_le_card ?_) ((Multiset.toFinset_card_le _).trans
          (Polynomial.card_roots' (p.map (algebraMap ℚ ℝ))))
        intro r hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpR_ne, Polynomial.IsRoot.def,
          Polynomial.eval_map, ← Polynomial.aeval_def]
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hω_root
        · rw [Finset.mem_singleton.mp hr']
          exact hω'_root
      rw [Finset.card_pair hω_ne, Polynomial.natDegree_map] at hcard
      exact hcard
    omega
  have hS_map0 : Submodule.map (glLinearEquiv (X⁻¹ * G * X)).toLinearMap (l' 0) = l' 1 := by
    dsimp [l']
    rw [mapLineFamily_apply, ← Submodule.map_comp]
    have hcomp : (glLinearEquiv (X⁻¹ * G * X)).toLinearMap.comp (glLinearEquiv X⁻¹).toLinearMap =
        (glLinearEquiv X⁻¹).toLinearMap.comp (glLinearEquiv G).toLinearMap :=
      LinearMap.ext fun x ↦ by
        change glLinearEquiv (X⁻¹ * G * X) (glLinearEquiv X⁻¹ x) =
          glLinearEquiv X⁻¹ (glLinearEquiv G x)
        rw [← glLinearEquiv_mul_apply, ← glLinearEquiv_mul_apply]
        simp [mul_assoc]
    rw [hcomp, Submodule.map_comp, map_eq_apply_permOfSym hl ⟨G, hG.1.1⟩ 0, hperm_swap]
    simp [mapLineFamily_apply]
  have hSω : glLinearEquiv (X⁻¹ * G * X) (![1, ω] : Fin 2 → ℝ) ∈ l' 1 := by
    rw [← hS_map0]
    exact Submodule.mem_map_of_mem hω_mem
  rw [hline1, Submodule.mem_span_singleton] at hSω
  rcases hSω with ⟨c₁, hc₁⟩
  refine ⟨ω, ω', p, hirr, hdeg_p, hω_root, hω'_root, hω_ne, hvec_equiv, ?_⟩
  rcases hX with hS0 | hS1
  · left
    have hc₁' := hc₁
    rw [hS0, sym2Zero_mulVec] at hc₁'
    have h0 : c₁ = 1 := by simpa using congr_fun hc₁' 0
    have h1 : c₁ * ω' = -ω := by simpa using congr_fun hc₁' 1
    rw [h0, one_mul] at h1
    linarith
  · right
    have hc₁' := hc₁
    rw [hS1, sym2One_mulVec] at hc₁'
    have h0 : c₁ = 1 := by simpa using congr_fun hc₁' 0
    have h1 : c₁ * ω' = 1 - ω := by simpa using congr_fun hc₁' 1
    rw [h0, one_mul] at h1
    linarith

private theorem two_dim_backward {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)}
    (hl : IsAlgebraicCF l) {α : ℝ} (hα : (![1, α] : Fin 2 → ℝ) ∈ l 0)
    (hcond : ∃ (ω ω' : ℝ) (p : Polynomial ℚ),
      Irreducible p ∧ p.natDegree = 2 ∧
      Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ ω ≠ ω' ∧
      VecEquiv ![1, α] ![1, ω] ∧ (ω + ω' = 0 ∨ ω + ω' = 1)) :
    ∃ G : Matrix.GeneralLinearGroup (Fin 2) ℤ, IsProperSymmetry hl G := by
  rcases hcond with ⟨ω, ω', p, hirr, hdeg_p, hω_root, hω'_root, hω_ne, ⟨X, μ, hμ, hX⟩, hsum⟩
  let l' := mapLineFamily X l
  have hl' : IsAlgebraicCF l' := (isAlgebraicCF_mapLineFamily_iff X l).mpr hl
  rcases hl' with ⟨A', hA', hAl'⟩
  have hA'l'_span := (isEigenspaceFamily_iff.mp hAl').1
  have hω_mem : (![1, ω] : Fin 2 → ℝ) ∈ l' 0 := by
    have h1 : glLinearEquiv X (![1, α] : Fin 2 → ℝ) ∈ l' 0 := by
      change glLinearEquiv X (![1, α] : Fin 2 → ℝ) ∈ mapLineFamily X l 0
      rw [mapLineFamily_apply]
      exact Submodule.mem_map_of_mem hα
    rw [hX] at h1
    have h2 := Submodule.smul_mem (l' 0) μ⁻¹ h1
    have heq : μ⁻¹ • (μ • (![1, ω] : Fin 2 → ℝ)) = ![1, ω] := by
      rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    exact heq ▸ h2
  have hω_cons : (Fin.cons (1 : ℝ) ![ω] : Fin 2 → ℝ) ∈ l' 0 := by
    convert hω_mem using 1
    ext i; fin_cases i <;> rfl
  have heig := eigenbasis_of_isHyperbolicGL hA' hAl' hω_cons
  rcases heig with ⟨_, _, _, _, ⟨σ, hσ0, hσ_line⟩⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range (![ω] : Fin 1 → ℝ))
  let ωK : K := ⟨ω, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
  have hσ1_root : Polynomial.aeval ((σ 1) ωK) p = 0 := by
    have hωK_root : Polynomial.aeval ωK p = 0 := by
      apply K.val.injective
      change K.val (Polynomial.aeval ωK p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hω_root
    exact aeval_ringHom_eq_zero (σ 1) hωK_root
  have hline0 : l' 0 = Submodule.span ℝ {![1, ω]} := by
    have h0 := hσ_line 0
    rw [hσ0] at h0
    have hvec0 : (Fin.cons (1 : ℝ) fun j : Fin 1 ↦ K.val.toRingHom ⟨![ω] j,
        IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩) = ![1, ω] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec0] at h0
  have hline1_raw : l' 1 = Submodule.span ℝ {![1, (σ 1) ωK]} := by
    have h0 := hσ_line 1
    have hvec1 : (Fin.cons (1 : ℝ) fun j : Fin 1 ↦ (σ 1) ⟨![ω] j,
        IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩) = ![1, (σ 1) ωK] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec1] at h0
  have hσ1_ne : (σ 1) ωK ≠ ω := by
    intro heq
    have h01 : l' 0 = l' 1 := by rw [hline0, hline1_raw, heq]
    exact (by decide : (0 : Fin 2) ≠ 1) (hA'l'_span.injective h01)
  have hσ1_eq : (σ 1) ωK = ω' := by
    let S_roots : Finset ℝ := (p.map (algebraMap ℚ ℝ)).roots.toFinset
    have hpR_ne : (p.map (algebraMap ℚ ℝ)) ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
    have hmem_roots : ∀ r : ℝ, Polynomial.aeval r p = 0 → r ∈ S_roots := fun r hr ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpR_ne, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hr
    have hsub : ({ω, ω'} : Finset ℝ) ⊆ S_roots := by
      intro r hr
      rcases Finset.mem_insert.mp hr with heq | hr'
      · rw [heq]; exact hmem_roots ω hω_root
      · rw [Finset.mem_singleton.mp hr']
        exact hmem_roots ω' hω'_root
    have hcard_le : S_roots.card ≤ 2 := by
      have h1 : S_roots.card ≤ (p.map (algebraMap ℚ ℝ)).roots.card :=
        Multiset.toFinset_card_le _
      have h2 : (p.map (algebraMap ℚ ℝ)).roots.card ≤ (p.map (algebraMap ℚ ℝ)).natDegree :=
        Polynomial.card_roots' (p.map (algebraMap ℚ ℝ))
      rw [Polynomial.natDegree_map, hdeg_p] at h2
      omega
    have hcard_eq : ({ω, ω'} : Finset ℝ).card = 2 := Finset.card_pair hω_ne
    have hS_eq : ({ω, ω'} : Finset ℝ) = S_roots :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hσ1_mem : (σ 1) ωK ∈ ({ω, ω'} : Finset ℝ) := hS_eq ▸ hmem_roots _ hσ1_root
    rcases Finset.mem_insert.mp hσ1_mem with heq | heq'
    · exact absurd heq hσ1_ne
    · exact Finset.mem_singleton.mp heq'
  have hline1 : l' 1 = Submodule.span ℝ {![1, ω']} := by rw [hline1_raw, hσ1_eq]
  let S := if ω + ω' = 0 then sym2Zero else sym2One
  have hS0 : glLinearEquiv S (![1, ω] : Fin 2 → ℝ) = (![1, ω'] : Fin 2 → ℝ) := by
    rcases hsum with h0 | h1
    · simp only [S, h0, ↓reduceIte, sym2Zero_mulVec]
      ext i; fin_cases i
      · rfl
      · change -ω = ω'; linarith
    · have h0ne : ω + ω' ≠ 0 := by linarith
      simp only [S, h0ne, ↓reduceIte, sym2One_mulVec]
      ext i; fin_cases i
      · rfl
      · change 1 - ω = ω'; linarith
  have hS1 : glLinearEquiv S (![1, ω'] : Fin 2 → ℝ) = (![1, ω] : Fin 2 → ℝ) := by
    rcases hsum with h0 | h1
    · simp only [S, h0, ↓reduceIte, sym2Zero_mulVec]
      ext i; fin_cases i
      · rfl
      · change -ω' = ω; linarith
    · have h0ne : ω + ω' ≠ 0 := by linarith
      simp only [S, h0ne, ↓reduceIte, sym2One_mulVec]
      ext i; fin_cases i
      · rfl
      · change 1 - ω' = ω; linarith
  have hS_perm : ∀ i : Fin 2, Submodule.map (glLinearEquiv S).toLinearMap (l' i) =
      l' (Equiv.swap 0 1 i) := fun i ↦ by
    fin_cases i
    · change Submodule.map (glLinearEquiv S).toLinearMap (l' 0) = l' 1
      rw [hline0, hline1, Submodule.map_span, Set.image_singleton]
      simp [hS0]
    · change Submodule.map (glLinearEquiv S).toLinearMap (l' 1) = l' 0
      rw [hline1, hline0, Submodule.map_span, Set.image_singleton]
      simp [hS1]
  have hS_sym : S ∈ symGroup l' := mem_symGroup_of_exists_perm ⟨Equiv.swap 0 1, hS_perm⟩
  let hl'_cf : IsAlgebraicCF l' := ⟨A', hA', hAl'⟩
  have hS_ndir : ¬ IsDirichletSymmetry hl'_cf S := by
    intro hdir
    rw [isDirichletSymmetry_iff] at hdir
    have h0 := (hdir.2 0).symm.trans (hS_perm 0)
    exact (by decide : (0 : Fin 2) ≠ 1) (hA'l'_span.injective (by simpa using h0))
  let v₀ : Fin 2 → ℝ := ![1, ω]
  let v₁ : Fin 2 → ℝ := ![1, ω']
  let hv_mem : ∀ i : Fin 2, ![v₀, v₁] i ∈ l' i ∧ ![v₀, v₁] i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ⟨by change v₀ ∈ l' 0; rw [hline0]; exact Submodule.subset_span rfl,
        fun h0 ↦ by simpa [v₀] using congr_fun h0 0⟩
    · exact ⟨by change v₁ ∈ l' 1; rw [hline1]; exact Submodule.subset_span rfl,
        fun h0 ↦ by simpa [v₁] using congr_fun h0 0⟩
  let b' := hA'l'_span.basisOfVectors ![v₀, v₁] hv_mem
  have hb'0 : b' 0 = v₀ := by simp [b']
  have hb'1 : b' 1 = v₁ := by simp [b']
  have hfix : glLinearEquiv S (v₀ + v₁) = v₀ + v₁ := by
    rw [map_add, hS0, hS1, add_comm]
  have hpos : ∀ i : Fin 2, 0 < b'.repr (v₀ + v₁) i := fun i ↦ by
    have hrep : v₀ + v₁ = (1 : ℝ) • b' 0 + (1 : ℝ) • b' 1 := by
      simp [hb'0, hb'1]
    rw [hrep, map_add, map_smul, map_smul, b'.repr_self, b'.repr_self]
    fin_cases i <;> simp
  obtain ⟨x, hx_cf, hx_fix⟩ := exists_fixed_point_on_sail_of_eigenvec_one (by decide : 0 < 2)
    hl'_cf hS_sym hfix ⟨b', fun i ↦ by simpa [b'] using (hv_mem i).1, hpos⟩
  have hS_proper : IsProperSymmetry hl'_cf S :=
    (isProperSymmetry_iff hl'_cf S).mpr ⟨⟨hS_sym, hS_ndir⟩, x, hx_cf, hx_fix⟩
  refine ⟨X⁻¹ * S * X, ?_⟩
  have heqv := isProperSymmetry_mapLineFamily_iff hl X (X⁻¹ * S * X)
  have hconj : X * (X⁻¹ * S * X) * X⁻¹ = S := by group
  rw [hconj] at heqv
  exact heqv.mp hS_proper

/-- Proper palindromic symmetry criterion for algebraic 1-dimensional continued fractions
`CF(l₁, l₂) ∈ 𝔘₁` (with `l₀` spanned by `(1, α)`): `CF(l₁, l₂)` has a proper palindromic
symmetry if and only if there exist a quadratic algebraic number `ω` and its Galois conjugate `ω'`
(roots of an irreducible quadratic polynomial over `ℚ` with `ω ≠ ω'`) such that `(1, α) ~ (1, ω)`
and `ω + ω' = 0` or `ω + ω' = 1`. -/
theorem hasProperPalindromicSymmetry_two_dim_iff
    {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)} (hl : IsAlgebraicCF l)
    {α : ℝ} (hα : (![1, α] : Fin 2 → ℝ) ∈ l 0) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 2) ℤ, IsProperSymmetry hl G) ↔
      ∃ (ω ω' : ℝ) (p : Polynomial ℚ),
        Irreducible p ∧ p.natDegree = 2 ∧
        Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ ω ≠ ω' ∧
        VecEquiv ![1, α] ![1, ω] ∧ (ω + ω' = 0 ∨ ω + ω' = 1) :=
  ⟨two_dim_forward hl hα, two_dim_backward hl hα⟩

end Papers.arxiv_2205_15384
