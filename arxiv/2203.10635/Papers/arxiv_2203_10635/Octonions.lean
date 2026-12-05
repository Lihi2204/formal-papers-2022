module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Algebra.CayleyDickson.Imaginary
public import Papers.arxiv_2203_10635.DimensionFour

/-!
# Octonions, Cross Products, and Higher Dimensions (`arXiv:2203.10635`, Section 6)

Formalization of the non-cliffordian part of Section 6 (`main.tex`,
lines 661–839) of Fernando Chamizo and Jorge Jiménez Urroz,
*Extendable orthogonal sets of integral vectors*:
1. Obstruction in dimensions $d = 4k + 2$ ($k \in \mathbb{Z}^+$): integers not representable as a
   sum of two squares lie outside $\mathcal{C}_d(d - 2, d - 1)$ and $\mathcal{C}_d(d - 2, d)$.
2. The octonion multiplication matrix $C(\vec{x})$ (`octMulMatrix`) and the
   canonical linear isomorphism `octVecEquiv : (Fin 8 → R) ≃ₗ[R]
   CayleyDickson ℍ[R]` matching $C(\vec{x})\vec{y}$ with multiplication in `CayleyDickson ℍ[R]`.
3. Row and column orthogonality of $C(\vec{x})$, yielding $\mathcal{C}_8(1, n_2) = \mathbb{Z}^+$ for
   $1 < n_2 \le 8$, and Corollary : $\mathcal{C}_d(1, n_2) = \mathbb{Z}^+$ for
   $1 < n_2 \le 8$ when $8 \mid d$ and for $1 < n_2 \le 4$ when $4 \mid d$.
4. The $7$-dimensional cross product $P(\vec{v})\vec{w}$ (`octPureMulMatrix`, `octCross`), its
   identities  (plus bridge to `TauCeti.CayleyDickson.cross`), the divisible
   $7$-dimensional extension proposition, and concrete witnesses at $N = 5184$ and $N = 361$.
5. The $8$-dimensional ternary cross product (`octTernaryCross`), its orthogonality and norm
   identities, the divisible $8$-dimensional extension proposition, and the $N = 3600$ witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `not_mem_extendableNormSet_four_mul_add_two_pred`,
  `not_mem_extendableNormSet_four_mul_add_two_self`,
  `three_not_mem_extendableNormSet_six_four_five`
- `octConj`, `octMulMatrix`,
  `octVecEquiv`, `octVecEquiv_octMulMatrix_mulVec`,
  `octMulMatrix_mul_transpose`,
  `octMulMatrix_transpose_mul`
- `extendableNormSet_eight_one`,
  `extendableNormSet_one_of_eight_dvd`,
  `extendableNormSet_one_of_four_dvd`
- `vecCons0`, `octPureMulMatrix`,
  `octCross`, `octCross_dotProduct_left`,
  `octCross_dotProduct_right`,
  `octCross_norm_sq_add_dotProduct_sq`,
  `octVecEquiv_vecCons0_octCross`
- `exists_three_of_mem_orthogonalIntSet_seven_two`,
  `fiveThousandOneHundredEightyFour_seven_witness`,
  `threeHundredSixtyOne_seven_witness`
- `octTernaryCross`, `octTernaryCross_dotProduct_left`,
  `octTernaryCross_dotProduct_middle`,
  `octTernaryCross_dotProduct_right`,
  `octTernaryCross_norm_sq_of_orthogonal`
- `exists_four_of_mem_orthogonalIntSet_eight_three`,
  `threeThousandSixHundred_eight_witness`

## Source correspondence

Specification file: `main.tex` (Section 6, lines 661–839):
- Dimension $d = 4k + 2$ obstruction (lines 669–685):
  `not_mem_extendableNormSet_four_mul_add_two_pred`,
  `not_mem_extendableNormSet_four_mul_add_two_self`.
- Octonion matrix $C(\vec{x})$ and product (lines 694–713): `octMulMatrix`,
  `octVecEquiv`, `octVecEquiv_octMulMatrix_mulVec`,
  `octMulMatrix_mul_transpose`.
- Dimension-$8$ proposition $\mathcal{C}_8(1, n_2) = \mathbb{Z}^+$ (lines 715–717):
  `extendableNormSet_eight_one`.
-  (lines 721–723): `extendableNormSet_one_of_eight_dvd`,
  `extendableNormSet_one_of_four_dvd`.
- Pure octonion submatrix $P(\vec{v})$, $7$D cross product, and  (lines 726–739):
  `octPureMulMatrix`, `octCross`,
  `octCross_dotProduct_left`,
  `octCross_dotProduct_right`,
  `octCross_norm_sq_add_dotProduct_sq`.
- $7$-dimensional extension proposition and examples (lines 749–796):
  `exists_three_of_mem_orthogonalIntSet_seven_two`,
  `fiveThousandOneHundredEightyFour_seven_witness`,
  `threeHundredSixtyOne_seven_witness`.
- $8$-dimensional ternary cross product $\vec{x} \times \vec{y} \times \vec{z}$ (lines 800–810):
  `octTernaryCross`,
  `octTernaryCross_dotProduct_left`,
  `octTernaryCross_dotProduct_middle`,
  `octTernaryCross_dotProduct_right`,
  `octTernaryCross_norm_sq_of_orthogonal`.
- $8$-dimensional extension proposition and example $N = 3600$ (lines 812–837):
  `exists_four_of_mem_orthogonalIntSet_eight_three`,
  `threeThousandSixHundred_eight_witness`.

## Formalization Notes

- For the $8 \times 8$ matrix $C(\vec{x})$ (`main.tex` lines 695–712), column $j$ (i.e.
  $C(\vec{x}) e_j$) equals the coordinate vector of $\vec{x} \mathbf{u}_j$, whereas row $0$ of
  $C(\vec{x})$ is $\vec{x}^* = (x_0, -x_1, \dots, -x_7)$ and row $j$ equals column $j$ of
  $C(\vec{x})^T = C(\vec{x}^*)$. Both the columns of $C(\vec{x})$ and the rows of $C(\vec{x}^*)$
  give orthogonal sets in $\mathcal{O}_8(N, 8)$ containing $\vec{x}$.
-/

@[expose] public section

open scoped Matrix Quaternion InnerProductSpace

namespace Papers.arxiv_2203_10635

open TauCeti TauCeti.CayleyDickson

/-! ### Dimension `4 * k + 2` obstruction (`main.tex` lines 669–685) -/

section FourMulAddTwo

private lemma dotProduct_fin_add_two {n : ℕ} (u w : Fin (n + 2) → ℤ) :
    u ⬝ᵥ w = (∑ i : Fin n, u ⟨i.1, by omega⟩ * w ⟨i.1, by omega⟩) +
      (u ⟨n, by omega⟩ * w ⟨n, by omega⟩ + u ⟨n + 1, by omega⟩ * w ⟨n + 1, by omega⟩) := by
  simp only [dotProduct]
  rw [Fin.sum_univ_add (a := n) (b := 2), Fin.sum_univ_two]
  rfl

private lemma four_mul_orthogonal_kill_prefix {k N : ℕ} (hN : 0 < N)
    {S : Finset (Fin (4 * k + 2) → ℤ)} (hS : S ∈ orthogonalIntSet (4 * k + 2) N (4 * k))
    (hsupp : ∀ u ∈ S, ∀ j : Fin (4 * k + 2), 4 * k ≤ j.1 → u j = 0)
    {v : Fin (4 * k + 2) → ℤ} (horth : ∀ u ∈ S, u ⬝ᵥ v = 0) :
    ∀ j : Fin (4 * k + 2), j.1 < 4 * k → v j = 0 := by
  let rest : (Fin (4 * k + 2) → ℤ) → (Fin (4 * k) → ℤ) :=
    fun w i ↦ w ⟨i.1, by omega⟩
  have hrest_dot : ∀ u ∈ S, ∀ w : Fin (4 * k + 2) → ℤ, rest u ⬝ᵥ rest w = u ⬝ᵥ w := by
    intro u hu w
    rw [dotProduct_fin_add_two, hsupp u hu ⟨4 * k, by omega⟩ (by simp),
      hsupp u hu ⟨4 * k + 1, by omega⟩ (by simp)]
    simp [dotProduct, rest]
  have hrest_inj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, rest u₁ = rest u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    funext j
    by_cases hj : j.1 < 4 * k
    · exact congrFun heq ⟨j.1, hj⟩
    · rw [hsupp u₁ hu₁ j (by omega), hsupp u₂ hu₂ j (by omega)]
  have hS0 : S.image rest ∈ orthogonalIntSet (4 * k) N (4 * k) := by
    have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
    rw [mem_orthogonalIntSet_iff_dotProduct]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (fun a ha b hb h ↦ hrest_inj a ha b hb h), hSdot.1]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [hrest_dot u hu u, hSdot.2.1 u hu]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨u₂, hu₂, rfl⟩
      rw [hrest_dot u₁ hu₁ u₂]
      exact hSdot.2.2 hu₁ hu₂ fun h ↦ hxy (congrArg rest h)
  obtain ⟨b, hbrange, _, _, _⟩ := exists_basis_of_mem_orthogonalIntSet hN hS0
  let v₀ : EuclideanSpace ℝ (Fin (4 * k)) := intVecToEuclidean (rest v)
  have hbi : ∀ i : Fin (4 * k), ⟪b i, v₀⟫_ℝ = 0 := by
    intro i
    have hmem : b i ∈ Set.range b := ⟨i, rfl⟩
    rw [hbrange] at hmem
    rcases hmem with ⟨u₀, hu₀, hbi_eq⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₀) with ⟨u, hu, rfl⟩
    rw [← hbi_eq]
    simp only [v₀, inner_intVecToEuclidean]
    rw [hrest_dot u hu v, horth u hu, Int.cast_zero]
  have hv0_inner : ⟪v₀, v₀⟫_ℝ = 0 := by
    have hvsum : v₀ = ∑ i : Fin (4 * k), b.repr v₀ i • b i := (b.sum_repr v₀).symm
    calc
      ⟪v₀, v₀⟫_ℝ = ⟪∑ i : Fin (4 * k), b.repr v₀ i • b i, v₀⟫_ℝ := by
        nth_rw 1 [hvsum]
      _ = ∑ i : Fin (4 * k), b.repr v₀ i * ⟪b i, v₀⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hbi i, mul_zero]
  have hv0_zero : v₀ = 0 := inner_self_eq_zero.mp hv0_inner
  intro j hj
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin (4 * k)) ↦ x ⟨j.1, hj⟩) hv0_zero
  simpa [v₀, rest] using hcoord

/-- Dimension `4 * k + 2` obstruction (`main.tex` lines 669–672): for every $k \in \mathbb{Z}^+$,
any positive integer $N$ not representable as a sum of two squares lies outside
$\mathcal{C}_{4k+2}(4k, 4k + 1)$. -/
theorem not_mem_extendableNormSet_four_mul_add_two_pred {k N : ℕ} (hk : 0 < k)
    (hnot : ¬ ∃ x y : ℕ, N = x ^ 2 + y ^ 2) :
    N ∉ extendableNormSet (4 * k + 2) (4 * k + 2 - 2) (4 * k + 2 - 1) := by
  rw [show 4 * k + 2 - 2 = 4 * k by omega, show 4 * k + 2 - 1 = 4 * k + 1 by omega]
  intro hmem
  rw [mem_extendableNormSet_iff] at hmem
  rcases hmem with ⟨hNpos, hext⟩
  obtain ⟨S, hS, hsupp⟩ :=
    exists_four_block_orthogonalIntSet (k := k) (d := 4 * k + 2) (by omega) hNpos
  obtain ⟨S', hS', hSS'⟩ := hext S hS
  have hS_card : S.card = 4 * k := (mem_orthogonalIntSet_iff.mp hS).1
  have hS'_card : S'.card = 4 * k + 1 := (mem_orthogonalIntSet_iff.mp hS').1
  have hdiff_ne : (S' \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSS', hS_card, hS'_card]
    omega
  obtain ⟨v, hvdiff⟩ := hdiff_ne
  obtain ⟨hvS', hvS⟩ := Finset.mem_sdiff.mp hvdiff
  have hS'dot := mem_orthogonalIntSet_iff_dotProduct.mp hS'
  have horth : ∀ u ∈ S, u ⬝ᵥ v = 0 := fun u hu ↦
    hS'dot.2.2 (hSS' hu) hvS' (fun heq ↦ hvS (heq ▸ hu))
  have hv_zero := four_mul_orthogonal_kill_prefix hNpos hS hsupp horth
  have hv_norm : v ⬝ᵥ v = (N : ℤ) := hS'dot.2.1 v hvS'
  have hsum : v ⬝ᵥ v = v ⟨4 * k, by omega⟩ * v ⟨4 * k, by omega⟩ +
      v ⟨4 * k + 1, by omega⟩ * v ⟨4 * k + 1, by omega⟩ := by
    rw [dotProduct_fin_add_two]
    have hpref : ∑ i : Fin (4 * k), v ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hv_zero ⟨i.1, by omega⟩ i.2, zero_mul]
    rw [hpref, zero_add]
  have hsq : N = (v ⟨4 * k, by omega⟩).natAbs ^ 2 + (v ⟨4 * k + 1, by omega⟩).natAbs ^ 2 := by
    apply Int.natCast_inj.mp
    push_cast
    rw [sq_abs, sq_abs, sq, sq, ← hsum, hv_norm]
  exact hnot ⟨_, _, hsq⟩

/-- Corollary in dimensions $d = 4k + 2$ ($k \in \mathbb{Z}^+$): any positive integer $N$ not
representable as a sum of two squares lies outside $\mathcal{C}_{4k+2}(4k, 4k + 2)$. -/
theorem not_mem_extendableNormSet_four_mul_add_two_self {k N : ℕ} (hk : 0 < k)
    (hnot : ¬ ∃ x y : ℕ, N = x ^ 2 + y ^ 2) :
    N ∉ extendableNormSet (4 * k + 2) (4 * k + 2 - 2) (4 * k + 2) := by
  intro hmem
  have hsub : extendableNormSet (4 * k + 2) (4 * k + 2 - 2) (4 * k + 2) ⊆
      extendableNormSet (4 * k + 2) (4 * k + 2 - 2) (4 * k + 2 - 1) :=
    extendableNormSet_subset_mono_right (by omega) (by omega)
  exact not_mem_extendableNormSet_four_mul_add_two_pred hk hnot (hsub hmem)

/-- Non-vacuity witness for `not_mem_extendableNormSet_four_mul_add_two_pred` and
`not_mem_extendableNormSet_four_mul_add_two_self`: in dimension `6` (`k = 1`), `3 ∉ C_6(4, 5)` and
`3 ∉ C_6(4, 6)`. -/
theorem three_not_mem_extendableNormSet_six_four_five :
    3 ∉ extendableNormSet 6 4 5 ∧ 3 ∉ extendableNormSet 6 4 6 := by
  have hnot3 : ¬ ∃ x y : ℕ, 3 = x ^ 2 + y ^ 2 := by
    rintro ⟨x, y, hxy⟩
    have hx : x ≤ 1 := by nlinarith
    have hy : y ≤ 1 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
  exact ⟨not_mem_extendableNormSet_four_mul_add_two_pred (k := 1) (N := 3) (by omega) hnot3,
    not_mem_extendableNormSet_four_mul_add_two_self (k := 1) (N := 3) (by omega) hnot3⟩

end FourMulAddTwo


/-! ### Octonion matrix $C(\vec{x})$ and isomorphism with `CayleyDickson ℍ[R]` -/

section OctonionMatrix

section Basic

variable {R : Type*}

/-- Octonion coordinate conjugation $\vec{x}^* = (x_0, -x_1, \dots, -x_7)$ (`main.tex` line 810). -/
def octConj [Neg R] (x : Fin 8 → R) : Fin 8 → R :=
  ![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7]

/-- Defining formula for `octConj`. -/
theorem octConj_def [Neg R] (x : Fin 8 → R) :
    octConj x = ![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7] := by
  rfl

@[simp, grind =]
theorem octConj_zero_apply [Neg R] (x : Fin 8 → R) : octConj x 0 = x 0 := rfl

@[simp, grind =]
theorem octConj_succ_apply [Neg R] (x : Fin 8 → R) (i : Fin 7) :
    octConj x i.succ = -x i.succ := by
  fin_cases i <;> rfl

/-- The $8 \times 8$ octonion multiplication matrix $C(\vec{x})$ (`main.tex` lines 698–708), whose
matrix-vector product $C(\vec{x})\vec{y}$ computes the Cayley number product $\vec{x}\vec{y}$. -/
def octMulMatrix [Neg R] (x : Fin 8 → R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of
    ![ ![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7],
       ![x 1,  x 0, -x 4, -x 7,  x 2, -x 6,  x 5,  x 3],
       ![x 2,  x 4,  x 0, -x 5, -x 1,  x 3, -x 7,  x 6],
       ![x 3,  x 7,  x 5,  x 0, -x 6, -x 2,  x 4, -x 1],
       ![x 4, -x 2,  x 1,  x 6,  x 0, -x 7, -x 3,  x 5],
       ![x 5,  x 6, -x 3,  x 2,  x 7,  x 0, -x 1, -x 4],
       ![x 6, -x 5,  x 7, -x 4,  x 3,  x 1,  x 0, -x 2],
       ![x 7, -x 3, -x 6,  x 1, -x 5,  x 4,  x 2,  x 0] ]

/-- Defining formula for `octMulMatrix`. -/
theorem octMulMatrix_def [Neg R] (x : Fin 8 → R) :
    octMulMatrix x = Matrix.of
      ![ ![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7],
         ![x 1,  x 0, -x 4, -x 7,  x 2, -x 6,  x 5,  x 3],
         ![x 2,  x 4,  x 0, -x 5, -x 1,  x 3, -x 7,  x 6],
         ![x 3,  x 7,  x 5,  x 0, -x 6, -x 2,  x 4, -x 1],
         ![x 4, -x 2,  x 1,  x 6,  x 0, -x 7, -x 3,  x 5],
         ![x 5,  x 6, -x 3,  x 2,  x 7,  x 0, -x 1, -x 4],
         ![x 6, -x 5,  x 7, -x 4,  x 3,  x 1,  x 0, -x 2],
         ![x 7, -x 3, -x 6,  x 1, -x 5,  x 4,  x 2,  x 0] ] := by
  rfl

@[simp, grind =]
theorem octMulMatrix_apply_zero_col [Neg R] (x : Fin 8 → R) (i : Fin 8) :
    octMulMatrix x i 0 = x i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem octMulMatrix_apply_zero_row [Neg R] (x : Fin 8 → R) (j : Fin 8) :
    octMulMatrix x 0 j = octConj x j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem octMulMatrix_apply_diag [Neg R] (x : Fin 8 → R) (i : Fin 8) :
    octMulMatrix x i i = x 0 := by
  fin_cases i <;> rfl

theorem octConj_octConj [AddGroup R] (x : Fin 8 → R) : octConj (octConj x) = x := by
  ext i
  fin_cases i <;> simp [octConj]

@[simp]
theorem octMulMatrix_transpose [AddGroup R] (x : Fin 8 → R) :
    (octMulMatrix x)ᵀ = octMulMatrix (octConj x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [octMulMatrix, octConj]

end Basic

section CommRing

variable {R : Type*} [CommRing R]

@[simp]
theorem octConj_dotProduct_octConj (x y : Fin 8 → R) : octConj x ⬝ᵥ octConj y = x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_eight, octConj]

/-- Canonical $R$-linear equivalence between $\mathbb{R}^8$ (indexed by `Fin 8 → R`) and the
genuine Cayley–Dickson octonion algebra `TauCeti.CayleyDickson ℍ[R]`, preserving norms and turning
matrix multiplication `octMulMatrix x *ᵥ y` into octonion multiplication. -/
def octVecEquiv : (Fin 8 → R) ≃ₗ[R] CayleyDickson ℍ[R] where
  toFun x := ⟨⟨x 0, x 1, x 2, x 4⟩, ⟨x 3, x 7, x 5, -x 6⟩⟩
  invFun q :=
    ![q.fst.re, q.fst.imI, q.fst.imJ, q.snd.re, q.fst.imK, q.snd.imJ, -q.snd.imK, q.snd.imI]
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv q := by ext <;> simp

/-- Defining formula for `octVecEquiv`. -/
theorem octVecEquiv_def (x : Fin 8 → R) :
    octVecEquiv x = ⟨⟨x 0, x 1, x 2, x 4⟩, ⟨x 3, x 7, x 5, -x 6⟩⟩ := by
  rfl

@[simp, grind =]
theorem octVecEquiv_apply_fst (x : Fin 8 → R) :
    (octVecEquiv x).fst = ⟨x 0, x 1, x 2, x 4⟩ := rfl

@[simp, grind =]
theorem octVecEquiv_apply_snd (x : Fin 8 → R) :
    (octVecEquiv x).snd = ⟨x 3, x 7, x 5, -x 6⟩ := rfl

@[simp]
theorem octVecEquiv_symm_apply (q : CayleyDickson ℍ[R]) :
    (octVecEquiv (R := R)).symm q =
      ![q.fst.re, q.fst.imI, q.fst.imJ, q.snd.re, q.fst.imK, q.snd.imJ, -q.snd.imK, q.snd.imI] :=
  rfl

@[simp]
theorem octVecEquiv_octConj (x : Fin 8 → R) :
    octVecEquiv (octConj x) = star (octVecEquiv x) := by
  ext <;> simp [octConj]

@[simp]
theorem normSq_octVecEquiv (x : Fin 8 → R) :
    normSq (octVecEquiv x) = x ⬝ᵥ x := by
  simp only [normSq_def, Quaternion.normSq_def', octVecEquiv_apply_fst, octVecEquiv_apply_snd,
    dotProduct, Fin.sum_univ_eight]
  ring

theorem re_octVecEquiv_mul_star (x y : Fin 8 → R) :
    (octVecEquiv x * star (octVecEquiv y)).fst.re = x ⬝ᵥ y := by
  simp only [mul_fst, star_fst, star_snd, Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    octVecEquiv_apply_fst, octVecEquiv_apply_snd, dotProduct, Fin.sum_univ_eight]
  ring

/-- The matrix-vector product `octMulMatrix x *ᵥ y` coincides with multiplication in
`TauCeti.CayleyDickson ℍ[R]` under `octVecEquiv` (`main.tex` lines 710–712). -/
@[simp]
theorem octVecEquiv_octMulMatrix_mulVec (x y : Fin 8 → R) :
    octVecEquiv (octMulMatrix x *ᵥ y) = octVecEquiv x * octVecEquiv y := by
  have hcoord : ∀ i : Fin 8, (octMulMatrix x *ᵥ y) i =
      ((octVecEquiv (R := R)).symm (octVecEquiv x * octVecEquiv y)) i := by
    intro i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, octMulMatrix] <;> ring
  have hvec : octMulMatrix x *ᵥ y =
      (octVecEquiv (R := R)).symm (octVecEquiv x * octVecEquiv y) := funext hcoord
  rw [hvec, octVecEquiv.apply_symm_apply]

theorem octMulMatrix_mulVec_normSq (x y : Fin 8 → R) :
    (octMulMatrix x *ᵥ y) ⬝ᵥ (octMulMatrix x *ᵥ y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [← normSq_octVecEquiv, octVecEquiv_octMulMatrix_mulVec, normSq_mul,
    normSq_octVecEquiv, normSq_octVecEquiv]

/-- Column orthogonality of $C(\vec{x})$: $C(\vec{x})^T C(\vec{x}) = (\vec{x} \cdot \vec{x}) I_8$.
-/
theorem octMulMatrix_transpose_mul (x : Fin 8 → R) :
    (octMulMatrix x)ᵀ * octMulMatrix x = (x ⬝ᵥ x) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  ext i j
  have hvec : (octMulMatrix x)ᵀ *ᵥ (octMulMatrix x *ᵥ Pi.single j 1) =
      (x ⬝ᵥ x) • (Pi.single j (1 : R) : Fin 8 → R) := by
    apply octVecEquiv.injective
    rw [octMulMatrix_transpose, octVecEquiv_octMulMatrix_mulVec, octVecEquiv_octConj,
      octVecEquiv_octMulMatrix_mulVec, star_mul_mul_left, normSq_octVecEquiv, map_smul]
  rw [Matrix.mulVec_mulVec] at hvec
  have hi := congrFun hvec i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.one_apply] at hi ⊢
  exact hi

/-- Row orthogonality of $C(\vec{x})$ (`main.tex` line 713):
$C(\vec{x}) C(\vec{x})^T = (\vec{x} \cdot \vec{x}) I_8$. -/
theorem octMulMatrix_mul_transpose (x : Fin 8 → R) :
    octMulMatrix x * (octMulMatrix x)ᵀ = (x ⬝ᵥ x) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  have h := octMulMatrix_transpose_mul (octConj x)
  rw [← octMulMatrix_transpose, Matrix.transpose_transpose, octConj_dotProduct_octConj] at h
  exact h

theorem octMulMatrix_row_dotProduct (x : Fin 8 → R) (i j : Fin 8) :
    octMulMatrix x i ⬝ᵥ octMulMatrix x j = if i = j then x ⬝ᵥ x else 0 := by
  have h := congrFun (congrFun (octMulMatrix_mul_transpose x) i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  simpa only [dotProduct, Matrix.transpose_apply] using h

theorem octMulMatrix_col_dotProduct (x : Fin 8 → R) (i j : Fin 8) :
    (octMulMatrix x)ᵀ i ⬝ᵥ (octMulMatrix x)ᵀ j = if i = j then x ⬝ᵥ x else 0 := by
  simpa only [octMulMatrix_transpose, octConj_dotProduct_octConj] using
    octMulMatrix_row_dotProduct (octConj x) i j

end CommRing

end OctonionMatrix


/-! ### Dimension `8` and `8 ∣ d` / `4 ∣ d` -/

section DimEightAndBlocks

private def finProdEightEquiv (m : ℕ) : Fin m × Fin 8 ≃ Fin (8 * m) where
  toFun p := ⟨8 * p.1.1 + p.2.1, by omega⟩
  invFun k :=
    (⟨k.1 / 8, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.1 % 8, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨r, s⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

private def finProdFourEquiv (m : ℕ) : Fin m × Fin 4 ≃ Fin (4 * m) where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun k :=
    (⟨k.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨r, s⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

private lemma image_univ_mem_orthogonalIntSet {d N k : ℕ} (hN : 0 < N)
    (u : Fin k → Fin d → ℤ)
    (hu_dot : ∀ i j : Fin k, u i ⬝ᵥ u j = if i = j then (N : ℤ) else 0) :
    Finset.univ.image u ∈ orthogonalIntSet d N k := by
  have huinj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    have hdot := hu_dot i j
    simp only [hne, ↓reduceIte, hij] at hdot
    have hself := hu_dot j j
    simp only [↓reduceIte] at hself
    rw [hself] at hdot
    exact (Int.natCast_ne_zero.mpr hN.ne') hdot
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by rw [Finset.card_image_of_injective _ huinj, Finset.card_fin], ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    simpa using hu_dot j j
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg u h)
    simpa [hij] using hu_dot i j

private lemma oct_block_extension {m N : ℕ} (hN : 0 < N) (v : Fin (8 * m) → ℤ)
    (hv : v ⬝ᵥ v = (N : ℤ)) :
    ∃ S ∈ orthogonalIntSet (8 * m) N 8, v ∈ S := by
  let vblk : Fin m → Fin 8 → ℤ := fun r s ↦ v (finProdEightEquiv m (r, s))
  have hv_sum : ∑ r : Fin m, vblk r ⬝ᵥ vblk r = (N : ℤ) := by
    rw [← hv, dotProduct, ← Equiv.sum_comp (finProdEightEquiv m) (fun k ↦ v k * v k),
      Fintype.sum_prod_type]
    rfl
  let u : Fin 8 → Fin (8 * m) → ℤ := fun j k ↦
    octMulMatrix (octConj (vblk (finProdEightEquiv m |>.symm k).1)) j
      (finProdEightEquiv m |>.symm k).2
  have hu_dot : ∀ i j : Fin 8, u i ⬝ᵥ u j = if i = j then (N : ℤ) else 0 := by
    intro i j
    rw [dotProduct, ← Equiv.sum_comp (finProdEightEquiv m) (fun k ↦ u i k * u j k),
      Fintype.sum_prod_type]
    have hblk : ∀ r : Fin m, (∑ s : Fin 8,
        u i (finProdEightEquiv m (r, s)) * u j (finProdEightEquiv m (r, s))) =
        if i = j then vblk r ⬝ᵥ vblk r else 0 := fun r ↦ by
      have hrow := octMulMatrix_row_dotProduct (octConj (vblk r)) i j
      rw [octConj_dotProduct_octConj] at hrow
      rw [← hrow]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [u]
    simp_rw [hblk]
    split_ifs with hij
    · exact hv_sum
    · simp
  have hu0 : u 0 = v := by
    funext k
    simp only [u, octMulMatrix_apply_zero_row, octConj_octConj, vblk, Prod.mk.eta,
      Equiv.apply_symm_apply]
  exact ⟨Finset.univ.image u, image_univ_mem_orthogonalIntSet hN u hu_dot,
    hu0 ▸ Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩

private lemma quat_block_extension {m N : ℕ} (hN : 0 < N) (v : Fin (4 * m) → ℤ)
    (hv : v ⬝ᵥ v = (N : ℤ)) :
    ∃ S ∈ orthogonalIntSet (4 * m) N 4, v ∈ S := by
  let vblk : Fin m → Fin 4 → ℤ := fun r s ↦ v (finProdFourEquiv m (r, s))
  have hv_sum : ∑ r : Fin m, vblk r ⬝ᵥ vblk r = (N : ℤ) := by
    rw [← hv, dotProduct, ← Equiv.sum_comp (finProdFourEquiv m) (fun k ↦ v k * v k),
      Fintype.sum_prod_type]
    rfl
  let basisQ : Fin 4 → ℍ[ℤ] :=
    ![1, Quaternion.basisI ℤ, Quaternion.basisJ ℤ, Quaternion.basisK ℤ]
  have hbasis_dot : ∀ i j : Fin 4,
      quatToVec4 (basisQ i) ⬝ᵥ quatToVec4 (basisQ j) =
        if i = j then (1 : ℤ) else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let u : Fin 4 → Fin (4 * m) → ℤ := fun j k ↦
    quatToVec4 (basisQ j * vec4ToQuat
      (vblk (finProdFourEquiv m |>.symm k).1)) (finProdFourEquiv m |>.symm k).2
  have hu_dot : ∀ i j : Fin 4, u i ⬝ᵥ u j = if i = j then (N : ℤ) else 0 := by
    intro i j
    rw [dotProduct, ← Equiv.sum_comp (finProdFourEquiv m) (fun k ↦ u i k * u j k),
      Fintype.sum_prod_type]
    have hblk : ∀ r : Fin m, (∑ s : Fin 4,
        u i (finProdFourEquiv m (r, s)) * u j (finProdFourEquiv m (r, s))) =
        if i = j then vblk r ⬝ᵥ vblk r else 0 := fun r ↦ by
      have hmul := dotProduct_quatToVec4_mul_right (basisQ i) (basisQ j)
        (vec4ToQuat (vblk r))
      rw [normSq_vec4ToQuat, hbasis_dot i j] at hmul
      have hsum_eq : (∑ s : Fin 4,
          u i (finProdFourEquiv m (r, s)) * u j (finProdFourEquiv m (r, s))) =
          quatToVec4 (basisQ i * vec4ToQuat (vblk r)) ⬝ᵥ
            quatToVec4 (basisQ j * vec4ToQuat (vblk r)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [u]
      rw [hsum_eq, hmul]
      split_ifs <;> simp
    simp_rw [hblk]
    split_ifs with hij
    · exact hv_sum
    · simp
  have hu0 : u 0 = v := by
    funext k
    simp only [u, basisQ, Matrix.cons_val_zero, one_mul, quatToVec4_vec4ToQuat, vblk,
      Prod.mk.eta, Equiv.apply_symm_apply]
  exact ⟨Finset.univ.image u, image_univ_mem_orthogonalIntSet hN u hu_dot,
    hu0 ▸ Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩

/-- Corollary , first part (`main.tex` lines 721–723): if $8 \mid d$ and
$1 < n_2 \le 8$, then $\mathcal{C}_d(1, n_2) = \mathbb{Z}^+$. -/
theorem extendableNormSet_one_of_eight_dvd {d n₂ : ℕ} (hd : 8 ∣ d) (h12 : 1 < n₂) (h28 : n₂ ≤ 8) :
    extendableNormSet d 1 n₂ = Set.Ici 1 := by
  obtain ⟨m, rfl⟩ := hd
  have h8 : extendableNormSet (8 * m) 1 8 = Set.Ici 1 := by
    refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
    have hNpos : 0 < N := hN
    rw [mem_extendableNormSet_iff]
    refine ⟨hNpos, fun S hS ↦ ?_⟩
    have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSdot.1
    have hv : v ⬝ᵥ v = (N : ℤ) := hSdot.2.1 v (Finset.mem_singleton_self v)
    obtain ⟨S', hS', hvS'⟩ := oct_block_extension hNpos v hv
    exact ⟨S', hS', Finset.singleton_subset_iff.mpr hvS'⟩
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) ?_
  calc
    Set.Ici 1 = extendableNormSet (8 * m) 1 8 := h8.symm
    _ ⊆ extendableNormSet (8 * m) 1 n₂ := extendableNormSet_subset_mono_right h12.le h28

/-- Dimension $8$ singleton extension (`main.tex` lines 715–717): for $1 < n_2 \le 8$,
$\mathcal{C}_8(1, n_2) = \mathbb{Z}^+$. -/
theorem extendableNormSet_eight_one {n₂ : ℕ} (h12 : 1 < n₂) (h28 : n₂ ≤ 8) :
    extendableNormSet 8 1 n₂ = Set.Ici 1 :=
  extendableNormSet_one_of_eight_dvd (by decide) h12 h28

/-- Corollary , second part (`main.tex` lines 721–723): if $4 \mid d$ and
$1 < n_2 \le 4$, then $\mathcal{C}_d(1, n_2) = \mathbb{Z}^+$. -/
theorem extendableNormSet_one_of_four_dvd {d n₂ : ℕ} (hd : 4 ∣ d) (h12 : 1 < n₂) (h24 : n₂ ≤ 4) :
    extendableNormSet d 1 n₂ = Set.Ici 1 := by
  obtain ⟨m, rfl⟩ := hd
  have h4 : extendableNormSet (4 * m) 1 4 = Set.Ici 1 := by
    refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
    have hNpos : 0 < N := hN
    rw [mem_extendableNormSet_iff]
    refine ⟨hNpos, fun S hS ↦ ?_⟩
    have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSdot.1
    have hv : v ⬝ᵥ v = (N : ℤ) := hSdot.2.1 v (Finset.mem_singleton_self v)
    obtain ⟨S', hS', hvS'⟩ := quat_block_extension hNpos v hv
    exact ⟨S', hS', Finset.singleton_subset_iff.mpr hvS'⟩
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) ?_
  calc
    Set.Ici 1 = extendableNormSet (4 * m) 1 4 := h4.symm
    _ ⊆ extendableNormSet (4 * m) 1 n₂ := extendableNormSet_subset_mono_right h12.le h24

end DimEightAndBlocks


/-! ### Seven-dimensional binary cross product -/

section SevenDimCrossProduct

section RingOps

variable {R : Type*}

/-- Embed a $7$-vector $\vec{v} \in R^7$ as the pure octonion coordinate vector $(0, \vec{v}) \in
R^8$. -/
def vecCons0 [Zero R] (v : Fin 7 → R) : Fin 8 → R :=
  ![0, v 0, v 1, v 2, v 3, v 4, v 5, v 6]

/-- Defining formula for `vecCons0`. -/
theorem vecCons0_def [Zero R] (v : Fin 7 → R) :
    vecCons0 v = ![0, v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by
  rfl

@[simp, grind =]
theorem vecCons0_zero [Zero R] (v : Fin 7 → R) : vecCons0 v 0 = 0 := rfl

@[simp, grind =]
theorem vecCons0_succ [Zero R] (v : Fin 7 → R) (i : Fin 7) : vecCons0 v i.succ = v i := by
  fin_cases i <;> rfl

/-- The $7 \times 7$ pure octonion matrix $P(\vec{v}) = (c_{ij}(0, \vec{v}))_{i,j=2}^8$
(`main.tex` lines 726–728). -/
def octPureMulMatrix [Zero R] [Neg R] (v : Fin 7 → R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of fun i j ↦ octMulMatrix (vecCons0 v) i.succ j.succ

/-- Defining formula for `octPureMulMatrix`. -/
theorem octPureMulMatrix_def [Zero R] [Neg R] (v : Fin 7 → R) :
    octPureMulMatrix v = Matrix.of fun i j ↦ octMulMatrix (vecCons0 v) i.succ j.succ := by
  rfl

@[simp, grind =]
theorem octPureMulMatrix_apply [Zero R] [Neg R] (v : Fin 7 → R) (i j : Fin 7) :
    octPureMulMatrix v i j = octMulMatrix (vecCons0 v) i.succ j.succ := rfl

theorem octPureMulMatrix_diag [Zero R] [Neg R] (v : Fin 7 → R) (i : Fin 7) :
    octPureMulMatrix v i i = 0 := by
  simp [octPureMulMatrix]

@[simp]
theorem octPureMulMatrix_transpose [AddGroup R] (v : Fin 7 → R) :
    (octPureMulMatrix v)ᵀ = -octPureMulMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [octPureMulMatrix, octMulMatrix, vecCons0]

end RingOps

section CommRing

variable {R : Type*} [CommRing R]

/-- The $7$-dimensional octonionic cross product $\vec{v} \times \vec{w} = P(\vec{v})\vec{w}$
(`main.tex` line 730). -/
def octCross (v w : Fin 7 → R) : Fin 7 → R :=
  octPureMulMatrix v *ᵥ w

/-- Defining formula for `octCross`. -/
theorem octCross_def (v w : Fin 7 → R) : octCross v w = octPureMulMatrix v *ᵥ w := by
  rfl

@[simp]
theorem octCross_apply (v w : Fin 7 → R) (i : Fin 7) :
    octCross v w i = ∑ j : Fin 7, octPureMulMatrix v i j * w j := rfl

@[simp]
theorem vecCons0_dotProduct_vecCons0 (v w : Fin 7 → R) :
    vecCons0 v ⬝ᵥ vecCons0 w = v ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_succ]

@[simp]
theorem octMulMatrix_vecCons0_mulVec_zero (v w : Fin 7 → R) :
    (octMulMatrix (vecCons0 v) *ᵥ vecCons0 w) 0 = -(v ⬝ᵥ w) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_seven, octMulMatrix, vecCons0]
  ring

@[simp]
theorem octMulMatrix_vecCons0_mulVec_succ (v w : Fin 7 → R) (i : Fin 7) :
    (octMulMatrix (vecCons0 v) *ᵥ vecCons0 w) i.succ = octCross v w i := by
  simp [octCross, octPureMulMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem octCross_skew (v w : Fin 7 → R) : octCross v w = -octCross w v := by
  ext i
  fin_cases i <;>
    simp [octCross, octPureMulMatrix, octMulMatrix, vecCons0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_seven] <;> ring

private lemma sum_fin_skew_eq_zero :
    ∀ {n : ℕ} (f : Fin n → Fin n → R),
      (∀ i, f i i = 0) → (∀ i j, f i j + f j i = 0) → ∑ i, ∑ j, f i j = 0
  | 0, _, _, _ => by simp
  | n + 1, f, hdiag, hneg => by
    have ih := sum_fin_skew_eq_zero (fun i j : Fin n ↦ f i.castSucc j.castSucc)
      (fun i ↦ hdiag i.castSucc) (fun i j ↦ hneg i.castSucc j.castSucc)
    have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j) =
        (∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc) +
          (∑ i : Fin n, (f i.castSucc (Fin.last n) + f (Fin.last n) i.castSucc)) +
            f (Fin.last n) (Fin.last n) := by
      simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
      ring
    rw [hsplit, ih, Finset.sum_eq_zero fun i _ ↦ hneg i.castSucc (Fin.last n),
      hdiag (Fin.last n), zero_add, add_zero]

private theorem dotProduct_mulVec_self_eq_zero_of_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) (w : Fin n → R) :
    (A *ᵥ w) ⬝ᵥ w = 0 := by
  let f : Fin n → Fin n → R := fun i j ↦ A i j * (w j * w i)
  have hsum : (A *ᵥ w) ⬝ᵥ w = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, f]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact sum_fin_skew_eq_zero f (fun i ↦ by simp [f, hdiag])
    (fun i j ↦ by simp only [f, hskew i j]; ring)

/-- Orthogonality of $\vec{v} \times \vec{w}$ to $\vec{w}$ (,
`main.tex` line 736). -/
@[simp]
theorem octCross_dotProduct_right (v w : Fin 7 → R) : octCross v w ⬝ᵥ w = 0 := by
  refine dotProduct_mulVec_self_eq_zero_of_skew (octPureMulMatrix v)
    (octPureMulMatrix_diag v) (fun i j ↦ ?_) w
  exact congrFun (congrFun (octPureMulMatrix_transpose v) j) i

/-- Orthogonality of $\vec{v} \times \vec{w}$ to $\vec{v}$ (,
`main.tex` line 734). -/
@[simp]
theorem octCross_dotProduct_left (v w : Fin 7 → R) : octCross v w ⬝ᵥ v = 0 := by
  rw [octCross_skew, neg_dotProduct, octCross_dotProduct_right, neg_zero]

/-- Norm identity $\|\vec{v} \times \vec{w}\|^2 + (\vec{v} \cdot \vec{w})^2 =
\|\vec{v}\|^2 \|\vec{w}\|^2$ (, `main.tex` line 738). -/
theorem octCross_norm_sq_add_dotProduct_sq (v w : Fin 7 → R) :
    octCross v w ⬝ᵥ octCross v w + (v ⬝ᵥ w) ^ 2 = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  have hnorm := octMulMatrix_mulVec_normSq (vecCons0 v) (vecCons0 w)
  have hsplit : (octMulMatrix (vecCons0 v) *ᵥ vecCons0 w) ⬝ᵥ
      (octMulMatrix (vecCons0 v) *ᵥ vecCons0 w) =
      (v ⬝ᵥ w) ^ 2 + octCross v w ⬝ᵥ octCross v w := by
    rw [dotProduct, Fin.sum_univ_succ, octMulMatrix_vecCons0_mulVec_zero]
    have hrest : (∑ i : Fin 7,
        (octMulMatrix (vecCons0 v) *ᵥ vecCons0 w) i.succ *
          (octMulMatrix (vecCons0 v) *ᵥ vecCons0 w) i.succ) =
        octCross v w ⬝ᵥ octCross v w := by
      simp [dotProduct]
    rw [hrest]
    ring
  rw [hsplit, vecCons0_dotProduct_vecCons0, vecCons0_dotProduct_vecCons0] at hnorm
  exact (add_comm _ _).trans hnorm

/-- Compatibility of `octCross` with `TauCeti.CayleyDickson.cross` on imaginary octonions when
`2` is invertible. -/
theorem octVecEquiv_vecCons0_octCross [Invertible (2 : R)] (v w : Fin 7 → R) :
    octVecEquiv (vecCons0 (octCross v w)) =
      cross (octVecEquiv (vecCons0 v)) (octVecEquiv (vecCons0 w)) := by
  have hv_im : octVecEquiv (vecCons0 v) ∈ imaginary R := by
    rw [mem_imaginary_iff_re]; rfl
  have hw_im : octVecEquiv (vecCons0 w) ∈ imaginary R := by
    rw [mem_imaginary_iff_re]; rfl
  let e0 : Fin 8 → R := fun i ↦ if i = 0 then 1 else 0
  have he0 : octVecEquiv e0 = 1 := by ext <;> simp [e0]
  have hvec : octMulMatrix (vecCons0 v) *ᵥ vecCons0 w =
      -((v ⬝ᵥ w) • e0) + vecCons0 (octCross v w) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [e0]
    | succ j => simp [e0]
  have hdecomp := congrArg (octVecEquiv (R := R)) hvec
  rw [octVecEquiv_octMulMatrix_mulVec, map_add, map_neg, map_smul, he0] at hdecomp
  have hcross := mul_eq_neg_smul_one_add_cross hv_im hw_im
  have hg : imaginaryForm (octVecEquiv (vecCons0 v)) (octVecEquiv (vecCons0 w)) = v ⬝ᵥ w := by
    rw [imaginaryForm_eq_re_mul_star _ hw_im, re_octVecEquiv_mul_star,
      vecCons0_dotProduct_vecCons0]
  rw [hg] at hcross
  rw [hcross, neg_smul] at hdecomp
  exact add_left_cancel hdecomp.symm

end CommRing

end SevenDimCrossProduct

/-! ### Eight-dimensional ternary cross product (`main.tex` lines 800–810) -/

section EightDimTernaryCross

variable {R : Type*} [CommRing R]

/-- The $8$-dimensional ternary cross product $\vec{x} \times \vec{y} \times \vec{z} =
-C(\vec{x}) C(\vec{y}^*) \vec{z} + (\vec{y} \cdot \vec{z})\vec{x} -
(\vec{z} \cdot \vec{x})\vec{y} + (\vec{x} \cdot \vec{y})\vec{z}$ (`main.tex` lines 803–809). -/
def octTernaryCross (x y z : Fin 8 → R) : Fin 8 → R :=
  -(octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) +
    (y ⬝ᵥ z) • x - (z ⬝ᵥ x) • y + (x ⬝ᵥ y) • z

/-- Defining formula for `octTernaryCross`. -/
theorem octTernaryCross_def (x y z : Fin 8 → R) :
    octTernaryCross x y z =
      -(octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) +
        (y ⬝ᵥ z) • x - (z ⬝ᵥ x) • y + (x ⬝ᵥ y) • z := by
  rfl

private theorem dotProduct_octMulMatrix_left_conj (x y z : Fin 8 → R) :
    (octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) ⬝ᵥ x =
      (x ⬝ᵥ x) * (y ⬝ᵥ z) := by
  have hx := re_octVecEquiv_mul_star (octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) x
  rw [octVecEquiv_octMulMatrix_mulVec, octVecEquiv_octMulMatrix_mulVec, octVecEquiv_octConj] at hx
  have hrot : ((octVecEquiv x * (star (octVecEquiv y) * octVecEquiv z)) *
      star (octVecEquiv x)).fst.re =
      (star (octVecEquiv x) * (octVecEquiv x * (star (octVecEquiv y) * octVecEquiv z))).fst.re :=
    re_mul_comm _ _
  rw [star_mul_mul_left, smul_fst, Quaternion.re_smul, smul_eq_mul,
    normSq_octVecEquiv, mul_fst] at hrot
  have hyz : (star (octVecEquiv y) * octVecEquiv z).fst.re = y ⬝ᵥ z := by
    rw [re_mul_comm, re_octVecEquiv_mul_star, dotProduct_comm]
  rw [hyz] at hrot
  exact hx.symm.trans hrot

private theorem dotProduct_octMulMatrix_right_conj (x y z : Fin 8 → R) :
    (octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) ⬝ᵥ z =
      (z ⬝ᵥ z) * (x ⬝ᵥ y) := by
  have hz := re_octVecEquiv_mul_star (octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) z
  rw [octVecEquiv_octMulMatrix_mulVec, octVecEquiv_octMulMatrix_mulVec, octVecEquiv_octConj] at hz
  have hassoc : ((octVecEquiv x * (star (octVecEquiv y) * octVecEquiv z)) *
      star (octVecEquiv z)).fst.re =
      (octVecEquiv x * ((star (octVecEquiv y) * octVecEquiv z) *
        star (octVecEquiv z))).fst.re :=
    re_mul_mul _ _ _
  rw [mul_mul_star_right, mul_smul_comm, smul_fst, Quaternion.re_smul, smul_eq_mul,
    normSq_octVecEquiv, re_octVecEquiv_mul_star] at hassoc
  exact hz.symm.trans hassoc

private theorem star_mul_add_star_mul (a b : CayleyDickson ℍ[R]) :
    star a * b + star b * a = (2 * (a * star b).fst.re) • (1 : CayleyDickson ℍ[R]) := by
  ext <;> simp <;> ring

private theorem dotProduct_octMulMatrix_middle_conj (x y z : Fin 8 → R) :
    (octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) ⬝ᵥ y =
      2 * (y ⬝ᵥ z) * (x ⬝ᵥ y) - (y ⬝ᵥ y) * (x ⬝ᵥ z) := by
  have hswap : star (octVecEquiv y) * octVecEquiv z =
      (2 * (y ⬝ᵥ z)) • (1 : CayleyDickson ℍ[R]) - star (octVecEquiv z) * octVecEquiv y := by
    have h := star_mul_add_star_mul (octVecEquiv y) (octVecEquiv z)
    rw [re_octVecEquiv_mul_star] at h
    exact eq_sub_of_add_eq h
  calc
    (octMulMatrix x *ᵥ (octMulMatrix (octConj y) *ᵥ z)) ⬝ᵥ y
        = ((octVecEquiv x * (star (octVecEquiv y) * octVecEquiv z)) *
            star (octVecEquiv y)).fst.re := by
          rw [← re_octVecEquiv_mul_star, octVecEquiv_octMulMatrix_mulVec,
            octVecEquiv_octMulMatrix_mulVec, octVecEquiv_octConj]
    _ = (octVecEquiv x * ((star (octVecEquiv y) * octVecEquiv z) *
            star (octVecEquiv y))).fst.re := re_mul_mul _ _ _
    _ = (octVecEquiv x * (((2 * (y ⬝ᵥ z)) • (1 : CayleyDickson ℍ[R]) -
            star (octVecEquiv z) * octVecEquiv y) * star (octVecEquiv y))).fst.re := by
          rw [hswap]
    _ = (octVecEquiv x * ((2 * (y ⬝ᵥ z)) • star (octVecEquiv y) -
            (y ⬝ᵥ y) • star (octVecEquiv z))).fst.re := by
          rw [sub_mul, smul_mul_assoc, one_mul, mul_mul_star_right, normSq_octVecEquiv]
    _ = 2 * (y ⬝ᵥ z) * (x ⬝ᵥ y) - (y ⬝ᵥ y) * (x ⬝ᵥ z) := by
          rw [mul_sub, mul_smul_comm, mul_smul_comm, sub_fst, smul_fst, smul_fst,
            Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_smul, smul_eq_mul, smul_eq_mul,
            re_octVecEquiv_mul_star, re_octVecEquiv_mul_star]

/-- Orthogonality of $\vec{x} \times \vec{y} \times \vec{z}$ to $\vec{x}$ (`main.tex` line 822). -/
@[simp]
theorem octTernaryCross_dotProduct_left (x y z : Fin 8 → R) :
    octTernaryCross x y z ⬝ᵥ x = 0 := by
  simp only [octTernaryCross, sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct,
    smul_eq_mul, dotProduct_octMulMatrix_left_conj]
  rw [dotProduct_comm y x, dotProduct_comm z x]
  ring

/-- Orthogonality of $\vec{x} \times \vec{y} \times \vec{z}$ to $\vec{y}$ (`main.tex` line 822). -/
@[simp]
theorem octTernaryCross_dotProduct_middle (x y z : Fin 8 → R) :
    octTernaryCross x y z ⬝ᵥ y = 0 := by
  simp only [octTernaryCross, sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct,
    smul_eq_mul, dotProduct_octMulMatrix_middle_conj]
  rw [dotProduct_comm z y, dotProduct_comm z x]
  ring

/-- Orthogonality of $\vec{x} \times \vec{y} \times \vec{z}$ to $\vec{z}$ (`main.tex` line 822). -/
@[simp]
theorem octTernaryCross_dotProduct_right (x y z : Fin 8 → R) :
    octTernaryCross x y z ⬝ᵥ z = 0 := by
  simp only [octTernaryCross, sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct,
    smul_eq_mul, dotProduct_octMulMatrix_right_conj]
  rw [dotProduct_comm x z, dotProduct_comm y z]
  ring

/-- Norm of the ternary cross product on mutually orthogonal vectors (`main.tex` line 823):
$\|\vec{x} \times \vec{y} \times \vec{z}\|^2 = \|\vec{x}\|^2 \|\vec{y}\|^2 \|\vec{z}\|^2$. -/
theorem octTernaryCross_norm_sq_of_orthogonal {x y z : Fin 8 → R}
    (hxy : x ⬝ᵥ y = 0) (hyz : y ⬝ᵥ z = 0) (hzx : z ⬝ᵥ x = 0) :
    octTernaryCross x y z ⬝ᵥ octTernaryCross x y z = (x ⬝ᵥ x) * (y ⬝ᵥ y) * (z ⬝ᵥ z) := by
  simp only [octTernaryCross, hxy, hyz, hzx, zero_smul, add_zero, sub_zero, neg_dotProduct,
    dotProduct_neg, neg_neg]
  rw [octMulMatrix_mulVec_normSq, octMulMatrix_mulVec_normSq, octConj_dotProduct_octConj,
    mul_assoc]

end EightDimTernaryCross


/-! ### Seven- and eight-dimensional divisible extension propositions (`main.tex` lines 749–837) -/

section DivisibleExtensions

private lemma insert_mem_orthogonalIntSet {d N n : ℕ} (hN : 0 < N)
    {S : Finset (Fin d → ℤ)} (hS : S ∈ orthogonalIntSet d N n)
    {u : Fin d → ℤ} (hu : u ⬝ᵥ u = (N : ℤ)) (horth : ∀ x ∈ S, u ⬝ᵥ x = 0) :
    insert u S ∈ orthogonalIntSet d N (n + 1) := by
  have huniv : ({u} : Finset (Fin d → ℤ)) ∈ orthogonalIntSet d N 1 := by
    rw [mem_orthogonalIntSet_iff_dotProduct]
    refine ⟨Finset.card_singleton u, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hu, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
    exact False.elim (hxy (hx.trans hy.symm))
  have hdisj : ∀ x ∈ S, ∀ y ∈ ({u} : Finset (Fin d → ℤ)), x ⬝ᵥ y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hy, dotProduct_comm]
    exact horth x hx
  have hU := orthogonalIntSet_disjoint_union_of_pos hN hS huniv hdisj
  rwa [show S ∪ {u} = insert u S by ext x; simp] at hU

private lemma zsmul_dotProduct_zsmul {n : ℕ} (a b : ℤ) (u v : Fin n → ℤ) :
    (a • u) ⬝ᵥ (b • v) = a * b * (u ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Seven-dimensional proposition (`main.tex` lines 749–757): if $K_1, K_2 \in \mathbb{Z}^+$,
$\{\vec{v}, \vec{w}\} \in \mathcal{O}_7(N, 2)$ with $N = K_1^2 K_2^2$, and $K_1 \mid \vec{v}$,
$K_2 \mid \vec{w}$, then $\vec{u} := (\vec{v}/K_1) \times (\vec{w}/K_2) \in \mathbb{Z}^7$ extends
$\{\vec{v}, \vec{w}\}$ to $\{\vec{v}, \vec{w}, \vec{u}\} \in \mathcal{O}_7(N, 3)$. -/
theorem exists_three_of_mem_orthogonalIntSet_seven_two {K₁ K₂ N : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) {v w : Fin 7 → ℤ}
    (hvw : ({v, w} : Finset (Fin 7 → ℤ)) ∈ orthogonalIntSet 7 N 2)
    (hN : N = K₁ ^ 2 * K₂ ^ 2)
    (hdvd₁ : ∀ i : Fin 7, (K₁ : ℤ) ∣ v i)
    (hdvd₂ : ∀ i : Fin 7, (K₂ : ℤ) ∣ w i) :
    ∃ u : Fin 7 → ℤ, ({v, w, u} : Finset (Fin 7 → ℤ)) ∈ orthogonalIntSet 7 N 3 := by
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos (pow_pos hK₁ 2) (pow_pos hK₂ 2)
  have hK₁ne : (K₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK₁.ne'
  have hK₂ne : (K₂ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK₂.ne'
  let v₀ : Fin 7 → ℤ := fun i ↦ (hdvd₁ i).choose
  let w₀ : Fin 7 → ℤ := fun i ↦ (hdvd₂ i).choose
  have hv₀ : v = (K₁ : ℤ) • v₀ := funext fun i ↦ (hdvd₁ i).choose_spec
  have hw₀ : w = (K₂ : ℤ) • w₀ := funext fun i ↦ (hdvd₂ i).choose_spec
  have hvwDot := mem_orthogonalIntSet_iff_dotProduct.mp hvw
  have hne_vw : v ≠ w := by
    intro h
    have hcard := hvwDot.1
    rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  have hv_sq : v ⬝ᵥ v = (N : ℤ) := hvwDot.2.1 v (Finset.mem_insert_self v {w})
  have hw_sq : w ⬝ᵥ w = (N : ℤ) :=
    hvwDot.2.1 w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hvw_orth : v ⬝ᵥ w = 0 :=
    hvwDot.2.2 (Finset.mem_insert_self v {w})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) hne_vw
  have hv₀_sq : v₀ ⬝ᵥ v₀ = (K₂ : ℤ) ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hK₁ne) ?_
    have hz := zsmul_dotProduct_zsmul (K₁ : ℤ) (K₁ : ℤ) v₀ v₀
    rw [← hv₀, hv_sq, show (N : ℤ) = (K₁ : ℤ) ^ 2 * (K₂ : ℤ) ^ 2 by exact_mod_cast hN, sq] at hz
    linarith [hz]
  have hw₀_sq : w₀ ⬝ᵥ w₀ = (K₁ : ℤ) ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hK₂ne) ?_
    have hz := zsmul_dotProduct_zsmul (K₂ : ℤ) (K₂ : ℤ) w₀ w₀
    rw [← hw₀, hw_sq, show (N : ℤ) = (K₁ : ℤ) ^ 2 * (K₂ : ℤ) ^ 2 by exact_mod_cast hN, sq] at hz
    linarith [hz]
  have hv₀w₀ : v₀ ⬝ᵥ w₀ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hK₁ne hK₂ne)
    have hz := zsmul_dotProduct_zsmul (K₁ : ℤ) (K₂ : ℤ) v₀ w₀
    rw [← hv₀, ← hw₀, hvw_orth] at hz
    exact hz.symm
  let u : Fin 7 → ℤ := octCross v₀ w₀
  have hu_sq : u ⬝ᵥ u = (N : ℤ) := by
    have hcr := octCross_norm_sq_add_dotProduct_sq v₀ w₀
    rw [hv₀w₀, zero_pow two_ne_zero, add_zero, hv₀_sq, hw₀_sq, mul_comm] at hcr
    exact hcr.trans (by exact_mod_cast hN.symm)
  have horth : ∀ x ∈ ({v, w} : Finset (Fin 7 → ℤ)), u ⬝ᵥ x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [hv₀, dotProduct_smul, smul_eq_mul, octCross_dotProduct_left, mul_zero]
    · rw [hw₀, dotProduct_smul, smul_eq_mul, octCross_dotProduct_right, mul_zero]
  have hins := insert_mem_orthogonalIntSet hNpos hvw hu_sq horth
  refine ⟨u, ?_⟩
  rwa [show insert u ({v, w} : Finset (Fin 7 → ℤ)) = {v, w, u} by ext x; simp; tauto] at hins

/-- Concrete $7$-dimensional divisible witness for $K_1 = 8$, $K_2 = 9$, $N = 5184$
(`main.tex` lines 770–782). -/
theorem fiveThousandOneHundredEightyFour_seven_witness :
    let v : Fin 7 → ℤ := ![8, 8, 24, 64, 8, 8, 16]
    let w : Fin 7 → ℤ := ![-9, 9, 9, -18, 18, 63, 18]
    let u : Fin 7 → ℤ := ![-1, -13, 53, -20, -30, -11, 28]
    u = octCross ![1, 1, 3, 8, 1, 1, 2] ![-1, 1, 1, -2, 2, 7, 2] ∧
      ({v, w, u} : Finset (Fin 7 → ℤ)) ∈ orthogonalIntSet 7 5184 3 := by
  intro v w u
  refine ⟨by ext i; fin_cases i <;> decide, ?_⟩
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact False.elim (hxy rfl) | decide

/-- Concrete $7$-dimensional fortuitous-divisibility witness at $N = 361 = 19^2$
(`main.tex` lines 783–796), where $\frac{1}{19}(\vec{v} \times \vec{w}) \in \mathbb{Z}^7$. -/
theorem threeHundredSixtyOne_seven_witness :
    let v : Fin 7 → ℤ := ![1, 1, 8, 17, 1, 1, 2]
    let w : Fin 7 → ℤ := ![3, -1, -3, -1, -1, 4, 18]
    let u : Fin 7 → ℤ := ![9, 3, 3, -1, -16, 1, -2]
    (19 : ℤ) • u = octCross v w ∧
      ({v, w, u} : Finset (Fin 7 → ℤ)) ∈ orthogonalIntSet 7 361 3 := by
  intro v w u
  refine ⟨by ext i; fin_cases i <;> decide, ?_⟩
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact False.elim (hxy rfl) | decide

/-- Eight-dimensional proposition (`main.tex` lines 812–819): given $K_1, K_2, K_3 \in
\mathbb{Z}^+$, if $\mathcal{S} = \{\vec{v}_1, \vec{v}_2, \vec{v}_3\} \in \mathcal{O}_8(N, 3)$ with
$N = K_1 K_2 K_3$ and $K_j \mid \vec{v}_j$ ($1 \le j \le 3$), then $\mathcal{S}$ extends to a set in
$\mathcal{O}_8(N, 4)$. -/
theorem exists_four_of_mem_orthogonalIntSet_eight_three {K₁ K₂ K₃ N : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) {v₁ v₂ v₃ : Fin 8 → ℤ}
    (hS : ({v₁, v₂, v₃} : Finset (Fin 8 → ℤ)) ∈ orthogonalIntSet 8 N 3)
    (hN : N = K₁ * K₂ * K₃)
    (hdvd₁ : ∀ i : Fin 8, (K₁ : ℤ) ∣ v₁ i)
    (hdvd₂ : ∀ i : Fin 8, (K₂ : ℤ) ∣ v₂ i)
    (hdvd₃ : ∀ i : Fin 8, (K₃ : ℤ) ∣ v₃ i) :
    ∃ S' ∈ orthogonalIntSet 8 N 4, ({v₁, v₂, v₃} : Finset (Fin 8 → ℤ)) ⊆ S' := by
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos (Nat.mul_pos hK₁ hK₂) hK₃
  have hNne : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hNpos.ne'
  have hK₁ne : (K₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK₁.ne'
  have hK₂ne : (K₂ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK₂.ne'
  have hK₃ne : (K₃ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK₃.ne'
  let v₁₀ : Fin 8 → ℤ := fun i ↦ (hdvd₁ i).choose
  let v₂₀ : Fin 8 → ℤ := fun i ↦ (hdvd₂ i).choose
  let v₃₀ : Fin 8 → ℤ := fun i ↦ (hdvd₃ i).choose
  have hv₁₀ : v₁ = (K₁ : ℤ) • v₁₀ := funext fun i ↦ (hdvd₁ i).choose_spec
  have hv₂₀ : v₂ = (K₂ : ℤ) • v₂₀ := funext fun i ↦ (hdvd₂ i).choose_spec
  have hv₃₀ : v₃ = (K₃ : ℤ) • v₃₀ := funext fun i ↦ (hdvd₃ i).choose_spec
  have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
  have hv₁_mem : v₁ ∈ ({v₁, v₂, v₃} : Finset (Fin 8 → ℤ)) := by simp
  have hv₂_mem : v₂ ∈ ({v₁, v₂, v₃} : Finset (Fin 8 → ℤ)) := by simp
  have hv₃_mem : v₃ ∈ ({v₁, v₂, v₃} : Finset (Fin 8 → ℤ)) := by simp
  have hne₁₂ : v₁ ≠ v₂ := by
    intro h; have hcard := hSdot.1; rw [h, Finset.insert_idem] at hcard
    have := Finset.card_le_two (a := v₂) (b := v₃); omega
  have hne₂₃ : v₂ ≠ v₃ := by
    intro h; have hcard := hSdot.1; rw [h] at hcard
    rw [show ({v₁, v₃, v₃} : Finset (Fin 8 → ℤ)) = {v₁, v₃} by simp] at hcard
    have := Finset.card_le_two (a := v₁) (b := v₃); omega
  have hne₃₁ : v₃ ≠ v₁ := by
    intro h; have hcard := hSdot.1; rw [h] at hcard
    rw [show ({v₁, v₂, v₁} : Finset (Fin 8 → ℤ)) = {v₁, v₂} by ext x; simp; tauto] at hcard
    have := Finset.card_le_two (a := v₁) (b := v₂); omega
  have h12 : v₁₀ ⬝ᵥ v₂₀ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hK₁ne hK₂ne)
    have hz := zsmul_dotProduct_zsmul (K₁ : ℤ) (K₂ : ℤ) v₁₀ v₂₀
    rw [← hv₁₀, ← hv₂₀, hSdot.2.2 hv₁_mem hv₂_mem hne₁₂] at hz
    exact hz.symm
  have h23 : v₂₀ ⬝ᵥ v₃₀ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hK₂ne hK₃ne)
    have hz := zsmul_dotProduct_zsmul (K₂ : ℤ) (K₃ : ℤ) v₂₀ v₃₀
    rw [← hv₂₀, ← hv₃₀, hSdot.2.2 hv₂_mem hv₃_mem hne₂₃] at hz
    exact hz.symm
  have h31 : v₃₀ ⬝ᵥ v₁₀ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hK₃ne hK₁ne)
    have hz := zsmul_dotProduct_zsmul (K₃ : ℤ) (K₁ : ℤ) v₃₀ v₁₀
    rw [← hv₃₀, ← hv₁₀, hSdot.2.2 hv₃_mem hv₁_mem hne₃₁] at hz
    exact hz.symm
  have h1sq : (K₁ : ℤ) ^ 2 * (v₁₀ ⬝ᵥ v₁₀) = (N : ℤ) := by
    have hz := zsmul_dotProduct_zsmul (K₁ : ℤ) (K₁ : ℤ) v₁₀ v₁₀
    rw [← hv₁₀, hSdot.2.1 v₁ hv₁_mem, ← sq] at hz; exact hz.symm
  have h2sq : (K₂ : ℤ) ^ 2 * (v₂₀ ⬝ᵥ v₂₀) = (N : ℤ) := by
    have hz := zsmul_dotProduct_zsmul (K₂ : ℤ) (K₂ : ℤ) v₂₀ v₂₀
    rw [← hv₂₀, hSdot.2.1 v₂ hv₂_mem, ← sq] at hz; exact hz.symm
  have h3sq : (K₃ : ℤ) ^ 2 * (v₃₀ ⬝ᵥ v₃₀) = (N : ℤ) := by
    have hz := zsmul_dotProduct_zsmul (K₃ : ℤ) (K₃ : ℤ) v₃₀ v₃₀
    rw [← hv₃₀, hSdot.2.1 v₃ hv₃_mem, ← sq] at hz; exact hz.symm
  let w : Fin 8 → ℤ := octTernaryCross v₁₀ v₂₀ v₃₀
  have hw_sq : w ⬝ᵥ w = (N : ℤ) := by
    have hprod := octTernaryCross_norm_sq_of_orthogonal h12 h23 h31
    have hNsq : (K₁ : ℤ) ^ 2 * (K₂ : ℤ) ^ 2 * (K₃ : ℤ) ^ 2 = (N : ℤ) ^ 2 := by
      have hNz : (N : ℤ) = (K₁ : ℤ) * (K₂ : ℤ) * (K₃ : ℤ) := by exact_mod_cast hN
      rw [hNz]; ring
    refine mul_left_cancel₀ (pow_ne_zero 2 hNne) ?_
    calc
      (N : ℤ) ^ 2 * (w ⬝ᵥ w) =
          ((K₁ : ℤ) ^ 2 * (K₂ : ℤ) ^ 2 * (K₃ : ℤ) ^ 2) *
            ((v₁₀ ⬝ᵥ v₁₀) * (v₂₀ ⬝ᵥ v₂₀) * (v₃₀ ⬝ᵥ v₃₀)) := by rw [← hNsq, hprod]
      _ = ((K₁ : ℤ) ^ 2 * (v₁₀ ⬝ᵥ v₁₀)) * ((K₂ : ℤ) ^ 2 * (v₂₀ ⬝ᵥ v₂₀)) *
            ((K₃ : ℤ) ^ 2 * (v₃₀ ⬝ᵥ v₃₀)) := by ring
      _ = (N : ℤ) ^ 2 * (N : ℤ) := by rw [h1sq, h2sq, h3sq]; ring
  have horth : ∀ x ∈ ({v₁, v₂, v₃} : Finset (Fin 8 → ℤ)), w ⬝ᵥ x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hv₁₀, dotProduct_smul, smul_eq_mul, octTernaryCross_dotProduct_left, mul_zero]
    · rw [hv₂₀, dotProduct_smul, smul_eq_mul, octTernaryCross_dotProduct_middle, mul_zero]
    · rw [hv₃₀, dotProduct_smul, smul_eq_mul, octTernaryCross_dotProduct_right, mul_zero]
  exact ⟨insert w {v₁, v₂, v₃}, insert_mem_orthogonalIntSet hNpos hS hw_sq horth,
    Finset.subset_insert w {v₁, v₂, v₃}⟩

/-- Concrete $8$-dimensional ternary cross product witness for $K_1 = 12$, $K_2 = 15$, $K_3 = 20$,
$N = 3600$ (`main.tex` lines 827–837). -/
theorem threeThousandSixHundred_eight_witness :
    let v₁ : Fin 8 → ℤ := ![12, -24, -12, 12, -24, 24, -36, 12]
    let v₂ : Fin 8 → ℤ := ![30, 15, -15, -15, -15, -30, 0, 30]
    let v₃ : Fin 8 → ℤ := ![40, 20, 20, 20, 20, 20, 0, 0]
    let w : Fin 8 → ℤ := ![2, 0, -33, -27, 26, 30, 9, 11]
    w = octTernaryCross ![1, -2, -1, 1, -2, 2, -3, 1] ![2, 1, -1, -1, -1, -2, 0, 2]
        ![2, 1, 1, 1, 1, 1, 0, 0] ∧
      ({w, v₁, v₂, v₃} : Finset (Fin 8 → ℤ)) ∈ orthogonalIntSet 8 3600 4 := by
  intro v₁ v₂ v₃ w
  refine ⟨by ext i; fin_cases i <;> decide, ?_⟩
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hxy rfl) | decide

end DivisibleExtensions

end Papers.arxiv_2203_10635

end
