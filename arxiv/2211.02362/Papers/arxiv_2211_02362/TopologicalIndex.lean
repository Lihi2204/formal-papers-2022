module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2211_02362.CornerZeroModes
public import Papers.arxiv_2211_02362.SpinorEigenstates

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Chiral Polarizations and Cube-Corner Topological Index

Formalizes Section 5 of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological
matter and fractional chiral states* (`arXiv:2211.02362v1`):

1. **Right- and left-handed chiral polarization tables** (Section 5.1, `eqs. (ab), (327), (328),
   (1337), (330)`): the four right-handed spinors `Ω_{q,R}` (`q_{Γ₇} = +1`, occupying mass-cube
   corners `A1, A3, A5, A7`), the four left-handed spinors `Ω_{q,L}` (`q_{Γ₇} = -1`, occupying
   corners `A2, A4, A6, A8`), their exact fractional chiral charges `(θₓ, θ_y, θ_z)`, the
   corresponding `L²`-normalized evanescent corner zero modes, and the orthonormal basis of
   `SpinorVec` (`ℂ⁸`) formed by the eight `chargeEigenSpinor q` states.
2. **Cube-corner topological index** (Section 5.2, `eqs. (1402), (r), (1433), (1452)`): the
   eight-corner alternating sign sum `cubeCornerIndex`, its factorization into
   `∏_{i} ½ (sgn(mᵢ⁺) - sgn(mᵢ⁻))`, its evaluation `sgn(g₀ g₁ g₂)` on symmetric mass cubes,
   and the `+1/8` table for all eight corners `A1..A8` when `g₀, g₁, g₂ > 0`.
3. **Full 8-Dirac-point lattice topological index** (`eqs. (1404)-(1408), (1468)-(1471)`):
   summation over all eight Brillouin-zone Dirac points `n ∈ {0, 1}³`, showing that the total
   lattice topological index equals `8` (`64 × 1/8`) in the non-trivial higher-order topological
   phase `∀ i, |Δᵢ| < 1` and vanishes (`0`) whenever `∃ i, 1 < |Δᵢ|` (in particular in the
   trivial phase `∀ i, 1 < |Δᵢ|`).

## Main declarations

- `rightHandedChargeVec`, `leftHandedChargeVec`, `rightHandedTheta`, `leftHandedTheta`:
  Pauli charge triples `(q_{ϱ₃}, q_{τ₃}, q_{σ₃})` and fractional chiral charges `(θₓ, θ_y, θ_z)`.
- `omegaR`, `omegaL`, `rightHandedCornerIdx`, `leftHandedCornerIdx`: the four right-handed
  (`Ω_{q,R}`) and four left-handed (`Ω_{q,L}`) polarization spinors (`eqs. (327), (1337)`) and
  their matching corners (`eqs. (328), (330)`).
- `dotProduct_star_chargeEigenSpinor_eq_ite`, `linearIndependent_chargeEigenSpinor`,
  `chargeEigenSpinor_span_top`, `chargeEigenSpinorBasis`: orthonormality and basis spanning
  property of `{chargeEigenSpinor q | q : Fin 3 → Bool}` in `SpinorVec`.
- `cubeCornerIndex`, `cubeCornerIndex_eq_prod`, `diracPointIndex`,
  `diracPointIndex_eq_sign_prod`, `cornerContribution_table`: cube-corner index formulas.
- `diracEffectiveMass`, `linearizedDiracMass`, `sshLinearizedMass`, `latticeTopologicalIndex`,
  `calliasOrientedLatticeIndex`, `latticeTopologicalIndex_eq_sum_sum_cubeCornerTerm`,
  `latticeTopologicalIndex_eq_eight_of_abs_lt_one`, `latticeTopologicalIndex_eq_zero_of_one_lt_abs`:
  8-Dirac-point lattice topological index, together with the general-hopping and
  general-lattice-spacing extensions `diracEffectiveMassWithHopping`,
  `latticeTopologicalIndexWithHopping`, `calliasOrientedLatticeIndexWithSpacing`,
  `latticeTopologicalIndexWithHopping_eq_eight_of_abs_lt`, and
  `latticeTopologicalIndexWithHopping_eq_zero_of_lt_abs`.

## Source correspondence

- `1Manuscript.tex`: Section 3.2.2 `L811-814`, Section 4.1
  `L841`, and Section 5 (`L1198-1471`), `eqs. (ab), (327), (328), (1337), (330), (1402), (r),
  (1433), (1452)`.

## Formalization notes

None in the declarations of this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex
open scoped BigOperators

section ChiralPolarizationTables

/-- Pauli charge triples `(q_{ϱ₃}, q_{τ₃}, q_{σ₃})` for the four right-handed configurations in
`eq. (327)`, ordered by `k = 0, 1, 2, 3` corresponding to corners `A3, A5, A1, A7`. -/
def rightHandedChargeVec : Fin 4 → Fin 3 → Bool
  | 0 => ![false, true, true]
  | 1 => ![true, false, true]
  | 2 => ![false, true, false]
  | 3 => ![true, false, false]

/-- Pauli charge triples `(q_{ϱ₃}, q_{τ₃}, q_{σ₃})` for the four left-handed configurations in
`eq. (1337)`, ordered by `k = 0, 1, 2, 3` corresponding to corners `A8, A4, A6, A2`. -/
def leftHandedChargeVec : Fin 4 → Fin 3 → Bool
  | 0 => ![true, true, true]
  | 1 => ![false, false, true]
  | 2 => ![true, true, false]
  | 3 => ![false, false, false]

/-- Fractional chiral charge triple `(θₓ, θ_y, θ_z)` for the four right-handed states
(`eqs. (327), (328)`). -/
def rightHandedTheta : Fin 4 → Fin 3 → ℝ
  | 0 => ![-1, 1, -1]
  | 1 => ![-1, -1, 1]
  | 2 => ![1, -1, -1]
  | 3 => ![1, 1, 1]

/-- Evaluation of `rightHandedTheta` at `k = 0` (`A3`). -/
theorem rightHandedTheta_zero : rightHandedTheta 0 = ![-1, 1, -1] := by rfl
/-- Evaluation of `rightHandedTheta` at `k = 1` (`A5`). -/
theorem rightHandedTheta_one : rightHandedTheta 1 = ![-1, -1, 1] := by rfl
/-- Evaluation of `rightHandedTheta` at `k = 2` (`A1`). -/
theorem rightHandedTheta_two : rightHandedTheta 2 = ![1, -1, -1] := by rfl
/-- Evaluation of `rightHandedTheta` at `k = 3` (`A7`). -/
theorem rightHandedTheta_three : rightHandedTheta 3 = ![1, 1, 1] := by rfl

/-- Fractional chiral charge triple `(θₓ, θ_y, θ_z)` for the four left-handed states
(`eqs. (1337), (330)`). -/
def leftHandedTheta : Fin 4 → Fin 3 → ℝ
  | 0 => ![-1, 1, 1]
  | 1 => ![-1, -1, -1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, 1, -1]

/-- Evaluation of `leftHandedTheta` at `k = 0` (`A8`). -/
theorem leftHandedTheta_zero : leftHandedTheta 0 = ![-1, 1, 1] := by rfl
/-- Evaluation of `leftHandedTheta` at `k = 1` (`A4`). -/
theorem leftHandedTheta_one : leftHandedTheta 1 = ![-1, -1, -1] := by rfl
/-- Evaluation of `leftHandedTheta` at `k = 2` (`A6`). -/
theorem leftHandedTheta_two : leftHandedTheta 2 = ![1, -1, 1] := by rfl
/-- Evaluation of `leftHandedTheta` at `k = 3` (`A2`). -/
theorem leftHandedTheta_three : leftHandedTheta 3 = ![1, 1, -1] := by rfl

/-- The four right-handed polarization spinors `Ω_{q,R}` (`eq. (327)`). -/
def omegaR (k : Fin 4) : SpinorVec :=
  chargeEigenSpinor (rightHandedChargeVec k)

/-- The four left-handed polarization spinors `Ω_{q,L}` (`eq. (1337)`). -/
def omegaL (k : Fin 4) : SpinorVec :=
  chargeEigenSpinor (leftHandedChargeVec k)

/-- Every right-handed polarization spinor `Ω_{q,R}` has `Γ₇` eigenvalue `+1` (`eq. (327)`). -/
theorem gamma7_mulVec_omegaR (k : Fin 4) : gamma7 *ᵥ omegaR k = omegaR k := by
  unfold omegaR
  rw [gamma7_mulVec_chargeEigenSpinor]
  fin_cases k <;> simp [rightHandedChargeVec]

/-- Every left-handed polarization spinor `Ω_{q,L}` has `Γ₇` eigenvalue `-1` (`eq. (1337)`). -/
theorem gamma7_mulVec_omegaL (k : Fin 4) : gamma7 *ᵥ omegaL k = -omegaL k := by
  unfold omegaL
  rw [gamma7_mulVec_chargeEigenSpinor]
  fin_cases k <;> simp [leftHandedChargeVec]

/-- Fractional chiral eigenvalues `(θₓ, θ_y, θ_z)` of `Cₓ, C_y, C_z` on the four right-handed
spinors `Ω_{q,R}`, matching every row of table `(327)`. -/
theorem chiralOp_mulVec_omegaR (k : Fin 4) (i : Fin 3) :
    chiralOp i *ᵥ omegaR k = (rightHandedTheta k i : ℂ) • omegaR k := by
  unfold omegaR
  rw [chiralOp_mulVec_chargeEigenSpinor]
  fin_cases k <;> fin_cases i <;>
    simp [rightHandedChargeVec, rightHandedTheta]

/-- Fractional chiral eigenvalues `(θₓ, θ_y, θ_z)` of `Cₓ, C_y, C_z` on the four left-handed
spinors `Ω_{q,L}`, matching every row of table `(1337)`. -/
theorem chiralOp_mulVec_omegaL (k : Fin 4) (i : Fin 3) :
    chiralOp i *ᵥ omegaL k = (leftHandedTheta k i : ℂ) • omegaL k := by
  unfold omegaL
  rw [chiralOp_mulVec_chargeEigenSpinor]
  fin_cases k <;> fin_cases i <;>
    simp [leftHandedChargeVec, leftHandedTheta]

/-- Unit normalization `tr(Ω_{q,R}† Ω_{q,R}) = 1` of each right-handed polarization spinor. -/
@[simp]
theorem dotProduct_star_omegaR (k : Fin 4) : star (omegaR k) ⬝ᵥ omegaR k = 1 :=
  dotProduct_star_chargeEigenSpinor _

/-- Unit normalization `tr(Ω_{q,L}† Ω_{q,L}) = 1` of each left-handed polarization spinor. -/
@[simp]
theorem dotProduct_star_omegaL (k : Fin 4) : star (omegaL k) ⬝ᵥ omegaL k = 1 :=
  dotProduct_star_chargeEigenSpinor _

private lemma star_vec_mulVec_hermitian {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (u v : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, mulVec, Finset.mul_sum, Finset.sum_mul, star_sum,
    star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (A j i) = A i j := by
    have := congrFun (congrFun hA.eq i) j
    simpa [conjTranspose_apply] using this
  rw [← hij, star_star]
  ring

private lemma dotProduct_star_ePlus_eMinus : star ePlus ⬝ᵥ eMinus = 0 := by
  have h1 : star ePlus ⬝ᵥ (pauliMat 3 *ᵥ eMinus) = -(star ePlus ⬝ᵥ eMinus) := by
    rw [pauliMat_three_mulVec_eMinus, dotProduct_neg]
  have h2 : star ePlus ⬝ᵥ (pauliMat 3 *ᵥ eMinus) = star ePlus ⬝ᵥ eMinus := by
    rw [star_vec_mulVec_hermitian _ (isHermitian_pauliMat 3), pauliMat_three_mulVec_ePlus]
  have h3 : star ePlus ⬝ᵥ eMinus = -(star ePlus ⬝ᵥ eMinus) := h2.symm.trans h1
  have h4 : (2 : ℂ) * (star ePlus ⬝ᵥ eMinus) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

private lemma dotProduct_star_eMinus_ePlus : star eMinus ⬝ᵥ ePlus = 0 := by
  have h1 : star eMinus ⬝ᵥ (pauliMat 3 *ᵥ ePlus) = star eMinus ⬝ᵥ ePlus := by
    rw [pauliMat_three_mulVec_ePlus]
  have h2 : star eMinus ⬝ᵥ (pauliMat 3 *ᵥ ePlus) = -(star eMinus ⬝ᵥ ePlus) := by
    rw [star_vec_mulVec_hermitian _ (isHermitian_pauliMat 3), pauliMat_three_mulVec_eMinus,
      star_neg, neg_dotProduct]
  have h3 : star eMinus ⬝ᵥ ePlus = -(star eMinus ⬝ᵥ ePlus) := h1.symm.trans h2
  have h4 : (2 : ℂ) * (star eMinus ⬝ᵥ ePlus) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- Orthonormality `Ω_{q₁}† Ω_{q₂} = δ_{q₁, q₂}` of the eight `chargeEigenSpinor` states. -/
theorem dotProduct_star_chargeEigenSpinor_eq_ite (q₁ q₂ : Fin 3 → Bool) :
    star (chargeEigenSpinor q₁) ⬝ᵥ chargeEigenSpinor q₂ = if q₁ = q₂ then 1 else 0 := by
  by_cases h : q₁ = q₂
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    have hne : ∃ i : Fin 3, q₁ i ≠ q₂ i := Function.ne_iff.mp h
    rcases hne with ⟨i, hi⟩
    rw [chargeEigenSpinor_def q₁, chargeEigenSpinor_def q₂, dotProduct_star_tensorSpinor]
    fin_cases i
    · cases h1 : q₁ 0 <;> cases h2 : q₂ 0
      · exact absurd (h1.trans h2.symm) hi
      · simp only [Bool.false_eq_true, ↓reduceIte, dotProduct_star_eMinus_ePlus, zero_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, dotProduct_star_ePlus_eMinus, zero_mul]
      · exact absurd (h1.trans h2.symm) hi
    · cases h1 : q₁ 1 <;> cases h2 : q₂ 1
      · exact absurd (h1.trans h2.symm) hi
      · simp only [Bool.false_eq_true, ↓reduceIte, dotProduct_star_eMinus_ePlus, mul_zero, zero_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, dotProduct_star_ePlus_eMinus, mul_zero, zero_mul]
      · exact absurd (h1.trans h2.symm) hi
    · cases h1 : q₁ 2 <;> cases h2 : q₂ 2
      · exact absurd (h1.trans h2.symm) hi
      · simp only [Bool.false_eq_true, ↓reduceIte, dotProduct_star_eMinus_ePlus, mul_zero]
      · simp only [Bool.false_eq_true, ↓reduceIte, dotProduct_star_ePlus_eMinus, mul_zero]
      · exact absurd (h1.trans h2.symm) hi

/-- Orthogonality of distinct right-handed polarization spinors `Ω_{q,R}`. -/
theorem dotProduct_star_omegaR_eq_ite (k₁ k₂ : Fin 4) :
    star (omegaR k₁) ⬝ᵥ omegaR k₂ = if k₁ = k₂ then 1 else 0 := by
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hk]
    unfold omegaR
    rw [dotProduct_star_chargeEigenSpinor_eq_ite, ite_eq_right_iff]
    intro h
    fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact absurd rfl hk | exact absurd h (by decide)

/-- Orthogonality of distinct left-handed polarization spinors `Ω_{q,L}`. -/
theorem dotProduct_star_omegaL_eq_ite (k₁ k₂ : Fin 4) :
    star (omegaL k₁) ⬝ᵥ omegaL k₂ = if k₁ = k₂ then 1 else 0 := by
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hk]
    unfold omegaL
    rw [dotProduct_star_chargeEigenSpinor_eq_ite, ite_eq_right_iff]
    intro h
    fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact absurd rfl hk | exact absurd h (by decide)

/-- Every right-handed polarization spinor is orthogonal to every left-handed one. -/
@[simp]
theorem dotProduct_star_omegaR_omegaL (k₁ k₂ : Fin 4) :
    star (omegaR k₁) ⬝ᵥ omegaL k₂ = 0 := by
  unfold omegaR omegaL
  rw [dotProduct_star_chargeEigenSpinor_eq_ite, ite_eq_right_iff]
  intro h
  fin_cases k₁ <;> fin_cases k₂ <;> exact absurd h (by decide)

private lemma dotProduct_star_sum_smul (u : SpinorVec) {ι : Type*} (s : Finset ι)
    (g : ι → ℂ) (v : ι → SpinorVec) :
    star u ⬝ᵥ (∑ i ∈ s, g i • v i) = ∑ i ∈ s, g i * (star u ⬝ᵥ v i) := by
  simp only [dotProduct, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- The eight `chargeEigenSpinor q` states are linearly independent over `ℂ`. -/
theorem linearIndependent_chargeEigenSpinor :
    LinearIndependent ℂ chargeEigenSpinor := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q₀
  have h0 : star (chargeEigenSpinor q₀) ⬝ᵥ (∑ q, g q • chargeEigenSpinor q) = 0 := by
    rw [hg, dotProduct_zero]
  rw [dotProduct_star_sum_smul] at h0
  simp only [dotProduct_star_chargeEigenSpinor_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- The eight `chargeEigenSpinor q` states span the entire `8`-dimensional spinor space `ℂ⁸`. -/
theorem chargeEigenSpinor_span_top :
    Submodule.span ℂ (Set.range chargeEigenSpinor) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card linearIndependent_chargeEigenSpinor, Module.finrank_pi]
  decide

/-- Explicit basis of `SpinorVec` (`ℂ⁸`) formed by the eight `chargeEigenSpinor` states. -/
noncomputable def chargeEigenSpinorBasis : Module.Basis (Fin 3 → Bool) ℂ SpinorVec :=
  Module.Basis.mk linearIndependent_chargeEigenSpinor chargeEigenSpinor_span_top.ge

/-- `rightHandedChargeVec` is injective (four distinct right-handed configurations). -/
theorem rightHandedChargeVec_injective : Function.Injective rightHandedChargeVec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- `leftHandedChargeVec` is injective (four distinct left-handed configurations). -/
theorem leftHandedChargeVec_injective : Function.Injective leftHandedChargeVec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- The right-handed and left-handed Pauli charge sets are disjoint. -/
theorem disjoint_range_rightHanded_leftHanded :
    Disjoint (Set.range rightHandedChargeVec) (Set.range leftHandedChargeVec) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  fin_cases i <;> fin_cases j <;> exact absurd hj (by decide)

/-- Every Pauli charge triple `q : Fin 3 → Bool` belongs either to the four right-handed
configurations (`A1, A3, A5, A7`) or to the four left-handed configurations (`A2, A4, A6, A8`). -/
theorem union_range_rightHanded_leftHanded :
    Set.range rightHandedChargeVec ∪ Set.range leftHandedChargeVec = Set.univ := by
  ext q
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  have hq : q = ![q 0, q 1, q 2] := by
    ext i; fin_cases i <;> rfl
  cases h0 : q 0 <;> cases h1 : q 1 <;> cases h2 : q 2
  · right; refine ⟨3, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · right; refine ⟨1, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · left; refine ⟨2, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · left; refine ⟨0, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · left; refine ⟨3, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · left; refine ⟨1, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · right; refine ⟨2, ?_⟩; rw [hq, h0, h1, h2]; rfl
  · right; refine ⟨0, ?_⟩; rw [hq, h0, h1, h2]; rfl

/-- Mass-cube corner index (`A3, A5, A1, A7`) occupied by each right-handed polarization
`omegaR k` (`eq. (328)`). -/
def rightHandedCornerIdx : Fin 4 → Fin 8
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 6

/-- Mass-cube corner index (`A8, A4, A6, A2`) occupied by each left-handed polarization
`omegaL k` (`eq. (330)`). -/
def leftHandedCornerIdx : Fin 4 → Fin 8
  | 0 => 7
  | 1 => 3
  | 2 => 5
  | 3 => 1

/-- Exact match between `rightHandedTheta k` and `cornerSignVec (rightHandedCornerIdx k)`
(`eq. (328)`). -/
theorem rightHandedTheta_eq_cornerSignVec (k : Fin 4) :
    rightHandedTheta k = cornerSignVec (rightHandedCornerIdx k) := by
  fin_cases k
  · exact rightHandedTheta_zero.trans cornerSignVec_two.symm
  · exact rightHandedTheta_one.trans cornerSignVec_four.symm
  · exact rightHandedTheta_two.trans cornerSignVec_zero.symm
  · exact rightHandedTheta_three.trans cornerSignVec_six.symm

/-- Exact match between `leftHandedTheta k` and `cornerSignVec (leftHandedCornerIdx k)`
(`eq. (330)`). -/
theorem leftHandedTheta_eq_cornerSignVec (k : Fin 4) :
    leftHandedTheta k = cornerSignVec (leftHandedCornerIdx k) := by
  fin_cases k
  · exact leftHandedTheta_zero.trans cornerSignVec_seven.symm
  · exact leftHandedTheta_one.trans cornerSignVec_three.symm
  · exact leftHandedTheta_two.trans cornerSignVec_five.symm
  · exact leftHandedTheta_three.trans cornerSignVec_one.symm

private lemma sign_massCorner_of_pos {g : Fin 3 → ℝ} (hg : ∀ i : Fin 3, 0 < g i) (A : Fin 8)
    (i : Fin 3) : Real.sign (massCorner A g i) = cornerSignVec A i := by
  rw [massCorner_apply]
  have hsq : cornerSignVec A i = 1 ∨ cornerSignVec A i = -1 := by
    fin_cases A <;> fin_cases i <;>
      simp [cornerSignVec_zero, cornerSignVec_one, cornerSignVec_two, cornerSignVec_three,
        cornerSignVec_four, cornerSignVec_five, cornerSignVec_six, cornerSignVec_seven]
  rcases hsq with h | h <;> rw [h]
  · rw [one_mul, Real.sign_of_pos (hg i)]
  · rw [neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr (hg i))]

/-- When `∀ i, 0 < g i`, the four normalized right-handed states `Ψ_{q,R}` at corners
`A3, A5, A1, A7` are exact zero modes of `realSpaceDiracOp g`, satisfy `Γ₇ Ψ = +Ψ`, and have
unit `L²` norm on their matching corner octants (`eqs. (rl), (328)`). -/
theorem normalizedCornerState_omegaR_properties {g : Fin 3 → ℝ} (hg : ∀ i : Fin 3, 0 < g i)
    (k : Fin 4) (r₀ : Fin 3 → ℝ) :
    let m : Fin 3 → ℝ := massCorner (rightHandedCornerIdx k) g
    let ψ : (Fin 3 → ℝ) → SpinorVec := normalizedCornerState m r₀ (omegaR k)
    (∀ r : Fin 3 → ℝ, realSpaceDiracOp g ψ r = 0) ∧
    (∀ r : Fin 3 → ℝ, gamma7 *ᵥ ψ r = ψ r) ∧
    (∫ r in spatialOctant (cornerSignVec (rightHandedCornerIdx k)) r₀,
      ‖(WithLp.toLp 2 (ψ r) : SpinorSpace)‖ ^ 2) = 1 := by
  intro m ψ
  have hm_eq : m = fun i ↦ rightHandedTheta k i * g i := by
    ext i; simp [m, massCorner_apply, rightHandedTheta_eq_cornerSignVec]
  have hm_ne : ∀ i : Fin 3, m i ≠ 0 := by
    intro i
    dsimp only [m]
    rw [massCorner_apply]
    refine mul_ne_zero ?_ (hg i).ne'
    have hsq : cornerSignVec (rightHandedCornerIdx k) i = 1 ∨
        cornerSignVec (rightHandedCornerIdx k) i = -1 := by
      fin_cases k <;> fin_cases i <;>
        simp [rightHandedCornerIdx, cornerSignVec_zero, cornerSignVec_two, cornerSignVec_four,
          cornerSignVec_six]
    rcases hsq with h | h <;> simp [h]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · exact realSpaceDiracOp_normalizedCornerState_eq_zero g (rightHandedTheta k) r₀ (omegaR k)
      hm_eq (chiralOp_mulVec_omegaR k) r
  · have hgm : gamma7 *ᵥ omegaR k = (1 : ℂ) • omegaR k := by
      rw [one_smul, gamma7_mulVec_omegaR]
    simpa only [one_smul] using gamma7_mulVec_normalizedCornerState m r₀ hgm r
  · have hsign : (fun i : Fin 3 ↦ Real.sign (m i)) = cornerSignVec (rightHandedCornerIdx k) := by
      ext i; exact sign_massCorner_of_pos hg _ i
    rw [← hsign]
    exact integral_normalizedCornerState_norm_sq
      (mul_ne_zero (mul_ne_zero (hm_ne 0) (hm_ne 1)) (hm_ne 2)) (dotProduct_star_omegaR k)

/-- When `∀ i, 0 < g i`, the four normalized left-handed states `Ψ_{q,L}` at corners
`A8, A4, A6, A2` are exact zero modes of `realSpaceDiracOp g`, satisfy `Γ₇ Ψ = -Ψ`, and have
unit `L²` norm on their matching corner octants (`eqs. (rl), (330)`). -/
theorem normalizedCornerState_omegaL_properties {g : Fin 3 → ℝ} (hg : ∀ i : Fin 3, 0 < g i)
    (k : Fin 4) (r₀ : Fin 3 → ℝ) :
    let m : Fin 3 → ℝ := massCorner (leftHandedCornerIdx k) g
    let ψ : (Fin 3 → ℝ) → SpinorVec := normalizedCornerState m r₀ (omegaL k)
    (∀ r : Fin 3 → ℝ, realSpaceDiracOp g ψ r = 0) ∧
    (∀ r : Fin 3 → ℝ, gamma7 *ᵥ ψ r = -ψ r) ∧
    (∫ r in spatialOctant (cornerSignVec (leftHandedCornerIdx k)) r₀,
      ‖(WithLp.toLp 2 (ψ r) : SpinorSpace)‖ ^ 2) = 1 := by
  intro m ψ
  have hm_eq : m = fun i ↦ leftHandedTheta k i * g i := by
    ext i; simp [m, massCorner_apply, leftHandedTheta_eq_cornerSignVec]
  have hm_ne : ∀ i : Fin 3, m i ≠ 0 := by
    intro i
    dsimp only [m]
    rw [massCorner_apply]
    refine mul_ne_zero ?_ (hg i).ne'
    have hsq : cornerSignVec (leftHandedCornerIdx k) i = 1 ∨
        cornerSignVec (leftHandedCornerIdx k) i = -1 := by
      fin_cases k <;> fin_cases i <;>
        simp [leftHandedCornerIdx, cornerSignVec_one, cornerSignVec_three, cornerSignVec_five,
          cornerSignVec_seven]
    rcases hsq with h | h <;> simp [h]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · exact realSpaceDiracOp_normalizedCornerState_eq_zero g (leftHandedTheta k) r₀ (omegaL k)
      hm_eq (chiralOp_mulVec_omegaL k) r
  · have hgm : gamma7 *ᵥ omegaL k = (-1 : ℂ) • omegaL k := by
      rw [neg_one_smul, gamma7_mulVec_omegaL]
    simpa only [neg_one_smul] using gamma7_mulVec_normalizedCornerState m r₀ hgm r
  · have hsign : (fun i : Fin 3 ↦ Real.sign (m i)) = cornerSignVec (leftHandedCornerIdx k) := by
      ext i; exact sign_massCorner_of_pos hg _ i
    rw [← hsign]
    exact integral_normalizedCornerState_norm_sq
      (mul_ne_zero (mul_ne_zero (hm_ne 0) (hm_ne 1)) (hm_ne 2)) (dotProduct_star_omegaL k)

end ChiralPolarizationTables

section CubeCornerTopologicalIndex

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
      rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos hab]; norm_num
    · simp
    · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
      rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg hab]; norm_num
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
      rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg hab]; norm_num
    · simp
    · have hab : 0 < a * b := mul_pos ha hb
      rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos hab]; norm_num

/-- Cube-corner topological index formula (`eq. (r)`): alternating sum of `sgn(mₓ m_y m_z) / 8`
over the eight corners `(a_±, b_±, c_±)` of the mass cube `ℰ_M`. -/
noncomputable def cubeCornerIndex (aPos aNeg bPos bNeg cPos cNeg : ℝ) : ℝ :=
  (1 / 8) *
    (Real.sign (aPos * bPos * cPos) + Real.sign (aNeg * bNeg * cPos) +
     Real.sign (aPos * bNeg * cNeg) + Real.sign (aNeg * bPos * cNeg) -
     Real.sign (aPos * bNeg * cPos) - Real.sign (aNeg * bPos * cPos) -
     Real.sign (aPos * bPos * cNeg) - Real.sign (aNeg * bNeg * cNeg))

/-- Individual signed contribution `(±1/8) sgn(mₓ m_y m_z)` of corner `A_{k+1}` (`k : Fin 8`)
in `cubeCornerIndex` (`eqs. (r), (1433), (1452)`):
- `0 ↦ A1 (+,-,-)`, `1 ↦ A2 (+,+,-)`, `2 ↦ A3 (-,+,-)`, `3 ↦ A4 (-,-,-)`,
- `4 ↦ A5 (-,-,+)`, `5 ↦ A6 (+,-,+)`, `6 ↦ A7 (+,+,+)`, `7 ↦ A8 (-,+,+)`. -/
noncomputable def cubeCornerTerm (k : Fin 8) (aPos aNeg bPos bNeg cPos cNeg : ℝ) : ℝ :=
  match k with
  | 0 => (1 / 8) * Real.sign (aPos * bNeg * cNeg)
  | 1 => -(1 / 8) * Real.sign (aPos * bPos * cNeg)
  | 2 => (1 / 8) * Real.sign (aNeg * bPos * cNeg)
  | 3 => -(1 / 8) * Real.sign (aNeg * bNeg * cNeg)
  | 4 => (1 / 8) * Real.sign (aNeg * bNeg * cPos)
  | 5 => -(1 / 8) * Real.sign (aPos * bNeg * cPos)
  | 6 => (1 / 8) * Real.sign (aPos * bPos * cPos)
  | 7 => -(1 / 8) * Real.sign (aNeg * bPos * cPos)

/-- `cubeCornerIndex` decomposes as the sum of the eight corner contributions `A1..A8`. -/
theorem cubeCornerIndex_eq_sum_cubeCornerTerm (aPos aNeg bPos bNeg cPos cNeg : ℝ) :
    cubeCornerIndex aPos aNeg bPos bNeg cPos cNeg =
      ∑ k : Fin 8, cubeCornerTerm k aPos aNeg bPos bNeg cPos cNeg := by
  simp only [cubeCornerIndex, cubeCornerTerm, Fin.sum_univ_eight]
  ring

/-- Direct identification of `cubeCornerTerm k` at a symmetric mass cube `mᵢ^± = ±gᵢ` with
`((∏ i, cornerSignVec k i) / 8) * sgn(∏ i, massCorner k g i)` (`eqs. (r), (1433), (1452)`). -/
theorem cubeCornerTerm_eq_prod_massCorner (k : Fin 8) (g : Fin 3 → ℝ) :
    cubeCornerTerm k (g 0) (-g 0) (g 1) (-g 1) (g 2) (-g 2) =
      ((∏ i : Fin 3, cornerSignVec k i) / 8) * Real.sign (∏ i : Fin 3, massCorner k g i) := by
  fin_cases k
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_zero, massCorner_apply]
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_one, massCorner_apply]
    ring_nf
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_two, massCorner_apply]
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_three, massCorner_apply]
    ring_nf
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_four, massCorner_apply]
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_five, massCorner_apply]
    ring_nf
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_six, massCorner_apply]
  · simp [cubeCornerTerm, Fin.prod_univ_three, cornerSignVec_seven, massCorner_apply]
    ring_nf

/-- Factorization of the cube-corner index into the product of axis sign jumps
`∏_{i} ½ [sgn(mᵢ⁺) - sgn(mᵢ⁻)]` (`eq. (1402)`). -/
theorem cubeCornerIndex_eq_prod (aPos aNeg bPos bNeg cPos cNeg : ℝ) :
    cubeCornerIndex aPos aNeg bPos bNeg cPos cNeg =
      ((Real.sign aPos - Real.sign aNeg) / 2) *
        ((Real.sign bPos - Real.sign bNeg) / 2) *
        ((Real.sign cPos - Real.sign cNeg) / 2) := by
  unfold cubeCornerIndex
  simp only [real_sign_mul]
  ring

/-- Topological index `Ind(H_{nπ})` of a single Dirac point with symmetric mass cube
`mᵢ^± = ±gᵢ` (`eqs. (r), (1402)`). -/
noncomputable def diracPointIndex (g : Fin 3 → ℝ) : ℝ :=
  cubeCornerIndex (g 0) (-g 0) (g 1) (-g 1) (g 2) (-g 2)

/-- For a symmetric mass cube `mᵢ^± = ±gᵢ`, the Dirac-point index simplifies to
`sgn(g₀ g₁ g₂)`. -/
theorem diracPointIndex_eq_sign_prod (g : Fin 3 → ℝ) :
    diracPointIndex g = Real.sign (g 0 * g 1 * g 2) := by
  unfold diracPointIndex
  rw [cubeCornerIndex_eq_prod]
  simp only [Real.sign_neg, real_sign_mul]
  ring

/-- Negating all three mass parameters negates `diracPointIndex`. -/
theorem diracPointIndex_neg (g : Fin 3 → ℝ) :
    diracPointIndex (-g) = -diracPointIndex g := by
  simp only [diracPointIndex_eq_sign_prod, Pi.neg_apply, neg_mul, mul_neg, neg_neg,
    Real.sign_neg]

/-- Tables `(1433)` and `(1452)`: when `g₀ > 0`, `g₁ > 0`, `g₂ > 0`, each of the eight mass-cube
corners `A1..A8` contributes `+1 / 8`, and the total single-Dirac-point index is `1` (`L1468`). -/
theorem cornerContribution_table {g : Fin 3 → ℝ}
    (hg0 : 0 < g 0) (hg1 : 0 < g 1) (hg2 : 0 < g 2) :
    (∀ k : Fin 8,
      cubeCornerTerm k (g 0) (-g 0) (g 1) (-g 1) (g 2) (-g 2) = 1 / 8) ∧
    diracPointIndex g = 1 := by
  have hs0 : Real.sign (g 0) = 1 := Real.sign_of_pos hg0
  have hs1 : Real.sign (g 1) = 1 := Real.sign_of_pos hg1
  have hs2 : Real.sign (g 2) = 1 := Real.sign_of_pos hg2
  refine ⟨?_, ?_⟩
  · intro k
    fin_cases k <;>
      simp [cubeCornerTerm, real_sign_mul, Real.sign_neg, hs0, hs1, hs2]
  · rw [diracPointIndex_eq_sign_prod]
    simp [real_sign_mul, hs0, hs1, hs2]

/-- Table `(1433)`: each right-handed polarization corner `rightHandedCornerIdx k`
(`A3, A5, A1, A7`) contributes `+1 / 8` to `cubeCornerIndex` when `g₀, g₁, g₂ > 0`. -/
theorem cubeCornerTerm_rightHandedCornerIdx {g : Fin 3 → ℝ}
    (hg0 : 0 < g 0) (hg1 : 0 < g 1) (hg2 : 0 < g 2) (k : Fin 4) :
    cubeCornerTerm (rightHandedCornerIdx k) (g 0) (-g 0) (g 1) (-g 1) (g 2) (-g 2) = 1 / 8 :=
  (cornerContribution_table hg0 hg1 hg2).1 (rightHandedCornerIdx k)

/-- Table `(1452)`: each left-handed polarization corner `leftHandedCornerIdx k` (`A8, A4, A6, A2`)
contributes `+1 / 8` to `cubeCornerIndex` when `g₀, g₁, g₂ > 0`. -/
theorem cubeCornerTerm_leftHandedCornerIdx {g : Fin 3 → ℝ}
    (hg0 : 0 < g 0) (hg1 : 0 < g 1) (hg2 : 0 < g 2) (k : Fin 4) :
    cubeCornerTerm (leftHandedCornerIdx k) (g 0) (-g 0) (g 1) (-g 1) (g 2) (-g 2) = 1 / 8 :=
  (cornerContribution_table hg0 hg1 hg2).1 (leftHandedCornerIdx k)

end CubeCornerTopologicalIndex

section LatticeTopologicalIndex

/-- Effective mass parameter `g_{l, n_l} = 1 - (-1)^{n_l} Δ_l` at the Dirac point
`k_* = (n₀ π, n₁ π, n₂ π)` (`L841`). -/
def diracEffectiveMass (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) : ℝ :=
  1 - (-1 : ℝ) ^ (n l).1 * delta l

/-- Kinetic-oriented linearized Dirac mass `(-1)^{n_l} Δ_l - 1 = -g_{l, n_l}` obtained by
rescaling coordinates `x_l ↦ (-1)^{n_l} x_l` in `H_{nπ}` (`eqs. (32), (hn)`). -/
def linearizedDiracMass (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) : ℝ :=
  (-1 : ℝ) ^ (n l).1 * delta l - 1

/-- Unrescaled SSH mass parameter `Δ_l - (-1)^{n_l} = Δ_l - cos(n_l π)` at `k_l = n_l π`
(`eq. (32)`). -/
def sshLinearizedMass (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) : ℝ :=
  delta l - (-1 : ℝ) ^ (n l).1

/-- Total topological index `Ind(H) = ∑_{n ∈ {0,1}³} Ind(H_{nπ})` of the 8-band lattice model
(`eqs. (1404)-(1408)`). -/
noncomputable def latticeTopologicalIndex (delta : Fin 3 → ℝ) : ℝ :=
  ∑ n : Fin 3 → Fin 2, diracPointIndex (diracEffectiveMass delta n)

/-- Callias-oriented lattice index summing `-(-1)^{n₀ + n₁ + n₂} Ind(H_{nπ}^{SSH})` over the
eight Brillouin-zone Dirac points with kinetic orientation `(-1)^{n₀ + n₁ + n₂}` (`eq. (hn)`). -/
noncomputable def calliasOrientedLatticeIndex (delta : Fin 3 → ℝ) : ℝ :=
  ∑ n : Fin 3 → Fin 2,
    (-((-1 : ℝ) ^ ((n 0).1 + (n 1).1 + (n 2).1))) *
      diracPointIndex (sshLinearizedMass delta n)

/-- Relation `linearizedDiracMass delta n = -diracEffectiveMass delta n`. -/
theorem linearizedDiracMass_eq_neg_diracEffectiveMass (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) :
    linearizedDiracMass delta n = -diracEffectiveMass delta n := by
  ext l
  simp [linearizedDiracMass, diracEffectiveMass]

/-- At every Dirac point `n`, `diracPointIndex (linearizedDiracMass delta n)` is the negative of
`diracPointIndex (diracEffectiveMass delta n)`. -/
theorem diracPointIndex_linearizedDiracMass (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) :
    diracPointIndex (linearizedDiracMass delta n) =
      -diracPointIndex (diracEffectiveMass delta n) := by
  rw [linearizedDiracMass_eq_neg_diracEffectiveMass, diracPointIndex_neg]

private lemma sshLinearizedMass_eq_sign_mul_diracEffectiveMass
    (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) :
    sshLinearizedMass delta n l = -((-1 : ℝ) ^ (n l).1) * diracEffectiveMass delta n l := by
  have hk : (n l).1 = 0 ∨ (n l).1 = 1 := by omega
  rcases hk with h0 | h1
  · simp [sshLinearizedMass, diracEffectiveMass, h0]
  · simp [sshLinearizedMass, diracEffectiveMass, h1]; ring

/-- The Callias-oriented SSH lattice index coincides identically with `latticeTopologicalIndex`
for every coupling vector `Δ ∈ ℝ³`. -/
theorem calliasOrientedLatticeIndex_eq_latticeTopologicalIndex (delta : Fin 3 → ℝ) :
    calliasOrientedLatticeIndex delta = latticeTopologicalIndex delta := by
  unfold calliasOrientedLatticeIndex latticeTopologicalIndex
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [diracPointIndex_eq_sign_prod, diracPointIndex_eq_sign_prod]
  rw [sshLinearizedMass_eq_sign_mul_diracEffectiveMass delta n 0,
    sshLinearizedMass_eq_sign_mul_diracEffectiveMass delta n 1,
    sshLinearizedMass_eq_sign_mul_diracEffectiveMass delta n 2]
  simp only [real_sign_mul, Real.sign_neg]
  have hs (k : ℕ) : Real.sign ((-1 : ℝ) ^ k) = (-1 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, real_sign_mul, ih, Real.sign_neg, Real.sign_one]
  rw [hs, hs, hs]
  have hpow :
      (-1 : ℝ) ^ ((n 0).1 + (n 1).1 + (n 2).1) *
        ((-(-1 : ℝ) ^ (n 0).1) * (-(-1 : ℝ) ^ (n 1).1) * (-(-1 : ℝ) ^ (n 2).1)) = -1 := by
    rw [pow_add, pow_add]
    have hsq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (n 0).1 * (-1 : ℝ) ^ (n 1).1 * (-1 : ℝ) ^ (n 2).1 *
          ((-(-1 : ℝ) ^ (n 0).1) * (-(-1 : ℝ) ^ (n 1).1) * (-(-1 : ℝ) ^ (n 2).1))
        = -(((-1 : ℝ) ^ (n 0).1 * (-1 : ℝ) ^ (n 0).1) *
            ((-1 : ℝ) ^ (n 1).1 * (-1 : ℝ) ^ (n 1).1) *
            ((-1 : ℝ) ^ (n 2).1 * (-1 : ℝ) ^ (n 2).1)) := by ring
      _ = -1 := by rw [hsq, hsq, hsq]; norm_num
  calc
    -(-1 : ℝ) ^ ((n 0).1 + (n 1).1 + (n 2).1) *
        ((-(-1 : ℝ) ^ (n 0).1 * Real.sign (diracEffectiveMass delta n 0)) *
         (-(-1 : ℝ) ^ (n 1).1 * Real.sign (diracEffectiveMass delta n 1)) *
         (-(-1 : ℝ) ^ (n 2).1 * Real.sign (diracEffectiveMass delta n 2)))
      = -((-1 : ℝ) ^ ((n 0).1 + (n 1).1 + (n 2).1) *
          ((-(-1 : ℝ) ^ (n 0).1) * (-(-1 : ℝ) ^ (n 1).1) * (-(-1 : ℝ) ^ (n 2).1))) *
        (Real.sign (diracEffectiveMass delta n 0) *
         Real.sign (diracEffectiveMass delta n 1) *
         Real.sign (diracEffectiveMass delta n 2)) := by ring
    _ = Real.sign (diracEffectiveMass delta n 0) *
          Real.sign (diracEffectiveMass delta n 1) *
          Real.sign (diracEffectiveMass delta n 2) := by rw [hpow]; ring

private lemma sum_fin2_fun {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Fin 2) → α) :
    (∑ n : Fin 3 → Fin 2, f n) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun n ↦ (n 0, n 1, n 2)
      left_inv := fun ⟨a, b, c⟩ ↦ rfl
      right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk, add_assoc]

/-- Closed-form axis product formula for `latticeTopologicalIndex` valid for all `Δ ∈ ℝ³`:
`Ind(H) = ∏_{l=0}^2 (sgn(1 - Δ_l) + sgn(1 + Δ_l))`. -/
theorem latticeTopologicalIndex_eq_prod_axis (delta : Fin 3 → ℝ) :
    latticeTopologicalIndex delta =
      (Real.sign (1 - delta 0) + Real.sign (1 + delta 0)) *
      (Real.sign (1 - delta 1) + Real.sign (1 + delta 1)) *
      (Real.sign (1 - delta 2) + Real.sign (1 + delta 2)) := by
  unfold latticeTopologicalIndex
  rw [sum_fin2_fun]
  simp only [diracPointIndex_eq_sign_prod, diracEffectiveMass, real_sign_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, sub_neg_eq_add]
  ring

private lemma diracEffectiveMass_pos_of_abs_lt_one {delta : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, |delta i| < 1) (n : Fin 3 → Fin 2) (l : Fin 3) :
    0 < diracEffectiveMass delta n l := by
  have hl := abs_lt.mp (h l)
  have hk : (n l).1 = 0 ∨ (n l).1 = 1 := by omega
  rcases hk with h0 | h1
  · simp only [diracEffectiveMass, h0, pow_zero, one_mul]
    linarith
  · simp only [diracEffectiveMass, h1, pow_one, neg_one_mul, sub_neg_eq_add]
    linarith

/-- At every Dirac point `n ∈ {0, 1}³`, `Ind(H_{nπ}) = 1` in the topological phase `∀ i, |Δᵢ| < 1`
(`eq. (1408)`). -/
theorem diracPointIndex_diracEffectiveMass_eq_one {delta : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, |delta i| < 1) (n : Fin 3 → Fin 2) :
    diracPointIndex (diracEffectiveMass delta n) = 1 := by
  have hpos := diracEffectiveMass_pos_of_abs_lt_one h n
  rw [diracPointIndex_eq_sign_prod]
  simp [real_sign_mul, Real.sign_of_pos (hpos 0), Real.sign_of_pos (hpos 1),
    Real.sign_of_pos (hpos 2)]

/-- Total lattice topological index decomposed as the double sum over all `8` Dirac points
`n ∈ {0, 1}³` and all `8` mass-cube corners `A₁..A₈` (`64` corner contributions in total,
`1Manuscript.tex:1399-1404, 1468-1471`). -/
theorem latticeTopologicalIndex_eq_sum_sum_cubeCornerTerm (delta : Fin 3 → ℝ) :
    latticeTopologicalIndex delta =
      ∑ n : Fin 3 → Fin 2, ∑ k : Fin 8,
        cubeCornerTerm k (diracEffectiveMass delta n 0) (-diracEffectiveMass delta n 0)
          (diracEffectiveMass delta n 1) (-diracEffectiveMass delta n 1)
          (diracEffectiveMass delta n 2) (-diracEffectiveMass delta n 2) := by
  unfold latticeTopologicalIndex diracPointIndex
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact cubeCornerIndex_eq_sum_cubeCornerTerm _ _ _ _ _ _

/-- In the topological phase `∀ i, |Δᵢ| < 1`, each of the `64` `(Dirac point, corner)`
contributions `cubeCornerTerm` equals `1 / 8` (`1Manuscript.tex:1399-1404, 1468-1471`). -/
theorem cubeCornerTerm_diracEffectiveMass_eq_one_eighth {delta : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, |delta i| < 1) (n : Fin 3 → Fin 2) (k : Fin 8) :
    cubeCornerTerm k (diracEffectiveMass delta n 0) (-diracEffectiveMass delta n 0)
      (diracEffectiveMass delta n 1) (-diracEffectiveMass delta n 1)
      (diracEffectiveMass delta n 2) (-diracEffectiveMass delta n 2) = 1 / 8 :=
  (cornerContribution_table (diracEffectiveMass_pos_of_abs_lt_one h n 0)
    (diracEffectiveMass_pos_of_abs_lt_one h n 1)
    (diracEffectiveMass_pos_of_abs_lt_one h n 2)).1 k

/-- In the non-trivial higher-order topological phase `∀ i : Fin 3, |Δᵢ| < 1`, the total
8-Dirac-point lattice topological index equals `8` (`64 × 1/8`, `L1468-1471`). -/
theorem latticeTopologicalIndex_eq_eight_of_abs_lt_one {delta : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, |delta i| < 1) :
    latticeTopologicalIndex delta = 8 ∧ calliasOrientedLatticeIndex delta = 8 := by
  have h8 : latticeTopologicalIndex delta = 8 := by
    unfold latticeTopologicalIndex
    simp only [diracPointIndex_diracEffectiveMass_eq_one h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
    norm_num
  exact ⟨h8, (calliasOrientedLatticeIndex_eq_latticeTopologicalIndex delta).trans h8⟩

/-- Whenever `∃ i : Fin 3, 1 < |Δᵢ|`, the total 8-Dirac-point lattice topological index
vanishes (`0`). -/
theorem latticeTopologicalIndex_eq_zero_of_one_lt_abs {delta : Fin 3 → ℝ}
    (h : ∃ i : Fin 3, 1 < |delta i|) :
    latticeTopologicalIndex delta = 0 ∧ calliasOrientedLatticeIndex delta = 0 := by
  have haxis : ∀ i : Fin 3, 1 < |delta i| →
      Real.sign (1 - delta i) + Real.sign (1 + delta i) = 0 := by
    intro i hi
    rcases lt_abs.mp hi with hpos | hneg
    · have h1 : 1 - delta i < 0 := by linarith
      have h2 : 0 < 1 + delta i := by linarith
      rw [Real.sign_of_neg h1, Real.sign_of_pos h2]
      ring
    · have h1 : 0 < 1 - delta i := by linarith
      have h2 : 1 + delta i < 0 := by linarith
      rw [Real.sign_of_pos h1, Real.sign_of_neg h2]
      ring
  have h0 : latticeTopologicalIndex delta = 0 := by
    rw [latticeTopologicalIndex_eq_prod_axis]
    rcases h with ⟨i, hi⟩
    fin_cases i
    · rw [haxis 0 hi]; ring
    · rw [haxis 1 hi]; ring
    · rw [haxis 2 hi]; ring
  exact ⟨h0, (calliasOrientedLatticeIndex_eq_latticeTopologicalIndex delta).trans h0⟩

/-- In the trivial insulating phase `∀ i : Fin 3, 1 < |Δᵢ|` (`L811-814`), the total
8-Dirac-point lattice topological index vanishes (`0`). -/
theorem latticeTopologicalIndex_trivial_phase {delta : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, 1 < |delta i|) :
    latticeTopologicalIndex delta = 0 ∧ calliasOrientedLatticeIndex delta = 0 :=
  latticeTopologicalIndex_eq_zero_of_one_lt_abs ⟨0, h 0⟩

/-- Effective mass parameter `g_{l, n_l} = t_l - (-1)^{n_l} Δ_l` at the Dirac point
`k_* = (n₀ π / a₀, n₁ π / a₁, n₂ π / a₂)` for general hoppings `t` (`L841`). -/
def diracEffectiveMassWithHopping (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) : ℝ :=
  t l - (-1 : ℝ) ^ (n l).1 * delta l

/-- Definitional unfolding of `diracEffectiveMassWithHopping`. -/
theorem diracEffectiveMassWithHopping_def (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) :
    diracEffectiveMassWithHopping t delta n l = t l - (-1 : ℝ) ^ (n l).1 * delta l := by rfl

/-- Kinetic-oriented linearized Dirac mass `(-1)^{n_l} Δ_l - t_l = -g_{l, n_l}` for general
hoppings `t` (`eqs. (32), (hn)`). -/
def linearizedDiracMassWithHopping (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) : ℝ :=
  (-1 : ℝ) ^ (n l).1 * delta l - t l

/-- Definitional unfolding of `linearizedDiracMassWithHopping`. -/
theorem linearizedDiracMassWithHopping_def (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2)
    (l : Fin 3) :
    linearizedDiracMassWithHopping t delta n l = (-1 : ℝ) ^ (n l).1 * delta l - t l := by rfl

/-- Unrescaled SSH mass parameter `Δ_l - (-1)^{n_l} t_l` at `k_l = n_l π / a_l` for general
hoppings `t` (`eq. (32)`). -/
def sshLinearizedMassWithHopping (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) : ℝ :=
  delta l - (-1 : ℝ) ^ (n l).1 * t l

/-- Definitional unfolding of `sshLinearizedMassWithHopping`. -/
theorem sshLinearizedMassWithHopping_def (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) :
    sshLinearizedMassWithHopping t delta n l = delta l - (-1 : ℝ) ^ (n l).1 * t l := by rfl

/-- Total topological index `Ind(H) = ∑_{n ∈ {0,1}³} Ind(H_{nπ})` for general hoppings `t`
(`eqs. (1404)-(1408)`). -/
noncomputable def latticeTopologicalIndexWithHopping (t delta : Fin 3 → ℝ) : ℝ :=
  ∑ n : Fin 3 → Fin 2, diracPointIndex (diracEffectiveMassWithHopping t delta n)

/-- Definitional unfolding of `latticeTopologicalIndexWithHopping`. -/
theorem latticeTopologicalIndexWithHopping_def (t delta : Fin 3 → ℝ) :
    latticeTopologicalIndexWithHopping t delta =
      ∑ n : Fin 3 → Fin 2, diracPointIndex (diracEffectiveMassWithHopping t delta n) := by rfl

/-- Callias-oriented lattice index for general lattice constants `a` and hoppings `t`, weighting
each Dirac point by the kinetic orientation sign `-(∏ l, sgn(t_l a_l) (-1)^{n_l})`
(`eq. (hn)`). -/
noncomputable def calliasOrientedLatticeIndexWithSpacing (a t delta : Fin 3 → ℝ) : ℝ :=
  ∑ n : Fin 3 → Fin 2,
    (-(∏ l : Fin 3, Real.sign (t l * a l) * (-1 : ℝ) ^ (n l).1)) *
      diracPointIndex (sshLinearizedMassWithHopping t delta n)

/-- Definitional unfolding of `calliasOrientedLatticeIndexWithSpacing`. -/
theorem calliasOrientedLatticeIndexWithSpacing_def (a t delta : Fin 3 → ℝ) :
    calliasOrientedLatticeIndexWithSpacing a t delta =
      ∑ n : Fin 3 → Fin 2,
        (-(∏ l : Fin 3, Real.sign (t l * a l) * (-1 : ℝ) ^ (n l).1)) *
          diracPointIndex (sshLinearizedMassWithHopping t delta n) := by rfl

private lemma sshLinearizedMassWithHopping_eq_sign_mul
    (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (l : Fin 3) :
    sshLinearizedMassWithHopping t delta n l =
      -((-1 : ℝ) ^ (n l).1) * diracEffectiveMassWithHopping t delta n l := by
  have hk : (n l).1 = 0 ∨ (n l).1 = 1 := by omega
  rcases hk with h0 | h1
  · simp [sshLinearizedMassWithHopping, diracEffectiveMassWithHopping, h0]
  · simp [sshLinearizedMassWithHopping, diracEffectiveMassWithHopping, h1]; ring

/-- Relation between `calliasOrientedLatticeIndexWithSpacing` and
`latticeTopologicalIndexWithHopping` for arbitrary lattice constants `a` and hoppings `t`. -/
theorem calliasOrientedLatticeIndexWithSpacing_eq_prod_mul (a t delta : Fin 3 → ℝ) :
    calliasOrientedLatticeIndexWithSpacing a t delta =
      (∏ l : Fin 3, Real.sign (t l * a l)) * latticeTopologicalIndexWithHopping t delta := by
  unfold calliasOrientedLatticeIndexWithSpacing latticeTopologicalIndexWithHopping
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [diracPointIndex_eq_sign_prod, diracPointIndex_eq_sign_prod,
    sshLinearizedMassWithHopping_eq_sign_mul t delta n 0,
    sshLinearizedMassWithHopping_eq_sign_mul t delta n 1,
    sshLinearizedMassWithHopping_eq_sign_mul t delta n 2]
  simp only [real_sign_mul, Real.sign_neg, Fin.prod_univ_three]
  have hs (k : ℕ) : Real.sign ((-1 : ℝ) ^ k) = (-1 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, real_sign_mul, ih, Real.sign_neg, Real.sign_one]
  rw [hs, hs, hs]
  have hsq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpow :
      ((-1 : ℝ) ^ (n 0).1 * (-1 : ℝ) ^ (n 1).1 * (-1 : ℝ) ^ (n 2).1) *
        ((-(-1 : ℝ) ^ (n 0).1) * (-(-1 : ℝ) ^ (n 1).1) * (-(-1 : ℝ) ^ (n 2).1)) = -1 := by
    calc ((-1 : ℝ) ^ (n 0).1 * (-1 : ℝ) ^ (n 1).1 * (-1 : ℝ) ^ (n 2).1) *
          ((-(-1 : ℝ) ^ (n 0).1) * (-(-1 : ℝ) ^ (n 1).1) * (-(-1 : ℝ) ^ (n 2).1))
        = -(((-1 : ℝ) ^ (n 0).1 * (-1 : ℝ) ^ (n 0).1) *
            ((-1 : ℝ) ^ (n 1).1 * (-1 : ℝ) ^ (n 1).1) *
            ((-1 : ℝ) ^ (n 2).1 * (-1 : ℝ) ^ (n 2).1)) := by ring
      _ = -1 := by rw [hsq, hsq, hsq]; norm_num
  calc
    -((Real.sign (t 0) * Real.sign (a 0) * (-1 : ℝ) ^ (n 0).1) *
        (Real.sign (t 1) * Real.sign (a 1) * (-1 : ℝ) ^ (n 1).1) *
        (Real.sign (t 2) * Real.sign (a 2) * (-1 : ℝ) ^ (n 2).1)) *
        ((-(-1 : ℝ) ^ (n 0).1 * Real.sign (diracEffectiveMassWithHopping t delta n 0)) *
         (-(-1 : ℝ) ^ (n 1).1 * Real.sign (diracEffectiveMassWithHopping t delta n 1)) *
         (-(-1 : ℝ) ^ (n 2).1 * Real.sign (diracEffectiveMassWithHopping t delta n 2)))
      = -(Real.sign (t 0) * Real.sign (a 0) * (Real.sign (t 1) * Real.sign (a 1)) *
          (Real.sign (t 2) * Real.sign (a 2))) *
          (((-1 : ℝ) ^ (n 0).1 * (-1 : ℝ) ^ (n 1).1 * (-1 : ℝ) ^ (n 2).1) *
            ((-(-1 : ℝ) ^ (n 0).1) * (-(-1 : ℝ) ^ (n 1).1) * (-(-1 : ℝ) ^ (n 2).1))) *
          (Real.sign (diracEffectiveMassWithHopping t delta n 0) *
           Real.sign (diracEffectiveMassWithHopping t delta n 1) *
           Real.sign (diracEffectiveMassWithHopping t delta n 2)) := by ring
    _ = Real.sign (t 0) * Real.sign (a 0) * (Real.sign (t 1) * Real.sign (a 1)) *
          (Real.sign (t 2) * Real.sign (a 2)) *
          (Real.sign (diracEffectiveMassWithHopping t delta n 0) *
           Real.sign (diracEffectiveMassWithHopping t delta n 1) *
           Real.sign (diracEffectiveMassWithHopping t delta n 2)) := by rw [hpow]; ring

/-- Whenever `a_i > 0` and `t_i > 0` for all `i`, `calliasOrientedLatticeIndexWithSpacing`
coincides identically with `latticeTopologicalIndexWithHopping`. -/
theorem calliasOrientedLatticeIndexWithSpacing_eq_latticeTopologicalIndexWithHopping
    {a t : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i) (ht : ∀ i : Fin 3, 0 < t i)
    (delta : Fin 3 → ℝ) :
    calliasOrientedLatticeIndexWithSpacing a t delta =
      latticeTopologicalIndexWithHopping t delta := by
  rw [calliasOrientedLatticeIndexWithSpacing_eq_prod_mul]
  have hprod : (∏ l : Fin 3, Real.sign (t l * a l)) = 1 :=
    Finset.prod_eq_one fun l _ ↦ Real.sign_of_pos (mul_pos (ht l) (ha l))
  rw [hprod, one_mul]

/-- Closed-form axis product formula for `latticeTopologicalIndexWithHopping`:
`Ind(H) = ∏_{l=0}^2 (sgn(t_l - Δ_l) + sgn(t_l + Δ_l))`. -/
theorem latticeTopologicalIndexWithHopping_eq_prod_axis (t delta : Fin 3 → ℝ) :
    latticeTopologicalIndexWithHopping t delta =
      (Real.sign (t 0 - delta 0) + Real.sign (t 0 + delta 0)) *
      (Real.sign (t 1 - delta 1) + Real.sign (t 1 + delta 1)) *
      (Real.sign (t 2 - delta 2) + Real.sign (t 2 + delta 2)) := by
  unfold latticeTopologicalIndexWithHopping
  rw [sum_fin2_fun]
  simp only [diracPointIndex_eq_sign_prod, diracEffectiveMassWithHopping, real_sign_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, sub_neg_eq_add]
  ring

private lemma diracEffectiveMassWithHopping_pos_of_abs_lt {t delta : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, |delta i| < t i) (n : Fin 3 → Fin 2) (l : Fin 3) :
    0 < diracEffectiveMassWithHopping t delta n l := by
  have hl := abs_lt.mp (h l)
  have hk : (n l).1 = 0 ∨ (n l).1 = 1 := by omega
  rcases hk with h0 | h1
  · simp only [diracEffectiveMassWithHopping, h0, pow_zero, one_mul]; linarith
  · simp only [diracEffectiveMassWithHopping, h1, pow_one, neg_one_mul, sub_neg_eq_add]; linarith

/-- In the non-trivial higher-order topological phase `∀ i, |Δᵢ| < tᵢ` with positive lattice
constants `a_i > 0` and positive hoppings `t_i > 0`, the total 8-Dirac-point lattice topological
index equals `8` (`64 × 1/8`, `L1468-1471`). -/
theorem latticeTopologicalIndexWithHopping_eq_eight_of_abs_lt {a t delta : Fin 3 → ℝ}
    (ha : ∀ i : Fin 3, 0 < a i) (ht : ∀ i : Fin 3, 0 < t i)
    (h : ∀ i : Fin 3, |delta i| < t i) :
    latticeTopologicalIndexWithHopping t delta = 8 ∧
      calliasOrientedLatticeIndexWithSpacing a t delta = 8 := by
  have h8 : latticeTopologicalIndexWithHopping t delta = 8 := by
    unfold latticeTopologicalIndexWithHopping
    have hpt : ∀ n : Fin 3 → Fin 2,
        diracPointIndex (diracEffectiveMassWithHopping t delta n) = 1 := fun n ↦ by
      have hpos := diracEffectiveMassWithHopping_pos_of_abs_lt h n
      rw [diracPointIndex_eq_sign_prod]
      simp [real_sign_mul, Real.sign_of_pos (hpos 0), Real.sign_of_pos (hpos 1),
        Real.sign_of_pos (hpos 2)]
    simp only [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  exact ⟨h8,
    (calliasOrientedLatticeIndexWithSpacing_eq_latticeTopologicalIndexWithHopping ha ht delta).trans
      h8⟩

/-- Whenever `∃ i : Fin 3, |tᵢ| < |Δᵢ|`, the total 8-Dirac-point lattice topological index
vanishes (`0`) for all lattice constants `a`. -/
theorem latticeTopologicalIndexWithHopping_eq_zero_of_lt_abs (a : Fin 3 → ℝ)
    {t delta : Fin 3 → ℝ} (h : ∃ i : Fin 3, |t i| < |delta i|) :
    latticeTopologicalIndexWithHopping t delta = 0 ∧
      calliasOrientedLatticeIndexWithSpacing a t delta = 0 := by
  have haxis : ∀ i : Fin 3, |t i| < |delta i| →
      Real.sign (t i - delta i) + Real.sign (t i + delta i) = 0 := by
    intro i hi
    rcases lt_abs.mp hi with hpos | hneg
    · have h1 : t i - delta i < 0 := by linarith [le_abs_self (t i)]
      have h2 : 0 < t i + delta i := by linarith [neg_abs_le (t i)]
      rw [Real.sign_of_neg h1, Real.sign_of_pos h2]; ring
    · have h1 : 0 < t i - delta i := by linarith [neg_abs_le (t i)]
      have h2 : t i + delta i < 0 := by linarith [le_abs_self (t i)]
      rw [Real.sign_of_pos h1, Real.sign_of_neg h2]; ring
  have h0 : latticeTopologicalIndexWithHopping t delta = 0 := by
    rw [latticeTopologicalIndexWithHopping_eq_prod_axis]
    rcases h with ⟨i, hi⟩
    fin_cases i
    · rw [haxis 0 hi]; ring
    · rw [haxis 1 hi]; ring
    · rw [haxis 2 hi]; ring
  refine ⟨h0, ?_⟩
  rw [calliasOrientedLatticeIndexWithSpacing_eq_prod_mul, h0, mul_zero]

end LatticeTopologicalIndex

end Papers.arxiv_2211_02362
