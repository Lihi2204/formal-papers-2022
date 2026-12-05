module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Canonical Definitions for `d`-Dimensional Random Schrödinger Operators

This module defines the canonical lattice, norm, Hamiltonian, spectral-measure, assumption, and
point-process objects for `d`-dimensional discrete random Schrödinger operators with decaying
potentials on finite boxes `Λ_L = [-L, L]^d ∩ ℤ^d`, following Kawaai, Maruyama, and Nakano
(`arXiv:2204.13947`, Section 1).

## Main declarations

* Lattice boxes: `box`, `box_def`,
  `mem_box_iff`, `zero_mem_box`,
  `card_box`, `box_mono`,
  `instNonemptyBox`, `card_coe_box`.
* Lattice norms and weights: `euclidNorm`, `l1Dist`, `euclidNorm_sub_eq_one_iff`,
  `bracket`, `infNorm`, `bracketInf`,
  with `_def` identities and comparison bounds.
* Finite-box operators and Weyl / diagonal-spectrum APIs: `freeLaplacianMatrix`,
  `potentialVal`, `potentialValInf`,
  `potentialMatrix`, `potentialMatrixInf`,
  `hamiltonianMatrix`, `hamiltonianMatrixInf`,
  `l2_opNorm_freeLaplacianMatrix_le`,
  `abs_eigenvalues₀_hamiltonian_sub_potential_le`,
  `abs_eigenvalues₀_hamiltonianInf_sub_potentialInf_le`,
  `card_eigenvalues₀_potentialMatrix_mem`,
  `eigenvalues₀_potentialMatrix_zero_le_iff`, and measurability lemmas.
* Empirical spectral measures, assumptions, and point processes:
  `empiricalSpectralMeasure`, `freeEmpiricalSpectralMeasure`,
  `HasTailInv`, `monotoneOn_Ioi_of_hasTailInv`, `Assumption1`,
  `siteExceedProb`, `Assumption2`,
  `rescaledEigPointProcess`, `hamiltonianPointProcess`,
  `potentialPointProcess`, `intensityNu`,
  `isLocallyFiniteMeasure_intensityNu`, `intensityNu_Ici`,
  `intensityNu_Ico`, `intensityNu_singleton_zero`,
  `not_isLocallyFiniteMeasure_map_intensityNu_real`,
  `exists_iid_of_tailInv`.

## Source correspondence

* Section 1 (`main.tex` lines 148–562): lattice box `Λ_L`, free Laplacian `H_0`, decaying
  potential `V(n) = ω_n / ⟨n⟩^α`, finite-box restriction `H_L`, empirical spectral measure `μ_L`,
  Assumptions 1 and 2, rescaled point processes `ξ_L` and `ξ_L^V`, and intensity measure `ν`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Finite lattice box -/

section Box

/-- Finite `d`-dimensional lattice box `Λ_L = {-L, ..., L}^d ⊂ ℤ^d`. -/
def box (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ))

/-- Definitional expansion of `Papers.«arxiv-2204.13947».box`. -/
theorem box_def (d L : ℕ) :
    box d L = Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)) :=
  rfl

/-- Membership criterion for `box d L`: every coordinate has absolute value at most `L`. -/
@[simp, grind =]
theorem mem_box_iff {d L : ℕ} {n : Fin d → ℤ} :
    n ∈ box d L ↔ ∀ i, |n i| ≤ (L : ℤ) := by
  simp [box_def, Fintype.mem_piFinset, abs_le]

/-- The origin `0 : Fin d → ℤ` belongs to `box d L` for every `d` and `L`. -/
theorem zero_mem_box (d L : ℕ) : (0 : Fin d → ℤ) ∈ box d L :=
  mem_box_iff.mpr fun _ ↦ by simp

/-- Cardinality of `box d L`: `|Λ_L| = (2L + 1)^d`. -/
@[simp]
theorem card_box (d L : ℕ) : (box d L).card = (2 * L + 1) ^ d := by
  rw [box_def, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- Monotonicity of `box d L` in `L`. -/
theorem box_mono {d L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) : box d L₁ ⊆ box d L₂ := by
  intro n hn
  rw [mem_box_iff] at hn ⊢
  intro i
  exact (hn i).trans (Int.ofNat_le.mpr hL)

/-- Every finite box `↥(box d L)` is nonempty, containing the origin. -/
instance instNonemptyBox (d L : ℕ) : Nonempty ↥(box d L) :=
  ⟨⟨0, zero_mem_box d L⟩⟩

/-- Cardinality of the subtype `↥(box d L)`. -/
theorem card_coe_box (d L : ℕ) : Fintype.card ↥(box d L) = (2 * L + 1) ^ d := by
  rw [Fintype.card_coe, card_box]

end Box

/-! ### 2. Lattice norms, graph distance, and bracket weights -/

section Norms

/-- Euclidean norm `|n| = (∑ i, n_i^2)^{1/2}` on `ℤ^d`. -/
def euclidNorm {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ((n i : ℝ) ^ 2))

/-- Definitional expansion of `Papers.«arxiv-2204.13947».euclidNorm`. -/
theorem euclidNorm_def {d : ℕ} (n : Fin d → ℤ) :
    euclidNorm n = Real.sqrt (∑ i : Fin d, ((n i : ℝ) ^ 2)) :=
  rfl

/-- `ℓ¹` lattice distance `|m - n|_1 = ∑ i, |m_i - n_i|` on `ℤ^d`. -/
def l1Dist {d : ℕ} (m n : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, Int.natAbs (m i - n i)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».l1Dist`. -/
theorem l1Dist_def {d : ℕ} (m n : Fin d → ℤ) :
    l1Dist m n = ∑ i : Fin d, Int.natAbs (m i - n i) :=
  rfl

/-- On `ℤ^d`, Euclidean distance `|m - n| = 1` is equivalent to `ℓ¹` lattice distance
`l1Dist m n = 1` (confirming `(H_0 u)(n) = ∑_{|m - n| = 1} u(m)` agrees with `l1Dist m n = 1`). -/
theorem euclidNorm_sub_eq_one_iff {d : ℕ} (m n : Fin d → ℤ) :
    euclidNorm (m - n) = 1 ↔ l1Dist m n = 1 := by
  let a : Fin d → ℕ := fun i ↦ Int.natAbs (m i - n i)
  have hsum_cast : (∑ i : Fin d, ((m i - n i : ℤ) : ℝ) ^ 2) =
      ((∑ i : Fin d, a i ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : |((m i - n i : ℤ) : ℝ)| = (a i : ℝ) := by
      dsimp only [a]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← sq_abs, habs, Nat.cast_pow]
  have hsqrt : euclidNorm (m - n) = 1 ↔ ∑ i : Fin d, a i ^ 2 = 1 := by
    rw [euclidNorm_def]
    simp only [Pi.sub_apply]
    rw [hsum_cast, Real.sqrt_eq_one]
    norm_cast
  rw [hsqrt, l1Dist_def]
  change (∑ i : Fin d, a i ^ 2 = 1) ↔ (∑ i : Fin d, a i = 1)
  constructor <;> intro h
  · have hle (i : Fin d) : a i ≤ 1 := by
      have hi : a i ^ 2 ≤ 1 := h ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j ^ 2))
        (Finset.mem_univ i)
      nlinarith
    have heq : ∑ i : Fin d, a i = ∑ i : Fin d, a i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by have := hle i; interval_cases a i <;> rfl
    exact heq.trans h
  · have hle (i : Fin d) : a i ≤ 1 :=
      h ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)
    have heq : ∑ i : Fin d, a i ^ 2 = ∑ i : Fin d, a i :=
      Finset.sum_congr rfl fun i _ ↦ by have := hle i; interval_cases a i <;> rfl
    exact heq.trans h

/-- Euclidean Japanese-type bracket `⟨n⟩ = 1 + |n|` on `ℤ^d`. -/
def bracket {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  1 + euclidNorm n

/-- Definitional expansion of `Papers.«arxiv-2204.13947».bracket`. -/
theorem bracket_def {d : ℕ} (n : Fin d → ℤ) : bracket n = 1 + euclidNorm n :=
  rfl

/-- `ℓ^∞` lattice norm `|n|_∞ = max_{1 ≤ i ≤ d} |n_i|` on `ℤ^d`. -/
def infNorm {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  ((Finset.univ.sup (fun i : Fin d ↦ Int.natAbs (n i)) : ℕ) : ℝ)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».infNorm`. -/
theorem infNorm_def {d : ℕ} (n : Fin d → ℤ) :
    infNorm n = ((Finset.univ.sup (fun i : Fin d ↦ Int.natAbs (n i)) : ℕ) : ℝ) :=
  rfl

/-- `ℓ^∞` bracket `⟨n⟩_∞ = 1 + |n|_∞` on `ℤ^d`. -/
def bracketInf {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  1 + infNorm n

/-- Definitional expansion of `Papers.«arxiv-2204.13947».bracketInf`. -/
theorem bracketInf_def {d : ℕ} (n : Fin d → ℤ) : bracketInf n = 1 + infNorm n :=
  rfl

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {d : ℕ} (n : Fin d → ℤ) : 0 ≤ euclidNorm n :=
  Real.sqrt_nonneg _

/-- `euclidNorm` at the origin vanishes. -/
@[simp]
theorem euclidNorm_zero (d : ℕ) : euclidNorm (0 : Fin d → ℤ) = 0 := by
  simp [euclidNorm_def]

/-- Lower bound `1 ≤ ⟨n⟩`. -/
theorem one_le_bracket {d : ℕ} (n : Fin d → ℤ) : 1 ≤ bracket n := by
  rw [bracket_def]
  linarith [euclidNorm_nonneg n]

/-- Strict positivity `0 < ⟨n⟩`. -/
theorem bracket_pos {d : ℕ} (n : Fin d → ℤ) : 0 < bracket n :=
  zero_lt_one.trans_le (one_le_bracket n)

/-- `⟨0⟩ = 1`. -/
@[simp]
theorem bracket_zero (d : ℕ) : bracket (0 : Fin d → ℤ) = 1 := by
  simp [bracket_def]

/-- Nonnegativity of `infNorm`. -/
theorem infNorm_nonneg {d : ℕ} (n : Fin d → ℤ) : 0 ≤ infNorm n :=
  Nat.cast_nonneg _

/-- `infNorm` at the origin vanishes. -/
@[simp]
theorem infNorm_zero (d : ℕ) : infNorm (0 : Fin d → ℤ) = 0 := by
  simp [infNorm_def]

/-- Lower bound `1 ≤ ⟨n⟩_∞`. -/
theorem one_le_bracketInf {d : ℕ} (n : Fin d → ℤ) : 1 ≤ bracketInf n := by
  rw [bracketInf_def]
  linarith [infNorm_nonneg n]

/-- Strict positivity `0 < ⟨n⟩_∞`. -/
theorem bracketInf_pos {d : ℕ} (n : Fin d → ℤ) : 0 < bracketInf n :=
  zero_lt_one.trans_le (one_le_bracketInf n)

/-- `⟨0⟩_∞ = 1`. -/
@[simp]
theorem bracketInf_zero (d : ℕ) : bracketInf (0 : Fin d → ℤ) = 1 := by
  simp [bracketInf_def]

/-- Norm comparison `|n|_∞ ≤ |n|`. -/
theorem infNorm_le_euclidNorm {d : ℕ} (n : Fin d → ℤ) : infNorm n ≤ euclidNorm n := by
  rw [infNorm_def, euclidNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hsup : (Finset.univ.sup (fun i : Fin d ↦ Int.natAbs (n i))) ^ 2 ≤
      ∑ i : Fin d, (Int.natAbs (n i)) ^ 2 := by
    by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d)) hne
        (fun i : Fin d ↦ Int.natAbs (n i))
      rw [hi₀]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le ((n i).natAbs ^ 2)) (Finset.mem_univ i₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hcast : ((Finset.univ.sup (fun i : Fin d ↦ Int.natAbs (n i)) : ℕ) : ℝ) ^ 2 ≤
      ∑ i : Fin d, ((Int.natAbs (n i) : ℝ) ^ 2) := by
    exact_mod_cast hsup
  refine hcast.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Norm comparison `|n| ≤ √d * |n|_∞`. -/
theorem euclidNorm_le_sqrt_mul_infNorm {d : ℕ} (n : Fin d → ℤ) :
    euclidNorm n ≤ Real.sqrt (d : ℝ) * infNorm n := by
  rw [euclidNorm_def, infNorm_def]
  have hsq : ∑ i : Fin d, ((n i : ℝ) ^ 2) ≤
      (d : ℝ) * ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) ^ 2 := by
    have hle (i : Fin d) : ((n i : ℝ) ^ 2) ≤
        ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) ^ 2 := by
      have hnat : Int.natAbs (n i) ≤ Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) :=
        Finset.le_sup (f := fun j : Fin d ↦ Int.natAbs (n j)) (Finset.mem_univ i)
      have hreal : |(n i : ℝ)| ≤
          ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) := by
        have : ((Int.natAbs (n i) : ℕ) : ℝ) ≤
            ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_natAbs, Int.cast_abs] using this
      rw [← sq_abs (n i : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hreal 2
    calc
      ∑ i : Fin d, ((n i : ℝ) ^ 2)
        ≤ ∑ _i : Fin d, ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hle i
      _ = (d : ℝ) * ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    Real.sqrt (∑ i : Fin d, ((n i : ℝ) ^ 2))
      ≤ Real.sqrt ((d : ℝ) *
          ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d : ℝ) *
          Real.sqrt (((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt (d : ℝ) * ((Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) : ℕ) : ℝ) := by
        rw [Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Bracket comparison `⟨n⟩_∞ ≤ ⟨n⟩`. -/
theorem bracketInf_le_bracket {d : ℕ} (n : Fin d → ℤ) : bracketInf n ≤ bracket n := by
  rw [bracketInf_def, bracket_def]
  linarith [infNorm_le_euclidNorm n]

/-- Symmetry of `l1Dist`. -/
theorem l1Dist_symm {d : ℕ} (m n : Fin d → ℤ) : l1Dist m n = l1Dist n m := by
  simp only [l1Dist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- `l1Dist n n = 0`. -/
@[simp]
theorem l1Dist_self {d : ℕ} (n : Fin d → ℤ) : l1Dist n n = 0 := by
  simp [l1Dist_def]

end Norms

/-! ### 3. Finite-box matrices, operator norm, Weyl bounds, and diagonal spectrum -/

section Matrices

/-- Finite-box free discrete Laplacian matrix `H_0|_{Λ_L}` on `↥(box d L)`:
entry `(m, n)` is `1` when `|m - n|_1 = 1` and `0` otherwise. -/
def freeLaplacianMatrix (d L : ℕ) : Matrix ↥(box d L) ↥(box d L) ℝ :=
  Matrix.of fun m n ↦ if l1Dist m.1 n.1 = 1 then 1 else 0

/-- Definitional expansion of `Papers.«arxiv-2204.13947».freeLaplacianMatrix`. -/
theorem freeLaplacianMatrix_def (d L : ℕ) :
    freeLaplacianMatrix d L = Matrix.of fun m n ↦ if l1Dist m.1 n.1 = 1 then 1 else 0 :=
  rfl

/-- Decaying random potential `V(n) = ω n / ⟨n⟩^α`. -/
def potentialVal {d : ℕ} (α : ℝ) (ω : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) : ℝ :=
  ω n / (bracket n) ^ α

/-- Definitional expansion of `Papers.«arxiv-2204.13947».potentialVal`. -/
theorem potentialVal_def {d : ℕ} (α : ℝ) (ω : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) :
    potentialVal α ω n = ω n / (bracket n) ^ α :=
  rfl

/-- Decaying random potential using the `ℓ^∞` bracket `V_∞(n) = ω n / ⟨n⟩_∞^α`. -/
def potentialValInf {d : ℕ} (α : ℝ) (ω : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) : ℝ :=
  ω n / (bracketInf n) ^ α

/-- Definitional expansion of `Papers.«arxiv-2204.13947».potentialValInf`. -/
theorem potentialValInf_def {d : ℕ} (α : ℝ) (ω : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) :
    potentialValInf α ω n = ω n / (bracketInf n) ^ α :=
  rfl

/-- Finite-box diagonal potential matrix `V|_{Λ_L}` on `↥(box d L)`. -/
def potentialMatrix (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    Matrix ↥(box d L) ↥(box d L) ℝ :=
  Matrix.diagonal (fun n : ↥(box d L) ↦ potentialVal α ω n.1)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».potentialMatrix`. -/
theorem potentialMatrix_def (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    potentialMatrix d L α ω = Matrix.diagonal (fun n : ↥(box d L) ↦ potentialVal α ω n.1) :=
  rfl

/-- Finite-box diagonal `ℓ^∞`-bracket potential matrix `V_∞|_{Λ_L}` on `↥(box d L)`. -/
def potentialMatrixInf (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    Matrix ↥(box d L) ↥(box d L) ℝ :=
  Matrix.diagonal (fun n : ↥(box d L) ↦ potentialValInf α ω n.1)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».potentialMatrixInf`. -/
theorem potentialMatrixInf_def (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    potentialMatrixInf d L α ω =
      Matrix.diagonal (fun n : ↥(box d L) ↦ potentialValInf α ω n.1) :=
  rfl

/-- Finite-box Schrödinger Hamiltonian matrix `H_L = H_0|_{Λ_L} + V|_{Λ_L}` on `↥(box d L)`. -/
def hamiltonianMatrix (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    Matrix ↥(box d L) ↥(box d L) ℝ :=
  freeLaplacianMatrix d L + potentialMatrix d L α ω

/-- Definitional expansion of `Papers.«arxiv-2204.13947».hamiltonianMatrix`. -/
theorem hamiltonianMatrix_def (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    hamiltonianMatrix d L α ω = freeLaplacianMatrix d L + potentialMatrix d L α ω :=
  rfl

/-- Finite-box `ℓ^∞`-bracket Schrödinger Hamiltonian matrix `H_{L,∞} = H_0|_{Λ_L} + V_∞|_{Λ_L}`. -/
def hamiltonianMatrixInf (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    Matrix ↥(box d L) ↥(box d L) ℝ :=
  freeLaplacianMatrix d L + potentialMatrixInf d L α ω

/-- Definitional expansion of `Papers.«arxiv-2204.13947».hamiltonianMatrixInf`. -/
theorem hamiltonianMatrixInf_def (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    hamiltonianMatrixInf d L α ω = freeLaplacianMatrix d L + potentialMatrixInf d L α ω :=
  rfl

/-- Entry formula for `freeLaplacianMatrix d L`. -/
@[simp]
theorem freeLaplacianMatrix_apply (d L : ℕ) (m n : ↥(box d L)) :
    freeLaplacianMatrix d L m n = if l1Dist m.1 n.1 = 1 then 1 else 0 :=
  rfl

/-- `freeLaplacianMatrix d L` is real symmetric (Hermitian). -/
theorem isHermitian_freeLaplacianMatrix (d L : ℕ) :
    (freeLaplacianMatrix d L).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, star_trivial, freeLaplacianMatrix_apply, l1Dist_symm]

/-- `potentialMatrix d L α ω` is real symmetric (Hermitian). -/
theorem isHermitian_potentialMatrix (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    (potentialMatrix d L α ω).IsHermitian := by
  rw [potentialMatrix_def]
  exact Matrix.isHermitian_diagonal _

/-- `hamiltonianMatrix d L α ω` is real symmetric (Hermitian). -/
theorem isHermitian_hamiltonianMatrix (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    (hamiltonianMatrix d L α ω).IsHermitian := by
  rw [hamiltonianMatrix_def]
  exact (isHermitian_freeLaplacianMatrix d L).add (isHermitian_potentialMatrix d L α ω)

/-- `potentialMatrixInf d L α ω` is real symmetric (Hermitian). -/
theorem isHermitian_potentialMatrixInf (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    (potentialMatrixInf d L α ω).IsHermitian := by
  rw [potentialMatrixInf_def]
  exact Matrix.isHermitian_diagonal _

/-- `hamiltonianMatrixInf d L α ω` is real symmetric (Hermitian). -/
theorem isHermitian_hamiltonianMatrixInf (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    (hamiltonianMatrixInf d L α ω).IsHermitian := by
  rw [hamiltonianMatrixInf_def]
  exact (isHermitian_freeLaplacianMatrix d L).add (isHermitian_potentialMatrixInf d L α ω)

private lemma l1Dist_eq_one_iff {d : ℕ} {m n : Fin d → ℤ} :
    l1Dist m n = 1 ↔ ∃ (i : Fin d) (b : Bool),
      n = Function.update m i (m i + if b then 1 else -1) := by
  constructor
  · intro h
    rw [l1Dist_def] at h
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin d)), Int.natAbs (m i - n i) = 1 ∧
        ∀ j ∈ (Finset.univ : Finset (Fin d)), j ≠ i → Int.natAbs (m j - n j) = 0 := by
      have hne0 : ∃ i : Fin d, Int.natAbs (m i - n i) ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ i : Fin d, Int.natAbs (m i - n i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ h0 i
        omega
      obtain ⟨i, hi_ne⟩ := hne0
      have hi_le : Int.natAbs (m i - n i) ≤ 1 := by
        calc
          Int.natAbs (m i - n i)
            ≤ ∑ j : Fin d, Int.natAbs (m j - n j) :=
              Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((m j - n j).natAbs))
                (Finset.mem_univ i)
          _ = 1 := h
      have hi_eq : Int.natAbs (m i - n i) = 1 := by omega
      have hrest : ∀ j : Fin d, j ≠ i → Int.natAbs (m j - n j) = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ Int.natAbs (m j - n j))
          (Finset.mem_univ i)
        rw [h, hi_eq] at hsplit
        have hzero : ∑ j ∈ Finset.univ.erase i, Int.natAbs (m j - n j) = 0 := by omega
        intro j hj
        exact (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact ⟨i, Finset.mem_univ i, hi_eq, fun j _ hj ↦ hrest j hj⟩
    obtain ⟨i, -, hi_eq, hrest⟩ := hex
    have hdiff : m i - n i = 1 ∨ m i - n i = -1 := Int.natAbs_eq_iff.mp hi_eq
    have hcoord (j : Fin d) (hj : j ≠ i) : n j = m j := by
      have h0 := hrest j (Finset.mem_univ j) hj
      have hsub0 : m j - n j = 0 := Int.natAbs_eq_zero.mp h0
      omega
    rcases hdiff with hpos | hneg
    · refine ⟨i, false, funext fun j ↦ ?_⟩
      by_cases hij : j = i
      · subst hij; simp [Function.update_self]; omega
      · simp [Function.update_of_ne hij, hcoord j hij]
    · refine ⟨i, true, funext fun j ↦ ?_⟩
      by_cases hij : j = i
      · subst hij; simp [Function.update_self]; omega
      · simp [Function.update_of_ne hij, hcoord j hij]
  · rintro ⟨i, b, rfl⟩
    rw [l1Dist_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        Int.natAbs (m j - Function.update m i (m i + if b then 1 else -1) j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      simp
    rw [hrest, add_zero, Function.update_self]
    cases b <;> simp

private lemma card_l1Dist_eq_one_le (d L : ℕ) (m : ↥(box d L)) :
    (Finset.univ.filter fun n : ↥(box d L) ↦ l1Dist m.1 n.1 = 1).card ≤ 2 * d := by
  let S : Finset (Fin d × Bool) := Finset.univ
  let φ : Fin d × Bool → Fin d → ℤ := fun p ↦
    Function.update m.1 p.1 (m.1 p.1 + if p.2 then 1 else -1)
  have hsub : (Finset.univ.filter fun n : ↥(box d L) ↦ l1Dist m.1 n.1 = 1).image Subtype.val ⊆
      S.image φ := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨n, hn, rfl⟩ := hx
    rw [Finset.mem_filter] at hn
    obtain ⟨i, b, hnb⟩ := l1Dist_eq_one_iff.mp hn.2
    exact ⟨(i, b), Finset.mem_univ _, hnb.symm⟩
  have hinj : Function.Injective (Subtype.val : ↥(box d L) → Fin d → ℤ) := Subtype.val_injective
  calc
    (Finset.univ.filter fun n : ↥(box d L) ↦ l1Dist m.1 n.1 = 1).card
      = ((Finset.univ.filter fun n : ↥(box d L) ↦ l1Dist m.1 n.1 = 1).image Subtype.val).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (S.image φ).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = 2 * d := by
        simp [S, Fintype.card_prod, mul_comm]

private lemma rowAbsSum_freeLaplacianMatrix_le (d L : ℕ) (m : ↥(box d L)) :
    |freeLaplacianMatrix d L m m| +
        ∑ n ∈ Finset.univ.erase m, |freeLaplacianMatrix d L m n| ≤ 2 * (d : ℝ) := by
  have hdiag : freeLaplacianMatrix d L m m = 0 := by
    simp [freeLaplacianMatrix_apply, l1Dist_self]
  rw [hdiag, abs_zero, zero_add]
  have hle_all : ∑ n ∈ Finset.univ.erase m, |freeLaplacianMatrix d L m n| ≤
      ∑ n : ↥(box d L), |freeLaplacianMatrix d L m n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hsum_eq : ∑ n : ↥(box d L), |freeLaplacianMatrix d L m n| =
      ((Finset.univ.filter fun n : ↥(box d L) ↦ l1Dist m.1 n.1 = 1).card : ℝ) := by
    have hterm (n : ↥(box d L)) : |freeLaplacianMatrix d L m n| =
        if l1Dist m.1 n.1 = 1 then (1 : ℝ) else 0 := by
      rw [freeLaplacianMatrix_apply]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole]
  refine hle_all.trans ?_
  rw [hsum_eq]
  have hcard : ((Finset.univ.filter fun n : ↥(box d L) ↦ l1Dist m.1 n.1 = 1).card : ℝ) ≤
      ((2 * d : ℕ) : ℝ) := by
    exact_mod_cast card_l1Dist_eq_one_le d L m
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hcard

private lemma abs_eigenvalue_freeLaplacianMatrix_le (d L : ℕ) (i : ↥(box d L)) :
    |(isHermitian_freeLaplacianMatrix d L).eigenvalues i| ≤ 2 * (d : ℝ) := by
  classical
  let hH := isHermitian_freeLaplacianMatrix d L
  have hv_ne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have h1 := hH.eigenvectorBasis.norm_eq_one i
    rw [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (freeLaplacianMatrix d L))
      (hH.eigenvalues i) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    change (freeLaplacianMatrix d L) *ᵥ ⇑(hH.eigenvectorBasis i) =
      (hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i)
    exact hH.mulVec_eigenvectorBasis i
  obtain ⟨m, hm⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hm
  have htri := abs_add_le (freeLaplacianMatrix d L m m)
    (hH.eigenvalues i - freeLaplacianMatrix d L m m)
  rw [add_sub_cancel] at htri
  have hhm : |hH.eigenvalues i - freeLaplacianMatrix d L m m| ≤
      ∑ n ∈ Finset.univ.erase m, |freeLaplacianMatrix d L m n| := by
    simpa only [Real.norm_eq_abs] using hm
  have hsum : |freeLaplacianMatrix d L m m| + |hH.eigenvalues i - freeLaplacianMatrix d L m m| ≤
      |freeLaplacianMatrix d L m m| +
        ∑ n ∈ Finset.univ.erase m, |freeLaplacianMatrix d L m n| := by
    gcongr
  exact htri.trans (hsum.trans (rowAbsSum_freeLaplacianMatrix_le d L m))

/-- Euclidean operator norm bound on the finite-box free discrete Laplacian:
`‖H_0|_{Λ_L}‖ ≤ 2d`. -/
theorem l2_opNorm_freeLaplacianMatrix_le (d L : ℕ) :
    ‖freeLaplacianMatrix d L‖ ≤ 2 * (d : ℝ) := by
  classical
  let hH := isHermitian_freeLaplacianMatrix d L
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_eigenvalue_freeLaplacianMatrix_le d L i

/-- Weyl's perturbation bound between the finite-box Hamiltonian `H_L` and the diagonal potential
`V|_{Λ_L}`: `|λ_j(H_L) - λ_j(V|_{Λ_L})| ≤ 2d`. -/
theorem abs_eigenvalues₀_hamiltonian_sub_potential_le (d L : ℕ) (α : ℝ)
    (ω : (Fin d → ℤ) → ℝ) (j : Fin (Fintype.card ↥(box d L))) :
    |(isHermitian_hamiltonianMatrix d L α ω).eigenvalues₀ j -
        (isHermitian_potentialMatrix d L α ω).eigenvalues₀ j| ≤ 2 * (d : ℝ) := by
  have hweyl := (isHermitian_hamiltonianMatrix d L α ω).abs_eigenvalues₀_sub_le_norm
    (isHermitian_potentialMatrix d L α ω) j
  have hdiff : hamiltonianMatrix d L α ω - potentialMatrix d L α ω =
      freeLaplacianMatrix d L := by
    rw [hamiltonianMatrix_def, add_sub_cancel_right]
  rw [hdiff] at hweyl
  exact hweyl.trans (l2_opNorm_freeLaplacianMatrix_le d L)

/-- Weyl's perturbation bound for the `ℓ^∞`-bracket Hamiltonian `H_{L,∞}` and `V_∞|_{Λ_L}`:
`|λ_j(H_{L,∞}) - λ_j(V_∞|_{Λ_L})| ≤ 2d`. -/
theorem abs_eigenvalues₀_hamiltonianInf_sub_potentialInf_le (d L : ℕ) (α : ℝ)
    (ω : (Fin d → ℤ) → ℝ) (j : Fin (Fintype.card ↥(box d L))) :
    |(isHermitian_hamiltonianMatrixInf d L α ω).eigenvalues₀ j -
        (isHermitian_potentialMatrixInf d L α ω).eigenvalues₀ j| ≤ 2 * (d : ℝ) := by
  have hweyl := (isHermitian_hamiltonianMatrixInf d L α ω).abs_eigenvalues₀_sub_le_norm
    (isHermitian_potentialMatrixInf d L α ω) j
  have hdiff : hamiltonianMatrixInf d L α ω - potentialMatrixInf d L α ω =
      freeLaplacianMatrix d L := by
    rw [hamiltonianMatrixInf_def, add_sub_cancel_right]
  rw [hdiff] at hweyl
  exact hweyl.trans (l2_opNorm_freeLaplacianMatrix_le d L)

private lemma multiset_map_eigenvalues₀_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hD : (Matrix.diagonal v).IsHermitian) :
    Multiset.map hD.eigenvalues₀ Finset.univ.val = Multiset.map v Finset.univ.val := by
  have hroots : (Matrix.diagonal v).charpoly.roots = Multiset.map v Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hspec := hD.roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hspec
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hspec.symm

private lemma card_eigenvalues₀_diagonal_mem {d L : ℕ} (v : ↥(box d L) → ℝ)
    (hD : (Matrix.diagonal v).IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    #{j : Fin (Fintype.card ↥(box d L)) | P (hD.eigenvalues₀ j)} =
      #{n : ↥(box d L) | P (v n)} := by
  have hmult : Multiset.map hD.eigenvalues₀ Finset.univ.val = Multiset.map v Finset.univ.val :=
    multiset_map_eigenvalues₀_diagonal v hD
  have hfilt := congrArg (Multiset.card ∘ Multiset.filter P) hmult
  simp only [Function.comp_apply, Multiset.filter_map, Multiset.card_map] at hfilt
  simpa only [Finset.card_def, Finset.filter_val] using hfilt

private lemma card_coe_box_filter_eq {d L : ℕ} (g : (Fin d → ℤ) → ℝ) (P : ℝ → Prop)
    [DecidablePred P] :
    #{n : ↥(box d L) | P (g n.1)} = #{n ∈ box d L | P (g n)} := by
  let S₁ : Finset ↥(box d L) := Finset.univ.filter fun n ↦ P (g n.1)
  let S₂ : Finset (Fin d → ℤ) := (box d L).filter fun n ↦ P (g n)
  have himg : S₁.image Subtype.val = S₂ := by
    ext x
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, hp, hax⟩ ↦ hax ▸ ⟨ha, hp⟩, fun ⟨ha, hp⟩ ↦ ⟨x, ha, hp, rfl⟩⟩
  change S₁.card = S₂.card
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Multiplicity count of eigenvalues of `potentialMatrix d L α ω` satisfying predicate `P`. -/
theorem card_eigenvalues₀_potentialMatrix_mem (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    #{j : Fin (Fintype.card ↥(box d L)) |
        P ((isHermitian_potentialMatrix d L α ω).eigenvalues₀ j)} =
      #{n ∈ box d L | P (potentialVal α ω n)} := by
  have heq := card_eigenvalues₀_diagonal_mem
    (fun n : ↥(box d L) ↦ potentialVal α ω n.1)
    (by rw [← potentialMatrix_def]; exact isHermitian_potentialMatrix d L α ω) P
  refine Eq.trans ?_ (heq.trans (card_coe_box_filter_eq (potentialVal α ω) P))
  rfl

/-- Multiplicity count of eigenvalues of `potentialMatrixInf d L α ω` satisfying predicate `P`. -/
theorem card_eigenvalues₀_potentialMatrixInf_mem (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    #{j : Fin (Fintype.card ↥(box d L)) |
        P ((isHermitian_potentialMatrixInf d L α ω).eigenvalues₀ j)} =
      #{n ∈ box d L | P (potentialValInf α ω n)} := by
  have heq := card_eigenvalues₀_diagonal_mem
    (fun n : ↥(box d L) ↦ potentialValInf α ω n.1)
    (by rw [← potentialMatrixInf_def]; exact isHermitian_potentialMatrixInf d L α ω) P
  refine Eq.trans ?_ (heq.trans (card_coe_box_filter_eq (potentialValInf α ω) P))
  rfl

private lemma diagonal_eigenvalues₀_zero_le_iff {d L : ℕ} (v : ↥(box d L) → ℝ)
    (hD : (Matrix.diagonal v).IsHermitian) (x : ℝ) :
    hD.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ x ↔ ∀ n : ↥(box d L), v n ≤ x := by
  have hmult : Multiset.map hD.eigenvalues₀ Finset.univ.val = Multiset.map v Finset.univ.val :=
    multiset_map_eigenvalues₀_diagonal v hD
  constructor
  · intro h0 n
    have hmem : v n ∈ Multiset.map hD.eigenvalues₀ Finset.univ.val := by
      rw [hmult]
      exact Multiset.mem_map.mpr ⟨n, Finset.mem_univ n, rfl⟩
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    rw [← hj]
    exact (hD.eigenvalues₀_antitone (Fin.zero_le j)).trans h0
  · intro hle
    have hmem : hD.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∈ Multiset.map v Finset.univ.val := by
      rw [← hmult]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨n, -, hn⟩ := Multiset.mem_map.mp hmem
    rw [← hn]
    exact hle n

/-- Characterization of `λ_0(V|_{Λ_L}) ≤ x` as a uniform bound on `box d L`. -/
theorem eigenvalues₀_potentialMatrix_zero_le_iff (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ)
    (x : ℝ) :
    (isHermitian_potentialMatrix d L α ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ x ↔
      ∀ n ∈ box d L, potentialVal α ω n ≤ x := by
  have hiff := diagonal_eigenvalues₀_zero_le_iff
    (fun n : ↥(box d L) ↦ potentialVal α ω n.1)
    (by rw [← potentialMatrix_def]; exact isHermitian_potentialMatrix d L α ω) x
  have hleft : (isHermitian_potentialMatrix d L α ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ x ↔
      ∀ n : ↥(box d L), potentialVal α ω n.1 ≤ x :=
    hiff
  rw [hleft]
  exact ⟨fun h n hn ↦ h ⟨n, hn⟩, fun h n ↦ h n.1 n.2⟩

/-- Characterization of `λ_0(V_∞|_{Λ_L}) ≤ x` as a uniform bound on `box d L`. -/
theorem eigenvalues₀_potentialMatrixInf_zero_le_iff (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ)
    (x : ℝ) :
    (isHermitian_potentialMatrixInf d L α ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ x ↔
      ∀ n ∈ box d L, potentialValInf α ω n ≤ x := by
  have hiff := diagonal_eigenvalues₀_zero_le_iff
    (fun n : ↥(box d L) ↦ potentialValInf α ω n.1)
    (by rw [← potentialMatrixInf_def]; exact isHermitian_potentialMatrixInf d L α ω) x
  have hleft : (isHermitian_potentialMatrixInf d L α ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ x ↔
      ∀ n : ↥(box d L), potentialValInf α ω n.1 ≤ x :=
    hiff
  rw [hleft]
  exact ⟨fun h n hn ↦ h ⟨n, hn⟩, fun h n ↦ h n.1 n.2⟩

end Matrices

/-! ### 4. Empirical spectral measures, assumptions, and point processes -/

section SpectralAndAssumptions

/-- Empirical spectral measure `μ_L^ω` of the finite-box Hamiltonian `H_L`. -/
def empiricalSpectralMeasure (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    ProbabilityMeasure ℝ :=
  (hamiltonianMatrix d L α ω).spectralMeasure (isHermitian_hamiltonianMatrix d L α ω)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».empiricalSpectralMeasure`. -/
theorem empiricalSpectralMeasure_def (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    empiricalSpectralMeasure d L α ω =
      (hamiltonianMatrix d L α ω).spectralMeasure (isHermitian_hamiltonianMatrix d L α ω) :=
  rfl

/-- Free empirical spectral measure `μ_L^0` of `freeLaplacianMatrix d L`. -/
def freeEmpiricalSpectralMeasure (d L : ℕ) : ProbabilityMeasure ℝ :=
  (freeLaplacianMatrix d L).spectralMeasure (isHermitian_freeLaplacianMatrix d L)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».freeEmpiricalSpectralMeasure`. -/
theorem freeEmpiricalSpectralMeasure_def (d L : ℕ) :
    freeEmpiricalSpectralMeasure d L =
      (freeLaplacianMatrix d L).spectralMeasure (isHermitian_freeLaplacianMatrix d L) :=
  rfl

/-- Tail-inverse condition `μ([x, ∞)) = 1 / f x` for all `x > 0`. -/
def HasTailInv (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x > 0, μ.real (Set.Ici x) = 1 / f x

/-- Definitional expansion of `Papers.«arxiv-2204.13947».HasTailInv`. -/
theorem hasTailInv_def (μ : Measure ℝ) (f : ℝ → ℝ) :
    HasTailInv μ f ↔ ∀ x > 0, μ.real (Set.Ici x) = 1 / f x :=
  Iff.rfl

/-- Any positive function `f` on `(0, ∞)` satisfying `HasTailInv μ f` is monotone on `(0, ∞)`. -/
theorem monotoneOn_Ioi_of_hasTailInv {μ : Measure ℝ} {f : ℝ → ℝ}
    (htail : HasTailInv μ f) (hf_pos : ∀ x > 0, 0 < f x) : MonotoneOn f (Set.Ioi 0) := by
  intro u hu v hv huv
  have hmu : μ.real (Set.Ici u) = 1 / f u := (hasTailInv_def μ f).mp htail u hu
  have hmv : μ.real (Set.Ici v) = 1 / f v := (hasTailInv_def μ f).mp htail v hv
  have hne : μ (Set.Ici u) ≠ ⊤ := fun htop ↦ by
    rw [Measure.real, htop, ENNReal.toReal_top] at hmu
    linarith [one_div_pos.mpr (hf_pos u hu)]
  have hle : 1 / f v ≤ 1 / f u := by
    rw [← hmv, ← hmu]
    exact ENNReal.toReal_mono hne (measure_mono (Set.Ici_subset_Ici.mpr huv))
  exact (one_div_le_one_div (hf_pos v hv) (hf_pos u hu)).mp hle

/-- Assumption 1 of Kawaai–Maruyama–Nakano on `(f, Γ)`:
positivity on `(0, ∞)`, eventual strict monotonicity, divergence of `f` and `Γ`, `C^1` regularity
on `(0, ∞)`, `f' = o(f)` at `∞`, and boundedness of `f` under shifts of radius `2d`. -/
def Assumption1 (d : ℕ) (f : ℝ → ℝ) (Γ : ℕ → ℝ) : Prop :=
  (∀ x > 0, 0 < f x) ∧
    (∃ R > 0, StrictMonoOn f (Set.Ici R)) ∧
    Filter.Tendsto f Filter.atTop Filter.atTop ∧
    ContDiffOn ℝ 1 f (Set.Ioi 0) ∧
    Filter.Tendsto Γ Filter.atTop Filter.atTop ∧
    (fun x ↦ deriv f x) =o[Filter.atTop] f ∧
    (∃ C > 0, ∀ᶠ x in Filter.atTop, ∀ y, |x - y| ≤ 2 * (d : ℝ) → |f y| ≤ C * |f x|)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».Assumption1`. -/
theorem assumption1_def (d : ℕ) (f : ℝ → ℝ) (Γ : ℕ → ℝ) :
    Assumption1 d f Γ ↔
      (∀ x > 0, 0 < f x) ∧
        (∃ R > 0, StrictMonoOn f (Set.Ici R)) ∧
        Filter.Tendsto f Filter.atTop Filter.atTop ∧
        ContDiffOn ℝ 1 f (Set.Ioi 0) ∧
        Filter.Tendsto Γ Filter.atTop Filter.atTop ∧
        (fun x ↦ deriv f x) =o[Filter.atTop] f ∧
        (∃ C > 0, ∀ᶠ x in Filter.atTop, ∀ y, |x - y| ≤ 2 * (d : ℝ) → |f y| ≤ C * |f x|) :=
  Iff.rfl

/-- Site exceedance probability `p_n^(L)(x) = P(V(n) > 0 ∧ f(V(n)) / Γ_L ≥ x)`. -/
def siteExceedProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (α : ℝ)
    (X : (Fin d → ℤ) → Ω → ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ) (L : ℕ) (n : Fin d → ℤ) (x : ℝ) : ℝ :=
  P.real {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
    x ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L}

/-- Definitional expansion of `Papers.«arxiv-2204.13947».siteExceedProb`. -/
theorem siteExceedProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (α : ℝ)
    (X : (Fin d → ℤ) → Ω → ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ) (L : ℕ) (n : Fin d → ℤ) (x : ℝ) :
    siteExceedProb P α X f Γ L n x =
      P.real {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
        x ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} :=
  rfl

/-- Assumption 2 of Kawaai–Maruyama–Nakano: `∑_{n ∈ Λ_L} p_n^(L)(x) → 1 / x` as `L → ∞` for every
`x > 0`. -/
def Assumption2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (α : ℝ)
    (X : (Fin d → ℤ) → Ω → ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ) : Prop :=
  ∀ x > 0, Filter.Tendsto (fun L ↦ ∑ n ∈ box d L, siteExceedProb P α X f Γ L n x)
    Filter.atTop (𝓝 (1 / x))

/-- Definitional expansion of `Papers.«arxiv-2204.13947».Assumption2`. -/
theorem assumption2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (α : ℝ)
    (X : (Fin d → ℤ) → Ω → ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ) :
    Assumption2 P α X f Γ ↔
      ∀ x > 0, Filter.Tendsto (fun L ↦ ∑ n ∈ box d L, siteExceedProb P α X f Γ L n x)
        Filter.atTop (𝓝 (1 / x)) :=
  Iff.rfl

end SpectralAndAssumptions

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `ω ↦ potentialMatrix d L α (fun m ↦ X m ω)` when each `X m` is
measurable. -/
theorem measurable_potentialMatrix {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ potentialMatrix d L α (fun m ↦ X m ω)) := by
  refine Measurable.of_eval_matrix _ fun m n ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [potentialMatrix_def, Matrix.diagonal_apply_eq, potentialVal_def]
    exact (hX m.1).div_const _
  · simp only [potentialMatrix_def, Matrix.diagonal_apply_ne _ hmn]
    exact measurable_const

/-- Measurability of `ω ↦ potentialMatrixInf d L α (fun m ↦ X m ω)` when each `X m` is
measurable. -/
theorem measurable_potentialMatrixInf {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ potentialMatrixInf d L α (fun m ↦ X m ω)) := by
  refine Measurable.of_eval_matrix _ fun m n ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [potentialMatrixInf_def, Matrix.diagonal_apply_eq, potentialValInf_def]
    exact (hX m.1).div_const _
  · simp only [potentialMatrixInf_def, Matrix.diagonal_apply_ne _ hmn]
    exact measurable_const

/-- Measurability of `ω ↦ hamiltonianMatrix d L α (fun m ↦ X m ω)` when each `X m` is
measurable. -/
theorem measurable_hamiltonianMatrix {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ hamiltonianMatrix d L α (fun m ↦ X m ω)) := by
  refine Measurable.of_eval_matrix _ fun m n ↦ ?_
  simp only [hamiltonianMatrix_def, Matrix.add_apply]
  exact measurable_const.add
    (((measurable_potentialMatrix α hX).eval_matrix (i := m) (j := n)))

/-- Measurability of `ω ↦ hamiltonianMatrixInf d L α (fun m ↦ X m ω)` when each `X m` is
measurable. -/
theorem measurable_hamiltonianMatrixInf {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ hamiltonianMatrixInf d L α (fun m ↦ X m ω)) := by
  refine Measurable.of_eval_matrix _ fun m n ↦ ?_
  simp only [hamiltonianMatrixInf_def, Matrix.add_apply]
  exact measurable_const.add
    (((measurable_potentialMatrixInf α hX).eval_matrix (i := m) (j := n)))

private lemma measurable_eigenvalues₀_of_measurable {n : Type*} [Fintype n] [DecidableEq n]
    {M : Ω → Matrix n n ℝ} (hM : Measurable M) (hH : ∀ ω, (M ω).IsHermitian) :
    Measurable (fun ω ↦ (hH ω).eigenvalues₀) :=
  (Matrix.measurable_eigenvalues₀ (n := n) (𝕜 := ℝ)).comp
    (f := fun ω ↦ (⟨M ω, hH ω⟩ : {A : Matrix n n ℝ // A.IsHermitian})) hM.subtype_mk

/-- Measurability of the ordered eigenvalues of `hamiltonianMatrix d L α (fun m ↦ X m ω)`. -/
theorem measurable_eigenvalues₀_hamiltonianMatrix {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ (isHermitian_hamiltonianMatrix d L α (fun m ↦ X m ω)).eigenvalues₀) :=
  measurable_eigenvalues₀_of_measurable (measurable_hamiltonianMatrix α hX)
    (fun ω ↦ isHermitian_hamiltonianMatrix d L α (fun m ↦ X m ω))

/-- Measurability of the ordered eigenvalues of `potentialMatrix d L α (fun m ↦ X m ω)`. -/
theorem measurable_eigenvalues₀_potentialMatrix {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ (isHermitian_potentialMatrix d L α (fun m ↦ X m ω)).eigenvalues₀) :=
  measurable_eigenvalues₀_of_measurable (measurable_potentialMatrix α hX)
    (fun ω ↦ isHermitian_potentialMatrix d L α (fun m ↦ X m ω))

/-- Measurability of the ordered eigenvalues of `hamiltonianMatrixInf d L α (fun m ↦ X m ω)`. -/
theorem measurable_eigenvalues₀_hamiltonianMatrixInf {d L : ℕ} (α : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦
      (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀) :=
  measurable_eigenvalues₀_of_measurable (measurable_hamiltonianMatrixInf α hX)
    (fun ω ↦ isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω))

/-- Measurability of the ordered eigenvalues of `potentialMatrixInf d L α (fun m ↦ X m ω)`. -/
theorem measurable_eigenvalues₀_potentialMatrixInf {d L : ℕ} (α : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦
      (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀) :=
  measurable_eigenvalues₀_of_measurable (measurable_potentialMatrixInf α hX)
    (fun ω ↦ isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω))

/-- Measurability of the empirical spectral measure `ω ↦ empiricalSpectralMeasure d L α (X · ω)`. -/
theorem measurable_empiricalSpectralMeasure {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    Measurable (fun ω ↦ empiricalSpectralMeasure d L α (fun m ↦ X m ω)) :=
  (Matrix.measurable_spectralMeasure (n := ↥(box d L)) (𝕜 := ℝ)).comp
    (f := fun ω ↦
      (⟨hamiltonianMatrix d L α (fun m ↦ X m ω),
        isHermitian_hamiltonianMatrix d L α (fun m ↦ X m ω)⟩ :
          {A : Matrix ↥(box d L) ↥(box d L) ℝ // A.IsHermitian}))
    (measurable_hamiltonianMatrix α hX).subtype_mk

end Measurability

section PointProcess

/-- Point process on `(0, ∞)` formed from the positive entries of `E : ι → ℝ` rescaled by
`x ↦ f x / γ`, keeping only atoms where `0 < E i` and `0 < f (E i) / γ`. -/
def rescaledEigPointProcess {ι : Type*} [Fintype ι] (E : ι → ℝ) (f : ℝ → ℝ) (γ : ℝ) :
    LocallyFiniteMeasure (Set.Ioi (0 : ℝ)) :=
  ∑ i : ι,
    if h : 0 < E i ∧ 0 < f (E i) / γ then
      LocallyFiniteMeasure.dirac
        (⟨f (E i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ))
    else 0

/-- Definitional expansion of `Papers.«arxiv-2204.13947».rescaledEigPointProcess`. -/
theorem rescaledEigPointProcess_def {ι : Type*} [Fintype ι] (E : ι → ℝ) (f : ℝ → ℝ) (γ : ℝ) :
    rescaledEigPointProcess E f γ =
      ∑ i : ι,
        if h : 0 < E i ∧ 0 < f (E i) / γ then
          LocallyFiniteMeasure.dirac
            (⟨f (E i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ))
        else 0 :=
  rfl

/-- Rescaled eigenvalue point process `ξ_L = ∑_{j ≥ 1} δ_{f(E_j^H(L)) / Γ_L}` of the finite-box
Hamiltonian `H_L`. -/
def hamiltonianPointProcess (d L : ℕ) (α : ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ)
    (ω : (Fin d → ℤ) → ℝ) : LocallyFiniteMeasure (Set.Ioi (0 : ℝ)) :=
  rescaledEigPointProcess (isHermitian_hamiltonianMatrix d L α ω).eigenvalues₀ f (Γ L)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».hamiltonianPointProcess`. -/
theorem hamiltonianPointProcess_def (d L : ℕ) (α : ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ)
    (ω : (Fin d → ℤ) → ℝ) :
    hamiltonianPointProcess d L α f Γ ω =
      rescaledEigPointProcess (isHermitian_hamiltonianMatrix d L α ω).eigenvalues₀ f (Γ L) :=
  rfl

/-- Rescaled eigenvalue point process `ξ_L^V = ∑_{j ≥ 1} δ_{f(E_j^V(L)) / Γ_L}` of the diagonal
potential operator `V|_{Λ_L}`. -/
def potentialPointProcess (d L : ℕ) (α : ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ)
    (ω : (Fin d → ℤ) → ℝ) : LocallyFiniteMeasure (Set.Ioi (0 : ℝ)) :=
  rescaledEigPointProcess (isHermitian_potentialMatrix d L α ω).eigenvalues₀ f (Γ L)

/-- Definitional expansion of `Papers.«arxiv-2204.13947».potentialPointProcess`. -/
theorem potentialPointProcess_def (d L : ℕ) (α : ℝ) (f : ℝ → ℝ) (Γ : ℕ → ℝ)
    (ω : (Fin d → ℤ) → ℝ) :
    potentialPointProcess d L α f Γ ω =
      rescaledEigPointProcess (isHermitian_potentialMatrix d L α ω).eigenvalues₀ f (Γ L) :=
  rfl

/-- Evaluation of `rescaledEigPointProcess E f γ` on a measurable subset `S ⊆ (0, ∞)` counts the
indices `i` with `0 < E i`, `0 < f (E i) / γ`, and `f (E i) / γ ∈ S`. -/
theorem rescaledEigPointProcess_apply {ι : Type*} [Fintype ι] (E : ι → ℝ) (f : ℝ → ℝ) (γ : ℝ)
    {S : Set (Set.Ioi (0 : ℝ))} (hS : MeasurableSet S) :
    (rescaledEigPointProcess E f γ : Measure (Set.Ioi (0 : ℝ))) S =
      (Nat.card {i : ι // ∃ h : 0 < E i ∧ 0 < f (E i) / γ,
        (⟨f (E i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ)) ∈ S} : ℝ≥0∞) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
    rescaledEigPointProcess_def, LocallyFiniteMeasure.toMeasure_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 0 < E i ∧ 0 < f (E i) / γ
  · rw [dite_eq_left h, LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ hS]
    by_cases hmem : (⟨f (E i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ)) ∈ S
    · have hex : ∃ h' : 0 < E i ∧ 0 < f (E i) / γ,
          (⟨f (E i) / γ, Set.mem_Ioi.mpr h'.2⟩ : Set.Ioi (0 : ℝ)) ∈ S := ⟨h, hmem⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left hex]
      simp
    · have hnex : ¬ ∃ h' : 0 < E i ∧ 0 < f (E i) / γ,
          (⟨f (E i) / γ, Set.mem_Ioi.mpr h'.2⟩ : Set.Ioi (0 : ℝ)) ∈ S := by
        rintro ⟨_, hm⟩; exact hmem hm
      rw [Set.indicator_of_notMem hmem, ite_eq_right hnex]
      simp
  · have hnex : ¬ ∃ h' : 0 < E i ∧ 0 < f (E i) / γ,
        (⟨f (E i) / γ, Set.mem_Ioi.mpr h'.2⟩ : Set.Ioi (0 : ℝ)) ∈ S := by
      rintro ⟨h', _⟩; exact h h'
    rw [dite_eq_right h, ite_eq_right hnex]
    simp

private lemma measurable_rescaledEigPointProcess_apply_fin {ι : Type*} [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] {E : Ω → ι → ℝ} (hE : Measurable E) {f : ℝ → ℝ}
    (hf : Measurable f) (γ : ℝ) :
    Measurable (fun ω ↦ rescaledEigPointProcess (E ω) f γ) := by
  classical
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure, Measure.measurable_measure]
  intro S hS
  have heq : (fun ω ↦
      ((rescaledEigPointProcess (E ω) f γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ))) :
        Measure (Set.Ioi (0 : ℝ))) S) =
      fun ω ↦ ∑ i : ι,
        if h : 0 < E ω i ∧ 0 < f (E ω i) / γ then
          S.indicator (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞)
            ⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩
        else 0 := by
    funext ω
    rw [rescaledEigPointProcess_def, LocallyFiniteMeasure.toMeasure_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ hS]
    · simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hEi : Measurable (fun ω ↦ E ω i) := (measurable_pi_apply i).comp hE
  have hfEi : Measurable (fun ω ↦ f (E ω i) / γ) := (hf.comp hEi).div_const γ
  have hcond : MeasurableSet {ω | 0 < E ω i ∧ 0 < f (E ω i) / γ} :=
    (hEi measurableSet_Ioi).inter (hfEi measurableSet_Ioi)
  have hsub : MeasurableSet
      {ω | ∃ h : 0 < E ω i ∧ 0 < f (E ω i) / γ,
        (⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ)) ∈ S} := by
    have hset_eq : {ω | ∃ h : 0 < E ω i ∧ 0 < f (E ω i) / γ,
        (⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ)) ∈ S} =
        {ω | 0 < E ω i ∧ 0 < f (E ω i) / γ} ∩
          (fun ω ↦ f (E ω i) / γ) ⁻¹' (Subtype.val '' S) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨h, hmem⟩
        exact ⟨h, ⟨⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩, hmem, rfl⟩⟩
      · rintro ⟨h, ⟨y, hyS, hy⟩⟩
        refine ⟨h, ?_⟩
        have hy' : (⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ)) = y :=
          Subtype.ext hy.symm
        exact hy' ▸ hyS
    rw [hset_eq]
    exact hcond.inter
      (hfEi (isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hS))
  have hterm : (fun ω ↦ if h : 0 < E ω i ∧ 0 < f (E ω i) / γ then
        S.indicator (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞)
          ⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩ else 0) =
      fun ω ↦ if ∃ h : 0 < E ω i ∧ 0 < f (E ω i) / γ,
        (⟨f (E ω i) / γ, Set.mem_Ioi.mpr h.2⟩ : Set.Ioi (0 : ℝ)) ∈ S then
          (1 : ℝ≥0∞) else 0 := by
    funext ω
    split_ifs with h₁ h₂ h₂
    · exact Set.indicator_of_mem h₂.choose_spec _
    · exact Set.indicator_of_notMem (fun hm ↦ h₂ ⟨h₁, hm⟩) _
    · exfalso; exact h₁ h₂.choose
    · rfl
  rw [hterm]
  exact Measurable.ite hsub measurable_const measurable_const

/-- Measurability of `ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)` when each `X m`
is measurable and `f` is measurable (e.g. `ContDiffOn ℝ 1 f (Set.Ioi 0)`). -/
theorem measurable_hamiltonianPointProcess {Ω : Type*} [MeasurableSpace Ω] {d L : ℕ} (α : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {f : ℝ → ℝ} (hf : Measurable f) (Γ : ℕ → ℝ) :
    Measurable (fun ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)) :=
  measurable_rescaledEigPointProcess_apply_fin
    (measurable_eigenvalues₀_hamiltonianMatrix α hX) hf (Γ L)

/-- Measurability of `ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)` when each `X m` is
measurable and `f` is measurable. -/
theorem measurable_potentialPointProcess {Ω : Type*} [MeasurableSpace Ω] {d L : ℕ} (α : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {f : ℝ → ℝ} (hf : Measurable f) (Γ : ℕ → ℝ) :
    Measurable (fun ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)) :=
  measurable_rescaledEigPointProcess_apply_fin
    (measurable_eigenvalues₀_potentialMatrix α hX) hf (Γ L)

private def posCutoff (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then f x else 0

private lemma measurable_posCutoff_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) : Measurable (posCutoff f) :=
  ContinuousOn.measurable_piecewise hf continuousOn_const measurableSet_Ioi

private lemma rescaledEigPointProcess_eq_posCutoff {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (f : ℝ → ℝ) (γ : ℝ) :
    rescaledEigPointProcess E f γ = rescaledEigPointProcess E (posCutoff f) γ := by
  classical
  rw [rescaledEigPointProcess_def, rescaledEigPointProcess_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpos : 0 < E i
  · have hfeq : posCutoff f (E i) = f (E i) := ite_eq_left hpos
    simp [hpos, hfeq]
  · simp [hpos]

/-- Measurability of `ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)` when each `X m`
is measurable and `f` is continuous on `(0, ∞)` (such as under `Assumption1`). -/
theorem measurable_hamiltonianPointProcess_of_continuousOn_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) (Γ : ℕ → ℝ) :
    Measurable (fun ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)) := by
  have hfun : (fun ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)) =
      fun ω ↦ hamiltonianPointProcess d L α (posCutoff f) Γ (fun m ↦ X m ω) := by
    funext ω
    rw [hamiltonianPointProcess_def, hamiltonianPointProcess_def,
      rescaledEigPointProcess_eq_posCutoff]
  rw [hfun]
  exact measurable_hamiltonianPointProcess α hX (measurable_posCutoff_of_continuousOn_Ioi hf) Γ

/-- Measurability of `ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)` when each `X m` is
measurable and `f` is continuous on `(0, ∞)` (such as under `Assumption1`). -/
theorem measurable_potentialPointProcess_of_continuousOn_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {d L : ℕ} (α : ℝ) {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) (Γ : ℕ → ℝ) :
    Measurable (fun ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)) := by
  have hfun : (fun ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)) =
      fun ω ↦ potentialPointProcess d L α (posCutoff f) Γ (fun m ↦ X m ω) := by
    funext ω
    rw [potentialPointProcess_def, potentialPointProcess_def,
      rescaledEigPointProcess_eq_posCutoff]
  rw [hfun]
  exact measurable_potentialPointProcess α hX (measurable_posCutoff_of_continuousOn_Ioi hf) Γ

/-- Canonical intensity measure `ν` on `(0, ∞)` with density `x ↦ 1 / x^2`, satisfying
`ν([x, ∞)) = 1 / x` for every `x > 0`. -/
def intensityNu : Measure (Set.Ioi (0 : ℝ)) :=
  Measure.comap Subtype.val
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (1 / x ^ 2)))

/-- Definitional expansion of `Papers.«arxiv-2204.13947».intensityNu`. -/
theorem intensityNu_def :
    intensityNu =
      Measure.comap Subtype.val
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (1 / x ^ 2))) :=
  rfl

private lemma setLIntegral_inv_sq_Ici {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Set.Ici x, ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (1 / x) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((-2 : ℝ))) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have hint_eval : ∫ t in Set.Ioi x, t ^ ((-2 : ℝ)) = 1 / x := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hx]
    norm_num
    rw [Real.rpow_neg_one]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] fun t : ℝ ↦ t ^ ((-2 : ℝ)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      Real.rpow_nonneg (hx.trans ht).le _
  have hlint : ∫⁻ t in Set.Ioi x, ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (1 / x) := by
    calc
      ∫⁻ t in Set.Ioi x, ENNReal.ofReal (1 / t ^ 2)
        = ∫⁻ t in Set.Ioi x, ENNReal.ofReal (t ^ ((-2 : ℝ))) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            have ht0 : 0 < t := hx.trans ht
            rw [Real.rpow_neg ht0.le, Real.rpow_two, one_div]
      _ = ENNReal.ofReal (∫ t in Set.Ioi x, t ^ ((-2 : ℝ))) :=
            (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
      _ = ENNReal.ofReal (1 / x) := by rw [hint_eval]
  rw [← hlint]
  exact MeasureTheory.setLIntegral_congr MeasureTheory.Ioi_ae_eq_Ici.symm

/-- Local finiteness of `intensityNu` on `Set.Ioi (0 : ℝ)`. -/
instance isLocallyFiniteMeasure_intensityNu : IsLocallyFiniteMeasure intensityNu := by
  refine ⟨fun x ↦ ?_⟩
  let a : ℝ := (x : ℝ) / 2
  have ha : 0 < a := half_pos x.2
  let s : Set (Set.Ioi (0 : ℝ)) := {t : Set.Ioi (0 : ℝ) | a < (t : ℝ)}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_subtype_val
  have hxs : x ∈ s := half_lt_self x.2
  refine ⟨s, hs_open.mem_nhds hxs, ?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hsub : s ⊆ {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ)} := fun _ ht ↦
    Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp ht))
  have hIci_meas : MeasurableSet {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ)} :=
    measurableSet_le measurable_const continuous_subtype_val.measurable
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ)} =
      Set.Ici a := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Ici]
    exact ⟨fun ⟨b, _, hb, hby⟩ ↦ hby ▸ hb, fun hy ↦ ⟨y, ha.trans_le hy, hy, rfl⟩⟩
  have hlt : intensityNu {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ)} < ⊤ := by
    rw [intensityNu_def, Measure.comap_apply _ Subtype.val_injective
      (fun u hu ↦ hemb.measurableSet_image.mpr hu) _ hIci_meas, himg,
      withDensity_apply _ measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.mpr ha),
      setLIntegral_inv_sq_Ici ha]
    exact ENNReal.ofReal_lt_top
  exact (measure_mono hsub).trans_lt hlt

/-- Tail measure `ν([x, ∞)) = 1 / x` for every `x > 0`. -/
theorem intensityNu_Ici {x : ℝ} (hx : 0 < x) :
    intensityNu {t : Set.Ioi (0 : ℝ) | x ≤ (t : ℝ)} = ENNReal.ofReal (1 / x) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hs_meas : MeasurableSet {t : Set.Ioi (0 : ℝ) | x ≤ (t : ℝ)} :=
    measurableSet_le measurable_const continuous_subtype_val.measurable
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' {t : Set.Ioi (0 : ℝ) | x ≤ (t : ℝ)} =
      Set.Ici x := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Ici]
    exact ⟨fun ⟨a, _, ha, hay⟩ ↦ hay ▸ ha, fun hy ↦ ⟨y, hx.trans_le hy, hy, rfl⟩⟩
  rw [intensityNu_def, Measure.comap_apply _ Subtype.val_injective
    (fun s hs ↦ hemb.measurableSet_image.mpr hs) _ hs_meas, himg,
    withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.mpr hx)]
  exact setLIntegral_inv_sq_Ici hx

/-- Interval measure `ν([a, b)) = 1 / a - 1 / b` for `0 < a ≤ b`. -/
theorem intensityNu_Ico {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    intensityNu {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ) ∧ (t : ℝ) < b} =
      ENNReal.ofReal (1 / a - 1 / b) := by
  have hb : 0 < b := ha.trans_le hab
  let Sa : Set (Set.Ioi (0 : ℝ)) := {t | a ≤ (t : ℝ)}
  let Sb : Set (Set.Ioi (0 : ℝ)) := {t | b ≤ (t : ℝ)}
  let Sab : Set (Set.Ioi (0 : ℝ)) := {t | a ≤ (t : ℝ) ∧ (t : ℝ) < b}
  have hSb_sub : Sb ⊆ Sa := fun t ht ↦ hab.trans ht
  have hSa_eq : Sa = Sab ∪ Sb := by
    ext t
    simp only [Sa, Sab, Sb, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ (lt_or_ge (t : ℝ) b).imp (fun hlt ↦ ⟨h, hlt⟩) id,
      fun h ↦ h.elim And.left (hab.trans ·)⟩
  have hdisj : Disjoint Sab Sb := Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht2 ht1.2
  have hSb_meas : MeasurableSet Sb :=
    measurableSet_le measurable_const continuous_subtype_val.measurable
  have hSab_meas : MeasurableSet Sab :=
    (measurableSet_le measurable_const continuous_subtype_val.measurable).inter
      (measurableSet_lt continuous_subtype_val.measurable measurable_const)
  have hadd : intensityNu Sa = intensityNu Sab + intensityNu Sb := by
    rw [hSa_eq]
    exact measure_union hdisj hSb_meas
  have hSb_ne_top : intensityNu Sb ≠ ⊤ := by
    rw [show Sb = {t : Set.Ioi (0 : ℝ) | b ≤ (t : ℝ)} from rfl, intensityNu_Ici hb]
    exact ENNReal.ofReal_ne_top
  have hsub : intensityNu Sab = intensityNu Sa - intensityNu Sb :=
    (ENNReal.eq_sub_of_add_eq hSb_ne_top hadd.symm)
  rw [show {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ) ∧ (t : ℝ) < b} = Sab from rfl, hsub,
    show Sa = {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ)} from rfl,
    show Sb = {t : Set.Ioi (0 : ℝ) | b ≤ (t : ℝ)} from rfl,
    intensityNu_Ici ha, intensityNu_Ici hb,
    ← ENNReal.ofReal_sub _ (one_div_nonneg.mpr hb.le)]

/-- Atomlessness of `intensityNu`: every singleton has measure zero. -/
theorem intensityNu_singleton_zero (t : Set.Ioi (0 : ℝ)) : intensityNu {t} = 0 := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' {t} = {(t : ℝ)} := by simp
  rw [intensityNu_def, Measure.comap_apply _ Subtype.val_injective
    (fun s hs ↦ hemb.measurableSet_image.mpr hs) _ (measurableSet_singleton t),
    himg, withDensity_apply _ (measurableSet_singleton (t : ℝ))]
  exact setLIntegral_measure_zero _ _ (by simp)

/-- Pushing `intensityNu` forward from `(0, ∞)` to `ℝ` assigns infinite measure to `[0, 1]`, so
`intensityNu.map Subtype.val` is not a locally finite measure on `ℝ` (justifying `(0, ∞)` as the
locally compact state space for `poissonPointProcessNu` in Theorem 2). -/
theorem not_isLocallyFiniteMeasure_map_intensityNu_real :
    ¬ IsLocallyFiniteMeasure (intensityNu.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
  intro hLF
  let νR : Measure ℝ := intensityNu.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  have hfin : νR (Set.Icc 0 1) < ⊤ := isCompact_Icc.measure_lt_top
  let M : ℝ := (νR (Set.Icc 0 1)).toReal + 2
  let a : ℝ := 1 / (M + 1)
  have hM_nn : 0 ≤ (νR (Set.Icc 0 1)).toReal := ENNReal.toReal_nonneg
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 := div_le_one_of_le₀ (by dsimp only [M]; linarith) (by positivity)
  have hsub : {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ) ∧ (t : ℝ) < 1} ⊆
      (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 1 :=
    fun t ht ↦ ⟨ha_pos.le.trans ht.1, ht.2.le⟩
  have hmap : νR (Set.Icc 0 1) =
      intensityNu ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 1) :=
    Measure.map_apply continuous_subtype_val.measurable measurableSet_Icc
  have hle : ENNReal.ofReal (1 / a - 1 / 1) ≤ νR (Set.Icc 0 1) := by
    rw [← intensityNu_Ico ha_pos ha_le, hmap]
    exact measure_mono hsub
  have hval : 1 / a - 1 / 1 = M := by
    dsimp only [a]
    field_simp [(show M + 1 ≠ 0 by positivity)]
    ring
  rw [hval] at hle
  have hlt : νR (Set.Icc 0 1) < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp only [M]; linarith)
  exact not_lt_of_ge hle hlt

end PointProcess

section Existence

/-- Existence of an i.i.d. real-valued random field `{X n}` indexed by `ℤ^d` whose common marginal
distribution satisfies `HasTailInv (P.map (X 0)) f`, given `f` positive on `(0, ∞)`, monotone and
continuous on `[0, ∞)` with `f 0 = 1` and `f x → ∞` as `x → ∞`. -/
theorem exists_iid_of_tailInv (d : ℕ) {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_zero : f 0 = 1)
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin d → ℤ) → Ω → ℝ),
      (∀ n, Measurable (X n)) ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) ∧
      HasTailInv (P.map (X 0)) f := by
  have hf_ge_one : ∀ x ≥ 0, 1 ≤ f x := fun x hx ↦ by
    rw [← hf_zero]
    exact hf_mono Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  have hf_max_pos : ∀ x : ℝ, 0 < f (max x 0) := fun x ↦
    zero_lt_one.trans_le (hf_ge_one (max x 0) (le_max_right x 0))
  let Ffun : ℝ → ℝ := fun x ↦ 1 - 1 / f (max x 0)
  have hF_mono : Monotone Ffun := by
    intro x y hxy
    dsimp only [Ffun]
    have hmax : max x 0 ≤ max y 0 := max_le_max hxy le_rfl
    have hfxy : f (max x 0) ≤ f (max y 0) :=
      hf_mono (Set.mem_Ici.mpr (le_max_right x 0)) (Set.mem_Ici.mpr (le_max_right y 0)) hmax
    exact sub_le_sub_left (one_div_le_one_div_of_le (hf_max_pos x) hfxy) 1
  have hF_cont : Continuous Ffun := by
    have hcomp : Continuous (fun x : ℝ ↦ f (max x 0)) :=
      hf_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦
        Set.mem_Ici.mpr (le_max_right x 0)
    exact continuous_const.sub (continuous_const.div hcomp fun x ↦ (hf_max_pos x).ne')
  let F : StieltjesFunction ℝ :=
    { toFun := Ffun
      mono' := hF_mono
      right_continuous' := fun _ ↦ hF_cont.continuousAt.continuousWithinAt }
  have hF_bot : Filter.Tendsto F Filter.atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    change 0 = 1 - 1 / f (max x 0)
    rw [max_eq_right hx, hf_zero, div_one, sub_self]
  have hF_top : Filter.Tendsto F Filter.atTop (𝓝 1) := by
    have hmax_top : Filter.Tendsto (fun x : ℝ ↦ max x 0) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun x ↦ le_max_left x 0) Filter.tendsto_id
    have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / f (max x 0)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hf_top.comp hmax_top)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  let μ : Measure ℝ := F.measure
  have hμ_prob : IsProbabilityMeasure μ := F.isProbabilityMeasure hF_bot hF_top
  have hμ_tail : HasTailInv μ f := by
    intro x hx
    have hmeas : μ (Set.Ici x) = ENNReal.ofReal (1 - Function.leftLim F x) :=
      F.measure_Ici hF_top x
    have hll : Function.leftLim F x = F x := hF_cont.continuousWithinAt.leftLim_eq
    have hFx : F x = 1 - 1 / f x := by
      change 1 - 1 / f (max x 0) = 1 - 1 / f x
      rw [max_eq_left hx.le]
    rw [Measure.real, hmeas, hll, hFx, sub_sub_cancel,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr (hf_pos x hx).le)]
  let Ω := (Fin d → ℤ) → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : Fin d → ℤ ↦ μ)
  let X : (Fin d → ℤ) → Ω → ℝ := fun n ω ↦ ω n
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hX_indep : ProbabilityTheory.iIndepFun X P := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = (S : Set (Fin d → ℤ)).pi sets := by
      ext ω
      dsimp only [Ω]
      simp [X]
    have hpre (i : Fin d → ℤ) (hi : i ∈ S) : P (X i ⁻¹' sets i) = μ (sets i) := by
      rw [← Measure.map_apply (hX_meas i) (hsets i hi)]
      exact DFunLike.congr_fun (Measure.infinitePi_map_eval (fun _ ↦ μ) i) (sets i)
    rw [hinter, Measure.infinitePi_pi _ hsets]
    exact Finset.prod_congr rfl fun i hi ↦ (hpre i hi).symm
  have hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P := fun n ↦
    ⟨(hX_meas n).aemeasurable, (hX_meas 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval (fun _ ↦ μ) n, Measure.infinitePi_map_eval (fun _ ↦ μ) 0]⟩
  have hX_tail : HasTailInv (P.map (X 0)) f := by
    rwa [Measure.infinitePi_map_eval (fun _ ↦ μ) 0]
  exact ⟨Ω, inferInstance, P, inferInstance, X, hX_meas, hX_indep, hX_ident, hX_tail⟩

end Existence

end Papers.arxiv_2204_13947
