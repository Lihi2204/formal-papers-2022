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

public import Papers.arxiv_2208_10527.FibonacciDecomp
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Tight-Binding Chain with Nearest and Next-Nearest Neighbor Hopping

Formalizes the open-boundary tight-binding chain with nearest-neighbor (`t₁`) and
next-nearest-neighbor (`t₂`) hopping.

## Main declarations

- `nnnChainMatrix`, `nnnChainMatrixC`, `nnnChainMatrixC_quadForm`: real and complex Hamiltonian
  matrices and their quadratic form.
- `chainEigenSeq`, `nnnChain_mulVec_eq_smul_iff_chainEigenSeq`: equivalence between eigenvectors
  and boundary-constrained symmetric Tetranacci sequences.
- `boundaryMatrix2`, `boundaryDet`, `nnnChain_eigenspace_linearEquiv_ker_boundaryMatrix2`,
  `nnnChainMatrix_mem_spectrum_iff_boundaryDet_eq_zero`: `2 × 2` boundary determinant spectrum
  characterization.
- `dispersionRel`, `dispersionRelR`, `quantizationLHS`, `planeWaveBoundaryMatrix`,
  `boundaryDet_eq_zero_iff_quantization`, `planeWaveBoundaryMatrix_singular_iff_quantization`:
  bulk dispersion and plane-wave quantization condition.
- `nnnChainMatrix_t1_zero_even_mem_spectrum_iff`, `nnnChainMatrix_t1_zero_odd_mem_spectrum_iff`,
  `nnnChainMatrix_t1_zero_odd_zero_degeneracy`: exact `t₁ = 0` spectrum and multiplicities.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`, Section 4.1, Fig. 1–2,
  eqs. (43)–(53)).

## Formalization Notes

- `Tetranacci.tex:730`, eq. (47) (`equation: Tetranacci recursion nnn chain`) prints `ξ_{j+1}` on
  the left-hand side instead of `ξ_{j+2}`; repaired here with `ξ_{j+2}` and witnessed in
  `Errata.lean`.
-/

public section
namespace Papers.arxiv_2208_10527
open Polynomial
open scoped Matrix

open Matrix (bandedToeplitz_apply_self bandedToeplitz_apply_upper bandedToeplitz_apply_lower
  bandedToeplitz_apply_of_dist_gt) in
private lemma bandedToeplitz2_entry {R : Type*} [CommRing R] (N : ℕ) (a b c : R) (i j : Fin N) :
    Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] i j = (if i = j then c else 0) +
      (if i.1 + 1 = j.1 then b else 0) + (if j.1 + 1 = i.1 then b else 0) +
      (if i.1 + 2 = j.1 then a else 0) + (if j.1 + 2 = i.1 then a else 0) := by
  have fi {k} (hk : k < 2) (m : Fin 2) (e : k = m.1) : (⟨k, hk⟩ : Fin 2) = m := Fin.ext e
  rcases (by omega : i.1 = j.1 ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨
      j.1 + 2 = i.1 ∨ 2 < Int.natAbs ((i.1 : ℤ) - j.1)) with h | h | h | h | h | h <;>
  [ (obtain rfl := Fin.ext h; rw [bandedToeplitz_apply_self]);
    rw [bandedToeplitz_apply_upper _ _ _ (by omega) (by omega), fi (by omega) 0 (by omega)];
    rw [bandedToeplitz_apply_lower _ _ _ (by omega) (by omega), fi (by omega) 0 (by omega)];
    rw [bandedToeplitz_apply_upper _ _ _ (by omega) (by omega), fi (by omega) 1 (by omega)];
    rw [bandedToeplitz_apply_lower _ _ _ (by omega) (by omega), fi (by omega) 1 (by omega)];
    rw [bandedToeplitz_apply_of_dist_gt _ _ _ (by omega)] ] <;>
    simp only [Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (split_ifs <;> first | (exfalso; omega) | ring)
/-- Real `N × N` Hamiltonian matrix `H = M(0, 0)` with onsite `-μ` and hoppings `-t₁, -t₂`. -/
def nnnChainMatrix (N : ℕ) (μ t₁ t₂ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0
theorem nnnChainMatrix_def (N : ℕ) (μ t₁ t₂ : ℝ) : nnnChainMatrix N μ t₁ t₂ =
    boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 := by rw [nnnChainMatrix]
@[simp] theorem nnnChainMatrix_apply (N : ℕ) (μ t₁ t₂ : ℝ) (i j : Fin N) :
    nnnChainMatrix N μ t₁ t₂ i j = (if i = j then -μ else 0) + (if i.1 + 1 = j.1 then -t₁ else 0)
      + (if j.1 + 1 = i.1 then -t₁ else 0) + (if i.1 + 2 = j.1 then -t₂ else 0) +
      (if j.1 + 2 = i.1 then -t₂ else 0) := by
  rw [nnnChainMatrix_def, boundaryPerturbedToeplitz_zero_zero, bandedToeplitz2_entry]
/-- The real tight-binding chain Hamiltonian `nnnChainMatrix N μ t₁ t₂` is symmetric. -/
theorem nnnChainMatrix_isSymm (N : ℕ) (μ t₁ t₂ : ℝ) : (nnnChainMatrix N μ t₁ t₂).IsSymm :=
  nnnChainMatrix_def N μ t₁ t₂ ▸ boundaryPerturbedToeplitz_isSymm N (-t₂) (-t₁) (-μ) 0 0
/-- The real tight-binding chain Hamiltonian `nnnChainMatrix N μ t₁ t₂` is Hermitian. -/
theorem nnnChainMatrix_isHermitian (N : ℕ) (μ t₁ t₂ : ℝ) :
    (nnnChainMatrix N μ t₁ t₂).IsHermitian :=
  by simpa [Matrix.IsHermitian] using (nnnChainMatrix_isSymm N μ t₁ t₂).eq
/-- Complexified `N × N` Hamiltonian matrix of the open tight-binding chain. -/
def nnnChainMatrixC (N : ℕ) (μ t₁ t₂ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (nnnChainMatrix N μ t₁ t₂).map Complex.ofReal
theorem nnnChainMatrixC_def (N : ℕ) (μ t₁ t₂ : ℝ) : nnnChainMatrixC N μ t₁ t₂ =
    (nnnChainMatrix N μ t₁ t₂).map Complex.ofReal := by rw [nnnChainMatrixC]
/-- `nnnChainMatrixC N μ t₁ t₂` coincides with the complex `boundaryPerturbedToeplitz` matrix. -/
theorem nnnChainMatrixC_eq_boundaryPerturbedToeplitz (N : ℕ) (μ t₁ t₂ : ℝ) :
    nnnChainMatrixC N μ t₁ t₂ = boundaryPerturbedToeplitz N (-(t₂ : ℂ)) (-(t₁ : ℂ)) (-(μ : ℂ))
      0 0 := by
  ext i j; rw [nnnChainMatrixC_def, Matrix.map_apply, nnnChainMatrix_apply,
    boundaryPerturbedToeplitz_zero_zero, bandedToeplitz2_entry]
  simp only [Complex.ofReal_add]; split_ifs <;> simp
/-- The complex tight-binding chain Hamiltonian `nnnChainMatrixC N μ t₁ t₂` is Hermitian. -/
theorem nnnChainMatrixC_isHermitian (N : ℕ) (μ t₁ t₂ : ℝ) :
    (nnnChainMatrixC N μ t₁ t₂).IsHermitian := by
  ext i j; simpa [-nnnChainMatrix_apply, nnnChainMatrixC_def] using
    (congrFun (congrFun (nnnChainMatrix_isSymm N μ t₁ t₂).eq j) i).symm
private lemma sum_shift_eq {M : Type*} [AddCommMonoid M] (N k : ℕ) (f : Fin N → Fin N → M) :
    (∑ i : Fin N, ∑ j : Fin N, if i.1 + k = j.1 then f i j else 0) =
      ∑ j : Fin (N - k), f ⟨j.1, by omega⟩ ⟨j.1 + k, by omega⟩ := by
  rw [← Finset.sum_product', ← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩, ⟨j.1 + k, by omega⟩)) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj (Prod.ext_iff.mp h).1)) (fun p hp ↦ ⟨⟨p.1.1, by
      simp at hp; omega⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext (by simp at hp; omega))⟩)
    fun _ _ ↦ rfl
/-- Hermitian quadratic form identity `ψᴴ H ψ` for the complex chain Hamiltonian. -/
theorem nnnChainMatrixC_quadForm (N : ℕ) (μ t₁ t₂ : ℝ) (ψ : Fin N → ℂ) :
    dotProduct (star ψ) (nnnChainMatrixC N μ t₁ t₂ *ᵥ ψ) =
      -(μ : ℂ) * ∑ j : Fin N, star (ψ j) * ψ j - (t₁ : ℂ) * ∑ j : Fin (N - 1),
        (star (ψ ⟨j.1 + 1, by omega⟩) * ψ ⟨j.1, by omega⟩ + star (ψ ⟨j.1, by omega⟩) *
          ψ ⟨j.1 + 1, by omega⟩) - (t₂ : ℂ) * ∑ j : Fin (N - 2), (star (ψ ⟨j.1 + 2, by omega⟩)
        * ψ ⟨j.1, by omega⟩ + star (ψ ⟨j.1, by omega⟩) * ψ ⟨j.1 + 2, by omega⟩) := by
  simp only [dotProduct, Pi.star_apply, nnnChainMatrixC_eq_boundaryPerturbedToeplitz,
    boundaryPerturbedToeplitz_zero_zero, Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
    bandedToeplitz2_entry, add_mul, mul_add, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_add_distrib, mul_left_comm (star _)]
  have hf (k : ℕ) (c : ℂ) := Finset.sum_comm.trans <|
    sum_shift_eq N k fun j i ↦ c * (star (ψ i) * ψ j)
  rw [show (∑ i : Fin N, ∑ j : Fin N, if i = j then -(μ : ℂ) * (star (ψ i) * ψ j) else 0) =
      -(μ : ℂ) * ∑ j : Fin N, star (ψ j) * ψ j by simp [← Finset.mul_sum],
    sum_shift_eq N 1 _, hf 1 _, sum_shift_eq N 2 _, hf 2 _]; simp only [← Finset.mul_sum]; ring
private lemma sum_fin_cond_val {M : Type*} [AddCommMonoid M] {N : ℕ} (p : Prop) [Decidable p]
    (m : ℕ) (hm : p → m < N) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ k : Fin N, P k ↔ p ∧ k.1 = m) (f : Fin N → M) :
    (∑ k : Fin N, if P k then f k else 0) = if h : p then f ⟨m, hm h⟩ else 0 := by
  split_ifs with hp
  · exact (Finset.sum_eq_single ⟨m, hm hp⟩ (fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd
      (Fin.ext ((hP _).mp h).2) hk) (absurd (Finset.mem_univ _))).trans (by simp [hP, hp])
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hP k).mp h).1 hp
/-- Explicit row entry formula for `boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ`. -/
theorem nnnChain_mulVec_apply {R : Type*} [CommRing R] (N : ℕ) (μ t₁ t₂ : R) (ψ : Fin N → R)
    (i : Fin N) : (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ) i =
      -(if h : 2 ≤ i.1 then t₂ * ψ ⟨i.1 - 2, by omega⟩ else 0) - (if h : 1 ≤ i.1 then
        t₁ * ψ ⟨i.1 - 1, by omega⟩ else 0) - μ * ψ i - (if h : i.1 + 1 < N then
        t₁ * ψ ⟨i.1 + 1, h⟩ else 0) - (if h : i.1 + 2 < N then t₂ * ψ ⟨i.1 + 2, h⟩ else 0) := by
  rw [Matrix.mulVec_apply_eq_sum]; simp_rw [boundaryPerturbedToeplitz_zero_zero,
    bandedToeplitz2_entry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [show (∑ k : Fin N, if i = k then -μ * ψ k else 0) = -μ * ψ i by simp,
    sum_fin_cond_val (i.1 + 1 < N) (i.1 + 1) id _ (fun _ ↦ by constructor <;> omega) _,
    sum_fin_cond_val (1 ≤ i.1) (i.1 - 1) (by omega) _ (fun _ ↦ by constructor <;> omega) _,
    sum_fin_cond_val (i.1 + 2 < N) (i.1 + 2) id _ (fun _ ↦ by constructor <;> omega) _,
    sum_fin_cond_val (2 ≤ i.1) (i.1 - 2) (by omega) _ (fun _ ↦ by constructor <;> omega) _]
  split_ifs <;> ring
private lemma mulVec_row_neg {R : Type*} [CommRing R] {N : ℕ} {μ t₁ t₂ E : R} {ψ : Fin N → R}
    (hv : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ) (i : Fin N) :
    (if h : 2 ≤ i.1 then t₂ * ψ ⟨i.1 - 2, by omega⟩ else 0) + (if h : 1 ≤ i.1 then
      t₁ * ψ ⟨i.1 - 1, by omega⟩ else 0) + (E + μ) * ψ i + (if h : i.1 + 1 < N then
      t₁ * ψ ⟨i.1 + 1, h⟩ else 0) + (if h : i.1 + 2 < N then t₂ * ψ ⟨i.1 + 2, h⟩ else 0) = 0 := by
  have hr := congrFun hv i; rw [nnnChain_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hr
  linear_combination -hr
private lemma fin_ap {R : Type*} {N : ℕ} (ψ : Fin N → R) (a b : ℕ) {ha : a < N} (hb : b < N)
    (h : a = b) : ψ ⟨a, ha⟩ = ψ ⟨b, hb⟩ := congrArg ψ (Fin.ext h)
/-- Bulk recurrence relation for an eigenvector at interior indices `2 ≤ j.1`, `j.1 + 2 < N`. -/
theorem nnnChain_mulVec_eq_smul_bulk {R : Type*} [CommRing R] {N : ℕ} {μ t₁ t₂ E : R}
    {ψ : Fin N → R} (hv : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ)
    {j : Fin N} (hj2 : 2 ≤ j.1) (hjN : j.1 + 2 < N) : (E + μ) * ψ j + t₁ * (ψ ⟨j.1 + 1,
      by omega⟩ + ψ ⟨j.1 - 1, by omega⟩) + t₂ * (ψ ⟨j.1 + 2, hjN⟩ + ψ ⟨j.1 - 2, by omega⟩) =
      0 := by
  have hr := mulVec_row_neg hv j; simp only [hj2, show 1 ≤ j.1 by omega,
    show j.1 + 1 < N by omega, hjN, ↓reduceDIte] at hr; linear_combination hr
/-- Left boundary equation at site `0` for `3 ≤ N`. -/
theorem nnnChain_mulVec_eq_smul_bound1 {R : Type*} [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    {μ t₁ t₂ E : R} {ψ : Fin N → R} (hv : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ =
      E • ψ) : (E + μ) * ψ ⟨0, by omega⟩ + t₁ * ψ ⟨1, by omega⟩ + t₂ * ψ ⟨2, by omega⟩ = 0 := by
  have hr := mulVec_row_neg hv ⟨0, by omega⟩
  simp [show 0 + 1 < N by omega, show 0 + 2 < N by omega] at hr; linear_combination hr
/-- Left boundary equation at site `1` for `4 ≤ N`. -/
theorem nnnChain_mulVec_eq_smul_bound2 {R : Type*} [CommRing R] {N : ℕ} (hN : 4 ≤ N)
    {μ t₁ t₂ E : R} {ψ : Fin N → R} (hv : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ =
      E • ψ) : (E + μ) * ψ ⟨1, by omega⟩ + t₁ * (ψ ⟨2, by omega⟩ + ψ ⟨0, by omega⟩) +
      t₂ * ψ ⟨3, by omega⟩ = 0 := by
  have hr := mulVec_row_neg hv ⟨1, by omega⟩
  simp [show 1 + 1 < N by omega, show 1 + 2 < N by omega] at hr; linear_combination hr
/-- Right boundary equation at site `N - 2` for `4 ≤ N`. -/
theorem nnnChain_mulVec_eq_smul_bound3 {R : Type*} [CommRing R] {N : ℕ} (hN : 4 ≤ N)
    {μ t₁ t₂ E : R} {ψ : Fin N → R} (hv : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ =
      E • ψ) : (E + μ) * ψ ⟨N - 2, by omega⟩ + t₁ * (ψ ⟨N - 3, by omega⟩ + ψ ⟨N - 1, by omega⟩) +
      t₂ * ψ ⟨N - 4, by omega⟩ = 0 := by
  have hr := mulVec_row_neg hv ⟨N - 2, by omega⟩; simp only [show 2 ≤ N - 2 by omega,
    show 1 ≤ N - 2 by omega, show N - 2 + 1 < N by omega, show ¬(N - 2 + 2 < N) by omega,
    ↓reduceDIte, fin_ap ψ (N - 2 - 1) (N - 3) (by omega) (by omega), fin_ap ψ (N - 2 + 1)
    (N - 1) (by omega) (by omega), fin_ap ψ (N - 2 - 2) (N - 4) (by omega) (by omega)] at hr
  linear_combination hr
/-- Right boundary equation at site `N - 1` for `3 ≤ N`. -/
theorem nnnChain_mulVec_eq_smul_bound4 {R : Type*} [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    {μ t₁ t₂ E : R} {ψ : Fin N → R} (hv : boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ =
      E • ψ) : (E + μ) * ψ ⟨N - 1, by omega⟩ + t₁ * ψ ⟨N - 2, by omega⟩ +
      t₂ * ψ ⟨N - 3, by omega⟩ = 0 := by
  have hr := mulVec_row_neg hv ⟨N - 1, by omega⟩; simp only [show 2 ≤ N - 1 by omega,
    show 1 ≤ N - 1 by omega, show ¬(N - 1 + 1 < N) by omega, show ¬(N - 1 + 2 < N) by omega,
    ↓reduceDIte, fin_ap ψ (N - 1 - 1) (N - 2) (by omega) (by omega),
    fin_ap ψ (N - 1 - 2) (N - 3) (by omega) (by omega)] at hr; linear_combination hr
/-- Canonical two-sided symmetric Tetranacci extension of `ψ : Fin N → K`. -/
def chainEigenSeq {K : Type*} [Field K] (N : ℕ) (μ t₁ t₂ E : K) (ψ : Fin N → K) (j : ℤ) : K :=
  symTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (if h : 2 ≤ N then (-t₁ / t₂) * ψ ⟨0, by omega⟩ -
    ψ ⟨1, by omega⟩ else if h1 : 1 ≤ N then (-t₁ / t₂) * ψ ⟨0, by omega⟩ else 0)
    0 0 (if h : 1 ≤ N then ψ ⟨0, by omega⟩ else 0) j
theorem chainEigenSeq_def {K : Type*} [Field K] (N : ℕ) (μ t₁ t₂ E : K) (ψ : Fin N → K) :
    chainEigenSeq N μ t₁ t₂ E ψ = symTetranacci (-(E + μ) / t₂) (-t₁ / t₂)
      (if h : 2 ≤ N then (-t₁ / t₂) * ψ ⟨0, by omega⟩ - ψ ⟨1, by omega⟩
       else if h1 : 1 ≤ N then (-t₁ / t₂) * ψ ⟨0, by omega⟩ else 0)
      0 0 (if h : 1 ≤ N then ψ ⟨0, by omega⟩ else 0) :=
  _root_.funext fun _ ↦ by rw [chainEigenSeq]
/-- `chainEigenSeq N μ t₁ t₂ E ψ` satisfies the symmetric Tetranacci recurrence. -/
theorem chainEigenSeq_isSymTetranacci {K : Type*} [Field K] (N : ℕ) (μ t₁ t₂ E : K)
    (ψ : Fin N → K) : IsSymTetranacci (-(E + μ) / t₂) (-t₁ / t₂) (chainEigenSeq N μ t₁ t₂ E ψ) :=
  chainEigenSeq_def N μ t₁ t₂ E ψ ▸ symTetranacci_isSymTetranacci _ _ _ _ _ _
@[simp] theorem chainEigenSeq_neg_one {K : Type*} [Field K] (N : ℕ) (μ t₁ t₂ E : K)
    (ψ : Fin N → K) :
    chainEigenSeq N μ t₁ t₂ E ψ (-1) = 0 := by rw [chainEigenSeq_def, symTetranacci_neg_one]
@[simp] theorem chainEigenSeq_zero {K : Type*} [Field K] (N : ℕ) (μ t₁ t₂ E : K)
    (ψ : Fin N → K) :
    chainEigenSeq N μ t₁ t₂ E ψ 0 = 0 := by rw [chainEigenSeq_def, symTetranacci_zero]
@[simp] theorem chainEigenSeq_one {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) (μ t₁ t₂ E : K)
    (ψ : Fin N → K) : chainEigenSeq N μ t₁ t₂ E ψ 1 = ψ ⟨0, by omega⟩ := by
  rw [chainEigenSeq_def, symTetranacci_one]; simp only [hN, ↓reduceDIte]
@[simp] theorem chainEigenSeq_two_of_two_le {K : Type*} [Field K] {N : ℕ} (hN : 2 ≤ N)
    (μ t₁ t₂ E : K) (ψ : Fin N → K) : chainEigenSeq N μ t₁ t₂ E ψ 2 = ψ ⟨1, by omega⟩ := by
  rw [chainEigenSeq_def, symTetranacci_two]; simp [hN, show 1 ≤ N by omega]
private lemma nnnChain_mulVec_row_sub_smul {K : Type*} [Field K] (N : ℕ) (μ t₁ t₂ E : K)
    (ht₂ : t₂ ≠ 0) (ξ : ℤ → K) (hξ : IsSymTetranacci (-(E + μ) / t₂) (-t₁ / t₂) ξ)
    (hm1 : ξ (-1) = 0) (h0 : ξ 0 = 0) (ψ : Fin N → K) (i : Fin N)
    (hi : ∀ m : Fin N, m.1 ≤ i.1 + 1 → ψ m = ξ ((m.1 : ℤ) + 1)) :
    (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ) i - E * ψ i =
      (if i.1 + 1 < N then 0 else t₁ * ξ ((i.1 : ℤ) + 2)) + (if h : i.1 + 2 < N then
        t₂ * (ξ ((i.1 : ℤ) + 3) - ψ ⟨i.1 + 2, h⟩) else t₂ * ξ ((i.1 : ℤ) + 3)) := by
  have hs := congrArg (t₂ * ·) ((isSymTetranacci_iff _ _ ξ).mp hξ ((i.1 : ℤ) + 1))
  rw [show (i.1 : ℤ) + 1 + 2 = (i.1 : ℤ) + 3 by omega, show (i.1 : ℤ) + 1 - 2 = (i.1 : ℤ) - 1
    by omega, show (i.1 : ℤ) + 1 + 1 = (i.1 : ℤ) + 2 by omega, show (i.1 : ℤ) + 1 - 1 = i.1
    by omega] at hs; field_simp [ht₂] at hs; rw [nnnChain_mulVec_apply, hi i (by omega)]
  have hb {m : ℕ} (hm : m < N) (hle : m ≤ i.1 + 1) (z : ℤ) (hz : (m : ℤ) + 1 = z) :
      ψ ⟨m, hm⟩ = ξ z := hz ▸ hi ⟨m, hm⟩ hle
  rw [show (if h : 2 ≤ i.1 then t₂ * ψ ⟨i.1 - 2, by omega⟩ else 0) = t₂ * ξ ((i.1 : ℤ) - 1) by
      split_ifs <;> [rw [hb (by omega) (by omega) ((i.1 : ℤ) - 1) (by omega)];
        (rcases (by omega : i.1 = 0 ∨ i.1 = 1) with e | e <;> simp [e, hm1, h0])],
    show (if h : 1 ≤ i.1 then t₁ * ψ ⟨i.1 - 1, by omega⟩ else 0) = t₁ * ξ i.1 by split_ifs <;>
      [rw [hb (by omega) (by omega) (i.1 : ℤ) (by omega)]; simp [show i.1 = 0 by omega, h0]],
    show (if h : i.1 + 1 < N then t₁ * ψ ⟨i.1 + 1, h⟩ else 0) = if i.1 + 1 < N then t₁ *
      ξ ((i.1 : ℤ) + 2) else 0 by split_ifs with h <;>
      [rw [hb h (by omega) ((i.1 : ℤ) + 2) (by omega)]; rfl]]
  split_ifs <;> linear_combination -hs
private lemma mulVec_eq_smul_of_symTetranacci {K : Type*} [Field K] {N : ℕ} {μ t₁ t₂ E : K}
    (ht₂ : t₂ ≠ 0) {ξ : ℤ → K} (hξ : IsSymTetranacci (-(E + μ) / t₂) (-t₁ / t₂) ξ)
    (hm1 : ξ (-1) = 0) (h0 : ξ 0 = 0) (hN1 : ξ ((N : ℤ) + 1) = 0) (hN2 : ξ ((N : ℤ) + 2) = 0)
    {ψ : Fin N → K} (hψ : ∀ j : Fin N, ψ j = ξ ((j.1 : ℤ) + 1)) :
    boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ := by
  ext i; rw [Pi.smul_apply, smul_eq_mul, ← sub_eq_zero,
    nnnChain_mulVec_row_sub_smul N μ t₁ t₂ E ht₂ ξ hξ hm1 h0 ψ i fun m _ ↦ hψ m]
  split_ifs with h1 h2 h2 <;> [
    (rw [hψ ⟨i.1 + 2, h2⟩, show ((i.1 + 2 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 3 by omega]; ring);
    (rw [show (i.1 : ℤ) + 3 = (N : ℤ) + 1 by omega, hN1]; ring); omega;
    (rw [show (i.1 : ℤ) + 2 = (N : ℤ) + 1 by omega, show (i.1 : ℤ) + 3 = (N : ℤ) + 2 by omega,
      hN1, hN2]; ring) ]
/-- Exact characterization of eigenvectors via `chainEigenSeq` (`N ≥ 1`, `t₂ ≠ 0`). -/
theorem nnnChain_mulVec_eq_smul_iff_chainEigenSeq {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0) (ψ : Fin N → K) :
    boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ ↔
      (∀ j : Fin N, ψ j = chainEigenSeq N μ t₁ t₂ E ψ ((j.1 : ℤ) + 1)) ∧
        chainEigenSeq N μ t₁ t₂ E ψ ((N : ℤ) + 1) = 0 ∧
        chainEigenSeq N μ t₁ t₂ E ψ ((N : ℤ) + 2) = 0 := by
  let ξ := chainEigenSeq N μ t₁ t₂ E ψ
  refine ⟨fun hv ↦ ?_, fun ⟨hψ, hN1, hN2⟩ ↦ mulVec_eq_smul_of_symTetranacci ht₂
    (chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ) (chainEigenSeq_neg_one N μ t₁ t₂ E ψ)
    (chainEigenSeq_zero N μ t₁ t₂ E ψ) hN1 hN2 hψ⟩
  have hstep (k : ℕ) (hk : k < N) (hi : ∀ m : Fin N, m.1 ≤ k + 1 → ψ m = ξ ((m.1 : ℤ) + 1)) :=
    (nnnChain_mulVec_row_sub_smul N μ t₁ t₂ E ht₂ ξ (chainEigenSeq_isSymTetranacci N μ t₁ t₂ E ψ)
      (chainEigenSeq_neg_one N μ t₁ t₂ E ψ) (chainEigenSeq_zero N μ t₁ t₂ E ψ) ψ ⟨k, hk⟩
      hi).symm.trans (by rw [congrFun hv _, Pi.smul_apply, smul_eq_mul, sub_self])
  have hvals : ∀ k : ℕ, (hk : k < N) → ξ ((k : ℤ) + 1) = ψ ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    intro hk; rcases k with _ | _ | k
    · simpa using chainEigenSeq_one hN μ t₁ t₂ E ψ
    · simpa using chainEigenSeq_two_of_two_le (by omega) μ t₁ t₂ E ψ
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [(show k + 1 < N by omega),
        (show k + 2 < N by omega), (show (k : ℤ) + 3 = (k : ℤ) + 1 + 1 + 1 by omega)] using
        (hstep k (by omega) fun m hm ↦ (ih m.1 (by omega) m.isLt).symm).symm)).resolve_left ht₂)
  have hs (k : ℕ) (hk : k < N) := hstep k hk fun m _ ↦ (hvals m.1 m.isLt).symm
  have hN1 : ξ ((N : ℤ) + 1) = 0 := by
    rcases eq_or_ne N 1 with rfl | _; · dsimp [ξ]; rw [chainEigenSeq_def, symTetranacci_two]; simp
    exact (mul_eq_zero.mp (by simpa [(show N - 2 + 1 < N by omega),
      (show ¬(N - 2 + 2 < N) by omega), (show ((N - 2 : ℕ) : ℤ) + 3 = (N : ℤ) + 1 by omega)] using
      (hs (N - 2) (by omega)).symm)).resolve_left ht₂
  have hN2 : ξ ((N : ℤ) + 2) = 0 := (mul_eq_zero.mp (by simpa [(show ¬(N - 1 + 1 < N) by omega),
      (show ¬(N - 1 + 2 < N) by omega), (show ((N - 1 : ℕ) : ℤ) + 2 = (N : ℤ) + 1 by omega), hN1,
      (show ((N - 1 : ℕ) : ℤ) + 3 = (N : ℤ) + 2 by omega)] using
    (hs (N - 1) (by omega)).symm)).resolve_left ht₂
  exact ⟨fun j ↦ (hvals j.1 j.isLt).symm, hN1, hN2⟩
/-- Exact equivalence between eigenvectors of `M(0, 0)` and symmetric Tetranacci sequences
generated by `gNeg2, g1` (`N ≥ 1`, `t₂ ≠ 0`). -/
theorem nnnChain_mulVec_eq_smul_iff_exists_symTetranacci {K : Type*} [Field K] {N : ℕ}
    (hN : 1 ≤ N) {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0) (ψ : Fin N → K) :
    boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ ↔
      ∃ gNeg2 g1 : K, (∀ j : Fin N, ψ j = symTetranacci (-(E + μ) / t₂) (-t₁ / t₂) gNeg2 0 0 g1
        ((j.1 : ℤ) + 1)) ∧ symTetranacci (-(E + μ) / t₂) (-t₁ / t₂) gNeg2 0 0 g1 ((N : ℤ) + 1) = 0
        ∧ symTetranacci (-(E + μ) / t₂) (-t₁ / t₂) gNeg2 0 0 g1 ((N : ℤ) + 2) = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨gNeg2, g1, hψ, hN1, hN2⟩ ↦ mulVec_eq_smul_of_symTetranacci ht₂
    (symTetranacci_isSymTetranacci _ _ _ _ _ _) (symTetranacci_neg_one _ _ _ _ _ _)
    (symTetranacci_zero _ _ _ _ _ _) hN1 hN2 hψ⟩
  obtain ⟨hψ, hN1, hN2⟩ := (nnnChain_mulVec_eq_smul_iff_chainEigenSeq hN ht₂ ψ).mp hv
  rw [chainEigenSeq_def] at hψ hN1 hN2; exact ⟨_, _, hψ, hN1, hN2⟩
/-- The `2 × 2` open-boundary matrix evaluating `T_{-2}` and `T_1` at sites `N + 1, N + 2`. -/
def boundaryMatrix2 {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![basicTetranacci ζ η (-2) ((N : ℤ) + 1), basicTetranacci ζ η 1 ((N : ℤ) + 1);
     basicTetranacci ζ η (-2) ((N : ℤ) + 2), basicTetranacci ζ η 1 ((N : ℤ) + 2)]
theorem boundaryMatrix2_def {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) : boundaryMatrix2 ζ η N =
    !![basicTetranacci ζ η (-2) ((N : ℤ) + 1), basicTetranacci ζ η 1 ((N : ℤ) + 1);
       basicTetranacci ζ η (-2) ((N : ℤ) + 2), basicTetranacci ζ η 1 ((N : ℤ) + 2)] := by
  rw [boundaryMatrix2]
/-- Determinant of the `2 × 2` open-boundary matrix `boundaryMatrix2`. -/
def boundaryDet {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) : R :=
  basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η 1 ((N : ℤ) + 2) -
    basicTetranacci ζ η (-2) ((N : ℤ) + 2) * basicTetranacci ζ η 1 ((N : ℤ) + 1)
theorem boundaryDet_def {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) : boundaryDet ζ η N =
    basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η 1 ((N : ℤ) + 2) -
      basicTetranacci ζ η (-2) ((N : ℤ) + 2) * basicTetranacci ζ η 1 ((N : ℤ) + 1) := by
  rw [boundaryDet]
@[simp] theorem boundaryMatrix2_det {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) :
    (boundaryMatrix2 ζ η N).det = boundaryDet ζ η N := by
  rw [boundaryMatrix2_def, Matrix.det_fin_two, boundaryDet_def]; simp; ring
/-- Reduction of `boundaryDet` solely to `T_{-2}`. -/
theorem boundaryDet_eq {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) :
    boundaryDet ζ η N = basicTetranacci ζ η (-2) ((N : ℤ) + 2) ^ 2 -
      basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η (-2) ((N : ℤ) + 3) := by
  rw [boundaryDet_def, basicTetranacci_one_eq, basicTetranacci_one_eq, show ((N : ℤ) + 1) + 1 =
    (N : ℤ) + 2 by ring, show ((N : ℤ) + 2) + 1 = (N : ℤ) + 3 by ring]; ring
private lemma mulVec_boundaryMatrix2_eq_zero_iff {R : Type*} [CommRing R] (ζ η : R) (N : ℕ)
    (c : Fin 2 → R) : boundaryMatrix2 ζ η N *ᵥ c = 0 ↔
      symTetranacci ζ η (c 0) 0 0 (c 1) ((N : ℤ) + 1) = 0 ∧
        symTetranacci ζ η (c 0) 0 0 (c 1) ((N : ℤ) + 2) = 0 := by
  rw [_root_.funext_iff, Fin.forall_fin_two]; simp only [Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_two, boundaryMatrix2_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, symTetranacci_eq_sum_basicTetranacci, zero_mul, add_zero,
    mul_comm (c 0), mul_comm (c 1)]
private lemma four_consec_zero_of_mulVec_boundaryMatrix2 {K : Type*} [Field K] {N : ℕ}
    (hN : 1 ≤ N) {ζ η : K} {c : Fin 2 → K} (hker : boundaryMatrix2 ζ η N *ᵥ c = 0)
    (hzero : ∀ j : Fin N, c 0 * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) +
      c 1 * basicTetranacci ζ η 1 ((j.1 : ℤ) + 1) = 0) : c = 0 := by
  let ξ := symTetranacci ζ η (c 0) 0 0 (c 1)
  have hξ (k : ℤ) : ξ k = c 0 * basicTetranacci ζ η (-2) k + c 1 * basicTetranacci ζ η 1 k := by
    dsimp [ξ]; rw [symTetranacci_eq_sum_basicTetranacci]; ring
  have h2 : ξ 2 = 0 := if hN2 : 2 ≤ N then by simpa [hξ] using hzero ⟨1, hN2⟩ else by
    obtain rfl : N = 1 := by omega
    exact ((mulVec_boundaryMatrix2_eq_zero_iff ζ η 1 c).mp hker).1
  have hz := (symTetranacci_isSymTetranacci ζ η (c 0) 0 0 (c 1)).eq_of_eq_four_consec
    (isSymTetranacci_zero ζ η) (-1) fun k ↦ by fin_cases k <;> [(change ξ (-1) = 0; simp [ξ]);
      (change ξ 0 = 0; simp [ξ]); (change ξ 1 = 0; simpa [hξ] using hzero ⟨0, hN⟩); exact h2]
  ext i; fin_cases i <;> [simpa [ξ] using hz (-2); simpa [ξ] using hz 1]
/-- Linear isomorphism between the `E`-eigenspace of `M(0, 0)` and `ker (boundaryMatrix2)`. -/
noncomputable def nnnChain_eigenspace_linearEquiv_ker_boundaryMatrix2 {K : Type*} [Field K]
    {N : ℕ} (hN : 1 ≤ N) (μ t₁ : K) {t₂ : K} (ht₂ : t₂ ≠ 0) (E : K) : Module.End.eigenspace
      (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E ≃ₗ[K]
      LinearMap.ker (Matrix.toLin' (boundaryMatrix2 (-(E + μ) / t₂) (-t₁ / t₂) N)) := by
  let ζ := -(E + μ) / t₂; let η := -t₁ / t₂
  let Φ (c : Fin 2 → K) (j : Fin N) := c 0 * basicTetranacci ζ η (-2) ((j.1 : ℤ) + 1) +
    c 1 * basicTetranacci ζ η 1 ((j.1 : ℤ) + 1)
  let f : LinearMap.ker (Matrix.toLin' (boundaryMatrix2 ζ η N)) →ₗ[K] Module.End.eigenspace
      (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E :=
    { toFun := fun c ↦ ⟨Φ c.1, Module.End.mem_eigenspace_iff.mpr <| by
        have hc := (mulVec_boundaryMatrix2_eq_zero_iff ζ η N c.1).mp <|
          Matrix.toLin'_apply (boundaryMatrix2 ζ η N) c.1 ▸ LinearMap.mem_ker.mp c.2
        exact Matrix.toLin'_apply _ (Φ c.1) ▸ (nnnChain_mulVec_eq_smul_iff_exists_symTetranacci
          hN ht₂ (Φ c.1)).mpr ⟨c.1 0, c.1 1, fun j ↦ by
          rw [symTetranacci_eq_sum_basicTetranacci]; dsimp [Φ]; ring, hc.1, hc.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| _root_.funext fun _ ↦ by dsimp [Φ]; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| _root_.funext fun _ ↦ by dsimp [Φ]; ring }
  refine (LinearEquiv.ofBijective f
    ⟨fun a b hab ↦ Subtype.ext <| sub_eq_zero.mp <| four_consec_zero_of_mulVec_boundaryMatrix2
      hN (Matrix.toLin'_apply (boundaryMatrix2 ζ η N) (a.1 - b.1) ▸ LinearMap.mem_ker.mp
        (Submodule.sub_mem _ a.2 b.2)) fun j ↦ by
      have h := congrFun (congrArg Subtype.val hab) j; dsimp [f, Φ] at h ⊢; linear_combination h,
    fun ⟨ψ, hψ⟩ ↦ by
      obtain ⟨gNeg2, g1, hψ_eq, hN1, hN2⟩ := (nnnChain_mulVec_eq_smul_iff_exists_symTetranacci
        hN ht₂ ψ).mp (by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hψ)
      exact ⟨⟨![gNeg2, g1], LinearMap.mem_ker.mpr <| Matrix.toLin'_apply _ ![gNeg2, g1] ▸
        (mulVec_boundaryMatrix2_eq_zero_iff ζ η N _).mpr ⟨hN1, hN2⟩⟩, Subtype.ext <| _root_.funext
        fun j ↦ by dsimp [f, Φ]; rw [hψ_eq j, symTetranacci_eq_sum_basicTetranacci]; ring⟩⟩).symm
/-- Dimension equality between the `E`-eigenspace of `M(0, 0)` and `ker (boundaryMatrix2)`. -/
theorem nnnChain_eigenspace_finrank_eq {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (μ t₁ : K) {t₂ : K} (ht₂ : t₂ ≠ 0) (E : K) : Module.finrank K (Module.End.eigenspace
      (Matrix.toLin' (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0)) E) =
      Module.finrank K (LinearMap.ker (Matrix.toLin'
        (boundaryMatrix2 (-(E + μ) / t₂) (-t₁ / t₂) N))) :=
  (nnnChain_eigenspace_linearEquiv_ker_boundaryMatrix2 hN μ t₁ ht₂ E).finrank_eq
/-- Exact determinant criterion for `E` to be an eigenvalue of `M(0, 0)` over any field `K`. -/
theorem nnnChain_exists_eigenvector_iff_boundaryDet_eq_zero {K : Type*} [Field K] {N : ℕ}
    (hN : 1 ≤ N) {μ t₁ t₂ E : K} (ht₂ : t₂ ≠ 0) : (∃ ψ : Fin N → K, ψ ≠ 0 ∧
      boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0 *ᵥ ψ = E • ψ) ↔
      boundaryDet (-(E + μ) / t₂) (-t₁ / t₂) N = 0 := by
  let e := nnnChain_eigenspace_linearEquiv_ker_boundaryMatrix2 hN μ t₁ ht₂ E
  rw [← boundaryMatrix2_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨ψ, h0, hv⟩ ↦ ?_, fun ⟨v, h0, hv⟩ ↦ ?_⟩
  · let y := e ⟨ψ, by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv⟩
    exact ⟨y.1, fun he ↦ h0 <| congrArg Subtype.val <| e.map_eq_zero_iff.mp (Subtype.ext he),
      by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using y.2⟩
  · let x := e.symm ⟨v, by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv⟩
    exact ⟨x.1, fun he ↦ h0 <| congrArg Subtype.val <| e.symm.map_eq_zero_iff.mp (Subtype.ext he),
      by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using x.2⟩
/-- Equivalence between `E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂)` and nonzero eigenvectors. -/
theorem nnnChainMatrix_mem_spectrum_iff_exists_eigenvector (N : ℕ) (μ t₁ t₂ E : ℝ) :
    E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂) ↔
      ∃ ψ : Fin N → ℝ, ψ ≠ 0 ∧ nnnChainMatrix N μ t₁ t₂ *ᵥ ψ = E • ψ := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← not_iff_not, not_not, not_exists,
    ← IsUnit.neg_iff (E • 1 - nnnChainMatrix N μ t₁ t₂), neg_sub,
    ← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun hinj ψ ⟨h0, hv⟩ ↦ h0 (hinj (by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hv])),
    fun hk v₁ v₂ hv ↦ by_contra fun hne ↦ hk (v₁ - v₂) ⟨sub_ne_zero.mpr hne, sub_eq_zero.mp <| by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using
        (Matrix.mulVec_sub (nnnChainMatrix N μ t₁ t₂ - E • 1) v₁ v₂).trans (sub_eq_zero.mpr hv)⟩⟩
/-- Spectral determinant criterion for `E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂)`. -/
theorem nnnChainMatrix_mem_spectrum_iff_boundaryDet_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {μ t₁ t₂ E : ℝ} (ht₂ : t₂ ≠ 0) :
    E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂) ↔ boundaryDet (-(E + μ) / t₂) (-t₁ / t₂) N = 0 := by
  rw [nnnChainMatrix_mem_spectrum_iff_exists_eigenvector, nnnChainMatrix_def]
  exact nnnChain_exists_eigenvector_iff_boundaryDet_eq_zero hN ht₂
/-- Complex bulk energy dispersion relation `E(k) = -μ - 2 t₁ cos(k d) - 2 t₂ cos(2 k d)`. -/
noncomputable def dispersionRel (μ t₁ t₂ d k : ℂ) : ℂ :=
  -μ - 2 * t₁ * Complex.cos (k * d) - 2 * t₂ * Complex.cos (2 * k * d)
theorem dispersionRel_def (μ t₁ t₂ d k : ℂ) : dispersionRel μ t₁ t₂ d k =
    -μ - 2 * t₁ * Complex.cos (k * d) - 2 * t₂ * Complex.cos (2 * k * d) := by rw [dispersionRel]
/-- Real bulk energy dispersion relation `E(k) = -μ - 2 t₁ cos(k d) - 2 t₂ cos(2 k d)`. -/
noncomputable def dispersionRelR (μ t₁ t₂ d k : ℝ) : ℝ :=
  -μ - 2 * t₁ * Real.cos (k * d) - 2 * t₂ * Real.cos (2 * k * d)
theorem dispersionRelR_def (μ t₁ t₂ d k : ℝ) : dispersionRelR μ t₁ t₂ d k =
    -μ - 2 * t₁ * Real.cos (k * d) - 2 * t₂ * Real.cos (2 * k * d) := by rw [dispersionRelR]
@[simp] theorem dispersionRel_neg (μ t₁ t₂ d k : ℂ) :
    dispersionRel μ t₁ t₂ d (-k) = dispersionRel μ t₁ t₂ d k := by
  simp only [dispersionRel_def, neg_mul, Complex.cos_neg, show 2 * -k * d = -(2 * k * d) by ring]
@[simp] theorem dispersionRelR_neg (μ t₁ t₂ d k : ℝ) :
    dispersionRelR μ t₁ t₂ d (-k) = dispersionRelR μ t₁ t₂ d k := by
  simp only [dispersionRelR_def, neg_mul, Real.cos_neg, show 2 * -k * d = -(2 * k * d) by ring]
/-- The complex bulk dispersion `dispersionRel` restricts to `dispersionRelR` on real arguments. -/
theorem dispersionRel_ofReal (μ t₁ t₂ d k : ℝ) : (dispersionRelR μ t₁ t₂ d k : ℂ) =
    dispersionRel μ t₁ t₂ d k := by simp [dispersionRelR_def, dispersionRel_def]
/-- Equivalence between `dispersionRel μ t₁ t₂ d k = E` and `S^2 - η S - ζ - 2 = 0`. -/
theorem dispersionRel_eq_iff_quad {μ t₁ t₂ d k E : ℂ} (ht₂ : t₂ ≠ 0) :
    dispersionRel μ t₁ t₂ d k = E ↔ (2 * Complex.cos (k * d)) ^ 2 -
      (-t₁ / t₂) * (2 * Complex.cos (k * d)) - (-(E + μ) / t₂) - 2 = 0 := by
  let c := Complex.cos (k * d)
  rw [dispersionRel_def, mul_assoc (2 : ℂ) k d, Complex.cos_two_mul, ← sub_eq_zero,
    show -μ - 2 * t₁ * c - 2 * t₂ * (2 * c ^ 2 - 1) - E = -t₂ * ((2 * c) ^ 2 -
      (-t₁ / t₂) * (2 * c) - (-(E + μ) / t₂) - 2) by field_simp [ht₂]; ring,
    mul_eq_zero, or_iff_right (neg_ne_zero.mpr ht₂)]
/-- Real version of the dispersion-to-quadratic equivalence. -/
theorem dispersionRelR_eq_iff_quad {μ t₁ t₂ d k E : ℝ} (ht₂ : t₂ ≠ 0) :
    dispersionRelR μ t₁ t₂ d k = E ↔ (2 * Real.cos (k * d)) ^ 2 -
      (-t₁ / t₂) * (2 * Real.cos (k * d)) - (-(E + μ) / t₂) - 2 = 0 := by
  have h := dispersionRel_eq_iff_quad (μ := (μ : ℂ)) (t₁ := (t₁ : ℂ)) (t₂ := (t₂ : ℂ))
    (d := (d : ℂ)) (k := (k : ℂ)) (E := (E : ℂ)) (Complex.ofReal_ne_zero.mpr ht₂)
  rw [← dispersionRel_ofReal] at h; exact_mod_cast h
/-- Exact equivalence for distinct-cosine modes `cos(k₁ d) ≠ cos(k₂ d)` (`t₂ ≠ 0`). -/
theorem dispersionRel_eq_iff_equalEnergy {μ t₁ t₂ d k₁ k₂ : ℂ} (ht₂ : t₂ ≠ 0)
    (hne : Complex.cos (k₁ * d) ≠ Complex.cos (k₂ * d)) :
    dispersionRel μ t₁ t₂ d k₁ = dispersionRel μ t₁ t₂ d k₂ ↔
      Complex.cos (k₁ * d) + Complex.cos (k₂ * d) = -t₁ / (2 * t₂) := by
  let c₁ := Complex.cos (k₁ * d); let c₂ := Complex.cos (k₂ * d)
  rw [← sub_eq_zero, dispersionRel_def, dispersionRel_def, mul_assoc (2 : ℂ) k₁ d,
    mul_assoc (2 : ℂ) k₂ d, Complex.cos_two_mul, Complex.cos_two_mul, show -μ - 2 * t₁ * c₁ -
      2 * t₂ * (2 * c₁ ^ 2 - 1) - (-μ - 2 * t₁ * c₂ - 2 * t₂ * (2 * c₂ ^ 2 - 1)) = -4 * t₂ *
      (c₁ - c₂) * (c₁ + c₂ - (-t₁ / (2 * t₂))) by field_simp [ht₂]; ring, mul_eq_zero,
    or_iff_right (mul_ne_zero (mul_ne_zero (by norm_num) ht₂) (sub_ne_zero.mpr hne)), sub_eq_zero]
/-- Equal-energy constraint `cos(k₁ d) + cos(k₂ d) = -t₁ / (2 t₂)` forces `E(±k₁) = E(±k₂)`. -/
theorem dispersionRel_eq_of_equalEnergy {μ t₁ t₂ d k₁ k₂ : ℂ} (ht₂ : t₂ ≠ 0)
    (heq : Complex.cos (k₁ * d) + Complex.cos (k₂ * d) = -t₁ / (2 * t₂)) :
    dispersionRel μ t₁ t₂ d k₁ = dispersionRel μ t₁ t₂ d (-k₁) ∧
      dispersionRel μ t₁ t₂ d (-k₁) = dispersionRel μ t₁ t₂ d k₂ ∧
      dispersionRel μ t₁ t₂ d k₂ = dispersionRel μ t₁ t₂ d (-k₂) := by
  exact ⟨(dispersionRel_neg _ _ _ _ _).symm, (dispersionRel_neg _ _ _ _ _).trans <|
    if h : Complex.cos (k₁ * d) = Complex.cos (k₂ * d) then by
      simp [dispersionRel_def, mul_assoc (2 : ℂ), Complex.cos_two_mul, h]
    else (dispersionRel_eq_iff_equalEnergy ht₂ h).mpr heq, (dispersionRel_neg _ _ _ _ _).symm⟩
/-- Real equal-energy constraint implication. -/
theorem dispersionRelR_eq_of_equalEnergy {μ t₁ t₂ d k₁ k₂ : ℝ} (ht₂ : t₂ ≠ 0)
    (heq : Real.cos (k₁ * d) + Real.cos (k₂ * d) = -t₁ / (2 * t₂)) :
    dispersionRelR μ t₁ t₂ d k₁ = dispersionRelR μ t₁ t₂ d (-k₁) ∧ dispersionRelR μ t₁ t₂ d (-k₁)
      = dispersionRelR μ t₁ t₂ d k₂ ∧ dispersionRelR μ t₁ t₂ d k₂ =
      dispersionRelR μ t₁ t₂ d (-k₂) := by
  have h := dispersionRel_eq_of_equalEnergy (μ := (μ : ℂ)) (t₁ := (t₁ : ℂ)) (d := (d : ℂ))
    (k₁ := (k₁ : ℂ)) (k₂ := (k₂ : ℂ)) (Complex.ofReal_ne_zero.mpr ht₂) (by exact_mod_cast heq)
  exact ⟨(dispersionRelR_neg _ _ _ _ _).symm, Complex.ofReal_injective <| by
    simpa [dispersionRel_ofReal] using h.2.1, (dispersionRelR_neg _ _ _ _ _).symm⟩
section QuantizationConstraint
open Complex (sin cos exp I I_sq sin_add sin_sub cos_add cos_sub sin_sq_add_cos_sq)
/-- Standing-wave quotient `(sin (k * d * (N + 2)) / sin (k * d))^2`. -/
noncomputable def quantizationLHS (k d : ℂ) (N : ℕ) : ℂ :=
  (sin (k * d * ((N : ℂ) + 2)) / sin (k * d)) ^ 2
theorem quantizationLHS_def (k d : ℂ) (N : ℕ) : quantizationLHS k d N =
    (sin (k * d * ((N : ℂ) + 2)) / sin (k * d)) ^ 2 := by rw [quantizationLHS]
/-- The `4 × 4` plane-wave open-boundary matrix at indices `j ∈ {-1, 0, N + 1, N + 2}`. -/
noncomputable def planeWaveBoundaryMatrix (θ₁ θ₂ : ℂ) (N : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c ↦ (![exp (I * θ₁), exp (-I * θ₁), exp (I * θ₂), exp (-I * θ₂)] c) ^
    (![-1, 0, (N : ℤ) + 1, (N : ℤ) + 2] r)
theorem planeWaveBoundaryMatrix_def (θ₁ θ₂ : ℂ) (N : ℕ) : planeWaveBoundaryMatrix θ₁ θ₂ N =
    Matrix.of fun r c ↦ (![exp (I * θ₁), exp (-I * θ₁), exp (I * θ₂), exp (-I * θ₂)] c) ^
      (![-1, 0, (N : ℤ) + 1, (N : ℤ) + 2] r) := by rw [planeWaveBoundaryMatrix]
private lemma complex_sin_ne_zero_of_two_cos_ne {θ S : ℂ} (hc : 2 * cos θ = S) (h2 : S ≠ 2)
    (hn2 : S ≠ -2) : sin θ ≠ 0 := fun hs ↦ by
  have h := sin_sq_add_cos_sq θ; rw [hs, zero_pow two_ne_zero, zero_add] at h
  rcases mul_eq_zero.mp (show (S - 2) * (S + 2) = 0 by rw [← hc]; linear_combination 4 * h) with
    h1 | h1; exacts [h2 (sub_eq_zero.mp h1), hn2 (eq_neg_of_add_eq_zero_left h1)]
private lemma sin_half_ne_zero_of_two_cos {S₁ S₂ k₁ k₂ d : ℂ} (hne : S₁ ≠ S₂)
    (hc1 : 2 * cos (k₁ * d) = S₁) (hc2 : 2 * cos (k₂ * d) = S₂) :
    sin ((k₁ + k₂) / 2 * d) ≠ 0 ∧ sin ((k₁ - k₂) / 2 * d) ≠ 0 := by
  have hd : S₁ - S₂ = -4 * sin ((k₁ + k₂) / 2 * d) * sin ((k₁ - k₂) / 2 * d) := by
    rw [← hc1, ← hc2, show k₁ * d = (k₁ + k₂) / 2 * d + (k₁ - k₂) / 2 * d by ring,
      show k₂ * d = (k₁ + k₂) / 2 * d - (k₁ - k₂) / 2 * d by ring, cos_add, cos_sub]; ring
  exact ⟨fun h ↦ hne (sub_eq_zero.mp (by rw [hd, h]; ring)),
    fun h ↦ hne (sub_eq_zero.mp (by rw [hd, h]; ring))⟩
/-- Nonvanishing of `sin (k₊ d)` for `S₁ ≠ S₂` where `2 cos(k₁ d) = S₁`, `2 cos(k₂ d) = S₂`. -/
theorem sin_kPlus_ne_zero {S₁ S₂ k₁ k₂ d : ℂ} (hne : S₁ ≠ S₂)
    (hcos1 : 2 * cos (k₁ * d) = S₁) (hcos2 : 2 * cos (k₂ * d) = S₂) :
    sin ((k₁ + k₂) / 2 * d) ≠ 0 := (sin_half_ne_zero_of_two_cos hne hcos1 hcos2).1
/-- Nonvanishing of `sin (k₋ d)` for `S₁ ≠ S₂` where `2 cos(k₁ d) = S₁`, `2 cos(k₂ d) = S₂`. -/
theorem sin_kMinus_ne_zero {S₁ S₂ k₁ k₂ d : ℂ} (hne : S₁ ≠ S₂)
    (hcos1 : 2 * cos (k₁ * d) = S₁) (hcos2 : 2 * cos (k₂ * d) = S₂) :
    sin ((k₁ - k₂) / 2 * d) ≠ 0 := (sin_half_ne_zero_of_two_cos hne hcos1 hcos2).2
/-- Polynomial-trigonometric identity relating `boundaryDet` to standing-wave numerators. -/
theorem boundaryDet_mul_sin_eq_quantization_diff {ζ η S₁ S₂ k₁ k₂ d : ℂ} (N : ℕ)
    (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) (hS1_ne2 : S₁ ≠ 2) (hS1_neg2 : S₁ ≠ -2)
    (hS2_ne2 : S₂ ≠ 2) (hS2_neg2 : S₂ ≠ -2) (hcos1 : 2 * cos (k₁ * d) = S₁)
    (hcos2 : 2 * cos (k₂ * d) = S₂) : let kPlus := (k₁ + k₂) / 2; let kMinus := (k₁ - k₂) / 2
    (S₁ - S₂) ^ 2 * (sin (k₁ * d) * sin (k₂ * d)) * boundaryDet ζ η N =
      4 * (sin (kPlus * d) ^ 2 * sin (kMinus * d * ((N : ℂ) + 2)) ^ 2 -
        sin (kMinus * d) ^ 2 * sin (kPlus * d * ((N : ℂ) + 2)) ^ 2) := by
  intro kPlus kMinus; set θ₁ := k₁ * d; set θ₂ := k₂ * d; let u := kPlus * d; let v := kMinus * d
  let M : ℂ := (N : ℂ) + 2; let s12 := sin θ₁ * sin θ₂; have sc := sin_sq_add_cos_sq
  let A : ℤ → ℂ := fun j ↦ sin θ₁ * sin ((j : ℂ) * θ₂) - sin θ₂ * sin ((j : ℂ) * θ₁)
  have hA (j : ℤ) : (S₁ - S₂) * s12 * basicTetranacci ζ η (-2) j = A j := by
    have hsub := sub_mul_basicTetranacci_neg_two hadd hmul j; rw [← hcos1, ← hcos2] at hsub ⊢
    linear_combination s12 * hsub + sin θ₁ * genFibPoly_two_mul_complex_cos_mul_sin θ₂ j -
      sin θ₂ * genFibPoly_two_mul_complex_cos_mul_sin θ₁ j
  have sp (a b : ℂ) : sin (a + b) * sin (a - b) = sin a ^ 2 - sin b ^ 2 := by
    rw [sin_add, sin_sub]; linear_combination sin a ^ 2 * sc b - sin b ^ 2 * sc a
  have cp (a b : ℂ) : 1 - cos (a + b) * cos (a - b) = sin a ^ 2 + sin b ^ 2 := by
    rw [cos_add, cos_sub]; linear_combination (sin b ^ 2 - 1) * sc a - cos a ^ 2 * sc b
  have h1 (θ : ℂ) : (((N : ℤ) + 1 : ℤ) : ℂ) * θ = M * θ - θ := by push_cast; simp [M]; ring
  have h2 (θ : ℂ) : (((N : ℤ) + 2 : ℤ) : ℂ) * θ = M * θ := by push_cast; simp [M]
  have h3 (θ : ℂ) : (((N : ℤ) + 3 : ℤ) : ℂ) * θ = M * θ + θ := by push_cast; simp [M]; ring
  have eA : A ((N : ℤ) + 2) ^ 2 - A ((N : ℤ) + 1) * A ((N : ℤ) + 3) = 2 * s12 * (s12 *
      (1 - cos (M * θ₁) * cos (M * θ₂)) - sin (M * θ₁) * sin (M * θ₂) *
      (1 - cos θ₁ * cos θ₂)) := by
    dsimp [A]; simp only [h1, h2, h3, sin_sub, sin_add]
    linear_combination -sin θ₁ ^ 2 * sin (M * θ₂) ^ 2 * sc θ₂ -
      sin θ₂ ^ 2 * sin (M * θ₁) ^ 2 * sc θ₁ + s12 ^ 2 * (sc (M * θ₁) + sc (M * θ₂))
  have hu : θ₁ = u + v ∧ θ₂ = u - v := by dsimp [u, v, kPlus, kMinus]; constructor <;> ring
  refine mul_left_cancel₀ (mul_ne_zero (complex_sin_ne_zero_of_two_cos_ne hcos1 hS1_ne2 hS1_neg2)
    (complex_sin_ne_zero_of_two_cos_ne hcos2 hS2_ne2 hS2_neg2)) ?_
  change s12 * ((S₁ - S₂) ^ 2 * s12 * boundaryDet ζ η N) =
    s12 * (4 * (sin u ^ 2 * sin (v * M) ^ 2 - sin v ^ 2 * sin (u * M) ^ 2))
  rw [show s12 * ((S₁ - S₂) ^ 2 * s12 * boundaryDet ζ η N) = A ((N : ℤ) + 2) ^ 2 -
      A ((N : ℤ) + 1) * A ((N : ℤ) + 3) by rw [← hA, ← hA, ← hA, boundaryDet_eq]; ring, eA,
    (by rw [hu.1]; ring : M * θ₁ = M * u + M * v), (by rw [hu.2]; ring : M * θ₂ = M * u - M * v),
    cp, sp, show 1 - cos θ₁ * cos θ₂ = sin u ^ 2 + sin v ^ 2 by rw [hu.1, hu.2, cp],
    mul_comm u M, mul_comm v M]
  have hs12 : s12 = sin u ^ 2 - sin v ^ 2 := by dsimp [s12]; rw [hu.1, hu.2, sp]
  linear_combination 2 * s12 * (sin (M * u) ^ 2 + sin (M * v) ^ 2) * hs12
/-- Exact equivalence between `boundaryDet ζ η N = 0` and the quantization constraint. -/
theorem boundaryDet_eq_zero_iff_quantization {ζ η S₁ S₂ k₁ k₂ d : ℂ} (N : ℕ)
    (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) (hne : S₁ ≠ S₂) (hS1_ne2 : S₁ ≠ 2)
    (hS1_neg2 : S₁ ≠ -2) (hS2_ne2 : S₂ ≠ 2) (hS2_neg2 : S₂ ≠ -2)
    (hcos1 : 2 * cos (k₁ * d) = S₁) (hcos2 : 2 * cos (k₂ * d) = S₂) :
    boundaryDet ζ η N = 0 ↔
      quantizationLHS ((k₁ + k₂) / 2) d N = quantizationLHS ((k₁ - k₂) / 2) d N := by
  have hid := boundaryDet_mul_sin_eq_quantization_diff N hadd hmul hS1_ne2 hS1_neg2 hS2_ne2
    hS2_neg2 hcos1 hcos2; dsimp only at hid
  have hp : (S₁ - S₂) ^ 2 * (sin (k₁ * d) * sin (k₂ * d)) ≠ 0 := mul_ne_zero (pow_ne_zero 2
    (sub_ne_zero.mpr hne)) (mul_ne_zero (complex_sin_ne_zero_of_two_cos_ne hcos1 hS1_ne2 hS1_neg2)
    (complex_sin_ne_zero_of_two_cos_ne hcos2 hS2_ne2 hS2_neg2))
  rw [← mul_eq_zero_iff_left hp, hid, mul_eq_zero, or_iff_right (by norm_num), sub_eq_zero,
    quantizationLHS_def, quantizationLHS_def, div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2
    (sin_kPlus_ne_zero hne hcos1 hcos2)) (pow_ne_zero 2 (sin_kMinus_ne_zero hne hcos1 hcos2))]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
private lemma exp_pair_of_two_cos (θ S : ℂ) (hc : 2 * cos θ = S) :
    exp (I * θ) * exp (-I * θ) = 1 ∧ exp (I * θ) + exp (-I * θ) = S ∧
      exp (-I * θ) - exp (I * θ) = -2 * I * sin θ :=
  ⟨by rw [← Complex.exp_add, show I * θ + -I * θ = 0 by ring, Complex.exp_zero],
   by rw [← hc, Complex.two_cos]; congr 2 <;> ring, by
     have h := Complex.two_sin (x := θ)
     rw [show -θ * I = -I * θ by ring, show θ * I = I * θ by ring] at h
     linear_combination I * h + (exp (-I * θ) - exp (I * θ)) * I_sq⟩
private lemma planeWave_factorization {ζ η S₁ S₂ θ₁ θ₂ : ℂ} (N : ℕ) (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (hcos1 : 2 * cos θ₁ = S₁) (hcos2 : 2 * cos θ₂ = S₂) :
    planeWaveBoundaryMatrix θ₁ θ₂ N =
      (Matrix.of fun r k : Fin 4 ↦ basicTetranacci ζ η ((![-2, -1, 0, 1] : Fin 4 → ℤ) k)
        ((![-1, 0, (N : ℤ) + 1, (N : ℤ) + 2] : Fin 4 → ℤ) r)) *
      (Matrix.of fun k c : Fin 4 ↦ ((![exp (I * θ₁), exp (-I * θ₁), exp (I * θ₂),
        exp (-I * θ₂)] : Fin 4 → ℂ) c) ^ ((![-2, -1, 0, 1] : Fin 4 → ℤ) k)) := by
  obtain ⟨hS1, hS2⟩ := vieta_quad_roots_eval hadd hmul
  obtain ⟨e1m, e1a, _⟩ := exp_pair_of_two_cos θ₁ S₁ hcos1
  obtain ⟨e2m, e2a, _⟩ := exp_pair_of_two_cos θ₂ S₂ hcos2
  have hcol (c : Fin 4) : IsSymTetranacci ζ η (fun j : ℤ ↦ ((![exp (I * θ₁), exp (-I * θ₁),
      exp (I * θ₂), exp (-I * θ₂)] : Fin 4 → ℂ) c) ^ j) := by
    fin_cases c <;> dsimp <;> rw [isSymTetranacci_zpow_iff_quad _ _ _ (Complex.exp_ne_zero _)] <;>
    first | (rw [← eq_inv_of_mul_eq_one_right e1m, e1a]; exact hS1) |
      (rw [← eq_inv_of_mul_eq_one_left e1m, add_comm, e1a]; exact hS1) |
      (rw [← eq_inv_of_mul_eq_one_right e2m, e2a]; exact hS2) |
      (rw [← eq_inv_of_mul_eq_one_left e2m, add_comm, e2a]; exact hS2)
  ext r c; rw [planeWaveBoundaryMatrix_def, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four]
  have heq := (hcol c).eq_sum_basicTetranacci ((![-1, 0, (N : ℤ) + 1, (N : ℤ) + 2] : Fin 4 → ℤ) r)
  dsimp at heq ⊢; linear_combination heq
/-- Exact determinant of `planeWaveBoundaryMatrix` in terms of `boundaryDet`. -/
theorem planeWaveBoundaryMatrix_det {ζ η S₁ S₂ θ₁ θ₂ : ℂ} (N : ℕ)
    (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2))
    (hcos1 : 2 * cos θ₁ = S₁) (hcos2 : 2 * cos θ₂ = S₂) :
    (planeWaveBoundaryMatrix θ₁ θ₂ N).det =
      -4 * sin θ₁ * sin θ₂ * (S₁ - S₂) ^ 2 * boundaryDet ζ η N := by
  rw [planeWave_factorization N hadd hmul hcos1 hcos2, Matrix.det_mul]
  have hP : (Matrix.of fun r k : Fin 4 ↦ basicTetranacci ζ η ((![-2, -1, 0, 1] : Fin 4 → ℤ) k)
      (![-1, 0, (N : ℤ) + 1, (N : ℤ) + 2] r)).det = boundaryDet ζ η N := by
    rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_four, Fin.succAbove,
      Matrix.det_succ_row_zero, Fin.sum_univ_three, boundaryDet_def]; ring
  obtain ⟨e1, c1, s1⟩ := exp_pair_of_two_cos θ₁ S₁ hcos1
  obtain ⟨e2, c2, s2⟩ := exp_pair_of_two_cos θ₂ S₂ hcos2
  set a₁ := exp (I * θ₁); set b₁ := exp (-I * θ₁)
  set a₂ := exp (I * θ₂); set b₂ := exp (-I * θ₂); let lam : Fin 4 → ℂ := ![a₁, b₁, a₂, b₂]
  have ⟨i0, i1, i2, i3⟩ : Finset.Ioi (0 : Fin 4) = {1, 2, 3} ∧ Finset.Ioi (1 : Fin 4) = {2, 3} ∧
      Finset.Ioi (2 : Fin 4) = {3} ∧ Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [hP, show (Matrix.of fun k c : Fin 4 ↦ (lam c) ^ ((![-2, -1, 0, 1] : Fin 4 → ℤ) k)) =
      (Matrix.vandermonde lam)ᵀ * Matrix.diagonal (fun c ↦ (lam c) ^ (-2 : ℤ)) by ext k c; rw
      [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply,
      show (![-2, -1, 0, 1] : Fin 4 → ℤ) k = (k.1 : ℤ) - 2 by fin_cases k <;> rfl, sub_eq_add_neg,
      zpow_add₀ (by fin_cases c <;> exact Complex.exp_ne_zero _), zpow_natCast], Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four, ← mul_zpow, ← mul_zpow,
    ← mul_zpow, show lam 0 * lam 1 * lam 2 * lam 3 = a₁ * b₁ * (a₂ * b₂) by dsimp [lam]; ring,
    e1, e2, one_mul, one_zpow, mul_one, Matrix.det_vandermonde, Fin.prod_univ_four]
  simp only [i0, i1, i2, i3, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, mul_one, lam,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have p12 : (a₂ - a₁) * (b₂ - a₁) * ((a₂ - b₁) * (b₂ - b₁)) = (S₁ - S₂) ^ 2 := by
    linear_combination ((a₂ - b₁) * (b₂ - b₁)) * (a₁ * c1 - a₁ * c2 - e1 + e2) +
      a₁ * (S₁ - S₂) * (b₁ * c1 - b₁ * c2 - e1 + e2) + (S₁ - S₂) ^ 2 * e1
  rw [mul_assoc (b₁ - a₁) _ _, p12, s1, s2]
  linear_combination boundaryDet ζ η N * (4 * sin θ₁ * sin θ₂ * (S₁ - S₂) ^ 2 * I_sq)
/-- Singularity of `planeWaveBoundaryMatrix` is equivalent to the quantization constraint. -/
theorem planeWaveBoundaryMatrix_singular_iff_quantization {ζ η S₁ S₂ k₁ k₂ d : ℂ} (N : ℕ)
    (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) (hne : S₁ ≠ S₂) (hS1_ne2 : S₁ ≠ 2)
    (hS1_neg2 : S₁ ≠ -2) (hS2_ne2 : S₂ ≠ 2) (hS2_neg2 : S₂ ≠ -2)
    (hcos1 : 2 * cos (k₁ * d) = S₁) (hcos2 : 2 * cos (k₂ * d) = S₂) :
    (∃ x : Fin 4 → ℂ, x ≠ 0 ∧ planeWaveBoundaryMatrix (k₁ * d) (k₂ * d) N *ᵥ x = 0) ↔
      quantizationLHS ((k₁ + k₂) / 2) d N = quantizationLHS ((k₁ - k₂) / 2) d N := by
  have hpref : -4 * sin (k₁ * d) * sin (k₂ * d) * (S₁ - S₂) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (complex_sin_ne_zero_of_two_cos_ne hcos1 hS1_ne2 hS1_neg2))
    (complex_sin_ne_zero_of_two_cos_ne hcos2 hS2_ne2 hS2_neg2))
    (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  rw [Matrix.exists_mulVec_eq_zero_iff, planeWaveBoundaryMatrix_det N hadd hmul hcos1 hcos2,
    mul_eq_zero, or_iff_right hpref]
  exact boundaryDet_eq_zero_iff_quantization N hadd hmul hne hS1_ne2 hS1_neg2 hS2_ne2 hS2_neg2
    hcos1 hcos2
end QuantizationConstraint
section ZeroNNHSpectrum
open Real (cos sin pi)
private lemma basicTetranacci_neg_two_eta_zero {R : Type*} [CommRing R] (ζ : R) (k : ℤ) :
    basicTetranacci ζ 0 (-2) (2 * k) = -genFibPoly ζ k ∧
      basicTetranacci ζ 0 (-2) (2 * k + 1) = 0 :=
  ⟨by simpa using (basicTetranacci_isSymTetranacci ζ 0 (-2)).even_eq_genFibPoly_of_eta_zero k,
   by simpa using (basicTetranacci_isSymTetranacci ζ 0 (-2)).odd_eq_genFibPoly_of_eta_zero k⟩
private lemma boundaryMatrix2_eta_zero_even {R : Type*} [CommRing R] (ζ : R) (m : ℕ) :
    boundaryMatrix2 ζ 0 (2 * m) = !![0, genFibPoly ζ (m + 1); -genFibPoly ζ (m + 1), 0] := by
  rw [boundaryMatrix2_def, basicTetranacci_one_eq, basicTetranacci_one_eq,
    show ((2 * m : ℕ) : ℤ) + 1 = 2 * (m : ℤ) + 1 by omega, show ((2 * m : ℕ) : ℤ) + 2 =
      2 * ((m : ℤ) + 1) by omega, show 2 * (m : ℤ) + 1 + 1 = 2 * ((m : ℤ) + 1) by ring]
  simp [basicTetranacci_neg_two_eta_zero]
private lemma boundaryMatrix2_eta_zero_odd {R : Type*} [CommRing R] (ζ : R) (m : ℕ) :
    boundaryMatrix2 ζ 0 (2 * m + 1) =
      !![-genFibPoly ζ ((m : ℤ) + 1), 0; 0, genFibPoly ζ ((m : ℤ) + 2)] := by
  rw [boundaryMatrix2_def, basicTetranacci_one_eq, basicTetranacci_one_eq,
    show ((2 * m + 1 : ℕ) : ℤ) + 1 = 2 * ((m : ℤ) + 1) by omega, show ((2 * m + 1 : ℕ) : ℤ) + 2
      = 2 * ((m : ℤ) + 1) + 1 by omega, show 2 * ((m : ℤ) + 1) + 1 + 1 = 2 * ((m : ℤ) + 2) by
      ring]; simp [basicTetranacci_neg_two_eta_zero]
/-- Boundary determinant at `η = 0` for even chain length `N = 2 * m`. -/
theorem boundaryDet_eta_zero_even {R : Type*} [CommRing R] (ζ : R) (m : ℕ) :
    boundaryDet ζ 0 (2 * m) = genFibPoly ζ ((m : ℤ) + 1) ^ 2 := by
  rw [← boundaryMatrix2_det, boundaryMatrix2_eta_zero_even, Matrix.det_fin_two]; simp; ring
/-- Boundary determinant at `η = 0` for odd chain length `N = 2 * m + 1`. -/
theorem boundaryDet_eta_zero_odd {R : Type*} [CommRing R] (ζ : R) (m : ℕ) :
    boundaryDet ζ 0 (2 * m + 1) = -(genFibPoly ζ ((m : ℤ) + 1) * genFibPoly ζ ((m : ℤ) + 2)) :=
  by rw [← boundaryMatrix2_det, boundaryMatrix2_eta_zero_odd, Matrix.det_fin_two]; simp
/-- Consecutive generalized Fibonacci polynomials cannot vanish simultaneously. -/
theorem genFibPoly_ne_zero_succ {R : Type*} [CommRing R] [Nontrivial R] (ζ : R) (k : ℤ) :
    ¬ (genFibPoly ζ k = 0 ∧ genFibPoly ζ (k + 1) = 0) := fun ⟨hk, hk1⟩ ↦ by
  have hc := genFibPoly_cassini ζ k; simp [hk, hk1] at hc
/-- Distinctness of the `K - 1` trigonometric roots `2 cos (n π / K)` for `1 ≤ n ≤ K - 1`. -/
theorem genFibPoly_cos_roots_injOn (K : ℕ) : Set.InjOn
    (fun n : ℕ ↦ 2 * cos ((n : ℝ) * pi / (K : ℝ))) (Finset.Icc 1 (K - 1)) := by
  rcases eq_or_ne K 0 with rfl | hK; · simp
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  intro a ha b hb hab; simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hm (n : ℕ) (hn : n ≤ K) : (n : ℝ) * pi / K ∈ Set.Icc 0 pi := ⟨by positivity,
    (div_le_iff₀ hKp).mpr (by nlinarith [Real.pi_pos, show (n : ℝ) ≤ K by exact_mod_cast hn])⟩
  have h := Real.strictAntiOn_cos.injOn (hm a (by omega)) (hm b (by omega)) (by linarith)
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (mul_right_cancel₀ (inv_ne_zero hKp.ne') h)
/-- Complete root characterization of `genFibPoly ζ K = 0` over `ℝ` (`1 ≤ K`). -/
theorem genFibPoly_eq_zero_iff_exists_cos {K : ℕ} (hK : 1 ≤ K) (ζ : ℝ) :
    genFibPoly ζ (K : ℤ) = 0 ↔
      ∃ n ∈ Finset.Icc 1 (K - 1), ζ = 2 * cos ((n : ℝ) * pi / (K : ℝ)) := by
  let p : ℝ[X] := Chebyshev.S ℝ ((K - 1 : ℕ) : ℤ)
  have hp (y : ℝ) : genFibPoly y (K : ℤ) = p.eval y := by
    rw [genFibPoly_def, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega]
  have hcomp : p.comp (2 * X) = Chebyshev.U ℝ ((K - 1 : ℕ) : ℤ) := Chebyshev.S_comp_two_mul_X ℝ _
  have hp0 : p ≠ 0 :=
    fun h ↦ Chebyshev.U_ne_zero ℝ ((K - 1 : ℕ) : ℤ) (by omega) (by rw [← hcomp, h, zero_comp])
  let R0 := (Finset.Icc 1 (K - 1)).image fun n : ℕ ↦ 2 * cos ((n : ℝ) * pi / (K : ℝ))
  have hsub : R0 ⊆ p.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, mem_roots hp0, Polynomial.IsRoot.def, ← hp]
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; rw [Finset.mem_Icc] at hn
    have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hnK : (n : ℝ) < K := by exact_mod_cast (by omega : n < K)
    have hm := genFibPoly_two_mul_real_cos_mul_sin ((n : ℝ) * pi / K) (K : ℤ)
    rw [show ((K : ℤ) : ℝ) * ((n : ℝ) * pi / K) = (n : ℝ) * pi by
      push_cast; field_simp [hKp.ne'], Real.sin_nat_mul_pi] at hm
    exact (mul_eq_zero.mp hm).resolve_right (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos
      (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hKp) ((div_lt_iff₀ hKp).mpr
      (by nlinarith [Real.pi_pos]))).ne'
  have hcard : p.roots.toFinset.card ≤ R0.card := (Multiset.toFinset_card_le _).trans <|
    (card_roots' p).trans_eq <| by rw [← mul_one p.natDegree, ← show (2 * X : ℝ[X]).natDegree = 1
      by rw [show (2 * X : ℝ[X]) = C 2 * X by rw [map_ofNat], natDegree_C_mul_X _ two_ne_zero],
      ← natDegree_comp, hcomp, Chebyshev.natDegree_U_natCast, show K - 1 =
      (Finset.Icc 1 (K - 1)).card by rw [Nat.card_Icc]; omega,
      ← Finset.card_image_of_injOn (genFibPoly_cos_roots_injOn K)]
  rw [hp, ← Polynomial.IsRoot.def, ← mem_roots hp0, ← Multiset.mem_toFinset,
    ← Finset.eq_of_subset_of_card_le hsub hcard, Finset.mem_image]; simp [eq_comm]
private lemma finrank_ker_diag_of_single_zero {K : Type*} [Field K] {a b : K}
    (h : (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) :
    Module.finrank K (LinearMap.ker (Matrix.toLin' !![a, 0; 0, b])) = 1 := by
  let M := Matrix.toLin' !![a, 0; 0, b]
  have hr (v : Fin 2 → K) : M v = ![a * v 0, b * v 1] := by
    ext i; fin_cases i <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
  have mk (i₀ : Fin 2) (hi : ∀ v : Fin 2 → K, v ∈ LinearMap.ker M ↔ ∀ i ≠ i₀, v i = 0) :
      Module.finrank K (LinearMap.ker M) = 1 :=
    ({ toFun := fun v ↦ v.1 i₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       invFun := fun x ↦ ⟨fun i ↦ if i = i₀ then x else 0, (hi _).mpr fun _ h ↦ by simp [h]⟩,
       right_inv := fun _ ↦ by simp, left_inv := fun v ↦ Subtype.ext <| _root_.funext fun i ↦
         if h0 : i = i₀ then by simp [h0] else by simp [h0, (hi v.1).mp v.2 i h0] } :
      LinearMap.ker M ≃ₗ[K] K).finrank_eq.trans (Module.finrank_self K)
  rcases h with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
  · exact mk 0 fun v ↦ by simp [LinearMap.mem_ker, hr, _root_.funext_iff, Fin.forall_fin_two, hb]
  · exact mk 1 fun v ↦ by simp [LinearMap.mem_ker, hr, _root_.funext_iff, Fin.forall_fin_two, ha]
private lemma cos_eval_injOn (μ t₂ : ℝ) (ht₂ : t₂ ≠ 0) (K : ℕ) (denom : ℝ) (hd : denom = 2 * K) :
    Set.InjOn (fun n : ℕ ↦ -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / denom))
      (Finset.Icc 1 (K - 1)) := fun a ha b hb h ↦ genFibPoly_cos_roots_injOn K ha hb <| by
  have hc : cos (2 * (a : ℝ) * pi / denom) = cos (2 * (b : ℝ) * pi / denom) := sub_eq_zero.mp
    ((mul_eq_zero.mp (show 2 * t₂ * (cos (2 * (a : ℝ) * pi / denom) - cos (2 * (b : ℝ) * pi /
      denom)) = 0 by linear_combination -h)).resolve_left (mul_ne_zero two_ne_zero ht₂))
  dsimp only; rw [hd] at hc; rw [show (a : ℝ) * pi / K = 2 * (a : ℝ) * pi / (2 * K) by ring,
    show (b : ℝ) * pi / K = 2 * (b : ℝ) * pi / (2 * K) by ring, hc]
private lemma eval_succ_iff (μ : ℝ) (k : ℕ) {t₂ E : ℝ} (ht₂ : t₂ ≠ 0) (denom : ℝ)
    (hd : denom = 2 * ((k + 1 : ℕ) : ℝ)) : genFibPoly (-(E + μ) / t₂) ((k : ℤ) + 1) = 0 ↔
      ∃ n ∈ Finset.Icc 1 k, E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / denom) := by
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, genFibPoly_eq_zero_iff_exists_cos
    (by omega : 1 ≤ k + 1), show k + 1 - 1 = k by omega, hd]
  simp only [mul_assoc (2 : ℝ), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by
    rw [div_eq_iff ht₂] at h; linear_combination -h, fun h ↦ by rw [h]; field_simp [ht₂]; ring⟩
/-- At `t₁ = 0` and even `N = 2 * m` (`m ≥ 1`, `t₂ ≠ 0`), every eigenvalue has `finrank = 2`. -/
theorem nnnChainMatrix_t1_zero_even_eigenspace_finrank {m : ℕ} (hm : 1 ≤ m) {μ t₂ : ℝ}
    (ht₂ : t₂ ≠ 0) {n : ℕ} (hn : n ∈ Finset.Icc 1 m) :
    let E := -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m : ℕ) + 2))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix (2 * m) μ 0 t₂)) E) =
      2 := by
  dsimp only; rw [nnnChainMatrix_def, nnnChain_eigenspace_finrank_eq (by omega : 1 ≤ 2 * m) μ 0
    ht₂ _, neg_zero, zero_div, boundaryMatrix2_eta_zero_even, (eval_succ_iff μ m ht₂
    ((2 * m : ℕ) + 2) (by push_cast; ring)).mpr ⟨n, hn, rfl⟩, neg_zero, (show !![(0 : ℝ), 0; 0,
    0] = (0 : Matrix (Fin 2) (Fin 2) ℝ) by ext i j; fin_cases i <;> fin_cases j <;> rfl),
    map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
/-- Pairwise distinctness of the `m` doubly-degenerate eigenvalues at `t₁ = 0`, `N = 2 * m`. -/
theorem nnnChainMatrix_t1_zero_even_pairwise_distinct (m : ℕ) {μ t₂ : ℝ} (ht₂ : t₂ ≠ 0) :
    Set.InjOn (fun n : ℕ ↦ -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m : ℕ) + 2)))
      (Finset.Icc 1 m) := fun a ha b hb h ↦ by
  have hi := cos_eval_injOn μ t₂ ht₂ (m + 1) ((2 * m : ℕ) + 2) (by push_cast; ring)
  rw [show m + 1 - 1 = m by omega] at hi
  exact genFibPoly_cos_roots_injOn (m + 1) (by simpa using ha) (by simpa using hb)
    (by simp [hi ha hb h])
/-- Complete eigenvalue characterization at `t₁ = 0` for even `N = 2 * m` (`m ≥ 1`, `t₂ ≠ 0`). -/
theorem nnnChainMatrix_t1_zero_even_spectrum_iff {m : ℕ} (hm : 1 ≤ m) {μ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0) :
    (∃ ψ : Fin (2 * m) → ℝ, ψ ≠ 0 ∧ nnnChainMatrix (2 * m) μ 0 t₂ *ᵥ ψ = E • ψ) ↔
      ∃ n ∈ Finset.Icc 1 m, E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m : ℕ) + 2)) := by
  rw [nnnChainMatrix_def, nnnChain_exists_eigenvector_iff_boundaryDet_eq_zero
    (by omega : 1 ≤ 2 * m) ht₂, neg_zero, zero_div, boundaryDet_eta_zero_even, sq_eq_zero_iff,
    eval_succ_iff μ m ht₂ ((2 * m : ℕ) + 2) (by push_cast; ring)]
/-- Spectral completeness via `spectrum ℝ` at `t₁ = 0`, even `N = 2 * m` (`m ≥ 1`, `t₂ ≠ 0`). -/
theorem nnnChainMatrix_t1_zero_even_mem_spectrum_iff {m : ℕ} (hm : 1 ≤ m) {μ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0) : E ∈ spectrum ℝ (nnnChainMatrix (2 * m) μ 0 t₂) ↔
      ∃ n ∈ Finset.Icc 1 m, E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m : ℕ) + 2)) :=
  (nnnChainMatrix_mem_spectrum_iff_exists_eigenvector (2 * m) μ 0 t₂ E).trans
    (nnnChainMatrix_t1_zero_even_spectrum_iff hm ht₂)
private lemma t1_zero_odd_branch_finrank (m : ℕ) {μ t₂ E : ℝ} (ht₂ : t₂ ≠ 0)
    (hz : genFibPoly (-(E + μ) / t₂) ((m : ℤ) + 1) = 0 ∨ genFibPoly (-(E + μ) / t₂)
      ((m : ℤ) + 2) = 0) : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin'
      (nnnChainMatrix (2 * m + 1) μ 0 t₂)) E) = 1 := by
  rw [nnnChainMatrix_def, nnnChain_eigenspace_finrank_eq (by omega : 1 ≤ 2 * m + 1) μ 0 ht₂ E,
    neg_zero, zero_div, boundaryMatrix2_eta_zero_odd]
  have hs := genFibPoly_ne_zero_succ (-(E + μ) / t₂) ((m : ℤ) + 1)
  rw [show ((m : ℤ) + 1) + 1 = (m : ℤ) + 2 by ring] at hs
  rcases hz with h1 | h2
  · rw [h1, neg_zero]; exact finrank_ker_diag_of_single_zero (Or.inl ⟨rfl, fun h ↦ hs ⟨h1, h⟩⟩)
  · rw [h2]; exact finrank_ker_diag_of_single_zero (Or.inr ⟨fun h ↦ hs ⟨by simp_all, h2⟩, rfl⟩)
/-- At `t₁ = 0` and odd `N = 2 * m + 1`, every `(N + 3)`-branch eigenvalue is simple. -/
theorem nnnChainMatrix_t1_zero_odd_pos_eigenspace_finrank (m : ℕ) {μ t₂ : ℝ} (ht₂ : t₂ ≠ 0)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 (m + 1)) :
    let E := -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 3))
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (nnnChainMatrix (2 * m + 1) μ 0 t₂)) E) = 1 :=
  t1_zero_odd_branch_finrank m ht₂ <| Or.inr <| (show (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1 by
    omega) ▸ (eval_succ_iff μ (m + 1) ht₂ ((2 * m + 1 : ℕ) + 3) (by push_cast; ring)).mpr
    ⟨n, hn, rfl⟩
/-- At `t₁ = 0` and odd `N = 2 * m + 1`, every `(N + 1)`-branch eigenvalue is simple. -/
theorem nnnChainMatrix_t1_zero_odd_neg_eigenspace_finrank (m : ℕ) {μ t₂ : ℝ} (ht₂ : t₂ ≠ 0)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 m) :
    let E := -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 1))
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (nnnChainMatrix (2 * m + 1) μ 0 t₂)) E) = 1 :=
  t1_zero_odd_branch_finrank m ht₂ (Or.inl
    ((eval_succ_iff μ m ht₂ ((2 * m + 1 : ℕ) + 1) (by push_cast; ring)).mpr ⟨n, hn, rfl⟩))
/-- At `t₁ = 0` and odd `N = 2 * m + 1` (`t₂ ≠ 0`), all `N` eigenvalues are pairwise distinct. -/
theorem nnnChainMatrix_t1_zero_odd_pairwise_distinct (m : ℕ) {μ t₂ : ℝ} (ht₂ : t₂ ≠ 0) :
    let Epos := fun n : ℕ ↦ -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 3))
    let Eneg := fun n : ℕ ↦ -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 1))
    Set.InjOn Epos (Finset.Icc 1 (m + 1)) ∧ Set.InjOn Eneg (Finset.Icc 1 m) ∧
      ∀ n₁ ∈ Finset.Icc 1 (m + 1), ∀ n₂ ∈ Finset.Icc 1 m, Epos n₁ ≠ Eneg n₂ :=
  ⟨by simpa using cos_eval_injOn μ t₂ ht₂ (m + 2) _ (by push_cast; ring),
   by simpa using cos_eval_injOn μ t₂ ht₂ (m + 1) _ (by push_cast; ring), fun n₁ hn₁ n₂ hn₂ he ↦
    genFibPoly_ne_zero_succ _ ((m : ℤ) + 1) ⟨(eval_succ_iff μ m ht₂ ((2 * m + 1 : ℕ) + 1)
      (by push_cast; ring)).mpr ⟨n₂, hn₂, he⟩, (show ((m : ℤ) + 1) + 1 = ((m + 1 : ℕ) : ℤ) + 1 by
      omega) ▸ (eval_succ_iff μ (m + 1) ht₂ ((2 * m + 1 : ℕ) + 3) (by push_cast; ring)).mpr
      ⟨n₁, hn₁, rfl⟩⟩⟩
/-- Complete eigenvalue characterization at `t₁ = 0` for odd `N = 2 * m + 1` (`t₂ ≠ 0`). -/
theorem nnnChainMatrix_t1_zero_odd_spectrum_iff (m : ℕ) {μ t₂ E : ℝ} (ht₂ : t₂ ≠ 0) :
    (∃ ψ : Fin (2 * m + 1) → ℝ, ψ ≠ 0 ∧ nnnChainMatrix (2 * m + 1) μ 0 t₂ *ᵥ ψ = E • ψ) ↔
      (∃ n ∈ Finset.Icc 1 (m + 1),
          E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 3))) ∨
        (∃ n ∈ Finset.Icc 1 m,
          E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 1))) := by
  rw [nnnChainMatrix_def, nnnChain_exists_eigenvector_iff_boundaryDet_eq_zero
    (by omega : 1 ≤ 2 * m + 1) ht₂, neg_zero, zero_div, boundaryDet_eta_zero_odd, neg_eq_zero,
    mul_eq_zero, or_comm, show (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1 by omega, eval_succ_iff μ
    (m + 1) ht₂ ((2 * m + 1 : ℕ) + 3) (by push_cast; ring), eval_succ_iff μ m ht₂
    ((2 * m + 1 : ℕ) + 1) (by push_cast; ring)]
/-- Spectral completeness via `spectrum ℝ` at `t₁ = 0` for odd `N = 2 * m + 1` (`t₂ ≠ 0`). -/
theorem nnnChainMatrix_t1_zero_odd_mem_spectrum_iff (m : ℕ) {μ t₂ E : ℝ} (ht₂ : t₂ ≠ 0) :
    E ∈ spectrum ℝ (nnnChainMatrix (2 * m + 1) μ 0 t₂) ↔
      (∃ n ∈ Finset.Icc 1 (m + 1),
          E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 3))) ∨
        (∃ n ∈ Finset.Icc 1 m,
          E = -μ - 2 * t₂ * cos (2 * (n : ℝ) * pi / ((2 * m + 1 : ℕ) + 1))) :=
  (nnnChainMatrix_mem_spectrum_iff_exists_eigenvector (2 * m + 1) μ 0 t₂ E).trans
    (nnnChainMatrix_t1_zero_odd_spectrum_iff m ht₂)
/-- Zero degeneracies at `t₁ = 0` for odd `N = 2 * m + 1` (`t₂ ≠ 0`): `finrank ≤ 1`. -/
theorem nnnChainMatrix_t1_zero_odd_zero_degeneracy (m : ℕ) {μ t₂ : ℝ} (ht₂ : t₂ ≠ 0) (E : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (nnnChainMatrix (2 * m + 1) μ 0 t₂)) E) ≤ 1 := by
  by_cases hE : ∃ ψ : Fin (2 * m + 1) → ℝ, ψ ≠ 0 ∧ nnnChainMatrix (2 * m + 1) μ 0 t₂ *ᵥ ψ = E • ψ
  · rw [nnnChainMatrix_def, nnnChain_exists_eigenvector_iff_boundaryDet_eq_zero
      (by omega : 1 ≤ 2 * m + 1) ht₂, neg_zero, zero_div, boundaryDet_eta_zero_odd, neg_eq_zero,
      mul_eq_zero] at hE; rw [t1_zero_odd_branch_finrank m ht₂ hE]
  · rw [show Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix (2 * m + 1) μ 0 t₂)) E = ⊥ from
      (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ by_contra fun hψ0 ↦ hE ⟨ψ, hψ0, by
        simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hψ⟩, finrank_bot]; simp
end ZeroNNHSpectrum
end Papers.arxiv_2208_10527
