module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Suetin, "On Some Algebraic
   Properties of Hermite--Pad\'e Polynomials", arXiv:2202.11809 (v1),
   https://arxiv.org/abs/2202.11809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2202_11809.SeriesAtInfinity

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two-Function Padé Case (`m = 1`) and Polynomial Matrix Inversion

Formalization of the `m = 1` two-function Padé case (`arXiv:2202.11809v1`, Section 2) on algebraic
properties of Hermite--Padé polynomials at $z = \infty$: reciprocal tuple symmetry between
$f_1 / f_0$ and $f_0 / f_1$, nonvanishing of Padé Toeplitz determinants from Type I normality,
Baker duality, canonical normalized Section 2 polynomials constructed via `PadeToeplitz` and
`Polynomial.reflect`, Suetin's nonvanishing and exact-degree deductions via eq. `(2)`, eq. `(4)`,
and unimodularity $M(z) \in \mathrm{GL}(2, K[z])$ with $\det M(z) = 1$ and explicit $M^{-1}(z)$.

## Main declarations

* `Papers.«arxiv-2202.11809».isTypeINormal_fin2_swap`,
  `Papers.«arxiv-2202.11809».isGeneralPosition_fin2_swap`: reciprocal symmetry of Type I
  normality and general position for two formal series `[f₀, f₁]` vs `[f₁, f₀]`.
* `Papers.«arxiv-2202.11809».padeAMatrix_det_ne_zero_of_isTypeINormal`,
  `Papers.«arxiv-2202.11809».padeAMatrix_det_ne_zero_of_isGeneralPosition`: nonvanishing of
  the Toeplitz determinants `det A_m^{(n)}` for $f_1 / f_0$ and $f_0 / f_1$, together with Baker
  duality corollaries `isBakerPadeApprox_fin2_inv`, `padeNumPoly_fin2_swap_eq_smul_padeDenPoly`.
* `Papers.«arxiv-2202.11809».padeSection2Q00`, `Papers.«arxiv-2202.11809».padeSection2Q01`,
  `Papers.«arxiv-2202.11809».padeSection2Q10`, `Papers.«arxiv-2202.11809».padeSection2Q11`:
  canonical Section 2 Padé polynomials normalized at $0$, satisfying eqs. `(1)` and `(3)` and
  having exact degrees $n$ and $n - 1$.
* `Papers.«arxiv-2202.11809».eval_zero_ne_zero_of_section2_eq1`,
  `Papers.«arxiv-2202.11809».eval_zero_ne_zero_of_section2_eq3`: Suetin's Section 2 deductions
  via eq. `(2)` for arbitrary nonzero polynomial pairs satisfying `(1)` or `(3)`.
* `Papers.«arxiv-2202.11809».suetinPadeMatrix`, `Papers.«arxiv-2202.11809».suetinPadeMatrixInv`,
  `Papers.«arxiv-2202.11809».suetinPadeMatrixGL`,
  `Papers.«arxiv-2202.11809».padeSection2MatrixGL`: eq. `(4)`, $\det M(z) = 1$, explicit inverse
  $M^{-1}(z)$, and $\mathrm{GL}(2, K[z])$ membership.

## Source correspondence

`main.tex` (`arXiv:2202.11809v1`):
* Section 2 (`main.tex:252-254`): reciprocal normality for $f = f_1 / f_0$ and $1/f = f_0 / f_1$.
* Section 2 (`main.tex:255-275`, eqs. `(1)`, `(2)`, `(3)`): existence, normalization,
  nonvanishing at $0$, and exact degrees of $Q^{(0)}_0, Q^{(0)}_1, Q^{(1)}_0, Q^{(1)}_1$.
* Section 2 (`main.tex:276-302`, eq. `(4)`): polynomial determinant identity
  $Q^{(0)}_0 Q^{(1)}_1 - z^2 Q^{(0)}_1 Q^{(1)}_0 = 1$, $\det M(z) = 1$, and $M^{-1}(z)$.
-/

public section

namespace Papers.arxiv_2202_11809

open scoped PowerSeries Polynomial Matrix

/-! ### 1. Reciprocal tuple symmetry, Toeplitz determinants, and Baker duality -/

section ReciprocalSymmetry

private lemma isTypeINormal_fin2_swap_imp {K : Type*} [CommRing K] (f : Fin 2 → K⟦X⟧)
    (m n : ℕ) (h : IsTypeINormal f ![m, n]) : IsTypeINormal ![f 1, f 0] ![n, m] := by
  rw [isTypeINormal_iff] at h ⊢
  intro A hAdeg hAvan j
  have hdeg' : ∀ i : Fin 2, ![A 1, A 0] i ∈ Polynomial.degreeLT K (![m, n] i) := by
    intro i
    rcases i with ⟨_ | _ | i, hi⟩ <;> [exact hAdeg 1; exact hAdeg 0; omega]
  have hvan' : ∀ k < ∑ i : Fin 2, ![m, n] i,
      (∑ i : Fin 2, (![A 1, A 0] i : K⟦X⟧) * f i).coeff k = 0 := by
    intro k hk
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢
    simpa [add_comm] using hAvan k (by simpa [Fin.sum_univ_two, add_comm] using hk)
  have h0 := h ![A 1, A 0] hdeg' hvan'
  rcases j with ⟨_ | _ | j, hj⟩ <;> [exact h0 1; exact h0 0; omega]

/-- For any two power series `f : Fin 2 → K⟦X⟧`, Type I normality of the swapped pair
`![f 1, f 0]` at `![n, m]` is equivalent to Type I normality of `f` at `![m, n]`. -/
theorem isTypeINormal_fin2_swap {K : Type*} [CommRing K] (f : Fin 2 → K⟦X⟧) (m n : ℕ) :
    IsTypeINormal ![f 1, f 0] ![n, m] ↔ IsTypeINormal f ![m, n] := by
  refine ⟨fun h ↦ ?_, isTypeINormal_fin2_swap_imp f m n⟩
  have hf : ![![f 1, f 0] 1, ![f 1, f 0] 0] = f := by
    ext i
    rcases i with ⟨_ | _ | i, hi⟩ <;> [rfl; rfl; omega]
  simpa [hf] using isTypeINormal_fin2_swap_imp ![f 1, f 0] n m h

/-- Explicit pair form of `isTypeINormal_fin2_swap` on `![f₀, f₁]` vs `![f₁, f₀]`. -/
theorem isTypeINormal_fin2_pair_swap {K : Type*} [CommRing K] (f₀ f₁ : K⟦X⟧) (m n : ℕ) :
    IsTypeINormal ![f₁, f₀] ![n, m] ↔ IsTypeINormal ![f₀, f₁] ![m, n] :=
  isTypeINormal_fin2_swap ![f₀, f₁] m n

/-- General position (`IsGeneralPosition`) of a pair `f : Fin 2 → K⟦X⟧` is invariant under
swapping its two components. -/
theorem isGeneralPosition_fin2_swap {K : Type*} [CommRing K] (f : Fin 2 → K⟦X⟧) :
    IsGeneralPosition ![f 1, f 0] ↔ IsGeneralPosition f := by
  rw [isGeneralPosition_iff, isGeneralPosition_iff]
  constructor
  · intro h N
    have hN : N = ![N 0, N 1] := by
      ext i
      rcases i with ⟨_ | _ | i, hi⟩ <;> [rfl; rfl; omega]
    rw [hN, ← isTypeINormal_fin2_swap f (N 0) (N 1)]
    exact h ![N 1, N 0]
  · intro h N
    have hN : N = ![N 0, N 1] := by
      ext i
      rcases i with ⟨_ | _ | i, hi⟩ <;> [rfl; rfl; omega]
    rw [hN, isTypeINormal_fin2_swap f (N 1) (N 0)]
    exact h ![N 1, N 0]

/-- Explicit pair form of `isGeneralPosition_fin2_swap` on `![f₀, f₁]` vs `![f₁, f₀]`. -/
theorem isGeneralPosition_fin2_pair_swap {K : Type*} [CommRing K] (f₀ f₁ : K⟦X⟧) :
    IsGeneralPosition ![f₁, f₀] ↔ IsGeneralPosition ![f₀, f₁] :=
  isGeneralPosition_fin2_swap ![f₀, f₁]

private lemma coeff_sum_monomial_fin {R : Type*} [Semiring R] {N : ℕ} (v : Fin N → R) (k : ℕ) :
    (∑ j : Fin N, Polynomial.monomial (j : ℕ) (v j)).coeff k =
      if hk : k < N then v ⟨k, hk⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      rw [Finsupp.single_apply]
      exact ite_eq_right (fun h ↦ hj (Fin.ext h))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Finsupp.single_apply]
      exact ite_eq_right (by omega)

private lemma coeff_mul_sum_monomial_eq_padeAMatrix_mulVec {K : Type*} [CommRing K]
    (a : ℕ → K) (m n : ℕ) (v : Fin n → K) (i : Fin n) :
    (((∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j) : K[X]) : K⟦X⟧) *
      PowerSeries.mk a).coeff (m + i.1) =
      (PowerSeries.padeAMatrix a m n *ᵥ v) i := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, coeff_sum_monomial_fin]
  rw [Matrix.mulVec, dotProduct]
  have hL : (∑ j ∈ Finset.range (m + i.1 + 1),
      (if hj : j < n then v ⟨j, hj⟩ else 0) * a (m + i.1 - j)) =
      ∑ j ∈ Finset.range (min n (m + i.1 + 1)),
        (if hj : j < n then v ⟨j, hj⟩ else 0) * a (m + i.1 - j) := by
    rw [← Finset.sum_subset (Finset.range_mono (min_le_right _ _))]
    intro j hj hjn
    rw [Finset.mem_range] at hj hjn
    have hnot : ¬ j < n := by omega
    rw [dite_eq_right hnot, zero_mul]
  have hR : (∑ j : Fin n, PowerSeries.padeAMatrix a m n i j * v j) =
      ∑ j ∈ Finset.range (min n (m + i.1 + 1)),
        (if hj : j < n then v ⟨j, hj⟩ else 0) * a (m + i.1 - j) := by
    have h1 : (∑ j : Fin n, PowerSeries.padeAMatrix a m n i j * v j) =
        ∑ j ∈ Finset.range n,
          (if j ≤ m + i.1 then
            (if hj : j < n then v ⟨j, hj⟩ else 0) * a (m + i.1 - j)
          else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PowerSeries.padeAMatrix_apply]
      by_cases hle : j.1 ≤ m + i.1
      · rw [ite_eq_left hle, dite_eq_left j.isLt,
          PowerSeries.seqCoeff_of_nonneg a (by omega),
          show ((m : ℤ) + (i.1 : ℤ) - (j.1 : ℤ)).toNat = m + i.1 - j.1 by omega, mul_comm]
      · rw [ite_eq_right hle, PowerSeries.seqCoeff_of_neg a (by omega), zero_mul]
    rw [h1, ← Finset.sum_subset (Finset.range_mono (min_le_left _ _))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact ite_eq_left (by omega)
    · intro j hj hjn
      rw [Finset.mem_range] at hj hjn
      exact ite_eq_right (by omega)
  exact hL.trans hR.symm

private lemma coeff_zero_inv_eq_inv_coeff_zero {K : Type*} [Field K] {g : K⟦X⟧}
    (hg : g.coeff 0 ≠ 0) : (g⁻¹).coeff 0 = (g.coeff 0)⁻¹ := by
  have hg' : PowerSeries.constantCoeff g ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hmul : (g * g⁻¹).coeff 0 = 1 := by
    rw [PowerSeries.mul_inv_cancel g hg', PowerSeries.coeff_one, ite_eq_left rfl]
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma coeff_zero_inv_ne_zero {K : Type*} [Field K] {g : K⟦X⟧}
    (hg : g.coeff 0 ≠ 0) : (g⁻¹).coeff 0 ≠ 0 := by
  rw [coeff_zero_inv_eq_inv_coeff_zero hg]
  exact inv_ne_zero hg

private lemma powerSeries_ratio_inv_eq {K : Type*} [Field K] {f₀ f₁ : K⟦X⟧}
    (hf₀ : f₀.coeff 0 ≠ 0) (hf₁ : f₁.coeff 0 ≠ 0) :
    (f₁ * f₀⁻¹)⁻¹ = f₀ * f₁⁻¹ := by
  have hratio : (f₁ * f₀⁻¹).coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    exact mul_ne_zero hf₁ (coeff_zero_inv_ne_zero hf₀)
  have hratio' : PowerSeries.constantCoeff (f₁ * f₀⁻¹) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hf0' : PowerSeries.constantCoeff f₀ ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hf1' : PowerSeries.constantCoeff f₁ ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hprod : (f₁ * f₀⁻¹) * (f₀ * f₁⁻¹) = 1 := by
    calc
      (f₁ * f₀⁻¹) * (f₀ * f₁⁻¹) = (f₁ * f₁⁻¹) * (f₀⁻¹ * f₀) := by ring
      _ = 1 * 1 := by
        rw [PowerSeries.mul_inv_cancel f₁ hf1', PowerSeries.inv_mul_cancel f₀ hf0']
      _ = 1 := mul_one 1
  calc
    (f₁ * f₀⁻¹)⁻¹ = (f₁ * f₀⁻¹)⁻¹ * ((f₁ * f₀⁻¹) * (f₀ * f₁⁻¹)) := by rw [hprod, mul_one]
    _ = ((f₁ * f₀⁻¹)⁻¹ * (f₁ * f₀⁻¹)) * (f₀ * f₁⁻¹) := by rw [← mul_assoc]
    _ = 1 * (f₀ * f₁⁻¹) := by rw [PowerSeries.inv_mul_cancel _ hratio']
    _ = f₀ * f₁⁻¹ := one_mul _

/-- Type I normality of `f : Fin 2 → K⟦X⟧` at multi-index `![m, n]` implies that the Padé
Toeplitz matrix `padeAMatrix (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) m n` has nonzero determinant. -/
theorem padeAMatrix_det_ne_zero_of_isTypeINormal {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf0 : (f 0).coeff 0 ≠ 0) {m n : ℕ}
    (hN : IsTypeINormal f ![m, n]) :
    (PowerSeries.padeAMatrix (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) m n).det ≠ 0 := by
  let g : K⟦X⟧ := f 1 * (f 0)⁻¹
  let a : ℕ → K := fun k ↦ g.coeff k
  have hmk : PowerSeries.mk a = g := PowerSeries.ext fun k ↦ PowerSeries.coeff_mk k _
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := PowerSeries.padeAMatrix a m n)).mpr
    hdet
  let B : K[X] := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)
  let A : K[X] := ∑ i : Fin m, Polynomial.monomial (i : ℕ) (((B : K⟦X⟧) * g).coeff i)
  have hB_mem : B ∈ Polynomial.degreeLT K n :=
    (Polynomial.degreeLT K n).sum_mem fun j _ ↦ Polynomial.monomial_coe_mem_degreeLT j (v j)
  have hA_mem0 : A ∈ Polynomial.degreeLT K m :=
    (Polynomial.degreeLT K m).sum_mem fun i _ ↦ Polynomial.monomial_coe_mem_degreeLT i _
  have hA_mem : -A ∈ Polynomial.degreeLT K m := (Polynomial.degreeLT K m).neg_mem hA_mem0
  have hvan_ratio : ∀ k < m + n, ((B : K⟦X⟧) * g - (A : K⟦X⟧)).coeff k = 0 := by
    intro k hk
    rw [map_sub, Polynomial.coeff_coe]
    by_cases hkm : k < m
    · rw [coeff_sum_monomial_fin, dite_eq_left hkm, sub_self]
    · have hmk_le : m ≤ k := Nat.le_of_not_lt hkm
      have hAcoeff : A.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hA_mem0) (Nat.cast_le.mpr hmk_le))
      have hk_eq : k = m + (k - m) := by omega
      have hBcoeff : ((B : K⟦X⟧) * g).coeff k = 0 := by
        rw [hk_eq, ← hmk]
        change ((B : K⟦X⟧) * PowerSeries.mk a).coeff (m + (⟨k - m, by omega⟩ : Fin n).1) = 0
        rw [coeff_mul_sum_monomial_eq_padeAMatrix_mulVec, hv, Pi.zero_apply]
      rw [hBcoeff, hAcoeff, sub_zero]
  have hf0' : PowerSeries.constantCoeff (f 0) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hid : ((-A : K[X]) : K⟦X⟧) * f 0 + (B : K⟦X⟧) * f 1 =
      ((B : K⟦X⟧) * g - (A : K⟦X⟧)) * f 0 := by
    rw [Polynomial.coe_neg, neg_mul, sub_mul, mul_assoc (B : K⟦X⟧) g (f 0)]
    have hgf : g * f 0 = f 1 := by
      rw [show g = f 1 * (f 0)⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel (f 0) hf0',
        mul_one]
    rw [hgf]
    ring
  have hvan_f : ∀ k < ∑ j : Fin 2, ![m, n] j,
      (∑ j : Fin 2, (![-A, B] j : K⟦X⟧) * f j).coeff k = 0 := by
    intro k hk
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢
    rw [hid, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.mp hx
    rw [hvan_ratio x (by omega), zero_mul]
  have hdeg_pair : ∀ j : Fin 2, ![-A, B] j ∈ Polynomial.degreeLT K (![m, n] j) := by
    intro j
    rcases j with ⟨_ | _ | j, hj⟩ <;> [exact hA_mem; exact hB_mem; omega]
  have hzero := (isTypeINormal_iff f ![m, n]).mp hN ![-A, B] hdeg_pair hvan_f 1
  apply hv0
  ext j
  have hc : B.coeff j.1 = 0 := by
    change (![-A, B] 1).coeff j.1 = 0
    rw [hzero, Polynomial.coeff_zero]
  rw [coeff_sum_monomial_fin, dite_eq_left j.isLt] at hc
  exact hc

/-- Type I normality of `f : Fin 2 → K⟦X⟧` at `![m, n]` also ensures nonvanishing of the
reciprocal Padé Toeplitz determinant `det A_n^{(m)}` for `f 0 * (f 1)⁻¹`. -/
theorem padeAMatrix_inv_det_ne_zero_of_isTypeINormal {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf1 : (f 1).coeff 0 ≠ 0) {m n : ℕ}
    (hN : IsTypeINormal f ![m, n]) :
    (PowerSeries.padeAMatrix (fun k ↦ (f 0 * (f 1)⁻¹).coeff k) n m).det ≠ 0 :=
  padeAMatrix_det_ne_zero_of_isTypeINormal (f := ![f 1, f 0]) hf1
    ((isTypeINormal_fin2_swap f m n).mpr hN)

/-- General position of `f : Fin 2 → K⟦X⟧` implies all Padé Toeplitz determinants of both
`f 1 * (f 0)⁻¹` and `f 0 * (f 1)⁻¹` are nonzero. -/
theorem padeAMatrix_det_ne_zero_of_isGeneralPosition {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) (m n : ℕ) :
    (PowerSeries.padeAMatrix (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) m n).det ≠ 0 ∧
      (PowerSeries.padeAMatrix (fun k ↦ (f 0 * (f 1)⁻¹).coeff k) m n).det ≠ 0 :=
  ⟨padeAMatrix_det_ne_zero_of_isTypeINormal hf0 ((isGeneralPosition_iff f).mp hGP ![m, n]),
    padeAMatrix_inv_det_ne_zero_of_isTypeINormal hf1 ((isGeneralPosition_iff f).mp hGP ![n, m])⟩

/-- Baker duality for `f : Fin 2 → K⟦X⟧`: a Baker `[m/n]`-Padé approximant `(P, Q)` to
`f 1 * (f 0)⁻¹` dualizes to a Baker `[n/m]`-Padé approximant to `f 0 * (f 1)⁻¹`. -/
theorem isBakerPadeApprox_fin2_inv {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    {m n : ℕ} {P Q : K[X]}
    (h : PowerSeries.IsBakerPadeApprox (f 1 * (f 0)⁻¹) m n P Q) :
    PowerSeries.IsBakerPadeApprox (f 0 * (f 1)⁻¹) n m
      ((P.eval 0)⁻¹ • Q) ((P.eval 0)⁻¹ • P) := by
  have hratio : (f 1 * (f 0)⁻¹).coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    exact mul_ne_zero hf1 (coeff_zero_inv_ne_zero hf0)
  rw [← powerSeries_ratio_inv_eq hf0 hf1]
  exact h.inv hratio

/-- Baker duality on Cramer--Toeplitz Padé numerators and denominators for `f : Fin 2 → K⟦X⟧`
under `IsTypeINormal f ![m, n]`: `P_{nm}^{(f₀/f₁)} = ((f₁/f₀)(0))⁻¹ • Q_{mn}^{(f₁/f₀)}`. -/
theorem padeNumPoly_fin2_swap_eq_smul_padeDenPoly {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    {m n : ℕ} (hN : IsTypeINormal f ![m, n]) :
    PowerSeries.padeNumPoly (fun k ↦ (f 0 * (f 1)⁻¹).coeff k) n m =
      ((f 1 * (f 0)⁻¹).coeff 0)⁻¹ •
        PowerSeries.padeDenPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) m n := by
  have hA := padeAMatrix_det_ne_zero_of_isTypeINormal hf0 hN
  have hAinv := padeAMatrix_inv_det_ne_zero_of_isTypeINormal hf1 hN
  have hinv_eq : (fun k ↦ (f 0 * (f 1)⁻¹).coeff k) =
      fun k ↦ ((f 1 * (f 0)⁻¹)⁻¹).coeff k := by
    rw [powerSeries_ratio_inv_eq hf0 hf1]
  rw [hinv_eq]
  rw [hinv_eq] at hAinv
  exact PowerSeries.padeNumPoly_inv_eq_smul_padeDenPoly
    (by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      exact mul_ne_zero hf1 (coeff_zero_inv_ne_zero hf0))
    hA hAinv

/-- Baker duality on Cramer--Toeplitz Padé denominators and numerators for `f : Fin 2 → K⟦X⟧`
under `IsTypeINormal f ![m, n]`: `Q_{nm}^{(f₀/f₁)} = ((f₁/f₀)(0))⁻¹ • P_{mn}^{(f₁/f₀)}`. -/
theorem padeDenPoly_fin2_swap_eq_smul_padeNumPoly {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    {m n : ℕ} (hN : IsTypeINormal f ![m, n]) :
    PowerSeries.padeDenPoly (fun k ↦ (f 0 * (f 1)⁻¹).coeff k) n m =
      ((f 1 * (f 0)⁻¹).coeff 0)⁻¹ •
        PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) m n := by
  have hA := padeAMatrix_det_ne_zero_of_isTypeINormal hf0 hN
  have hAinv := padeAMatrix_inv_det_ne_zero_of_isTypeINormal hf1 hN
  have hinv_eq : (fun k ↦ (f 0 * (f 1)⁻¹).coeff k) =
      fun k ↦ ((f 1 * (f 0)⁻¹)⁻¹).coeff k := by
    rw [powerSeries_ratio_inv_eq hf0 hf1]
  rw [hinv_eq]
  rw [hinv_eq] at hAinv
  exact PowerSeries.padeDenPoly_inv_eq_smul_padeNumPoly
    (by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      exact mul_ne_zero hf1 (coeff_zero_inv_ne_zero hf0))
    hA hAinv

end ReciprocalSymmetry

/-! ### 2. Canonical Section 2 Padé polynomials via `PadeToeplitz` -/

section Section2Construction

/-- Canonical first-row diagonal entry $Q^{(0)}_0(z)$ for the two-series Padé construction at
$z = \infty$, normalized so $Q^{(0)}_0(0) = 1$ under normality and built by reflecting
`PowerSeries.padeNumPoly`. -/
noncomputable def padeSection2Q00 {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) : K[X] :=
  let a01 : ℕ → K := fun k ↦ (f 1 * (f 0)⁻¹).coeff k
  let P : K[X] := PowerSeries.padeNumPoly a01 n (n - 1)
  (-(P.coeff n))⁻¹ • (-(P.reflect n))

/-- Canonical first-row off-diagonal entry $Q^{(0)}_1(z)$ for the two-series Padé construction at
$z = \infty$, built by reflecting `PowerSeries.padeDenPoly` at degree $n - 1$ with the same
scaling as `padeSection2Q00`. -/
noncomputable def padeSection2Q01 {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) : K[X] :=
  let a01 : ℕ → K := fun k ↦ (f 1 * (f 0)⁻¹).coeff k
  let P : K[X] := PowerSeries.padeNumPoly a01 n (n - 1)
  let Q : K[X] := PowerSeries.padeDenPoly a01 n (n - 1)
  (-(P.coeff n))⁻¹ • (Q.reflect (n - 1))

/-- Canonical second-row diagonal entry $Q^{(1)}_1(z)$ for the two-series Padé construction at
$z = \infty$, obtained from `padeSection2Q00` on the swapped tuple `![f 1, f 0]`. -/
noncomputable def padeSection2Q11 {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) : K[X] :=
  padeSection2Q00 ![f 1, f 0] n

/-- Canonical second-row off-diagonal entry $Q^{(1)}_0(z)$ for the two-series Padé construction at
$z = \infty$, obtained from `padeSection2Q01` on the swapped tuple `![f 1, f 0]`. -/
noncomputable def padeSection2Q10 {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) : K[X] :=
  padeSection2Q01 ![f 1, f 0] n

theorem padeSection2Q00_def {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    padeSection2Q00 f n =
      (-(PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).coeff n)⁻¹ •
        (-(PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).reflect n) := by
  rfl

theorem padeSection2Q01_def {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    padeSection2Q01 f n =
      (-(PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).coeff n)⁻¹ •
        ((PowerSeries.padeDenPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).reflect
          (n - 1)) := by
  rfl

theorem padeSection2Q11_def {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    padeSection2Q11 f n = padeSection2Q00 ![f 1, f 0] n := by rfl

theorem padeSection2Q10_def {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    padeSection2Q10 f n = padeSection2Q01 ![f 1, f 0] n := by rfl

/-- Unconditional upper degree bound `(padeSection2Q00 f n).natDegree ≤ n`. -/
theorem natDegree_padeSection2Q00_le {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    (padeSection2Q00 f n).natDegree ≤ n := by
  rw [padeSection2Q00_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [Polynomial.natDegree_neg]
  exact Polynomial.natDegree_reflect_le.trans
    (max_le le_rfl (PowerSeries.natDegree_padeNumPoly_le _ n (n - 1)))

/-- Unconditional upper degree bound `(padeSection2Q01 f n).natDegree ≤ n - 1`. -/
theorem natDegree_padeSection2Q01_le {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    (padeSection2Q01 f n).natDegree ≤ n - 1 := by
  rw [padeSection2Q01_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  exact Polynomial.natDegree_reflect_le.trans
    (max_le le_rfl (PowerSeries.natDegree_padeDenPoly_le _ n (n - 1)))

/-- Unconditional upper degree bound `(padeSection2Q11 f n).natDegree ≤ n`. -/
theorem natDegree_padeSection2Q11_le {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    (padeSection2Q11 f n).natDegree ≤ n :=
  natDegree_padeSection2Q00_le ![f 1, f 0] n

/-- Unconditional upper degree bound `(padeSection2Q10 f n).natDegree ≤ n - 1`. -/
theorem natDegree_padeSection2Q10_le {K : Type*} [Field K] (f : Fin 2 → K⟦X⟧) (n : ℕ) :
    (padeSection2Q10 f n).natDegree ≤ n - 1 :=
  natDegree_padeSection2Q01_le ![f 1, f 0] n

private lemma coeff_n_padeNumPoly_section2_ne_zero {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN0 : IsTypeINormal f ![n, n - 1]) :
    (PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).coeff n ≠ 0 := by
  rw [PowerSeries.coeff_m_padeNumPoly, Nat.sub_add_cancel hn]
  exact div_ne_zero
    (padeAMatrix_det_ne_zero_of_isTypeINormal hf0 hN)
    (padeAMatrix_det_ne_zero_of_isTypeINormal hf0 hN0)

/-- Normalization at `0`: `(padeSection2Q00 f n).eval 0 = 1` under `1 ≤ n`, `(f 0).coeff 0 ≠ 0`,
and normality at `![n, n]` and `![n, n - 1]`. -/
theorem eval_zero_padeSection2Q00 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN0 : IsTypeINormal f ![n, n - 1]) :
    (padeSection2Q00 f n).eval 0 = 1 := by
  have hcn : (PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).coeff n ≠
      0 := coeff_n_padeNumPoly_section2_ne_zero hn hf0 hN hN0
  rw [padeSection2Q00_def, Polynomial.eval_smul, Polynomial.eval_neg,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero,
    smul_eq_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hcn)]

/-- Normalization at `0`: `(padeSection2Q11 f n).eval 0 = 1` under `1 ≤ n`, `(f 1).coeff 0 ≠ 0`,
and normality at `![n, n]` and `![n - 1, n]`. -/
theorem eval_zero_padeSection2Q11 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN1 : IsTypeINormal f ![n - 1, n]) :
    (padeSection2Q11 f n).eval 0 = 1 :=
  eval_zero_padeSection2Q00 (f := ![f 1, f 0]) hn hf1
    ((isTypeINormal_fin2_swap f n n).mpr hN)
    ((isTypeINormal_fin2_swap f (n - 1) n).mpr hN1)

/-- Exact degree `(padeSection2Q00 f n).natDegree = n`. -/
theorem natDegree_padeSection2Q00 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN0 : IsTypeINormal f ![n, n - 1]) :
    (padeSection2Q00 f n).natDegree = n := by
  refine le_antisymm (natDegree_padeSection2Q00_le f n) (Polynomial.le_natDegree_of_ne_zero ?_)
  have hA0 := padeAMatrix_det_ne_zero_of_isTypeINormal hf0 hN0
  have hcn := coeff_n_padeNumPoly_section2_ne_zero hn hf0 hN hN0
  have hc0 : (PowerSeries.padeNumPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).coeff 0 ≠
      0 := by
    rw [PowerSeries.coeff_zero_padeNumPoly hA0, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    exact mul_ne_zero hf1 (coeff_zero_inv_ne_zero hf0)
  rw [padeSection2Q00_def, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_neg,
    Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hcn)) (neg_ne_zero.mpr hc0)

/-- Exact degree `(padeSection2Q01 f n).natDegree = n - 1`. -/
theorem natDegree_padeSection2Q01 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN0 : IsTypeINormal f ![n, n - 1]) :
    (padeSection2Q01 f n).natDegree = n - 1 := by
  refine le_antisymm (natDegree_padeSection2Q01_le f n) (Polynomial.le_natDegree_of_ne_zero ?_)
  have hA0 := padeAMatrix_det_ne_zero_of_isTypeINormal hf0 hN0
  have hcn := coeff_n_padeNumPoly_section2_ne_zero hn hf0 hN hN0
  have hq0 : (PowerSeries.padeDenPoly (fun k ↦ (f 1 * (f 0)⁻¹).coeff k) n (n - 1)).coeff 0 =
      1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, PowerSeries.eval_zero_padeDenPoly hA0]
  rw [padeSection2Q01_def, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_reflect,
    Polynomial.revAt_le le_rfl, Nat.sub_self, hq0, smul_eq_mul, mul_one]
  exact inv_ne_zero (neg_ne_zero.mpr hcn)

/-- Exact degree `(padeSection2Q11 f n).natDegree = n`. -/
theorem natDegree_padeSection2Q11 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN1 : IsTypeINormal f ![n - 1, n]) :
    (padeSection2Q11 f n).natDegree = n :=
  natDegree_padeSection2Q00 (f := ![f 1, f 0]) hn hf1 hf0
    ((isTypeINormal_fin2_swap f n n).mpr hN)
    ((isTypeINormal_fin2_swap f (n - 1) n).mpr hN1)

/-- Exact degree `(padeSection2Q10 f n).natDegree = n - 1`. -/
theorem natDegree_padeSection2Q10 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN1 : IsTypeINormal f ![n - 1, n]) :
    (padeSection2Q10 f n).natDegree = n - 1 :=
  natDegree_padeSection2Q01 (f := ![f 1, f 0]) hn hf1
    ((isTypeINormal_fin2_swap f n n).mpr hN)
    ((isTypeINormal_fin2_swap f (n - 1) n).mpr hN1)

private lemma polyAtInfty_section2_comb {K : Type*} [CommRing K]
    (f₀ f₁ : K⟦X⟧) (c : K) {n : ℕ} (hn : 1 ≤ n) {P Q : K[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n - 1) :
    polyAtInfty K (c • (-(P.reflect n))) * (f₀ : LaurentSeries K) +
      zInfty K * polyAtInfty K (c • (Q.reflect (n - 1))) * (f₁ : LaurentSeries K) =
      HahnSeries.single (-(n : ℤ)) c *
        ((((Q : K⟦X⟧) * f₁ - (P : K⟦X⟧) * f₀ : K⟦X⟧) : LaurentSeries K)) := by
  have hz : zInfty K * HahnSeries.single (-((n - 1 : ℕ) : ℤ)) (1 : K) =
      HahnSeries.single (-(n : ℤ)) 1 := by
    rw [zInfty_def, HahnSeries.single_mul_single, one_mul,
      show (-1 : ℤ) + -((n - 1 : ℕ) : ℤ) = -(n : ℤ) by omega]
  rw [polyAtInfty_smul, polyAtInfty_smul, map_neg,
    polyAtInfty_reflect_eq_single_mul hP, polyAtInfty_reflect_eq_single_mul hQ]
  calc
    HahnSeries.C c * -(HahnSeries.single (-(n : ℤ)) 1 * ((P : K⟦X⟧) : LaurentSeries K)) *
        (f₀ : LaurentSeries K) +
      zInfty K * (HahnSeries.C c * (HahnSeries.single (-((n - 1 : ℕ) : ℤ)) 1 *
        ((Q : K⟦X⟧) : LaurentSeries K))) * (f₁ : LaurentSeries K)
      = HahnSeries.C c * HahnSeries.single (-(n : ℤ)) 1 *
          (-((P : K⟦X⟧) : LaurentSeries K) * (f₀ : LaurentSeries K)) +
        HahnSeries.C c * (zInfty K * HahnSeries.single (-((n - 1 : ℕ) : ℤ)) 1) *
          (((Q : K⟦X⟧) : LaurentSeries K) * (f₁ : LaurentSeries K)) := by ring
    _ = HahnSeries.single (-(n : ℤ)) c *
        ((((Q : K⟦X⟧) * f₁ - (P : K⟦X⟧) * f₀ : K⟦X⟧) : LaurentSeries K)) := by
      rw [hz, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
        map_sub, map_mul, map_mul]
      ring

/-- First-row asymptotic Padé relation for `(padeSection2Q00 f n, padeSection2Q01 f n)`:
$Q^{(0)}_0 f_0 + z Q^{(0)}_1 f_1 = O(z^{-n})$ as $z \to \infty$. -/
theorem isBigOInfty_padeSection2_eq1 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0) :
    IsBigOInfty
      (polyAtInfty K (padeSection2Q00 f n) * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K (padeSection2Q01 f n) * (f 1 : LaurentSeries K)) n := by
  let a01 : ℕ → K := fun k ↦ (f 1 * (f 0)⁻¹).coeff k
  let P : K[X] := PowerSeries.padeNumPoly a01 n (n - 1)
  let Q : K[X] := PowerSeries.padeDenPoly a01 n (n - 1)
  by_cases hA : (PowerSeries.padeAMatrix a01 n (n - 1)).det = 0
  · have hQ0 : Q = 0 := by
      ext k
      by_cases hk : k < n
      · rw [PowerSeries.coeff_padeDenPoly, dite_eq_left (by omega),
          PowerSeries.padeDenVec_apply, hA, div_zero, Polynomial.coeff_zero]
      · rw [PowerSeries.coeff_padeDenPoly, dite_eq_right (by omega), Polynomial.coeff_zero]
    have hP0 : P = 0 := by
      ext k
      by_cases hk : k < n + 1
      · simp [P, PowerSeries.coeff_padeNumPoly, hk, PowerSeries.padeNumVec_def,
          Matrix.mulVec, dotProduct, PowerSeries.padeDenVec_apply, hA]
      · simp [P, PowerSeries.coeff_padeNumPoly, hk]
    change IsBigOInfty
      (polyAtInfty K ((-(P.coeff n))⁻¹ • (-(P.reflect n))) * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K ((-(P.coeff n))⁻¹ • (Q.reflect (n - 1))) *
          (f 1 : LaurentSeries K)) n
    rw [hP0, hQ0]
    simp
  · have hBaker := PowerSeries.isBakerPadeApprox_padeNumPoly_padeDenPoly hA
    have hmk : PowerSeries.mk a01 = f 1 * (f 0)⁻¹ :=
      PowerSeries.ext fun k ↦ PowerSeries.coeff_mk k _
    rw [hmk] at hBaker
    have hvan : ∀ k < 2 * n, ((Q : K⟦X⟧) * f 1 - (P : K⟦X⟧) * f 0).coeff k = 0 := by
      intro k hk
      have hf0' : PowerSeries.constantCoeff (f 0) ≠ 0 := by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
      have hid : (Q : K⟦X⟧) * f 1 - (P : K⟦X⟧) * f 0 =
          ((Q : K⟦X⟧) * (f 1 * (f 0)⁻¹) - (P : K⟦X⟧)) * f 0 := by
        rw [sub_mul, mul_assoc (Q : K⟦X⟧), mul_assoc (f 1),
          PowerSeries.inv_mul_cancel (f 0) hf0', mul_one]
      rw [hid, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      have hlt : x < n + (n - 1) + 1 := by omega
      rw [hBaker.coeff_sub_eq_zero hlt, zero_mul]
    have hO2n : IsBigOInfty
        ((((Q : K⟦X⟧) * f 1 - (P : K⟦X⟧) * f 0 : K⟦X⟧) : LaurentSeries K)) (2 * n : ℕ) :=
      (isBigOInfty_powerSeries_iff _ (2 * n)).mpr hvan
    change IsBigOInfty
      (polyAtInfty K ((-(P.coeff n))⁻¹ • (-(P.reflect n))) * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K ((-(P.coeff n))⁻¹ • (Q.reflect (n - 1))) *
          (f 1 : LaurentSeries K)) n
    rw [polyAtInfty_section2_comb (f 0) (f 1) (-(P.coeff n))⁻¹ hn
      (PowerSeries.natDegree_padeNumPoly_le _ _ _) (PowerSeries.natDegree_padeDenPoly_le _ _ _)]
    have hmul := isBigOInfty_single_mul (-(P.coeff n))⁻¹ (-(n : ℤ)) hO2n
    refine isBigOInfty_mono ?_ hmul
    omega

/-- Second-row asymptotic Padé relation for `(padeSection2Q10 f n, padeSection2Q11 f n)`:
$z Q^{(1)}_0 f_0 + Q^{(1)}_1 f_1 = O(z^{-n})$ as $z \to \infty$. -/
theorem isBigOInfty_padeSection2_eq3 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf1 : (f 1).coeff 0 ≠ 0) :
    IsBigOInfty
      (zInfty K * polyAtInfty K (padeSection2Q10 f n) * (f 0 : LaurentSeries K) +
        polyAtInfty K (padeSection2Q11 f n) * (f 1 : LaurentSeries K)) n := by
  rw [add_comm]
  exact isBigOInfty_padeSection2_eq1 (f := ![f 1, f 0]) hn hf1

/-- General-position specialization for the normalization at `0` and exact degree properties
of `padeSection2Q00`, `padeSection2Q01`, `padeSection2Q10`, and `padeSection2Q11`. -/
theorem padeSection2_properties_of_isGeneralPosition {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    (padeSection2Q00 f n).eval 0 = 1 ∧ (padeSection2Q11 f n).eval 0 = 1 ∧
      (padeSection2Q00 f n).natDegree = n ∧ (padeSection2Q01 f n).natDegree = n - 1 ∧
      (padeSection2Q11 f n).natDegree = n ∧ (padeSection2Q10 f n).natDegree = n - 1 := by
  have hN := (isGeneralPosition_iff f).mp hGP
  exact ⟨eval_zero_padeSection2Q00 hn hf0 (hN ![n, n]) (hN ![n, n - 1]),
    eval_zero_padeSection2Q11 hn hf1 (hN ![n, n]) (hN ![n - 1, n]),
    natDegree_padeSection2Q00 hn hf0 hf1 (hN ![n, n]) (hN ![n, n - 1]),
    natDegree_padeSection2Q01 hn hf0 (hN ![n, n]) (hN ![n, n - 1]),
    natDegree_padeSection2Q11 hn hf0 hf1 (hN ![n, n]) (hN ![n - 1, n]),
    natDegree_padeSection2Q10 hn hf1 (hN ![n, n]) (hN ![n - 1, n])⟩

end Section2Construction

/-! ### 3. Nonvanishing at `0` and exact-degree deductions -/

section Section2Deductions

/-- Degree-shift division lemma: when `Q0 = Polynomial.X * Qtilde` and
`Q0 * f₀ + z * Q1 * f₁ = O(z^{-n})`, dividing by `z * f₀` yields
$\tilde{Q}_0 + Q_1 (f_1 / f_0) = O(z^{-(n + 1)})$ as $z \to \infty$. -/
theorem isBigOInfty_section2_eq2_of_eq_X_mul {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} (hf0 : (f 0).coeff 0 ≠ 0) {n : ℕ}
    {Qtilde Q1 : K[X]}
    (heq1 : IsBigOInfty
      (polyAtInfty K (Polynomial.X * Qtilde) * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) n) :
    IsBigOInfty
      (polyAtInfty K Qtilde +
        polyAtInfty K Q1 * ((f 1 * (f 0)⁻¹ : K⟦X⟧) : LaurentSeries K)) (n + 1) := by
  have hz_factor :
      polyAtInfty K (Polynomial.X * Qtilde) * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K) =
        zInfty K * (polyAtInfty K Qtilde * (f 0 : LaurentSeries K) +
          polyAtInfty K Q1 * (f 1 : LaurentSeries K)) := by
    rw [map_mul, polyAtInfty_X]
    ring
  rw [hz_factor] at heq1
  have hshift := isBigOInfty_single_mul (1 : K) 1 heq1
  have hsingle_z : HahnSeries.single (1 : ℤ) (1 : K) * zInfty K = 1 := by
    rw [zInfty_def, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
      HahnSeries.single_zero_one]
  have hsum : IsBigOInfty
      (polyAtInfty K Qtilde * (f 0 : LaurentSeries K) +
        polyAtInfty K Q1 * (f 1 : LaurentSeries K)) (n + 1 : ℤ) := by
    rw [← mul_assoc, hsingle_z, one_mul, add_comm (1 : ℤ)] at hshift
    exact hshift
  have hmul := isBigOInfty_mul hsum (isBigOInfty_powerSeries ((f 0)⁻¹))
  have hid : (polyAtInfty K Qtilde * (f 0 : LaurentSeries K) +
      polyAtInfty K Q1 * (f 1 : LaurentSeries K)) * (((f 0)⁻¹ : K⟦X⟧) : LaurentSeries K) =
      polyAtInfty K Qtilde +
        polyAtInfty K Q1 * ((f 1 * (f 0)⁻¹ : K⟦X⟧) : LaurentSeries K) := by
    rw [add_mul, mul_assoc (polyAtInfty K Qtilde), powerSeries_mul_inv_laurent hf0, mul_one,
      mul_assoc (polyAtInfty K Q1), map_mul]
  rw [hid, add_zero] at hmul
  exact hmul

/-- Nonvanishing at `0` for the first-row Padé relation: under `IsTypeINormal f ![n, n]`, any
nonzero pair `(Q0, Q1)` with `Q0.natDegree ≤ n`, `Q1.natDegree ≤ n - 1`, and
`Q0 * f₀ + z * Q1 * f₁ = O(z^{-n})` satisfies `Q0.eval 0 ≠ 0`. -/
theorem eval_zero_ne_zero_of_section2_eq1 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hN : IsTypeINormal f ![n, n])
    {Q0 Q1 : K[X]} (hne : Q0 ≠ 0 ∨ Q1 ≠ 0)
    (hdeg0 : Q0.natDegree ≤ n) (hdeg1 : Q1.natDegree ≤ n - 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q0 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) n) :
    Q0.eval 0 ≠ 0 := by
  intro hev0
  have hdvd : Polynomial.X ∣ Q0 :=
    Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨Qtilde, hQ0⟩ := hdvd
  have hdeg_tilde : Qtilde.natDegree ≤ n - 1 := by
    by_cases ht : Qtilde = 0
    · simp [ht]
    · have hmul_deg : (Polynomial.X * Qtilde).natDegree = Qtilde.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero ht, Polynomial.natDegree_X, add_comm]
      rw [← hQ0] at hmul_deg
      omega
  rw [hQ0] at heq1
  have heq2 := isBigOInfty_section2_eq2_of_eq_X_mul hf0 heq1
  have hclear : IsBigOInfty
      (polyAtInfty K Qtilde * (f 0 : LaurentSeries K) +
        polyAtInfty K Q1 * (f 1 : LaurentSeries K)) (n + 1 : ℤ) := by
    have hmul := isBigOInfty_mul heq2 (isBigOInfty_powerSeries (f 0))
    have hid : (polyAtInfty K Qtilde +
        polyAtInfty K Q1 * ((f 1 * (f 0)⁻¹ : K⟦X⟧) : LaurentSeries K)) *
        (f 0 : LaurentSeries K) =
        polyAtInfty K Qtilde * (f 0 : LaurentSeries K) +
          polyAtInfty K Q1 * (f 1 : LaurentSeries K) := by
      rw [add_mul, mul_assoc (polyAtInfty K Q1), map_mul, mul_assoc (f 1 : LaurentSeries K)]
      have hinv : (((f 0)⁻¹ : K⟦X⟧) : LaurentSeries K) * (f 0 : LaurentSeries K) = 1 := by
        rw [mul_comm, powerSeries_mul_inv_laurent hf0]
      rw [hinv, mul_one]
    rw [hid, add_zero] at hmul
    exact hmul
  have hrefl := isBigOInfty_single_mul (1 : K) ((n - 1 : ℕ) : ℤ) hclear
  have hLHS : HahnSeries.single ((n - 1 : ℕ) : ℤ) (1 : K) *
      (polyAtInfty K Qtilde * (f 0 : LaurentSeries K) +
        polyAtInfty K Q1 * (f 1 : LaurentSeries K)) =
      (((Qtilde.reflect (n - 1) : K[X]) : K⟦X⟧) * f 0 +
        ((Q1.reflect (n - 1) : K[X]) : K⟦X⟧) * f 1 : K⟦X⟧) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      single_mul_polyAtInfty_eq_reflect hdeg_tilde,
      single_mul_polyAtInfty_eq_reflect hdeg1,
      map_add, map_mul, map_mul]
  rw [hLHS] at hrefl
  have h2n : IsBigOInfty
      ((((Qtilde.reflect (n - 1) : K[X]) : K⟦X⟧) * f 0 +
        ((Q1.reflect (n - 1) : K[X]) : K⟦X⟧) * f 1 : K⟦X⟧) : LaurentSeries K) (2 * n : ℕ) :=
    isBigOInfty_mono (by omega) hrefl
  have hvan_k := (isBigOInfty_powerSeries_iff _ (2 * n)).mp h2n
  have hnat_A0 : (Qtilde.reflect (n - 1)).natDegree < n := by
    have h := Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg_tilde)
    omega
  have hnat_A1 : (Q1.reflect (n - 1)).natDegree < n := by
    have h := Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg1)
    omega
  have hdeg_A0 : Qtilde.reflect (n - 1) ∈ Polynomial.degreeLT K n :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hnat_A0))
  have hdeg_A1 : Q1.reflect (n - 1) ∈ Polynomial.degreeLT K n :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hnat_A1))
  have hdeg_pair : ∀ j : Fin 2,
      ![Qtilde.reflect (n - 1), Q1.reflect (n - 1)] j ∈ Polynomial.degreeLT K (![n, n] j) := by
    intro j
    rcases j with ⟨_ | _ | j, hj⟩ <;> [exact hdeg_A0; exact hdeg_A1; omega]
  have hvan_pair : ∀ k < ∑ j : Fin 2, ![n, n] j,
      (∑ j : Fin 2, (![Qtilde.reflect (n - 1), Q1.reflect (n - 1)] j : K⟦X⟧) * f j).coeff k =
        0 := by
    intro k hk
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢
    exact hvan_k k (by omega)
  have hzero := (isTypeINormal_iff f ![n, n]).mp hN
    ![Qtilde.reflect (n - 1), Q1.reflect (n - 1)] hdeg_pair hvan_pair
  have h0 : Qtilde.reflect (n - 1) = 0 := hzero 0
  have h1 : Q1.reflect (n - 1) = 0 := hzero 1
  have ht0 : Qtilde = 0 := by
    rw [← Polynomial.reflect_reflect (N := n - 1) (p := Qtilde), h0, Polynomial.reflect_zero]
  have hq1_0 : Q1 = 0 := by
    rw [← Polynomial.reflect_reflect (N := n - 1) (p := Q1), h1, Polynomial.reflect_zero]
  rw [ht0, mul_zero] at hQ0
  rcases hne with h | h
  · exact h hQ0
  · exact h hq1_0

private lemma exists_X_mul_degreeLT_of_reflect_coeff_zero {K : Type*} [Field K]
    {P : K[X]} {N : ℕ} (hP : P.natDegree ≤ N) (hPN : P.coeff N = 0) :
    ∃ A : K[X], P.reflect N = Polynomial.X * A ∧ A ∈ Polynomial.degreeLT K N := by
  rcases N with _ | M
  · have hP0 : P = 0 := by
      ext k
      rcases k with _ | k
      · exact hPN
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨0, by simp [hP0], Submodule.zero_mem _⟩
  · have hrefl_deg : (P.reflect (M + 1)).natDegree ≤ M + 1 :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl hP)
    have hrefl_0 : (P.reflect (M + 1)).coeff 0 = 0 := by
      rw [Polynomial.coeff_reflect, Polynomial.revAt_zero]
      exact hPN
    obtain ⟨A, hA⟩ := Polynomial.X_dvd_iff.mpr hrefl_0
    refine ⟨A, hA, ?_⟩
    by_cases hA0 : A = 0
    · rw [hA0]
      exact Submodule.zero_mem _
    · have hAdeg : A.natDegree < M + 1 := by
        have hmul : (Polynomial.X * A).natDegree = A.natDegree + 1 := by
          rw [Polynomial.natDegree_X_mul hA0]
        rw [← hA] at hmul
        omega
      exact Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hAdeg))

private lemma coeff_top_ne_zero_of_section2_eq1 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN0 : IsTypeINormal f ![n, n - 1])
    {Q0 Q1 : K[X]} (hne : Q0 ≠ 0 ∨ Q1 ≠ 0)
    (hdeg0 : Q0.natDegree ≤ n) (hdeg1 : Q1.natDegree ≤ n - 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q0 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) n) :
    Q0.coeff n ≠ 0 ∧ Q1.coeff (n - 1) ≠ 0 := by
  have hrefl := isBigOInfty_single_mul (1 : K) (n : ℤ) heq1
  have hz : HahnSeries.single (n : ℤ) (1 : K) * zInfty K =
      HahnSeries.single ((n - 1 : ℕ) : ℤ) 1 := by
    rw [zInfty_def, HahnSeries.single_mul_single, one_mul,
      show (n : ℤ) + -1 = ((n - 1 : ℕ) : ℤ) by omega]
  have hLHS : HahnSeries.single (n : ℤ) (1 : K) *
      (polyAtInfty K Q0 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) =
      (((Q0.reflect n : K[X]) : K⟦X⟧) * f 0 +
        ((Q1.reflect (n - 1) : K[X]) : K⟦X⟧) * f 1 : K⟦X⟧) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc (HahnSeries.single (n : ℤ) 1),
      ← mul_assoc (HahnSeries.single (n : ℤ) 1) (zInfty K),
      single_mul_polyAtInfty_eq_reflect hdeg0, hz,
      single_mul_polyAtInfty_eq_reflect hdeg1, map_add, map_mul, map_mul]
  rw [hLHS] at hrefl
  have h2n : IsBigOInfty
      ((((Q0.reflect n : K[X]) : K⟦X⟧) * f 0 +
        ((Q1.reflect (n - 1) : K[X]) : K⟦X⟧) * f 1 : K⟦X⟧) : LaurentSeries K) (2 * n : ℕ) :=
    isBigOInfty_mono (by omega) hrefl
  have hvan_k := (isBigOInfty_powerSeries_iff _ (2 * n)).mp h2n
  have hc0 : Q0.coeff n * (f 0).coeff 0 + Q1.coeff (n - 1) * (f 1).coeff 0 = 0 := by
    have hk0 := hvan_k 0 (by omega)
    simp only [map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_zero] at hk0
    exact hk0
  have hequiv : Q0.coeff n = 0 ↔ Q1.coeff (n - 1) = 0 := by
    constructor
    · intro h0
      rw [h0, zero_mul, zero_add] at hc0
      exact (mul_eq_zero.mp hc0).resolve_right hf1
    · intro h1
      rw [h1, zero_mul, add_zero] at hc0
      exact (mul_eq_zero.mp hc0).resolve_right hf0
  have hne_n : Q0.coeff n ≠ 0 := by
    intro hQ0n
    have hQ1n : Q1.coeff (n - 1) = 0 := hequiv.mp hQ0n
    obtain ⟨A0, hA0_eq, hA0_mem⟩ := exists_X_mul_degreeLT_of_reflect_coeff_zero hdeg0 hQ0n
    obtain ⟨A1, hA1_eq, hA1_mem⟩ := exists_X_mul_degreeLT_of_reflect_coeff_zero hdeg1 hQ1n
    have hvan_drop : ∀ k < ∑ j : Fin 2, ![n, n - 1] j,
        (∑ j : Fin 2, (![A0, A1] j : K⟦X⟧) * f j).coeff k = 0 := by
      intro k hk
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢
      have hk1 := hvan_k (k + 1) (by omega)
      rw [hA0_eq, hA1_eq, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X] at hk1
      have hfac : ((PowerSeries.X : K⟦X⟧) * (A0 : K⟦X⟧) * f 0 +
          (PowerSeries.X : K⟦X⟧) * (A1 : K⟦X⟧) * f 1) =
          PowerSeries.X * ((A0 : K⟦X⟧) * f 0 + (A1 : K⟦X⟧) * f 1) := by ring
      rw [hfac, ← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.coeff_X_pow_mul'] at hk1
      simpa using hk1
    have hdeg_pair : ∀ j : Fin 2, ![A0, A1] j ∈ Polynomial.degreeLT K (![n, n - 1] j) := by
      intro j
      rcases j with ⟨_ | _ | j, hj⟩ <;> [exact hA0_mem; exact hA1_mem; omega]
    have hzero := (isTypeINormal_iff f ![n, n - 1]).mp hN0 ![A0, A1] hdeg_pair hvan_drop
    have hA0_0 : A0 = 0 := hzero 0
    have hA1_0 : A1 = 0 := hzero 1
    have hQ0_0 : Q0 = 0 := by
      rw [← Polynomial.reflect_reflect (N := n) (p := Q0), hA0_eq, hA0_0, mul_zero,
        Polynomial.reflect_zero]
    have hQ1_0 : Q1 = 0 := by
      rw [← Polynomial.reflect_reflect (N := n - 1) (p := Q1), hA1_eq, hA1_0, mul_zero,
        Polynomial.reflect_zero]
    rcases hne with h | h
    · exact h hQ0_0
    · exact h hQ1_0
  exact ⟨hne_n, fun h1 ↦ hne_n (hequiv.mpr h1)⟩

/-- Exact degree `Q0.natDegree = n` for any nonzero pair `(Q0, Q1)` with `Q0.natDegree ≤ n`,
`Q1.natDegree ≤ n - 1`, and `Q0 * f₀ + z * Q1 * f₁ = O(z^{-n})` under `IsTypeINormal f ![n, n - 1]`.
-/
theorem natDegree_fst_eq_of_section2_eq1 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN0 : IsTypeINormal f ![n, n - 1])
    {Q0 Q1 : K[X]} (hne : Q0 ≠ 0 ∨ Q1 ≠ 0)
    (hdeg0 : Q0.natDegree ≤ n) (hdeg1 : Q1.natDegree ≤ n - 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q0 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) n) :
    Q0.natDegree = n :=
  le_antisymm hdeg0
    (Polynomial.le_natDegree_of_ne_zero
      (coeff_top_ne_zero_of_section2_eq1 hn hf0 hf1 hN0 hne hdeg0 hdeg1 heq1).1)

/-- Exact degree `Q1.natDegree = n - 1` for any nonzero pair `(Q0, Q1)` with `Q0.natDegree ≤ n`,
`Q1.natDegree ≤ n - 1`, and `Q0 * f₀ + z * Q1 * f₁ = O(z^{-n})` under `IsTypeINormal f ![n, n - 1]`.
-/
theorem natDegree_snd_eq_of_section2_eq1 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN0 : IsTypeINormal f ![n, n - 1])
    {Q0 Q1 : K[X]} (hne : Q0 ≠ 0 ∨ Q1 ≠ 0)
    (hdeg0 : Q0.natDegree ≤ n) (hdeg1 : Q1.natDegree ≤ n - 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q0 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) n) :
    Q1.natDegree = n - 1 :=
  le_antisymm hdeg1
    (Polynomial.le_natDegree_of_ne_zero
      (coeff_top_ne_zero_of_section2_eq1 hn hf0 hf1 hN0 hne hdeg0 hdeg1 heq1).2)

/-- Combined first-row Padé deduction: nonvanishing `Q0.eval 0 ≠ 0` and exact degrees
`Q0.natDegree = n`, `Q1.natDegree = n - 1` for any nonzero solution `(Q0, Q1)`. -/
theorem section2_eq1_nonvanishing_and_natDegree {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN0 : IsTypeINormal f ![n, n - 1])
    {Q0 Q1 : K[X]} (hne : Q0 ≠ 0 ∨ Q1 ≠ 0)
    (hdeg0 : Q0.natDegree ≤ n) (hdeg1 : Q1.natDegree ≤ n - 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q0 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q1 * (f 1 : LaurentSeries K)) n) :
    Q0.eval 0 ≠ 0 ∧ Q0.natDegree = n ∧ Q1.natDegree = n - 1 :=
  ⟨eval_zero_ne_zero_of_section2_eq1 hn hf0 hN hne hdeg0 hdeg1 heq1,
    natDegree_fst_eq_of_section2_eq1 hn hf0 hf1 hN0 hne hdeg0 hdeg1 heq1,
    natDegree_snd_eq_of_section2_eq1 hn hf0 hf1 hN0 hne hdeg0 hdeg1 heq1⟩

/-- Nonvanishing at `0` for the second-row Padé relation: under `IsTypeINormal f ![n, n]`, any
nonzero pair `(Q10, Q11)` with `Q10.natDegree ≤ n - 1`, `Q11.natDegree ≤ n`, and
`z * Q10 * f₀ + Q11 * f₁ = O(z^{-n})` satisfies `Q11.eval 0 ≠ 0`. -/
theorem eval_zero_ne_zero_of_section2_eq3 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf1 : (f 1).coeff 0 ≠ 0) (hN : IsTypeINormal f ![n, n])
    {Q10 Q11 : K[X]} (hne : Q10 ≠ 0 ∨ Q11 ≠ 0)
    (hdeg10 : Q10.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    Q11.eval 0 ≠ 0 := by
  rw [add_comm] at heq3
  exact eval_zero_ne_zero_of_section2_eq1 (f := ![f 1, f 0]) hn hf1
    ((isTypeINormal_fin2_swap f n n).mpr hN) hne.symm hdeg11 hdeg10 heq3

/-- Exact degree `Q10.natDegree = n - 1` for any nonzero pair `(Q10, Q11)` satisfying the
second-row Padé relation under `IsTypeINormal f ![n - 1, n]`. -/
theorem natDegree_fst_eq_of_section2_eq3 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN1 : IsTypeINormal f ![n - 1, n])
    {Q10 Q11 : K[X]} (hne : Q10 ≠ 0 ∨ Q11 ≠ 0)
    (hdeg10 : Q10.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    Q10.natDegree = n - 1 := by
  rw [add_comm] at heq3
  exact natDegree_snd_eq_of_section2_eq1 (f := ![f 1, f 0]) hn hf1 hf0
    ((isTypeINormal_fin2_swap f (n - 1) n).mpr hN1) hne.symm hdeg11 hdeg10 heq3

/-- Exact degree `Q11.natDegree = n` for any nonzero pair `(Q10, Q11)` satisfying the second-row
Padé relation under `IsTypeINormal f ![n - 1, n]`. -/
theorem natDegree_snd_eq_of_section2_eq3 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN1 : IsTypeINormal f ![n - 1, n])
    {Q10 Q11 : K[X]} (hne : Q10 ≠ 0 ∨ Q11 ≠ 0)
    (hdeg10 : Q10.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    Q11.natDegree = n := by
  rw [add_comm] at heq3
  exact natDegree_fst_eq_of_section2_eq1 (f := ![f 1, f 0]) hn hf1 hf0
    ((isTypeINormal_fin2_swap f (n - 1) n).mpr hN1) hne.symm hdeg11 hdeg10 heq3

/-- Combined second-row Padé deduction: nonvanishing `Q11.eval 0 ≠ 0` and exact degrees
`Q11.natDegree = n`, `Q10.natDegree = n - 1` for any nonzero solution `(Q10, Q11)`. -/
theorem section2_eq3_nonvanishing_and_natDegree {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hN : IsTypeINormal f ![n, n]) (hN1 : IsTypeINormal f ![n - 1, n])
    {Q10 Q11 : K[X]} (hne : Q10 ≠ 0 ∨ Q11 ≠ 0)
    (hdeg10 : Q10.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    Q11.eval 0 ≠ 0 ∧ Q11.natDegree = n ∧ Q10.natDegree = n - 1 :=
  ⟨eval_zero_ne_zero_of_section2_eq3 hn hf1 hN hne hdeg10 hdeg11 heq3,
    natDegree_snd_eq_of_section2_eq3 hn hf0 hf1 hN1 hne hdeg10 hdeg11 heq3,
    natDegree_fst_eq_of_section2_eq3 hn hf0 hf1 hN1 hne hdeg10 hdeg11 heq3⟩

end Section2Deductions

/-! ### 4. Unimodular matrix $M(z) \in \mathrm{GL}(2, K[z])$ -/

section PadeMatrixGL

/-- The $2 \times 2$ polynomial Padé matrix $M(z)$ with top row `(Q00, X * Q01)` and bottom row
`(X * Q10, Q11)`. -/
noncomputable def suetinPadeMatrix {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X]) :
    Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Q00 else Polynomial.X * Q01)
    else (if j = 0 then Polynomial.X * Q10 else Q11)

/-- The explicit adjugate polynomial matrix `M⁻¹(z)` with top row `(Q11, -(X * Q01))` and bottom
row `(-(X * Q10), Q00)`. -/
noncomputable def suetinPadeMatrixInv {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X]) :
    Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Q11 else -(Polynomial.X * Q01))
    else (if j = 0 then -(Polynomial.X * Q10) else Q00)

theorem suetinPadeMatrix_def {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X]) :
    suetinPadeMatrix Q00 Q01 Q10 Q11 = Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then Q00 else Polynomial.X * Q01)
      else (if j = 0 then Polynomial.X * Q10 else Q11)) := by rfl

@[simp, grind =]
theorem suetinPadeMatrix_apply {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X])
    (i j : Fin 2) :
    suetinPadeMatrix Q00 Q01 Q10 Q11 i j =
      if i = 0 then (if j = 0 then Q00 else Polynomial.X * Q01)
      else (if j = 0 then Polynomial.X * Q10 else Q11) := by rfl

theorem suetinPadeMatrixInv_def {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X]) :
    suetinPadeMatrixInv Q00 Q01 Q10 Q11 = Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then Q11 else -(Polynomial.X * Q01))
      else (if j = 0 then -(Polynomial.X * Q10) else Q00)) := by rfl

@[simp, grind =]
theorem suetinPadeMatrixInv_apply {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X])
    (i j : Fin 2) :
    suetinPadeMatrixInv Q00 Q01 Q10 Q11 i j =
      if i = 0 then (if j = 0 then Q11 else -(Polynomial.X * Q01))
      else (if j = 0 then -(Polynomial.X * Q10) else Q00) := by rfl

/-- Determinant formula for `suetinPadeMatrix`. -/
theorem suetinPadeMatrix_det {R : Type*} [CommRing R] (Q00 Q01 Q10 Q11 : R[X]) :
    (suetinPadeMatrix Q00 Q01 Q10 Q11).det = Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.det_fin_two]
  simp only [suetinPadeMatrix_apply, ↓reduceIte, h10]
  ring

/-- Right inverse identity `suetinPadeMatrix * suetinPadeMatrixInv = 1` from unit determinant. -/
theorem suetinPadeMatrix_mul_suetinPadeMatrixInv_eq_one_of_det_eq_one {R : Type*} [CommRing R]
    {Q00 Q01 Q10 Q11 : R[X]} (hdet : Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1) :
    suetinPadeMatrix Q00 Q01 Q10 Q11 * suetinPadeMatrixInv Q00 Q01 Q10 Q11 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, suetinPadeMatrix_apply,
    suetinPadeMatrixInv_apply, Matrix.one_apply, ↓reduceIte, h10, h01]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc
      Q00 * Q11 + Polynomial.X * Q01 * -(Polynomial.X * Q10) =
          Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 := by ring
      _ = 1 := hdet
  · ring
  · ring
  · calc
      Polynomial.X * Q10 * -(Polynomial.X * Q01) + Q11 * Q00 =
          Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 := by ring
      _ = 1 := hdet

/-- Left inverse identity `suetinPadeMatrixInv * suetinPadeMatrix = 1` from unit determinant. -/
theorem suetinPadeMatrixInv_mul_suetinPadeMatrix_eq_one_of_det_eq_one {R : Type*} [CommRing R]
    {Q00 Q01 Q10 Q11 : R[X]} (hdet : Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1) :
    suetinPadeMatrixInv Q00 Q01 Q10 Q11 * suetinPadeMatrix Q00 Q01 Q10 Q11 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, suetinPadeMatrix_apply,
    suetinPadeMatrixInv_apply, Matrix.one_apply, ↓reduceIte, h10, h01]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc
      Q11 * Q00 + -(Polynomial.X * Q01) * (Polynomial.X * Q10) =
          Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 := by ring
      _ = 1 := hdet
  · ring
  · ring
  · calc
      -(Polynomial.X * Q10) * (Polynomial.X * Q01) + Q00 * Q11 =
          Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 := by ring
      _ = 1 := hdet

/-- Package `suetinPadeMatrix` as an element of `Matrix.GeneralLinearGroup (Fin 2) R[X]` when
`Q00 * Q11 - X ^ 2 * Q01 * Q10 = 1`. -/
noncomputable def suetinPadeMatrixGL {R : Type*} [CommRing R] {Q00 Q01 Q10 Q11 : R[X]}
    (hdet : Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1) :
    Matrix.GeneralLinearGroup (Fin 2) R[X] where
  val := suetinPadeMatrix Q00 Q01 Q10 Q11
  inv := suetinPadeMatrixInv Q00 Q01 Q10 Q11
  val_inv := suetinPadeMatrix_mul_suetinPadeMatrixInv_eq_one_of_det_eq_one hdet
  inv_val := suetinPadeMatrixInv_mul_suetinPadeMatrix_eq_one_of_det_eq_one hdet

@[simp]
theorem coe_suetinPadeMatrixGL {R : Type*} [CommRing R] {Q00 Q01 Q10 Q11 : R[X]}
    (hdet : Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1) :
    ((suetinPadeMatrixGL hdet : Matrix.GeneralLinearGroup (Fin 2) R[X]) :
      Matrix (Fin 2) (Fin 2) R[X]) = suetinPadeMatrix Q00 Q01 Q10 Q11 := by rfl

/-- Coercion of `(suetinPadeMatrixGL hdet)⁻¹` to a `2 × 2` polynomial matrix equals
`suetinPadeMatrixInv`. -/
theorem coe_inv_suetinPadeMatrixGL {R : Type*} [CommRing R] {Q00 Q01 Q10 Q11 : R[X]}
    (hdet : Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1) :
    (((suetinPadeMatrixGL hdet)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R[X]) :
      Matrix (Fin 2) (Fin 2) R[X]) = suetinPadeMatrixInv Q00 Q01 Q10 Q11 := by rfl

/-- Boundedness at infinity of the determinant polynomial: for any polynomials with
`Q01.natDegree ≤ n - 1`, `Q11.natDegree ≤ n` satisfying the two asymptotic Padé relations of
order `O(z^{-n})`, `Q00 * Q11 - X ^ 2 * Q01 * Q10 = O(1)` as $z \to \infty$. -/
theorem isBigOInfty_section2_eq4 {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    {Q00 Q01 Q10 Q11 : K[X]}
    (hdeg01 : Q01.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    IsBigOInfty (polyAtInfty K (Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10)) 0 := by
  have hq11 : IsBigOInfty (polyAtInfty K Q11) (-(n : ℤ)) :=
    isBigOInfty_polyAtInfty hdeg11
  have hzq01 : IsBigOInfty (zInfty K * polyAtInfty K Q01) (-(n : ℤ)) := by
    have h1 := isBigOInfty_zInfty_mul (isBigOInfty_polyAtInfty hdeg01)
    exact isBigOInfty_mono (by omega) h1
  have ht1 : IsBigOInfty
      (polyAtInfty K Q11 * (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K))) 0 := by
    simpa using isBigOInfty_mul hq11 heq1
  have ht2 : IsBigOInfty
      ((zInfty K * polyAtInfty K Q01) * (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K))) 0 := by
    simpa using isBigOInfty_mul hzq01 heq3
  have hsub := isBigOInfty_sub ht1 ht2
  have hcomb := isBigOInfty_mul hsub (isBigOInfty_powerSeries ((f 0)⁻¹))
  have hid :
      (polyAtInfty K Q11 * (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
          zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) -
        (zInfty K * polyAtInfty K Q01) *
          (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
            polyAtInfty K Q11 * (f 1 : LaurentSeries K))) *
        (((f 0)⁻¹ : K⟦X⟧) : LaurentSeries K) =
        polyAtInfty K (Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10) := by
    have hmul :
        polyAtInfty K Q11 * (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
            zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) -
          (zInfty K * polyAtInfty K Q01) *
            (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
              polyAtInfty K Q11 * (f 1 : LaurentSeries K)) =
          polyAtInfty K (Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10) * (f 0 : LaurentSeries K) := by
      simp only [map_sub, map_mul, map_pow, polyAtInfty_X]
      ring
    rw [hmul, mul_assoc, powerSeries_mul_inv_laurent hf0, mul_one]
  rw [hid, add_zero] at hcomb
  exact hcomb

/-- Exact determinant polynomial identity: for any polynomials satisfying the two asymptotic
Padé relations of order `O(z^{-n})`, the degree bounds `Q01.natDegree ≤ n - 1` and
`Q11.natDegree ≤ n`, and the normalizations `Q00.eval 0 = 1` and `Q11.eval 0 = 1`, we have
`Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1`. -/
theorem section2_det_poly_eq_one {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    {Q00 Q01 Q10 Q11 : K[X]}
    (hdeg01 : Q01.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heval00 : Q00.eval 0 = 1) (heval11 : Q11.eval 0 = 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10 = 1 := by
  have hC := eq_C_of_polyAtInfty_isBigOInfty_zero
    (isBigOInfty_section2_eq4 hn hf0 hdeg01 hdeg11 heq1 heq3)
  have hev : (Q00 * Q11 - Polynomial.X ^ 2 * Q01 * Q10).eval 0 = 1 := by
    simp [heval00, heval11]
  rw [hC, hev, map_one]

/-- Determinant identity `(suetinPadeMatrix Q00 Q01 Q10 Q11).det = 1` for arbitrary zero-normalized
polynomial pairs satisfying the two asymptotic Padé relations at $z = \infty$. -/
theorem det_suetinPadeMatrix_eq_one {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    {Q00 Q01 Q10 Q11 : K[X]}
    (hdeg01 : Q01.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heval00 : Q00.eval 0 = 1) (heval11 : Q11.eval 0 = 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    (suetinPadeMatrix Q00 Q01 Q10 Q11).det = 1 := by
  rw [suetinPadeMatrix_det]
  exact section2_det_poly_eq_one hn hf0 hdeg01 hdeg11 heval00 heval11 heq1 heq3

/-- Right inverse identity `suetinPadeMatrix * suetinPadeMatrixInv = 1` for arbitrary
zero-normalized polynomial pairs satisfying the two asymptotic Padé relations at $z = \infty$. -/
theorem suetinPadeMatrix_mul_suetinPadeMatrixInv_eq_one {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    {Q00 Q01 Q10 Q11 : K[X]}
    (hdeg01 : Q01.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heval00 : Q00.eval 0 = 1) (heval11 : Q11.eval 0 = 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    suetinPadeMatrix Q00 Q01 Q10 Q11 * suetinPadeMatrixInv Q00 Q01 Q10 Q11 = 1 :=
  suetinPadeMatrix_mul_suetinPadeMatrixInv_eq_one_of_det_eq_one
    (section2_det_poly_eq_one hn hf0 hdeg01 hdeg11 heval00 heval11 heq1 heq3)

/-- Left inverse identity `suetinPadeMatrixInv * suetinPadeMatrix = 1` for arbitrary
zero-normalized polynomial pairs satisfying the two asymptotic Padé relations at $z = \infty$. -/
theorem suetinPadeMatrixInv_mul_suetinPadeMatrix_eq_one {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (hf0 : (f 0).coeff 0 ≠ 0)
    {Q00 Q01 Q10 Q11 : K[X]}
    (hdeg01 : Q01.natDegree ≤ n - 1) (hdeg11 : Q11.natDegree ≤ n)
    (heval00 : Q00.eval 0 = 1) (heval11 : Q11.eval 0 = 1)
    (heq1 : IsBigOInfty
      (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
        zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) n)
    (heq3 : IsBigOInfty
      (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
        polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    suetinPadeMatrixInv Q00 Q01 Q10 Q11 * suetinPadeMatrix Q00 Q01 Q10 Q11 = 1 :=
  suetinPadeMatrixInv_mul_suetinPadeMatrix_eq_one_of_det_eq_one
    (section2_det_poly_eq_one hn hf0 hdeg01 hdeg11 heval00 heval11 heq1 heq3)

/-- Unimodular matrix `M(z) ∈ GL(2, K[X])` built from `padeSection2Q00`, `padeSection2Q01`,
`padeSection2Q10`, and `padeSection2Q11` when `f : Fin 2 → K⟦X⟧` is in general position with
`(f 0).coeff 0 ≠ 0` and `(f 1).coeff 0 ≠ 0`. -/
noncomputable def padeSection2MatrixGL {K : Type*} [Field K]
    (f : Fin 2 → K⟦X⟧) {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    Matrix.GeneralLinearGroup (Fin 2) K[X] :=
  let hN := (isGeneralPosition_iff f).mp hGP
  suetinPadeMatrixGL
    (section2_det_poly_eq_one hn hf0
      (natDegree_padeSection2Q01_le f n)
      (natDegree_padeSection2Q11_le f n)
      (eval_zero_padeSection2Q00 hn hf0 (hN ![n, n]) (hN ![n, n - 1]))
      (eval_zero_padeSection2Q11 hn hf1 (hN ![n, n]) (hN ![n - 1, n]))
      (isBigOInfty_padeSection2_eq1 hn hf0)
      (isBigOInfty_padeSection2_eq3 hn hf1))

@[simp]
theorem coe_padeSection2MatrixGL {K : Type*} [Field K]
    (f : Fin 2 → K⟦X⟧) {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    ((padeSection2MatrixGL f hn hf0 hf1 hGP : Matrix.GeneralLinearGroup (Fin 2) K[X]) :
      Matrix (Fin 2) (Fin 2) K[X]) =
      suetinPadeMatrix (padeSection2Q00 f n) (padeSection2Q01 f n)
        (padeSection2Q10 f n) (padeSection2Q11 f n) := by rfl

/-- Coercion of `(padeSection2MatrixGL f hn hf0 hf1 hGP)⁻¹` to a `2 × 2` polynomial matrix
equals `suetinPadeMatrixInv` on `padeSection2Q00`, `padeSection2Q01`, `padeSection2Q10`, and
`padeSection2Q11`. -/
theorem coe_inv_padeSection2MatrixGL {K : Type*} [Field K]
    (f : Fin 2 → K⟦X⟧) {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    (((padeSection2MatrixGL f hn hf0 hf1 hGP)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K[X]) :
      Matrix (Fin 2) (Fin 2) K[X]) =
      suetinPadeMatrixInv (padeSection2Q00 f n) (padeSection2Q01 f n)
        (padeSection2Q10 f n) (padeSection2Q11 f n) := by rfl

/-- Unit determinant `det M(z) = 1` instantiated on `padeSection2Q00`, `padeSection2Q01`,
`padeSection2Q10`, and `padeSection2Q11` under `IsGeneralPosition f`. -/
theorem padeSection2_det_eq_one_of_isGeneralPosition {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    (suetinPadeMatrix (padeSection2Q00 f n) (padeSection2Q01 f n)
      (padeSection2Q10 f n) (padeSection2Q11 f n)).det = 1 := by
  have hN := (isGeneralPosition_iff f).mp hGP
  rw [suetinPadeMatrix_det]
  exact section2_det_poly_eq_one hn hf0
    (natDegree_padeSection2Q01_le f n)
    (natDegree_padeSection2Q11_le f n)
    (eval_zero_padeSection2Q00 hn hf0 (hN ![n, n]) (hN ![n, n - 1]))
    (eval_zero_padeSection2Q11 hn hf1 (hN ![n, n]) (hN ![n - 1, n]))
    (isBigOInfty_padeSection2_eq1 hn hf0)
    (isBigOInfty_padeSection2_eq3 hn hf1)

/-- Right inverse identity `M(z) * M⁻¹(z) = 1` instantiated on `padeSection2Q00`, `padeSection2Q01`,
`padeSection2Q10`, and `padeSection2Q11` under `IsGeneralPosition f`. -/
theorem padeSection2_mul_inv_eq_one_of_isGeneralPosition {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    suetinPadeMatrix (padeSection2Q00 f n) (padeSection2Q01 f n)
        (padeSection2Q10 f n) (padeSection2Q11 f n) *
      suetinPadeMatrixInv (padeSection2Q00 f n) (padeSection2Q01 f n)
        (padeSection2Q10 f n) (padeSection2Q11 f n) = 1 :=
  (padeSection2MatrixGL f hn hf0 hf1 hGP).mul_inv

/-- Left inverse identity `M⁻¹(z) * M(z) = 1` instantiated on `padeSection2Q00`, `padeSection2Q01`,
`padeSection2Q10`, and `padeSection2Q11` under `IsGeneralPosition f`. -/
theorem padeSection2_inv_mul_eq_one_of_isGeneralPosition {K : Type*} [Field K]
    {f : Fin 2 → K⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (hf0 : (f 0).coeff 0 ≠ 0) (hf1 : (f 1).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    suetinPadeMatrixInv (padeSection2Q00 f n) (padeSection2Q01 f n)
        (padeSection2Q10 f n) (padeSection2Q11 f n) *
      suetinPadeMatrix (padeSection2Q00 f n) (padeSection2Q01 f n)
        (padeSection2Q10 f n) (padeSection2Q11 f n) = 1 :=
  (padeSection2MatrixGL f hn hf0 hf1 hGP).inv_mul

end PadeMatrixGL

end Papers.arxiv_2202_11809
