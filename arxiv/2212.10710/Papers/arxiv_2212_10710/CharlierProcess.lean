module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import Papers.arxiv_2212_10710.Defs
public import Papers.arxiv_2212_10710.SpectralBasis

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeries

/-!
# Charlier Birth and Death Process, Hilbert-Basis Eigensystem, and Heavy-Tail Counterexample

Explicit semi-infinite rates, ground-state ratio weights, Poisson stationary distribution,
`${}_2 F_0` Charlier polynomial eigenfunctions, complete orthonormal `HilbertBasis` on
`ℓ²(ℕ, ℝ)`, and heavy-tail initial-distribution counterexample for `arXiv:2212.10710`
(`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `charlierB`, `charlierD`, `charlier_isNatBirthDeathRates`, `charlier_natPhi0_sq`,
  `charlier_hasSum_natPhi0_sq`, `charlier_isSummableNatBirthDeathRates`,
  `charlier_natNormConst0_sq`, `charlier_natStationaryDist`: Charlier rates `B(x) = a`, `D(x) = x`
  and Poisson stationary distribution on `ℕ`.
* `charlierNormSq`, `charlierCheckP`, `charlierCheckP_symm`, `charlierCheckP_eq_generalized`,
  `charlierCheckP_natDiffOp`, `charlierPhiHatFn`, `charlierPhiHatFn_natQuantumHamiltonianApply`:
  Charlier polynomial carrier bridges, difference equation, and Hamiltonian eigenfunctions.
* `charlierPhiHatFn_memℓp`, `charlierPhiHatFn_hasSum_mul`, `charlierHilbertBasis`:
  square-summability, Poisson orthonormality, and complete `HilbertBasis` on `ℓ²(ℕ, ℝ)`.
* `heavyTailInit`, `charlier_heavyTail_counterexample`: strictly positive initial probability
  distribution `P(x; 0) = 1 / ((x + 1)(x + 2))` on `ℕ` whose ground-state-weighted quotient fails
  `ℓ²(ℕ)` membership and whose first spectral coefficient series diverges.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`):
  - Section 5.4.5 (`\label{Ch}`, `\eqref{CBD}`–`\eqref{charlP}`): Charlier rates, Poisson
    stationary distribution, `${}_2 F_0` polynomials, difference equation `\eqref{difeq}`, and
    orthonormal eigensystem `\eqref{orth}`–`\eqref{normphin}`.
  - Section 2 (`\label{theo1}`, `\eqref{ctbdsol1}`–`\eqref{cndef}`): heavy-tail counterexample
    justifying the explicit `P(·; 0) / φ̂₀ ∈ ℓ²(ℕ)` domain hypothesis on semi-infinite `V = ℕ`.

## Formalization Notes

* In `arXiv:2212.10710v1`, Section 2 (`\label{theo1}`, `\eqref{ctbdsol1}`–`\eqref{cndef}`) states
  the eigenfunction expansion of an arbitrary initial probability distribution `P(x; 0)` on `V`
  without restricting `P(·; 0) / φ̂₀` to `ℓ²(V)` when `V = ℕ`. For Charlier at `a = 1`,
  `charlier_heavyTail_counterexample` shows `P(x; 0) = 1 / ((x + 1)(x + 2)) > 0` sums to `1`, yet
  `P(·; 0) / φ̂₀ ∉ ℓ²(ℕ)` and `∑_x φ̂₁(x) φ̂₀(x)⁻¹ P(x; 0)` fails to be summable.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Filter Finset Polynomial
open scoped BigOperators ENNReal Topology

/-! ### Section 1: Charlier Rates, Ground-State Ratio, and Poisson Stationary Distribution -/

/-- Constant birth rate `B(x) = a` of the Charlier process on `ℕ`. -/
def charlierB (a : ℝ) (_ : ℕ) : ℝ := a

theorem charlierB_def (a : ℝ) : charlierB a = fun _ ↦ a := by rfl

@[simp] theorem charlierB_apply (a : ℝ) (x : ℕ) : charlierB a x = a := by rfl

/-- Linear death rate `D(x) = x` of the Charlier process on `ℕ`. -/
def charlierD (x : ℕ) : ℝ := x

theorem charlierD_def : charlierD = fun x : ℕ ↦ (x : ℝ) := by rfl

@[simp] theorem charlierD_apply (x : ℕ) : charlierD x = x := by rfl

/-- For `0 < a`, the Charlier rates satisfy `IsNatBirthDeathRates`. -/
theorem charlier_isNatBirthDeathRates {a : ℝ} (ha : 0 < a) :
    IsNatBirthDeathRates (charlierB a) charlierD := by
  rw [isNatBirthDeathRates_iff]
  exact ⟨fun _ ↦ ha, by simp, fun _ hx ↦ Nat.cast_pos.mpr hx⟩

/-- Closed-form ratio-product weight `φ₀(x)² = a^x / x!` for the Charlier process (`0 < a`). -/
theorem charlier_natPhi0_sq {a : ℝ} (ha : 0 < a) (x : ℕ) :
    natPhi0 (charlierB a) charlierD x ^ 2 = a ^ x / (Nat.factorial x : ℝ) := by
  rw [natPhi0_sq (charlier_isNatBirthDeathRates ha) x]
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, charlierB_apply, charlierD_apply, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hkf, hk1]

private lemma hasSum_pow_div_factorial (a : ℝ) :
    HasSum (fun x : ℕ ↦ a ^ x / (Nat.factorial x : ℝ)) (Real.exp a) := by
  simpa only [NormedSpace.expSeries_apply_eq_div, ← Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) a

/-- Exponential summation `∑'_{x : ℕ} φ₀(x)² = exp a` for the Charlier process (`0 < a`). -/
theorem charlier_hasSum_natPhi0_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun x : ℕ ↦ natPhi0 (charlierB a) charlierD x ^ 2) (Real.exp a) := by
  simpa only [charlier_natPhi0_sq ha] using hasSum_pow_div_factorial a

/-- For `0 < a`, the Charlier rates satisfy `IsSummableNatBirthDeathRates`. -/
theorem charlier_isSummableNatBirthDeathRates {a : ℝ} (ha : 0 < a) :
    IsSummableNatBirthDeathRates (charlierB a) charlierD := by
  rw [isSummableNatBirthDeathRates_iff]
  refine ⟨charlier_isNatBirthDeathRates ha, ?_⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (charlier_hasSum_natPhi0_sq ha).summable.congr fun x ↦ ?_
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Ground-state normalization square `d₀² = exp (-a)` for the Charlier process (`0 < a`). -/
theorem charlier_natNormConst0_sq {a : ℝ} (ha : 0 < a) :
    natNormConst0 (charlierB a) charlierD ^ 2 = Real.exp (-a) := by
  rw [natNormConst0_def, (charlier_hasSum_natPhi0_sq ha).tsum_eq, div_pow, one_pow,
    Real.sq_sqrt (Real.exp_pos a).le, one_div, ← Real.exp_neg]

/-- Poisson stationary distribution `π(x) = exp (-a) * a^x / x!` of the Charlier process. -/
theorem charlier_natStationaryDist {a : ℝ} (ha : 0 < a) (x : ℕ) :
    natStationaryDist (charlierB a) charlierD x =
      Real.exp (-a) * a ^ x / (Nat.factorial x : ℝ) := by
  rw [natStationaryDist_apply, charlier_natNormConst0_sq ha, charlier_natPhi0_sq ha,
    mul_div_assoc]

/-- The Poisson stationary distribution of the Charlier process sums to `1`. -/
theorem charlier_hasSum_natStationaryDist {a : ℝ} (ha : 0 < a) :
    HasSum (natStationaryDist (charlierB a) charlierD) 1 := by
  have h := (hasSum_pow_div_factorial a).mul_left (Real.exp (-a))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun x ↦ by rw [charlier_natStationaryDist ha, mul_div_assoc]

/-! ### Section 2: Charlier Polynomials, Difference Equation, and Hamiltonian Eigenfunctions -/

/-- Squared eigenfunction normalization constant `d_n² = (a^n / n!) * exp (-a)` for Charlier. -/
def charlierNormSq (a : ℝ) (n : ℕ) : ℝ :=
  a ^ n / (Nat.factorial n : ℝ) * Real.exp (-a)

theorem charlierNormSq_def (a : ℝ) (n : ℕ) :
    charlierNormSq a n = a ^ n / (Nat.factorial n : ℝ) * Real.exp (-a) := by rfl

/-- Strict positivity of `charlierNormSq a n` for `0 < a`. -/
theorem charlierNormSq_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < charlierNormSq a n := by
  rw [charlierNormSq_def]
  have hnf : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

@[simp] theorem charlierNormSq_zero (a : ℝ) : charlierNormSq a 0 = Real.exp (-a) := by
  simp [charlierNormSq_def]

/-- Dual-normalized Charlier polynomial `P̌_n(x) = C_n(x; a)` evaluated on `ℕ`. -/
def charlierCheckP (a : ℝ) (n x : ℕ) : ℝ :=
  (Polynomial.charlierPoly ℝ a n).eval (x : ℝ)

theorem charlierCheckP_def (a : ℝ) (n x : ℕ) :
    charlierCheckP a n x = (Polynomial.charlierPoly ℝ a n).eval (x : ℝ) := by rfl

/-- Universal boundary normalization `P̌_n(0) = 1` for Charlier polynomials. -/
@[simp] theorem charlierCheckP_zero_right (a : ℝ) (n : ℕ) : charlierCheckP a n 0 = 1 := by
  simp [charlierCheckP_def]

/-- Ground-mode constancy `P̌_0(x) = 1` for Charlier polynomials. -/
@[simp] theorem charlierCheckP_zero_left (a : ℝ) (x : ℕ) : charlierCheckP a 0 x = 1 := by
  simp [charlierCheckP_def]

/-- Degree-`1` evaluation `P̌_1(x) = 1 - a⁻¹ x` for Charlier polynomials (`0 < a`). -/
theorem charlierCheckP_one {a : ℝ} (ha : 0 < a) (x : ℕ) :
    charlierCheckP a 1 x = 1 - a⁻¹ * (x : ℝ) := by
  rw [charlierCheckP_def, Polynomial.eval_charlierPoly, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, mul_one,
    one_mul, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X]
  field_simp [ha.ne']; ring

/-- Self-duality `P̌_n(x) = P̌_x(n)` of Charlier polynomials on `ℕ`. -/
theorem charlierCheckP_symm (a : ℝ) (n x : ℕ) :
    charlierCheckP a n x = charlierCheckP a x n :=
  Polynomial.eval_natCast_charlierPoly_symm ℝ a n x

/-- Terminating `${}_2 F_0` hypergeometric representation of `charlierCheckP` (`0 < a`). -/
theorem charlierCheckP_eq_terminatingGeneralized {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    charlierCheckP a n x =
      Hypergeometric.terminatingGeneralized n ![-(n : ℝ), -(x : ℝ)] ![] (-a⁻¹) := by
  rw [charlierCheckP_def, Polynomial.eval_charlierPoly, Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hak : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hpoch : (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [hpoch, neg_eq_neg_one_mul a⁻¹, mul_pow, inv_pow]
  field_simp [hkf, hak]
  linear_combination (n.choose k : ℝ) * (ascPochhammer ℝ k).eval (-(x : ℝ)) * hneg.symm

/-- Full `Hypergeometric.generalized` `${}_2 F_0` representation of `charlierCheckP` (`0 < a`). -/
theorem charlierCheckP_eq_generalized {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    charlierCheckP a n x = Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-a⁻¹) := by
  rw [charlierCheckP_eq_terminatingGeneralized ha n x,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

private def natDiffOpLinear (B D : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v := natDiffOp B D v
  map_add' u v := by ext x; simp only [Pi.add_apply, natDiffOp_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, natDiffOp_apply]
    split_ifs <;> ring

/-- Second-order difference equation `(natDiffOp B D P̌_n)(x) = n P̌_n(x)` for Charlier
polynomials when `0 < a`. -/
theorem charlierCheckP_natDiffOp {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    natDiffOp (charlierB a) charlierD (charlierCheckP a n) x =
      (n : ℝ) * charlierCheckP a n x := by
  let phi : ℕ → ℕ → ℝ := fun k y ↦ (ascPochhammer ℝ k).eval (-(y : ℝ))
  let c : ℕ → ℝ := fun k ↦ (Nat.choose n k : ℝ) * a⁻¹ ^ k
  have hP_eq : charlierCheckP a n = ∑ k ∈ range (n + 1), c k • phi k := by
    ext y; rw [charlierCheckP_def, Polynomial.eval_charlierPoly, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have h0 : natDiffOpLinear (charlierB a) charlierD (phi 0) = ((0 : ℕ) : ℝ) • phi 0 := by
    ext y; simp [natDiffOpLinear, phi, natDiffOp_apply]
  have hstep : ∀ k, 1 ≤ k → k ≤ n →
      natDiffOpLinear (charlierB a) charlierD (phi k) =
        (k : ℝ) • phi k + (a * (k : ℝ)) • phi (k - 1) := by
    intro k hk1 _
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    ext y
    change natDiffOp (charlierB a) charlierD (phi (m + 1)) y = _
    rw [natDiffOp_apply, charlierB_apply, charlierD_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
    have hfwd : phi (m + 1) y - phi (m + 1) (y + 1) = ((m + 1 : ℕ) : ℝ) * phi m y := by
      dsimp only [phi]
      have h1 := ascPochhammer_succ_eval m (-(y : ℝ))
      have h2 := Hypergeometric.ascPochhammer_eval_succ_left m (-((y + 1 : ℕ) : ℝ))
      rw [Nat.cast_add, Nat.cast_one, show -((y : ℝ) + 1) + 1 = -(y : ℝ) by ring] at h2
      rw [Nat.cast_add, Nat.cast_one, h1, h2]; push_cast; ring
    have hbwd : (if y = 0 then 0 else (y : ℝ) * (phi (m + 1) y - phi (m + 1) (y - 1))) =
        ((m + 1 : ℕ) : ℝ) * phi (m + 1) y := by
      split_ifs with hy0
      · subst hy0; dsimp only [phi]
        rw [Nat.cast_zero, neg_zero, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero m),
          mul_zero]
      · dsimp only [phi]
        have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
        have h1 := Hypergeometric.ascPochhammer_eval_succ_left (m + 1) (-(y : ℝ))
        rw [ascPochhammer_succ_eval (m + 1) (-(y : ℝ))] at h1
        rw [Nat.cast_sub hy_pos, Nat.cast_one, show -((y : ℝ) - 1) = -(y : ℝ) + 1 by ring]
        push_cast at h1 ⊢; linear_combination -h1
    rw [hfwd, hbwd]; ring
  have hrec : ∀ k < n, c k * (k : ℝ) + c (k + 1) * (a * ((k + 1 : ℕ) : ℝ)) = c k * (n : ℝ) := by
    intro k hkn
    have hch : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_sub hkn.le] using
        congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
    dsimp only [c]; rw [pow_succ]; field_simp [ha.ne']; linear_combination hch
  have heig := Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (natDiffOpLinear (charlierB a) charlierD) phi (fun k ↦ (k : ℝ)) (fun k ↦ a * (k : ℝ)) c n
    h0 hstep hrec
  have hx := congrFun heig x; rw [← hP_eq] at hx; exact hx

/-- Orthonormal Charlier eigenfunction `φ̂_n(x) = d_n φ₀(x) P̌_n(x)` on `ℕ`. -/
def charlierPhiHatFn (a : ℝ) (n x : ℕ) : ℝ :=
  √(charlierNormSq a n) * natPhi0 (charlierB a) charlierD x * charlierCheckP a n x

theorem charlierPhiHatFn_def (a : ℝ) (n x : ℕ) :
    charlierPhiHatFn a n x =
      √(charlierNormSq a n) * natPhi0 (charlierB a) charlierD x * charlierCheckP a n x := by rfl

/-- Symmetry `φ̂_n(x) = φ̂_x(n)` of the orthonormal Charlier eigenfunctions for `0 < a`. -/
theorem charlierPhiHatFn_symm {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    charlierPhiHatFn a n x = charlierPhiHatFn a x n := by
  have hBD := charlier_isNatBirthDeathRates ha
  have hphi_eq : ∀ m, natPhi0 (charlierB a) charlierD m = √(a ^ m / (Nat.factorial m : ℝ)) := by
    intro m; rw [← charlier_natPhi0_sq ha m, Real.sqrt_sq (natPhi0_pos hBD m).le]
  rw [charlierPhiHatFn_def, charlierPhiHatFn_def, charlierNormSq_def, charlierNormSq_def,
    hphi_eq x, hphi_eq n, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    charlierCheckP_symm a n x]
  ring

private lemma natQuantumHamiltonianApply_mul_natPhi0 {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D) (c : ℝ) (v : ℕ → ℝ) (x : ℕ) :
    natQuantumHamiltonianApply B D (fun y ↦ c * natPhi0 B D y * v y) x =
      c * natPhi0 B D x * natDiffOp B D v x := by
  have hBD' := (isNatBirthDeathRates_iff B D).mp hBD
  rw [natQuantumHamiltonianApply_apply, natDiffOp_apply]
  have hsucc : √(B x * D (x + 1)) * (c * natPhi0 B D (x + 1) * v (x + 1)) =
      c * natPhi0 B D x * (B x * v (x + 1)) := by
    have hD1 : 0 < D (x + 1) := hBD'.2.2 (x + 1) (Nat.succ_pos x)
    rw [natPhi0_succ B D hBD x, Real.sqrt_mul (hBD'.1 x).le,
      show √(B x) * √(D (x + 1)) * (c * (natPhi0 B D x * (√(B x) / √(D (x + 1)))) * v (x + 1)) =
        c * natPhi0 B D x * (√(B x) * √(B x)) * (√(D (x + 1)) / √(D (x + 1))) * v (x + 1) by ring,
      Real.mul_self_sqrt (hBD'.1 x).le, div_self (Real.sqrt_pos.mpr hD1).ne', mul_one]
    ring
  have hpred :
      (if x = 0 then 0 else √(B (x - 1) * D x) * (c * natPhi0 B D (x - 1) * v (x - 1))) =
      c * natPhi0 B D x * if x = 0 then 0 else D x * v (x - 1) := by
    rcases x with _ | m
    · simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hB : 0 < B m := hBD'.1 m
      have hD : 0 < D (m + 1) := hBD'.2.2 (m + 1) (Nat.succ_pos m)
      rw [natPhi0_succ B D hBD m, Real.sqrt_mul hB.le,
        show c * (natPhi0 B D m * (√(B m) / √(D (m + 1)))) * (D (m + 1) * v m) =
          c * natPhi0 B D m * (√(B m) / √(D (m + 1)) * (√(D (m + 1)) * √(D (m + 1)))) * v m by
            rw [Real.mul_self_sqrt hD.le]; ring,
        div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hD).ne']
      ring
  rw [hsucc, hpred]
  split_ifs with hx0
  · subst hx0; rw [hBD'.2.1]; ring
  · ring

/-- Quantum Hamiltonian eigenvalue equation `(ℋ φ̂_n)(x) = n φ̂_n(x)` for Charlier (`0 < a`). -/
theorem charlierPhiHatFn_natQuantumHamiltonianApply {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    natQuantumHamiltonianApply (charlierB a) charlierD (charlierPhiHatFn a n) x =
      (n : ℝ) * charlierPhiHatFn a n x := by
  have heq : charlierPhiHatFn a n = fun y ↦
      √(charlierNormSq a n) * natPhi0 (charlierB a) charlierD y * charlierCheckP a n y :=
    funext fun y ↦ charlierPhiHatFn_def a n y
  rw [heq, natQuantumHamiltonianApply_mul_natPhi0 (charlier_isNatBirthDeathRates ha),
    charlierCheckP_natDiffOp ha n x]
  dsimp only; ring

/-! ### Section 3: Orthonormality and Complete `HilbertBasis` on `ℓ²(ℕ, ℝ)` -/

private lemma ascPochhammer_eval_neg_natCast_real (m k : ℕ) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) =
      (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.choose m k : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma hasSum_poisson_falling (a : ℝ) (r : ℕ) :
    HasSum (fun x : ℕ ↦ a ^ x / (Nat.factorial x : ℝ) * (ascPochhammer ℝ r).eval (-(x : ℝ)))
      ((-a) ^ r * Real.exp a) := by
  rw [← hasSum_nat_add_iff' r]
  have hinit :
      (∑ i ∈ range r, a ^ i / (Nat.factorial i : ℝ) * (ascPochhammer ℝ r).eval (-(i : ℝ))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (Finset.mem_range.mp hi), mul_zero]
  rw [hinit, sub_zero]
  refine ((hasSum_pow_div_factorial a).mul_left ((-a) ^ r)).congr_fun fun y ↦ ?_
  have hfac : (Nat.factorial (y + r) : ℝ) =
      ((Nat.choose (y + r) r : ℝ) * (Nat.factorial r : ℝ)) * (Nat.factorial y : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r y)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat.symm
  have hyf : (Nat.factorial y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
  have hyrf : (Nat.factorial (y + r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y + r))
  rw [ascPochhammer_eval_neg_natCast_real (y + r) r, pow_add a y r, neg_eq_neg_one_mul a, mul_pow]
  field_simp [hyf, hyrf]; rw [hfac]; ring

private lemma hasSum_poisson_falling_mul_charlier {a : ℝ} (ha : a ≠ 0) (k m : ℕ) :
    HasSum (fun x : ℕ ↦
      a ^ x / (Nat.factorial x : ℝ) * (ascPochhammer ℝ k).eval (-(x : ℝ)) *
        charlierCheckP a m x)
      ((-a) ^ k * a⁻¹ ^ m * (ascPochhammer ℝ m).eval (-(k : ℝ)) * Real.exp a) := by
  rw [← hasSum_nat_add_iff' k]
  have hinit :
      (∑ i ∈ range k, a ^ i / (Nat.factorial i : ℝ) *
        (ascPochhammer ℝ k).eval (-(i : ℝ)) * charlierCheckP a m i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (Finset.mem_range.mp hi), mul_zero, zero_mul]
  rw [hinit, sub_zero]
  have hpre : ∀ y : ℕ, a ^ (y + k) / (Nat.factorial (y + k) : ℝ) *
      (ascPochhammer ℝ k).eval (-((y + k : ℕ) : ℝ)) =
      (-a) ^ k * (a ^ y / (Nat.factorial y : ℝ)) := fun y ↦ by
    have hfac : (Nat.factorial (y + k) : ℝ) =
        ((Nat.choose (y + k) k : ℝ) * (Nat.factorial k : ℝ)) * (Nat.factorial y : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k y)
      rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat.symm
    have hyf : (Nat.factorial y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
    have hykf : (Nat.factorial (y + k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y + k))
    rw [ascPochhammer_eval_neg_natCast_real (y + k) k, pow_add a y k, neg_eq_neg_one_mul a,
      mul_pow]
    field_simp [hyf, hykf]; rw [hfac]; ring
  have hshift_eq : ∀ y : ℕ,
      a ^ (y + k) / (Nat.factorial (y + k) : ℝ) *
        (ascPochhammer ℝ k).eval (-((y + k : ℕ) : ℝ)) * charlierCheckP a m (y + k) =
      ∑ j ∈ range (m + 1), ∑ i ∈ range (j + 1),
        (-a) ^ k * (Nat.choose m j : ℝ) * (Nat.choose j i : ℝ) * a⁻¹ ^ j *
          (ascPochhammer ℝ i).eval (-(k : ℝ)) *
          (a ^ y / (Nat.factorial y : ℝ) *
            (ascPochhammer ℝ (j - i)).eval (-(y : ℝ))) := fun y ↦ by
    rw [hpre y, charlierCheckP_def, Polynomial.eval_charlierPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add, show -((y : ℝ) + (k : ℝ)) = -(k : ℝ) + -(y : ℝ) by ring,
      ascPochhammer_eval_add_eq_sum (-(k : ℝ)) (-(y : ℝ)) j, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_double :=
    hasSum_sum fun j (_ : j ∈ range (m + 1)) ↦ hasSum_sum fun i (_ : i ∈ range (j + 1)) ↦
      (hasSum_poisson_falling a (j - i)).mul_left
        ((-a) ^ k * (Nat.choose m j : ℝ) * (Nat.choose j i : ℝ) * a⁻¹ ^ j *
          (ascPochhammer ℝ i).eval (-(k : ℝ)))
  have heval :
      (∑ j ∈ range (m + 1), ∑ i ∈ range (j + 1),
        (-a) ^ k * (Nat.choose m j : ℝ) * (Nat.choose j i : ℝ) * a⁻¹ ^ j *
          (ascPochhammer ℝ i).eval (-(k : ℝ)) * ((-a) ^ (j - i) * Real.exp a)) =
      (-a) ^ k * a⁻¹ ^ m * (ascPochhammer ℝ m).eval (-(k : ℝ)) * Real.exp a := by
    have hswap :
        (∑ j ∈ range (m + 1), ∑ i ∈ range (j + 1),
          (-a) ^ k * (Nat.choose m j : ℝ) * (Nat.choose j i : ℝ) * a⁻¹ ^ j *
            (ascPochhammer ℝ i).eval (-(k : ℝ)) * ((-a) ^ (j - i) * Real.exp a)) =
        ∑ i ∈ range (m + 1), (-a) ^ k * Real.exp a * (Nat.choose m i : ℝ) * a⁻¹ ^ i *
            (ascPochhammer ℝ i).eval (-(k : ℝ)) *
            ∑ r ∈ range (m - i + 1), (-1 : ℝ) ^ r * 1 ^ (m - i - r) *
              (Nat.choose (m - i) r : ℝ) := by
      simp_rw [Finset.range_eq_Ico]; rw [← Finset.sum_Ico_Ico_comm]
      simp_rw [← Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.sum_Ico_eq_sum_range, show m + 1 - i = m - i + 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcomb : (Nat.choose m (i + r) : ℝ) * (Nat.choose (i + r) i : ℝ) =
          (Nat.choose m i : ℝ) * (Nat.choose (m - i) r : ℝ) := by
        simpa [Nat.cast_mul, Nat.add_sub_cancel_left] using congrArg (Nat.cast : ℕ → ℝ)
          (Nat.choose_mul (n := m) (k := i + r) (s := i) (Nat.le_add_right i r))
      have ha_pow : a⁻¹ ^ (i + r) * (-a) ^ r = a⁻¹ ^ i * (-1 : ℝ) ^ r := by
        rw [pow_add, neg_eq_neg_one_mul a, mul_pow, mul_assoc (a⁻¹ ^ i),
          show a⁻¹ ^ r * ((-1 : ℝ) ^ r * a ^ r) = (-1 : ℝ) ^ r * (a⁻¹ * a) ^ r by
            rw [mul_pow]; ring, inv_mul_cancel₀ ha, one_pow, mul_one]
      simp only [Nat.add_sub_cancel_left, one_pow, mul_one]
      linear_combination (-a) ^ k * Real.exp a * (ascPochhammer ℝ i).eval (-(k : ℝ)) *
        (a⁻¹ ^ i * (-1 : ℝ) ^ r * hcomb +
          (Nat.choose m (i + r) : ℝ) * (Nat.choose (i + r) i : ℝ) * ha_pow)
    rw [hswap, Finset.sum_eq_single m]
    · simp; ring
    · intro i hi him
      have hlt : i < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) him
      rw [← add_pow (-1 : ℝ) 1 (m - i), neg_add_cancel, zero_pow (by omega), mul_zero]
    · simp
  rw [← heval]; exact hsum_double.congr_fun hshift_eq

/-- Poisson orthogonality and unit-norm summation
`∑'_{x : ℕ} φ̂_n(x) φ̂_m(x) = δ_{n,m}` for the Charlier eigenfunctions (`0 < a`). -/
theorem charlierPhiHatFn_hasSum_mul {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    HasSum (fun x : ℕ ↦ charlierPhiHatFn a n x * charlierPhiHatFn a m x)
      (if n = m then 1 else 0) := by
  have hraw : ∀ p q : ℕ, p ≤ q →
      HasSum (fun x : ℕ ↦ a ^ x / (Nat.factorial x : ℝ) *
        charlierCheckP a p x * charlierCheckP a q x)
        (if p = q then (charlierNormSq a p)⁻¹ else 0) := fun p q hpq ↦ by
    have hexp : ∀ x : ℕ, a ^ x / (Nat.factorial x : ℝ) *
        charlierCheckP a p x * charlierCheckP a q x =
        ∑ k ∈ range (p + 1), (Nat.choose p k : ℝ) * a⁻¹ ^ k *
          (a ^ x / (Nat.factorial x : ℝ) * (ascPochhammer ℝ k).eval (-(x : ℝ)) *
            charlierCheckP a q x) := fun x ↦ by
      rw [charlierCheckP_def, Polynomial.eval_charlierPoly, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum := hasSum_sum fun k (_ : k ∈ range (p + 1)) ↦
      (hasSum_poisson_falling_mul_charlier ha.ne' k q).mul_left ((Nat.choose p k : ℝ) * a⁻¹ ^ k)
    have hval :
        (∑ k ∈ range (p + 1), (Nat.choose p k : ℝ) * a⁻¹ ^ k *
          ((-a) ^ k * a⁻¹ ^ q * (ascPochhammer ℝ q).eval (-(k : ℝ)) * Real.exp a)) =
        if p = q then (charlierNormSq a p)⁻¹ else 0 := by
      rcases lt_or_eq_of_le hpq with hlt | rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkq : k < q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hlt
        rw [ascPochhammer_eval_neg_natCast_of_lt hkq, mul_zero, zero_mul, mul_zero]
      · simp only [↓reduceIte]; rw [Finset.sum_eq_single p]
        · have ha_neg : (-a) ^ p = (-1 : ℝ) ^ p * a ^ p := by rw [neg_eq_neg_one_mul, mul_pow]
          rw [Nat.choose_self, Nat.cast_one, one_mul, ascPochhammer_eval_neg_natCast_real p p,
            Nat.choose_self, Nat.cast_one, mul_one, charlierNormSq_def, ha_neg, Real.exp_neg,
            inv_pow]
          have hap : a ^ p ≠ 0 := pow_ne_zero p ha.ne'
          have hpf : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
          have hexpa : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
          field_simp [hap, hpf, hexpa]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        · intro k hk hkp
          have hlt : k < p := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkp
          rw [ascPochhammer_eval_neg_natCast_of_lt hlt, mul_zero, zero_mul, mul_zero]
        · simp
    rw [← hval]; exact hsum.congr_fun hexp
  have hraw_all :
      HasSum (fun x : ℕ ↦ a ^ x / (Nat.factorial x : ℝ) *
        charlierCheckP a n x * charlierCheckP a m x)
        (if n = m then (charlierNormSq a n)⁻¹ else 0) := by
    rcases le_total n m with hnm | hmn
    · exact hraw n m hnm
    · have h := hraw m n hmn
      have hite : (if m = n then (charlierNormSq a m)⁻¹ else 0) =
          if n = m then (charlierNormSq a n)⁻¹ else 0 := by
        by_cases heq : n = m <;> simp [heq, Ne.symm]
      rw [hite] at h; exact h.congr_fun fun x ↦ by ring
  have hscale := hraw_all.mul_left (√(charlierNormSq a n) * √(charlierNormSq a m))
  have hscaled_val :
      √(charlierNormSq a n) * √(charlierNormSq a m) *
        (if n = m then (charlierNormSq a n)⁻¹ else 0) = if n = m then 1 else 0 := by
    split_ifs with hnm
    · subst hnm
      rw [Real.mul_self_sqrt (charlierNormSq_pos ha n).le,
        mul_inv_cancel₀ (charlierNormSq_pos ha n).ne']
    · simp
  rw [hscaled_val] at hscale
  refine hscale.congr_fun fun x ↦ ?_
  rw [charlierPhiHatFn_def, charlierPhiHatFn_def, ← charlier_natPhi0_sq ha x]; ring

/-- Square-summability `φ̂_n ∈ ℓ²(ℕ, ℝ)` of every Charlier eigenfunction (`0 < a`). -/
theorem charlierPhiHatFn_memℓp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Memℓp (charlierPhiHatFn a n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (charlierPhiHatFn_hasSum_mul ha n n).summable.congr fun x ↦ ?_
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

private def charlierVec (a : ℝ) (ha : 0 < a) (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨charlierPhiHatFn a n, charlierPhiHatFn_memℓp ha n⟩

private lemma charlierVec_orthonormal {a : ℝ} (ha : 0 < a) :
    Orthonormal ℝ (charlierVec a ha) := by
  rw [orthonormal_iff_ite]; intro n m; rw [lp.inner_eq_tsum]
  have hcongr : (fun x : ℕ ↦ inner ℝ (charlierVec a ha n x) (charlierVec a ha m x)) =
      fun x : ℕ ↦ charlierPhiHatFn a n x * charlierPhiHatFn a m x :=
    funext fun x ↦ by change charlierPhiHatFn a m x * charlierPhiHatFn a n x = _; ring
  rw [hcongr, (charlierPhiHatFn_hasSum_mul ha n m).tsum_eq]

private lemma charlierVec_orthogonal_eq_bot {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℝ (Set.range (charlierVec a ha)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg
  have horth := charlierVec_orthonormal ha
  let T := horth.orthogonalFamily.linearIsometry
  have hTg_zero : T g = 0 := by
    refine lp.ext (funext fun x ↦ ?_)
    have hsum_T := (horth.orthogonalFamily.hasSum_linearIsometry g).mapL
      (innerSL ℝ (lp.single 2 x (1 : ℝ)))
    have hval_T : innerSL ℝ (lp.single 2 x (1 : ℝ)) (T g) = T g x := by
      rw [innerSL_apply_apply, lp.inner_single_left]; simp
    rw [hval_T] at hsum_T
    have hsum_T' : HasSum (fun n : ℕ ↦ inner ℝ (charlierVec a ha x n) (g n)) (T g x) := by
      refine hsum_T.congr_fun fun n ↦ ?_
      simp only [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, lp.inner_single_left]
      change g n * charlierPhiHatFn a x n = (g n * charlierPhiHatFn a n x) * 1
      rw [charlierPhiHatFn_symm ha n x, mul_one]
    have hinner := hsum_T'.unique (lp.hasSum_inner (charlierVec a ha x) g)
    have hmem : charlierVec a ha x ∈ Submodule.span ℝ (Set.range (charlierVec a ha)) :=
      Submodule.subset_span ⟨x, rfl⟩
    exact hinner.trans ((Submodule.mem_orthogonal _ _).mp hg _ hmem)
  exact T.injective (hTg_zero.trans (map_zero T).symm)

/-- Complete orthonormal `HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` formed by the Charlier
eigenfunctions `φ̂_n(x)` (`0 < a`). -/
def charlierHilbertBasis (a : ℝ) (ha : 0 < a) :
    HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (charlierVec_orthonormal ha) (charlierVec_orthogonal_eq_bot ha)

@[simp] theorem charlierHilbertBasis_apply (a : ℝ) (ha : 0 < a) (n x : ℕ) :
    charlierHilbertBasis a ha n x = charlierPhiHatFn a n x := by
  have h := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (charlierVec_orthonormal ha)
    (charlierVec_orthogonal_eq_bot ha)) n
  exact congrFun (congrArg Subtype.val h) x

/-! ### Section 4: Heavy-Tail Initial-Distribution Counterexample on `ℕ` -/

/-- Heavy-tail initial probability distribution `P(x; 0) = 1 / ((x + 1)(x + 2))` on `ℕ`. -/
def heavyTailInit (x : ℕ) : ℝ := 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2))

theorem heavyTailInit_def :
    heavyTailInit = fun x : ℕ ↦ 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) := by rfl

@[simp] theorem heavyTailInit_apply (x : ℕ) :
    heavyTailInit x = 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) := by rfl

/-- Strict positivity of `heavyTailInit x` for all `x : ℕ`. -/
theorem heavyTailInit_pos (x : ℕ) : 0 < heavyTailInit x := by
  rw [heavyTailInit_apply]; positivity

/-- Total probability `∑'_{x : ℕ} P(x; 0) = 1` of `heavyTailInit` via telescoping partial sums. -/
theorem hasSum_heavyTailInit : HasSum heavyTailInit 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun x ↦ (heavyTailInit_pos x).le)]
  have htel : ∀ n : ℕ, (∑ x ∈ range n, heavyTailInit x) = 1 - ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hterm : ∀ x : ℕ, heavyTailInit x =
        ((x : ℝ) + 1)⁻¹ - (((x + 1 : ℕ) : ℝ) + 1)⁻¹ := fun x ↦ by
      rw [heavyTailInit_apply, Nat.cast_add, Nat.cast_one]
      have h1 : (x : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (x : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    simp_rw [hterm]; rw [Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n]; simp
  simp_rw [htel]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp htend)

private lemma factorial_add_eight_bound (k : ℕ) :
    (k + 9) ^ 2 * (k + 10) ^ 2 ≤ 16 * Nat.factorial (k + 8) := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
    rw [show m + 1 + 8 = (m + 8) + 1 by omega, Nat.factorial_succ,
      show 16 * ((m + 8 + 1) * Nat.factorial (m + 8)) =
        (m + 9) * (16 * Nat.factorial (m + 8)) by ring]
    have hcube : (m + 11) ^ 2 ≤ (m + 9) ^ 3 := by
      have hm3 : 0 ≤ m ^ 3 := Nat.zero_le _
      have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
      ring_nf; omega
    calc (m + 1 + 9) ^ 2 * (m + 1 + 10) ^ 2
        = (m + 10) ^ 2 * (m + 11) ^ 2 := by ring
      _ ≤ (m + 10) ^ 2 * (m + 9) ^ 3 := Nat.mul_le_mul_left _ hcube
      _ = (m + 9) * ((m + 9) ^ 2 * (m + 10) ^ 2) := by ring
      _ ≤ (m + 9) * (16 * Nat.factorial (m + 8)) := Nat.mul_le_mul_left (m + 9) ih

/-- The ground-state-weighted quotient `x ↦ heavyTailInit x / φ̂₀(x)` for the `a = 1` Charlier
process does not belong to `ℓ²(ℕ, ℝ)`. -/
theorem not_memℓp_heavyTailInit_div_charlier0 :
    ¬ Memℓp (fun x : ℕ ↦ heavyTailInit x / charlierHilbertBasis 1 zero_lt_one 0 x) 2 := by
  intro hmem
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
  have hsum : Summable (fun x : ℕ ↦
      (heavyTailInit x / charlierHilbertBasis 1 zero_lt_one 0 x) ^ 2) :=
    hmem.congr fun x ↦ by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hlim := ((summable_nat_add_iff 8).mpr hsum).tendsto_atTop_zero
  have hlow : ∀ k : ℕ, Real.exp 1 / 16 ≤
      (heavyTailInit (k + 8) / charlierHilbertBasis 1 zero_lt_one 0 (k + 8)) ^ 2 := fun k ↦ by
    rw [charlierHilbertBasis_apply, charlierPhiHatFn_def, charlierNormSq_zero,
      charlierCheckP_zero_left, mul_one, div_pow, mul_pow,
      Real.sq_sqrt (Real.exp_pos (-1)).le, charlier_natPhi0_sq zero_lt_one (k + 8), one_pow,
      heavyTailInit_apply, one_div_pow]
    have hbound : (((k + 8 : ℕ) : ℝ) + 1) ^ 2 * (((k + 8 : ℕ) : ℝ) + 2) ^ 2 ≤
        16 * (Nat.factorial (k + 8) : ℝ) := by
      have hle : (((k + 9) ^ 2 * (k + 10) ^ 2 : ℕ) : ℝ) ≤
          ((16 * Nat.factorial (k + 8) : ℕ) : ℝ) := by
        exact_mod_cast factorial_add_eight_bound k
      push_cast at hle ⊢; linarith
    have hden_pos : 0 < (((k + 8 : ℕ) : ℝ) + 1) ^ 2 * (((k + 8 : ℕ) : ℝ) + 2) ^ 2 := by
      positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 8) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 8))
    have hexp_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
    have hsimp : ((((k + 8 : ℕ) : ℝ) + 1) * (((k + 8 : ℕ) : ℝ) + 2)) ^ 2 =
        (((k + 8 : ℕ) : ℝ) + 1) ^ 2 * (((k + 8 : ℕ) : ℝ) + 2) ^ 2 := by ring
    rw [hsimp, show (1 / ((((k + 8 : ℕ) : ℝ) + 1) ^ 2 * (((k + 8 : ℕ) : ℝ) + 2) ^ 2)) /
        (Real.exp (-1) * (1 / (Nat.factorial (k + 8) : ℝ))) =
        Real.exp 1 * ((Nat.factorial (k + 8) : ℝ) /
          ((((k + 8 : ℕ) : ℝ) + 1) ^ 2 * (((k + 8 : ℕ) : ℝ) + 2) ^ 2)) by
      rw [← hexp_inv]; field_simp [hden_pos.ne', hfac_pos.ne', (Real.exp_pos (-1)).ne']]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have hdiv : (1 : ℝ) ≤ (Nat.factorial (k + 8) : ℝ) /
        ((((k + 8 : ℕ) : ℝ) + 1) ^ 2 * (((k + 8 : ℕ) : ℝ) + 2) ^ 2) * 16 := by
      rw [div_mul_eq_mul_div, one_le_div hden_pos]; linarith
    nlinarith [Real.exp_pos 1, hdiv]
  have hle0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hlow)
  linarith [Real.exp_pos 1]

/-- The `n = 1` spectral coefficient series `∑_x φ̂₁(x) φ̂₀(x)⁻¹ P(x; 0)` for `heavyTailInit`
and the `a = 1` Charlier process is not summable. -/
theorem not_summable_charlier1_mul_heavyTailInit :
    ¬ Summable (fun x : ℕ ↦
      charlierHilbertBasis 1 zero_lt_one 1 x *
        (charlierHilbertBasis 1 zero_lt_one 0 x)⁻¹ * heavyTailInit x) := by
  intro hsum
  have hBD := charlier_isNatBirthDeathRates (a := 1) zero_lt_one
  have hterm : ∀ x : ℕ,
      charlierHilbertBasis 1 zero_lt_one 1 x *
        (charlierHilbertBasis 1 zero_lt_one 0 x)⁻¹ * heavyTailInit x =
      (1 - (x : ℝ)) / (((x : ℝ) + 1) * ((x : ℝ) + 2)) := fun x ↦ by
    rw [charlierHilbertBasis_apply, charlierHilbertBasis_apply, charlierPhiHatFn_def,
      charlierPhiHatFn_def, charlierCheckP_zero_left, mul_one, charlierCheckP_one zero_lt_one,
      inv_one, one_mul, heavyTailInit_apply]
    have hd1 : charlierNormSq 1 1 = charlierNormSq 1 0 := by simp [charlierNormSq_def]
    have hroot_ne : √(charlierNormSq 1 0) ≠ 0 :=
      (Real.sqrt_pos.mpr (charlierNormSq_pos zero_lt_one 0)).ne'
    have hphi_ne : natPhi0 (charlierB 1) charlierD x ≠ 0 := (natPhi0_pos hBD x).ne'
    rw [hd1]; field_simp [hroot_ne, hphi_ne]
  simp_rw [hterm] at hsum
  have hshift : Summable (fun k : ℕ ↦ (((k : ℝ) + 2) / (((k : ℝ) + 4) * ((k : ℝ) + 5)))) :=
    (((summable_nat_add_iff 3).mpr hsum).neg).congr fun k ↦ by push_cast; ring
  have hcomp : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * ((k + 5 : ℕ) : ℝ)⁻¹) := by
    refine hshift.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [Nat.cast_add, show ((5 : ℕ) : ℝ) = 5 by norm_num]
    have h4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have h5 : (0 : ℝ) < (k : ℝ) + 5 := by positivity
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ h5 (mul_pos h4 h5)]
    nlinarith
  have hharm5 : Summable (fun k : ℕ ↦ ((k + 5 : ℕ) : ℝ)⁻¹) := by simpa using hcomp.mul_left 4
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 5).mp hharm5)

/-- Heavy-tail initial-distribution counterexample on `ℕ` for the `a = 1` Charlier process:
`heavyTailInit` is strictly positive and sums to `1`, yet `heavyTailInit / φ̂₀ ∉ ℓ²(ℕ, ℝ)` and
the `n = 1` spectral coefficient series diverges. -/
theorem charlier_heavyTail_counterexample :
    (∀ x : ℕ, 0 < heavyTailInit x) ∧
    HasSum heavyTailInit 1 ∧
    ¬ Memℓp (fun x : ℕ ↦ heavyTailInit x / charlierHilbertBasis 1 zero_lt_one 0 x) 2 ∧
    ¬ Summable (fun x : ℕ ↦
        charlierHilbertBasis 1 zero_lt_one 1 x *
          (charlierHilbertBasis 1 zero_lt_one 0 x)⁻¹ * heavyTailInit x) :=
  ⟨heavyTailInit_pos, hasSum_heavyTailInit, not_memℓp_heavyTailInit_div_charlier0,
    not_summable_charlier1_mul_heavyTailInit⟩

end Papers.arxiv_2212_10710
