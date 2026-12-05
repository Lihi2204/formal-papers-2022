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

public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Combinatorics.Krawtchouk.Basic
public import Papers.arxiv_2212_10710.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Krawtchouk and Hahn Solvable Finite Birth and Death Polynomial Families

Explicit rates, ground-state ratio weights, stationary distributions, normalization constants,
hypergeometric polynomial representations, difference equations, boundary evaluations, symmetry
identities, and discrete orthogonality relations for the finite Krawtchouk and Hahn birth and
death processes in `arXiv:2212.10710` (`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `krawtchoukB`, `krawtchoukD`, `krawtchouk_isFinBirthDeathRates`, `krawtchouk_finPhi0_sq`,
  `krawtchouk_sum_finPhi0_sq`, `krawtchouk_finNormConst0_sq`, `krawtchouk_finStationaryDist`,
  `krawtchoukNormSq`, `krawtchoukPoly`, `krawtchoukPoly_symm`, `krawtchoukPoly_mul_eq_coeff`,
  `krawtchoukPoly_half_rev`, `krawtchoukPoly_last`, `krawtchoukPoly_finDiffOp`,
  `krawtchoukPoly_orthogonality`: Krawtchouk rates, binomial stationary distribution, `${}_2 F_1`
  polynomials, `Krawtchouk.coeff` bridges, reflection symmetry, difference equation, and
  orthogonality.
* `hahnB`, `hahnD`, `hahn_isFinBirthDeathRates`, `hahnEigenvalue`, `hahnEigenvalue_strictMono`,
  `hahn_finPhi0_sq`, `hahn_sum_finPhi0_sq`, `hahn_finNormConst0_sq`, `hahn_finStationaryDist`,
  `hahnNormSq`, `hahnNormSq_pos`, `hahnNormSq_eq_div`, `hahnPoly`, `hahnPoly_last`,
  `hahnPoly_finDiffOp`, `hahnPoly_orthogonality`: Hahn rates, quadratic spectrum, Polya
  stationary distribution, pole-free norms, `${}_3 F_2(1)` polynomials, difference equation, and
  orthogonality.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`): Section 5.4.1 (`\label{Kr}`,
  `\eqref{KBD}`) and Section 5.4.2 (`\label{Hn}`, `\eqref{HBD}`), with `\eqref{difeq}` and
  `\eqref{orth}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_10710

open Finset Polynomial
open scoped BigOperators

/-! ### Private Falling-Factorial, Difference-Operator, and Green's-Identity Helpers -/

private lemma ascPochhammer_eval_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval c := by
  induction k with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_neg_natCast_eq (m k : ℕ) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) =
      (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.choose m k : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {m k : ℕ} (hk : k ≤ m) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')

private lemma falling_forward_diff (m : ℕ) (z : ℝ) :
    (ascPochhammer ℝ (m + 1)).eval (-z) - (ascPochhammer ℝ (m + 1)).eval (-(z + 1)) =
      ((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval (-z) := by
  have h1 := ascPochhammer_succ_eval m (-z)
  have h2 := Hypergeometric.ascPochhammer_eval_succ_left m (-(z + 1))
  rw [show -(z + 1) + 1 = -z by ring] at h2; rw [h1, h2]; push_cast; ring

private lemma mul_falling_backward_diff (m : ℕ) (z : ℝ) :
    z * ((ascPochhammer ℝ (m + 1)).eval (-z) - (ascPochhammer ℝ (m + 1)).eval (-(z - 1))) =
      ((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (m + 1)).eval (-z) := by
  have h1 := Hypergeometric.ascPochhammer_eval_succ_left (m + 1) (-z)
  rw [ascPochhammer_succ_eval (m + 1) (-z)] at h1
  rw [show -(z - 1) = -z + 1 by ring]; push_cast at h1 ⊢; linear_combination -h1

private lemma mul_falling_eq (m : ℕ) (z : ℝ) :
    z * (ascPochhammer ℝ m).eval (-z) =
      (m : ℝ) * (ascPochhammer ℝ m).eval (-z) - (ascPochhammer ℝ (m + 1)).eval (-z) := by
  rw [ascPochhammer_succ_eval m (-z)]; ring

private def finDiffOpLinear {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun v := finDiffOp B D v
  map_add' u v := by ext x; simp only [Pi.add_apply, finDiffOp_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, finDiffOp_apply]
    split_ifs <;> ring

private def finFallingBasis {N : ℕ} (k : ℕ) (x : Fin (N + 1)) : ℝ :=
  (ascPochhammer ℝ k).eval (-(x.1 : ℝ))

private lemma finDiffOp_sum_falling {N : ℕ} (B G : Fin (N + 1) → ℝ) (hBN : B (Fin.last N) = 0)
    (d u c : ℕ → ℝ) (hd0 : d 0 = 0) (m : ℕ)
    (hBG : ∀ j y, ((j + 1 : ℕ) : ℝ) *
      (B y * finFallingBasis j y + G y * finFallingBasis (j + 1) y) =
      d (j + 1) * finFallingBasis (j + 1) y + u (j + 1) * finFallingBasis j y)
    (hrec : ∀ k < m, c k * d k + c (k + 1) * u (k + 1) = c k * d m)
    (P : Fin (N + 1) → ℝ) (hP : P = ∑ k ∈ range (m + 1), c k • finFallingBasis k)
    (x : Fin (N + 1)) : finDiffOp B (fun y ↦ (y.1 : ℝ) * G y) P x = d m * P x := by
  let D : Fin (N + 1) → ℝ := fun y ↦ (y.1 : ℝ) * G y
  have h0 : finDiffOpLinear B D (finFallingBasis 0) = d 0 • finFallingBasis 0 := by
    ext y; simp [finDiffOpLinear, finFallingBasis, finDiffOp_apply, hd0]
  have hstep : ∀ k, 1 ≤ k → k ≤ m → finDiffOpLinear B D (finFallingBasis k) =
      d k • finFallingBasis k + u k • finFallingBasis (k - 1) := by
    intro k hk1 _; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; ext y
    change finDiffOp B D (finFallingBasis (j + 1)) y = _; rw [finDiffOp_apply]
    have hfwd : (if hy : y.1 < N then B y * (finFallingBasis (j + 1) y -
        finFallingBasis (j + 1) ⟨y.1 + 1, Nat.succ_lt_succ hy⟩) else 0) =
        B y * (((j + 1 : ℕ) : ℝ) * finFallingBasis j y) := by
      split_ifs with hy
      · dsimp only [finFallingBasis]; rw [Nat.cast_add, Nat.cast_one, falling_forward_diff]
      · rw [show y = Fin.last N from Fin.ext (by have := y.2; simp [Fin.val_last]; omega),
          hBN, zero_mul]
    have hbwd : (if 0 < y.1 then D y * (finFallingBasis (j + 1) y -
        finFallingBasis (j + 1) ⟨y.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) y.2⟩) else 0) =
        G y * (((j + 1 : ℕ) : ℝ) * finFallingBasis (j + 1) y) := by
      split_ifs with hy0
      · dsimp only [D, finFallingBasis]; rw [Nat.cast_sub hy0, Nat.cast_one]
        linear_combination G y * mul_falling_backward_diff j (y.1 : ℝ)
      · dsimp only [finFallingBasis]; rw [show y.1 = 0 by omega, Nat.cast_zero, neg_zero,
          ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero j), mul_zero, mul_zero]
    rw [hfwd, hbwd, show ((j + 1) - 1 : ℕ) = j by omega]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hBG j y]; ring
  have heig := Hypergeometric.map_sum_eq_smul_of_bidiagonal (finDiffOpLinear B D) finFallingBasis
    d u c m h0 hstep hrec
  have hx := congrFun heig x; rw [← hP] at hx; exact hx

private lemma sum_finPhi0_sq_mul_finDiffOp {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u w : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D w x) =
      ∑ y : Fin N, finPhi0 B D y.castSucc ^ 2 * B y.castSucc *
        (u y.castSucc - u y.succ) * (w y.castSucc - w y.succ) := by
  have hBD' := (isFinBirthDeathRates_iff B D).mp hBD
  simp_rw [finDiffOp_apply, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x *
      (if hx : x.1 < N then B x * (w x - w ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) else 0)) =
      ∑ y : Fin N, finPhi0 B D y.castSucc ^ 2 * B y.castSucc * u y.castSucc *
        (w y.castSucc - w y.succ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Fin.val_castSucc, y.2, ↓reduceDIte]; change _ * (_ * (_ - w y.succ)) = _; ring
  have h2 : (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * (if 0 < x.1 then
      D x * (w x - w ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩) else 0)) =
      ∑ y : Fin N, finPhi0 B D y.castSucc ^ 2 * B y.castSucc * (-u y.succ) *
        (w y.castSucc - w y.succ) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_irrefl, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hprev : ∀ h, (⟨y.1 + 1 - 1, h⟩ : Fin (N + 1)) = y.castSucc := fun _ ↦ Fin.ext (by simp)
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceIte, hprev]
    have hDpos : 0 < D y.succ := hBD'.2.2.2 y.succ (Nat.succ_pos y.1)
    have hbal : finPhi0 B D y.succ ^ 2 * D y.succ =
        finPhi0 B D y.castSucc ^ 2 * B y.castSucc := by
      rw [finPhi0_sq hBD y.succ, finPhi0_sq hBD y.castSucc, Fin.val_succ, Fin.val_castSucc,
        Finset.prod_range_succ, finRateRatio_of_lt B D y.2]
      change (_ * (B y.castSucc / D y.succ)) * D y.succ = _
      rw [mul_assoc, div_mul_cancel₀ _ hDpos.ne']
    linear_combination u y.succ * (w y.succ - w y.castSucc) * hbal
  rw [h1, h2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma orthogonal_of_finDiffOp_eigen {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {u w : Fin (N + 1) → ℝ} {eu ew : ℝ}
    (hu : ∀ x, finDiffOp B D u x = eu * u x) (hw : ∀ x, finDiffOp B D w x = ew * w x)
    (hne : eu ≠ ew) : (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * w x) = 0 := by
  have h1 : ew * ∑ x, finPhi0 B D x ^ 2 * u x * w x =
      ∑ x, finPhi0 B D x ^ 2 * u x * finDiffOp B D w x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hw x]; ring
  have h2 : eu * ∑ x, finPhi0 B D x ^ 2 * u x * w x =
      ∑ x, finPhi0 B D x ^ 2 * w x * finDiffOp B D u x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hu x]; ring
  have hsymm : (∑ x, finPhi0 B D x ^ 2 * u x * finDiffOp B D w x) =
      ∑ x, finPhi0 B D x ^ 2 * w x * finDiffOp B D u x := by
    rw [sum_finPhi0_sq_mul_finDiffOp hBD u w, sum_finPhi0_sq_mul_finDiffOp hBD w u]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin : (ew - eu) * ∑ x, finPhi0 B D x ^ 2 * u x * w x = 0 := by
    rw [sub_mul, h1, h2, hsymm, sub_self]
  exact (mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hne.symm)

private lemma normSq_sum_of_eigen {M : ℕ} {B D : Fin (M + 2) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {u : Fin (M + 2) → ℝ} {e : ℝ} (he : e ≠ 0)
    (hu : ∀ x, finDiffOp B D u x = e * u x) :
    (∑ x : Fin (M + 2), finPhi0 B D x ^ 2 * u x * u x) =
      e⁻¹ * ∑ y : Fin (M + 1), finPhi0 B D y.castSucc ^ 2 * B y.castSucc *
        (u y.castSucc - u y.succ) ^ 2 := by
  have h := sum_finPhi0_sq_mul_finDiffOp hBD u u
  have hL : (∑ x, finPhi0 B D x ^ 2 * u x * finDiffOp B D u x) =
      e * ∑ x, finPhi0 B D x ^ 2 * u x * u x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hu x]; ring
  rw [hL] at h; refine mul_left_cancel₀ he (h.trans ?_)
  rw [← mul_assoc, mul_inv_cancel₀ he, one_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_choose_sub_self (M y : ℕ) (hy : y ≤ M) :
    ((M + 1).choose y : ℝ) * (((M + 1 : ℕ) : ℝ) - (y : ℝ)) =
      ((M + 1 : ℕ) : ℝ) * (M.choose y : ℝ) := by
  have h := Nat.choose_mul (n := M + 1) (k := M) (s := y) hy
  rw [Nat.choose_succ_self_right M, show M + 1 - y = (M - y) + 1 by omega,
    Nat.choose_succ_self_right (M - y), show M - y + 1 = M + 1 - y by omega] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h.symm
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : y ≤ M + 1)] at h'

private lemma add_one_mul_choose (M k : ℕ) :
    ((M + 1 : ℕ) : ℝ) * (M.choose k : ℝ) =
      ((M + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  have h := (Nat.choose_mul (n := M + 1) (k := k + 1) (s := 1) (by omega)).symm
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h; exact_mod_cast h

private lemma choose_succ_mul (N m : ℕ) (hm : m ≤ N) :
    (Nat.choose N (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) = (Nat.choose N m : ℝ) * ((N : ℝ) - m) := by
  simpa [Nat.cast_mul, Nat.cast_sub hm] using
    congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N m)

private lemma ascPochhammer_eval_succ_left_neg_succ (j m : ℕ) :
    (ascPochhammer ℝ (j + 1)).eval (-((m + 1 : ℕ) : ℝ)) =
      -((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval (-(m : ℝ)) := by
  have h := Hypergeometric.ascPochhammer_eval_succ_left j (-((m + 1 : ℕ) : ℝ))
  rwa [show -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring] at h

/-! ### Section 1: Krawtchouk Birth and Death Process and Polynomials -/

/-- Linear birth rate `B(x) = p (N - x)` of the Krawtchouk process on `Fin (N + 1)`. -/
def krawtchoukB (N : ℕ) (p : ℝ) (x : Fin (N + 1)) : ℝ := p * ((N : ℝ) - x.1)
theorem krawtchoukB_def (N : ℕ) (p : ℝ) : krawtchoukB N p = fun x ↦ p * ((N : ℝ) - x.1) := by rfl
@[simp] theorem krawtchoukB_apply (N : ℕ) (p : ℝ) (x : Fin (N + 1)) :
    krawtchoukB N p x = p * ((N : ℝ) - x.1) := by rfl

/-- Linear death rate `D(x) = (1 - p) x` of the Krawtchouk process on `Fin (N + 1)`. -/
def krawtchoukD (N : ℕ) (p : ℝ) (x : Fin (N + 1)) : ℝ := (1 - p) * x.1
theorem krawtchoukD_def (N : ℕ) (p : ℝ) : krawtchoukD N p = fun x ↦ (1 - p) * x.1 := by rfl
@[simp] theorem krawtchoukD_apply (N : ℕ) (p : ℝ) (x : Fin (N + 1)) :
    krawtchoukD N p x = (1 - p) * x.1 := by rfl

/-- For `0 < p < 1`, the Krawtchouk rates satisfy `IsFinBirthDeathRates`. -/
theorem krawtchouk_isFinBirthDeathRates (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsFinBirthDeathRates (krawtchoukB N p) (krawtchoukD N p) := by
  rw [isFinBirthDeathRates_iff]
  exact ⟨fun _ hx ↦ mul_pos hp0 (sub_pos.mpr (Nat.cast_lt.mpr hx)), by simp [Fin.val_last],
    by simp, fun _ hx ↦ mul_pos (sub_pos.mpr hp1) (Nat.cast_pos.mpr hx)⟩

/-- Closed-form ratio-product weight `φ₀(x)² = N.choose x * (p / (1 - p))^x` for Krawtchouk. -/
theorem krawtchouk_finPhi0_sq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Fin (N + 1)) :
    finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2 =
      (Nat.choose N x.1 : ℝ) * (p / (1 - p)) ^ x.1 := by
  rw [finPhi0_sq (krawtchouk_isFinBirthDeathRates N hp0 hp1) x]
  rcases x with ⟨k, hk⟩; dsimp only; induction k with
  | zero => simp
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hk
    rw [Finset.prod_range_succ, ih (Nat.lt_of_succ_lt hk),
      finRateRatio_of_lt (krawtchoukB N p) (krawtchoukD N p) hmN]
    simp only [krawtchoukB_apply, krawtchoukD_apply, div_pow, pow_succ]
    field_simp [(sub_pos.mpr hp1).ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
    linear_combination -choose_succ_mul N m hmN.le

/-- Total binomial sum `∑ x, φ₀(x)² = (1 - p)⁻¹ ^ N` for the Krawtchouk process. -/
theorem krawtchouk_sum_finPhi0_sq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ x : Fin (N + 1), finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2) = (1 - p)⁻¹ ^ N := by
  simp_rw [krawtchouk_finPhi0_sq N hp0 hp1]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose N k : ℝ) * (p / (1 - p)) ^ k) (N + 1)]
  calc (∑ k ∈ range (N + 1), (Nat.choose N k : ℝ) * (p / (1 - p)) ^ k)
      = ∑ k ∈ range (N + 1), (p / (1 - p)) ^ k * 1 ^ (N - k) * (Nat.choose N k : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p / (1 - p) + 1) ^ N := (add_pow (p / (1 - p)) 1 N).symm
    _ = (1 - p)⁻¹ ^ N := by congr 1; field_simp [(sub_pos.mpr hp1).ne']; ring

/-- Ground-state normalization square `d₀² = (1 - p) ^ N` for the Krawtchouk process. -/
theorem krawtchouk_finNormConst0_sq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    finNormConst0 (krawtchoukB N p) (krawtchoukD N p) ^ 2 = (1 - p) ^ N := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [finNormConst0_def, krawtchouk_sum_finPhi0_sq N hp0 hp1, div_pow, one_pow,
    Real.sq_sqrt (by positivity), inv_pow, one_div, inv_inv]

/-- Binomial stationary distribution `π(x) = N.choose x * p^x * (1 - p)^(N - x)` of Krawtchouk. -/
theorem krawtchouk_finStationaryDist (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : Fin (N + 1)) : finStationaryDist (krawtchoukB N p) (krawtchoukD N p) x =
      (Nat.choose N x.1 : ℝ) * p ^ x.1 * (1 - p) ^ (N - x.1) := by
  rw [finStationaryDist_apply, krawtchouk_finNormConst0_sq N hp0 hp1,
    krawtchouk_finPhi0_sq N hp0 hp1, show (1 - p) ^ N = (1 - p) ^ x.1 * (1 - p) ^ (N - x.1) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ x.2)], div_pow]
  field_simp [(sub_pos.mpr hp1).ne']

/-- Squared eigenfunction normalization `d_n² = N.choose n * (p / (1 - p))^n * (1 - p)^N`. -/
def krawtchoukNormSq (N : ℕ) (p : ℝ) (n : Fin (N + 1)) : ℝ :=
  (Nat.choose N n.1 : ℝ) * (p / (1 - p)) ^ n.1 * (1 - p) ^ N
theorem krawtchoukNormSq_def (N : ℕ) (p : ℝ) (n : Fin (N + 1)) :
    krawtchoukNormSq N p n = (Nat.choose N n.1 : ℝ) * (p / (1 - p)) ^ n.1 * (1 - p) ^ N := by rfl

/-- Strict positivity of `krawtchoukNormSq N p n` for `0 < p < 1`. -/
theorem krawtchoukNormSq_pos (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : Fin (N + 1)) :
    0 < krawtchoukNormSq N p n := by
  rw [krawtchoukNormSq_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hch : (0 : ℝ) < (Nat.choose N n.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ n.2))
  positivity

/-- Dual-normalized Krawtchouk polynomial `P̌_n(x) = ₂F₁(-n, -x; -N | p⁻¹)` on `Fin (N + 1)`. -/
def krawtchoukPoly (N : ℕ) (p : ℝ) (n x : Fin (N + 1)) : ℝ :=
  Hypergeometric.terminatingGeneralized n.1 ![-(n.1 : ℝ), -(x.1 : ℝ)] ![-(N : ℝ)] p⁻¹
theorem krawtchoukPoly_def (N : ℕ) (p : ℝ) (n x : Fin (N + 1)) : krawtchoukPoly N p n x =
    Hypergeometric.terminatingGeneralized n.1 ![-(n.1 : ℝ), -(x.1 : ℝ)] ![-(N : ℝ)] p⁻¹ := by rfl

/-- Representation of `krawtchoukPoly` via `Hypergeometric.generalized`. -/
theorem krawtchoukPoly_eq_generalized (N : ℕ) (p : ℝ) (n x : Fin (N + 1)) :
    krawtchoukPoly N p n x =
      Hypergeometric.generalized ![-(n.1 : ℝ), -(x.1 : ℝ)] ![-(N : ℝ)] p⁻¹ :=
  Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![-(N : ℝ)] p⁻¹ rfl

/-- Representation of `krawtchoukPoly` via `ordinaryHypergeometric` (`₂F₁`). -/
theorem krawtchoukPoly_eq_ordinaryHypergeometric (N : ℕ) (p : ℝ) (n x : Fin (N + 1)) :
    krawtchoukPoly N p n x = ordinaryHypergeometric (-(n.1 : ℝ)) (-(x.1 : ℝ)) (-(N : ℝ)) p⁻¹ := by
  rw [krawtchoukPoly_eq_generalized, Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]

/-- Explicit alternating binomial-quotient sum for `krawtchoukPoly N p n x`. -/
theorem krawtchoukPoly_eq_sum (N : ℕ) (p : ℝ) (n x : Fin (N + 1)) :
    krawtchoukPoly N p n x = ∑ k ∈ Finset.range (n.1 + 1),
      (-1 : ℝ) ^ k * (Nat.choose n.1 k : ℝ) * (Nat.choose x.1 k : ℝ) /
        (Nat.choose N k : ℝ) * p⁻¹ ^ k := by
  rw [krawtchoukPoly_def, Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (Nat.le_of_lt_succ n.2)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_neg_natCast_eq]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne', pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Self-duality `P̌_n(x) = P̌_x(n)` of Krawtchouk polynomials on `Fin (N + 1)`. -/
theorem krawtchoukPoly_symm (N : ℕ) (p : ℝ) (n x : Fin (N + 1)) :
    krawtchoukPoly N p n x = krawtchoukPoly N p x n := by
  rw [krawtchoukPoly_eq_ordinaryHypergeometric, krawtchoukPoly_eq_ordinaryHypergeometric,
    ordinaryHypergeometric_symm]

/-- Universal boundary normalization `P̌_n(0) = 1` for Krawtchouk polynomials. -/
@[simp] theorem krawtchoukPoly_zero_right (N : ℕ) (p : ℝ) (n : Fin (N + 1)) :
    krawtchoukPoly N p n 0 = 1 := by
  rw [krawtchoukPoly_symm, krawtchoukPoly_def, Fin.val_zero,
    Hypergeometric.terminatingGeneralized_zero]

@[simp] theorem krawtchoukPoly_zero_left (N : ℕ) (p : ℝ) (x : Fin (N + 1)) :
    krawtchoukPoly N p 0 x = 1 := by
  rw [krawtchoukPoly_def, Fin.val_zero, Hypergeometric.terminatingGeneralized_zero]

/-- Right-endpoint `${}_1 F_0` hypergeometric reduction `P̌_n(N) = ₁F₀(-n; - | p⁻¹)`. -/
theorem krawtchoukPoly_last_eq_terminatingGeneralized (N : ℕ) (p : ℝ) (n : Fin (N + 1)) :
    krawtchoukPoly N p n (Fin.last N) =
      Hypergeometric.terminatingGeneralized n.1 ![-(n.1 : ℝ)] ![] p⁻¹ := by
  rw [krawtchoukPoly_def, Hypergeometric.terminatingGeneralized_def,
    Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.le_of_lt_succ n.2)
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_last, mul_one]
  field_simp [ascPochhammer_eval_neg_natCast_ne_zero hkN,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- Right-endpoint closed form `P̌_n(N) = (1 - p⁻¹) ^ n` for Krawtchouk polynomials. -/
theorem krawtchoukPoly_last (N : ℕ) (p : ℝ) (n : Fin (N + 1)) :
    krawtchoukPoly N p n (Fin.last N) = (1 - p⁻¹) ^ n.1 := by
  rw [krawtchoukPoly_eq_sum]; simp only [Fin.val_last]
  have hsum : (∑ k ∈ range (n.1 + 1), (-1 : ℝ) ^ k * (Nat.choose n.1 k : ℝ) *
      (Nat.choose N k : ℝ) / (Nat.choose N k : ℝ) * p⁻¹ ^ k) =
      ∑ k ∈ range (n.1 + 1), (-p⁻¹) ^ k * 1 ^ (n.1 - k) * (Nat.choose n.1 k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkN := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.le_of_lt_succ n.2)
      simp only [one_pow, mul_one]; rw [neg_eq_neg_one_mul p⁻¹, mul_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne']
  rw [hsum, ← add_pow (-p⁻¹) 1 n.1]; ring

private lemma krawtchoukPoly_castSucc_sub_succ (M : ℕ) {p : ℝ} (hp : p ≠ 0) (n y : Fin (M + 1)) :
    krawtchoukPoly (M + 1) p n.succ y.castSucc - krawtchoukPoly (M + 1) p n.succ y.succ =
      ((n.1 + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) * p) * krawtchoukPoly M p n y := by
  rw [krawtchoukPoly_def, krawtchoukPoly_def, krawtchoukPoly_def,
    Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def,
    Hypergeometric.terminatingGeneralized_def, Fin.val_succ, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [Hypergeometric.generalizedCoeff_zero, sub_self, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjM := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Nat.le_of_lt_succ n.2)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_castSucc, Fin.val_succ]
  rw [← sub_div, ← sub_mul, ← mul_sub, Nat.cast_add y.1 1, Nat.cast_one,
    falling_forward_diff j (y.1 : ℝ), ascPochhammer_eval_succ_left_neg_succ j n.1,
    ascPochhammer_eval_succ_left_neg_succ j M, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hp, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j), hj1, hM1,
    ascPochhammer_eval_neg_natCast_ne_zero hjM]

/-- Bridge from `krawtchoukPoly` to `Krawtchouk.coeff 1 (1 - p) p` when `p ≠ 0`. -/
theorem krawtchoukPoly_mul_eq_coeff (N : ℕ) {p : ℝ} (hp : p ≠ 0) (n x : Fin (N + 1)) :
    (Nat.choose N n.1 : ℝ) * p ^ n.1 * krawtchoukPoly N p n x =
      Krawtchouk.coeff 1 (1 - p) p n.1 x.1 N := by
  induction N with
  | zero => rw [Fin.eq_zero n, Fin.eq_zero x]; simp
  | succ M ihM =>
    refine Fin.cases (by simp) (fun n₀ ↦ ?_) n
    rcases x with ⟨j, hj⟩; induction j with
    | zero =>
      change ((M + 1).choose (n₀.1 + 1) : ℝ) * p ^ (n₀.1 + 1) *
        krawtchoukPoly (M + 1) p n₀.succ 0 = Krawtchouk.coeff 1 (1 - p) p (n₀.1 + 1) 0 (M + 1)
      rw [krawtchoukPoly_zero_right, mul_one, Krawtchouk.coeff_def, one_pow, one_mul,
        Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)]
      · simp
    | succ j ihj =>
      have hjM : j ≤ M := by omega
      let y : Fin (M + 1) := ⟨j, by omega⟩
      have hprev : ((M + 1).choose (n₀.1 + 1) : ℝ) * p ^ (n₀.1 + 1) *
          krawtchoukPoly (M + 1) p n₀.succ y.castSucc =
          Krawtchouk.coeff 1 (1 - p) p (n₀.1 + 1) j (M + 1) := ihj (by omega)
      have hM := ihM n₀ y
      have hK1 := Krawtchouk.coeff_succ_N (1 : ℝ) (1 - p) p n₀.1 hjM
      have hK2 := Krawtchouk.coeff_succ_j_succ_N (1 : ℝ) (1 - p) p n₀.1 j M
      have hn1 : ((n₀.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀.1)
      have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      have hstep : ((M + 1).choose (n₀.1 + 1) : ℝ) * p ^ (n₀.1 + 1) *
          (krawtchoukPoly (M + 1) p n₀.succ y.castSucc -
            krawtchoukPoly (M + 1) p n₀.succ y.succ) =
          (M.choose n₀.1 : ℝ) * p ^ n₀.1 * krawtchoukPoly M p n₀ y := by
        rw [krawtchoukPoly_castSucc_sub_succ M hp n₀ y,
          eq_div_of_mul_eq hn1 (add_one_mul_choose M n₀.1).symm, pow_succ]
        field_simp [hp, hn1, hM1]
      change ((M + 1).choose (n₀.1 + 1) : ℝ) * p ^ (n₀.1 + 1) *
        krawtchoukPoly (M + 1) p n₀.succ y.succ =
        Krawtchouk.coeff 1 (1 - p) p (n₀.1 + 1) (j + 1) (M + 1)
      dsimp only [y] at hM; linear_combination hprev - hstep - hM + hK1 - hK2

/-- Complementary-parameter bridge to `Krawtchouk.coeff 1 p (1 - p)` when `p ≠ 1`. -/
theorem krawtchoukPoly_one_sub_mul_eq_coeff (N : ℕ) {p : ℝ} (hp : p ≠ 1) (n x : Fin (N + 1)) :
    (Nat.choose N n.1 : ℝ) * (1 - p) ^ n.1 * krawtchoukPoly N (1 - p) n x =
      Krawtchouk.coeff 1 p (1 - p) n.1 x.1 N := by
  simpa [sub_sub_cancel] using krawtchoukPoly_mul_eq_coeff N (sub_ne_zero.mpr hp.symm) n x

/-- Reflection symmetry `(-1)^n P̌_n(x) = P̌_n(N - x)` of Krawtchouk polynomials at `1 / 2`. -/
theorem krawtchoukPoly_half_rev (N : ℕ) (n x : Fin (N + 1)) :
    (-1 : ℝ) ^ n.1 * krawtchoukPoly N (1 / 2) n x = krawtchoukPoly N (1 / 2) n (Fin.rev x) := by
  have hxN : x.1 ≤ N := Nat.le_of_lt_succ x.2
  have hcoeff : (-1 : ℝ) ^ n.1 * Krawtchouk.coeff 1 (1 / 2 : ℝ) (1 / 2) n.1 x.1 N =
      Krawtchouk.coeff 1 (1 / 2 : ℝ) (1 / 2) n.1 (N - x.1) N := by
    conv_rhs => rw [Krawtchouk.coeff_def, one_pow, one_mul, ← Finset.sum_range_reflect]
    rw [Krawtchouk.coeff_def, one_pow, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsign : (-1 : ℝ) ^ n.1 * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (n.1 - i) := by
      rw [show (-1 : ℝ) ^ n.1 = (-1 : ℝ) ^ (n.1 - i) * (-1 : ℝ) ^ i by
        rw [← pow_add, Nat.sub_add_cancel hin], mul_assoc, ← mul_pow]; norm_num
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hin, Nat.sub_sub_self hxN]
    linear_combination ((N - x.1).choose (n.1 - i) : ℝ) * (x.1.choose i : ℝ) *
      (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (n.1 - i) * hsign
  have h1 := krawtchoukPoly_mul_eq_coeff N (by norm_num : (1 / 2 : ℝ) ≠ 0) n x
  have h2 := krawtchoukPoly_mul_eq_coeff N (by norm_num : (1 / 2 : ℝ) ≠ 0) n (Fin.rev x)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1 h2
  rw [Fin.val_rev, Nat.succ_sub_succ_eq_sub, ← hcoeff, ← h1] at h2
  have hne : (Nat.choose N n.1 : ℝ) * (1 / 2 : ℝ) ^ n.1 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ n.2)).ne')
      (pow_ne_zero n.1 (by norm_num))
  exact mul_left_cancel₀ hne (by linear_combination -h2)

/-- Difference equation `(finDiffOp B D P̌_n)(x) = n P̌_n(x)` for Krawtchouk (`p ≠ 0`). -/
theorem krawtchoukPoly_finDiffOp (N : ℕ) {p : ℝ} (hp : p ≠ 0) (n x : Fin (N + 1)) :
    finDiffOp (krawtchoukB N p) (krawtchoukD N p) (krawtchoukPoly N p n) x =
      (n.1 : ℝ) * krawtchoukPoly N p n x := by
  let c : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval (-(n.1 : ℝ)) * p⁻¹ ^ k /
    ((Nat.factorial k : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)))
  rw [show krawtchoukD N p = fun y ↦ (y.1 : ℝ) * (1 - p) by ext y; simp; ring]
  refine finDiffOp_sum_falling (krawtchoukB N p) (fun _ ↦ 1 - p) (by simp [Fin.val_last])
    (fun k ↦ (k : ℝ)) (fun k ↦ p * (k : ℝ) * ((N : ℝ) - (k : ℝ) + 1)) c (by simp) n.1
    (fun j y ↦ ?_) (fun k hkn ↦ ?_) (krawtchoukPoly N p n) ?_ x
  · simp only [krawtchoukB_apply, finFallingBasis]; push_cast
    linear_combination -p * ((j : ℝ) + 1) * mul_falling_eq j (y.1 : ℝ)
  · have hkN : k + 1 ≤ N := le_trans (Nat.succ_le_of_lt hkn) (Nat.le_of_lt_succ n.2)
    have hNstep : -(N : ℝ) + (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hc : c (k + 1) = (-(n.1 : ℝ) + (k : ℝ)) * p⁻¹ /
        (((k + 1 : ℕ) : ℝ) * (-(N : ℝ) + (k : ℝ))) * c k := by
      dsimp only [c]; rw [ascPochhammer_succ_eval k (-(n.1 : ℝ)),
        ascPochhammer_succ_eval k (-(N : ℝ)), Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), hk1,
        ascPochhammer_eval_neg_natCast_ne_zero (Nat.le_of_succ_le hkN), hNstep]
    rw [hc]; push_cast at hk1 ⊢; field_simp [hp, hk1, hNstep]; ring
  · ext y; rw [krawtchoukPoly_def, Hypergeometric.terminatingGeneralized_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, finFallingBasis,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma krawtchoukPoly_normSq_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (k N : ℕ) (hn : k < N + 1),
      (∑ x : Fin (N + 1), finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2 *
        krawtchoukPoly N p ⟨k, hn⟩ x * krawtchoukPoly N p ⟨k, hn⟩ x) =
        (krawtchoukNormSq N p ⟨k, hn⟩)⁻¹ := by
  intro k; induction k with
  | zero =>
    intro N hn; change (∑ x, _ * krawtchoukPoly N p 0 x * krawtchoukPoly N p 0 x) =
      (krawtchoukNormSq N p 0)⁻¹
    simp_rw [krawtchoukPoly_zero_left, mul_one, krawtchouk_sum_finPhi0_sq N hp0 hp1]
    simp [krawtchoukNormSq_def]
  | succ k ih =>
    intro N hn; rcases N with _ | M; · omega
    let n₀ : Fin (M + 1) := ⟨k, by omega⟩
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    change (∑ x, _ * krawtchoukPoly (M + 1) p n₀.succ x * krawtchoukPoly (M + 1) p n₀.succ x) =
      (krawtchoukNormSq (M + 1) p n₀.succ)⁻¹
    rw [normSq_sum_of_eigen (krawtchouk_isFinBirthDeathRates (M + 1) hp0 hp1) hk1
      (krawtchoukPoly_finDiffOp (M + 1) hp0.ne' n₀.succ)]
    have hsum : (∑ y : Fin (M + 1),
        finPhi0 (krawtchoukB (M + 1) p) (krawtchoukD (M + 1) p) y.castSucc ^ 2 *
          krawtchoukB (M + 1) p y.castSucc *
          (krawtchoukPoly (M + 1) p n₀.succ y.castSucc -
            krawtchoukPoly (M + 1) p n₀.succ y.succ) ^ 2) =
        ((k + 1 : ℕ) : ℝ) ^ 2 / (((M + 1 : ℕ) : ℝ) * p) * (krawtchoukNormSq M p n₀)⁻¹ := by
      rw [← ih M (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [krawtchoukPoly_castSucc_sub_succ M hp0.ne' n₀ y,
        krawtchouk_finPhi0_sq (M + 1) hp0 hp1 y.castSucc, krawtchouk_finPhi0_sq M hp0 hp1 y,
        krawtchoukB_apply, Fin.val_castSucc]
      have hw : ((M + 1).choose y.1 : ℝ) * (p / (1 - p)) ^ y.1 *
          (p * (((M + 1 : ℕ) : ℝ) - y.1)) =
          ((M + 1 : ℕ) : ℝ) * (M.choose y.1 : ℝ) * p * (p / (1 - p)) ^ y.1 := by
        linear_combination p * (p / (1 - p)) ^ y.1 *
          mul_choose_sub_self M y.1 (Nat.le_of_lt_succ y.2)
      rw [hw]; dsimp only [n₀]; field_simp [hM1, hp0.ne']
    rw [hsum, krawtchoukNormSq_def, krawtchoukNormSq_def, Fin.val_succ]; dsimp only [n₀]
    rw [eq_div_of_mul_eq hk1 (add_one_mul_choose M k).symm, div_pow, div_pow, pow_succ p k,
      pow_succ (1 - p) k, pow_succ (1 - p) M]
    field_simp [hk1, hM1, hp0.ne', (sub_pos.mpr hp1).ne',
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ M)).ne']

/-- Orthogonality and exact squared-norm identity `∑ x, φ₀(x)² P̌_n(x) P̌_m(x) = δ_{n,m} / d_n²`
for Krawtchouk polynomials (`0 < p < 1`). -/
theorem krawtchoukPoly_orthogonality (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2 *
      krawtchoukPoly N p n x * krawtchoukPoly N p m x) =
      if n = m then (krawtchoukNormSq N p n)⁻¹ else 0 := by
  split_ifs with hnm
  · subst hnm; exact krawtchoukPoly_normSq_sum hp0 hp1 n.1 N n.2
  · exact orthogonal_of_finDiffOp_eigen (krawtchouk_isFinBirthDeathRates N hp0 hp1)
      (krawtchoukPoly_finDiffOp N hp0.ne' n) (krawtchoukPoly_finDiffOp N hp0.ne' m)
      (mod_cast Fin.val_ne_of_ne hnm)

/-! ### Section 2: Hahn Birth and Death Process and Polynomials -/

/-- Quadratic birth rate `B(x) = (x + a)(N - x)` of the Hahn process on `Fin (N + 1)`. -/
def hahnB (N : ℕ) (a : ℝ) (x : Fin (N + 1)) : ℝ := (x.1 + a) * ((N : ℝ) - x.1)
theorem hahnB_def (N : ℕ) (a : ℝ) : hahnB N a = fun x ↦ (x.1 + a) * ((N : ℝ) - x.1) := by rfl
@[simp] theorem hahnB_apply (N : ℕ) (a : ℝ) (x : Fin (N + 1)) :
    hahnB N a x = (x.1 + a) * ((N : ℝ) - x.1) := by rfl

/-- Quadratic death rate `D(x) = x (b + N - x)` of the Hahn process on `Fin (N + 1)`. -/
def hahnD (N : ℕ) (b : ℝ) (x : Fin (N + 1)) : ℝ := x.1 * (b + (N : ℝ) - x.1)
theorem hahnD_def (N : ℕ) (b : ℝ) : hahnD N b = fun x ↦ x.1 * (b + (N : ℝ) - x.1) := by rfl
@[simp] theorem hahnD_apply (N : ℕ) (b : ℝ) (x : Fin (N + 1)) :
    hahnD N b x = x.1 * (b + (N : ℝ) - x.1) := by rfl

/-- For `0 < a` and `0 < b`, the Hahn rates satisfy `IsFinBirthDeathRates`. -/
theorem hahn_isFinBirthDeathRates (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFinBirthDeathRates (hahnB N a) (hahnD N b) := by
  rw [isFinBirthDeathRates_iff]
  refine ⟨fun _ hx ↦ mul_pos (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hx)),
    by simp [Fin.val_last], by simp, fun x hx ↦ ?_⟩
  have hxN : (x.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ x.2)
  exact mul_pos (Nat.cast_pos.mpr hx) (by linarith)

/-- Quadratic eigenvalue `ℰ(n) = n (n + a + b - 1)` of the Hahn process on `Fin (N + 1)`. -/
def hahnEigenvalue {N : ℕ} (a b : ℝ) (n : Fin (N + 1)) : ℝ := n.1 * (n.1 + a + b - 1)
theorem hahnEigenvalue_def {N : ℕ} (a b : ℝ) :
    hahnEigenvalue (N := N) a b = fun n ↦ n.1 * (n.1 + a + b - 1) := by rfl
@[simp] theorem hahnEigenvalue_apply {N : ℕ} (a b : ℝ) (n : Fin (N + 1)) :
    hahnEigenvalue a b n = n.1 * (n.1 + a + b - 1) := by rfl

/-- Ground-state eigenvalue `ℰ(0) = 0` for the Hahn process. -/
theorem hahnEigenvalue_zero {N : ℕ} (a b : ℝ) :
    hahnEigenvalue a b (0 : Fin (N + 1)) = 0 := by simp

/-- Strict monotonicity of `hahnEigenvalue a b` on `Fin (N + 1)` for `0 < a` and `0 < b`. -/
theorem hahnEigenvalue_strictMono {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (hahnEigenvalue (N := N) a b) := by
  intro m n hmn
  have hlt : m.1 < n.1 := hmn
  have hle1 : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlt)
  have hdiff : (0 : ℝ) < (n.1 : ℝ) - (m.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hsum : 0 < (n.1 : ℝ) + (m.1 : ℝ) + a + b - 1 := by
    have : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
    linarith
  have hfac : hahnEigenvalue a b n - hahnEigenvalue a b m =
      ((n.1 : ℝ) - (m.1 : ℝ)) * ((n.1 : ℝ) + (m.1 : ℝ) + a + b - 1) := by
    simp only [hahnEigenvalue_apply]; ring
  linarith [mul_pos hdiff hsum]

/-- Closed-form weight `φ₀(x)² = N.choose x * ((a)_x (b)_{N - x} / (b)_N)` for Hahn. -/
theorem hahn_finPhi0_sq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Fin (N + 1)) :
    finPhi0 (hahnB N a) (hahnD N b) x ^ 2 = (Nat.choose N x.1 : ℝ) *
      ((ascPochhammer ℝ x.1).eval a * (ascPochhammer ℝ (N - x.1)).eval b /
        (ascPochhammer ℝ N).eval b) := by
  rw [finPhi0_sq (hahn_isFinBirthDeathRates N ha hb) x]
  have hbN : (ascPochhammer ℝ N).eval b ≠ 0 := (ascPochhammer_eval_pos hb N).ne'
  rcases x with ⟨k, hk⟩; dsimp only; induction k with
  | zero => simp [div_self hbN]
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hk
    have hbm : b + (N : ℝ) - ((m + 1 : ℕ) : ℝ) ≠ 0 := by
      have : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
      linarith
    have hb_split : (ascPochhammer ℝ (N - m)).eval b =
        (ascPochhammer ℝ (N - (m + 1))).eval b * (b + (N : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      rw [show N - m = (N - (m + 1)) + 1 by omega, ascPochhammer_succ_eval]
      congr 1; rw [Nat.cast_sub hmN]; ring
    rw [Finset.prod_range_succ, ih (Nat.lt_of_succ_lt hk),
      finRateRatio_of_lt (hahnB N a) (hahnD N b) hmN, hb_split, ascPochhammer_succ_eval m a]
    simp only [hahnB_apply, hahnD_apply]
    field_simp [hbN, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), hbm]
    linear_combination (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) *
      (ascPochhammer ℝ (N - (m + 1))).eval b * (choose_succ_mul N m hmN.le).symm

/-- Chu–Vandermonde sum `∑ x, φ₀(x)² = (a + b)_N / (b)_N` for the Hahn process. -/
theorem hahn_sum_finPhi0_sq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∑ x : Fin (N + 1), finPhi0 (hahnB N a) (hahnD N b) x ^ 2) =
      (ascPochhammer ℝ N).eval (a + b) / (ascPochhammer ℝ N).eval b := by
  simp_rw [hahn_finPhi0_sq N ha hb, ← mul_div_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose N k : ℝ) *
    ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ (N - k)).eval b) /
      (ascPochhammer ℝ N).eval b) (N + 1), ← Finset.sum_div]
  congr 1; rw [ascPochhammer_eval_add_eq_sum a b N]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Ground-state normalization square `d₀² = (b)_N / (a + b)_N` for the Hahn process. -/
theorem hahn_finNormConst0_sq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    finNormConst0 (hahnB N a) (hahnD N b) ^ 2 =
      (ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b) := by
  rw [finNormConst0_def, hahn_sum_finPhi0_sq N ha hb, div_pow, one_pow,
    Real.sq_sqrt (div_nonneg (ascPochhammer_eval_pos (add_pos ha hb) N).le
      (ascPochhammer_eval_pos hb N).le), one_div, inv_div]

/-- Polya stationary measure `π(x) = N.choose x * ((a)_x (b)_{N - x} / (a + b)_N)` of Hahn. -/
theorem hahn_finStationaryDist (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Fin (N + 1)) :
    finStationaryDist (hahnB N a) (hahnD N b) x = (Nat.choose N x.1 : ℝ) *
      ((ascPochhammer ℝ x.1).eval a * (ascPochhammer ℝ (N - x.1)).eval b /
        (ascPochhammer ℝ N).eval (a + b)) := by
  rw [finStationaryDist_apply, hahn_finNormConst0_sq N ha hb, hahn_finPhi0_sq N ha hb]
  field_simp [(ascPochhammer_eval_pos hb N).ne', (ascPochhammer_eval_pos (add_pos ha hb) N).ne']

/-- Pole-free squared eigenfunction normalization `d_n²` for the Hahn process, remaining positive
along `a + b = 1` via cancellation of `2n + a + b - 1` from `(n + a + b - 1)_{N + 1}`. -/
def hahnNormSq (N : ℕ) (a b : ℝ) (n : Fin (N + 1)) : ℝ :=
  (Nat.choose N n.1 : ℝ) * (ascPochhammer ℝ n.1).eval a * (ascPochhammer ℝ N).eval b /
    ((ascPochhammer ℝ n.1).eval b * (ascPochhammer ℝ n.1).eval ((n.1 : ℝ) + a + b - 1) *
      (ascPochhammer ℝ (N - n.1)).eval (2 * (n.1 : ℝ) + a + b))
theorem hahnNormSq_def (N : ℕ) (a b : ℝ) (n : Fin (N + 1)) : hahnNormSq N a b n =
    (Nat.choose N n.1 : ℝ) * (ascPochhammer ℝ n.1).eval a * (ascPochhammer ℝ N).eval b /
      ((ascPochhammer ℝ n.1).eval b * (ascPochhammer ℝ n.1).eval ((n.1 : ℝ) + a + b - 1) *
        (ascPochhammer ℝ (N - n.1)).eval (2 * (n.1 : ℝ) + a + b)) := by rfl

private lemma ascPochhammer_eval_nat_add_sub_one_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (m : ℕ) : 0 < (ascPochhammer ℝ m).eval ((m : ℝ) + a + b - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ascPochhammer_eval_pos (by linarith) m

/-- Strict positivity of `hahnNormSq N a b n` for `0 < a` and `0 < b` (`a + b = 1` included). -/
theorem hahnNormSq_pos (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : Fin (N + 1)) :
    0 < hahnNormSq N a b n := by
  rw [hahnNormSq_def]
  have := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (Nat.le_of_lt_succ n.2))
  have := ascPochhammer_eval_pos ha n.1; have := ascPochhammer_eval_pos hb N
  have := ascPochhammer_eval_pos hb n.1; have := ascPochhammer_eval_nat_add_sub_one_pos ha hb n.1
  have := ascPochhammer_eval_pos (show 0 < 2 * (n.1 : ℝ) + a + b by positivity) (N - n.1)
  positivity

/-- Uncancelled quotient form of `hahnNormSq` whenever `a + b ≠ 1` or `1 ≤ n`. -/
theorem hahnNormSq_eq_div (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : Fin (N + 1))
    (h : a + b ≠ 1 ∨ 1 ≤ n.1) :
    hahnNormSq N a b n = (Nat.choose N n.1 : ℝ) *
      ((ascPochhammer ℝ n.1).eval a * (2 * (n.1 : ℝ) + a + b - 1) *
        (ascPochhammer ℝ N).eval (a + b) /
        ((ascPochhammer ℝ n.1).eval b *
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1))) *
      ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)) := by
  have hnN : n.1 ≤ N := Nat.le_of_lt_succ n.2
  set f : ℝ := 2 * (n.1 : ℝ) + a + b - 1
  have hf : f ≠ 0 := by
    rcases Nat.eq_zero_or_pos n.1 with hn0 | hpos
    · rcases h with hab | hn1
      · dsimp only [f]; rw [hn0, Nat.cast_zero]; exact fun h0 ↦ hab (by linarith)
      · omega
    · have : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hpos
      dsimp only [f]; linarith
  have hsplit : (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1) =
      (ascPochhammer ℝ n.1).eval ((n.1 : ℝ) + a + b - 1) * f *
        (ascPochhammer ℝ (N - n.1)).eval (2 * (n.1 : ℝ) + a + b) := by
    refine (congrArg (fun t ↦ (ascPochhammer ℝ t).eval ((n.1 : ℝ) + a + b - 1))
      (show N + 1 = (n.1 + 1) + (N - n.1) by omega)).trans ?_
    rw [Hypergeometric.ascPochhammer_eval_add (n.1 + 1) (N - n.1) ((n.1 : ℝ) + a + b - 1),
      ascPochhammer_succ_eval n.1 ((n.1 : ℝ) + a + b - 1)]
    congr 1; · dsimp only [f]; ring
    · congr 1; push_cast; ring
  rw [hahnNormSq_def, hsplit]
  field_simp [hf, (ascPochhammer_eval_pos (add_pos ha hb) N).ne',
    (ascPochhammer_eval_pos hb n.1).ne', (ascPochhammer_eval_nat_add_sub_one_pos ha hb n.1).ne',
    (ascPochhammer_eval_pos (show 0 < 2 * (n.1 : ℝ) + a + b by positivity) (N - n.1)).ne']

/-- Dual-normalized Hahn polynomial `P̌_n(x) = ₃F₂(-n, n + a + b - 1, -x; a, -N | 1)`. -/
def hahnPoly (N : ℕ) (a b : ℝ) (n x : Fin (N + 1)) : ℝ :=
  Hypergeometric.terminatingGeneralized n.1
    ![-(n.1 : ℝ), (n.1 : ℝ) + a + b - 1, -(x.1 : ℝ)] ![a, -(N : ℝ)] 1
theorem hahnPoly_def (N : ℕ) (a b : ℝ) (n x : Fin (N + 1)) : hahnPoly N a b n x =
    Hypergeometric.terminatingGeneralized n.1
      ![-(n.1 : ℝ), (n.1 : ℝ) + a + b - 1, -(x.1 : ℝ)] ![a, -(N : ℝ)] 1 := by rfl

/-- Representation of `hahnPoly` via `Hypergeometric.generalized`. -/
theorem hahnPoly_eq_generalized (N : ℕ) (a b : ℝ) (n x : Fin (N + 1)) :
    hahnPoly N a b n x = Hypergeometric.generalized
      ![-(n.1 : ℝ), (n.1 : ℝ) + a + b - 1, -(x.1 : ℝ)] ![a, -(N : ℝ)] 1 :=
  Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![a, -(N : ℝ)] 1 rfl

/-- Universal boundary normalization `P̌_n(0) = 1` for Hahn polynomials. -/
@[simp] theorem hahnPoly_zero_right (N : ℕ) (a b : ℝ) (n : Fin (N + 1)) :
    hahnPoly N a b n 0 = 1 := by
  rw [hahnPoly_def, Hypergeometric.terminatingGeneralized_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
      ascPochhammer_ne_zero_eval_zero ℝ hk0]
  · simp

@[simp] theorem hahnPoly_zero_left (N : ℕ) (a b : ℝ) (x : Fin (N + 1)) :
    hahnPoly N a b 0 x = 1 := by
  rw [hahnPoly_def, Fin.val_zero, Hypergeometric.terminatingGeneralized_zero]

/-- Right-endpoint `${}_2 F_1(1)` reduction `P̌_n(N) = ₂F₁(-n, n + a + b - 1; a | 1)` for Hahn. -/
theorem hahnPoly_last_eq_terminatingGeneralized (N : ℕ) (a b : ℝ) (n : Fin (N + 1)) :
    hahnPoly N a b n (Fin.last N) =
      Hypergeometric.terminatingGeneralized n.1 ![-(n.1 : ℝ), (n.1 : ℝ) + a + b - 1] ![a] 1 := by
  rw [hahnPoly_def, Hypergeometric.terminatingGeneralized_def,
    Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.le_of_lt_succ n.2)
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Fin.val_last, one_pow, mul_one]
  rw [show (Nat.factorial k : ℝ) * ((ascPochhammer ℝ k).eval a *
      (ascPochhammer ℝ k).eval (-(N : ℝ))) = ((Nat.factorial k : ℝ) *
        (ascPochhammer ℝ k).eval a) * (ascPochhammer ℝ k).eval (-(N : ℝ)) by ring,
    mul_div_mul_right _ _ (ascPochhammer_eval_neg_natCast_ne_zero hkN)]

/-- Chu–Vandermonde right-endpoint formula `P̌_n(N) = (-1)^n (b)_n / (a)_n` for Hahn (`0 < a`). -/
theorem hahnPoly_last (N : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) (n : Fin (N + 1)) :
    hahnPoly N a b n (Fin.last N) =
      (-1 : ℝ) ^ n.1 * (ascPochhammer ℝ n.1).eval b / (ascPochhammer ℝ n.1).eval a := by
  rw [hahnPoly_last_eq_terminatingGeneralized,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![a] 1 rfl,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    ordinaryHypergeometric_neg_natCast_one n.1 ((n.1 : ℝ) + a + b - 1) (fun k _ ↦ by positivity),
    show a - ((n.1 : ℝ) + a + b - 1) = 1 - b - (n.1 : ℝ) by ring,
    Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]

/-- Difference equation `(finDiffOp B D P̌_n)(x) = ℰ(n) P̌_n(x)` for Hahn (`0 < a`). -/
theorem hahnPoly_finDiffOp (N : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) (n x : Fin (N + 1)) :
    finDiffOp (hahnB N a) (hahnD N b) (hahnPoly N a b n) x =
      hahnEigenvalue a b n * hahnPoly N a b n x := by
  let c : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (-(n.1 : ℝ)) * (ascPochhammer ℝ k).eval ((n.1 : ℝ) + a + b - 1) /
      ((Nat.factorial k : ℝ) * ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-(N : ℝ))))
  rw [hahnD_def, hahnEigenvalue_apply]
  refine finDiffOp_sum_falling (hahnB N a) (fun y ↦ b + (N : ℝ) - y.1) (by simp [Fin.val_last])
    (fun k ↦ (k : ℝ) * ((k : ℝ) + a + b - 1))
    (fun k ↦ (k : ℝ) * (a + (k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) + 1)) c (by simp) n.1
    (fun j y ↦ ?_) (fun k hkn ↦ ?_) (hahnPoly N a b n) ?_ x
  · simp only [hahnB_apply, finFallingBasis]; push_cast
    linear_combination ((j : ℝ) + 1) * ((N : ℝ) - (y.1 : ℝ) - a - j) * mul_falling_eq j (y.1 : ℝ)
  · have hkN : k + 1 ≤ N := le_trans (Nat.succ_le_of_lt hkn) (Nat.le_of_lt_succ n.2)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hastep : a + (k : ℝ) ≠ 0 := by positivity
    have hNstep : -(N : ℝ) + (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hc : c (k + 1) = (-(n.1 : ℝ) + (k : ℝ)) * ((n.1 : ℝ) + a + b - 1 + (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * (a + (k : ℝ)) * (-(N : ℝ) + (k : ℝ))) * c k := by
      dsimp only [c]; rw [ascPochhammer_succ_eval k (-(n.1 : ℝ)),
        ascPochhammer_succ_eval k ((n.1 : ℝ) + a + b - 1), ascPochhammer_succ_eval k a,
        ascPochhammer_succ_eval k (-(N : ℝ)), Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), hk1,
        (ascPochhammer_eval_pos ha k).ne', hastep,
        ascPochhammer_eval_neg_natCast_ne_zero (Nat.le_of_succ_le hkN), hNstep]
    rw [hc]; push_cast at hk1 ⊢; field_simp [hk1, hastep, hNstep]; ring
  · ext y; rw [hahnPoly_def, Hypergeometric.terminatingGeneralized_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, finFallingBasis,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_pow, mul_one]; ring

private lemma hahnPoly_castSucc_sub_succ (M : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (n y : Fin (M + 1)) :
    hahnPoly (M + 1) a b n.succ y.castSucc - hahnPoly (M + 1) a b n.succ y.succ =
      ((n.1 + 1 : ℕ) : ℝ) * ((n.1 : ℝ) + a + b) / (a * ((M + 1 : ℕ) : ℝ)) *
        hahnPoly M (a + 1) (b + 1) n y := by
  rw [hahnPoly_def, hahnPoly_def, hahnPoly_def, Hypergeometric.terminatingGeneralized_def,
    Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def,
    Fin.val_succ, ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Hypergeometric.generalizedCoeff_zero, sub_self, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjM := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Nat.le_of_lt_succ n.2)
  have h2 := Hypergeometric.ascPochhammer_eval_succ_left j ((n.1 : ℝ) + a + b)
  rw [show (n.1 : ℝ) + a + b + 1 = (n.1 : ℝ) + (a + 1) + (b + 1) - 1 by ring] at h2
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Fin.val_castSucc, Fin.val_succ, one_pow, mul_one]
  rw [← sub_div, ← mul_sub, Nat.cast_add y.1 1, Nat.cast_one, falling_forward_diff j (y.1 : ℝ),
    ascPochhammer_eval_succ_left_neg_succ j n.1, ascPochhammer_eval_succ_left_neg_succ j M,
    show ((n.1 + 1 : ℕ) : ℝ) + a + b - 1 = (n.1 : ℝ) + a + b by push_cast; ring, h2,
    Hypergeometric.ascPochhammer_eval_succ_left j a, Nat.factorial_succ, Nat.cast_mul]
  field_simp [ha.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j), hj1, hM1,
    ascPochhammer_eval_neg_natCast_ne_zero hjM,
    (ascPochhammer_eval_pos (show 0 < a + 1 by linarith) j).ne']

private lemma hahnPoly_normSq_sum :
    ∀ (k : ℕ) {a b : ℝ} (_ : 0 < a) (_ : 0 < b) (N : ℕ) (hn : k < N + 1),
      (∑ x : Fin (N + 1), finPhi0 (hahnB N a) (hahnD N b) x ^ 2 *
        hahnPoly N a b ⟨k, hn⟩ x * hahnPoly N a b ⟨k, hn⟩ x) =
        (hahnNormSq N a b ⟨k, hn⟩)⁻¹ := by
  intro k; induction k with
  | zero =>
    intro a b ha hb N hn; change (∑ x, _ * hahnPoly N a b 0 x * hahnPoly N a b 0 x) =
      (hahnNormSq N a b 0)⁻¹
    simp_rw [hahnPoly_zero_left, mul_one, hahn_sum_finPhi0_sq N ha hb]; simp [hahnNormSq_def]
  | succ k ih =>
    intro a b ha hb N hn; rcases N with _ | M; · omega
    let n₀ : Fin (M + 1) := ⟨k, by omega⟩
    have ha1 : 0 < a + 1 := by linarith
    have hb1 : 0 < b + 1 := by linarith
    have heig_pos : 0 < hahnEigenvalue a b n₀.succ := by
      rw [hahnEigenvalue_apply, Fin.val_succ]; push_cast
      rw [show (k : ℝ) + 1 + a + b - 1 = (k : ℝ) + a + b by ring]; positivity
    change (∑ x, _ * hahnPoly (M + 1) a b n₀.succ x * hahnPoly (M + 1) a b n₀.succ x) =
      (hahnNormSq (M + 1) a b n₀.succ)⁻¹
    rw [normSq_sum_of_eigen (hahn_isFinBirthDeathRates (M + 1) ha hb) heig_pos.ne'
      (hahnPoly_finDiffOp (M + 1) ha b n₀.succ)]
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hsum : (∑ y : Fin (M + 1),
        finPhi0 (hahnB (M + 1) a) (hahnD (M + 1) b) y.castSucc ^ 2 * hahnB (M + 1) a y.castSucc *
          (hahnPoly (M + 1) a b n₀.succ y.castSucc - hahnPoly (M + 1) a b n₀.succ y.succ) ^ 2) =
        (((k + 1 : ℕ) : ℝ) * ((k : ℝ) + a + b)) ^ 2 / (a * ((M + 1 : ℕ) : ℝ)) *
          (hahnNormSq M (a + 1) (b + 1) n₀)⁻¹ := by
      rw [← ih ha1 hb1 M (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hw : finPhi0 (hahnB (M + 1) a) (hahnD (M + 1) b) y.castSucc ^ 2 *
          hahnB (M + 1) a y.castSucc =
          a * ((M + 1 : ℕ) : ℝ) * finPhi0 (hahnB M (a + 1)) (hahnD M (b + 1)) y ^ 2 := by
        rw [hahn_finPhi0_sq (M + 1) ha hb y.castSucc, hahn_finPhi0_sq M ha1 hb1 y,
          hahnB_apply, Fin.val_castSucc, show M + 1 - y.1 = (M - y.1) + 1 by omega,
          Hypergeometric.ascPochhammer_eval_succ_left (M - y.1) b,
          Hypergeometric.ascPochhammer_eval_succ_left M b]
        have ha_y : (ascPochhammer ℝ y.1).eval a * ((y.1 : ℝ) + a) =
            a * (ascPochhammer ℝ y.1).eval (a + 1) := by
          rw [add_comm (y.1 : ℝ) a, ← ascPochhammer_succ_eval y.1 a,
            Hypergeometric.ascPochhammer_eval_succ_left y.1 a]
        have hnum : ((M + 1).choose y.1 : ℝ) * (ascPochhammer ℝ y.1).eval a *
            (((y.1 : ℝ) + a) * (((M + 1 : ℕ) : ℝ) - y.1)) =
            a * ((M + 1 : ℕ) : ℝ) * (M.choose y.1 : ℝ) * (ascPochhammer ℝ y.1).eval (a + 1) := by
          linear_combination (ascPochhammer ℝ y.1).eval a * ((y.1 : ℝ) + a) *
            mul_choose_sub_self M y.1 (Nat.le_of_lt_succ y.2) +
            ((M + 1 : ℕ) : ℝ) * (M.choose y.1 : ℝ) * ha_y
        field_simp [hb.ne', (ascPochhammer_eval_pos hb1 M).ne']
        linear_combination (ascPochhammer ℝ (M - y.1)).eval (b + 1) * hnum
      rw [hw, hahnPoly_castSucc_sub_succ M ha b n₀ y]; dsimp only [n₀]; field_simp [ha.ne', hM1]
    rw [hsum, hahnEigenvalue_apply, hahnNormSq_def, hahnNormSq_def, Fin.val_succ]; dsimp only [n₀]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hab_k := Hypergeometric.ascPochhammer_eval_succ_left k ((k : ℝ) + a + b)
    rw [show (k : ℝ) + a + b + 1 = (k : ℝ) + (a + 1) + (b + 1) - 1 by ring] at hab_k
    rw [show ((k + 1 : ℕ) : ℝ) + a + b - 1 = (k : ℝ) + a + b by push_cast; ring,
      Nat.succ_sub_succ_eq_sub,
      show 2 * ((k + 1 : ℕ) : ℝ) + a + b = 2 * (k : ℝ) + (a + 1) + (b + 1) by push_cast; ring,
      eq_div_of_mul_eq hk1 (add_one_mul_choose M k).symm,
      Hypergeometric.ascPochhammer_eval_succ_left k a,
      Hypergeometric.ascPochhammer_eval_succ_left k b,
      Hypergeometric.ascPochhammer_eval_succ_left M b, hab_k]
    field_simp [ha.ne', hb.ne', hk1, hM1, (show (k : ℝ) + a + b ≠ 0 by positivity),
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ M)).ne',
      (ascPochhammer_eval_pos ha1 k).ne', (ascPochhammer_eval_pos hb1 k).ne',
      (ascPochhammer_eval_pos hb1 M).ne', (ascPochhammer_eval_nat_add_sub_one_pos ha1 hb1 k).ne',
      (ascPochhammer_eval_pos (by positivity : 0 < 2 * (k : ℝ) + (a + 1) + (b + 1)) (M - k)).ne']

/-- Orthogonality and exact squared-norm identity `∑ x, φ₀(x)² P̌_n(x) P̌_m(x) = δ_{n,m} / d_n²`
for Hahn polynomials (`0 < a`, `0 < b`, including `a + b = 1`). -/
theorem hahnPoly_orthogonality (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1),
      finPhi0 (hahnB N a) (hahnD N b) x ^ 2 * hahnPoly N a b n x * hahnPoly N a b m x) =
      if n = m then (hahnNormSq N a b n)⁻¹ else 0 := by
  split_ifs with hnm
  · subst hnm; exact hahnPoly_normSq_sum n.1 ha hb N n.2
  · exact orthogonal_of_finDiffOp_eigen (hahn_isFinBirthDeathRates N ha hb)
      (hahnPoly_finDiffOp N ha b n) (hahnPoly_finDiffOp N ha b m)
      ((hahnEigenvalue_strictMono ha hb).injective.ne hnm)

end Papers.arxiv_2212_10710
