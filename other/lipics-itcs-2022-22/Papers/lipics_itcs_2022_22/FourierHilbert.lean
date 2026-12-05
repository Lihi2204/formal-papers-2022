module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Papers.lipics_itcs_2022_22.Norms

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Fourier Analysis and Concatenated Hilbert Spaces

Formalizes Sections 2.2 and 2.3 of Bhattiprolu, Lee, and Tulsiani,
*"Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck Problem"*
(LIPIcs ITCS 2022, `doi:10.4230/LIPIcs.ITCS.2022.22`).

Reuses `Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`, `Cslib.BitString.levelWeight`,
and `Cslib.BitString.signVal` from `CslibFrontier`.

## Main definitions

* `Papers.lipics_itcs_2022_22.fourierOp`, `invFourierOp`: the Boolean Fourier transform `F` and
  its adjoint/inverse `F*`.
* `Papers.lipics_itcs_2022_22.linearFourier`, `linearFourierAdj`: the degree-1 Fourier transform
  `F_1` and its adjoint `F_1*`.
* `Papers.lipics_itcs_2022_22.innerHE`, `normHE`: expectation inner product and norm on `H_E`.
* `Papers.lipics_itcs_2022_22.innerHF1`, `normHF1`: counting inner product and norm on `H_F^1`.
* `Papers.lipics_itcs_2022_22.innerConcatHE`, `normConcatHE`: expectation inner product and norm
  on `H_E^{⊕ V}`.
* `Papers.lipics_itcs_2022_22.innerConcatHF1`, `normConcatHF1`: vertex-averaged inner product
  and norm on `(H_F^1)^{⊕ V}`.
* `Papers.lipics_itcs_2022_22.concatF1`, `concatF1Adj`: vertex-wise linear Fourier transform
  `F_1` and its adjoint `F_1*`.

## Main results

* `Papers.lipics_itcs_2022_22.invFourierOp_fourierOp`: Fact 2.4 (`F* F = Id`).
* `Papers.lipics_itcs_2022_22.parseval_normHE`, `levelWeight_one_le_normHE_sq`: Fact 2.5
  (Parseval's identity and `W_1(f) ≤ ‖f‖_{L_2}^2`).
* `Papers.lipics_itcs_2022_22.normHF1_eq_normHE_linear`: Remark 2.6 (`H_F^1` embeds isometrically
  into `H_E` via `a ↦ (x ↦ ⟨a, x⟩)`).
* `Papers.lipics_itcs_2022_22.innerConcatHE_concatF1Adj`: adjunction between `concatF1` and
  `concatF1Adj`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Cslib.BitString
open scoped BigOperators

section BasicSpaces

variable {ι : Type*} [Fintype ι]

/-- Evaluation of the real sign vector of a Boolean string `x : ι → Bool`. -/
def signVec (x : ι → Bool) : ι → ℝ :=
  fun i => signVal (x i)

/-- The inverse Boolean Fourier transform `F* : ℝ^{2^ι} → ℝ^{±1}^ι`. -/
noncomputable def invFourierOp (c : Finset ι → ℝ) : (ι → Bool) → ℝ :=
  fun x => ∑ S, c S * chi ℝ S x

/-- The adjoint `F_1* : ℝ^ι → ℝ^{±1}^ι`, mapping `a` to the linear Boolean function
`x ↦ ∑ i, a i · signVal (x i)`. -/
def linearFourierAdj (a : ι → ℝ) : (ι → Bool) → ℝ :=
  fun x => ∑ i, a i * signVal (x i)

/-- Inner product on the linear Fourier space `H_F^1 = ℝ^ι`: counting inner product. -/
def innerHF1 (a b : ι → ℝ) : ℝ :=
  ∑ i, a i * b i

/-- Hilbert norm on `H_F^1`: `‖a‖_H = ‖a‖_{ℓ_2} = √(∑_i a(i)^2)`. -/
noncomputable def normHF1 (a : ι → ℝ) : ℝ :=
  √(innerHF1 a a)

/-- Evaluation of `linearFourierAdj a` at `x`. -/
theorem linearFourierAdj_apply (a : ι → ℝ) (x : ι → Bool) :
    linearFourierAdj a x = ∑ i, a i * signVal (x i) := by rfl

/-- `innerHF1` expressed as a finite sum. -/
theorem innerHF1_eq_sum (a b : ι → ℝ) : innerHF1 a b = ∑ i, a i * b i := by rfl

/-- `innerHF1` is symmetric. -/
theorem innerHF1_comm (a b : ι → ℝ) : innerHF1 a b = innerHF1 b a := by
  simp only [innerHF1, mul_comm]

/-- `innerHF1` is additive in the left argument. -/
theorem innerHF1_add_left (a b c : ι → ℝ) :
    innerHF1 (a + b) c = innerHF1 a c + innerHF1 b c := by
  simp only [innerHF1, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `innerHF1` is subtractive in the left argument. -/
theorem innerHF1_sub_left (a b c : ι → ℝ) :
    innerHF1 (a - b) c = innerHF1 a c - innerHF1 b c := by
  simp only [innerHF1, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `innerHF1` is subtractive in the right argument. -/
theorem innerHF1_sub_right (a b c : ι → ℝ) :
    innerHF1 a (b - c) = innerHF1 a b - innerHF1 a c := by
  simp only [innerHF1, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `innerHF1` scales in the left argument. -/
theorem innerHF1_smul_left (t : ℝ) (a b : ι → ℝ) :
    innerHF1 (t • a) b = t * innerHF1 a b := by
  simp only [innerHF1, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `innerHF1` scales in the right argument. -/
theorem innerHF1_smul_right (t : ℝ) (a b : ι → ℝ) :
    innerHF1 a (t • b) = t * innerHF1 a b := by
  rw [innerHF1_comm, innerHF1_smul_left, innerHF1_comm]

/-- `normHF1 a` equals `√(innerHF1 a a)`. -/
theorem normHF1_eq_sqrt (a : ι → ℝ) : normHF1 a = √(innerHF1 a a) := by rfl

/-- `innerHF1 a a` is nonnegative. -/
theorem innerHF1_self_nonneg (a : ι → ℝ) : 0 ≤ innerHF1 a a :=
  sum_nonneg fun _ _ => mul_self_nonneg _

/-- `normHF1 a ^ 2 = innerHF1 a a`. -/
theorem normHF1_sq (a : ι → ℝ) : normHF1 a ^ 2 = innerHF1 a a :=
  Real.sq_sqrt (innerHF1_self_nonneg a)

/-- `normHF1` is nonnegative. -/
theorem normHF1_nonneg (a : ι → ℝ) : 0 ≤ normHF1 a :=
  Real.sqrt_nonneg _

/-- `normHF1` coincides with the counting `ℓ_2` norm. -/
theorem normHF1_eq_ellPNorm_two (a : ι → ℝ) : normHF1 a = ellPNorm 2 a := by
  rw [normHF1, innerHF1, ellPNorm_two]
  simp only [sq]

/-- Cauchy-Schwarz for `innerHF1`. -/
theorem innerHF1_le_mul_norm (a b : ι → ℝ) : innerHF1 a b ≤ normHF1 a * normHF1 b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) a b
  rw [normHF1, normHF1, ← Real.sqrt_mul (innerHF1_self_nonneg a)]
  calc innerHF1 a b ≤ √((innerHF1 a b) ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ √(innerHF1 a a * innerHF1 b b) := by
        refine Real.sqrt_le_sqrt ?_
        simpa only [innerHF1, sq] using h

end BasicSpaces

section FourierAndEvaluationSpaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Boolean Fourier transform `F : ℝ^{±1}^ι → ℝ^{2^ι}`. -/
noncomputable def fourierOp (f : (ι → Bool) → ℝ) : Finset ι → ℝ :=
  fourierCoeff f

/-- **Fact 2.4**: `F* F` is the identity operator on Boolean functions. -/
theorem invFourierOp_fourierOp (f : (ι → Bool) → ℝ) : invFourierOp (fourierOp f) = f :=
  funext fun x => sum_fourierCoeff_mul_chi f x

/-- The linear (degree-1) Fourier transform `F_1 : ℝ^{±1}^ι → ℝ^ι`, mapping `f` to
`(f̂({i}))_{i ∈ ι}`. -/
noncomputable def linearFourier (f : (ι → Bool) → ℝ) : ι → ℝ :=
  fun i => fourierCoeff f {i}

/-- Evaluation of `linearFourier f` at `i`. -/
theorem linearFourier_apply (f : (ι → Bool) → ℝ) (i : ι) :
    linearFourier f i = fourierCoeff f {i} := by rfl

/-- Inner product on the Boolean evaluation space `H_E = ℝ^{±1}^ι`: expectation inner product. -/
noncomputable def innerHE (f g : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x, f x * g x

/-- Hilbert norm on `H_E`: `‖f‖_H = ‖f‖_{L_2} = √(𝔼_x f(x)^2)`. -/
noncomputable def normHE (f : (ι → Bool) → ℝ) : ℝ :=
  √(innerHE f f)

/-- `innerHE` expressed as a uniform expectation. -/
theorem innerHE_eq_expect (f g : (ι → Bool) → ℝ) : innerHE f g = 𝔼 x, f x * g x := by rfl

/-- `innerHE` is symmetric. -/
theorem innerHE_comm (f g : (ι → Bool) → ℝ) : innerHE f g = innerHE g f := by
  simp only [innerHE, mul_comm]

/-- `innerHE` is subtractive in the right argument. -/
theorem innerHE_sub_right (f g h : (ι → Bool) → ℝ) :
    innerHE f (g - h) = innerHE f g - innerHE f h := by
  simp only [innerHE, Pi.sub_apply, mul_sub, Finset.expect_sub_distrib]

/-- `innerHE` scales in the right argument. -/
theorem innerHE_smul_right (t : ℝ) (f g : (ι → Bool) → ℝ) :
    innerHE f (t • g) = t * innerHE f g := by
  simp only [innerHE, Pi.smul_apply, smul_eq_mul]
  rw [show (fun x => f x * (t * g x)) = fun x => t * (f x * g x) from
    funext fun x => by ring, ← Finset.mul_expect]

/-- `innerHE f f` is nonnegative. -/
theorem innerHE_self_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ innerHE f f :=
  expect_nonneg fun _ _ => mul_self_nonneg _

/-- `normHE f ^ 2 = innerHE f f`. -/
theorem normHE_sq (f : (ι → Bool) → ℝ) : normHE f ^ 2 = innerHE f f :=
  Real.sq_sqrt (innerHE_self_nonneg f)

/-- `normHE` coincides with `Cslib.lpNorm 2`. -/
theorem normHE_eq_lpNorm_two (f : (ι → Bool) → ℝ) : normHE f = Cslib.lpNorm 2 f := by
  rw [normHE, innerHE, Cslib.lpNorm_two]
  simp only [sq]

/-- Level-1 Fourier weight `W_1(f) = ‖F_1 f‖_{ℓ_2}^2 = levelWeight 1 f`. -/
theorem levelWeight_one_eq_normHF1_sq (f : (ι → Bool) → ℝ) :
    levelWeight 1 f = normHF1 (linearFourier f) ^ 2 := by
  rw [levelWeight_one, normHF1_sq, innerHF1]
  simp only [linearFourier, sq]

/-- **Fact 2.5 (Parseval)**: `‖f‖_{L_2} = ‖f̂‖_{ℓ_2}`. -/
theorem parseval_normHE (f : (ι → Bool) → ℝ) :
    normHE f = ellPNorm 2 (fourierOp f) := by
  rw [normHE, innerHE, ellPNorm_two, fourierOp]
  congr 1
  simpa only [sq] using expect_sq_eq_sum_fourierCoeff_sq f

/-- **Fact 2.5 (consequence)**: `W_1(f) ≤ ‖f‖_{L_2}^2`. -/
theorem levelWeight_one_le_normHE_sq (f : (ι → Bool) → ℝ) :
    levelWeight 1 f ≤ normHE f ^ 2 := by
  rw [normHE_sq, innerHE]
  calc levelWeight 1 f
      ≤ ∑ k ∈ range (Fintype.card ι + 1), levelWeight k f := by
        by_cases hι : Fintype.card ι = 0
        · rw [levelWeight_eq_zero_of_card_lt (by omega)]
          exact sum_nonneg fun _ _ => levelWeight_nonneg _ _
        · have h1lt : 1 < Fintype.card ι + 1 := Nat.succ_lt_succ (Nat.pos_of_ne_zero hι)
          exact single_le_sum (f := fun k => levelWeight k f)
            (fun _ _ => levelWeight_nonneg _ _) (mem_range.2 h1lt)
    _ = 𝔼 x, f x ^ 2 := sum_levelWeight f
    _ = 𝔼 x, f x * f x := by simp only [sq]

/-- Adjunction of `F` and `F*`: `⟨f, F* c⟩_{H_E} = ⟨F f, c⟩_{ℓ_2}`. -/
theorem innerHE_invFourierOp (f : (ι → Bool) → ℝ) (c : Finset ι → ℝ) :
    innerHE f (invFourierOp c) = ∑ S, fourierOp f S * c S := by
  simp only [innerHE, invFourierOp, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [show (fun x => f x * (c S * chi ℝ S x)) = fun x => c S * (f x * chi ℝ S x) from
    funext fun x => by ring, ← mul_expect, mul_comm]
  rfl

/-- Adjunction of `F_1` and `F_1*`: `⟨f, F_1* a⟩_{H_E} = ⟨F_1 f, a⟩_{H_F^1}`. -/
theorem innerHE_linearFourierAdj (f : (ι → Bool) → ℝ) (a : ι → ℝ) :
    innerHE f (linearFourierAdj a) = innerHF1 (linearFourier f) a := by
  simp only [innerHE, linearFourierAdj, innerHF1, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show (fun x => f x * (a i * signVal (x i))) = fun x => a i * (f x * chi ℝ {i} x) from
    funext fun x => by rw [chi_singleton]; ring, ← mul_expect, mul_comm]
  rfl

/-- `F_1 (F_1* a) = a`: degree-1 Fourier coefficients of a linear function recover its weights. -/
theorem linearFourier_linearFourierAdj (a : ι → ℝ) :
    linearFourier (linearFourierAdj a) = a := by
  funext i
  simp only [linearFourier, fourierCoeff, linearFourierAdj, sum_mul, expect_sum_comm]
  have hterm (j : ι) : 𝔼 x : ι → Bool, a j * signVal (x j) * chi ℝ {i} x =
      if j = i then a j else 0 := by
    rw [show (fun x : ι → Bool => a j * signVal (x j) * chi ℝ {i} x) =
      fun x => a j * (chi ℝ {j} x * chi ℝ {i} x) from
        funext fun x => by rw [chi_singleton j]; ring,
      ← mul_expect, expect_chi_mul_chi]
    simp only [singleton_inj, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Remark 2.6**: `H_F^1` is isometric to the subspace of linear functions in `H_E`:
`‖a‖_{H_F^1} = ‖a‖_{ℓ_2} = ‖F_1* a‖_{L_2} = ‖F_1* a‖_{H_E}`. -/
theorem normHF1_eq_normHE_linear (a : ι → ℝ) :
    normHF1 a = normHE (linearFourierAdj a) := by
  rw [normHF1, normHE, innerHE_linearFourierAdj, linearFourier_linearFourierAdj]

/-- `W_1(f) ≤ 1` for every `[-1, 1]`-valued Boolean function `f`. -/
theorem levelWeight_one_le_one_of_abs_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    levelWeight 1 f ≤ 1 := by
  refine (levelWeight_one_le_normHE_sq f).trans ?_
  rw [normHE_sq, innerHE]
  refine (expect_le_expect fun x _ => ?_).trans_eq (expect_const univ_nonempty (1 : ℝ))
  have h1 : f x * f x = |f x| ^ 2 := by rw [sq_abs, sq]
  rw [h1]
  nlinarith [abs_nonneg (f x), hf x]

/-- For a `±1`-valued function, `‖f‖_{H_E} = 1`. -/
theorem normHE_eq_one_of_pmOne {f : (ι → Bool) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    normHE f = 1 := by
  rw [normHE, innerHE]
  have hsq : ∀ x, f x * f x = 1 := fun x => by rcases hf x with h | h <;> simp [h]
  simp [hsq]

end FourierAndEvaluationSpaces

section ConcatenatedHF1

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Inner product on the concatenated linear Fourier space `(H_F^1)^{⊕ V}`:
`⟨a, b⟩ = 𝔼_{v ∈ V} ⟨a_v, b_v⟩_{H_F^1}`. -/
noncomputable def innerConcatHF1 (a b : V → ι → ℝ) : ℝ :=
  𝔼 v, innerHF1 (a v) (b v)

/-- Hilbert norm on `(H_F^1)^{⊕ V}`. -/
noncomputable def normConcatHF1 (a : V → ι → ℝ) : ℝ :=
  √(innerConcatHF1 a a)

/-- Adjoint of the concatenated linear Fourier transform `F_1* : (H_F^1)^{⊕ V} → H_E^{⊕ V}`. -/
def concatF1Adj (a : V → ι → ℝ) : V → (ι → Bool) → ℝ :=
  fun v => linearFourierAdj (a v)

/-- `innerConcatHF1` expressed as a vertex-averaged `innerHF1`. -/
theorem innerConcatHF1_eq_expect (a b : V → ι → ℝ) :
    innerConcatHF1 a b = 𝔼 v, innerHF1 (a v) (b v) := by rfl

/-- `normConcatHF1 a` equals `√(innerConcatHF1 a a)`. -/
theorem normConcatHF1_eq_sqrt (a : V → ι → ℝ) : normConcatHF1 a = √(innerConcatHF1 a a) := by rfl

omit [Fintype V] in
/-- `concatF1Adj a v` equals `linearFourierAdj (a v)`. -/
theorem concatF1Adj_apply (a : V → ι → ℝ) (v : V) :
    concatF1Adj a v = linearFourierAdj (a v) := by rfl

/-- `innerConcatHF1` is symmetric. -/
theorem innerConcatHF1_comm (a b : V → ι → ℝ) :
    innerConcatHF1 a b = innerConcatHF1 b a := by
  simp only [innerConcatHF1, innerHF1_comm]

/-- `innerConcatHF1` is additive in the left argument. -/
theorem innerConcatHF1_add_left (a b c : V → ι → ℝ) :
    innerConcatHF1 (a + b) c = innerConcatHF1 a c + innerConcatHF1 b c := by
  simp only [innerConcatHF1, Pi.add_apply, innerHF1_add_left, Finset.expect_add_distrib]

/-- `innerConcatHF1` is subtractive in the left argument. -/
theorem innerConcatHF1_sub_left (a b c : V → ι → ℝ) :
    innerConcatHF1 (a - b) c = innerConcatHF1 a c - innerConcatHF1 b c := by
  simp only [innerConcatHF1, Pi.sub_apply, innerHF1_sub_left, Finset.expect_sub_distrib]

/-- `innerConcatHF1` is subtractive in the right argument. -/
theorem innerConcatHF1_sub_right (a b c : V → ι → ℝ) :
    innerConcatHF1 a (b - c) = innerConcatHF1 a b - innerConcatHF1 a c := by
  simp only [innerConcatHF1, Pi.sub_apply, innerHF1_sub_right, Finset.expect_sub_distrib]

/-- `innerConcatHF1` scales in the left argument. -/
theorem innerConcatHF1_smul_left (t : ℝ) (a b : V → ι → ℝ) :
    innerConcatHF1 (t • a) b = t * innerConcatHF1 a b := by
  simp only [innerConcatHF1, Pi.smul_apply, innerHF1_smul_left, ← Finset.mul_expect]

/-- `innerConcatHF1` scales in the right argument. -/
theorem innerConcatHF1_smul_right (t : ℝ) (a b : V → ι → ℝ) :
    innerConcatHF1 a (t • b) = t * innerConcatHF1 a b := by
  rw [innerConcatHF1_comm, innerConcatHF1_smul_left, innerConcatHF1_comm]

/-- On an empty vertex set, `innerConcatHF1` vanishes. -/
theorem innerConcatHF1_of_isEmpty [IsEmpty V] (a b : V → ι → ℝ) :
    innerConcatHF1 a b = 0 := by
  simp [innerConcatHF1]

/-- `innerConcatHF1 a a ≥ 0`. -/
theorem innerConcatHF1_self_nonneg (a : V → ι → ℝ) : 0 ≤ innerConcatHF1 a a :=
  expect_nonneg fun v _ => innerHF1_self_nonneg (a v)

/-- `normConcatHF1 a ^ 2 = innerConcatHF1 a a`. -/
theorem normConcatHF1_sq (a : V → ι → ℝ) : normConcatHF1 a ^ 2 = innerConcatHF1 a a :=
  Real.sq_sqrt (innerConcatHF1_self_nonneg a)

/-- `normConcatHF1` is nonnegative. -/
theorem normConcatHF1_nonneg (a : V → ι → ℝ) : 0 ≤ normConcatHF1 a :=
  Real.sqrt_nonneg _

/-- `‖a‖_{(H_F^1)^{⊕ V}} = ‖a‖_{ℓ_2} / √|V|`. -/
theorem normConcatHF1_eq_div_sqrt (a : V → ι → ℝ) :
    normConcatHF1 a =
      √(∑ v : V, ∑ i : ι, a v i ^ 2) / √(Fintype.card V : ℝ) := by
  rw [normConcatHF1, innerConcatHF1, Fintype.expect_eq_sum_div_card,
    Real.sqrt_div (sum_nonneg fun v _ => innerHF1_self_nonneg (a v))]
  congr 2
  refine sum_congr rfl fun v _ => ?_
  simp only [innerHF1, sq]

/-- Cauchy-Schwarz for `innerConcatHF1`. -/
theorem innerConcatHF1_le_mul_norm (a b : V → ι → ℝ) :
    innerConcatHF1 a b ≤ normConcatHF1 a * normConcatHF1 b := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [innerConcatHF1, normConcatHF1]
  · have hcs : (∑ v : V, ∑ i : ι, a v i * b v i) ^ 2 ≤
        (∑ v : V, ∑ i : ι, a v i ^ 2) * (∑ v : V, ∑ i : ι, b v i ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (V × ι))
        (fun p => a p.1 p.2) (fun p => b p.1 p.2)
      simpa only [Fintype.sum_prod_type] using h
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    rw [innerConcatHF1, Fintype.expect_eq_sum_div_card, normConcatHF1_eq_div_sqrt,
      normConcatHF1_eq_div_sqrt, div_mul_div_comm, Real.mul_self_sqrt hcard.le]
    refine div_le_div_of_nonneg_right ?_ hcard.le
    calc ∑ v : V, innerHF1 (a v) (b v)
        = ∑ v : V, ∑ i : ι, a v i * b v i := rfl
      _ ≤ √((∑ v : V, ∑ i : ι, a v i * b v i) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      _ ≤ √((∑ v : V, ∑ i : ι, a v i ^ 2) * (∑ v : V, ∑ i : ι, b v i ^ 2)) :=
          Real.sqrt_le_sqrt hcs
      _ = √(∑ v : V, ∑ i : ι, a v i ^ 2) * √(∑ v : V, ∑ i : ι, b v i ^ 2) :=
          Real.sqrt_mul (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) _

end ConcatenatedHF1

section ConcatenatedHE

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- Inner product on the concatenated evaluation space `H_E^{⊕ V}`:
`⟨f, g⟩ = 𝔼_{v ∈ V} ⟨f_v, g_v⟩_{H_E}`. -/
noncomputable def innerConcatHE (f g : V → (ι → Bool) → ℝ) : ℝ :=
  𝔼 v, innerHE (f v) (g v)

/-- Hilbert norm on `H_E^{⊕ V}`. -/
noncomputable def normConcatHE (f : V → (ι → Bool) → ℝ) : ℝ :=
  √(innerConcatHE f f)

/-- Concatenated linear Fourier transform `F_1 : H_E^{⊕ V} → (H_F^1)^{⊕ V}`. -/
noncomputable def concatF1 (f : V → (ι → Bool) → ℝ) : V → ι → ℝ :=
  fun v => linearFourier (f v)

/-- `innerConcatHE` expressed as a vertex-averaged `innerHE`. -/
theorem innerConcatHE_eq_expect (f g : V → (ι → Bool) → ℝ) :
    innerConcatHE f g = 𝔼 v, innerHE (f v) (g v) := by rfl

/-- `normConcatHE f` equals `√(innerConcatHE f f)`. -/
theorem normConcatHE_eq_sqrt (f : V → (ι → Bool) → ℝ) :
    normConcatHE f = √(innerConcatHE f f) := by rfl

omit [Fintype V] in
/-- `concatF1 f v` equals `linearFourier (f v)`. -/
theorem concatF1_apply (f : V → (ι → Bool) → ℝ) (v : V) :
    concatF1 f v = linearFourier (f v) := by rfl

/-- `innerConcatHE` is symmetric. -/
theorem innerConcatHE_comm (f g : V → (ι → Bool) → ℝ) :
    innerConcatHE f g = innerConcatHE g f := by
  simp only [innerConcatHE, innerHE_comm]

/-- `innerConcatHE` is subtractive in the right argument. -/
theorem innerConcatHE_sub_right (f g h : V → (ι → Bool) → ℝ) :
    innerConcatHE f (g - h) = innerConcatHE f g - innerConcatHE f h := by
  simp only [innerConcatHE, Pi.sub_apply, innerHE_sub_right, Finset.expect_sub_distrib]

/-- `innerConcatHE` scales in the right argument. -/
theorem innerConcatHE_smul_right (t : ℝ) (f g : V → (ι → Bool) → ℝ) :
    innerConcatHE f (t • g) = t * innerConcatHE f g := by
  simp only [innerConcatHE, Pi.smul_apply, innerHE_smul_right, ← Finset.mul_expect]

/-- For any `[-1, 1]`-valued `f`, `‖f‖_{H_E^{⊕ V}} ≤ 1`. -/
theorem normConcatHE_le_one_of_abs_le_one {f : V → (ι → Bool) → ℝ}
    (hf : ∀ v x, |f v x| ≤ 1) : normConcatHE f ≤ 1 := by
  rw [normConcatHE]
  have hle : innerConcatHE f f ≤ 1 := by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp [innerConcatHE]
    · refine (expect_le_expect fun v _ => ?_).trans_eq (expect_const univ_nonempty (1 : ℝ))
      rw [innerHE]
      refine (expect_le_expect fun x _ => ?_).trans_eq (expect_const univ_nonempty (1 : ℝ))
      have hsq : f v x * f v x = |f v x| ^ 2 := by rw [sq_abs, sq]
      rw [hsq]
      nlinarith [abs_nonneg (f v x), hf v x]
  exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one

/-- `innerConcatHE f f ≥ 0`. -/
theorem innerConcatHE_self_nonneg (f : V → (ι → Bool) → ℝ) : 0 ≤ innerConcatHE f f :=
  expect_nonneg fun v _ => innerHE_self_nonneg (f v)

/-- `normConcatHE f ^ 2 = innerConcatHE f f`. -/
theorem normConcatHE_sq (f : V → (ι → Bool) → ℝ) : normConcatHE f ^ 2 = innerConcatHE f f :=
  Real.sq_sqrt (innerConcatHE_self_nonneg f)

/-- Adjunction of `concatF1` and `concatF1Adj`:
`⟨f, F_1* a⟩_{H_E^{⊕ V}} = ⟨F_1 f, a⟩_{(H_F^1)^{⊕ V}}`. -/
theorem innerConcatHE_concatF1Adj (f : V → (ι → Bool) → ℝ) (a : V → ι → ℝ) :
    innerConcatHE f (concatF1Adj a) = innerConcatHF1 (concatF1 f) a := by
  simp only [innerConcatHE, innerConcatHF1, concatF1, concatF1Adj, innerHE_linearFourierAdj]

/-- `concatF1` contracts norms: `‖F_1 f‖_{(H_F^1)^{⊕ V}} ≤ ‖f‖_{H_E^{⊕ V}}`. -/
theorem normConcatHF1_concatF1_le (f : V → (ι → Bool) → ℝ) :
    normConcatHF1 (concatF1 f) ≤ normConcatHE f := by
  refine Real.sqrt_le_sqrt (expect_le_expect fun v _ => ?_)
  have h := levelWeight_one_le_normHE_sq (f v)
  rw [levelWeight_one_eq_normHF1_sq, normHF1_sq, normHE_sq] at h
  exact h

end ConcatenatedHE

end Papers.lipics_itcs_2022_22
