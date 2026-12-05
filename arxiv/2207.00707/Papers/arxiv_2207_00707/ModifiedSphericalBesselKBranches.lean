module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v1),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2207_00707.ModifiedSphericalBesselK

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pole, Asymptotic, and Odd-Order Branch Structure for Modified Spherical Bessel $k_n$

General-`n` pole behavior, large-`|x|` asymptotics, second-order ODE curvature, and odd-order
branch monotonicity and solution counts from Section 5 (, Bullets 1–3 & 5)
of `arXiv:2207.00707v1`:

1. **Numerator polynomials `R_n(x)` and poles at `0±` (Bullet 1, L1232)**:
   `x^(n+1) k_n(x) = R_n(x) e^{-x}` with `R_n(0) = (2n - 1)!! > 0`, giving `k_n(x) → +∞` as
   `x → 0⁺`, `k_n(x) → +∞` as `x → 0⁻` for odd `n`, and `k_n(x) → -∞` as `x → 0⁻` for even `n`.
2. **Large-`|x|` asymptotics and limits at `±∞` (Bullet 2, L1233–1235)**:
   `k_n(x) / (e^{-x} / x) → 1` as `x → ±∞`, with `k_n(x) → 0` as `x → +∞` and
   `k_n(x) → -∞` as `x → -∞`.
3. **Second derivative and critical-point curvature**: spherical Bessel ODE expression for
   `k_n''(x)` and `k_n''(x) = (1 + n(n + 1)/x^2) k_n(x)` at critical points `k_n'(x) = 0`.
4. **Odd-order branches and solution sets (Bullets 3 & 5, L1236, L1238–1239)**:
   strict monotonicity of `k_n` on `(-∞, 0)` (branch `0`) for odd `n`, yielding two solutions for
   `c₀ > 0` and one for `c₀ ≤ 0`.

## Main declarations

* `kNumPoly`, `kNumPoly_natDegree`, `kNumPoly_leadingCoeff`, `kNumPoly_monic`,
  `pow_mul_modifiedSphericalBesselK_eq`, `modifiedSphericalBesselK_eq_eval_div_pow`.
* `kPoleCoeff`, `kPoleCoeff_pos`, `tendsto_pow_mul_modifiedSphericalBesselK_nhdsNE_zero`,
  `tendsto_modifiedSphericalBesselK_nhdsGT_zero`,
  `tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_odd`,
  `tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_even`.
* `tendsto_modifiedSphericalBesselK_div_exp_neg_div_atTop`,
  `tendsto_modifiedSphericalBesselK_div_exp_neg_div_atBot`,
  `tendsto_modifiedSphericalBesselK_atTop`, `tendsto_modifiedSphericalBesselK_atBot`.
* `hasDerivAt_deriv_modifiedSphericalBesselK`, `deriv_deriv_modifiedSphericalBesselK`,
  `modifiedSphericalBesselK_succ_eq_of_deriv_eq_zero`,
  `modifiedSphericalBesselK_ne_zero_of_deriv_eq_zero`,
  `deriv_deriv_modifiedSphericalBesselK_eq_of_deriv_eq_zero`.
* `deriv_modifiedSphericalBesselK_pos_of_odd`,
  `modifiedSphericalBesselK_strictMonoOn_Iio_of_odd`,
  `solutionSet_modifiedSphericalBesselK_odd_of_pos`,
  `solutionSet_modifiedSphericalBesselK_odd_of_nonpos`.

## Source correspondence

* `GeneralizedLambertWAndDottie3.tex` (`arXiv:2207.00707v1`):
  - Section 5, Bullets 1–2 (L1231–1235): `kNumPoly`, `kPoleCoeff`, `tendsto_*`.
  - Section 5, Bullets 3 & 5 (L1236, L1238–1239):
    `modifiedSphericalBesselK_strictMonoOn_Iio_of_odd`,
    `solutionSet_modifiedSphericalBesselK_odd_*`.

## Formalization Notes

See `Papers/arxiv_2207_00707/Errata.lean` and `README.md`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2207_00707

/-! ### Numerator polynomials `R_n(x)`, pole coefficients, and asymptotics (Bullets 1–2) -/

/-- Numerator polynomial `R_n(x)` in `x^(n+1) k_n(x) = R_n(x) e^{-x}`: `R_0 = 1`, `R_1 = X + 1`,
and `R_{n+2} = X^2 R_n + (2n + 3) R_{n+1}`. -/
def kNumPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | n + 2 =>
      Polynomial.X ^ 2 * kNumPoly n + Polynomial.C (2 * (n : ℝ) + 3) * kNumPoly (n + 1)

/-- Base value `R_0 = 1`. -/
@[simp] theorem kNumPoly_zero : kNumPoly 0 = 1 := by unfold kNumPoly; rfl

/-- Base value `R_1 = X + 1`. -/
@[simp] theorem kNumPoly_one : kNumPoly 1 = Polynomial.X + 1 := by unfold kNumPoly; rfl

/-- Recurrence relation `R_{n+2} = X^2 R_n + C (2n + 3) * R_{n+1}`. -/
@[simp]
theorem kNumPoly_add_two (n : ℕ) :
    kNumPoly (n + 2) =
      Polynomial.X ^ 2 * kNumPoly n + Polynomial.C (2 * (n : ℝ) + 3) * kNumPoly (n + 1) := by
  rcases n with _ | _ | _ <;> rfl

/-- `kNumPoly n` has degree `n` and leading coefficient `1` (hence is monic) for every `n : ℕ`. -/
theorem kNumPoly_natDegree_and_leadingCoeff :
    ∀ n : ℕ, (kNumPoly n).natDegree = n ∧ (kNumPoly n).leadingCoeff = 1
  | 0 => by simp
  | 1 => ⟨by simp, Polynomial.monic_X_add_C (1 : ℝ)⟩
  | n + 2 => by
      obtain ⟨hd0, hl0⟩ := kNumPoly_natDegree_and_leadingCoeff n
      obtain ⟨hd1, _⟩ := kNumPoly_natDegree_and_leadingCoeff (n + 1)
      let p : Polynomial ℝ := Polynomial.X ^ 2 * kNumPoly n
      let q : Polynomial ℝ := Polynomial.C (2 * (n : ℝ) + 3) * kNumPoly (n + 1)
      have hp_monic : p.Monic :=
        (Polynomial.monic_X_pow 2 : (Polynomial.X ^ 2 : Polynomial ℝ).Monic).mul hl0
      have hk0_ne : kNumPoly n ≠ 0 := fun h ↦ by simp [h] at hl0
      have hp_deg : p.natDegree = n + 2 := by
        dsimp only [p]
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hk0_ne,
          Polynomial.natDegree_X_pow, hd0]; omega
      have hq_deg : q.natDegree < p.natDegree := by
        calc q.natDegree
            ≤ (Polynomial.C (2 * (n : ℝ) + 3)).natDegree + (kNumPoly (n + 1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + (n + 1) := by rw [Polynomial.natDegree_C, hd1]
          _ < p.natDegree := by omega
      rw [kNumPoly_add_two]
      refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hq_deg, hp_deg], ?_⟩
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt hq_deg,
        Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hq_deg, add_zero]
      exact hp_monic

/-- Degree of `kNumPoly n` equals `n`. -/
theorem kNumPoly_natDegree (n : ℕ) : (kNumPoly n).natDegree = n :=
  (kNumPoly_natDegree_and_leadingCoeff n).1

/-- Leading coefficient of `kNumPoly n` equals `1`. -/
theorem kNumPoly_leadingCoeff (n : ℕ) : (kNumPoly n).leadingCoeff = 1 :=
  (kNumPoly_natDegree_and_leadingCoeff n).2

/-- Every `kNumPoly n` is monic. -/
theorem kNumPoly_monic (n : ℕ) : (kNumPoly n).Monic := kNumPoly_leadingCoeff n

/-- Fundamental polynomial-exponential identity `x^(n+1) k_n(x) = R_n(x) e^{-x}` for `x ≠ 0`. -/
theorem pow_mul_modifiedSphericalBesselK_eq :
    ∀ (n : ℕ) {x : ℝ}, x ≠ 0 →
      x ^ (n + 1) * modifiedSphericalBesselK n x = (kNumPoly n).eval x * Real.exp (-x)
  | 0, x, hx => by
      rw [modifiedSphericalBesselK_zero_eq, kNumPoly_zero, Polynomial.eval_one, zero_add, pow_one]
      field_simp [hx]
  | 1, x, hx => by
      rw [modifiedSphericalBesselK_one_eq, kNumPoly_one, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      field_simp [hx]; ring
  | n + 2, x, hx => by
      rw [modifiedSphericalBesselK_add_two n hx, kNumPoly_add_two]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      have ih0 := pow_mul_modifiedSphericalBesselK_eq n hx
      have ih1 := pow_mul_modifiedSphericalBesselK_eq (n + 1) hx
      have hpow0 : x ^ (n + 2 + 1) = x ^ 2 * x ^ (n + 1) := by ring
      have hpow1 : x ^ (n + 2 + 1) * ((2 * (n : ℝ) + 3) / x * modifiedSphericalBesselK (n + 1) x) =
          (2 * (n : ℝ) + 3) * (x ^ (n + 1 + 1) * modifiedSphericalBesselK (n + 1) x) := by
        field_simp [hx]; ring
      rw [mul_add, hpow1, hpow0, mul_assoc (x ^ 2), ih0, ih1]; ring

/-- Rational-exponential representation `k_n(x) = (R_n(x) / x^(n+1)) e^{-x}` for `x ≠ 0`. -/
theorem modifiedSphericalBesselK_eq_eval_div_pow (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK n x = ((kNumPoly n).eval x / x ^ (n + 1)) * Real.exp (-x) := by
  have h := pow_mul_modifiedSphericalBesselK_eq n hx
  have hxpow : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
  field_simp [hxpow]; linarith

/-- The leading pole coefficient `R_n(0) = (2n - 1)!!` of `k_n(x)` at `x = 0`. -/
def kPoleCoeff (n : ℕ) : ℝ := (kNumPoly n).eval 0

/-- Definitional unfolding of `kPoleCoeff`. -/
theorem kPoleCoeff_def (n : ℕ) : kPoleCoeff n = (kNumPoly n).eval 0 := by unfold kPoleCoeff; rfl

/-- Base value `kPoleCoeff 0 = 1`. -/
@[simp] theorem kPoleCoeff_zero : kPoleCoeff 0 = 1 := by simp [kPoleCoeff]

/-- Base value `kPoleCoeff 1 = 1`. -/
@[simp] theorem kPoleCoeff_one : kPoleCoeff 1 = 1 := by simp [kPoleCoeff]

/-- Recurrence `kPoleCoeff (n + 2) = (2n + 3) * kPoleCoeff (n + 1)`. -/
@[simp]
theorem kPoleCoeff_add_two (n : ℕ) :
    kPoleCoeff (n + 2) = (2 * (n : ℝ) + 3) * kPoleCoeff (n + 1) := by simp [kPoleCoeff]

/-- Positivity `0 < kPoleCoeff n` for every `n : ℕ`. -/
theorem kPoleCoeff_pos : ∀ n : ℕ, 0 < kPoleCoeff n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by rw [kPoleCoeff_add_two]; exact mul_pos (by positivity) (kPoleCoeff_pos (n + 1))

/-- **Section 5, Bullet 1 (`L1232`)**: `x^(n+1) k_n(x) → kPoleCoeff n > 0` as `x → 0` (`x ≠ 0`). -/
theorem tendsto_pow_mul_modifiedSphericalBesselK_nhdsNE_zero (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (n + 1) * modifiedSphericalBesselK n x)
      (𝓝[≠] 0) (𝓝 (kPoleCoeff n)) := by
  have hcont : Continuous fun x : ℝ ↦ (kNumPoly n).eval x * Real.exp (-x) :=
    (kNumPoly n).continuous.mul (Real.continuous_exp.comp continuous_neg)
  have h0 : (kNumPoly n).eval 0 * Real.exp (-(0 : ℝ)) = kPoleCoeff n := by simp [kPoleCoeff]
  have ht : Tendsto (fun x : ℝ ↦ (kNumPoly n).eval x * Real.exp (-x))
      (𝓝[≠] 0) (𝓝 (kPoleCoeff n)) := by
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (pow_mul_modifiedSphericalBesselK_eq n hx).symm

private lemma tendsto_pow_succ_nhdsGT_of_pos (n : ℕ) {s : Set ℝ}
    (hs : ∀ x ∈ s, 0 < x ^ (n + 1)) :
    Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[s] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1)) 0 :=
      (continuous_pow (n + 1)).continuousAt
    rw [ContinuousAt, zero_pow (Nat.succ_ne_zero n)] at hcont
    exact hcont.mono_left (nhdsWithin_le_nhds (s := s))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hs x hx

/-- **Section 5, Bullet 1 (`L1232`, `x → 0⁺`)**: `k_n(x) → +∞` as `x → 0⁺` for every `n : ℕ`. -/
theorem tendsto_modifiedSphericalBesselK_nhdsGT_zero (n : ℕ) :
    Tendsto (modifiedSphericalBesselK n) (𝓝[>] 0) atTop := by
  have h1 := (tendsto_pow_mul_modifiedSphericalBesselK_nhdsNE_zero n).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := ({0} : Set ℝ)ᶜ) fun _ hx ↦ ne_of_gt hx)
  have h2 := (tendsto_pow_succ_nhdsGT_of_pos n
    (s := Ioi 0) fun _ hx ↦ pow_pos hx (n + 1)).inv_tendsto_nhdsGT_zero
  refine (h1.pos_mul_atTop (kPoleCoeff_pos n) h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpow : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx.ne'
  dsimp only [Pi.inv_apply]; field_simp [hxpow]

/-- **Section 5, Bullet 1 (`L1232`, `x → 0⁻`, odd `n`)**: `k_n(x) → +∞` as `x → 0⁻` for odd `n`. -/
theorem tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_odd {n : ℕ} (hn : Odd n) :
    Tendsto (modifiedSphericalBesselK n) (𝓝[<] 0) atTop := by
  have h1 := (tendsto_pow_mul_modifiedSphericalBesselK_nhdsNE_zero n).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Iio 0) (t := ({0} : Set ℝ)ᶜ) fun _ hx ↦ ne_of_lt hx)
  have h2 := (tendsto_pow_succ_nhdsGT_of_pos n (s := Iio 0)
    fun _ hx ↦ (hn.add_odd odd_one).pow_pos hx.ne).inv_tendsto_nhdsGT_zero
  refine (h1.pos_mul_atTop (kPoleCoeff_pos n) h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpow : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx.ne
  dsimp only [Pi.inv_apply]; field_simp [hxpow]

/-- **Section 5, Bullet 1 (`L1232`, `x → 0⁻`, even `n`)**:
`k_n(x) → -∞` as `x → 0⁻` for even `n`. -/
theorem tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_even {n : ℕ} (hn : Even n) :
    Tendsto (modifiedSphericalBesselK n) (𝓝[<] 0) atBot := by
  have h1 := (tendsto_pow_mul_modifiedSphericalBesselK_nhdsNE_zero n).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Iio 0) (t := ({0} : Set ℝ)ᶜ) fun _ hx ↦ ne_of_lt hx)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[<] 0) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with x hx
                   exact (hn.add_odd odd_one).pow_neg hx⟩
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1)) 0 := (continuous_pow (n + 1)).continuousAt
    rw [ContinuousAt, zero_pow (Nat.succ_ne_zero n)] at hcont
    exact hcont.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  refine (h1.pos_mul_atBot (kPoleCoeff_pos n) hpow.inv_tendsto_nhdsLT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpow : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx.ne
  dsimp only [Pi.inv_apply]; field_simp [hxpow]

private lemma tendsto_kNumPoly_eval_div_pow (n : ℕ) {l : Filter ℝ}
    (hl_inv : Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0))
    (hl_ne : ∀ᶠ x : ℝ in l, x ≠ 0) :
    Tendsto (fun x : ℝ ↦ (kNumPoly n).eval x / x ^ n) l (𝓝 1) := by
  have hdeg : (kNumPoly n).natDegree = n := kNumPoly_natDegree n
  have hsum_tendsto : ∀ S : Finset ℕ, Tendsto (fun x : ℝ ↦
      ∑ i ∈ S, (kNumPoly n).coeff i * (x⁻¹) ^ (n - i)) l
      (𝓝 (∑ i ∈ S, (kNumPoly n).coeff i * (0 : ℝ) ^ (n - i))) := by
    intro S; induction S using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (tendsto_const_nhds.mul (hl_inv.pow (n - i))).add ih
  have h0 : (∑ i ∈ Finset.range (n + 1), (kNumPoly n).coeff i * (0 : ℝ) ^ (n - i)) = 1 := by
    rw [Finset.sum_eq_single n]
    · simpa [Polynomial.leadingCoeff, hdeg] using kNumPoly_leadingCoeff n
    · intro i hi hne
      have hlt : i < n := by have := Finset.mem_range.mp hi; omega
      simp [zero_pow (by omega : n - i ≠ 0)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
  refine (h0 ▸ hsum_tendsto (Finset.range (n + 1))).congr' ?_
  filter_upwards [hl_ne] with x hx
  rw [Polynomial.eval_eq_sum_range, hdeg, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : x ^ n = x ^ i * x ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero i hx), inv_pow]

private lemma modifiedSphericalBesselK_div_exp_neg_div_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK n x / (Real.exp (-x) / x) = (kNumPoly n).eval x / x ^ n := by
  rw [modifiedSphericalBesselK_eq_eval_div_pow n hx]
  have hxpow : x ^ n ≠ 0 := pow_ne_zero n hx
  have hexp : Real.exp (-x) ≠ 0 := Real.exp_ne_zero (-x)
  field_simp [hx, hxpow, hexp]; ring

/-- **Section 5, Bullet 2 (`L1233`, `x → +∞`)**: exact asymptotic equivalence
`k_n(x) ~ e^{-x} / x` as `x → +∞`, expressed as `k_n(x) / (e^{-x} / x) → 1`. -/
theorem tendsto_modifiedSphericalBesselK_div_exp_neg_div_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ modifiedSphericalBesselK n x / (Real.exp (-x) / x))
      atTop (𝓝 1) := by
  refine (tendsto_kNumPoly_eval_div_pow n tendsto_inv_atTop_zero
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (modifiedSphericalBesselK_div_exp_neg_div_eq n hx.ne').symm

/-- **Section 5, Bullet 2 (`L1233`, `x → -∞`)**: exact asymptotic equivalence
`k_n(x) ~ e^{-x} / x` as `x → -∞`, expressed as `k_n(x) / (e^{-x} / x) → 1`. -/
theorem tendsto_modifiedSphericalBesselK_div_exp_neg_div_atBot (n : ℕ) :
    Tendsto (fun x : ℝ ↦ modifiedSphericalBesselK n x / (Real.exp (-x) / x))
      atBot (𝓝 1) := by
  refine (tendsto_kNumPoly_eval_div_pow n tendsto_inv_atBot_zero
    ((eventually_lt_atBot (0 : ℝ)).mono fun _ hx ↦ hx.ne)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact (modifiedSphericalBesselK_div_exp_neg_div_eq n hx.ne).symm

/-- **Section 5, Bullet 2 (`L1233–1234`)**: `k_n(x) → 0` as `x → +∞` for every `n : ℕ`. -/
theorem tendsto_modifiedSphericalBesselK_atTop (n : ℕ) :
    Tendsto (modifiedSphericalBesselK n) atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-x) / x) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop tendsto_id
  have hprod := (tendsto_modifiedSphericalBesselK_div_exp_neg_div_atTop n).mul hexp_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (div_ne_zero (Real.exp_ne_zero (-x)) hx.ne')

/-- **Section 5, Bullet 2 (`L1233–1235`)**: `k_n(x) → -∞` as `x → -∞` for every `n : ℕ`. -/
theorem tendsto_modifiedSphericalBesselK_atBot (n : ℕ) :
    Tendsto (modifiedSphericalBesselK n) atBot atBot := by
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-x) / x) atBot atBot := by
    have ht := (Real.tendsto_exp_div_pow_atTop 1).comp tendsto_neg_atBot_atTop
    refine (tendsto_neg_atTop_atBot.comp ht).congr fun x ↦ ?_
    dsimp only [Function.comp_apply]; rw [pow_one, div_neg, neg_neg]
  refine ((tendsto_modifiedSphericalBesselK_div_exp_neg_div_atBot n).pos_mul_atBot
    zero_lt_one hexp_lim).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (div_ne_zero (Real.exp_ne_zero (-x)) hx.ne)

/-! ### Second derivative, spherical Bessel ODE, and critical-point curvature -/

/-- Second derivative of `modifiedSphericalBesselK n` at `x ≠ 0` (spherical Bessel ODE). -/
theorem hasDerivAt_deriv_modifiedSphericalBesselK (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (modifiedSphericalBesselK n))
      ((1 + (n : ℝ) * ((n : ℝ) - 1) / x ^ 2) * modifiedSphericalBesselK n x +
        2 / x * modifiedSphericalBesselK (n + 1) x) x := by
  have hcoef : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / t) (-(n : ℝ) / x ^ 2) x :=
    (((hasDerivAt_inv hx).const_mul (n : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (div_eq_mul_inv (n : ℝ) t).symm)).congr_deriv (by ring)
  have hsub := (hcoef.mul (hasDerivAt_modifiedSphericalBesselK n hx)).sub
    (hasDerivAt_modifiedSphericalBesselK (n + 1) hx)
  have hev : deriv (modifiedSphericalBesselK n) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ (n : ℝ) / t) * modifiedSphericalBesselK n -
        modifiedSphericalBesselK (n + 1) := by
    filter_upwards [eventually_ne_nhds hx] with t ht; exact deriv_modifiedSphericalBesselK n ht
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [modifiedSphericalBesselK_add_two n hx]; push_cast; field_simp [hx]; ring

/-- Value of the second derivative `k_n''(x)` for `x ≠ 0`. -/
theorem deriv_deriv_modifiedSphericalBesselK (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (modifiedSphericalBesselK n)) x =
      (1 + (n : ℝ) * ((n : ℝ) - 1) / x ^ 2) * modifiedSphericalBesselK n x +
        2 / x * modifiedSphericalBesselK (n + 1) x :=
  (hasDerivAt_deriv_modifiedSphericalBesselK n hx).deriv

/-- At any critical point `x ≠ 0` of `k_n`, `k_{n+1}(x) = (n / x) k_n(x)`. -/
theorem modifiedSphericalBesselK_succ_eq_of_deriv_eq_zero {n : ℕ} {x : ℝ} (hx : x ≠ 0)
    (hderiv : deriv (modifiedSphericalBesselK n) x = 0) :
    modifiedSphericalBesselK (n + 1) x = (n : ℝ) / x * modifiedSphericalBesselK n x := by
  rw [deriv_modifiedSphericalBesselK n hx] at hderiv; linarith

private lemma modifiedSphericalBesselK_ne_zero_of_succ_eq_mul :
    ∀ {n : ℕ} {x : ℝ}, x ≠ 0 → ∀ c : ℝ,
      modifiedSphericalBesselK (n + 1) x = c * modifiedSphericalBesselK n x →
      modifiedSphericalBesselK n x ≠ 0
  | 0, x, hx, _, _ => by
      rw [modifiedSphericalBesselK_zero_eq]
      exact mul_ne_zero (one_div_ne_zero hx) (Real.exp_ne_zero _)
  | n + 1, x, hx, c, hsucc => by
      intro h1
      have h2 : modifiedSphericalBesselK (n + 2) x = 0 := by rw [hsucc, h1, mul_zero]
      have h0 : modifiedSphericalBesselK n x = 0 := by
        have hrec := modifiedSphericalBesselK_add_two n hx
        rw [h2, h1, mul_zero, add_zero] at hrec; exact hrec.symm
      exact modifiedSphericalBesselK_ne_zero_of_succ_eq_mul hx 0 (by rw [h1, h0, mul_zero]) h0

/-- At any critical point `x ≠ 0` of `k_n`, `k_n(x) ≠ 0`. -/
theorem modifiedSphericalBesselK_ne_zero_of_deriv_eq_zero {n : ℕ} {x : ℝ} (hx : x ≠ 0)
    (hderiv : deriv (modifiedSphericalBesselK n) x = 0) :
    modifiedSphericalBesselK n x ≠ 0 :=
  modifiedSphericalBesselK_ne_zero_of_succ_eq_mul hx ((n : ℝ) / x)
    (modifiedSphericalBesselK_succ_eq_of_deriv_eq_zero hx hderiv)

/-- **ODE curvature identity at critical points**: if `x ≠ 0` and `k_n'(x) = 0`, then
`k_n''(x) = (1 + n(n + 1) / x^2) k_n(x)` (strictly the same sign as `k_n(x)`). -/
theorem deriv_deriv_modifiedSphericalBesselK_eq_of_deriv_eq_zero {n : ℕ} {x : ℝ} (hx : x ≠ 0)
    (hderiv : deriv (modifiedSphericalBesselK n) x = 0) :
    deriv (deriv (modifiedSphericalBesselK n)) x =
      (1 + (n : ℝ) * ((n : ℝ) + 1) / x ^ 2) * modifiedSphericalBesselK n x := by
  rw [deriv_deriv_modifiedSphericalBesselK n hx,
    modifiedSphericalBesselK_succ_eq_of_deriv_eq_zero hx hderiv]
  field_simp [hx]; ring

/-! ### Negative-domain calculus helpers and odd-`n` branch structure (Bullets 3 & 5) -/

/-- Differentiability of `modifiedSphericalBesselK n` at any negative `t < 0`. -/
theorem hasDerivAt_k_neg (n : ℕ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (modifiedSphericalBesselK n) (deriv (modifiedSphericalBesselK n) t) t := by
  rw [deriv_modifiedSphericalBesselK n ht.ne]; exact hasDerivAt_modifiedSphericalBesselK n ht.ne

/-- Continuity of `modifiedSphericalBesselK n` on any subset of `(-∞, 0)`. -/
theorem continuousOn_k_of_neg (n : ℕ) {s : Set ℝ} (hs : ∀ t ∈ s, t < 0) :
    ContinuousOn (modifiedSphericalBesselK n) s := fun t ht ↦
  (hasDerivAt_k_neg n (hs t ht)).continuousAt.continuousWithinAt

private lemma exists_gt_both_of_deriv2_pos {f : ℝ → ℝ} {x₀ d : ℝ} (hx₀ : x₀ < 0)
    (hf : ∀ t < 0, HasDerivAt f (deriv f t) t) (hd0 : deriv f x₀ = 0)
    (hd2 : HasDerivAt (deriv f) d x₀) (hpos : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    (∃ x₁ ∈ Ioo (x₀ - ε) x₀, f x₀ < f x₁) ∧ (∃ y ∈ Ioo x₀ (min 0 (x₀ + ε)), f x₀ < f y) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd2.tendsto_slope_zero
    (d / 2) (half_pos hpos)
  set r : ℝ := min (min δ ε) (-x₀ / 2)
  have hr_pos : 0 < r := lt_min (lt_min hδ_pos hε) (by linarith)
  have hr_δ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_ε : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hr_x₀ : r < -x₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x₀ - r / 2 < x₀)
      (fun t ht ↦ (hf t (by linarith [ht.2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (by linarith [ht.2]))
    have hsp := hδ (sub_ne_zero.mpr hc.2.ne) (by
      rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr hc.2)]
      linarith [hc.1])
    rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hd0, sub_zero, abs_lt] at hsp
    have hinv : (c - x₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hc.2)
    have hdc : deriv f c < 0 := by
      by_contra hge
      push Not at hge
      linarith [hsp.1, mul_nonpos_of_nonpos_of_nonneg hinv.le hge]
    rw [hsl, div_lt_iff₀ (by linarith)] at hdc
    exact ⟨x₀ - r / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x₀ < x₀ + r / 2)
      (fun t ht ↦ (hf t (by linarith [ht.2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (by linarith [ht.2]))
    have hsp := hδ (sub_ne_zero.mpr hc.1.ne') (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [hc.2])
    rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hd0, sub_zero, abs_lt] at hsp
    have hinv : 0 < (c - x₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hc.1)
    have hdc : 0 < deriv f c := by
      by_contra hle
      push Not at hle
      linarith [hsp.1, mul_nonpos_of_nonneg_of_nonpos hinv.le hle]
    rw [hsl, lt_div_iff₀ (by linarith)] at hdc
    exact ⟨x₀ + r / 2, ⟨by linarith, lt_min (by linarith) (by linarith)⟩, by linarith⟩

private lemma exists_lt_both_of_deriv2_neg {f : ℝ → ℝ} {x₀ d : ℝ} (hx₀ : x₀ < 0)
    (hf : ∀ t < 0, HasDerivAt f (deriv f t) t) (hd0 : deriv f x₀ = 0)
    (hd2 : HasDerivAt (deriv f) d x₀) (hneg : d < 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ x₁ ∈ Ioo (x₀ - ε) x₀, f x₁ < f x₀) ∧ (∃ y ∈ Ioo x₀ (min 0 (x₀ + ε)), f y < f x₀) := by
  have hnd : deriv (fun t ↦ -f t) = fun t ↦ -deriv f t := funext fun _ ↦ deriv.neg
  obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := exists_gt_both_of_deriv2_pos hx₀
    (fun t ht ↦ by rw [hnd]; exact (hf t ht).neg) (by simp [hnd, hd0])
    (by rw [hnd]; exact hd2.neg) (neg_pos.mpr hneg) hε
  exact ⟨⟨x₁, hx₁, by linarith⟩, ⟨x₂, hx₂, by linarith⟩⟩

/-- Near a critical point `x₀ < 0` of `k_n` with `k_n''(x₀) < 0`, `k_n` takes values strictly
below `k_n(x₀)` on both sides of `x₀`. -/
theorem modifiedSphericalBesselK_exists_lt_both_of_deriv2_neg {n : ℕ} {x₀ : ℝ}
    (hx₀ : x₀ < 0) (hd0 : deriv (modifiedSphericalBesselK n) x₀ = 0)
    (hneg : deriv (deriv (modifiedSphericalBesselK n)) x₀ < 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ x₁ ∈ Ioo (x₀ - ε) x₀,
      modifiedSphericalBesselK n x₁ < modifiedSphericalBesselK n x₀) ∧
    (∃ y ∈ Ioo x₀ (min 0 (x₀ + ε)),
      modifiedSphericalBesselK n y < modifiedSphericalBesselK n x₀) := by
  have hd2 : HasDerivAt (deriv (modifiedSphericalBesselK n))
      (deriv (deriv (modifiedSphericalBesselK n)) x₀) x₀ := by
    rw [deriv_deriv_modifiedSphericalBesselK n hx₀.ne]
    exact hasDerivAt_deriv_modifiedSphericalBesselK n hx₀.ne
  exact exists_lt_both_of_deriv2_neg hx₀ (fun _ ht ↦ hasDerivAt_k_neg n ht) hd0 hd2 hneg hε

private lemma deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {m d : ℝ} (hm : m < 0)
    (hf : ∀ t < 0, HasDerivAt f (deriv f t) t) (hmax : IsLocalMax f m)
    (hd2 : HasDerivAt (deriv f) d m) : d ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hm0 := hmax.deriv_eq_zero
  have hmax' : ∀ᶠ y in 𝓝 m, f y ≤ f m := hmax
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hmax'
  obtain ⟨_, y, hy, hlt⟩ := exists_gt_both_of_deriv2_pos hm hf hm0 hd2 hpos hε_pos
  have hy_lt : y < m + ε := lt_of_lt_of_le hy.2 (min_le_right _ _)
  linarith [hε (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith)]

private lemma deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {m d : ℝ} (hm : m < 0)
    (hf : ∀ t < 0, HasDerivAt f (deriv f t) t) (hmin : IsLocalMin f m)
    (hd2 : HasDerivAt (deriv f) d m) : 0 ≤ d := by
  have hnd : deriv (fun t ↦ -f t) = fun t ↦ -deriv f t := funext fun _ ↦ deriv.neg
  linarith [deriv2_nonpos_of_isLocalMax hm
    (fun t ht ↦ by rw [hnd]; exact (hf t ht).neg) hmin.neg (by rw [hnd]; exact hd2.neg)]

/-- At any negative local minimum `m < 0` of `k_n`, the second derivative satisfies
`0 ≤ k_n''(m)`. -/
theorem modifiedSphericalBesselK_deriv2_nonneg_of_isLocalMin {n : ℕ} {m : ℝ}
    (hm : m < 0) (hmin : IsLocalMin (modifiedSphericalBesselK n) m) :
    0 ≤ deriv (deriv (modifiedSphericalBesselK n)) m := by
  have hd2 : HasDerivAt (deriv (modifiedSphericalBesselK n))
      (deriv (deriv (modifiedSphericalBesselK n)) m) m := by
    rw [deriv_deriv_modifiedSphericalBesselK n hm.ne]
    exact hasDerivAt_deriv_modifiedSphericalBesselK n hm.ne
  exact deriv2_nonneg_of_isLocalMin hm (fun _ ht ↦ hasDerivAt_k_neg n ht) hmin hd2

/-- If `k_n` exceeds both endpoint values on `[a, b] ⊂ (-∞, 0)` at an interior point `x`, then
`k_n` attains a local maximum at some `m ∈ (a, b)`. -/
theorem exists_interior_isMaxOn_Icc {n : ℕ} {a x b : ℝ} (hax : a < x) (hxb : x < b)
    (hb : b < 0) (ha_lt : modifiedSphericalBesselK n a < modifiedSphericalBesselK n x)
    (hb_lt : modifiedSphericalBesselK n b < modifiedSphericalBesselK n x) :
    ∃ m ∈ Ioo a b, IsLocalMax (modifiedSphericalBesselK n) m ∧
      modifiedSphericalBesselK n x ≤ modifiedSphericalBesselK n m := by
  obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x, ⟨hax.le, hxb.le⟩⟩
    (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 hb)
  have hm_ge : modifiedSphericalBesselK n x ≤ modifiedSphericalBesselK n m :=
    hm_max ⟨hax.le, hxb.le⟩
  have hm_Ioo : m ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hm_mem.1 fun h ↦ by rw [← h] at hm_ge; linarith,
     lt_of_le_of_ne hm_mem.2 fun h ↦ by rw [h] at hm_ge; linarith⟩
  exact ⟨m, hm_Ioo, hm_max.isLocalMax (Icc_mem_nhds hm_Ioo.1 hm_Ioo.2), hm_ge⟩

private lemma exists_interior_isMinOn_Icc {n : ℕ} {a x b : ℝ} (hax : a < x) (hxb : x < b)
    (hb : b < 0) (ha_gt : modifiedSphericalBesselK n x < modifiedSphericalBesselK n a)
    (hb_gt : modifiedSphericalBesselK n x < modifiedSphericalBesselK n b) :
    ∃ m ∈ Ioo a b, IsLocalMin (modifiedSphericalBesselK n) m ∧
      modifiedSphericalBesselK n m ≤ modifiedSphericalBesselK n x := by
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨x, ⟨hax.le, hxb.le⟩⟩
    (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 hb)
  have hm_le : modifiedSphericalBesselK n m ≤ modifiedSphericalBesselK n x :=
    hm_min ⟨hax.le, hxb.le⟩
  have hm_Ioo : m ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hm_mem.1 fun h ↦ by rw [← h] at hm_le; linarith,
     lt_of_le_of_ne hm_mem.2 fun h ↦ by rw [h] at hm_le; linarith⟩
  exact ⟨m, hm_Ioo, hm_min.isLocalMin (Icc_mem_nhds hm_Ioo.1 hm_Ioo.2), hm_le⟩

/-- If `k_n'` has no zeros on `(a, b) ⊆ (-∞, 0]`, then `0 < k_n'` has constant truth value across
`(a, b)`. -/
theorem deriv_modifiedSphericalBesselK_same_sign_on_Ioo {n : ℕ} {a b c x : ℝ} (hb : b ≤ 0)
    (hne : ∀ t ∈ Ioo a b, deriv (modifiedSphericalBesselK n) t ≠ 0)
    (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    0 < deriv (modifiedSphericalBesselK n) c ↔ 0 < deriv (modifiedSphericalBesselK n) x := by
  have hd_cont : ContinuousOn (deriv (modifiedSphericalBesselK n)) (Ioo a b) := fun t ht ↦
    (hasDerivAt_deriv_modifiedSphericalBesselK n
      (lt_of_lt_of_le ht.2 hb).ne).continuousAt.continuousWithinAt
  have hno_opp : ∀ u v : ℝ, u ∈ Ioo a b → v ∈ Ioo a b →
      deriv (modifiedSphericalBesselK n) u ≤ 0 → 0 ≤ deriv (modifiedSphericalBesselK n) v →
        False := by
    intro u v hu hv hle hge
    rcases le_total u v with huv | hvu
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc huv
        (hd_cont.mono fun _ ht ↦ ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩) ⟨hle, hge⟩
      exact hne z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩ hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hvu
        (hd_cont.mono fun _ ht ↦ ⟨lt_of_lt_of_le hv.1 ht.1, lt_of_le_of_lt ht.2 hu.2⟩) ⟨hle, hge⟩
      exact hne z ⟨lt_of_lt_of_le hv.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩ hz0
  refine ⟨fun hdc ↦ ?_, fun hdx ↦ ?_⟩
  · by_contra hle; push Not at hle; exact hno_opp x c hx hc hle hdc.le
  · by_contra hle; push Not at hle; exact hno_opp c x hc hx hle hdx.le

/-- If `k_n'` has no zeros on `(a, b) ⊆ (-∞, 0]` and `k_n(u) < k_n(v)` for some `a < u < v < b`,
then `0 < k_n'(x)` for all `x ∈ (a, b)`. -/
theorem deriv_k_pos_on_Ioo_of_lt {n : ℕ} {a b u v x : ℝ} (hb : b ≤ 0)
    (hne : ∀ t ∈ Ioo a b, deriv (modifiedSphericalBesselK n) t ≠ 0)
    (hu : a < u) (huv : u < v) (hv : v < b) (hx : x ∈ Ioo a b)
    (hlt : modifiedSphericalBesselK n u < modifiedSphericalBesselK n v) :
    0 < deriv (modifiedSphericalBesselK n) x := by
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (modifiedSphericalBesselK n)
    (deriv (modifiedSphericalBesselK n)) huv
    (continuousOn_k_of_neg n fun _ ht ↦ (ht.2.trans_lt hv).trans_le hb)
    (fun _ ht ↦ hasDerivAt_k_neg n ((ht.2.trans hv).trans_le hb))
  have hdc : 0 < deriv (modifiedSphericalBesselK n) c := by
    rw [hsl]; exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr huv)
  exact (deriv_modifiedSphericalBesselK_same_sign_on_Ioo hb hne
    ⟨lt_trans hu hc.1, lt_trans hc.2 hv⟩ hx).mp hdc

private lemma modifiedSphericalBesselK_deriv_ne_zero_of_odd {n : ℕ} (hn : Odd n) {x₀ : ℝ}
    (hx₀ : x₀ < 0) : deriv (modifiedSphericalBesselK n) x₀ ≠ 0 := by
  intro hderiv
  have hne := modifiedSphericalBesselK_ne_zero_of_deriv_eq_zero hx₀.ne hderiv
  have hcurv := deriv_deriv_modifiedSphericalBesselK_eq_of_deriv_eq_zero hx₀.ne hderiv
  have hfactor : 0 < 1 + (n : ℝ) * ((n : ℝ) + 1) / x₀ ^ 2 := by positivity
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨_, x₂, hx₂, hlt⟩ := modifiedSphericalBesselK_exists_lt_both_of_deriv2_neg hx₀ hderiv
      (by rw [hcurv]; exact mul_neg_of_pos_of_neg hfactor hneg) zero_lt_one
    have hx₂_lt0 : x₂ < 0 := lt_of_lt_of_le hx₂.2 (min_le_left _ _)
    obtain ⟨b, hb_gt, hb_mem⟩ := ((tendsto_atTop.mp
      (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_odd hn)
      (modifiedSphericalBesselK n x₀ + 1)).and (Ioo_mem_nhdsLT hx₂_lt0)).exists
    obtain ⟨m, hm_Ioo, hloc_min, hm_le⟩ := exists_interior_isMinOn_Icc hx₂.1 hb_mem.1 hb_mem.2
      (by linarith) (by linarith)
    have hm_lt0 : m < 0 := lt_trans hm_Ioo.2 hb_mem.2
    have hd2 := modifiedSphericalBesselK_deriv2_nonneg_of_isLocalMin hm_lt0 hloc_min
    rw [deriv_deriv_modifiedSphericalBesselK_eq_of_deriv_eq_zero hm_lt0.ne
      hloc_min.deriv_eq_zero] at hd2
    linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 + (n : ℝ) * ((n : ℝ) + 1) / m ^ 2)
      (by linarith : modifiedSphericalBesselK n m < 0)]
  · obtain ⟨⟨x₁, hx₁, hlt⟩, _⟩ := exists_gt_both_of_deriv2_pos hx₀
      (fun _ ht ↦ hasDerivAt_k_neg n ht) hderiv (hasDerivAt_deriv_modifiedSphericalBesselK n hx₀.ne)
      (by rw [← deriv_deriv_modifiedSphericalBesselK n hx₀.ne, hcurv]; exact mul_pos hfactor hpos)
      zero_lt_one
    obtain ⟨a, ha_le, ha_lt⟩ := ((tendsto_atBot.mp (tendsto_modifiedSphericalBesselK_atBot n)
      (modifiedSphericalBesselK n x₀ - 1)).and (eventually_lt_atBot x₁)).exists
    obtain ⟨m, hm_Ioo, hloc_max, hm_ge⟩ := exists_interior_isMaxOn_Icc ha_lt hx₁.2 hx₀
      (by linarith) (by linarith)
    have hm_lt0 : m < 0 := lt_trans hm_Ioo.2 hx₀
    have hd2 := deriv2_nonpos_of_isLocalMax hm_lt0 (fun _ ht ↦ hasDerivAt_k_neg n ht) hloc_max
      (hasDerivAt_deriv_modifiedSphericalBesselK n hm_lt0.ne)
    rw [← deriv_deriv_modifiedSphericalBesselK n hm_lt0.ne,
      deriv_deriv_modifiedSphericalBesselK_eq_of_deriv_eq_zero hm_lt0.ne
        hloc_max.deriv_eq_zero] at hd2
    linarith [mul_pos (by positivity : 0 < 1 + (n : ℝ) * ((n : ℝ) + 1) / m ^ 2)
      (by linarith : 0 < modifiedSphericalBesselK n m)]

/-- For odd `n`, `deriv (modifiedSphericalBesselK n) x > 0` for all `x < 0`. -/
theorem deriv_modifiedSphericalBesselK_pos_of_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : x < 0) :
    0 < deriv (modifiedSphericalBesselK n) x := by
  obtain ⟨a, ha_le, ha_neg⟩ :=
    ((tendsto_atBot.mp (tendsto_modifiedSphericalBesselK_atBot n) (-1)).and
    (eventually_lt_atBot (0 : ℝ))).exists
  obtain ⟨b, hb_ge, hb_mem⟩ := ((tendsto_atTop.mp
    (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_odd hn) 1).and
    (Ioo_mem_nhdsLT (b := (0 : ℝ)) ha_neg)).exists
  exact deriv_k_pos_on_Ioo_of_lt (a := min x a - 1) (b := 0) le_rfl
    (fun _ ht ↦ modifiedSphericalBesselK_deriv_ne_zero_of_odd hn ht.2)
    (by linarith [min_le_right x a]) hb_mem.1 hb_mem.2
    ⟨by linarith [min_le_left x a], hx⟩ (by linarith)

/-- **Section 5, Bullet 3 (`L1236`)**: for every odd `n`, `modifiedSphericalBesselK n` is strictly
increasing on `(-∞, 0)` (branch `b = 0`), so `k_n` has only branches `0` and `1`. -/
theorem modifiedSphericalBesselK_strictMonoOn_Iio_of_odd {n : ℕ} (hn : Odd n) :
    StrictMonoOn (modifiedSphericalBesselK n) (Iio 0) :=
  strictMonoOn_of_deriv_pos (convex_Iio 0) (continuousOn_k_of_neg n fun _ hx ↦ hx)
    fun _ hx ↦ by rw [interior_Iio] at hx; exact deriv_modifiedSphericalBesselK_pos_of_odd hn hx

/-- Image of `(0, ∞)` under `modifiedSphericalBesselK n` equals `(0, ∞)` for every `n : ℕ`. -/
theorem modifiedSphericalBesselK_image_Ioi (n : ℕ) :
    modifiedSphericalBesselK n '' Ioi 0 = Ioi 0 := by
  ext c₀; simp only [mem_image, mem_Ioi]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact modifiedSphericalBesselK_pos_of_pos n hx, fun hc₀ ↦ ?_⟩
  obtain ⟨a, ha_ge, ha_pos⟩ := ((tendsto_atTop.mp
    (tendsto_modifiedSphericalBesselK_nhdsGT_zero n) (c₀ + 1)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hb_pos⟩ := (((tendsto_modifiedSphericalBesselK_atTop n).eventually
    (Iio_mem_nhds hc₀)).and (eventually_gt_atTop (0 : ℝ))).exists
  have hab : a < b := by
    by_contra hle; push Not at hle
    have := (modifiedSphericalBesselK_strictAntiOn_Ioi n).antitoneOn hb_pos ha_pos hle; linarith
  have hcont : ContinuousOn (modifiedSphericalBesselK n) (Icc a b) := fun _ ht ↦
    (hasDerivAt_modifiedSphericalBesselK n
      (lt_of_lt_of_le ha_pos ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc' hab.le hcont
    ⟨(by linarith : modifiedSphericalBesselK n b ≤ c₀),
     (by linarith : c₀ ≤ modifiedSphericalBesselK n a)⟩
  exact ⟨x, lt_of_lt_of_le ha_pos hx.1, hxeq⟩

private lemma modifiedSphericalBesselK_image_Iio_of_odd {n : ℕ} (hn : Odd n) :
    modifiedSphericalBesselK n '' Iio 0 = univ := by
  ext c₀; simp only [mem_image, mem_Iio, mem_univ, iff_true]
  obtain ⟨a, ha_le, ha_neg⟩ := ((tendsto_atBot.mp (tendsto_modifiedSphericalBesselK_atBot n)
    (c₀ - 1)).and (eventually_lt_atBot (0 : ℝ))).exists
  obtain ⟨b, hb_ge, hb_neg⟩ := ((tendsto_atTop.mp
    (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_odd hn) (c₀ + 1)).and
    self_mem_nhdsWithin).exists
  have hab : a < b := by
    by_contra hle; push Not at hle
    have := (modifiedSphericalBesselK_strictMonoOn_Iio_of_odd hn).monotoneOn hb_neg ha_neg hle
    linarith
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hab.le
    (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 hb_neg)
    ⟨(by linarith : modifiedSphericalBesselK n a ≤ c₀),
     (by linarith : c₀ ≤ modifiedSphericalBesselK n b)⟩
  exact ⟨x, lt_of_le_of_lt hx.2 hb_neg, hxeq⟩

/-- **Section 5, Bullet 5 (`L1238–1239`, `c₀ > 0`)**: for odd `n` and `c₀ > 0`, `k_n(x) = c₀` has
two distinct nonzero solutions: `branchInverse (modifiedSphericalBesselK n) (Iio 0) c₀ < 0` on
branch `0` and `0 < branchInverse (modifiedSphericalBesselK n) (Ioi 0) c₀` on branch `1`. -/
theorem solutionSet_modifiedSphericalBesselK_odd_of_pos {n : ℕ} (hn : Odd n) {c₀ : ℝ}
    (hc : 0 < c₀) :
    {x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK n x = c₀} =
      {branchInverse (modifiedSphericalBesselK n) (Iio 0) c₀,
        branchInverse (modifiedSphericalBesselK n) (Ioi 0) c₀} ∧
      branchInverse (modifiedSphericalBesselK n) (Iio 0) c₀ < 0 ∧
      0 < branchInverse (modifiedSphericalBesselK n) (Ioi 0) c₀ := by
  have hc_neg : c₀ ∈ modifiedSphericalBesselK n '' Iio 0 := by
    rw [modifiedSphericalBesselK_image_Iio_of_odd hn]; exact mem_univ c₀
  have hc_pos : c₀ ∈ modifiedSphericalBesselK n '' Ioi 0 := by
    rw [modifiedSphericalBesselK_image_Ioi n]; exact hc
  refine ⟨?_, branchInverse_mem hc_neg, branchInverse_mem hc_pos⟩
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx0, hxeq⟩
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · exact Or.inl ((branchInverse_eq_iff_of_strictMonoOn
        (modifiedSphericalBesselK_strictMonoOn_Iio_of_odd hn) hc_neg hxneg).mpr hxeq).symm
    · exact Or.inr ((branchInverse_eq_iff_of_strictAntiOn
        (modifiedSphericalBesselK_strictAntiOn_Ioi n) hc_pos hxpos).mpr hxeq).symm
  · rintro (rfl | rfl)
    · exact ⟨(branchInverse_mem hc_neg).ne, apply_branchInverse hc_neg⟩
    · exact ⟨(branchInverse_mem hc_pos).ne', apply_branchInverse hc_pos⟩

/-- **Section 5, Bullet 5 (`L1238–1239`, `c₀ ≤ 0`)**: for odd `n` and `c₀ ≤ 0`, `k_n(x) = c₀` has
the unique nonzero solution `branchInverse (modifiedSphericalBesselK n) (Iio 0) c₀ < 0` on
branch `0`. -/
theorem solutionSet_modifiedSphericalBesselK_odd_of_nonpos {n : ℕ} (hn : Odd n) {c₀ : ℝ}
    (hc : c₀ ≤ 0) :
    {x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK n x = c₀} =
      {branchInverse (modifiedSphericalBesselK n) (Iio 0) c₀} ∧
      branchInverse (modifiedSphericalBesselK n) (Iio 0) c₀ < 0 := by
  have hc_neg : c₀ ∈ modifiedSphericalBesselK n '' Iio 0 := by
    rw [modifiedSphericalBesselK_image_Iio_of_odd hn]; exact mem_univ c₀
  refine ⟨?_, branchInverse_mem hc_neg⟩
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨(branchInverse_mem hc_neg).ne, apply_branchInverse hc_neg⟩⟩
  rintro ⟨hx0, hxeq⟩
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · exact ((branchInverse_eq_iff_of_strictMonoOn
      (modifiedSphericalBesselK_strictMonoOn_Iio_of_odd hn) hc_neg hxneg).mpr hxeq).symm
  · linarith [modifiedSphericalBesselK_pos_of_pos n hxpos]

end Papers.arxiv_2207_00707
