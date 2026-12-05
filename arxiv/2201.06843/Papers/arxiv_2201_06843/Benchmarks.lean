module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohitash Chandra, Yash Vardhan Sharma,
   "Surrogate-assisted distributed swarm optimisation for computationally expensive
   geoscientific models", arXiv:2201.06843, https://arxiv.org/abs/2201.06843, DOI:
   https://doi.org/10.1007/s10596-023-10223-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Synthetic Benchmark Optimization Landscapes

Formalizes the four synthetic benchmark optimization functions from Section 5.1
(Equations (6)–(9), `main.tex:601-628`) of Chandra and Sharma (`arXiv:2201.06843`) on
`EuclideanSpace ℝ (Fin n)`: Spherical, Rosenbrock, Ackley, and Rastrigin.

## Main definitions

- `Papers.arxiv_2201_06843.spherical`: Equation (6) Spherical function (`main.tex:608-610`).
- `Papers.arxiv_2201_06843.rosenbrock`: Equation (7) Rosenbrock valley function with the
  well-indexed upper limit `n - 1` (`main.tex:614-616`).
- `Papers.arxiv_2201_06843.ackley`: Equation (8) Ackley function (`main.tex:620-622`).
- `Papers.arxiv_2201_06843.rastrigin`: Equation (9) Rastrigin function (`main.tex:626-628`).

## Main results

- `Papers.arxiv_2201_06843.strictConvexOn_spherical`, `spherical_eq_zero_iff`: strict
  convexity and unique global minimum at `0` for the Spherical benchmark.
- `Papers.arxiv_2201_06843.rosenbrock_std_eq_zero_iff`, `rosenbrock_not_convexOn`: unique
  global minimum `(1, …, 1)` and non-convexity of the Rosenbrock valley for `n ≥ 2`, `b > 1`.
- `Papers.arxiv_2201_06843.ackley_nonneg`, `ackley_eq_zero_iff`, `continuous_ackley`:
  nonnegativity, unique global minimum at `0`, evenness, and continuity of Ackley.
- `Papers.arxiv_2201_06843.rastrigin_bounds`, `rastrigin_eq_zero_iff`,
  `rastrigin_many_localMin`: quadratic envelope, unique global minimum at `0`, non-convexity,
  and an explicit injection exhibiting at least `41 ^ n` distinct local minima of Rastrigin in
  `EuclideanSpace ℝ (Fin n)`.
-/

public section

namespace Papers.arxiv_2201_06843

open Filter Topology

/-- Spherical benchmark function (Equation (6), `main.tex:608-610`):
`f(x) = ∑ i, x_i^2`. -/
def spherical {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- The Spherical function equals the squared Euclidean norm `‖x‖ ^ 2`. -/
theorem spherical_eq_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spherical x = ‖x‖ ^ 2 := by
  rw [spherical, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `spherical` evaluated at a constant vector equals `n * c ^ 2`. -/
theorem spherical_const {n : ℕ} (c : ℝ) :
    spherical (WithLp.toLp 2 (fun _ : Fin n ↦ c)) = (n : ℝ) * c ^ 2 := by
  unfold spherical
  simp

/-- `spherical` is nonnegative everywhere. -/
theorem spherical_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ spherical x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `spherical x = 0` if and only if `x = 0`. -/
theorem spherical_eq_zero_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spherical x = 0 ↔ x = 0 := by
  rw [spherical_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- `0` is a global minimizer of `spherical`. -/
theorem spherical_isMinOn_zero {n : ℕ} : IsMinOn (spherical (n := n)) Set.univ 0 := by
  intro x _
  rw [(spherical_eq_zero_iff 0).mpr rfl]
  exact spherical_nonneg x

/-- `spherical` is strictly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem strictConvexOn_spherical {n : ℕ} :
    StrictConvexOn ℝ Set.univ (spherical (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, spherical_eq_norm_sq]
  have hdiff :
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
    have ha1 : a * (1 - a) = a * b := by nlinarith
    have hb1 : b * (1 - b) = a * b := by nlinarith
    nlinarith
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 := by
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  linarith

/-- Rosenbrock benchmark function (Equation (7), `main.tex:614-616`) with well-indexed summation
range `0 ≤ i < n - 1`: `f(x) = ∑_{i=0}^{n-2} (b (x_{i+1} - x_i^2)^2 + (a - x_i)^2)`. -/
def rosenbrock {n : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    (b * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
      (a - x ⟨i.1, by omega⟩) ^ 2)

/-- `rosenbrock` is nonnegative whenever `0 ≤ b`. -/
theorem rosenbrock_nonneg {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rosenbrock a b x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg hb (sq_nonneg _)) (sq_nonneg _)

/-- In 2D (`n = 2`), for `b > 0`, `rosenbrock a b x = 0` iff `x 0 = a` and `x 1 = a ^ 2`. -/
theorem rosenbrock_eq_zero_iff_two {a b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock a b x = 0 ↔ x 0 = a ∧ x 1 = a ^ 2 := by
  unfold rosenbrock
  rw [Fin.sum_univ_one]
  constructor
  · intro h
    change b * (x 1 - (x 0) ^ 2) ^ 2 + (a - x 0) ^ 2 = 0 at h
    have h1 : 0 ≤ b * (x 1 - (x 0) ^ 2) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
    have h2 : 0 ≤ (a - x 0) ^ 2 := sq_nonneg _
    have hz1 : b * (x 1 - (x 0) ^ 2) ^ 2 = 0 := by linarith
    have hz2 : (a - x 0) ^ 2 = 0 := by linarith
    have hx0 : x 0 = a := by linarith [sq_eq_zero_iff.mp hz2]
    have hsq : (x 1 - (x 0) ^ 2) ^ 2 = 0 := (mul_eq_zero.mp hz1).resolve_left hb.ne'
    have hx1 : x 1 = (x 0) ^ 2 := by linarith [sq_eq_zero_iff.mp hsq]
    exact ⟨hx0, by rw [hx1, hx0]⟩
  · rintro ⟨hx0, hx1⟩
    change b * (x 1 - (x 0) ^ 2) ^ 2 + (a - x 0) ^ 2 = 0
    rw [hx0, hx1]
    ring

/-- For `n ≥ 3` and `b > 0`, `rosenbrock a b` can attain `0` only when `a = 0` or `a = 1`. -/
theorem rosenbrock_eq_zero_imp_idempotent {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : rosenbrock a b x = 0) :
    a = 0 ∨ a = 1 := by
  have hall : ∀ i : Fin (n - 1),
      b * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
        (a - x ⟨i.1, by omega⟩) ^ 2 = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _))).mp hx
    exact fun i ↦ h0 i (Finset.mem_univ i)
  have hterm0 := hall ⟨0, by omega⟩
  have hterm1 := hall ⟨1, by omega⟩
  have hx0 : x ⟨0, by omega⟩ = a := by
    have h1 : 0 ≤ b * (x ⟨1, by omega⟩ - (x ⟨0, by omega⟩) ^ 2) ^ 2 :=
      mul_nonneg hb.le (sq_nonneg _)
    have h2 : (a - x ⟨0, by omega⟩) ^ 2 = 0 := by linarith [sq_nonneg (a - x ⟨0, by omega⟩)]
    linarith [sq_eq_zero_iff.mp h2]
  have hx1_eq_sq : x ⟨1, by omega⟩ = (x ⟨0, by omega⟩) ^ 2 := by
    have h1 : b * (x ⟨1, by omega⟩ - (x ⟨0, by omega⟩) ^ 2) ^ 2 = 0 := by
      linarith [sq_nonneg (a - x ⟨0, by omega⟩),
        mul_nonneg hb.le (sq_nonneg (x ⟨1, by omega⟩ - (x ⟨0, by omega⟩) ^ 2))]
    have h2 : (x ⟨1, by omega⟩ - (x ⟨0, by omega⟩) ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left hb.ne'
    linarith [sq_eq_zero_iff.mp h2]
  have hx1_eq_a : x ⟨1, by omega⟩ = a := by
    have h1 : 0 ≤ b * (x ⟨2, by omega⟩ - (x ⟨1, by omega⟩) ^ 2) ^ 2 :=
      mul_nonneg hb.le (sq_nonneg _)
    have h2 : (a - x ⟨1, by omega⟩) ^ 2 = 0 := by linarith [sq_nonneg (a - x ⟨1, by omega⟩)]
    linarith [sq_eq_zero_iff.mp h2]
  have hquad : a * (a - 1) = 0 := by
    have heq : a = a ^ 2 := hx1_eq_a.symm.trans (hx1_eq_sq.trans (by rw [hx0]))
    nlinarith
  rcases mul_eq_zero.mp hquad with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- For standard parameter `a = 1`, `b > 0`, and `n ≥ 2`, `rosenbrock 1 b` has unique global
minimizer `(1, …, 1)` achieving value `0`. -/
theorem rosenbrock_std_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin n)) :
    rosenbrock 1 b x = 0 ↔ ∀ i : Fin n, x i = 1 := by
  constructor
  · intro hx
    have hall : ∀ i : Fin (n - 1),
        b * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
          (1 - x ⟨i.1, by omega⟩) ^ 2 = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _))).mp hx
      exact fun i ↦ h0 i (Finset.mem_univ i)
    intro i
    by_cases hi : i.1 < n - 1
    · have ht := hall ⟨i.1, hi⟩
      have h1 : 0 ≤ b * (x ⟨i.1 + 1, by omega⟩ - (x i) ^ 2) ^ 2 :=
        mul_nonneg hb.le (sq_nonneg _)
      have h2 : (1 - x i) ^ 2 = 0 := by linarith [sq_nonneg (1 - x i)]
      linarith [sq_eq_zero_iff.mp h2]
    · have hlast : i.1 = n - 1 := by omega
      have hprev_idx : n - 2 < n - 1 := by omega
      have ht := hall ⟨n - 2, hprev_idx⟩
      have hprev : x ⟨n - 2, by omega⟩ = 1 := by
        have h1 : 0 ≤ b * (x ⟨n - 2 + 1, by omega⟩ - (x ⟨n - 2, by omega⟩) ^ 2) ^ 2 :=
          mul_nonneg hb.le (sq_nonneg _)
        have h2 : (1 - x ⟨n - 2, by omega⟩) ^ 2 = 0 := by
          linarith [sq_nonneg (1 - x ⟨n - 2, by omega⟩)]
        linarith [sq_eq_zero_iff.mp h2]
      have hsq : b * (x ⟨n - 2 + 1, by omega⟩ - (x ⟨n - 2, by omega⟩) ^ 2) ^ 2 = 0 := by
        linarith [sq_nonneg (1 - x ⟨n - 2, by omega⟩),
          mul_nonneg hb.le (sq_nonneg (x ⟨n - 2 + 1, by omega⟩ - (x ⟨n - 2, by omega⟩) ^ 2))]
      have hsub : (x ⟨n - 2 + 1, by omega⟩ - (x ⟨n - 2, by omega⟩) ^ 2) ^ 2 = 0 :=
        (mul_eq_zero.mp hsq).resolve_left hb.ne'
      have hval : x ⟨n - 2 + 1, by omega⟩ = 1 := by
        have h := sq_eq_zero_iff.mp hsub
        rw [hprev] at h
        linarith
      have hfin : i = ⟨n - 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hfin]
  · intro hall
    unfold rosenbrock
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hall ⟨i.1 + 1, by omega⟩, hall ⟨i.1, by omega⟩]
    ring

/-- The standard Rosenbrock valley `rosenbrock 1 b` is non-convex for all `n ≥ 2` and `b > 1`. -/
theorem rosenbrock_not_convexOn {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 1 < b) :
    ¬ ConvexOn ℝ Set.univ (rosenbrock (n := n) 1 b) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then (-1 : ℝ) else 1)
  have hx_at : ∀ j : Fin n, x j = 1 := fun _ ↦ rfl
  have hy_at0 : y ⟨0, by omega⟩ = -1 := by
    change (if (0 : ℕ) = 0 then (-1 : ℝ) else 1) = -1
    rfl
  have hy_atpos : ∀ j : Fin n, j.1 ≠ 0 → y j = 1 := by
    intro j hj
    change (if j.1 = 0 then (-1 : ℝ) else 1) = 1
    simp [hj]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hfx : rosenbrock 1 b x = 0 :=
    (rosenbrock_std_eq_zero_iff hn (by linarith) x).mpr hx_at
  have hfy : rosenbrock 1 b y = 4 := by
    unfold rosenbrock
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have h1 : y ⟨1, by omega⟩ = 1 := hy_atpos ⟨1, by omega⟩ (by dsimp; omega)
      have h0 : y ⟨0, by omega⟩ = -1 := hy_at0
      change b * (y ⟨1, by omega⟩ - (y ⟨0, by omega⟩) ^ 2) ^ 2 +
        (1 - y ⟨0, by omega⟩) ^ 2 = 4
      rw [h1, h0]
      ring
    · intro i _ hne
      have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hi1 : i.1 + 1 ≠ 0 := by omega
      rw [hy_atpos ⟨i.1, by omega⟩ hi0, hy_atpos ⟨i.1 + 1, by omega⟩ hi1]
      ring
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfm : rosenbrock 1 b ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = b + 1 := by
    set m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm0 : m ⟨0, by omega⟩ = 0 := by
      simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx_at, hy_at0]
      ring
    have hmpos : ∀ j : Fin n, j.1 ≠ 0 → m j = 1 := by
      intro j hj
      simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx_at, hy_atpos j hj]
      ring
    unfold rosenbrock
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have h1 : m ⟨1, by omega⟩ = 1 := hmpos ⟨1, by omega⟩ (by dsimp; omega)
      change b * (m ⟨1, by omega⟩ - (m ⟨0, by omega⟩) ^ 2) ^ 2 +
        (1 - m ⟨0, by omega⟩) ^ 2 = b + 1
      rw [h1, hm0]
      ring
    · intro i _ hne
      have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hi1 : i.1 + 1 ≠ 0 := by omega
      rw [hmpos ⟨i.1, by omega⟩ hi0, hmpos ⟨i.1 + 1, by omega⟩ hi1]
      ring
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [smul_eq_mul, hfx, hfy, hfm] at hmid
  linarith

/-- Ackley benchmark function (Equation (8), `main.tex:620-622`):
`f(x) = -a exp(-b √((1/n) ∑ x_i^2)) - exp((1/n) ∑ cos(c x_i)) + a + exp(1)`. -/
noncomputable def ackley {n : ℕ} (a b c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -a * Real.exp (-b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)) -
    Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)) + a + Real.exp 1

/-- `ackley` vanishes at the origin whenever `0 < n`. -/
theorem ackley_zero {n : ℕ} (hn : 0 < n) (a b c : ℝ) : ackley (n := n) a b c 0 = 0 := by
  have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold ackley
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, Real.sqrt_zero, Real.exp_zero, mul_one, Real.cos_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hNne]
  rw [h1]
  ring

/-- `ackley` is nonnegative for `0 < n`, `0 ≤ a`, `0 ≤ b`. -/
theorem ackley_nonneg {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ackley a b c x := by
  have hNpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : Real.exp (-b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsqrt : 0 ≤ Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have hcos_avg : (1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i) ≤ 1 := by
    have hsum : ∑ i : Fin n, Real.cos (c * x i) ≤ (n : ℝ) := by
      calc ∑ i : Fin n, Real.cos (c * x i)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _
        _ = (n : ℝ) := by simp
    calc (1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)
        ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hNpos.ne']
  have h2 : Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hcos_avg
  unfold ackley
  nlinarith

/-- For `0 < n`, `0 < a`, `0 < b`, `0` is the unique global minimizer of `ackley`. -/
theorem ackley_eq_zero_iff {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ackley a b c x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hNpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : Real.exp (-b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.sqrt_nonneg ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)]
    have hcos_avg : (1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i) ≤ 1 := by
      have hsum : ∑ i : Fin n, Real.cos (c * x i) ≤ (n : ℝ) := by
        calc ∑ i : Fin n, Real.cos (c * x i)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _
          _ = (n : ℝ) := by simp
      calc (1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)
          ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := by field_simp [hNpos.ne']
    have h2 : Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hcos_avg
    have hexp_eq :
        Real.exp (-b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)) = 1 := by
      unfold ackley at hx
      nlinarith
    have harg : -b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2) = 0 :=
      Real.exp_injective (by rw [hexp_eq, Real.exp_zero])
    have hsqrt0 : Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2) = 0 := by
      rcases mul_eq_zero.mp harg with hb0 | hs
      · linarith
      · exact hs
    have hrad0 : (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mp hsqrt0
    have hsum0 : ∑ i : Fin n, (x i) ^ 2 = 0 :=
      (mul_eq_zero.mp hrad0).resolve_left (by positivity)
    exact (spherical_eq_zero_iff x).mp hsum0
  · intro hx
    subst hx
    exact ackley_zero hn a b c

/-- `ackley` is strictly bounded above by `a + exp(1)` whenever `0 < a`. -/
theorem ackley_lt_bound {n : ℕ} {a : ℝ} (ha : 0 < a) (b c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ackley a b c x < a + Real.exp 1 := by
  unfold ackley
  have h1 : 0 < a * Real.exp (-b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)) :=
    mul_pos ha (Real.exp_pos _)
  have h2 : 0 < Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)) := Real.exp_pos _
  linarith

/-- `ackley` is an even function: `ackley a b c (-x) = ackley a b c x`. -/
theorem ackley_neg {n : ℕ} (a b c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ackley a b c (-x) = ackley a b c x := by
  have hsum1 : ∑ i : Fin n, ((-x) i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.neg_apply]
  have hsum2 : ∑ i : Fin n, Real.cos (c * (-x) i) = ∑ i : Fin n, Real.cos (c * x i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.neg_apply, mul_neg, Real.cos_neg]
  unfold ackley
  rw [hsum1, hsum2]

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have h : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

/-- `ackley` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_ackley {n : ℕ} (a b c : ℝ) : Continuous (ackley (n := n) a b c) := by
  unfold ackley
  have hcoord : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hsum1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2 :=
    continuous_sum_univ fun i ↦ (hcoord i).pow 2
  have hsum2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, Real.cos (c * x i) :=
    continuous_sum_univ fun i ↦ Real.continuous_cos.comp (continuous_const.mul (hcoord i))
  have ht1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      -a * Real.exp (-b * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul hsum1))))
  have ht2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.cos (c * x i)) :=
    Real.continuous_exp.comp (continuous_const.mul hsum2)
  exact ((ht1.sub ht2).add continuous_const).add continuous_const

/-- One-dimensional coordinate summand `t^2 + 10 (1 - cos(2π t))` of the Rastrigin function. -/
noncomputable def rastriginTerm (t : ℝ) : ℝ :=
  t ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * t))

/-- Rastrigin benchmark function (Equation (9), `main.tex:626-628`):
`f(x) = 10 n + ∑ i, (x_i^2 - 10 cos(2π x_i))`. -/
noncomputable def rastrigin {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  10 * (n : ℝ) + ∑ i : Fin n, ((x i) ^ 2 - 10 * Real.cos (2 * Real.pi * x i))

/-- Separable nonnegative-summand representation of `rastrigin`. -/
theorem rastrigin_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rastrigin x = ∑ i : Fin n, rastriginTerm (x i) := by
  unfold rastrigin rastriginTerm
  have h10 : 10 * (n : ℝ) = ∑ _i : Fin n, (10 : ℝ) := by simp [mul_comm]
  rw [h10, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `rastrigin` is nonnegative everywhere. -/
theorem rastrigin_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rastrigin x := by
  rw [rastrigin_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  unfold rastriginTerm
  have hcos := Real.cos_le_one (2 * Real.pi * x i)
  nlinarith [sq_nonneg (x i)]

/-- `0` is the unique global minimizer of `rastrigin`. -/
theorem rastrigin_eq_zero_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rastrigin x = 0 ↔ x = 0 := by
  rw [rastrigin_eq_sum]
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ rastriginTerm (x i) := fun i ↦ by
    unfold rastriginTerm
    nlinarith [sq_nonneg (x i), Real.cos_le_one (2 * Real.pi * x i)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nonneg i)]
  constructor
  · intro hall
    ext i
    have hi := hall i (Finset.mem_univ i)
    unfold rastriginTerm at hi
    have hcos := Real.cos_le_one (2 * Real.pi * x i)
    have hsq0 : (x i) ^ 2 = 0 := by nlinarith [sq_nonneg (x i)]
    simpa using sq_eq_zero_iff.mp hsq0
  · intro hx i _
    subst hx
    simp [rastriginTerm]

/-- Quadratic envelope bounds `‖x‖^2 ≤ rastrigin x ≤ ‖x‖^2 + 20 n`. -/
theorem rastrigin_bounds {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 ≤ rastrigin x ∧ rastrigin x ≤ ‖x‖ ^ 2 + 20 * (n : ℝ) := by
  rw [rastrigin_eq_sum, ← spherical_eq_norm_sq, spherical]
  constructor
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    unfold rastriginTerm
    nlinarith [Real.cos_le_one (2 * Real.pi * x i)]
  · have h20 : 20 * (n : ℝ) = ∑ _i : Fin n, (20 : ℝ) := by simp [mul_comm]
    rw [h20, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    unfold rastriginTerm
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * x i)]

/-- `rastrigin` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_rastrigin {n : ℕ} : Continuous (rastrigin (n := n)) := by
  have hcoord : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hterm : Continuous rastriginTerm := by
    unfold rastriginTerm
    exact (continuous_pow 2).add
      (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))))
  have heq : (rastrigin (n := n)) = fun x ↦ ∑ i : Fin n, rastriginTerm (x i) :=
    funext rastrigin_eq_sum
  rw [heq]
  exact continuous_sum_univ fun i ↦ hterm.comp (hcoord i)

/-- `rastrigin` is non-convex in every positive dimension `n ≥ 1`. -/
theorem rastrigin_not_convexOn {n : ℕ} (hn : 0 < n) :
    ¬ ConvexOn ℝ Set.univ (rastrigin (n := n)) := by
  intro hconv
  let e0 : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else 0)
  have he0_0 : e0 ⟨0, hn⟩ = 1 := by
    change (if (0 : ℕ) = 0 then (1 : ℝ) else 0) = 1
    rfl
  have he0_pos : ∀ i : Fin n, i.1 ≠ 0 → e0 i = 0 := by
    intro i hi
    change (if i.1 = 0 then (1 : ℝ) else 0) = 0
    simp [hi]
  have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ e0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hf0 : rastrigin (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
    (rastrigin_eq_zero_iff 0).mpr rfl
  have hfe0 : rastrigin e0 = 1 := by
    rw [rastrigin_eq_sum]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · rw [he0_0]
      unfold rastriginTerm
      simp [Real.cos_two_pi]
    · intro i _ hne
      have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      rw [he0_pos i hi0]
      simp [rastriginTerm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfm : rastrigin ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • e0) =
      81 / 4 := by
    rw [smul_zero, zero_add, rastrigin_eq_sum]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
      unfold rastriginTerm
      have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [harg, Real.cos_pi]
      norm_num
    · intro i _ hne
      have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp only [PiLp.smul_apply, smul_eq_mul, he0_pos i hi0, mul_zero]
      simp [rastriginTerm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [smul_eq_mul, hf0, hfe0, hfm] at hmid
  linarith

private lemma rastriginTerm_localMin_in_interval (k : ℤ) (hk : |k| ≤ 20) :
    ∃ t ∈ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), IsLocalMin rastriginTerm t := by
  have hk_real : |(k : ℝ)| ≤ 20 := by exact_mod_cast hk
  have hcont : ContinuousOn rastriginTerm (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) := by
    unfold rastriginTerm
    exact ((continuous_pow 2).add (continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).continuousOn
  have hcomp : IsCompact (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) := isCompact_Icc
  have hz : (k : ℝ) ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := ⟨by linarith, by linarith⟩
  have hgk : rastriginTerm (k : ℝ) = (k : ℝ) ^ 2 := by
    unfold rastriginTerm
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      have harg : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg]
      simp [Real.cos_int_mul_two_pi]
    rw [hcos]
    ring
  have hstrict : ∀ z' ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) \
      Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), rastriginTerm (k : ℝ) < rastriginTerm z' := by
    intro z' hz'
    have hle := hz'.1
    have hnot := hz'.2
    have hend : z' = (k : ℝ) - 1 / 2 ∨ z' = (k : ℝ) + 1 / 2 := by
      by_contra h
      push Not at h
      exact hnot ⟨lt_of_le_of_ne hle.1 (Ne.symm h.1), lt_of_le_of_ne hle.2 h.2⟩
    have hk_bounds : -20 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 20 := abs_le.mp hk_real
    rcases hend with rfl | rfl
    · rw [hgk]
      unfold rastriginTerm
      have hcos : Real.cos (2 * Real.pi * ((k : ℝ) - 1 / 2)) = -1 := by
        have harg : 2 * Real.pi * ((k : ℝ) - 1 / 2) =
            (k : ℝ) * (2 * Real.pi) - Real.pi := by ring
        rw [harg, Real.cos_sub_pi]
        have h1 := Real.cos_int_mul_two_pi k
        linarith
      rw [hcos]
      nlinarith
    · rw [hgk]
      unfold rastriginTerm
      have hcos : Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2)) = -1 := by
        have harg : 2 * Real.pi * ((k : ℝ) + 1 / 2) =
            (k : ℝ) * (2 * Real.pi) + Real.pi := by ring
        rw [harg, Real.cos_add_pi]
        have h1 := Real.cos_int_mul_two_pi k
        linarith
      rw [hcos]
      nlinarith
  obtain ⟨t, ht_mem, ht_min⟩ := hcomp.exists_isMinOn_mem_subset hcont hz hstrict
  refine ⟨t, ht_mem, ht_min.isLocalMin ?_⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_mem) Set.Ioo_subset_Icc_self

/-- For every integer lattice point `k : Fin n → ℤ` with `|k i| ≤ 20`, `rastrigin` admits a
local minimizer inside the open unit cube `∏ i, (k i - 1/2, k i + 1/2)`. -/
theorem rastrigin_localMin_in_cell {n : ℕ} (k : Fin n → ℤ) (hk : ∀ i : Fin n, |k i| ≤ 20) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, (k i : ℝ) - 1 / 2 < x i ∧ x i < (k i : ℝ) + 1 / 2) ∧
        IsLocalMin (rastrigin (n := n)) x := by
  have h1d : ∀ i : Fin n, ∃ t ∈ Set.Ioo ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2),
      IsLocalMin rastriginTerm t :=
    fun i ↦ rastriginTerm_localMin_in_interval (k i) (hk i)
  choose t ht_mem ht_min using h1d
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 t
  refine ⟨x, fun i ↦ ht_mem i, ?_⟩
  have hev : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, rastriginTerm (x i) ≤ rastriginTerm (y i) := by
    intro i
    have hproj : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y i :=
      (EuclideanSpace.proj i).continuous
    exact (hproj.continuousAt.tendsto).eventually (ht_min i)
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, rastriginTerm (x i) ≤ rastriginTerm (y i) :=
    Filter.eventually_all.mpr hev
  refine hall.mono fun y hy ↦ ?_
  rw [rastrigin_eq_sum, rastrigin_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ hy i

/-- `rastrigin` in `n` dimensions has at least `41 ^ n` distinct local minima (confirming its
exponentially multimodal landscape from Section 5.1, `main.tex:601`). -/
theorem rastrigin_many_localMin {n : ℕ} :
    ∃ f : (Fin n → Fin 41) ↪ EuclideanSpace ℝ (Fin n),
      ∀ idx : Fin n → Fin 41, IsLocalMin (rastrigin (n := n)) (f idx) := by
  let cellCenter : (Fin n → Fin 41) → (Fin n → ℤ) := fun idx i ↦ (idx i : ℤ) - 20
  have hcell_bound : ∀ idx : Fin n → Fin 41, ∀ i : Fin n, |cellCenter idx i| ≤ 20 := by
    intro idx i
    simp only [cellCenter]
    have hlt : (idx i : ℤ) < 41 := by exact_mod_cast (idx i).isLt
    have hge : (0 : ℤ) ≤ (idx i : ℤ) := Nat.cast_nonneg _
    rw [abs_le]
    omega
  have hex : ∀ idx : Fin n → Fin 41, ∃ x : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, (cellCenter idx i : ℝ) - 1 / 2 < x i ∧
        x i < (cellCenter idx i : ℝ) + 1 / 2) ∧
        IsLocalMin (rastrigin (n := n)) x :=
    fun idx ↦ rastrigin_localMin_in_cell (cellCenter idx) (hcell_bound idx)
  choose g hg_cell hg_min using hex
  have hinj : Function.Injective g := by
    intro a b hab
    funext i
    have ha := hg_cell a i
    have hb := hg_cell b i
    rw [hab] at ha
    have hdiff : |(cellCenter a i : ℝ) - (cellCenter b i : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hint_eq : cellCenter a i = cellCenter b i := by
      have hsub : |(cellCenter a i - cellCenter b i : ℤ)| < 1 := by exact_mod_cast hdiff
      have hbounds := abs_lt.mp hsub
      omega
    have hnat : (a i : ℤ) = (b i : ℤ) := by
      simp only [cellCenter] at hint_eq
      omega
    exact Fin.ext (by exact_mod_cast hnat)
  exact ⟨⟨g, hinj⟩, hg_min⟩

end Papers.arxiv_2201_06843

end
