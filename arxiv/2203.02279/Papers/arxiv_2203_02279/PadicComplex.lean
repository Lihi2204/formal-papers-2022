module

public import Mathlib.NumberTheory.Padics.Complex
public import Papers.arxiv_2203_02279.UltrametricGaussLucas

import Mathlib.Tactic.NormNum

/-!
# Non-Archimedean Gauss--Lucas Theorem over $\mathbb{C}_p$

This module specializes the general ultrametric Gauss--Lucas theorem inside
`Papers.arxiv_2203_02279` to the $p$-adic complex numbers `ℂ_[p]` (`PadicComplex p`),
formalizing Section 2 of Evgeny Zelenov, *On geometry of p-adic polynomials* (`arXiv:2203.02279`):

1. **Norm of natural numbers in `ℂ_[p]`** (`padicComplex_norm_natCast_eq_one_iff_not_dvd`):
   `‖(n : ℂ_[p])‖ = 1 ↔ ¬ p ∣ n`.
2. **Main theorem** (`padicComplex_card_filter_roots_derivative_closedBall_ge`): if all roots of
   `P : (ℂ_[p])[X]` lie in `Metric.closedBall a r`, then for every `1 ≤ k < P.natDegree`,
   `Metric.closedBall a (nonarchimedeanGaussLucasRadius ℂ_[p] P.natDegree r k)` contains at least
   `k` roots of `P.derivative` counted with multiplicity.
3. **Corollaries 1--3**:
   - `padicComplex_exists_isRoot_derivative_closedBall`: for `2 ≤ P.natDegree`,
     `Metric.closedBall a (r * ‖(P.natDegree : ℂ_[p])‖ ^ (-(1 / ((P.natDegree - 1 : ℕ) : ℝ))))`
     contains at least one critical point of `P`.
   - `padicComplex_isRoot_derivative_mem_closedBall_mul_inv`: for `1 ≤ P.natDegree`, every
     critical point of `P` lies in `Metric.closedBall a (r * ‖(P.natDegree : ℂ_[p])‖⁻¹)`.
   - `padicComplex_isRoot_derivative_mem_closedBall_of_not_dvd`: when `¬ p ∣ P.natDegree`, every
     critical point of `P` lies in every closed disk containing all zeros of `P`.
4. **Sharpness and joint non-vacuity witnesses**:
   - `sharpness_cubic_three`: for `p = 3` and `P = X ^ 2 * (X - 1) : (ℂ_[3])[X]`, all roots lie
     in `Metric.closedBall 0 1`, `P.derivative` has critical points `0` and `2 / 3` with
     `‖(2 / 3 : ℂ_[3])‖ = 3 = 1 * ‖(3 : ℂ_[3])‖⁻¹`, every critical point lies in
     `Metric.closedBall 0 3`, and every disk `Metric.closedBall b r'` containing all critical
     points satisfies `3 ≤ r'`.
   - `nonvacuity_witness_not_dvd`: for `p = 3` and `P = X ^ 2 - 1 : (ℂ_[3])[X]`,
     `¬ 3 ∣ P.natDegree` and the hypotheses of Theorem 1 and Corollaries 1--3 are jointly
     inhabited.

## Main declarations

- `Papers.arxiv_2203_02279.padicComplex_norm_natCast_eq_one_iff_not_dvd`
- `Papers.arxiv_2203_02279.padicComplex_card_filter_roots_derivative_closedBall_ge`
- `Papers.arxiv_2203_02279.padicComplex_exists_isRoot_derivative_closedBall`
- `Papers.arxiv_2203_02279.padicComplex_isRoot_derivative_mem_closedBall_mul_inv`
- `Papers.arxiv_2203_02279.padicComplex_isRoot_derivative_mem_closedBall_of_not_dvd`
- `Papers.arxiv_2203_02279.sharpness_cubic_three`,
  `Papers.arxiv_2203_02279.nonvacuity_witness_not_dvd`

## Source correspondence

Corresponds to Section 2 (, , , $3$-adic optimality example on
lines 78--79, and , lines 52--83) of `main.tex`
(`arXiv:2203.02279`).
-/

public section

namespace Papers.arxiv_2203_02279

open Polynomial

section NatCastNorm

private lemma padicComplex_norm_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) n, norm_algebraMap']

/-- A natural number has `p`-adic norm `1` in `ℂ_[p]` iff it is not divisible by `p`. -/
theorem padicComplex_norm_natCast_eq_one_iff_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : ℂ_[p])‖ = 1 ↔ ¬ p ∣ n := by
  rw [padicComplex_norm_natCast, Padic.norm_natCast_eq_one_iff,
    (Fact.out : p.Prime).coprime_iff_not_dvd]

end NatCastNorm

section MainResults

/-- **Non-Archimedean Gauss--Lucas theorem over `ℂ_[p]`**: if all roots of `P : (ℂ_[p])[X]` lie
in `Metric.closedBall a r`, then for every `1 ≤ k < P.natDegree`, the disk
`Metric.closedBall a (nonarchimedeanGaussLucasRadius ℂ_[p] P.natDegree r k)` contains at least `k`
roots of `P.derivative` counted with multiplicity. -/
theorem padicComplex_card_filter_roots_derivative_closedBall_ge (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} {a : ℂ_[p]} {r : ℝ}
    (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < P.natDegree) :
    k ≤ (P.derivative.roots.filter
      (dist · a ≤ nonarchimedeanGaussLucasRadius ℂ_[p] P.natDegree r k)).card :=
  card_filter_roots_derivative_closedBall_ge
    (IsAlgClosed.splits P) (IsAlgClosed.splits P.derivative) hroots hk1 hkn

/-- If `P : (ℂ_[p])[X]` has degree `n ≥ 2` and all roots of `P` lie in `Metric.closedBall a r`,
then `Metric.closedBall a (r * ‖(P.natDegree : ℂ_[p])‖ ^ (-(1 / ((P.natDegree - 1 : ℕ) : ℝ))))`
contains at least one critical point of `P`. -/
theorem padicComplex_exists_isRoot_derivative_closedBall (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hP : 2 ≤ P.natDegree) {a : ℂ_[p]} {r : ℝ}
    (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r) :
    ∃ ω : ℂ_[p], P.derivative.IsRoot ω ∧
      ω ∈ Metric.closedBall a
        (r * ‖(P.natDegree : ℂ_[p])‖ ^ (-(1 / ((P.natDegree - 1 : ℕ) : ℝ)))) :=
  exists_isRoot_derivative_closedBall
    hP (IsAlgClosed.splits P) (IsAlgClosed.splits P.derivative) hroots

/-- If `P : (ℂ_[p])[X]` has degree `n ≥ 1` and all roots of `P` lie in `Metric.closedBall a r`,
then every critical point of `P` lies in `Metric.closedBall a (r * ‖(P.natDegree : ℂ_[p])‖⁻¹)`. -/
theorem padicComplex_isRoot_derivative_mem_closedBall_mul_inv (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hP : 1 ≤ P.natDegree) {a : ℂ_[p]} {r : ℝ}
    (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r)
    {ω : ℂ_[p]} (hω : P.derivative.IsRoot ω) :
    ω ∈ Metric.closedBall a (r * ‖(P.natDegree : ℂ_[p])‖⁻¹) :=
  isRoot_derivative_mem_closedBall_mul_inv
    hP (IsAlgClosed.splits P) (IsAlgClosed.splits P.derivative) hroots hω

/-- When `¬ p ∣ P.natDegree` (so `‖(P.natDegree : ℂ_[p])‖ = 1`), every critical point of
`P : (ℂ_[p])[X]` lies in every closed disk containing all zeros of `P`. -/
theorem padicComplex_isRoot_derivative_mem_closedBall_of_not_dvd (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hn : ¬ p ∣ P.natDegree) {a : ℂ_[p]} {r : ℝ}
    (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r)
    {ω : ℂ_[p]} (hω : P.derivative.IsRoot ω) :
    ω ∈ Metric.closedBall a r := by
  have hP : 1 ≤ P.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hn (h0 ▸ dvd_zero p)
  have hnorm : ‖(P.natDegree : ℂ_[p])‖ = 1 :=
    (padicComplex_norm_natCast_eq_one_iff_not_dvd p P.natDegree).mpr hn
  exact isRoot_derivative_mem_closedBall_of_norm_natCast_eq_one
    hP (IsAlgClosed.splits P) (IsAlgClosed.splits P.derivative) hnorm hroots hω

end MainResults

section Witnesses

/-- **Optimality example for `p = 3`**: the cubic `P(z) = z^2 (z - 1) : (ℂ_[3])[X]` has degree
`3`, all roots in `Metric.closedBall 0 1`, critical points `0` and `2 / 3` with
`‖(2 / 3 : ℂ_[3])‖ = 3 = 1 * ‖(3 : ℂ_[3])‖⁻¹`, every critical point in `Metric.closedBall 0 3`,
and any disk `Metric.closedBall b r'` containing all critical points of `P` satisfies `3 ≤ r'`. -/
theorem sharpness_cubic_three :
    let P : (ℂ_[3])[X] := X ^ 2 * (X - 1)
    P.natDegree = 3 ∧
      (∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : ℂ_[3]) 1) ∧
      P.derivative.IsRoot 0 ∧
      P.derivative.IsRoot (2 / 3 : ℂ_[3]) ∧
      ‖(2 / 3 : ℂ_[3])‖ = 3 ∧
      1 * ‖(3 : ℂ_[3])‖⁻¹ = 3 ∧
      (∀ ω : ℂ_[3], P.derivative.IsRoot ω → ω ∈ Metric.closedBall (0 : ℂ_[3]) 3) ∧
      (∀ (b : ℂ_[3]) (r' : ℝ),
        (∀ ω : ℂ_[3], P.derivative.IsRoot ω → ω ∈ Metric.closedBall b r') → 3 ≤ r') := by
  intro P
  have hP_eq : P = X ^ 2 * (X - C (1 : ℂ_[3])) := by simp [P]
  have hdeg : P.natDegree = 3 := by
    rw [hP_eq, natDegree_mul (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero 1), natDegree_X_pow,
      natDegree_X_sub_C]
  have hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : ℂ_[3]) 1 := by
    intro z hz
    rw [hP_eq, roots_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero 1)),
      roots_X_pow, roots_X_sub_C, Multiset.mem_add] at hz
    rcases hz with hz0 | hz1
    · simp only [Multiset.nsmul_singleton, Multiset.mem_replicate] at hz0
      obtain ⟨_, rfl⟩ := hz0
      simp
    · obtain rfl : z = 1 := Multiset.mem_singleton.mp hz1
      simp
  have hderiv_eq : P.derivative = C (3 : ℂ_[3]) * X * (X - C (2 / 3 : ℂ_[3])) := by
    have h1 : P = X ^ 3 - X ^ 2 := by
      dsimp [P]
      ring
    have h2 : P.derivative = C (3 : ℂ_[3]) * X ^ 2 - C (2 : ℂ_[3]) * X := by
      rw [h1, derivative_sub, derivative_X_pow, derivative_X_pow]
      simp
    have h3 : C (3 : ℂ_[3]) * X * (X - C (2 / 3 : ℂ_[3])) =
        C (3 : ℂ_[3]) * X ^ 2 - C (2 : ℂ_[3]) * X := by
      have hC23 : C (3 : ℂ_[3]) * C (2 / 3 : ℂ_[3]) = C (2 : ℂ_[3]) := by
        rw [← C_mul]
        congr 1
        norm_num
      calc C (3 : ℂ_[3]) * X * (X - C (2 / 3 : ℂ_[3]))
          = C (3 : ℂ_[3]) * (X * X) - (C (3 : ℂ_[3]) * C (2 / 3 : ℂ_[3])) * X := by ring
        _ = C (3 : ℂ_[3]) * X ^ 2 - C (2 : ℂ_[3]) * X := by rw [← sq, hC23]
    exact h2.trans h3.symm
  have hroot_0 : P.derivative.IsRoot 0 := by
    rw [IsRoot.def, hderiv_eq, eval_mul, eval_mul, eval_X, mul_zero, zero_mul]
  have hroot_23 : P.derivative.IsRoot (2 / 3 : ℂ_[3]) := by
    rw [IsRoot.def, hderiv_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]
  have hnorm_3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    change ‖((3 : ℕ) : ℂ_[3])‖ = (3 : ℝ)⁻¹
    rw [padicComplex_norm_natCast, Padic.norm_p]
    norm_num
  have hnorm_2 : ‖(2 : ℂ_[3])‖ = 1 := by
    change ‖((2 : ℕ) : ℂ_[3])‖ = 1
    exact (padicComplex_norm_natCast_eq_one_iff_not_dvd 3 2).mpr (by decide)
  have hnorm_23 : ‖(2 / 3 : ℂ_[3])‖ = 3 := by
    rw [norm_div, hnorm_2, hnorm_3, one_div, inv_inv]
  have hinv_3 : 1 * ‖(3 : ℂ_[3])‖⁻¹ = 3 := by
    rw [one_mul, hnorm_3, inv_inv]
  have hall : ∀ ω : ℂ_[3], P.derivative.IsRoot ω → ω ∈ Metric.closedBall (0 : ℂ_[3]) 3 := by
    intro ω hω
    have hmem := padicComplex_isRoot_derivative_mem_closedBall_mul_inv 3 (by omega) hroots hω
    rwa [hdeg, Nat.cast_ofNat, hinv_3] at hmem
  refine ⟨hdeg, hroots, hroot_0, hroot_23, hnorm_23, hinv_3, hall, fun b r' hr' ↦ ?_⟩
  have h0 := Metric.mem_closedBall.mp (hr' 0 hroot_0)
  have h23 := Metric.mem_closedBall.mp (hr' (2 / 3 : ℂ_[3]) hroot_23)
  have hdist : dist (2 / 3 : ℂ_[3]) 0 ≤ max (dist (2 / 3 : ℂ_[3]) b) (dist b 0) :=
    IsUltrametricDist.dist_triangle_max (2 / 3 : ℂ_[3]) b 0
  rw [dist_zero_right, hnorm_23, dist_comm b 0] at hdist
  exact hdist.trans (max_le h23 h0)

/-- **Joint non-vacuity witness for the `p ∤ n` case**: for `p = 3` and `P(z) = z^2 - 1`
(`deg P = 2`, `¬ 3 ∣ 2`), all roots lie in `Metric.closedBall 0 1`, and the hypotheses of
Theorem 1 and Corollaries 1--3 hold simultaneously with critical point `0 ∈ closedBall 0 1`. -/
theorem nonvacuity_witness_not_dvd :
    let P : (ℂ_[3])[X] := X ^ 2 - 1
    P.natDegree = 2 ∧
      ¬ 3 ∣ P.natDegree ∧
      (∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : ℂ_[3]) 1) ∧
      (∀ ω : ℂ_[3], P.derivative.IsRoot ω → ω ∈ Metric.closedBall (0 : ℂ_[3]) 1) := by
  intro P
  have hP_eq : P = (X - C (1 : ℂ_[3])) * (X + C (1 : ℂ_[3])) := by
    simp [P, C_1]
    ring
  have hdeg : P.natDegree = 2 := by
    rw [hP_eq, natDegree_mul (X_sub_C_ne_zero 1) (X_add_C_ne_zero 1), natDegree_X_sub_C,
      natDegree_X_add_C]
  have hndvd : ¬ 3 ∣ P.natDegree := by
    rw [hdeg]
    decide
  have hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : ℂ_[3]) 1 := by
    intro z hz
    rw [hP_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_add_C_ne_zero 1)),
      roots_X_sub_C, roots_X_add_C, Multiset.mem_add] at hz
    rcases hz with hz1 | hz2
    · obtain rfl : z = 1 := Multiset.mem_singleton.mp hz1
      simp
    · obtain rfl : z = -1 := Multiset.mem_singleton.mp hz2
      simp
  exact ⟨hdeg, hndvd, hroots, fun ω hω ↦
    padicComplex_isRoot_derivative_mem_closedBall_of_not_dvd 3 hndvd hroots hω⟩

end Witnesses

end Papers.arxiv_2203_02279
