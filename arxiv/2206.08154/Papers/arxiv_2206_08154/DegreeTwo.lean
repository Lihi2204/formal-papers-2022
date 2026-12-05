module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: K. Mahesh Krishna, "C*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture", arXiv:2206.08154
(2022-06-16; Vestnik KRAUNC 54(2), 2026, pp. 38-47, DOI:
10.26117/2079-6641-2026-54-2-38-47), https://arxiv.org/abs/2206.08154.
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2206_08154.Conjectures

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Degree-2 C⋆-Algebraic and Banach-Algebraic Mean Value Theorems

This module proves all unconditional degree-$2$ results in Sections 2 and 3 of K. Mahesh Krishna,
*C\*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture*
(`arXiv:2206.08154`, `SMALE.tex`), together with their Banach-algebra
counterparts from Remark 3.4(i):
1. **Theorem 2.4**: both the strong-order forms (sharp, weak, and combined) and
   the norm forms (sharp, weak, and combined) of the C⋆-algebraic Smale Mean Value Conjecture
   hold unconditionally for degree-$2$ factored polynomials $P(z) = (z - a)(z - b)$ over any
   commutative unital C⋆-algebra $\mathcal{A}$, with unique critical point $c = \frac{1}{2}(a + b)$.
2. **Theorem 2.6**: the Higher Order C⋆-algebraic Smale Mean Value Conjecture
   holds unconditionally for degree-$2$ factored polynomials over any commutative unital
   C⋆-algebra $\mathcal{A}$ (with exact bound $\frac{1}{4} \le 4^{2-1} = 4$).
3. **Theorem 3.3**: both the strong-order and norm forms of the C⋆-algebraic Dubinin–Sugawa Dual
   Mean Value Conjecture (`\label{STRONGERDUALSMALE}` and `\label{DUALSMALE}`) hold
   unconditionally for degree-$2$ factored polynomials over any commutative unital C⋆-algebra
   $\mathcal{A}$. Note that the norm form is proved directly from normality
   `‖(z - c)^2‖ = ‖z - c‖^2`, since `STRONGERDUALSMALE` does not imply `DUALSMALE` in general
   (see `Errata` and the `README.md` formalization notes).
4. **Degree-2 Dynamics**: the C⋆-algebraic Miles–Leighton–Pilgrim Dynamics Conjecture
   (`CStarMilesLeightonPilgrimConjecture`) also holds unconditionally at degree $n = 2$.
5. **Remark 3.4(i) Banach-Algebraic Degree-2 Theorems**: the Smale Mean Value Conjecture (sharp,
   weak, pointwise, and combined), the Higher Order Smale Mean Value Conjecture, and the
   Miles–Leighton–Pilgrim Dynamics Conjecture hold unconditionally at degree $n = 2$ over every
   unital commutative complex Banach algebra satisfying `‖1‖ = 1`.

## Main declarations

* `Papers.arxiv_2206_08154.cstarStrongSmaleSharp_degTwo`,
  `Papers.arxiv_2206_08154.cstarStrongSmaleWeak_degTwo`,
  `Papers.arxiv_2206_08154.cstarStrongSmale_degTwo`,
  `Papers.arxiv_2206_08154.cstarStrongSmalePointwise_degTwo`,
  `Papers.arxiv_2206_08154.cstarSmaleSharp_degTwo`,
  `Papers.arxiv_2206_08154.cstarSmaleSharp_degTwo_of_strong`,
  `Papers.arxiv_2206_08154.cstarSmaleWeak_degTwo`,
  `Papers.arxiv_2206_08154.cstarSmale_degTwo`,
  `Papers.arxiv_2206_08154.cstarSmalePointwise_degTwo`: Theorem 2.4.
* `Papers.arxiv_2206_08154.cstarHigherOrderSmale_degTwo`: Theorem 2.6.
* `Papers.arxiv_2206_08154.cstarStrongDubininSugawa_degTwo`,
  `Papers.arxiv_2206_08154.cstarDubininSugawa_degTwo`: Theorem 3.3.
* `Papers.arxiv_2206_08154.cstarMilesLeightonPilgrim_degTwo`: degree-$2$ C⋆-algebraic dynamics
  theorem.
* `Papers.arxiv_2206_08154.banachSmaleSharp_degTwo`,
  `Papers.arxiv_2206_08154.banachSmaleWeak_degTwo`,
  `Papers.arxiv_2206_08154.banachSmale_degTwo`,
  `Papers.arxiv_2206_08154.banachSmalePointwise_degTwo`,
  `Papers.arxiv_2206_08154.banachHigherOrderSmale_degTwo`,
  `Papers.arxiv_2206_08154.banachMilesLeightonPilgrim_degTwo`: degree-$2$ Banach-algebraic
  theorems (Remark 3.4(i)).

## Source correspondence

Corresponds to `SMALE.tex`:
* Theorem 2.4 (`\label{CH}`, lines 263–287): `cstarStrongSmaleSharp_degTwo`,
  `cstarStrongSmaleWeak_degTwo`, `cstarStrongSmale_degTwo`, `cstarStrongSmalePointwise_degTwo`,
  `cstarSmaleSharp_degTwo`, `cstarSmaleSharp_degTwo_of_strong`, `cstarSmaleWeak_degTwo`,
  `cstarSmale_degTwo`, `cstarSmalePointwise_degTwo`.
* Theorem 2.6 (lines 296–310): `cstarHigherOrderSmale_degTwo`.
* Theorem 3.3 (lines 341–350): `cstarStrongDubininSugawa_degTwo`, `cstarDubininSugawa_degTwo`.
* Remark 3.4(i) (lines 352–354): `banachSmaleSharp_degTwo`, `banachSmaleWeak_degTwo`,
  `banachSmale_degTwo`, `banachSmalePointwise_degTwo`, `banachHigherOrderSmale_degTwo`,
  `banachMilesLeightonPilgrim_degTwo`.

## Formalization notes

See `Papers/arxiv_2206_08154/README.md` (`## Formalization Notes`) and the `Errata` module
regarding the proof step `1/4 ≤ 4^{2-1}` on line 308 of `SMALE.tex` and the implication
assumed in the proof of Theorem 3.3 (lines 344–350).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2206_08154

section DegreeTwoIdentities

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private lemma degTwo_critical_point (a b : A) :
    let c : A := ((1 / 2 : ℂ)) • (a + b)
    factoredPolyDeriv ![a, b] c = 0 := by
  intro c
  rw [factoredPolyDeriv_two]
  have h2c : (2 : A) * c = a + b := by
    dsimp [c]
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
    norm_num
  rw [h2c, sub_self]

private lemma degTwo_deriv_eq (a b z : A) :
    let c : A := ((1 / 2 : ℂ)) • (a + b)
    factoredPolyDeriv ![a, b] z = 2 * (z - c) := by
  intro c
  rw [factoredPolyDeriv_two]
  have h2c : (2 : A) * c = a + b := by
    dsimp [c]
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
    norm_num
  linear_combination h2c

private lemma degTwo_poly_sub_eq_sq (a b z : A) :
    let c : A := ((1 / 2 : ℂ)) • (a + b)
    factoredPoly ![a, b] z - factoredPoly ![a, b] c = (z - c) ^ 2 := by
  intro c
  rw [factoredPoly_two, factoredPoly_two]
  have h2c : (2 : A) * c = a + b := by
    dsimp [c]
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
    norm_num
  linear_combination (z - c) * h2c

private lemma degTwo_order_identity {A : Type*} [CommCStarAlgebra A] (a b z : A) :
    let c : A := ((1 / 2 : ℂ)) • (a + b)
    (factoredPoly ![a, b] z - factoredPoly ![a, b] c) *
        star (factoredPoly ![a, b] z - factoredPoly ![a, b] c) =
      ((((2 : ℝ) - 1) / (2 : ℝ)) ^ 2 : ℂ) •
        ((z - c) * factoredPolyDeriv ![a, b] z * star (factoredPolyDeriv ![a, b] z) *
          star (z - c)) := by
  intro c
  rw [degTwo_poly_sub_eq_sq, degTwo_deriv_eq]
  have hstar2 : star ((2 : A) * (z - c)) = (2 : A) * star (z - c) := by
    rw [star_mul, show star (2 : A) = 2 by simp, mul_comm]
  rw [hstar2]
  conv_rhs => rw [Algebra.smul_def]
  have hnum : ((((2 : ℝ) - 1) / (2 : ℝ)) ^ 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [hnum]
  have h4 : algebraMap ℂ A (1 / 4 : ℂ) * (4 : A) = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) 4, ← map_mul]
    norm_num
  calc ((z - c) ^ 2) * star ((z - c) ^ 2)
      = ((z - c) * (z - c)) * (star (z - c) * star (z - c)) := by
          rw [sq, star_mul]
    _ = 1 * ((z - c) * (z - c) * (star (z - c) * star (z - c))) := (one_mul _).symm
    _ = (algebraMap ℂ A (1 / 4 : ℂ) * 4) *
          ((z - c) * (z - c) * (star (z - c) * star (z - c))) := by rw [h4]
    _ = algebraMap ℂ A (1 / 4 : ℂ) *
          ((z - c) * (2 * (z - c)) * (2 * star (z - c)) * star (z - c)) := by ring

private lemma degTwo_norm_ratio_le_half {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (a b z : A) (hz : factoredPolyDeriv ![a, b] z ≠ 0) :
    let c : A := ((1 / 2 : ℂ)) • (a + b)
    ‖factoredPoly ![a, b] z - factoredPoly ![a, b] c‖ / ‖z - c‖ ≤
      (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * ‖factoredPolyDeriv ![a, b] z‖ := by
  intro c
  rw [degTwo_poly_sub_eq_sq, degTwo_deriv_eq]
  have hzc : z - c ≠ 0 := by
    intro h0
    apply hz
    rw [degTwo_deriv_eq, h0, mul_zero]
  have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
  have h2 : ‖(2 : A) * (z - c)‖ = 2 * ‖z - c‖ := by
    rw [show (2 : A) * (z - c) = (2 : ℂ) • (z - c) by
      rw [Algebra.smul_def, map_ofNat], norm_smul, Complex.norm_ofNat]
  have hsq : ‖(z - c) ^ 2‖ ≤ ‖z - c‖ ^ 2 := by
    rw [sq, sq]
    exact norm_mul_le (z - c) (z - c)
  rw [h2]
  refine (div_le_div_of_nonneg_right hsq hnorm_pos.le).trans ?_
  have hcalc : ‖z - c‖ ^ 2 / ‖z - c‖ =
      (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * (2 * ‖z - c‖) := by
    field_simp [hnorm_pos.ne']
    norm_num
  exact le_of_eq hcalc

private lemma quad_iter_tendsto_zero :
    Tendsto (fun m : ℕ ↦ (fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ m : ℕ,
      -1 / ((m : ℝ) + 2) ≤ (fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) ∧
      (fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) ≤ 0 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set x := (fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ)
      obtain ⟨hlo, hhi⟩ := ih
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hlo2 : -1 / (2 : ℝ) ≤ x := by
        have h1 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := by gcongr
        have h3 : -1 / (2 : ℝ) ≤ -1 / ((m : ℝ) + 2) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact h2
        linarith
      have hlo_m : -1 / (2 : ℝ) ≤ -1 / ((m : ℝ) + 2) := by
        have h1 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := by gcongr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact h2
      refine ⟨?_, ?_⟩
      · have hmono : (-1 / ((m : ℝ) + 2)) ^ 2 + (-1 / ((m : ℝ) + 2)) ≤ x ^ 2 + x := by
          have h1 : x - (-1 / ((m : ℝ) + 2)) ≥ 0 := by linarith
          have h2 : x + (-1 / ((m : ℝ) + 2)) + 1 ≥ 0 := by linarith
          nlinarith
        have hcmp : -1 / (((m + 1 : ℕ) : ℝ) + 2) ≤
            (-1 / ((m : ℝ) + 2)) ^ 2 + (-1 / ((m : ℝ) + 2)) := by
          push_cast
          rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
          have hlhs : (-1 / ((m : ℝ) + 2)) ^ 2 + (-1 / ((m : ℝ) + 2)) =
              -(((m : ℝ) + 1) / ((m : ℝ) + 2) ^ 2) := by
            field_simp [hm2.ne']; ring
          rw [hlhs, neg_div, neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hm2) hm3]
          nlinarith
        exact hcmp.trans hmono
      · nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2)
  have hdiv : Tendsto (fun m : ℕ ↦ (-1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [neg_div] using hdiv

end DegreeTwoIdentities

section DegreeTwoTheorems

variable {A : Type*} [CommCStarAlgebra A]

private lemma norm_sq_comm_cstar (x : A) : ‖x ^ 2‖ = ‖x‖ ^ 2 := by
  have h1 : ‖(x ^ 2) * star (x ^ 2)‖ = ‖x ^ 2‖ ^ 2 := by
    rw [CStarRing.norm_self_mul_star, ← sq]
  have h2 : (x ^ 2) * star (x ^ 2) = (x * star x) ^ 2 := by
    simp only [sq, star_mul]; ring
  have h3 : ‖(x * star x) ^ 2‖ = ‖x * star x‖ ^ 2 := by
    have hs : IsSelfAdjoint (x * star x) := IsSelfAdjoint.mul_star_self x
    rw [sq, hs.norm_mul_self, sq]
  rw [h2, h3, CStarRing.norm_self_mul_star, ← sq] at h1
  nlinarith [norm_nonneg (x ^ 2), norm_nonneg x]

/-- **Theorem 2.4 (`\label{CH}`, sharp strong-order form)**: `CStarStrongSmaleConjectureSharp A 2`
holds unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarStrongSmaleSharp_degTwo : CStarStrongSmaleConjectureSharp A 2 := by
  let _ := CStarAlgebra.spectralOrder A
  rw [cstarStrongSmaleConjectureSharp_def]
  intro _ a z _
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨c, ?_, ?_⟩
  · rw [ha_eq]; exact degTwo_critical_point (a 0) (a 1)
  · rw [ha_eq]
    exact le_of_eq (degTwo_order_identity (a 0) (a 1) z)

/-- **Theorem 2.4 (`\label{CH}`, weak strong-order form)**: `CStarStrongSmaleConjectureWeak A 2`
holds unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarStrongSmaleWeak_degTwo : CStarStrongSmaleConjectureWeak A 2 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  rw [cstarStrongSmaleConjectureWeak_def]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarStrongSmaleConjectureSharp_def A 2).mp
    cstarStrongSmaleSharp_degTwo hn a z hz
  refine ⟨w, hw, hle.trans ?_⟩
  have hdiff : (z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w) =
      ((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z) := by
    rw [star_mul]; ring
  rw [hdiff]
  have h0 : 0 ≤ ((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z) :=
    mul_star_self_nonneg _
  have hsmul : (1 / 4 : ℝ) • (((z - w) * factoredPolyDeriv a z) *
      star ((z - w) * factoredPolyDeriv a z)) ≤
      (1 : ℝ) • (((z - w) * factoredPolyDeriv a z) *
      star ((z - w) * factoredPolyDeriv a z)) :=
    smul_le_smul_of_nonneg_right (by norm_num) h0
  convert hsmul using 1
  · rw [show ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) : ℂ) ^ 2 = algebraMap ℝ ℂ (1 / 4 : ℝ) by norm_num,
      algebraMap_smul]
  · simp

/-- **Theorem 2.4 (`\label{CH}`, combined strong-order form)**:
`CStarStrongSmaleConjecture A 2` holds unconditionally over every commutative unital C⋆-algebra
`A`. -/
theorem cstarStrongSmale_degTwo : CStarStrongSmaleConjecture A 2 :=
  (cstarStrongSmaleConjecture_def A 2).mpr (Or.inr cstarStrongSmaleSharp_degTwo)

/-- **Theorem 2.4 (`\label{CH}`, pointwise strong-order form)**:
`CStarStrongSmaleConjecturePointwise A 2` holds unconditionally over every commutative unital
C⋆-algebra `A`. -/
theorem cstarStrongSmalePointwise_degTwo : CStarStrongSmaleConjecturePointwise A 2 :=
  cstarStrongSmaleConjecturePointwise_iff.mpr cstarStrongSmale_degTwo

/-- **Theorem 2.4 (`\label{CH}`, sharp norm form)**: `CStarSmaleConjectureSharp A 2` holds
unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarSmaleSharp_degTwo : CStarSmaleConjectureSharp A 2 := by
  rw [cstarSmaleConjectureSharp_def]
  intro _ a z hz
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨c, ?_, ?_⟩
  · rw [ha_eq]; exact degTwo_critical_point (a 0) (a 1)
  · rw [ha_eq, degTwo_poly_sub_eq_sq, degTwo_deriv_eq, norm_sq_comm_cstar]
    have hzc : z - c ≠ 0 := by
      intro h0
      apply hz
      rw [ha_eq, degTwo_deriv_eq, h0, mul_zero]
    have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
    have h2 : ‖(2 : A) * (z - c)‖ = 2 * ‖z - c‖ := by
      rw [show (2 : A) * (z - c) = (2 : ℂ) • (z - c) by
        rw [Algebra.smul_def, map_ofNat], norm_smul, Complex.norm_ofNat]
    rw [h2]
    have hcalc : ‖z - c‖ ^ 2 / ‖z - c‖ =
        (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * (2 * ‖z - c‖) := by
      field_simp [hnorm_pos.ne']
      norm_num
    exact le_of_eq hcalc

/-- **Theorem 2.4 (`\label{CH}`, sharp norm form via spectral order)**:
`CStarSmaleConjectureSharp A 2` deduced directly from `cstarStrongSmaleSharp_degTwo` using the
spectral partial order `CStarAlgebra.spectralOrder` (mirroring `SMALE.tex:267`). -/
theorem cstarSmaleSharp_degTwo_of_strong : CStarSmaleConjectureSharp A 2 :=
  cstarStrongSmaleSharp_implies_cstarSmaleSharp cstarStrongSmaleSharp_degTwo

/-- **Theorem 2.4 (`\label{CH}`, weak norm form)**: `CStarSmaleConjectureWeak A 2` holds
unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarSmaleWeak_degTwo : CStarSmaleConjectureWeak A 2 :=
  cstarSmaleSharp_implies_cstarSmaleWeak cstarSmaleSharp_degTwo

/-- **Theorem 2.4 (`\label{CH}`, combined form)**: `CStarSmaleConjecture A 2` holds
unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarSmale_degTwo : CStarSmaleConjecture A 2 :=
  (cstarSmaleConjecture_def A 2).mpr (Or.inr cstarSmaleSharp_degTwo)

/-- **Theorem 2.4 (`\label{CH}`, pointwise form)**: `CStarSmaleConjecturePointwise A 2` holds
unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarSmalePointwise_degTwo : CStarSmaleConjecturePointwise A 2 :=
  cstarSmaleConjecturePointwise_iff.mpr cstarSmale_degTwo

/-- **Theorem 2.6**: `CStarHigherOrderSmaleConjecture A 2` holds unconditionally over every
commutative unital C⋆-algebra `A`. -/
theorem cstarHigherOrderSmale_degTwo : CStarHigherOrderSmaleConjecture A 2 := by
  rw [cstarHigherOrderSmaleConjecture_def]
  intro _ a z hz
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨c, ?_, ?_⟩
  · rw [ha_eq]; exact degTwo_critical_point (a 0) (a 1)
  · intro k hk2 hkn
    have hk : k = 2 := by omega
    subst hk
    rw [ha_eq, factoredPolyIterDeriv_two_two, degTwo_poly_sub_eq_sq, degTwo_deriv_eq,
      norm_sq_comm_cstar]
    have hzc : z - c ≠ 0 := by
      intro h0
      apply hz
      rw [ha_eq, degTwo_deriv_eq, h0, mul_zero]
    have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
    have h2 : ‖(2 : A)‖ ≤ 2 := by
      rw [show (2 : A) = (2 : ℂ) • (1 : A) by rw [Algebra.smul_def, mul_one, map_ofNat],
        norm_smul, Complex.norm_ofNat]
      by_cases hnt : Nontrivial A
      · rw [norm_one, mul_one]
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have h1 : (1 : A) = 0 := Subsingleton.elim _ _
        simp [h1]
    have h2zc : ‖(2 : A) * (z - c)‖ = 2 * ‖z - c‖ := by
      rw [show (2 : A) * (z - c) = (2 : ℂ) • (z - c) by
        rw [Algebra.smul_def, map_ofNat], norm_smul, Complex.norm_ofNat]
    rw [h2zc, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    have hnum : (‖(2 : A)‖ / ((Nat.factorial 2 : ℕ) : ℝ)) *
        (‖z - c‖ ^ 2 / (2 * ‖z - c‖) ^ 2) ≤ (2 / 2) * (‖z - c‖ ^ 2 / (4 * ‖z - c‖ ^ 2)) := by
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac]
      have hsq : (2 * ‖z - c‖) ^ 2 = 4 * ‖z - c‖ ^ 2 := by ring
      rw [hsq]
      gcongr
    refine hnum.trans ?_
    have hval : (2 / 2 : ℝ) * (‖z - c‖ ^ 2 / (4 * ‖z - c‖ ^ 2)) = 1 / 4 := by
      field_simp [hnorm_pos.ne']
    rw [hval]
    norm_num

/-- **Theorem 3.3 (strong-order form)**: `CStarStrongDubininSugawaConjecture A 2` holds
unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarStrongDubininSugawa_degTwo : CStarStrongDubininSugawaConjecture A 2 := by
  let _ := CStarAlgebra.spectralOrder A
  rw [cstarStrongDubininSugawaConjecture_def]
  intro _ a z _
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨c, ?_, ?_⟩
  · rw [ha_eq]; exact degTwo_critical_point (a 0) (a 1)
  · rw [ha_eq]
    have hid := (degTwo_order_identity (a 0) (a 1) z).symm
    have hnum1 : ((((2 : ℝ) - 1) / (2 : ℝ)) ^ 2 : ℂ) = ((((2 : ℕ) : ℝ) ^ 2 : ℂ)⁻¹) := by norm_num
    rw [← hnum1]
    exact le_of_eq hid

/-- **Theorem 3.3 (norm form)**: `CStarDubininSugawaConjecture A 2` holds unconditionally over every
commutative unital C⋆-algebra `A`. Proved directly via normality `‖(z - c)^2‖ = ‖z - c‖^2` rather
than via `CStarStrongDubininSugawaConjecture`, since the strong form does not imply the norm form
in general (see `Counterexamples` and the `README.md` formalization notes). -/
theorem cstarDubininSugawa_degTwo : CStarDubininSugawaConjecture A 2 := by
  rw [cstarDubininSugawaConjecture_def]
  intro _ a z hz
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨c, ?_, ?_⟩
  · rw [ha_eq]; exact degTwo_critical_point (a 0) (a 1)
  · rw [ha_eq, degTwo_poly_sub_eq_sq, degTwo_deriv_eq, norm_sq_comm_cstar]
    have hzc : z - c ≠ 0 := by
      intro h0
      apply hz
      rw [ha_eq, degTwo_deriv_eq, h0, mul_zero]
    have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
    have h2zc : ‖(2 : A) * (z - c)‖ = 2 * ‖z - c‖ := by
      rw [show (2 : A) * (z - c) = (2 : ℂ) • (z - c) by
        rw [Algebra.smul_def, map_ofNat], norm_smul, Complex.norm_ofNat]
    rw [h2zc]
    have heq : 2 * ‖z - c‖ / (2 : ℝ) = ‖z - c‖ ^ 2 / ‖z - c‖ := by
      field_simp [hnorm_pos.ne']
    exact le_of_eq heq

/-- **Degree-2 C⋆-algebraic Dynamics**: `CStarMilesLeightonPilgrimConjecture A 2` holds
unconditionally over every commutative unital C⋆-algebra `A`. -/
theorem cstarMilesLeightonPilgrim_degTwo : CStarMilesLeightonPilgrimConjecture A 2 := by
  rw [cstarMilesLeightonPilgrimConjecture_def]
  intro _ a hp0 hp1
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  have hprod : a 0 * a 1 = 0 := by
    have h := hp0
    rw [ha_eq, factoredPoly_two, zero_sub, zero_sub] at h
    simpa [neg_mul_neg] using h
  have hsum : a 0 + a 1 = -1 := by
    have h := hp1
    rw [ha_eq, factoredPolyDeriv_two, mul_zero, zero_sub] at h
    exact neg_eq_iff_eq_neg.mp h
  have hpoly : ∀ z : A, factoredPoly a z = z ^ 2 + z := by
    intro z
    rw [ha_eq, factoredPoly_two]
    calc (z - a 0) * (z - a 1)
        = z ^ 2 - (a 0 + a 1) * z + a 0 * a 1 := by ring
      _ = z ^ 2 - (-1) * z + 0 := by rw [hsum, hprod]
      _ = z ^ 2 + z := by ring
  let w : A := ((-1 / 2 : ℂ)) • (1 : A)
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [ha_eq, factoredPolyDeriv_two, hsum]
    dsimp [w]
    rw [Algebra.smul_def, mul_one, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
    have h2 : (2 : ℂ) * (-1 / 2 : ℂ) = -1 := by norm_num
    rw [h2, map_neg, map_one, sub_self]
  · rw [hpoly w]
    by_cases hnt : Nontrivial A
    · have h1norm : ‖(1 : A)‖ = 1 := norm_one
      have hw_val : w = ((-1 / 2 : ℂ)) • (1 : A) := rfl
      have hpw_val : w ^ 2 + w = ((-1 / 4 : ℂ)) • (1 : A) := by
        dsimp [w]
        rw [smul_pow, one_pow, ← add_smul]
        norm_num
      rw [hpw_val, hw_val, norm_smul, norm_smul, h1norm, mul_one, mul_one]
      norm_num
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hw0 : w = 0 := Subsingleton.elim _ _
      simp [hw0]
  · have hiter : ∀ m : ℕ, (factoredPoly a)^[m] w =
        (((fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ) • (1 : A) := by
      intro m
      induction m with
      | zero => simp [w]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hpoly, Function.iterate_succ_apply']
        simp only [smul_pow, one_pow, Complex.ofReal_add, Complex.ofReal_pow, ← add_smul]
    have htend_c : Tendsto (fun m : ℕ ↦
        ((((fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ) • (1 : A))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          (((fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp quad_iter_tendsto_zero
      simpa using h1.smul_const (1 : A)
    exact htend_c.congr fun m ↦ (hiter m).symm

end DegreeTwoTheorems

section BanachDegreeTwoTheorems

/-- **Remark 3.4(i) (sharp norm form)**: `BanachSmaleConjectureSharp A 2` holds unconditionally
over every unital commutative complex Banach algebra `A` satisfying `‖1‖ = 1`. -/
@[nolint unusedArguments]
theorem banachSmaleSharp_degTwo {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] : BanachSmaleConjectureSharp A 2 := by
  rw [banachSmaleConjectureSharp_def]
  intro _ a z hz
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨c, ?_, ?_⟩
  · rw [ha_eq]; exact degTwo_critical_point (a 0) (a 1)
  · rw [ha_eq] at hz ⊢
    exact degTwo_norm_ratio_le_half (a 0) (a 1) z hz

/-- **Remark 3.4(i) (weak norm form)**: `BanachSmaleConjectureWeak A 2` holds unconditionally
over every unital commutative complex Banach algebra `A` satisfying `‖1‖ = 1`. -/
theorem banachSmaleWeak_degTwo {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] : BanachSmaleConjectureWeak A 2 :=
  banachSmaleSharp_implies_banachSmaleWeak (banachSmaleSharp_degTwo (A := A))

/-- **Remark 3.4(i) (combined form)**: `BanachSmaleConjecture A 2` holds unconditionally
over every unital commutative complex Banach algebra `A` satisfying `‖1‖ = 1`. -/
theorem banachSmale_degTwo {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] : BanachSmaleConjecture A 2 :=
  (banachSmaleConjecture_def A 2).mpr (Or.inr (banachSmaleSharp_degTwo (A := A)))

/-- **Remark 3.4(i) (pointwise form)**: `BanachSmaleConjecturePointwise A 2` holds unconditionally
over every unital commutative complex Banach algebra `A` satisfying `‖1‖ = 1`. -/
theorem banachSmalePointwise_degTwo {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] : BanachSmaleConjecturePointwise A 2 :=
  banachSmaleConjecturePointwise_iff.mpr (banachSmale_degTwo (A := A))

/-- **Remark 3.4(i) (higher-order form)**: `BanachHigherOrderSmaleConjecture A 2` holds
unconditionally over every unital commutative complex Banach algebra `A` satisfying `‖1‖ = 1`. -/
theorem banachHigherOrderSmale_degTwo {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] : BanachHigherOrderSmaleConjecture A 2 := by
  rw [banachHigherOrderSmaleConjecture_def]
  intro hn a z hz
  obtain ⟨w, hw, hsharp⟩ :=
    (banachSmaleConjectureSharp_def A 2).mp (banachSmaleSharp_degTwo (A := A)) hn a z hz
  refine ⟨w, hw, ?_⟩
  intro k hk2 hkn
  have hk : k = 2 := by omega
  subst hk
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  let c : A := ((1 / 2 : ℂ)) • (a 0 + a 1)
  have hw_eq : w = c := by
    have hw' := hw
    rw [ha_eq, factoredPolyDeriv_two] at hw'
    have h2w : (2 : A) * w = a 0 + a 1 := sub_eq_zero.mp hw'
    calc w = ((1 / 2 : ℂ)) • ((2 : A) * w) := by
          rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul,
            show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one, one_mul]
      _ = c := by dsimp [c]; rw [h2w]
  rw [ha_eq] at hz hsharp ⊢
  rw [hw_eq] at hsharp ⊢
  rw [factoredPolyIterDeriv_two_two]
  rw [degTwo_deriv_eq] at hz hsharp ⊢
  have hzc : z - c ≠ 0 := by
    intro h0
    apply hz
    rw [h0, mul_zero]
  have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
  have h2 : ‖(2 : A)‖ = 2 := by
    rw [show (2 : A) = (2 : ℂ) • (1 : A) by rw [Algebra.smul_def, mul_one, map_ofNat],
      norm_smul, Complex.norm_ofNat, norm_one, mul_one]
  have h2zc : ‖(2 : A) * (z - c)‖ = 2 * ‖z - c‖ := by
    rw [show (2 : A) * (z - c) = (2 : ℂ) • (z - c) by
      rw [Algebra.smul_def, map_ofNat], norm_smul, Complex.norm_ofNat]
  rw [h2zc] at hsharp
  have hpoly_le : ‖factoredPoly ![a 0, a 1] z - factoredPoly ![a 0, a 1] c‖ ≤
      ‖z - c‖ ^ 2 := by
    have hmul := (div_le_iff₀ hnorm_pos).mp hsharp
    calc ‖factoredPoly ![a 0, a 1] z - factoredPoly ![a 0, a 1] c‖
        ≤ ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * (2 * ‖z - c‖)) * ‖z - c‖ := hmul
      _ = ‖z - c‖ ^ 2 := by norm_num; ring
  rw [h2, h2zc, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
  have hnum : (2 / ((Nat.factorial 2 : ℕ) : ℝ)) *
      (‖factoredPoly ![a 0, a 1] z - factoredPoly ![a 0, a 1] c‖ / (2 * ‖z - c‖) ^ 2) ≤
      (2 / 2) * (‖z - c‖ ^ 2 / (4 * ‖z - c‖ ^ 2)) := by
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac]
    have hsq : (2 * ‖z - c‖) ^ 2 = 4 * ‖z - c‖ ^ 2 := by ring
    rw [hsq]
    gcongr
  refine hnum.trans ?_
  have hval : (2 / 2 : ℝ) * (‖z - c‖ ^ 2 / (4 * ‖z - c‖ ^ 2)) = 1 / 4 := by
    field_simp [hnorm_pos.ne']
  rw [hval]
  norm_num

/-- **Remark 3.4(i) (degree-2 dynamics)**: `BanachMilesLeightonPilgrimConjecture A 2` holds
unconditionally over every unital commutative complex Banach algebra `A` satisfying `‖1‖ = 1`. -/
theorem banachMilesLeightonPilgrim_degTwo {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] : BanachMilesLeightonPilgrimConjecture A 2 := by
  rw [banachMilesLeightonPilgrimConjecture_def]
  intro hn a hp0 hp1
  have h1_ne : (1 : A) ≠ 0 := by
    intro h
    have hnorm : ‖(1 : A)‖ = 1 := norm_one
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hz0 : factoredPolyDeriv a 0 ≠ 0 := by
    rw [hp1]
    exact h1_ne
  obtain ⟨w, hw, hsharp⟩ :=
    (banachSmaleConjectureSharp_def A 2).mp (banachSmaleSharp_degTwo (A := A)) hn a 0 hz0
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  have hprod : a 0 * a 1 = 0 := by
    have h := hp0
    rw [ha_eq, factoredPoly_two, zero_sub, zero_sub] at h
    simpa [neg_mul_neg] using h
  have hsum : a 0 + a 1 = -1 := by
    have h := hp1
    rw [ha_eq, factoredPolyDeriv_two, mul_zero, zero_sub] at h
    exact neg_eq_iff_eq_neg.mp h
  have hpoly : ∀ z : A, factoredPoly a z = z ^ 2 + z := by
    intro z
    rw [ha_eq, factoredPoly_two]
    calc (z - a 0) * (z - a 1)
        = z ^ 2 - (a 0 + a 1) * z + a 0 * a 1 := by ring
      _ = z ^ 2 - (-1) * z + 0 := by rw [hsum, hprod]
      _ = z ^ 2 + z := by ring
  have hw_eq : w = ((-1 / 2 : ℂ)) • (1 : A) := by
    have hw' := hw
    rw [ha_eq, factoredPolyDeriv_two, hsum] at hw'
    have h2w : (2 : A) * w = -1 := sub_eq_zero.mp hw'
    calc w = ((1 / 2 : ℂ)) • ((2 : A) * w) := by
          rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul,
            show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one, one_mul]
      _ = ((1 / 2 : ℂ)) • (-1 : A) := by rw [h2w]
      _ = ((-1 / 2 : ℂ)) • (1 : A) := by
          rw [smul_neg, ← neg_smul]
          congr 1
          norm_num
  refine ⟨w, hw, ?_, ?_⟩
  · rw [hp0, hp1, zero_sub, zero_sub, norm_neg, norm_neg, norm_one] at hsharp
    exact hsharp.trans (by norm_num)
  · have hiter : ∀ m : ℕ, (factoredPoly a)^[m] w =
        (((fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ) • (1 : A) := by
      intro m
      induction m with
      | zero => simp [hw_eq]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hpoly, Function.iterate_succ_apply']
        simp only [smul_pow, one_pow, Complex.ofReal_add, Complex.ofReal_pow, ← add_smul]
    have htend_c : Tendsto (fun m : ℕ ↦
        ((((fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ) • (1 : A))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          (((fun z : ℝ ↦ z ^ 2 + z)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp quad_iter_tendsto_zero
      simpa using h1.smul_const (1 : A)
    exact htend_c.congr fun m ↦ (hiter m).symm

end BanachDegreeTwoTheorems

end Papers.arxiv_2206_08154
