module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02826.FejerRiesz
public import Papers.arxiv_2206_02826.OperatorQSP
public import Papers.arxiv_2206_02826.StandardQSP

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Standard-QSP Two-Ancilla Approach for Real Fourier Series (Appendix A, Lemma 5 `fourier2`)

This module completes Appendix A (`app:proofFourier`, `main.tex:624-718`) of de Lima Silva,
Borges, and Aolita, *"Fourier-based quantum signal processing"* (`arXiv:2206.02826`):

- Real-target QSP achievability (`stdQSP_achievability_real`, Eqs. `achievabilityCond1`–
  `achievabilityCond2`, `main.tex:624-635`) via Chebyshev polynomials and real-even Fejér–Riesz
  factorization (`real_fejer_riesz_cosine_sine`).
- Two-ancilla circuit on $\mathbb{H}_{\mathcal{S}} \otimes \mathbb{H}_{\mathcal{A}_O}
  \otimes \mathbb{H}_{\mathcal{A}_P}$ (`ι × (Fin 2 × Fin 2)`): $O'$, $\mathcal{V}_\phi$,
  $\bar{\mathcal{V}}_\phi$, $W_{\text{in}}$ (Eq. `eq:WinRT2`), $W_{\text{out}}$
  (Eq. `eq:WoutRT2`), $V_{\phi_k}$ (Eq. `eq:vphiRT2`), $\bar{V}_{\phi_k}$ (Eq. `eq:vphibarRT2`),
  and $\boldsymbol{V}_{\boldsymbol{\phi}}$.
- **Lemma 5** (`fourier2`, `main.tex:666-718`): perfect $(1/2)$-block-encoding of
  $\tilde{g}_q[Ht]$ (equivalently perfect block-encoding of $\frac{1}{2}\tilde{g}_q[Ht]$) at
  ancilla state $|0\rangle|0\rangle$.
-/

public section

namespace Papers.arxiv_2206_02826

open scoped BigOperators Matrix ComplexConjugate Kronecker Polynomial

/-! ### Part 1: Real-target QSP achievability via Chebyshev & Fejér–Riesz (`main.tex:624-635`) -/

private lemma chebyshev_T_nat_parity (m : ℕ) :
    HasPolyParity m ((Polynomial.Chebyshev.T ℝ (m : ℤ)).map Complex.ofRealHom) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [hasPolyParity_iff]
    match m with
    | 0 =>
      intro k hk
      simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.map_one,
        Polynomial.coeff_one]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    | 1 =>
      intro k hk
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.map_X, Polynomial.coeff_X]
      have hk1 : k ≠ 1 := by omega
      simp [hk1.symm]
    | m + 2 =>
      intro k hk
      have hrec : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (m : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, Polynomial.coeff_sub, mul_assoc]
      have h2 : (2 * (Polynomial.X * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).map
          Complex.ofRealHom)).coeff k = 0 := by
        rw [Polynomial.coeff_ofNat_mul]
        cases k with
        | zero => simp
        | succ k' =>
          rw [Polynomial.coeff_X_mul, (hasPolyParity_iff _ _).mp (ih (m + 1) (by omega)) k'
            (by omega), mul_zero]
      have h0 : ((Polynomial.Chebyshev.T ℝ (m : ℤ)).map Complex.ofRealHom).coeff k = 0 :=
        (hasPolyParity_iff _ _).mp (ih m (by omega)) k (by omega)
      rw [h2, h0, sub_self]

private lemma chebyshev_U_nat_parity (m : ℕ) :
    HasPolyParity m ((Polynomial.Chebyshev.U ℝ (m : ℤ)).map Complex.ofRealHom) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [hasPolyParity_iff]
    match m with
    | 0 =>
      intro k hk
      simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.map_one,
        Polynomial.coeff_one]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    | 1 =>
      intro k hk
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.map_mul,
        Polynomial.map_ofNat, Polynomial.map_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
      have hk1 : k ≠ 1 := by omega
      simp [hk1.symm]
    | m + 2 =>
      intro k hk
      have hrec : Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (m : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, Polynomial.coeff_sub, mul_assoc]
      have h2 : (2 * (Polynomial.X * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).map
          Complex.ofRealHom)).coeff k = 0 := by
        rw [Polynomial.coeff_ofNat_mul]
        cases k with
        | zero => simp
        | succ k' =>
          rw [Polynomial.coeff_X_mul, (hasPolyParity_iff _ _).mp (ih (m + 1) (by omega)) k'
            (by omega), mul_zero]
      have h0 : ((Polynomial.Chebyshev.U ℝ (m : ℤ)).map Complex.ofRealHom).coeff k = 0 :=
        (hasPolyParity_iff _ _).mp (ih m (by omega)) k (by omega)
      rw [h2, h0, sub_self]

private lemma eval_map_ofRealHom (P : ℝ[X]) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Complex.ofRealHom_eq_coe,
      Complex.ofReal_mul, Complex.ofReal_pow]

private lemma cosPoly_real_props (d : ℕ) (b : Fin (d + 1) → ℝ) :
    let P : ℂ[X] := ∑ k : Fin (d + 1),
      Polynomial.C (b k : ℂ) * (Polynomial.Chebyshev.T ℝ (2 * (k : ℕ) : ℤ)).map Complex.ofRealHom
    P.natDegree ≤ 2 * d ∧
    HasPolyParity (2 * d) P ∧
    (∀ x : ℝ, P.eval (Real.cos x : ℂ) =
      ((∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x) : ℝ) : ℂ)) := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeff_eq_zero fun j hj ↦ ?_
    change (Polynomial.lcoeff ℂ j) P = 0
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hdeg :
        ((Polynomial.Chebyshev.T ℝ (2 * (k : ℕ) : ℤ)).map Complex.ofRealHom).natDegree ≤
        2 * d := by
      refine Polynomial.natDegree_map_le.trans ?_
      rw [Polynomial.Chebyshev.natDegree_T]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
  · rw [hasPolyParity_iff]
    intro j hj
    change (Polynomial.lcoeff ℂ j) P = 0
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hnat : ((2 * (k : ℕ) : ℕ) : ℤ) = 2 * (k : ℕ) := by push_cast; rfl
    rw [← hnat, (hasPolyParity_iff _ _).mp (chebyshev_T_nat_parity (2 * (k : ℕ))) j (by omega),
      mul_zero]
  · intro x
    change (Polynomial.evalRingHom (Real.cos x : ℂ)) P = _
    dsimp only [P]
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      eval_map_ofRealHom, Complex.ofReal_mul]
    congr 1
    have hT := Polynomial.Chebyshev.T_real_cos (n := (2 * (k : ℕ) : ℤ)) (θ := x)
    rw [hT]; push_cast; rfl

private lemma sinPoly_real_props (d : ℕ) (c : Fin d → ℝ) :
    let Q : ℂ[X] := ∑ k : Fin d,
      Polynomial.C (c k : ℂ) *
        (Polynomial.Chebyshev.U ℝ (2 * (k : ℕ) + 1 : ℤ)).map Complex.ofRealHom
    (d = 0 → Q = 0) ∧
    (1 ≤ d → Q.natDegree ≤ 2 * d - 1 ∧ HasPolyParity (2 * d - 1) Q) ∧
    (∀ x : ℝ, (Real.sin x : ℂ) * Q.eval (Real.cos x : ℂ) =
      ((∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x) : ℝ) : ℂ)) := by
  intro Q
  refine ⟨fun hd ↦ by subst hd; simp [Q], fun hd ↦ ⟨?_, ?_⟩, ?_⟩
  · refine poly_natDegree_le_of_coeff_eq_zero fun j hj ↦ ?_
    change (Polynomial.lcoeff ℂ j) Q = 0
    dsimp only [Q]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hdeg :
        ((Polynomial.Chebyshev.U ℝ (2 * (k : ℕ) + 1 : ℤ)).map Complex.ofRealHom).natDegree ≤
        2 * d - 1 := by
      refine Polynomial.natDegree_map_le.trans ?_
      have hnat : ((2 * (k : ℕ) + 1 : ℕ) : ℤ) = 2 * (k : ℕ) + 1 := by push_cast; rfl
      rw [← hnat, Polynomial.Chebyshev.natDegree_U_natCast]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
  · rw [hasPolyParity_iff]
    intro j hj
    change (Polynomial.lcoeff ℂ j) Q = 0
    dsimp only [Q]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hnat : ((2 * (k : ℕ) + 1 : ℕ) : ℤ) = 2 * (k : ℕ) + 1 := by push_cast; rfl
    rw [← hnat, (hasPolyParity_iff _ _).mp (chebyshev_U_nat_parity (2 * (k : ℕ) + 1)) j (by omega),
      mul_zero]
  · intro x
    change (Real.sin x : ℂ) * (Polynomial.evalRingHom (Real.cos x : ℂ)) Q = _
    dsimp only [Q]
    rw [map_sum, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      eval_map_ofRealHom, Complex.ofReal_mul]
    have hU := Polynomial.Chebyshev.U_real_cos (n := (2 * (k : ℕ) + 1 : ℤ)) (θ := x)
    rw [mul_left_comm, ← Complex.ofReal_mul, mul_comm (Real.sin x), hU]
    congr 3; push_cast; ring

private lemma sum_Icc_erase_zero {α : Type*} [AddCommMonoid α] (d : ℕ) (f : ℤ → α) :
    ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f m =
      f 0 + ∑ k : Fin d, (f ((k : ℕ) + 1 : ℤ) + f (-((k : ℕ) + 1 : ℤ))) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0_mem]
  congr 1
  have herase : (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0 =
      Finset.univ.image (fun k : Fin d ↦ ((k : ℕ) + 1 : ℤ)) ∪
      Finset.univ.image (fun k : Fin d ↦ -((k : ℕ) + 1 : ℤ)) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm0, hlo, hhi⟩
      rcases lt_or_gt_of_ne hm0 with hneg | hpos
      · right; exact ⟨⟨m.natAbs - 1, by omega⟩, by dsimp; omega⟩
      · left; exact ⟨⟨m.natAbs - 1, by omega⟩, by dsimp; omega⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> omega
  have hdisj : Disjoint
      (Finset.univ.image (fun k : Fin d ↦ ((k : ℕ) + 1 : ℤ)))
      (Finset.univ.image (fun k : Fin d ↦ -((k : ℕ) + 1 : ℤ))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hm1
    obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hm2
    omega
  rw [herase, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by ext; omega),
    Finset.sum_image (fun a _ b _ h ↦ by ext; omega),
    ← Finset.sum_add_distrib]

private lemma trig_sq_complement_real_even (d : ℕ) (b : Fin (d + 1) → ℝ) (c : Fin d → ℝ)
    (hbound : ∀ x : ℝ, (∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
      (∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 ≤ 1) :
    ∃ (rCos : Fin (d + 1) → ℝ) (rSin : Fin d → ℝ), ∀ x : ℝ,
      (∑ k : Fin (d + 1), rCos k * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
        (∑ k : Fin d, rSin k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 =
      1 - (∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ^ 2 -
        (∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 := by
  let bHat : ℤ → ℝ := fun m ↦
    if m = 0 then b 0
    else if h : 1 ≤ m.natAbs ∧ m.natAbs ≤ d then b ⟨m.natAbs, by omega⟩ / 2
    else 0
  let cHat : ℤ → ℝ := fun m ↦
    if h : 1 ≤ m.natAbs ∧ m.natAbs ≤ d then
      (if 0 < m then -(c ⟨m.natAbs - 1, by omega⟩ / 2) else c ⟨m.natAbs - 1, by omega⟩ / 2)
    else 0
  have hbHat_even : ∀ m : ℤ, bHat (-m) = bHat m := fun m ↦ by simp [bHat]
  have hcHat_odd : ∀ m : ℤ, cHat (-m) = -cHat m := by
    intro m
    dsimp only [cHat]
    simp only [Int.natAbs_neg]
    split_ifs with h1 h2 h3
    · omega
    · ring
    · ring
    · have : m = 0 := by omega
      subst this; simp at h1
    · ring
  have hB_exp : ∀ y : ℝ,
      ((∑ k : Fin (d + 1), b k * Real.cos ((k : ℕ) * y) : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (bHat m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y : ℂ)) := by
    intro y
    rw [sum_Icc_erase_zero, Fin.sum_univ_succ, Complex.ofReal_add, Complex.ofReal_mul,
      Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one,
      Complex.ofReal_sum]
    congr 1
    · simp [bHat]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (1 : ℕ) ≤ ((k : ℕ) + 1 : ℤ).natAbs ∧ ((k : ℕ) + 1 : ℤ).natAbs ≤ d := by omega
      have hne0 : ((k : ℕ) + 1 : ℤ) ≠ 0 := by omega
      have hbpos : bHat ((k : ℕ) + 1 : ℤ) = b k.succ / 2 := by
        simp only [bHat, hne0, ↓reduceIte, hk1]
        congr 2
      have hbneg : bHat (-((k : ℕ) + 1 : ℤ)) = b k.succ / 2 := by rw [hbHat_even, hbpos]
      rw [hbpos, hbneg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      simp only [Fin.val_succ]
      push_cast
      have h1 : Complex.I * (((k : ℂ) + 1)) * (y : ℂ) = (((k : ℂ) + 1) * (y : ℂ)) * Complex.I := by
        ring
      have h2 : Complex.I * -((k : ℂ) + 1) * (y : ℂ) =
          -((((k : ℂ) + 1) * (y : ℂ)) * Complex.I) := by ring
      rw [h1, h2, neg_mul]; ring
  have hS_exp : ∀ y : ℝ,
      ((∑ k : Fin d, c k * Real.sin (((k : ℕ) + 1) * y) : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (Complex.I * (cHat m : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (y : ℂ)) := by
    intro y
    rw [sum_Icc_erase_zero, Complex.ofReal_sum]
    have hc0 : cHat 0 = 0 := by simp [cHat]
    rw [hc0, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (1 : ℕ) ≤ ((k : ℕ) + 1 : ℤ).natAbs ∧ ((k : ℕ) + 1 : ℤ).natAbs ≤ d := by omega
    have hpos : (0 : ℤ) < ((k : ℕ) + 1 : ℤ) := by omega
    have hcpos : cHat ((k : ℕ) + 1 : ℤ) = -(c k / 2) := by
      simp only [cHat, hk1, hpos, ↓reduceIte]
      congr 2
    have hcneg : cHat (-((k : ℕ) + 1 : ℤ)) = c k / 2 := by rw [hcHat_odd, hcpos, neg_neg]
    rw [hcpos, hcneg, Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
    push_cast
    have h1 : Complex.I * (((k : ℂ) + 1)) * (y : ℂ) = (((k : ℂ) + 1) * (y : ℂ)) * Complex.I := by
      ring
    have h2 : Complex.I * -((k : ℂ) + 1) * (y : ℂ) =
        -((((k : ℂ) + 1) * (y : ℂ)) * Complex.I) := by ring
    rw [h1, h2, neg_mul]; ring
  let a : ℤ → ℝ := fun k ↦
    (if k = 0 then (1 : ℝ) else 0) -
      (∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then bHat l * bHat (k - l) else 0) +
      (∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then cHat l * cHat (k - l) else 0)
  have ha_even : ∀ k : ℤ, a (-k) = a k := by
    intro k
    dsimp only [a]
    have h0 : (if -k = 0 then (1 : ℝ) else 0) = if k = 0 then 1 else 0 := by simp [neg_eq_zero]
    have h1 : (∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          if -(d : ℤ) ≤ -k - l ∧ -k - l ≤ (d : ℤ) then bHat l * bHat (-k - l) else 0) =
        ∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then bHat l * bHat (k - l) else 0 := by
      refine Finset.sum_bij (fun l _ ↦ -l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro _ _ _ _ h; omega
      · intro l hl; exact ⟨-l, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega), neg_neg l⟩
      · intro l _
        have hcond : (-(d : ℤ) ≤ -k - l ∧ -k - l ≤ (d : ℤ)) ↔
            (-(d : ℤ) ≤ k - -l ∧ k - -l ≤ (d : ℤ)) := by omega
        simp only [hcond, hbHat_even]
        have heq : -k - l = -(k - -l) := by ring
        rw [heq, hbHat_even]
    have h2 : (∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          if -(d : ℤ) ≤ -k - l ∧ -k - l ≤ (d : ℤ) then cHat l * cHat (-k - l) else 0) =
        ∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then cHat l * cHat (k - l) else 0 := by
      refine Finset.sum_bij (fun l _ ↦ -l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro _ _ _ _ h; omega
      · intro l hl; exact ⟨-l, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega), neg_neg l⟩
      · intro l _
        have hcond : (-(d : ℤ) ≤ -k - l ∧ -k - l ≤ (d : ℤ)) ↔
            (-(d : ℤ) ≤ k - -l ∧ k - -l ≤ (d : ℤ)) := by omega
        simp only [hcond, hcHat_odd]
        have heq : -k - l = -(k - -l) := by ring
        rw [heq, hcHat_odd]; simp
    rw [h0, h1, h2]
  have hconv : ∀ (f : ℤ → ℝ) (y : ℝ),
      ((∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (f m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y : ℂ))) ^ 2) =
        ∑ k ∈ Finset.Icc (-(2 * (d : ℤ))) (2 * (d : ℤ)),
          ((∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then f l * f (k - l) else 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) := by
    intro f y
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hite : ∀ k : ℤ,
        ((if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then f l * f (k - l) else 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) =
        if -(d : ℤ) ≤ k - l ∧ k - l ≤ (d : ℤ) then
          ((f l * f (k - l) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))
        else 0 := fun k ↦ by split_ifs <;> simp
    simp only [hite]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ l + m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      exact ⟨k - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _
      simp only [add_sub_cancel_left, Complex.ofReal_mul]
      rw [show (f l : ℂ) * Complex.exp (Complex.I * ↑l * ↑y) *
          ((f m : ℂ) * Complex.exp (Complex.I * ↑m * ↑y)) =
        (f l : ℂ) * (f m : ℂ) * (Complex.exp (Complex.I * ↑l * ↑y) *
          Complex.exp (Complex.I * ↑m * ↑y)) by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
  have ha_eval : ∀ y : ℝ,
      ∑ k ∈ Finset.Icc (-(2 * (d : ℤ))) (2 * (d : ℤ)),
        (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) =
      ((1 - (∑ k : Fin (d + 1), b k * Real.cos ((k : ℕ) * y)) ^ 2 -
        (∑ k : Fin d, c k * Real.sin (((k : ℕ) + 1) * y)) ^ 2 : ℝ) : ℂ) := by
    intro y
    have h1 : ∑ k ∈ Finset.Icc (-(2 * (d : ℤ))) (2 * (d : ℤ)),
        ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) = 1 := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
    have hSsq : ((∑ k : Fin d, c k * Real.sin (((k : ℕ) + 1) * y) : ℝ) : ℂ) ^ 2 =
        -(∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (cHat m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y : ℂ))) ^ 2 := by
      rw [hS_exp y]
      have hfac : (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          Complex.I * (cHat m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y : ℂ))) =
          Complex.I * ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            (cHat m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hfac, mul_pow, Complex.I_sq]; ring
    conv_lhs =>
      simp only [a, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, ← hconv bHat y, ← hconv cHat y,
        ← hB_exp y]
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_pow, hSsq]
    ring
  have ha_nonneg : ∀ y : ℝ,
      0 ≤ (∑ k ∈ Finset.Icc (-(2 * (d : ℤ))) (2 * (d : ℤ)),
        (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))).re := by
    intro y
    rw [ha_eval y, Complex.ofReal_re]
    have hb := hbound (y / 2)
    have h1 : ∀ k : Fin (d + 1), 2 * ((k : ℕ) : ℝ) * (y / 2) = (k : ℕ) * y := fun _ ↦ by ring
    have h2 : ∀ k : Fin d, 2 * (((k : ℕ) : ℝ) + 1) * (y / 2) = ((k : ℕ) + 1) * y := fun _ ↦ by ring
    simp only [h1, h2] at hb
    linarith
  obtain ⟨r, hr⟩ := real_fejer_riesz_cosine_sine d a ha_even ha_nonneg
  let rCos : Fin (d + 1) → ℝ := fun k ↦
    if (k : ℕ) = 0 then r 0 else r (k : ℤ) + r (-(k : ℤ))
  let rSin : Fin d → ℝ := fun k ↦
    r ((k : ℕ) + 1 : ℤ) - r (-((k : ℕ) + 1 : ℤ))
  refine ⟨rCos, rSin, fun x ↦ ?_⟩
  have hcos_eq : (∑ k : Fin (d + 1), rCos k * Real.cos (2 * (k : ℕ) * x)) =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), r m * Real.cos ((m : ℝ) * (2 * x)) := by
    rw [sum_Icc_erase_zero, Fin.sum_univ_succ]
    congr 1
    · simp [rCos]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [rCos, Fin.val_succ, show (k : ℕ) + 1 ≠ 0 by omega, ↓reduceIte,
        Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul, Real.cos_neg]
      have harg : 2 * (((k : ℕ) + 1 : ℕ) : ℝ) * x = (((k : ℕ) : ℝ) + 1) * (2 * x) := by
        push_cast; ring
      have hcast : (((k : ℕ) + 1 : ℕ) : ℤ) = ((k : ℕ) + 1 : ℤ) := by push_cast; rfl
      rw [hcast, harg]; ring
  have hsin_eq : (∑ k : Fin d, rSin k * Real.sin (2 * ((k : ℕ) + 1) * x)) =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), r m * Real.sin ((m : ℝ) * (2 * x)) := by
    rw [sum_Icc_erase_zero]
    simp only [Int.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [rSin, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul,
      Real.sin_neg]
    have harg : 2 * (((k : ℕ) : ℝ) + 1) * x = (((k : ℕ) : ℝ) + 1) * (2 * x) := by ring
    rw [harg]; ring
  rw [hcos_eq, hsin_eq, hr (2 * x), ha_eval (2 * x), Complex.ofReal_re]
  have h1 : ∀ k : Fin (d + 1), ((k : ℕ) : ℝ) * (2 * x) = 2 * (k : ℕ) * x := fun _ ↦ by ring
  have h2 : ∀ k : Fin d, (((k : ℕ) : ℝ) + 1) * (2 * x) = 2 * ((k : ℕ) + 1) * x := fun _ ↦ by ring
  simp only [h1, h2]

/-- **Standard QSP real-target achievability** (Appendix A, Eqs. `achievabilityCond1`–
`achievabilityCond2`, `main.tex:624-635`):
Given any real cosine series $\mathscr{B}(x) = \sum_{k=0}^{d} b_k \cos(2kx)$ and sine series
$\sin x \, \mathscr{D}(x) = \sum_{k=1}^{d} d_k \sin(2kx)$ with
$\mathscr{B}(x)^2 + (\sin x \, \mathscr{D}(x))^2 \le 1$ for all $x \in \mathbb{R}$,
there exist:
1. A pulse sequence $\boldsymbol{\phi}_{\mathrm{re}} \in \mathbb{R}^{2d+1}$ realizing
   $\mathrm{Re}[B(\cos x)] = \mathscr{B}(x)$ and $\mathrm{Re}[\sin x \, D(\cos x)] =
   \sin x \, \mathscr{D}(x)$;
2. A pulse sequence $\boldsymbol{\phi}_{\mathrm{im}} \in \mathbb{R}^{2d+1}$ realizing
   $\mathrm{Im}[B(\cos x)] = \mathscr{B}(x)$ and $-\mathrm{Im}[\sin x \, D(\cos x)] =
   \sin x \, \mathscr{D}(x)$. -/
theorem stdQSP_achievability_real (d : ℕ) (b : Fin (d + 1) → ℝ) (c : Fin d → ℝ)
    (hbound : ∀ x : ℝ, (∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
      (∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 ≤ 1) :
    (∃ (φ : Fin (2 * d + 1) → ℝ) (B D : ℂ[X]),
      (∀ x : ℝ, stdQSPSeq x d φ = qspPolyMatrix B D x) ∧
      (∀ x : ℝ, (B.eval (Real.cos x : ℂ)).re =
        ∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ∧
      (∀ x : ℝ, ((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).re =
        ∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x))) ∧
    (∃ (φ : Fin (2 * d + 1) → ℝ) (B D : ℂ[X]),
      (∀ x : ℝ, stdQSPSeq x d φ = qspPolyMatrix B D x) ∧
      (∀ x : ℝ, (B.eval (Real.cos x : ℂ)).im =
        ∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ∧
      (∀ x : ℝ, -((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).im =
        ∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x))) := by
  obtain ⟨rCos, rSin, hr⟩ := trig_sq_complement_real_even d b c hbound
  obtain ⟨hBdeg, hBpar, hBeval⟩ := cosPoly_real_props d b
  obtain ⟨hD0, hDcond, hDeval⟩ := sinPoly_real_props d c
  obtain ⟨hRCdeg, hRCpar, hRCeval⟩ := cosPoly_real_props d rCos
  obtain ⟨hRS0, hRScond, hRSeval⟩ := sinPoly_real_props d rSin
  let PB : ℂ[X] := ∑ k : Fin (d + 1),
    Polynomial.C (b k : ℂ) * (Polynomial.Chebyshev.T ℝ (2 * (k : ℕ) : ℤ)).map Complex.ofRealHom
  let QD : ℂ[X] := ∑ k : Fin d,
    Polynomial.C (c k : ℂ) *
      (Polynomial.Chebyshev.U ℝ (2 * (k : ℕ) + 1 : ℤ)).map Complex.ofRealHom
  let PRC : ℂ[X] := ∑ k : Fin (d + 1),
    Polynomial.C (rCos k : ℂ) * (Polynomial.Chebyshev.T ℝ (2 * (k : ℕ) : ℤ)).map Complex.ofRealHom
  let QRS : ℂ[X] := ∑ k : Fin d,
    Polynomial.C (rSin k : ℂ) *
      (Polynomial.Chebyshev.U ℝ (2 * (k : ℕ) + 1 : ℤ)).map Complex.ofRealHom
  constructor
  · let B : ℂ[X] := PB + Polynomial.C Complex.I * PRC
    let D : ℂ[X] := QD + Polynomial.C Complex.I * QRS
    have hdegB : B.natDegree ≤ 2 * d :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le hBdeg ((Polynomial.natDegree_C_mul_le _ _).trans hRCdeg))
    have hparB : HasPolyParity (2 * d) B := (hasPolyParity_iff _ _).mpr fun k hk ↦ by
      simp only [B, PB, PRC, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        (hasPolyParity_iff _ _).mp hBpar k hk, (hasPolyParity_iff _ _).mp hRCpar k hk,
        mul_zero, add_zero]
    have hD_zero : 2 * d = 0 → D = 0 := fun hd ↦ by
      have hd0 : d = 0 := by omega
      simp only [D, QD, QRS, hD0 hd0, hRS0 hd0, mul_zero, add_zero]
    have hD_cond : 1 ≤ 2 * d → D.natDegree ≤ 2 * d - 1 ∧ HasPolyParity (2 * d - 1) D := fun hd ↦ by
      have hd1 : 1 ≤ d := by omega
      refine ⟨(Polynomial.natDegree_add_le _ _).trans
        (max_le (hDcond hd1).1 ((Polynomial.natDegree_C_mul_le _ _).trans (hRScond hd1).1)),
        (hasPolyParity_iff _ _).mpr fun k hk ↦ by
          simp only [D, QD, QRS, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            (hasPolyParity_iff _ _).mp (hDcond hd1).2 k hk,
            (hasPolyParity_iff _ _).mp (hRScond hd1).2 k hk, mul_zero, add_zero]⟩
    have hunit : ∀ x : ℝ, ‖B.eval (Real.cos x : ℂ)‖ ^ 2 +
        Real.sin x ^ 2 * ‖D.eval (Real.cos x : ℂ)‖ ^ 2 = 1 := by
      intro x
      have hBval : B.eval (Real.cos x : ℂ) =
          ((∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x) : ℝ) : ℂ) +
            Complex.I * ((∑ k : Fin (d + 1), rCos k * Real.cos (2 * (k : ℕ) * x) : ℝ) : ℂ) := by
        simp only [B, PB, PRC, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          hBeval x, hRCeval x]
      have hDval : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) =
          ((∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x) : ℝ) : ℂ) +
            Complex.I * ((∑ k : Fin d, rSin k * Real.sin (2 * ((k : ℕ) + 1) * x) : ℝ) : ℂ) := by
        have h1 : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) =
            (Real.sin x : ℂ) * QD.eval (Real.cos x : ℂ) +
              Complex.I * ((Real.sin x : ℂ) * QRS.eval (Real.cos x : ℂ)) := by
          simp only [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
        rw [h1]; dsimp only [QD, QRS]; rw [hDeval x, hRSeval x]
      have hBnorm : ‖B.eval (Real.cos x : ℂ)‖ ^ 2 =
          (∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
            (∑ k : Fin (d + 1), rCos k * Real.cos (2 * (k : ℕ) * x)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hBval, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hDnorm : Real.sin x ^ 2 * ‖D.eval (Real.cos x : ℂ)‖ ^ 2 =
          (∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 +
            (∑ k : Fin d, rSin k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 := by
        have hsq : Real.sin x ^ 2 * ‖D.eval (Real.cos x : ℂ)‖ ^ 2 =
            ‖(Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hsq, ← Complex.normSq_eq_norm_sq, hDval, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hBnorm, hDnorm]
      linarith [hr x]
    obtain ⟨ψ, hψ⟩ := wxQSP_poly_achievable (2 * d) B D hdegB hparB hD_zero hD_cond hunit
    refine ⟨wxToStdAngles d ψ, B, D, fun x ↦ by rw [stdQSPSeq_wxToStdAngles, hψ x],
      fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [B, PB, PRC, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hBeval x,
        hRCeval x, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · have h1 : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) =
          (Real.sin x : ℂ) * QD.eval (Real.cos x : ℂ) +
            Complex.I * ((Real.sin x : ℂ) * QRS.eval (Real.cos x : ℂ)) := by
        simp only [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [h1]; dsimp only [QD, QRS]; rw [hDeval x, hRSeval x]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  · let B : ℂ[X] := PRC + Polynomial.C Complex.I * PB
    let D : ℂ[X] := QRS - Polynomial.C Complex.I * QD
    have hdegB : B.natDegree ≤ 2 * d :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le hRCdeg ((Polynomial.natDegree_C_mul_le _ _).trans hBdeg))
    have hparB : HasPolyParity (2 * d) B := (hasPolyParity_iff _ _).mpr fun k hk ↦ by
      simp only [B, PB, PRC, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        (hasPolyParity_iff _ _).mp hRCpar k hk, (hasPolyParity_iff _ _).mp hBpar k hk,
        mul_zero, add_zero]
    have hD_zero : 2 * d = 0 → D = 0 := fun hd ↦ by
      have hd0 : d = 0 := by omega
      simp only [D, QD, QRS, hRS0 hd0, hD0 hd0, mul_zero, sub_zero]
    have hD_cond : 1 ≤ 2 * d → D.natDegree ≤ 2 * d - 1 ∧ HasPolyParity (2 * d - 1) D := fun hd ↦ by
      have hd1 : 1 ≤ d := by omega
      refine ⟨(Polynomial.natDegree_sub_le _ _).trans
        (max_le (hRScond hd1).1 ((Polynomial.natDegree_C_mul_le _ _).trans (hDcond hd1).1)),
        (hasPolyParity_iff _ _).mpr fun k hk ↦ by
          simp only [D, QD, QRS, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            (hasPolyParity_iff _ _).mp (hRScond hd1).2 k hk,
            (hasPolyParity_iff _ _).mp (hDcond hd1).2 k hk, mul_zero, sub_zero]⟩
    have hunit : ∀ x : ℝ, ‖B.eval (Real.cos x : ℂ)‖ ^ 2 +
        Real.sin x ^ 2 * ‖D.eval (Real.cos x : ℂ)‖ ^ 2 = 1 := by
      intro x
      have hBval : B.eval (Real.cos x : ℂ) =
          ((∑ k : Fin (d + 1), rCos k * Real.cos (2 * (k : ℕ) * x) : ℝ) : ℂ) +
            Complex.I * ((∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x) : ℝ) : ℂ) := by
        simp only [B, PB, PRC, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          hRCeval x, hBeval x]
      have hDval : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) =
          ((∑ k : Fin d, rSin k * Real.sin (2 * ((k : ℕ) + 1) * x) : ℝ) : ℂ) -
            Complex.I * ((∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x) : ℝ) : ℂ) := by
        have h1 : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) =
            (Real.sin x : ℂ) * QRS.eval (Real.cos x : ℂ) -
              Complex.I * ((Real.sin x : ℂ) * QD.eval (Real.cos x : ℂ)) := by
          simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
        rw [h1]; dsimp only [QD, QRS]; rw [hRSeval x, hDeval x]
      have hBnorm : ‖B.eval (Real.cos x : ℂ)‖ ^ 2 =
          (∑ k : Fin (d + 1), rCos k * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
            (∑ k : Fin (d + 1), b k * Real.cos (2 * (k : ℕ) * x)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hBval, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hDnorm : Real.sin x ^ 2 * ‖D.eval (Real.cos x : ℂ)‖ ^ 2 =
          (∑ k : Fin d, rSin k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 +
            (∑ k : Fin d, c k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 := by
        have hsq : Real.sin x ^ 2 * ‖D.eval (Real.cos x : ℂ)‖ ^ 2 =
            ‖(Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hsq, ← Complex.normSq_eq_norm_sq, hDval, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hBnorm, hDnorm]
      linarith [hr x]
    obtain ⟨ψ, hψ⟩ := wxQSP_poly_achievable (2 * d) B D hdegB hparB hD_zero hD_cond hunit
    refine ⟨wxToStdAngles d ψ, B, D, fun x ↦ by rw [stdQSPSeq_wxToStdAngles, hψ x],
      fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [B, PB, PRC, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hRCeval x,
        hBeval x, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · have h1 : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) =
          (Real.sin x : ℂ) * QRS.eval (Real.cos x : ℂ) -
            Complex.I * ((Real.sin x : ℂ) * QD.eval (Real.cos x : ℂ)) := by
        simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [h1]; dsimp only [QD, QRS]; rw [hRSeval x, hDeval x]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_neg]

/-! ### Part 2: Two-ancilla circuit and Lemma 5 (`fourier2`, `main.tex:642-718`) -/

section TwoAncilla

variable {ι : Type*}

/-- Re-associated Kronecker product $(A \in \mathcal{L}(\mathbb{H}_{\mathcal{S}} \otimes
\mathbb{H}_{\mathcal{A}_O})) \otimes (B \in \mathcal{L}(\mathbb{H}_{\mathcal{A}_P}))$ as an
operator on `ι × (Fin 2 × Fin 2)`. -/
def assocKronecker (A : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun ⟨i, a, b⟩ ⟨j, c, d⟩ ↦ A (i, a) (j, c) * B b d

private lemma assocKronecker_kronecker (S : Matrix ι ι ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    assocKronecker (S ⊗ₖ A) B = S ⊗ₖ (A ⊗ₖ B) := by
  ext ⟨i, a, b⟩ ⟨j, c, d⟩
  simp [assocKronecker, mul_assoc]

private lemma assocKronecker_mul [Fintype ι] (A₁ A₂ : Matrix (ι × Fin 2) (ι × Fin 2) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    assocKronecker A₁ B₁ * assocKronecker A₂ B₂ = assocKronecker (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, a, b⟩ ⟨j, c, d⟩
  simp only [Matrix.mul_apply, assocKronecker, Matrix.of_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ by ring

private lemma assocKronecker_sum {κ : Type*} (s : Finset κ)
    (A : κ → Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    assocKronecker (∑ k ∈ s, A k) B = ∑ k ∈ s, assocKronecker (A k) B := by
  ext ⟨i, a, b⟩ ⟨j, c, d⟩
  simp [assocKronecker, Finset.sum_mul]

private lemma assocKronecker_zero_right (A : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) :
    assocKronecker A 0 = 0 := by
  ext ⟨i, a, b⟩ ⟨j, c, d⟩
  simp [assocKronecker]

variable [Fintype ι] [DecidableEq ι]

/-- Hadamard-conjugated real-time oracle $O' = (\mathds{1} \otimes M) O (\mathds{1} \otimes M)$
(`main.tex:646`). -/
noncomputable def oraclePrime (H : Matrix ι ι ℂ) (t : ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ hadamardGate) * realTimeOracle H t * ((1 : Matrix ι ι ℂ) ⊗ₖ hadamardGate)

/-- Basic QSP block $\mathcal{V}_\phi = O' (\mathds{1} \otimes e^{i\phi Z})$ (`main.tex:646`). -/
noncomputable def calV (H : Matrix ι ι ℂ) (t φ : ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  oraclePrime H t * ((1 : Matrix ι ι ℂ) ⊗ₖ expPauliZ φ)

/-- Conjugate QSP block $\bar{\mathcal{V}}_\phi = O'^\dagger (\mathds{1} \otimes e^{i\phi Z})$
(`main.tex:646`). -/
noncomputable def calVBar (H : Matrix ι ι ℂ) (t φ : ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  (oraclePrime H t)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ expPauliZ φ)

/-- Input ancilla unitary $W_{\text{in}} = \mathds{1} \otimes M \otimes M$
(Eq. `eq:WinRT2`, `main.tex:648`). -/
noncomputable def wInApp : Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ (hadamardGate ⊗ₖ hadamardGate)

/-- Output ancilla unitary $W_{\text{out}} = W_{\text{in}} [\mathds{1} \otimes
(e^{i\phi_{q+1}^{(c)} Z} \otimes |0\rangle\langle 0| +
(Z e^{i\phi_{q+1}^{(s)} Z}) \otimes |1\rangle\langle 1|)]$ (Eq. `eq:WoutRT2`, `main.tex:652`). -/
noncomputable def wOutApp (φc φs : ℝ) : Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ :=
  wInApp * ((1 : Matrix ι ι ℂ) ⊗ₖ
    (expPauliZ φc ⊗ₖ proj0 + (pauliZ * expPauliZ φs) ⊗ₖ proj1))

/-- Controlled QSP block $V_{\phi_k} = \mathcal{V}_{\phi_k^{(c)}} \otimes |0\rangle\langle 0| +
\mathcal{V}_{\phi_k^{(s)}} \otimes |1\rangle\langle 1|$ (Eq. `eq:vphiRT2`, `main.tex:659`). -/
noncomputable def vBlockApp (H : Matrix ι ι ℂ) (t φc φs : ℝ) :
    Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ :=
  assocKronecker (calV H t φc) proj0 + assocKronecker (calV H t φs) proj1

/-- Conjugate controlled QSP block $\bar{V}_{\phi_k} =
\bar{\mathcal{V}}_{\phi_k^{(c)}} \otimes |0\rangle\langle 0| +
\bar{\mathcal{V}}_{\phi_k^{(s)}} \otimes |1\rangle\langle 1|$
(Eq. `eq:vphibarRT2`, `main.tex:662`). -/
noncomputable def vBarBlockApp (H : Matrix ι ι ℂ) (t φc φs : ℝ) :
    Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ :=
  assocKronecker (calVBar H t φc) proj0 + assocKronecker (calVBar H t φs) proj1

/-- Product of $d$ alternating pairs $\bar{V}_{\phi_{2k}} V_{\phi_{2k-1}}$ inside
$\boldsymbol{V}_{\boldsymbol{\phi}}$ (`main.tex:646`). -/
noncomputable def stdOperatorQSPBody (H : Matrix ι ι ℂ) (t : ℝ) :
    (d : ℕ) → (Fin (2 * d) → ℝ) → (Fin (2 * d) → ℝ) →
      Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ
  | 0, _, _ => 1
  | d + 1, φc, φs =>
      (vBarBlockApp H t (φc (Fin.last (2 * d + 1))) (φs (Fin.last (2 * d + 1))) *
        vBlockApp H t (φc ⟨2 * d, by omega⟩) (φs ⟨2 * d, by omega⟩)) *
        stdOperatorQSPBody H t d (fun i ↦ φc ⟨(i : ℕ), by omega⟩) (fun i ↦ φs ⟨(i : ℕ), by omega⟩)

/-- Full two-ancilla operator $\boldsymbol{V}_{\boldsymbol{\phi}} =
W_{\text{out}} \bar{V}_{\phi_q} V_{\phi_{q-1}} \cdots \bar{V}_{\phi_2} V_{\phi_1} W_{\text{in}}$
from Appendix A (`main.tex:646, 666`). -/
noncomputable def stdOperatorQSPUnit (H : Matrix ι ι ℂ) (t : ℝ) (d : ℕ)
    (φc φs : Fin (2 * d + 1) → ℝ) : Matrix (ι × (Fin 2 × Fin 2)) (ι × (Fin 2 × Fin 2)) ℂ :=
  wOutApp (φc (Fin.last (2 * d))) (φs (Fin.last (2 * d))) *
    stdOperatorQSPBody H t d (fun i ↦ φc i.castSucc) (fun i ↦ φs i.castSucc) *
    wInApp

private lemma proj0_star : star proj0 = proj0 := by
  rw [Matrix.star_eq_conjTranspose, proj0_conjTranspose]

private lemma proj1_star : star proj1 = proj1 := by
  rw [Matrix.star_eq_conjTranspose, proj1_conjTranspose]

private lemma pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliZ_isHermitian.eq, pauliZ_sq]

private lemma blockDiag_proj_mem_unitaryGroup {A B : Matrix (ι × Fin 2) (ι × Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ) :
    assocKronecker A proj0 + assocKronecker B proj1 ∈
      Matrix.unitaryGroup (ι × (Fin 2 × Fin 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  have hstar_ak : ∀ (M : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
      star (assocKronecker M P) = assocKronecker (star M) (star P) := by
    intro M P; ext ⟨i, a, b⟩ ⟨j, c, d⟩
    simp [Matrix.star_apply, assocKronecker]
  rw [star_add, hstar_ak, hstar_ak, proj0_star, proj1_star, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, assocKronecker_mul, assocKronecker_mul, assocKronecker_mul, assocKronecker_mul,
    proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1, assocKronecker_zero_right,
    assocKronecker_zero_right, add_zero, zero_add, hA, hB]
  ext ⟨i, a, b⟩ ⟨j, c, d⟩
  simp only [Matrix.add_apply, assocKronecker, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases b <;> fin_cases d <;> simp [proj0_apply, proj1_apply]

/-- Unitarity of the Appendix A two-ancilla operator $\boldsymbol{V}_{\boldsymbol{\phi}}$. -/
theorem stdOperatorQSPUnit_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (d : ℕ) (φc φs : Fin (2 * d + 1) → ℝ) :
    stdOperatorQSPUnit H t d φc φs ∈ Matrix.unitaryGroup (ι × (Fin 2 × Fin 2)) ℂ := by
  have hO' : oraclePrime H t ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
    unfold oraclePrime
    have hM := kronecker_mem_unitaryGroup (Submonoid.one_mem (Matrix.unitaryGroup ι ℂ))
      hadamardGate_mem_unitaryGroup
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hM (realTimeOracle_mem_unitaryGroup hH t)) hM
  have hO'star : (oraclePrime H t)ᴴ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hO'
  have hcalV : ∀ φ : ℝ, calV H t φ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := fun φ ↦
    Submonoid.mul_mem _ hO' (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliZ_mem_specialUnitaryGroup φ)))
  have hcalVBar : ∀ φ : ℝ, calVBar H t φ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := fun φ ↦
    Submonoid.mul_mem _ hO'star (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliZ_mem_specialUnitaryGroup φ)))
  have hwIn : wInApp (ι := ι) ∈ Matrix.unitaryGroup (ι × (Fin 2 × Fin 2)) ℂ :=
    kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (kronecker_mem_unitaryGroup hadamardGate_mem_unitaryGroup hadamardGate_mem_unitaryGroup)
  have hwOut : ∀ φc φs : ℝ,
      wOutApp (ι := ι) φc φs ∈ Matrix.unitaryGroup (ι × (Fin 2 × Fin 2)) ℂ := by
    intro a b
    unfold wOutApp
    refine Submonoid.mul_mem _ hwIn ?_
    have heq : (1 : Matrix ι ι ℂ) ⊗ₖ (expPauliZ a ⊗ₖ proj0 + (pauliZ * expPauliZ b) ⊗ₖ proj1) =
        assocKronecker ((1 : Matrix ι ι ℂ) ⊗ₖ expPauliZ a) proj0 +
        assocKronecker ((1 : Matrix ι ι ℂ) ⊗ₖ (pauliZ * expPauliZ b)) proj1 := by
      rw [Matrix.kronecker_add, assocKronecker_kronecker, assocKronecker_kronecker]
    rw [heq]
    exact blockDiag_proj_mem_unitaryGroup
      (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
        (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliZ_mem_specialUnitaryGroup a)))
      (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
        (Submonoid.mul_mem _ pauliZ_mem_unitaryGroup
          (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliZ_mem_specialUnitaryGroup b))))
  have hbody : ∀ (k : ℕ) (ac as : Fin (2 * k) → ℝ),
      stdOperatorQSPBody H t k ac as ∈ Matrix.unitaryGroup (ι × (Fin 2 × Fin 2)) ℂ := by
    intro k
    induction k with
    | zero => intro _ _; exact Submonoid.one_mem _
    | succ k ih =>
      intro ac as
      unfold stdOperatorQSPBody
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (blockDiag_proj_mem_unitaryGroup (hcalVBar _) (hcalVBar _))
          (blockDiag_proj_mem_unitaryGroup (hcalV _) (hcalV _)))
        (ih _ _)
  unfold stdOperatorQSPUnit
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hwOut _ _) (hbody d _ _)) hwIn

private lemma oraclePrime_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    oraclePrime H t = ∑ i : ι,
      Complex.exp (-(Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ))) •
        (eigProj hH i ⊗ₖ expPauliX (hH.eigenvalues i * t / 2)) := by
  unfold oraclePrime
  rw [realTimeOracle_spectral_pauliZ hH t, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hadamardGate_conj_expPauliZ]

private lemma oraclePrime_conjTranspose_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (oraclePrime H t)ᴴ = ∑ i : ι,
      Complex.exp (Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ)) •
        (eigProj hH i ⊗ₖ expPauliX (-(hH.eigenvalues i * t / 2))) := by
  unfold oraclePrime
  have hIH : ((1 : Matrix ι ι ℂ) ⊗ₖ hadamardGate)ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ hadamardGate := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      star_mul', ← Matrix.conjTranspose_apply, ← Matrix.conjTranspose_apply,
      Matrix.conjTranspose_one, hadamardGate_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hIH, ← Matrix.mul_assoc,
    realTimeOracle_conjTranspose_spectral_pauliZ hH t, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hadamardGate_conj_expPauliZ]

private lemma calVBar_mul_calV_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t φ₂ φ₁ : ℝ) :
    calVBar H t φ₂ * calV H t φ₁ = ∑ i : ι,
      eigProj hH i ⊗ₖ
        (stdQSPGate (-(hH.eigenvalues i * t / 2)) φ₂ *
          stdQSPGate (hH.eigenvalues i * t / 2) φ₁) := by
  have hV : calV H t φ₁ = ∑ i : ι,
      eigProj hH i ⊗ₖ
        (Complex.exp (-(Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ))) •
          stdQSPGate (hH.eigenvalues i * t / 2) φ₁) := by
    unfold calV
    simp only [stdQSPGate_eq]
    rw [oraclePrime_spectral hH t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_smul]
  have hVb : calVBar H t φ₂ = ∑ i : ι,
      eigProj hH i ⊗ₖ
        (Complex.exp (Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ)) •
          stdQSPGate (-(hH.eigenvalues i * t / 2)) φ₂) := by
    unfold calVBar
    simp only [stdQSPGate_eq]
    rw [oraclePrime_conjTranspose_spectral hH t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_smul]
  rw [hVb, hV, sum_eigProj_kronecker_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_smul]

private lemma stdOperatorQSPBody_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (d : ℕ) (φc φs : Fin (2 * d) → ℝ) :
    stdOperatorQSPBody H t d φc φs =
      assocKronecker (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d φc) proj0 +
      assocKronecker
        (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d φs) proj1 := by
  induction d with
  | zero =>
    unfold stdOperatorQSPBody
    simp only [stdQSPBody_zero]
    have hsum : (∑ i : ι, eigProj hH i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [Matrix.sum_apply]
      simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      rw [← Matrix.sum_apply, sum_eigProj hH]
      simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i = j <;> by_cases ha : a = b <;> simp [hi, ha]
    rw [hsum]
    ext ⟨i, a, b⟩ ⟨j, c, d⟩
    simp only [Matrix.add_apply, assocKronecker, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    fin_cases b <;> fin_cases d <;> simp [proj0_apply, proj1_apply]
  | succ d ih =>
    unfold stdOperatorQSPBody
    rw [ih]
    have hpair : vBarBlockApp H t (φc (Fin.last (2 * d + 1))) (φs (Fin.last (2 * d + 1))) *
        vBlockApp H t (φc ⟨2 * d, by omega⟩) (φs ⟨2 * d, by omega⟩) =
        assocKronecker (calVBar H t (φc (Fin.last (2 * d + 1))) *
          calV H t (φc ⟨2 * d, by omega⟩)) proj0 +
        assocKronecker (calVBar H t (φs (Fin.last (2 * d + 1))) *
          calV H t (φs ⟨2 * d, by omega⟩)) proj1 := by
      unfold vBarBlockApp vBlockApp
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, assocKronecker_mul, assocKronecker_mul,
        assocKronecker_mul, assocKronecker_mul, proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0,
        proj1_mul_proj1, assocKronecker_zero_right, assocKronecker_zero_right, add_zero, zero_add]
    rw [hpair, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, assocKronecker_mul,
      assocKronecker_mul, assocKronecker_mul, assocKronecker_mul, proj0_mul_proj0, proj0_mul_proj1,
      proj1_mul_proj0, proj1_mul_proj1, assocKronecker_zero_right, assocKronecker_zero_right,
      add_zero, zero_add, calVBar_mul_calV_spectral hH t, calVBar_mul_calV_spectral hH t,
      sum_eigProj_kronecker_mul, sum_eigProj_kronecker_mul]
    simp only [stdQSPBody_succ]

/-- **Block-projection identity for Appendix A** (Eqs. `eq:cos`, `eq:sin`, `eq:four`,
`main.tex:684-700`):
$$\langle 0 | \langle 0 | \boldsymbol{V}_{\boldsymbol{\phi}} | 0 \rangle | 0 \rangle =
  \sum_\lambda \frac{1}{2}\Big(\langle + | \mathcal{R}(\lambda t/2, \boldsymbol{\phi}^{(c)}) | +
  \rangle + \langle + | Z \mathcal{R}(\lambda t/2, \boldsymbol{\phi}^{(s)}) | + \rangle\Big)
  |\lambda\rangle\langle\lambda|.$$ -/
theorem blockAt_stdOperatorQSPUnit {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (d : ℕ) (φc φs : Fin (2 * d + 1) → ℝ) :
    blockAt (stdOperatorQSPUnit H t d φc φs) (0, 0) =
      hermitianFunc hH fun lam ↦
        ((1 / 2 : ℂ) * ((hadamardGate * stdQSPSeq (lam * t / 2) d φc * hadamardGate) 0 0 +
          (hadamardGate * (pauliZ * stdQSPSeq (lam * t / 2) d φs) * hadamardGate) 0 0)) := by
  unfold stdOperatorQSPUnit wOutApp
  rw [stdOperatorQSPBody_spectral hH t d]
  have hmid :
      ((1 : Matrix ι ι ℂ) ⊗ₖ
        (expPauliZ (φc (Fin.last (2 * d))) ⊗ₖ proj0 +
          (pauliZ * expPauliZ (φs (Fin.last (2 * d)))) ⊗ₖ proj1)) *
      (assocKronecker (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d
          (fun k ↦ φc k.castSucc)) proj0 +
       assocKronecker (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d
          (fun k ↦ φs k.castSucc)) proj1) =
      ∑ i : ι, eigProj hH i ⊗ₖ
        (stdQSPSeq (hH.eigenvalues i * t / 2) d φc ⊗ₖ proj0 +
          (pauliZ * stdQSPSeq (hH.eigenvalues i * t / 2) d φs) ⊗ₖ proj1) := by
    rw [Matrix.kronecker_add, ← assocKronecker_kronecker, ← assocKronecker_kronecker,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, assocKronecker_mul, assocKronecker_mul,
      assocKronecker_mul, assocKronecker_mul, proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0,
      proj1_mul_proj1, assocKronecker_zero_right, assocKronecker_zero_right, add_zero, zero_add]
    have h1 : ((1 : Matrix ι ι ℂ) ⊗ₖ expPauliZ (φc (Fin.last (2 * d)))) *
        (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d
          (fun k ↦ φc k.castSucc)) =
        ∑ i : ι, eigProj hH i ⊗ₖ stdQSPSeq (hH.eigenvalues i * t / 2) d φc := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← stdQSPSeq_eq]
    have h2 : ((1 : Matrix ι ι ℂ) ⊗ₖ (pauliZ * expPauliZ (φs (Fin.last (2 * d))))) *
        (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d
          (fun k ↦ φs k.castSucc)) =
        ∑ i : ι, eigProj hH i ⊗ₖ (pauliZ * stdQSPSeq (hH.eigenvalues i * t / 2) d φs) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, ← stdQSPSeq_eq]
    rw [h1, h2, assocKronecker_sum, assocKronecker_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [assocKronecker_kronecker, assocKronecker_kronecker, ← Matrix.kronecker_add]
  have hfull :
      wInApp * ((1 : Matrix ι ι ℂ) ⊗ₖ
        (expPauliZ (φc (Fin.last (2 * d))) ⊗ₖ proj0 +
          (pauliZ * expPauliZ (φs (Fin.last (2 * d)))) ⊗ₖ proj1)) *
      (assocKronecker (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d
          (fun k ↦ φc k.castSucc)) proj0 +
       assocKronecker (∑ i : ι, eigProj hH i ⊗ₖ stdQSPBody (hH.eigenvalues i * t / 2) d
          (fun k ↦ φs k.castSucc)) proj1) * wInApp =
      ∑ i : ι, eigProj hH i ⊗ₖ
        ((hadamardGate * stdQSPSeq (hH.eigenvalues i * t / 2) d φc * hadamardGate) ⊗ₖ
            (hadamardGate * proj0 * hadamardGate) +
         (hadamardGate * (pauliZ * stdQSPSeq (hH.eigenvalues i * t / 2) d φs) * hadamardGate) ⊗ₖ
            (hadamardGate * proj1 * hadamardGate)) := by
    rw [Matrix.mul_assoc wInApp, hmid, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold wInApp
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hMproj0 : (hadamardGate * proj0 * hadamardGate) 0 0 = 1 / 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardGate_apply, proj0_apply]
    norm_num
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    field_simp
    rw [h2]
  have hMproj1 : (hadamardGate * proj1 * hadamardGate) 0 0 = 1 / 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardGate_apply, proj1_apply]
    norm_num
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    field_simp
    rw [h2]
  rw [hfull, blockAt_sum, hermitianFunc_eq_sum_eigProj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockAt_kronecker]
  congr 1
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, hMproj0, hMproj1]
  ring

private lemma hadamard_conj_qspPolyMatrix_00 (B D : ℂ[X]) (x : ℝ) :
    (hadamardGate * qspPolyMatrix B D x * hadamardGate) 0 0 =
      ((B.eval (Real.cos x : ℂ)).re : ℂ) +
        Complex.I * (((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).re : ℂ) := by
  have he := qspPolyMatrix_entries B D x
  have hM : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (hadamardGate * A * hadamardGate) 0 0 = (A 0 0 + A 0 1 + A 1 0 + A 1 1) / 2 := by
    intro A
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardGate_apply]
    norm_num
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    field_simp [hne]
    rw [h2]; ring
  rw [hM, he.1, he.2.1, he.2.2.1, he.2.2.2, ← star_eval_ofReal B, ← star_eval_ofReal D]
  have hreB : B.eval (Real.cos x : ℂ) + star (B.eval (Real.cos x : ℂ)) =
      2 * ((B.eval (Real.cos x : ℂ)).re : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  have hreD : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) +
      (Real.sin x : ℂ) * star (D.eval (Real.cos x : ℂ)) =
      2 * (((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).re : ℂ) := by
    have hconj : star ((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)) =
        (Real.sin x : ℂ) * star (D.eval (Real.cos x : ℂ)) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [← hconj, Complex.star_def, Complex.add_conj]; push_cast; ring
  linear_combination (hreB + Complex.I * hreD) / 2

private lemma hadamard_conj_pauliZ_mul_qspPolyMatrix_00 (B D : ℂ[X]) (x : ℝ) :
    (hadamardGate * (pauliZ * qspPolyMatrix B D x) * hadamardGate) 0 0 =
      Complex.I * ((B.eval (Real.cos x : ℂ)).im : ℂ) -
        (((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).im : ℂ) := by
  have he := qspPolyMatrix_entries B D x
  have hM : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (hadamardGate * (pauliZ * A) * hadamardGate) 0 0 =
        (A 0 0 + A 0 1 - A 1 0 - A 1 1) / 2 := by
    intro A
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardGate_apply, pauliZ_apply]
    norm_num
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    field_simp [hne]
    rw [h2]; ring
  rw [hM, he.1, he.2.1, he.2.2.1, he.2.2.2, ← star_eval_ofReal B, ← star_eval_ofReal D]
  have himB : B.eval (Real.cos x : ℂ) - star (B.eval (Real.cos x : ℂ)) =
      2 * Complex.I * ((B.eval (Real.cos x : ℂ)).im : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
  have himD : (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) -
      (Real.sin x : ℂ) * star (D.eval (Real.cos x : ℂ)) =
      2 * Complex.I * (((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).im : ℂ) := by
    have hconj : star ((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)) =
        (Real.sin x : ℂ) * star (D.eval (Real.cos x : ℂ)) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [← hconj, Complex.star_def, Complex.sub_conj]; push_cast; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (himB + Complex.I * himD) / 2 +
    (((Real.sin x : ℂ) * D.eval (Real.cos x : ℂ)).im : ℂ) * hI2

private lemma realFourierSeries_eq_fin_sums (d : ℕ) (b a : ℕ → ℝ) (x : ℝ) :
    realFourierSeries d b a x =
      (∑ k : Fin (d + 1), b (k : ℕ) * Real.cos ((k : ℕ) * x)) +
      (∑ k : Fin d, a ((k : ℕ) + 1) * Real.sin (((k : ℕ) + 1) * x)) := by
  rw [realFourierSeries_eq, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Fin.val_succ]
  have hIcc : ∑ k ∈ Finset.Icc 1 d, (b k * Real.cos (k * x) + a k * Real.sin (k * x)) =
      ∑ k : Fin d, (b ((k : ℕ) + 1) * Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * x) +
        a ((k : ℕ) + 1) * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * x)) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; ext; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro k _; rfl
  rw [hIcc, Finset.sum_add_distrib]
  push_cast
  ring

/-- **Lemma 5** (`fourier2`, `main.tex:666-718`):
*Fourier series from real-time evolution oracles — second approach (Appendix A)*.
Let $\tilde{g}_{2d}(x) = b_0 + \sum_{k=1}^{d} (b_k \cos(kx) + a_k \sin(kx))$ be a real Fourier
series satisfying $|\tilde{g}_{2d}(x)| \le 1$ for all $x \in [-\pi, \pi]$.
Then there exist two angle vectors $\boldsymbol{\phi}^{(c)}, \boldsymbol{\phi}^{(s)} \in
\mathbb{R}^{2d+1}$ (independent of $H$ and $t$) such that for every Hermitian operator $H$ and
evolution time $t \in \mathbb{R}$, the two-ancilla operator $\boldsymbol{V}_{\boldsymbol{\phi}}$
(`stdOperatorQSPUnit`) is a perfect $(1/2)$-block-encoding of $\tilde{g}_{2d}[Ht]$ (equivalently
a perfect block-encoding of $\tilde{f}_{2d}[H] := \frac{1}{2}\tilde{g}_{2d}[Ht]$) at ancilla
state $|0\rangle|0\rangle$:
$$\langle 0 | \langle 0 | \boldsymbol{V}_{\boldsymbol{\phi}} | 0 \rangle | 0 \rangle =
  \sum_\lambda \frac{1}{2}\tilde{g}_{2d}(\lambda t) |\lambda\rangle\langle\lambda|.$$ -/
theorem operator_fourier_second_approach (d : ℕ) (b a : ℕ → ℝ)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |realFourierSeries d b a x| ≤ 1) :
    ∃ (φc φs : Fin (2 * d + 1) → ℝ),
      ∀ {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ),
        IsPerfectBlockEncodingAt (stdOperatorQSPUnit H t d φc φs) (0, 0)
          (hermitianFunc hH (fun lam ↦ ((1 / 2 * realFourierSeries d b a (lam * t) : ℝ) : ℂ))) ∧
        IsPerfectAlphaBlockEncodingAt (stdOperatorQSPUnit H t d φc φs) (0, 0) (1 / 2)
          (hermitianFunc hH (fun lam ↦ (realFourierSeries d b a (lam * t) : ℂ))) ∧
        blockAt (stdOperatorQSPUnit H t d φc φs) (0, 0) =
          hermitianFunc hH (fun lam ↦ ((1 / 2 * realFourierSeries d b a (lam * t) : ℝ) : ℂ)) := by
  let bFin : Fin (d + 1) → ℝ := fun k ↦ b (k : ℕ)
  let cFin : Fin d → ℝ := fun k ↦ a ((k : ℕ) + 1)
  have hbound_all : ∀ x : ℝ, |realFourierSeries d b a x| ≤ 1 := by
    intro x
    let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
    let y : ℝ := x - k * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hy_mem : y ∈ Set.Icc (-Real.pi) Real.pi := by
      have h1 : (k : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
      have h2 : (x + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' : (k : ℝ) * (2 * Real.pi) ≤ x + Real.pi := (le_div_iff₀ h2pi_pos).mp h1
      have h2' : x + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp h2
      dsimp only [y]; constructor <;> linarith
    have hper : realFourierSeries d b a x = realFourierSeries d b a y := by
      rw [realFourierSeries_eq_fin_sums, realFourierSeries_eq_fin_sums]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have harg : ((j : ℕ) : ℝ) * x = ((j : ℕ) : ℝ) * y + ((j : ℕ) * k : ℤ) * (2 * Real.pi) := by
          dsimp only [y]; push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have harg : (((j : ℕ) + 1 : ℕ) : ℝ) * x =
            (((j : ℕ) + 1 : ℕ) : ℝ) * y + (((j : ℕ) + 1) * k : ℤ) * (2 * Real.pi) := by
          dsimp only [y]; push_cast; ring
        have hcast : (((j : ℕ) : ℝ) + 1) = (((j : ℕ) + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast, harg, Real.sin_add_int_mul_two_pi]
    rw [hper]
    exact hbound y hy_mem
  have hcos_part : ∀ x : ℝ,
      (∑ k : Fin (d + 1), bFin k * Real.cos ((k : ℕ) * x)) =
        (realFourierSeries d b a x + realFourierSeries d b a (-x)) / 2 := by
    intro x
    rw [realFourierSeries_eq_fin_sums, realFourierSeries_eq_fin_sums]
    have hcs : (∑ k : Fin (d + 1), b (k : ℕ) * Real.cos ((k : ℕ) * (-x))) =
        ∑ k : Fin (d + 1), b (k : ℕ) * Real.cos ((k : ℕ) * x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.cos_neg]
    have hsn : (∑ k : Fin d, a ((k : ℕ) + 1) * Real.sin (((k : ℕ) + 1) * (-x))) =
        -(∑ k : Fin d, a ((k : ℕ) + 1) * Real.sin (((k : ℕ) + 1) * x)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.sin_neg]; ring
    rw [hcs, hsn]; dsimp only [bFin]; ring
  have hsin_part : ∀ x : ℝ,
      (∑ k : Fin d, cFin k * Real.sin (((k : ℕ) + 1) * x)) =
        (realFourierSeries d b a x - realFourierSeries d b a (-x)) / 2 := by
    intro x
    rw [realFourierSeries_eq_fin_sums, realFourierSeries_eq_fin_sums]
    have hcs : (∑ k : Fin (d + 1), b (k : ℕ) * Real.cos ((k : ℕ) * (-x))) =
        ∑ k : Fin (d + 1), b (k : ℕ) * Real.cos ((k : ℕ) * x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.cos_neg]
    have hsn : (∑ k : Fin d, a ((k : ℕ) + 1) * Real.sin (((k : ℕ) + 1) * (-x))) =
        -(∑ k : Fin d, a ((k : ℕ) + 1) * Real.sin (((k : ℕ) + 1) * x)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.sin_neg]; ring
    rw [hcs, hsn]; dsimp only [cFin]; ring
  have hcos_bound : ∀ x : ℝ,
      (∑ k : Fin (d + 1), bFin k * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
        (∑ k : Fin d, (0 : ℝ) * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 ≤ 1 := by
    intro x
    simp only [zero_mul, Finset.sum_const_zero, zero_pow two_ne_zero, add_zero]
    have harg : ∀ k : Fin (d + 1), 2 * (k : ℕ) * x = (k : ℕ) * (2 * x) := fun _ ↦ by ring
    simp only [harg, hcos_part (2 * x)]
    have h1 := abs_le.mp (hbound_all (2 * x))
    have h2 := abs_le.mp (hbound_all (-(2 * x)))
    nlinarith
  have hsin_bound : ∀ x : ℝ,
      (∑ k : Fin (d + 1), (0 : ℝ) * Real.cos (2 * (k : ℕ) * x)) ^ 2 +
        (∑ k : Fin d, cFin k * Real.sin (2 * ((k : ℕ) + 1) * x)) ^ 2 ≤ 1 := by
    intro x
    simp only [zero_mul, Finset.sum_const_zero, zero_pow two_ne_zero, zero_add]
    have harg : ∀ k : Fin d, 2 * ((k : ℕ) + 1) * x = ((k : ℕ) + 1) * (2 * x) := fun _ ↦ by ring
    simp only [harg, hsin_part (2 * x)]
    have h1 := abs_le.mp (hbound_all (2 * x))
    have h2 := abs_le.mp (hbound_all (-(2 * x)))
    nlinarith
  obtain ⟨φc, Bc, Dc, hseq_c, hBre_c, hDre_c⟩ :=
    (stdQSP_achievability_real d bFin (fun _ ↦ 0) hcos_bound).1
  obtain ⟨φs, Bs, Ds, hseq_s, hBim_s, hDim_s⟩ :=
    (stdQSP_achievability_real d (fun _ ↦ 0) cFin hsin_bound).2
  refine ⟨φc, φs, fun {H} hH t ↦ ?_⟩
  have hblk : blockAt (stdOperatorQSPUnit H t d φc φs) (0, 0) =
      hermitianFunc hH (fun lam ↦ ((1 / 2 * realFourierSeries d b a (lam * t) : ℝ) : ℂ)) := by
    rw [blockAt_stdOperatorQSPUnit hH t d φc φs]
    congr 1
    ext lam
    rw [hseq_c (lam * t / 2), hseq_s (lam * t / 2),
      hadamard_conj_qspPolyMatrix_00 Bc Dc (lam * t / 2),
      hadamard_conj_pauliZ_mul_qspPolyMatrix_00 Bs Ds (lam * t / 2),
      hBre_c (lam * t / 2), hDre_c (lam * t / 2), hBim_s (lam * t / 2),
      neg_eq_iff_eq_neg.mp (hDim_s (lam * t / 2))]
    simp only [zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, add_zero, zero_sub,
      Complex.ofReal_neg, neg_neg, realFourierSeries_eq_fin_sums, Complex.ofReal_mul,
      Complex.ofReal_add, bFin, cFin]
    have h1 : ∀ k : Fin (d + 1), 2 * ((k : ℕ) : ℝ) * (lam * t / 2) = (k : ℕ) * (lam * t) :=
      fun _ ↦ by ring
    have h2 : ∀ k : Fin d, 2 * (((k : ℕ) : ℝ) + 1) * (lam * t / 2) =
        ((k : ℕ) + 1) * (lam * t) := fun _ ↦ by ring
    simp only [h1, h2]
    push_cast; ring
  have hunit := stdOperatorQSPUnit_mem_unitaryGroup hH t d φc φs
  have hsmul : hermitianFunc hH (fun lam ↦ ((1 / 2 * realFourierSeries d b a (lam * t) : ℝ) : ℂ)) =
      (((1 / 2 : ℝ) : ℂ)) •
        hermitianFunc hH (fun lam ↦ (realFourierSeries d b a (lam * t) : ℂ)) := by
    rw [← hermitianFunc_smul]
    congr 1; ext lam; simp
  refine ⟨isPerfectBlockEncodingAt_iff.mpr ⟨hunit, hblk⟩,
    isPerfectAlphaBlockEncodingAt_iff.mpr ⟨hunit, by norm_num, by norm_num, hblk.trans hsmul⟩,
    hblk⟩

end TwoAncilla

end Papers.arxiv_2206_02826
