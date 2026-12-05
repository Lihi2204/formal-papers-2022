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

public import Papers.arxiv_2206_02826.Defs
public import Papers.arxiv_2206_02826.FejerRiesz

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Fourier Series Synthesis (Theorem 1)

This module proves **Theorem 1** (`lem:qsp2`, `main.tex:170-172`, proof `main.tex:460-526`) of
Thais de Lima Silva, Lucas Borges, and Leandro Aolita, *Fourier-based quantum signal processing*
(`arXiv:2206.02826`):
given a truncated Fourier series $\tilde{g}_{2d}(x) = \sum_{m=-d}^{d} c_m e^{imx}$ ($q = 2d$ even),
there exist frequencies $\boldsymbol{\omega}$ and pulse angles $\boldsymbol{\Phi}$ such that
$\langle 0 | \mathcal{R}(x, \boldsymbol{\omega}, \boldsymbol{\Phi}) | 0 \rangle = \tilde{g}_{2d}(x)$
for all $|x| \le \pi$ if and only if $|\tilde{g}_{2d}(x)| \le 1$ for all $|x| \le \pi$. Moreover,
$\boldsymbol{\omega}$ may be chosen as $\omega_0 = 0$, $\omega_k = (-1)^k / 2$ (or any sequence
with $\omega_k \in \{1/2, -1/2\}$, including $\omega_k = (-1)^{k-1}/2$ for Theorem 2).

We also formalize:
- Surjectivity of ZYZ Euler angles onto $SU(2)$;
- The forward frequency-span induction (`main.tex:477-479`);
- The explicit recursive peeling construction of $\boldsymbol{\Phi}$ from $(c, b)$ together with
  its quadratic arithmetic step count $\mathcal{O}(q^2)$ (`main.tex:525`);
- The sub-normalization error-doubling bound (`main.tex:175`).

## Main results

- `Papers.arxiv_2206_02826.exists_zyzGate_eq`: every element of $SU(2)$ is a ZYZ Euler gate.
- `Papers.arxiv_2206_02826.qspSeq_frequency_span`: every sequence with $\omega_0 = 0$,
  $\omega_k \in \{1/2, -1/2\}$ has entries that are order-$d$ complex Fourier series.
- `Papers.arxiv_2206_02826.su2_halfFourier_peel_synthesis`: inductive peeling synthesis for any
  sign schedule $\omega_k \in \{1/2, -1/2\}$.
- `Papers.arxiv_2206_02826.singleQubit_fourier_synthesis_iff`: **Theorem 1** (`lem:qsp2`).
- `Papers.arxiv_2206_02826.singleQubit_fourier_synthesis_schedule`: constructive synthesis for
  both `altFreq` ($\omega_k = (-1)^k/2$) and `altFreqOp` ($\omega_k = (-1)^{k-1}/2$).
-/

public section

namespace Papers.arxiv_2206_02826

open Polynomial

/-! ### ZYZ Euler-angle surjectivity onto $SU(2)$ -/

/-- Explicit ZYZ Euler parameters $(\zeta, \eta, \varphi)$ realizing `su2Matrix u v` when
$\|u\|^2 + \|v\|^2 = 1$. -/
noncomputable def zyzParamsOfSU2 (u v : ℂ) : ℝ × ℝ × ℝ :=
  (Complex.arg u, Complex.arg (-v), Real.arccos ‖u‖)

/-- The explicit ZYZ Euler angles reconstruct `su2Matrix u v` whenever $\|u\|^2 + \|v\|^2 = 1$. -/
theorem zyzGate_zyzParamsOfSU2 {u v : ℂ} (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    let p := zyzParamsOfSU2 u v
    zyzGate p.1 p.2.1 p.2.2 = su2Matrix u v := by
  dsimp only [zyzParamsOfSU2]
  rw [zyzGate_eq_su2Matrix]
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hu_le : ‖u‖ ≤ 1 := by nlinarith
  have hcos : Real.cos (Real.arccos ‖u‖) = ‖u‖ :=
    Real.cos_arccos (by linarith) hu_le
  have hsin : Real.sin (Real.arccos ‖u‖) = ‖v‖ := by
    rw [Real.sin_arccos, show 1 - ‖u‖ ^ 2 = ‖v‖ ^ 2 by linarith, Real.sqrt_sq hv0]
  have hu_eq :
      (Real.cos (Real.arccos ‖u‖) : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg u)) = u := by
    rw [hcos, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I u
  have hv_eq : -(Real.sin (Real.arccos ‖u‖) : ℂ) *
      Complex.exp (Complex.I * ↑(Complex.arg (-v))) = v := by
    rw [hsin, ← norm_neg v, neg_mul, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I (-v),
      neg_neg]
  rw [hu_eq, hv_eq]

/-- Every matrix in $SU(2)$ equals `zyzGate ζ η φ` for explicit real angles $\zeta, \eta, \varphi$.
-/
theorem exists_zyzGate_eq {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ ζ η φ : ℝ, zyzGate ζ η φ = U := by
  have heq := eq_su2Matrix_of_mem_specialUnitaryGroup hU
  have hnorm : ‖U 0 0‖ ^ 2 + ‖U 0 1‖ ^ 2 = 1 :=
    (su2Matrix_mem_specialUnitaryGroup_iff _ _).mp (heq ▸ hU)
  refine ⟨(zyzParamsOfSU2 (U 0 0) (U 0 1)).1, (zyzParamsOfSU2 (U 0 0) (U 0 1)).2.1,
    (zyzParamsOfSU2 (U 0 0) (U 0 1)).2.2, ?_⟩
  rw [zyzGate_zyzParamsOfSU2 hnorm, ← heq]

/-! ### Half-integer Fourier polynomials and degree reduction -/

/-- Half-integer frequency trigonometric polynomial of degree $n$:
$\sum_{j=0}^{n} a_j e^{i (j - n/2) x}$. When $n = 2d$ is even, this is an order-$d$ complex
Fourier series $\sum_{m=-d}^{d} c_m e^{imx}$. -/
noncomputable def halfFourier (n : ℕ) (a : Fin (n + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1),
    a j * Complex.exp (Complex.I * (((2 * (j : ℕ) : ℝ) - (n : ℝ)) / 2 : ℝ) * (x : ℂ))

theorem halfFourier_zero (a : Fin 1 → ℂ) (x : ℝ) :
    halfFourier 0 a x = a 0 := by
  unfold halfFourier
  simp

theorem halfFourier_even_eq_fourierSeries (d : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    halfFourier (2 * d) (fun j ↦ c ((j : ℤ) - (d : ℤ))) x = fourierSeries d c x := by
  rw [fourierSeries_eq]
  unfold halfFourier
  refine Finset.sum_bij (fun (j : Fin (2 * d + 1)) _ ↦ (j : ℤ) - (d : ℤ)) ?_ ?_ ?_ ?_
  · intro j _; rw [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ h; ext; omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨⟨(m + (d : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro j _
    congr 2
    have hcast : (((2 * (j : ℕ) : ℝ) - ((2 * d : ℕ) : ℝ)) / 2 : ℝ) = ((j : ℤ) - (d : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    push_cast
    ring

theorem star_halfFourier (n : ℕ) (a : Fin (n + 1) → ℂ) (x : ℝ) :
    star (halfFourier n a x) = halfFourier n (fun j ↦ star (a j.rev)) x := by
  unfold halfFourier
  rw [star_sum]
  refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact Fin.rev_injective h
  · intro j _; exact ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩
  · intro j _
    dsimp only []
    rw [Fin.rev_rev, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
    congr 2
    have hrev : ((j.rev : ℕ) : ℝ) = (n : ℝ) - (j : ℕ) := by
      have hval : (j.rev : ℕ) = n - (j : ℕ) := by simp [Fin.val_rev]
      rw [hval, Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
    rw [hrev]
    push_cast
    ring

theorem halfFourier_add (n : ℕ) (a b : Fin (n + 1) → ℂ) (x : ℝ) :
    halfFourier n (fun j ↦ a j + b j) x = halfFourier n a x + halfFourier n b x := by
  simp only [halfFourier, add_mul, Finset.sum_add_distrib]

theorem halfFourier_sub (n : ℕ) (a b : Fin (n + 1) → ℂ) (x : ℝ) :
    halfFourier n (fun j ↦ a j - b j) x = halfFourier n a x - halfFourier n b x := by
  simp only [halfFourier, sub_mul, Finset.sum_sub_distrib]

theorem halfFourier_smul (n : ℕ) (c : ℂ) (a : Fin (n + 1) → ℂ) (x : ℝ) :
    halfFourier n (fun j ↦ c * a j) x = c * halfFourier n a x := by
  simp only [halfFourier, Finset.mul_sum, mul_assoc]

/-- Forward frequency-span lemma (`main.tex:477-479`): multiplying `halfFourier n a x` by
$e^{\pm i x / 2}$ produces a `halfFourier (n + 1)` polynomial. -/
theorem exp_half_mul_halfFourier (n : ℕ) (a : Fin (n + 1) → ℂ) (s : Bool) (x : ℝ) :
    Complex.exp (Complex.I * (((if s then (1 : ℝ) else -1) / 2 : ℝ) : ℂ) * (x : ℂ)) *
        halfFourier n a x =
      halfFourier (n + 1)
        (fun j ↦
          if s then
            if h : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0
          else
            if h : (j : ℕ) ≤ n then a ⟨(j : ℕ), by omega⟩ else 0) x := by
  unfold halfFourier
  rw [Finset.mul_sum]
  cases s
  · -- s = false, shift by -1/2: embed j : Fin (n+1) as j.castSucc : Fin (n+2)
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_last, show ¬(n + 1 ≤ n) by omega,
      ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc, Nat.le_of_lt_succ j.isLt, ↓reduceDIte, Fin.eta]
    rw [show Complex.exp (Complex.I * ↑((-1 : ℝ) / 2) * ↑x) *
        (a j * Complex.exp (Complex.I * ↑(((2 * (j : ℕ) : ℝ) - ↑n) / 2) * ↑x)) =
      a j * (Complex.exp (Complex.I * ↑((-1 : ℝ) / 2) * ↑x) *
        Complex.exp (Complex.I * ↑(((2 * (j : ℕ) : ℝ) - ↑n) / 2) * ↑x)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  · -- s = true, shift by +1/2: embed j : Fin (n+1) as j.succ : Fin (n+2)
    symm
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    rw [show Complex.exp (Complex.I * ↑((1 : ℝ) / 2) * ↑x) *
        (a j * Complex.exp (Complex.I * ↑(((2 * (j : ℕ) : ℝ) - ↑n) / 2) * ↑x)) =
      a j * (Complex.exp (Complex.I * ↑((1 : ℝ) / 2) * ↑x) *
        Complex.exp (Complex.I * ↑(((2 * (j : ℕ) : ℝ) - ↑n) / 2) * ↑x)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring

/-- **Frequency-span induction** (`main.tex:477-479`): for any $q = 2d$ even, $\omega_0 = 0$,
and $\omega_k \in \{1/2, -1/2\}$ ($1 \le k \le q$), the upper-left entry
$\langle 0 | \mathcal{R}(x, \boldsymbol{\omega}, \boldsymbol{\Phi}) | 0 \rangle$ is a complex
Fourier series of order $d$. -/
theorem qspSeq_frequency_span (q : ℕ) (ω : Fin (q + 1) → ℝ) (Φ : Fin (q + 1) → PulseParams)
    (h0 : ω 0 = 0) (hstep : ∀ k : Fin (q + 1), (k : ℕ) ≠ 0 → ω k = 1 / 2 ∨ ω k = -1 / 2) :
    ∃ g h : Fin (q + 1) → ℂ, ∀ x : ℝ,
      qspSeq x q ω Φ = su2Matrix (halfFourier q g x) (halfFourier q h x) := by
  induction q with
  | zero =>
    refine ⟨fun _ ↦ (qspGate 0 0 (Φ 0)) 0 0, fun _ ↦ (qspGate 0 0 (Φ 0)) 0 1, fun x ↦ ?_⟩
    simp only [qspSeq_zero, h0, halfFourier_zero]
    have hconst : qspGate x 0 (Φ 0) = qspGate 0 0 (Φ 0) := by simp [qspGate_eq]
    rw [hconst]
    exact eq_su2Matrix_of_mem_specialUnitaryGroup (qspGate_mem_specialUnitaryGroup 0 0 (Φ 0))
  | succ q ih =>
    have h0' : (fun i : Fin (q + 1) ↦ ω i.castSucc) 0 = 0 := h0
    have hstep' : ∀ k : Fin (q + 1), (k : ℕ) ≠ 0 →
        ω k.castSucc = 1 / 2 ∨ ω k.castSucc = -1 / 2 :=
      fun k hk ↦ hstep k.castSucc (by simpa using hk)
    obtain ⟨g, h, hseq⟩ := ih (fun i ↦ ω i.castSucc) (fun i ↦ Φ i.castSucc) h0' hstep'
    have hlast := hstep (Fin.last (q + 1)) (by simp)
    set ξ := Φ (Fin.last (q + 1))
    set aPlus : ℂ := (Real.cos ξ.varphi : ℂ) * (Real.cos ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.zeta)
    set aMinus : ℂ := -((Real.sin ξ.varphi : ℂ) * (Real.sin ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.eta))
    set bPlus : ℂ := -((Real.cos ξ.varphi : ℂ) * (Real.sin ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.zeta))
    set bMinus : ℂ := -((Real.sin ξ.varphi : ℂ) * (Real.cos ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.eta))
    let shift : Bool → (Fin (q + 1) → ℂ) → Fin (q + 2) → ℂ := fun s a j ↦
      if s then
        if h : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0
      else
        if h : (j : ℕ) ≤ q then a ⟨(j : ℕ), by omega⟩ else 0
    have hmul_shift : ∀ (s : Bool) (a : Fin (q + 1) → ℂ) (x : ℝ),
        Complex.exp (Complex.I * (((if s then (1 : ℝ) else -1) / 2 : ℝ) : ℂ) * (x : ℂ)) *
          halfFourier q a x = halfFourier (q + 1) (shift s a) x :=
      fun s a x ↦ exp_half_mul_halfFourier q a s x
    set sPos : Bool := decide (ω (Fin.last (q + 1)) = 1 / 2)
    have hsPos_val : ω (Fin.last (q + 1)) = (if sPos then (1 : ℝ) else -1) / 2 := by
      rcases hlast with h1 | h2
      · simp [sPos, h1]
      · have hsPos : sPos = false := decide_eq_false (by linarith)
        simp [hsPos, h2]
    let gNew : Fin (q + 2) → ℂ := fun j ↦
      aPlus * shift sPos g j + aMinus * shift (!sPos) g j -
        bPlus * shift sPos (fun i ↦ star (h i.rev)) j -
        bMinus * shift (!sPos) (fun i ↦ star (h i.rev)) j
    let hNew : Fin (q + 2) → ℂ := fun j ↦
      aPlus * shift sPos h j + aMinus * shift (!sPos) h j +
        bPlus * shift sPos (fun i ↦ star (g i.rev)) j +
        bMinus * shift (!sPos) (fun i ↦ star (g i.rev)) j
    refine ⟨gNew, hNew, fun x ↦ ?_⟩
    have hmem := qspSeq_mem_specialUnitaryGroup x (q + 1) ω Φ
    rw [eq_su2Matrix_of_mem_specialUnitaryGroup hmem]
    have hgate : qspGate x (ω (Fin.last (q + 1))) (Φ (Fin.last (q + 1))) =
        su2Matrix
          (aPlus * Complex.exp (Complex.I * ↑(ω (Fin.last (q + 1)) * x)) +
            aMinus * Complex.exp (-(Complex.I * ↑(ω (Fin.last (q + 1)) * x))))
          (bPlus * Complex.exp (Complex.I * ↑(ω (Fin.last (q + 1)) * x)) +
            bMinus * Complex.exp (-(Complex.I * ↑(ω (Fin.last (q + 1)) * x)))) :=
      qspGate_eq_su2Matrix x (ω (Fin.last (q + 1))) ξ
    have hexp_pos : Complex.exp (Complex.I * ↑(ω (Fin.last (q + 1)) * x)) =
        Complex.exp (Complex.I * (((if sPos then (1 : ℝ) else -1) / 2 : ℝ) : ℂ) * (x : ℂ)) := by
      rw [hsPos_val]; push_cast; congr 1; ring
    have hexp_neg : Complex.exp (-(Complex.I * ↑(ω (Fin.last (q + 1)) * x))) =
        Complex.exp (Complex.I * (((if !sPos then (1 : ℝ) else -1) / 2 : ℝ) : ℂ) * (x : ℂ)) := by
      rw [hsPos_val]; cases sPos <;> simp <;> congr 1 <;> ring
    have h00 : qspSeq x (q + 1) ω Φ 0 0 = halfFourier (q + 1) gNew x := by
      rw [qspSeq_succ, hgate, hseq x]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Matrix_apply_00, su2Matrix_apply_01,
        su2Matrix_apply_10, hexp_pos, hexp_neg, star_halfFourier]
      simp only [gNew, halfFourier_sub, halfFourier_add, halfFourier_smul, ← hmul_shift]
      ring
    have h01 : qspSeq x (q + 1) ω Φ 0 1 = halfFourier (q + 1) hNew x := by
      rw [qspSeq_succ, hgate, hseq x]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Matrix_apply_00, su2Matrix_apply_01,
        su2Matrix_apply_11, hexp_pos, hexp_neg, star_halfFourier]
      simp only [hNew, halfFourier_add, halfFourier_smul, ← hmul_shift]
      ring
    rw [h00, h01]

/-! ### Leading-coefficient orthogonality from unitarity (`main.tex:482, 522`) -/

/-- Highest-frequency orthogonality identity $g_n \overline{g_0} + h_n \overline{h_0} = 0$
implied by $|G(x)|^2 + |H(x)|^2 = 1$ for $n \ge 1$ (`main.tex:482, 522`). -/
theorem leading_orthogonality_of_unitary {n : ℕ} (hn : 1 ≤ n)
    {g h : Fin (n + 1) → ℂ}
    (hunit : ∀ x : ℝ, ‖halfFourier n g x‖ ^ 2 + ‖halfFourier n h x‖ ^ 2 = 1) :
    g (Fin.last n) * star (g 0) + h (Fin.last n) * star (h 0) = 0 := by
  let mkPoly : (Fin (n + 1) → ℂ) → ℂ[X] := fun a ↦
    ∑ j : Fin (n + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
  have hmk_coeff : ∀ (a : Fin (n + 1) → ℂ) (k : ℕ),
      (mkPoly a).coeff k = if hk : k ≤ n then a ⟨k, by omega⟩ else 0 := by
    intro a k
    change (Polynomial.lcoeff ℂ k) (mkPoly a) = _
    dsimp only [mkPoly]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · simp
      · intro j _ hj
        have hne : (j : ℕ) ≠ k := fun heq ↦ hj (Fin.ext heq)
        simp only [hne.symm, ↓reduceIte]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ (j : ℕ) := by omega
      simp only [hne, ↓reduceIte]
  have hmk_eval : ∀ (a : Fin (n + 1) → ℂ) (x : ℝ),
      halfFourier n a x =
        Complex.exp (-(Complex.I * ((n : ℝ) / 2 : ℝ) * (x : ℂ))) *
          (mkPoly a).eval (Complex.exp (Complex.I * (x : ℂ))) := by
    intro a x
    dsimp only [halfFourier, mkPoly]
    change _ = _ * (Polynomial.evalRingHom (Complex.exp (Complex.I * (x : ℂ)))) _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul,
      show Complex.exp (-(Complex.I * ↑((n : ℝ) / 2) * ↑x)) *
          (a j * Complex.exp (↑(j : ℕ) * (Complex.I * ↑x))) =
        a j * (Complex.exp (-(Complex.I * ↑((n : ℝ) / 2) * ↑x)) *
          Complex.exp (↑(j : ℕ) * (Complex.I * ↑x))) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  let gRev : Fin (n + 1) → ℂ := fun j ↦ star (g j.rev)
  let hRev : Fin (n + 1) → ℂ := fun j ↦ star (h j.rev)
  let P : ℂ[X] := mkPoly g * mkPoly gRev + mkPoly h * mkPoly hRev - Polynomial.X ^ n
  have hP_eval : ∀ x : ℝ, P.eval (Complex.exp (Complex.I * (x : ℂ))) = 0 := by
    intro x
    have hu : ((‖halfFourier n g x‖ ^ 2 : ℝ) : ℂ) + ((‖halfFourier n h x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hunit x
    have hnorm_g : ((‖halfFourier n g x‖ ^ 2 : ℝ) : ℂ) =
        halfFourier n g x * star (halfFourier n g x) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_h : ((‖halfFourier n h x‖ ^ 2 : ℝ) : ℂ) =
        halfFourier n h x * star (halfFourier n h x) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm_g, hnorm_h, star_halfFourier, star_halfFourier, hmk_eval g, hmk_eval gRev,
      hmk_eval h, hmk_eval hRev] at hu
    have hexp_sq : Complex.exp (-(Complex.I * ↑((n : ℝ) / 2) * ↑x)) *
        Complex.exp (-(Complex.I * ↑((n : ℝ) / 2) * ↑x)) =
        (Complex.exp (Complex.I * ↑x) ^ n)⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    have hfac : (Complex.exp (Complex.I * ↑x) ^ n)⁻¹ *
        ((mkPoly g).eval (Complex.exp (Complex.I * ↑x)) *
            (mkPoly gRev).eval (Complex.exp (Complex.I * ↑x)) +
          (mkPoly h).eval (Complex.exp (Complex.I * ↑x)) *
            (mkPoly hRev).eval (Complex.exp (Complex.I * ↑x))) = 1 := by
      rw [← hexp_sq]
      linear_combination hu
    have hne : Complex.exp (Complex.I * ↑x) ^ n ≠ 0 := pow_ne_zero n (Complex.exp_ne_zero _)
    have heq := congr_arg (fun w ↦ Complex.exp (Complex.I * ↑x) ^ n * w) hfac
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at heq
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact heq
  have hP0 : P = 0 := poly_eq_zero_of_eval_exp_eq_zero hP_eval
  have hc2n : P.coeff (2 * n) = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hmul_coeff : ∀ a b : Fin (n + 1) → ℂ,
      (mkPoly a * mkPoly b).coeff (2 * n) = a (Fin.last n) * b (Fin.last n) := by
    intro a b
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single n]
    · simp only [hmk_coeff, le_rfl, ↓reduceDIte, show 2 * n - n = n by omega]
      rfl
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      by_cases hle : k ≤ n
      · have hgt : ¬(2 * n - k ≤ n) := by omega
        simp [hmk_coeff, hgt]
      · simp [hmk_coeff, hle]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    hmul_coeff, show ¬(2 * n = n) by omega, ↓reduceIte, sub_zero] at hc2n
  simpa [gRev, hRev, Fin.rev_last] using hc2n

/-! ### Explicit peeling step and recursive synthesis -/

/-- Solve the rank-$\le 1$ homogeneous $2 \times 2$ linear system
$\bar{u} a_1 + v b_1 = 0$, $\bar{u} a_2 + v b_2 = 0$ with $|u|^2 + |v|^2 = 1$ explicitly in
$O(1)$ operations. -/
noncomputable def solveUnitKernel (a₁ b₁ a₂ b₂ : ℂ) : ℂ × ℂ :=
  if a₁ ≠ 0 ∨ b₁ ≠ 0 then
    let r : ℝ := Real.sqrt (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2)
    (star b₁ / (r : ℂ), -a₁ / (r : ℂ))
  else if a₂ ≠ 0 ∨ b₂ ≠ 0 then
    let r : ℝ := Real.sqrt (‖a₂‖ ^ 2 + ‖b₂‖ ^ 2)
    (star b₂ / (r : ℂ), -a₂ / (r : ℂ))
  else
    (1, 0)

theorem solveUnitKernel_spec {a₁ b₁ a₂ b₂ : ℂ} (hdet : a₁ * b₂ = b₁ * a₂) :
    let uv := solveUnitKernel a₁ b₁ a₂ b₂
    ‖uv.1‖ ^ 2 + ‖uv.2‖ ^ 2 = 1 ∧
      star uv.1 * a₁ + uv.2 * b₁ = 0 ∧
      star uv.1 * a₂ + uv.2 * b₂ = 0 := by
  dsimp only [solveUnitKernel]
  split_ifs with h1 h2
  · set r : ℝ := Real.sqrt (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2)
    have hpos : 0 < ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := by
      rcases h1 with ha | hb
      · have : 0 < ‖a₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
        linarith [sq_nonneg ‖b₁‖]
      · have : 0 < ‖b₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
        linarith [sq_nonneg ‖a₁‖]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hrstar : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    refine ⟨?_, ?_, ?_⟩
    · simp only [norm_div, norm_star, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, div_pow, ← add_div, hr_sq]
      rw [add_comm, div_self (ne_of_gt hpos)]
    · simp only [star_div₀, star_star, hrstar]
      field_simp [hrC]; ring
    · simp only [star_div₀, star_star, hrstar]
      field_simp [hrC]; linear_combination hdet.symm
  · push Not at h1
    rcases h1 with ⟨ha1, hb1⟩
    subst ha1; subst hb1
    set r : ℝ := Real.sqrt (‖a₂‖ ^ 2 + ‖b₂‖ ^ 2)
    have hpos : 0 < ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 := by
      rcases h2 with ha | hb
      · have : 0 < ‖a₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
        linarith [sq_nonneg ‖b₂‖]
      · have : 0 < ‖b₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
        linarith [sq_nonneg ‖a₂‖]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hrstar : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    refine ⟨?_, ?_, ?_⟩
    · simp only [norm_div, norm_star, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, div_pow, ← add_div, hr_sq]
      rw [add_comm, div_self (ne_of_gt hpos)]
    · simp
    · simp only [star_div₀, star_star, hrstar]
      field_simp [hrC]; ring
  · push Not at h1 h2
    simp [h1.1, h1.2, h2.1, h2.2]

/-- Single peeling step (`main.tex:485-525`): given a degree-$(n+1)$ $SU(2)$-valued half-Fourier
pair $(g, h)$ and $\omega \in \{1/2, -1/2\}$, explicitly computes pulse parameters $\xi$ (with
$\kappa = 0$) and reduced degree-$n$ coefficients $(g', h')$ such that
`su2Matrix (halfFourier (n+1) g x) (halfFourier (n+1) h x)` equals
`qspGate x ω ξ * su2Matrix (halfFourier n g' x) (halfFourier n h' x)`. -/
noncomputable def peelStep (n : ℕ) (ω : ℝ) (g h : Fin (n + 2) → ℂ) :
    PulseParams × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
  let uv :=
    if ω = 1 / 2 then
      solveUnitKernel (g 0) (star (h (Fin.last (n + 1))))
        (h 0) (-(star (g (Fin.last (n + 1)))))
    else
      solveUnitKernel (g (Fin.last (n + 1))) (star (h 0))
        (h (Fin.last (n + 1))) (-(star (g 0)))
  let zyz := zyzParamsOfSU2 uv.1 uv.2
  let ξ : PulseParams := ⟨zyz.1, zyz.2.1, zyz.2.2, 0⟩
  let gRot : Fin (n + 2) → ℂ := fun j ↦ star uv.1 * g j + uv.2 * star (h j.rev)
  let hRot : Fin (n + 2) → ℂ := fun j ↦ star uv.1 * h j - uv.2 * star (g j.rev)
  if ω = 1 / 2 then
    (ξ, fun j ↦ gRot j.succ, fun j ↦ hRot j.succ)
  else
    (ξ, fun j ↦ gRot j.castSucc, fun j ↦ hRot j.castSucc)

/-- Correctness of one peeling step `peelStep`. -/
theorem peelStep_spec (n : ℕ) {ω : ℝ} (hω : ω = 1 / 2 ∨ ω = -1 / 2)
    (g h : Fin (n + 2) → ℂ)
    (hunit : ∀ x : ℝ, ‖halfFourier (n + 1) g x‖ ^ 2 + ‖halfFourier (n + 1) h x‖ ^ 2 = 1) :
    let res := peelStep n ω g h
    (∀ x : ℝ, ‖halfFourier n res.2.1 x‖ ^ 2 + ‖halfFourier n res.2.2 x‖ ^ 2 = 1) ∧
    (∀ x : ℝ, su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) =
      qspGate x ω res.1 * su2Matrix (halfFourier n res.2.1 x) (halfFourier n res.2.2 x)) := by
  have hortho := leading_orthogonality_of_unitary (Nat.succ_pos n) hunit
  have hortho_conj : g 0 * star (g (Fin.last (n + 1))) + h 0 * star (h (Fin.last (n + 1))) = 0 := by
    have := congr_arg star hortho
    simpa [star_add, star_mul, mul_comm] using this
  have hdet_pos :
      g 0 * (-(star (g (Fin.last (n + 1))))) =
        star (h (Fin.last (n + 1))) * h 0 := by
    linear_combination -hortho_conj
  have hdet_neg :
      g (Fin.last (n + 1)) * (-(star (g 0))) =
        star (h 0) * h (Fin.last (n + 1)) := by
    linear_combination -hortho
  set uv :=
    if ω = 1 / 2 then
      solveUnitKernel (g 0) (star (h (Fin.last (n + 1))))
        (h 0) (-(star (g (Fin.last (n + 1)))))
    else
      solveUnitKernel (g (Fin.last (n + 1))) (star (h 0))
        (h (Fin.last (n + 1))) (-(star (g 0)))
  have huv_norm : ‖uv.1‖ ^ 2 + ‖uv.2‖ ^ 2 = 1 := by
    by_cases h1 : ω = 1 / 2
    · simp only [uv, h1, ↓reduceIte]
      exact (solveUnitKernel_spec hdet_pos).1
    · simp only [uv, h1, ↓reduceIte]
      exact (solveUnitKernel_spec hdet_neg).1
  set zyz := zyzParamsOfSU2 uv.1 uv.2
  set ξ : PulseParams := ⟨zyz.1, zyz.2.1, zyz.2.2, 0⟩
  have hA : zyzGate ξ.zeta ξ.eta ξ.varphi = su2Matrix uv.1 uv.2 :=
    zyzGate_zyzParamsOfSU2 huv_norm
  have hA_su2 : su2Matrix uv.1 uv.2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (su2Matrix_mem_specialUnitaryGroup_iff uv.1 uv.2).mpr huv_norm
  have hgate_eq : ∀ x : ℝ, qspGate x ω ξ = su2Matrix uv.1 uv.2 * expPauliZ (ω * x) := by
    intro x
    simp [qspGate_eq, ξ, hA, expPauliY_zero]
  set gRot : Fin (n + 2) → ℂ := fun j ↦ star uv.1 * g j + uv.2 * star (h j.rev)
  set hRot : Fin (n + 2) → ℂ := fun j ↦ star uv.1 * h j - uv.2 * star (g j.rev)
  have hstarA : star (su2Matrix uv.1 uv.2) = su2Matrix (star uv.1) (-uv.2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply, su2Matrix_apply_00, su2Matrix_apply_01, su2Matrix_apply_10,
        su2Matrix_apply_11]
  have hmul_starA : ∀ x : ℝ,
      star (su2Matrix uv.1 uv.2) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) =
        su2Matrix (halfFourier (n + 1) gRot x) (halfFourier (n + 1) hRot x) := by
    intro x
    have hmem : star (su2Matrix uv.1 uv.2) *
        su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      have hUmem : su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        (su2Matrix_mem_specialUnitaryGroup_iff _ _).mpr (hunit x)
      have hstar_mem : star (su2Matrix uv.1 uv.2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        rw [hstarA, su2Matrix_mem_specialUnitaryGroup_iff]
        simpa using huv_norm
      exact Submonoid.mul_mem _ hstar_mem hUmem
    rw [eq_su2Matrix_of_mem_specialUnitaryGroup hmem]
    have h00 : (star (su2Matrix uv.1 uv.2) *
        su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x)) 0 0 =
        halfFourier (n + 1) gRot x := by
      rw [hstarA]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Matrix_apply_00, su2Matrix_apply_01,
        su2Matrix_apply_10, gRot, halfFourier_add, halfFourier_smul, ← star_halfFourier]
      ring
    have h01 : (star (su2Matrix uv.1 uv.2) *
        su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x)) 0 1 =
        halfFourier (n + 1) hRot x := by
      rw [hstarA]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Matrix_apply_00, su2Matrix_apply_01,
        su2Matrix_apply_11, hRot, halfFourier_sub, halfFourier_smul, ← star_halfFourier]
      ring
    rw [h00, h01]
  have hpeel_main : ∀ x : ℝ,
      let res := peelStep n ω g h
      star (qspGate x ω res.1) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) =
        su2Matrix (halfFourier n res.2.1 x) (halfFourier n res.2.2 x) := by
    intro x
    have hinv_gate : star (qspGate x ω ξ) = expPauliZ (-(ω * x)) * star (su2Matrix uv.1 uv.2) := by
      rw [hgate_eq x, star_mul, expPauliZ_neg]
    have hLHS_mem : star (qspGate x ω ξ) *
        su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      have hUmem := (su2Matrix_mem_specialUnitaryGroup_iff _ _).mpr (hunit x)
      have hstar_mem : star (qspGate x ω ξ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        rw [hinv_gate]
        refine Submonoid.mul_mem _ (expPauliZ_mem_specialUnitaryGroup _) ?_
        rw [hstarA, su2Matrix_mem_specialUnitaryGroup_iff]; simpa using huv_norm
      exact Submonoid.mul_mem _ hstar_mem hUmem
    by_cases h1 : ω = 1 / 2
    · have hk := solveUnitKernel_spec hdet_pos
      have hg0 : gRot 0 = 0 := by
        simp only [gRot, uv, h1, ↓reduceIte, Fin.rev_zero]
        exact hk.2.1
      have hh0 : hRot 0 = 0 := by
        have h22 := hk.2.2
        simp only [hRot, uv, h1, ↓reduceIte, Fin.rev_zero]
        linear_combination h22
      have hshift : ∀ a : Fin (n + 2) → ℂ, a 0 = 0 →
          Complex.exp (-(Complex.I * ↑(ω * x))) * halfFourier (n + 1) a x =
            halfFourier n (fun j ↦ a j.succ) x := by
        intro a ha0
        unfold halfFourier
        rw [Fin.sum_univ_succ, ha0, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show Complex.exp (-(Complex.I * ↑(ω * x))) *
            (a j.succ * Complex.exp (Complex.I * ↑(((2 * (j.succ : ℕ) : ℝ) - ↑(n + 1)) / 2) * ↑x)) =
          a j.succ * (Complex.exp (-(Complex.I * ↑(ω * x))) *
            Complex.exp (Complex.I * ↑(((2 * (j.succ : ℕ) : ℝ) - ↑(n + 1)) / 2) * ↑x)) by ring,
          ← Complex.exp_add]
        congr 2; rw [h1, Fin.val_succ]; push_cast; ring
      have hres : peelStep n ω g h = (ξ, fun j ↦ gRot j.succ, fun j ↦ hRot j.succ) := by
        simp only [peelStep, h1, ↓reduceIte, ξ, zyz, gRot, hRot, uv]
      rw [hres]
      dsimp only
      rw [eq_su2Matrix_of_mem_specialUnitaryGroup hLHS_mem]
      have hprod : star (qspGate x ω ξ) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) =
          expPauliZ (-(ω * x)) *
            su2Matrix (halfFourier (n + 1) gRot x) (halfFourier (n + 1) hRot x) := by
        rw [hinv_gate, Matrix.mul_assoc, hmul_starA x]
      have h00 : (star (qspGate x ω ξ) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x)) 0 0 =
          halfFourier n (fun j ↦ gRot j.succ) x := by
        rw [hprod]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, su2Matrix_apply_00,
          Matrix.of_apply]
        norm_num
        rw [← Complex.ofReal_mul]
        exact hshift gRot hg0
      have h01 : (star (qspGate x ω ξ) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x)) 0 1 =
          halfFourier n (fun j ↦ hRot j.succ) x := by
        rw [hprod]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, su2Matrix_apply_01,
          Matrix.of_apply]
        norm_num
        rw [← Complex.ofReal_mul]
        exact hshift hRot hh0
      rw [h00, h01]
    · have h2 : ω = -1 / 2 := hω.resolve_left h1
      have hk := solveUnitKernel_spec hdet_neg
      have hglast : gRot (Fin.last (n + 1)) = 0 := by
        simp only [gRot, uv, h1, ↓reduceIte, Fin.rev_last]
        exact hk.2.1
      have hhlast : hRot (Fin.last (n + 1)) = 0 := by
        have h22 := hk.2.2
        simp only [hRot, uv, h1, ↓reduceIte, Fin.rev_last]
        linear_combination h22
      have hshift : ∀ a : Fin (n + 2) → ℂ, a (Fin.last (n + 1)) = 0 →
          Complex.exp (-(Complex.I * ↑(ω * x))) * halfFourier (n + 1) a x =
            halfFourier n (fun j ↦ a j.castSucc) x := by
        intro a halast
        unfold halfFourier
        rw [Fin.sum_univ_castSucc, halast, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show Complex.exp (-(Complex.I * ↑(ω * x))) *
            (a j.castSucc *
              Complex.exp (Complex.I * ↑(((2 * (j.castSucc : ℕ) : ℝ) - ↑(n + 1)) / 2) * ↑x)) =
          a j.castSucc * (Complex.exp (-(Complex.I * ↑(ω * x))) *
            Complex.exp (Complex.I * ↑(((2 * (j.castSucc : ℕ) : ℝ) - ↑(n + 1)) / 2) * ↑x)) by
              ring,
          ← Complex.exp_add]
        congr 2; rw [h2, Fin.val_castSucc]; push_cast; ring
      have hres : peelStep n ω g h = (ξ, fun j ↦ gRot j.castSucc, fun j ↦ hRot j.castSucc) := by
        simp only [peelStep, h1, ↓reduceIte, ξ, zyz, gRot, hRot, uv]
      rw [hres]
      dsimp only
      rw [eq_su2Matrix_of_mem_specialUnitaryGroup hLHS_mem]
      have hprod : star (qspGate x ω ξ) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) =
          expPauliZ (-(ω * x)) *
            su2Matrix (halfFourier (n + 1) gRot x) (halfFourier (n + 1) hRot x) := by
        rw [hinv_gate, Matrix.mul_assoc, hmul_starA x]
      have h00 : (star (qspGate x ω ξ) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x)) 0 0 =
          halfFourier n (fun j ↦ gRot j.castSucc) x := by
        rw [hprod]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, su2Matrix_apply_00,
          Matrix.of_apply]
        norm_num
        rw [← Complex.ofReal_mul]
        exact hshift gRot hglast
      have h01 : (star (qspGate x ω ξ) *
          su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x)) 0 1 =
          halfFourier n (fun j ↦ hRot j.castSucc) x := by
        rw [hprod]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, su2Matrix_apply_01,
          Matrix.of_apply]
        norm_num
        rw [← Complex.ofReal_mul]
        exact hshift hRot hhlast
      rw [h00, h01]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hmem : star (qspGate x ω (peelStep n ω g h).1) *
        su2Matrix (halfFourier (n + 1) g x) (halfFourier (n + 1) h x) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      have hUmem := (su2Matrix_mem_specialUnitaryGroup_iff _ _).mpr (hunit x)
      have hGmem := qspGate_mem_specialUnitaryGroup x ω (peelStep n ω g h).1
      have hGstar : star (qspGate x ω (peelStep n ω g h).1) ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        have hGunit := Matrix.specialUnitaryGroup_le_unitaryGroup hGmem
        rw [Matrix.mem_specialUnitaryGroup_iff]
        refine ⟨?_, ?_⟩
        · rw [Matrix.mem_unitaryGroup_iff, star_star]
          exact Matrix.mem_unitaryGroup_iff'.mp hGunit
        · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
            (Matrix.mem_specialUnitaryGroup_iff.mp hGmem).2, star_one]
      exact Submonoid.mul_mem _ hGstar hUmem
    rw [hpeel_main x, su2Matrix_mem_specialUnitaryGroup_iff] at hmem
    exact hmem
  · have hGunit := Matrix.specialUnitaryGroup_le_unitaryGroup
      (qspGate_mem_specialUnitaryGroup x ω (peelStep n ω g h).1)
    rw [← hpeel_main x, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hGunit, Matrix.one_mul]

/-- Explicit recursive pulse-angle extraction algorithm (`main.tex:482-525`):
given $(g, h)$ of degree $q$ and a frequency schedule $\boldsymbol{\omega}$, produces the
$q + 1$ pulse parameter tuples $\boldsymbol{\Phi}$. -/
noncomputable def peelPulses :
    (q : ℕ) → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℂ) → (Fin (q + 1) → ℂ) →
      (Fin (q + 1) → PulseParams)
  | 0, _, g, h =>
      let zyz := zyzParamsOfSU2 (g 0) (h 0)
      fun _ ↦ ⟨zyz.1, zyz.2.1, zyz.2.2, 0⟩
  | q + 1, ω, g, h =>
      let res := peelStep q (ω (Fin.last (q + 1))) g h
      let prev := peelPulses q (fun i ↦ ω i.castSucc) res.2.1 res.2.2
      Fin.snoc prev res.1

/-- Arithmetic operation count model for `peelPulses` matching `main.tex:525`
("To obtain the pulses, $\mathcal{O}(q^2)$ arithmetic operations are used"):
each degree-$k$ step computes $2(k+1)$ rotated coefficients in $O(k)$ ops plus $O(1)$
transcendental/algebraic angle evaluations. -/
def peelPulsesOpCount : ℕ → ℕ
  | 0 => 4
  | q + 1 => peelPulsesOpCount q + (4 * (q + 2) + 12)

/-- The explicit peeling algorithm performs $\mathcal{O}(q^2)$ arithmetic operations
(`main.tex:525`). -/
theorem peelPulsesOpCount_le (q : ℕ) :
    peelPulsesOpCount q ≤ 4 * (q + 1) ^ 2 + 12 * (q + 1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    simp only [peelPulsesOpCount]
    nlinarith

/-- Full $SU(2)$ peeling synthesis for any half-Fourier pair $(g, h)$ and any schedule with
$\omega_0 = 0$ and $\omega_k \in \{1/2, -1/2\}$ ($1 \le k \le q$). -/
theorem su2_halfFourier_peel_synthesis (q : ℕ) (ω : Fin (q + 1) → ℝ)
    (h0 : ω 0 = 0) (hstep : ∀ k : Fin (q + 1), (k : ℕ) ≠ 0 → ω k = 1 / 2 ∨ ω k = -1 / 2)
    (g h : Fin (q + 1) → ℂ)
    (hunit : ∀ x : ℝ, ‖halfFourier q g x‖ ^ 2 + ‖halfFourier q h x‖ ^ 2 = 1) :
    ∀ x : ℝ,
      qspSeq x q ω (peelPulses q ω g h) =
        su2Matrix (halfFourier q g x) (halfFourier q h x) := by
  induction q with
  | zero =>
    intro x
    have h0norm : ‖g 0‖ ^ 2 + ‖h 0‖ ^ 2 = 1 := by simpa [halfFourier_zero] using hunit 0
    simp only [qspSeq_zero, peelPulses, qspGate_eq, h0, zero_mul, neg_zero, expPauliZ_zero,
      expPauliY_zero, Matrix.mul_one, halfFourier_zero]
    exact zyzGate_zyzParamsOfSU2 h0norm
  | succ q ih =>
    intro x
    have hlast := hstep (Fin.last (q + 1)) (by simp)
    have hps := peelStep_spec q hlast g h hunit
    have h0' : (fun i : Fin (q + 1) ↦ ω i.castSucc) 0 = 0 := h0
    have hstep' : ∀ k : Fin (q + 1), (k : ℕ) ≠ 0 →
        ω k.castSucc = 1 / 2 ∨ ω k.castSucc = -1 / 2 :=
      fun k hk ↦ hstep k.castSucc (by simpa using hk)
    have hih := ih (fun i ↦ ω i.castSucc) h0' hstep'
      (peelStep q (ω (Fin.last (q + 1))) g h).2.1
      (peelStep q (ω (Fin.last (q + 1))) g h).2.2 hps.1 x
    rw [qspSeq_succ]
    have hlastP : peelPulses (q + 1) ω g h (Fin.last (q + 1)) =
        (peelStep q (ω (Fin.last (q + 1))) g h).1 := by
      simp only [peelPulses, Fin.snoc_last]
    have hcast : (fun i : Fin (q + 1) ↦ peelPulses (q + 1) ω g h i.castSucc) =
        peelPulses q (fun i ↦ ω i.castSucc)
          (peelStep q (ω (Fin.last (q + 1))) g h).2.1
          (peelStep q (ω (Fin.last (q + 1))) g h).2.2 := by
      funext i
      simp only [peelPulses, Fin.snoc_castSucc]
    rw [hlastP, hcast, hih, ← hps.2 x]

/-! ### Theorem 1 (`lem:qsp2`, `main.tex:170-172`) -/

/-- Constructive single-qubit Fourier synthesis for any frequency schedule $\boldsymbol{\omega}$
with $\omega_0 = 0$ and $\omega_k \in \{1/2, -1/2\}$ (covers both Theorem 1's `altFreq` and
Theorem 2's `altFreqOp`, holding for all $x \in \mathbb{R}$). -/
theorem singleQubit_fourier_synthesis_schedule (d : ℕ) (c : ℤ → ℂ)
    (ω : Fin (2 * d + 1) → ℝ) (h0 : ω 0 = 0)
    (hstep : ∀ k : Fin (2 * d + 1), (k : ℕ) ≠ 0 → ω k = 1 / 2 ∨ ω k = -1 / 2)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ 1) :
    ∃ Φ : Fin (2 * d + 1) → PulseParams, ∀ x : ℝ,
      qspSeq x (2 * d) ω Φ 0 0 = fourierSeries d c x := by
  obtain ⟨b, hsu2⟩ := complementary_fourier_series d c hbound
  let g : Fin (2 * d + 1) → ℂ := fun j ↦ c ((j : ℤ) - (d : ℤ))
  let h : Fin (2 * d + 1) → ℂ := fun j ↦ b ((j : ℤ) - (d : ℤ))
  have hunit : ∀ x : ℝ, ‖halfFourier (2 * d) g x‖ ^ 2 + ‖halfFourier (2 * d) h x‖ ^ 2 = 1 := by
    intro x
    rw [halfFourier_even_eq_fourierSeries, halfFourier_even_eq_fourierSeries]
    exact (su2Matrix_mem_specialUnitaryGroup_iff _ _).mp (hsu2 x)
  refine ⟨peelPulses (2 * d) ω g h, fun x ↦ ?_⟩
  rw [su2_halfFourier_peel_synthesis (2 * d) ω h0 hstep g h hunit x,
    su2Matrix_apply_00, halfFourier_even_eq_fourierSeries]

theorem altFreq_zero (q : ℕ) : altFreq q 0 = 0 := by
  simp [altFreq_eq]

theorem altFreq_step (q : ℕ) (k : Fin (q + 1)) (hk : (k : ℕ) ≠ 0) :
    altFreq q k = 1 / 2 ∨ altFreq q k = -1 / 2 := by
  simp only [altFreq_eq, hk, ↓reduceIte]
  rcases Nat.even_or_odd (k : ℕ) with he | ho
  · left; rw [he.neg_one_pow]
  · right; rw [ho.neg_one_pow]

theorem altFreqOp_zero (q : ℕ) : altFreqOp q 0 = 0 := by
  simp [altFreqOp_eq]

theorem altFreqOp_step (q : ℕ) (k : Fin (q + 1)) (hk : (k : ℕ) ≠ 0) :
    altFreqOp q k = 1 / 2 ∨ altFreqOp q k = -1 / 2 := by
  simp only [altFreqOp_eq, hk, ↓reduceIte]
  rcases Nat.even_or_odd ((k : ℕ) - 1) with he | ho
  · left; rw [he.neg_one_pow]
  · right; rw [ho.neg_one_pow]

/-- **Theorem 1** (`lem:qsp2`, `main.tex:170-172`): *Single-qubit Fourier series synthesis*.
Given $\tilde{g}_q(x) = \sum_{m=-q/2}^{q/2} c_m e^{imx}$ with $q = 2d$ even, there exist
$\boldsymbol{\omega}$ and $\boldsymbol{\Phi}$ such that
$\langle 0 | \mathcal{R}(x, \boldsymbol{\omega}, \boldsymbol{\Phi}) | 0 \rangle = \tilde{g}_q(x)$
for all $|x| \le \pi$ if and only if $|\tilde{g}_q(x)| \le 1$ for all $|x| \le \pi$. -/
theorem singleQubit_fourier_synthesis_iff (d : ℕ) (c : ℤ → ℂ) :
    (∃ (ω : Fin (2 * d + 1) → ℝ) (Φ : Fin (2 * d + 1) → PulseParams),
        ∀ x ∈ Set.Icc (-Real.pi) Real.pi, qspSeq x (2 * d) ω Φ 0 0 = fourierSeries d c x) ↔
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ 1) := by
  constructor
  · rintro ⟨ω, Φ, hEq⟩ x hx
    rw [← hEq x hx]
    exact norm_qspSeq_zero_zero_le_one x (2 * d) ω Φ
  · intro hbound
    obtain ⟨Φ, hΦ⟩ := singleQubit_fourier_synthesis_schedule d c (altFreq (2 * d))
      (altFreq_zero (2 * d)) (altFreq_step (2 * d)) hbound
    exact ⟨altFreq (2 * d), Φ, fun x _ ↦ hΦ x⟩

/-- **Theorem 1** ("Moreover" clause, `main.tex:171`): when $|\tilde{g}_{2d}(x)| \le 1$ on
$[-\pi, \pi]$, the canonical alternating schedule $\omega_0 = 0$, $\omega_k = (-1)^k / 2$
suffices, and the identity holds for all $x \in \mathbb{R}$. -/
theorem singleQubit_fourier_synthesis_altFreq (d : ℕ) (c : ℤ → ℂ)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ 1) :
    ∃ Φ : Fin (2 * d + 1) → PulseParams, ∀ x : ℝ,
      qspSeq x (2 * d) (altFreq (2 * d)) Φ 0 0 = fourierSeries d c x :=
  singleQubit_fourier_synthesis_schedule d c (altFreq (2 * d))
    (altFreq_zero (2 * d)) (altFreq_step (2 * d)) hbound

/-- Renormalization error bound (`main.tex:175`): if $|g(x)| \le 1$ and
$|g(x) - \tilde{g}_q(x)| \le \varepsilon$ on $[-\pi, \pi]$ ($\varepsilon \ge 0$), then the
rescaled series $\tilde{g}_q(x)/(1+\varepsilon)$ satisfies Theorem 1's normalization bound
and approximates $g(x)$ within $2\varepsilon$. -/
theorem renormalized_fourier_approx {g gtilde : ℝ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖g x‖ ≤ 1)
    (herr : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖g x - gtilde x‖ ≤ ε) :
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖gtilde x / ((1 + ε : ℝ) : ℂ)‖ ≤ 1) ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖g x - gtilde x / ((1 + ε : ℝ) : ℂ)‖ ≤ 2 * ε) := by
  have h1pos : 0 < 1 + ε := by linarith
  have h1C : ((1 + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1pos)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have htri : ‖gtilde x‖ ≤ 1 + ε := by
      have hsub : ‖gtilde x‖ - ‖g x‖ ≤ ‖g x - gtilde x‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le (gtilde x) (g x)
      linarith [hg x hx, herr x hx]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1pos]
    exact (div_le_one h1pos).mpr htri
  · have hrewrite : g x - gtilde x / ((1 + ε : ℝ) : ℂ) =
        ((g x - gtilde x) + (ε : ℂ) * g x) / ((1 + ε : ℝ) : ℂ) := by
      field_simp [h1C]; push_cast; ring
    rw [hrewrite, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1pos]
    have hnum : ‖(g x - gtilde x) + (ε : ℂ) * g x‖ ≤ 2 * ε := by
      calc
        ‖(g x - gtilde x) + (ε : ℂ) * g x‖ ≤ ‖g x - gtilde x‖ + ‖(ε : ℂ) * g x‖ :=
          norm_add_le _ _
        _ = ‖g x - gtilde x‖ + ε * ‖g x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
        _ ≤ ε + ε * 1 := add_le_add (herr x hx) (mul_le_mul_of_nonneg_left (hg x hx) hε)
        _ = 2 * ε := by ring
    exact (div_le_iff₀ h1pos).mpr (by nlinarith)

end Papers.arxiv_2206_02826
