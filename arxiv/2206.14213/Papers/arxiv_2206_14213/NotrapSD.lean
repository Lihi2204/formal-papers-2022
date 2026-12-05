module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas PD Sawaya, Joonsuk Huh, "Improved
   resource-tunable near-term quantum algorithms for transition probabilities, with applications
   in physics and variational quantum linear algebra", arXiv:2206.14213,
   https://arxiv.org/abs/2206.14213, DOI: https://doi.org/10.1002/qute.202300042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14213.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-Depth Algorithm NOTraP-SD and Ibe et al. Reconstruction (`arXiv:2206.14213`)

Formalizes Section 2.1 and Section 3.1 of
Nicolas PD Sawaya and Joonsuk Huh (`arXiv:2206.14213`):

- The four circuit overlap observables `W₁, W₂, W₃, W₄` (Eq. `\eqref{eq:w1234}`), unitarity of
  their defining operators, and their `[0, 1]` bounds on unit states.
- The orthogonal-state transition probability reconstruction of Ibe et al.
  (Eq. `\eqref{eq:aAb_sq_1}`), its exact rearranged form, and a concrete counterexample to the
  literal coefficient written in Eq. `\eqref{eq:aAb_sq_2}` (`main.tex:231`) together with the
  repaired identity.
- A concrete counterexample showing that the un-orthogonalized Ibe reconstruction fails when
  `⟨a | b⟩ ≠ 0`.
- The main **NOTraP-SD** correctness theorem (`notrapSDRecon_eq_transProb`): combining Lemmas 1--2
  with Eq. `\eqref{eq:aAb_sq_1}` recovers `|⟨a | A | b⟩|²` exactly for arbitrary (possibly
  non-orthogonal) states `|a⟩`, `|b⟩`.
- The distinct circuit count `N_W = N_P + 3/2 * (N_P - 1) * N_P = (3 N_P² - N_P) / 2`
  (Eq. `\eqref{eq:NW}`, `main.tex:237,285`).

## Main definitions

- `ibeU2`, `ibeU3`: unitary cross-term operators `1/2 (I ± i P)(I ± i Q)`.
- `ibeW1`, `ibeW2`, `ibeW3`, `ibeW4`: the four overlap probabilities of Eq. `\eqref{eq:w1234}`.
- `ibeRecon`, `ibeReconRearranged`, `ibeReconLiteralEq6`: Eq. `\eqref{eq:aAb_sq_1}`, its exact
  rearranged equivalent, and the literal formula printed in Eq. `\eqref{eq:aAb_sq_2}`.
- `notrapSDRecon`, `notrapSDReconRearranged`: NOTraP-SD reconstructions on `(|acute a⟩, |grave b⟩,
  dot P_k)`.

## Main results

- `ibeU2_mem_unitaryGroup`, `ibeU3_mem_unitaryGroup`: unitarity of `ibeU2` and `ibeU3`.
- `ibe_cross_term_of_orthogonal`: exact cross-term formula for orthogonal states.
- `ibeRecon_eq_transProb_of_orthogonal`, `ibeReconRearranged_eq_transProb_of_orthogonal`.
- `ibeReconLiteralEq6_counterexample`: refutes the literal `W₁` coefficient in `main.tex:231`.
- `ibeRecon_nonorthogonal_counterexample`: demonstrates failure without ancilla orthogonalization.
- `notrapSDRecon_eq_transProb`, `notrapSDReconRearranged_eq_transProb`: exactness of NOTraP-SD
  for arbitrary non-orthogonal states.
- `notrapSDCircuitCount_real`: `(N_P : ℝ) + 3/2 * (N_P - 1) * N_P = (3 N_P² - N_P) / 2`.
-/

public section

namespace Papers.arxiv_2206_14213

open Complex Matrix
open scoped BigOperators

section TriangularSumHelper

/-- Reindexing identity swapping the order of a strictly triangular double sum over `Fin m`. -/
theorem sum_filter_lt_swap {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), f k l =
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l), f l k := by
  have hL :
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), f k l =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1), f p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_filter]
  have hR :
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l), f l k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), f p.2 p.1 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.fst_swap, Prod.snd_swap] using hp
  · intro p _
    rfl

end TriangularSumHelper

section IbeOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cross-term operator `1/2 (I + i P)(I + i Q)` appearing in `W₂` (Eq. `\eqref{eq:w1234}`). -/
noncomputable def ibeU2 (P Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • ((1 + Complex.I • P) * (1 + Complex.I • Q))

/-- The cross-term operator `1/2 (I - i P)(I - i Q)` appearing in `W₃` (Eq. `\eqref{eq:w1234}`). -/
noncomputable def ibeU3 (P Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • ((1 - Complex.I • P) * (1 - Complex.I • Q))

/-- Observable `W₁^(k) = |⟨a | P_k | b⟩|²` (Eq. `\eqref{eq:w1234}`, `main.tex:207`). -/
noncomputable def ibeW1 (a b : EuclideanSpace ℂ ι) (P : Matrix ι ι ℂ) : ℝ :=
  transProb a b P

/-- Observable `W₂^(kl) = |⟨a | 1/2 (I + i P_k)(I + i P_l) | b⟩|²`
(Eq. `\eqref{eq:w1234}`, `main.tex:208`). -/
noncomputable def ibeW2 (a b : EuclideanSpace ℂ ι) (P Q : Matrix ι ι ℂ) : ℝ :=
  transProb a b (ibeU2 P Q)

/-- Observable `W₃^(kl) = |⟨a | 1/2 (I - i P_k)(I - i P_l) | b⟩|²`
(Eq. `\eqref{eq:w1234}`, `main.tex:209`). -/
noncomputable def ibeW3 (a b : EuclideanSpace ℂ ι) (P Q : Matrix ι ι ℂ) : ℝ :=
  transProb a b (ibeU3 P Q)

/-- Observable `W₄^(kl) = |⟨a | P_k P_l | b⟩|²` (Eq. `\eqref{eq:w1234}`, `main.tex:210`). -/
noncomputable def ibeW4 (a b : EuclideanSpace ℂ ι) (P Q : Matrix ι ι ℂ) : ℝ :=
  transProb a b (P * Q)

/-- For an involution `P` (`P * P = 1`), `(1 + i P) * (1 - i P) = 2 • 1`. -/
private theorem one_add_I_smul_mul_one_sub_I_smul {P : Matrix ι ι ℂ} (hSq : P * P = 1) :
    (1 + Complex.I • P) * (1 - Complex.I • P) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
  have h : (1 + Complex.I • P) * (1 - Complex.I • P) = 1 + P * P := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, one_mul, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    abel
  rw [h, hSq, ← two_smul ℂ]

/-- For an involution `P` (`P * P = 1`), `(1 - i P) * (1 + i P) = 2 • 1`. -/
private theorem one_sub_I_smul_mul_one_add_I_smul {P : Matrix ι ι ℂ} (hSq : P * P = 1) :
    (1 - Complex.I • P) * (1 + Complex.I • P) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
  have h : (1 - Complex.I • P) * (1 + Complex.I • P) = 1 + P * P := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, one_mul, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    abel
  rw [h, hSq, ← two_smul ℂ]

/-- `ibeU2 P Q` is unitary whenever `P` and `Q` are Hermitian involutions (in particular for
Pauli strings). -/
theorem ibeU2_mem_unitaryGroup {P Q : Matrix ι ι ℂ}
    (hPH : P.IsHermitian) (hPSq : P * P = 1)
    (hQH : Q.IsHermitian) (hQSq : Q * Q = 1) :
    ibeU2 P Q ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ibeU2]
  have hconj : ((1 / 2 : ℂ) • ((1 + Complex.I • P) * (1 + Complex.I • Q)))ᴴ =
      (1 / 2 : ℂ) • ((1 - Complex.I • Q) * (1 - Complex.I • P)) := by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_add,
      conjTranspose_one, conjTranspose_smul, conjTranspose_smul, hPH.eq, hQH.eq]
    simp [sub_eq_add_neg]
  rw [hconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : ((1 + Complex.I • P) * (1 + Complex.I • Q)) *
      ((1 - Complex.I • Q) * (1 - Complex.I • P)) = (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
    calc ((1 + Complex.I • P) * (1 + Complex.I • Q)) *
            ((1 - Complex.I • Q) * (1 - Complex.I • P))
        = (1 + Complex.I • P) * (((1 + Complex.I • Q) * (1 - Complex.I • Q)) *
            (1 - Complex.I • P)) := by simp [Matrix.mul_assoc]
      _ = (1 + Complex.I • P) * (((2 : ℂ) • (1 : Matrix ι ι ℂ)) * (1 - Complex.I • P)) := by
            rw [one_add_I_smul_mul_one_sub_I_smul hQSq]
      _ = (2 : ℂ) • ((1 + Complex.I • P) * (1 - Complex.I • P)) := by
            rw [Matrix.smul_mul, one_mul, Matrix.mul_smul]
      _ = (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
            rw [one_add_I_smul_mul_one_sub_I_smul hPSq, smul_smul]
            norm_num
  rw [hprod, smul_smul]
  norm_num

/-- `ibeU3 P Q` is unitary whenever `P` and `Q` are Hermitian involutions (in particular for
Pauli strings). -/
theorem ibeU3_mem_unitaryGroup {P Q : Matrix ι ι ℂ}
    (hPH : P.IsHermitian) (hPSq : P * P = 1)
    (hQH : Q.IsHermitian) (hQSq : Q * Q = 1) :
    ibeU3 P Q ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ibeU3]
  have hconj : ((1 / 2 : ℂ) • ((1 - Complex.I • P) * (1 - Complex.I • Q)))ᴴ =
      (1 / 2 : ℂ) • ((1 + Complex.I • Q) * (1 + Complex.I • P)) := by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_sub, conjTranspose_sub,
      conjTranspose_one, conjTranspose_smul, conjTranspose_smul, hPH.eq, hQH.eq]
    simp [sub_eq_add_neg]
  rw [hconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : ((1 - Complex.I • P) * (1 - Complex.I • Q)) *
      ((1 + Complex.I • Q) * (1 + Complex.I • P)) = (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
    calc ((1 - Complex.I • P) * (1 - Complex.I • Q)) *
            ((1 + Complex.I • Q) * (1 + Complex.I • P))
        = (1 - Complex.I • P) * (((1 - Complex.I • Q) * (1 + Complex.I • Q)) *
            (1 + Complex.I • P)) := by simp [Matrix.mul_assoc]
      _ = (1 - Complex.I • P) * (((2 : ℂ) • (1 : Matrix ι ι ℂ)) * (1 + Complex.I • P)) := by
            rw [one_sub_I_smul_mul_one_add_I_smul hQSq]
      _ = (2 : ℂ) • ((1 - Complex.I • P) * (1 + Complex.I • P)) := by
            rw [Matrix.smul_mul, one_mul, Matrix.mul_smul]
      _ = (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
            rw [one_sub_I_smul_mul_one_add_I_smul hPSq, smul_smul]
            norm_num
  rw [hprod, smul_smul]
  norm_num

/-- Each observable `W₁, W₂, W₃, W₄` lies in `[0, 1]` for unit states `|a⟩`, `|b⟩` and Hermitian
involutions `P, Q` (`main.tex:213`). -/
theorem ibeW_mem_Icc_of_unit {a b : EuclideanSpace ℂ ι} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {P Q : Matrix ι ι ℂ} (hPH : P.IsHermitian) (hPSq : P * P = 1)
    (hQH : Q.IsHermitian) (hQSq : Q * Q = 1) :
    ibeW1 a b P ∈ Set.Icc 0 1 ∧ ibeW2 a b P Q ∈ Set.Icc 0 1 ∧
      ibeW3 a b P Q ∈ Set.Icc 0 1 ∧ ibeW4 a b P Q ∈ Set.Icc 0 1 := by
  have hPU : P ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hPH.eq, hPSq]
  have hQU : Q ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hQH.eq, hQSq]
  refine ⟨⟨transProb_nonneg _ _ _, transProb_le_one_of_mem_unitaryGroup ha hb hPU⟩,
    ⟨transProb_nonneg _ _ _,
      transProb_le_one_of_mem_unitaryGroup ha hb (ibeU2_mem_unitaryGroup hPH hPSq hQH hQSq)⟩,
    ⟨transProb_nonneg _ _ _,
      transProb_le_one_of_mem_unitaryGroup ha hb (ibeU3_mem_unitaryGroup hPH hPSq hQH hQSq)⟩,
    ⟨transProb_nonneg _ _ _,
      transProb_le_one_of_mem_unitaryGroup ha hb ((Matrix.unitaryGroup ι ℂ).mul_mem hPU hQU)⟩⟩

/-! ### Exact Cross-Term Identity and Ibe et al. Reconstruction -/

private theorem norm_sq_add_norm_sq_sub (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem norm_sq_add_eq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * star v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_sq_sub_eq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem ibeU2_expand (P Q : Matrix ι ι ℂ) :
    ibeU2 P Q = (1 / 2 : ℂ) • (1 - P * Q + Complex.I • (P + Q)) := by
  rw [ibeU2]
  congr 1
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, one_mul, smul_smul, Complex.I_mul_I, neg_smul, one_smul, smul_add]
  abel

private theorem ibeU3_expand (P Q : Matrix ι ι ℂ) :
    ibeU3 P Q = (1 / 2 : ℂ) • (1 - P * Q - Complex.I • (P + Q)) := by
  rw [ibeU3]
  congr 1
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, one_mul, smul_smul, Complex.I_mul_I, neg_smul, one_smul, smul_add]
  abel

/-- General cross-term identity for arbitrary (possibly non-orthogonal) states `|a⟩, |b⟩` and
Hermitian `Q`, isolating the exact non-orthogonality remainder
`|⟨a | b⟩|² - 2 Re(⟨a | b⟩ conj ⟨a | P Q | b⟩)`. -/
theorem ibe_cross_term_general (a b : EuclideanSpace ℂ ι) {P Q : Matrix ι ι ℂ}
    (hQH : Q.IsHermitian) :
    2 * ibeW2 a b P Q + 2 * ibeW3 a b P Q - ibeW1 a b P - ibeW1 a b Q - ibeW4 a b P Q =
      2 * (transAmp a b P * transAmp b a Q).re +
        ‖inner ℂ a b‖ ^ 2 - 2 * (inner ℂ a b * star (transAmp a b (P * Q))).re := by
  set z0 : ℂ := inner ℂ a b
  set zP : ℂ := transAmp a b P
  set zQ : ℂ := transAmp a b Q
  set wPQ : ℂ := transAmp a b (P * Q)
  have h2 : ibeW2 a b P Q = (1 / 4 : ℝ) * ‖(z0 - wPQ) + Complex.I * (zP + zQ)‖ ^ 2 := by
    rw [ibeW2, transProb_eq_norm_sq, ibeU2_expand, transAmp_smul, transAmp_add, transAmp_sub,
      transAmp_one, transAmp_smul, transAmp_add, norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hhalf]
  have h3 : ibeW3 a b P Q = (1 / 4 : ℝ) * ‖(z0 - wPQ) - Complex.I * (zP + zQ)‖ ^ 2 := by
    rw [ibeW3, transProb_eq_norm_sq, ibeU3_expand, transAmp_smul, transAmp_sub, transAmp_sub,
      transAmp_one, transAmp_smul, transAmp_add, norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hhalf]
  have hpar := norm_sq_add_norm_sq_sub (z0 - wPQ) (Complex.I * (zP + zQ))
  have hInorm : ‖Complex.I * (zP + zQ)‖ ^ 2 = ‖zP + zQ‖ ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have hsum : 2 * ibeW2 a b P Q + 2 * ibeW3 a b P Q = ‖z0 - wPQ‖ ^ 2 + ‖zP + zQ‖ ^ 2 := by
    rw [h2, h3]
    linarith [hpar, hInorm]
  rw [hsum, norm_sq_sub_eq, norm_sq_add_eq, ibeW1, ibeW1, ibeW4, transProb_eq_norm_sq,
    transProb_eq_norm_sq, transProb_eq_norm_sq, star_transAmp_of_isHermitian a b hQH]
  ring

/-- **Cross-term identity for orthogonal states**: when `⟨a | b⟩ = 0` and `Q` is Hermitian,
`2 W₂ + 2 W₃ - W₁^(k) - W₁^(l) - W₄ = 2 Re(⟨a | P | b⟩ ⟨b | Q | a⟩)`. -/
theorem ibe_cross_term_of_orthogonal {a b : EuclideanSpace ℂ ι} (horth : inner ℂ a b = 0)
    {P Q : Matrix ι ι ℂ} (hQH : Q.IsHermitian) :
    2 * ibeW2 a b P Q + 2 * ibeW3 a b P Q - ibeW1 a b P - ibeW1 a b Q - ibeW4 a b P Q =
      2 * (transAmp a b P * transAmp b a Q).re := by
  rw [ibe_cross_term_general a b hQH, horth]
  simp

/-- The Ibe et al. reconstruction formula (Eq. `\eqref{eq:aAb_sq_1}`, `main.tex:219-224`). -/
noncomputable def ibeRecon {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (a b : EuclideanSpace ℂ ι) : ℝ :=
  ∑ k : Fin m, g k ^ 2 * ibeW1 a b (P k) +
    ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
      g k * g l * (2 * ibeW2 a b (P k) (P l) + 2 * ibeW3 a b (P k) (P l) -
        ibeW1 a b (P k) - ibeW1 a b (P l) - ibeW4 a b (P k) (P l))

/-- Exact rearranged form of Eq. `\eqref{eq:aAb_sq_1}`: the coefficient of `W₁^(k)` is
`g_k² - ∑_{l ≠ k} g_k g_l = 2 g_k² - ∑_l g_k g_l`. -/
noncomputable def ibeReconRearranged {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (a b : EuclideanSpace ℂ ι) : ℝ :=
  ∑ k : Fin m, (2 * g k ^ 2 - ∑ l : Fin m, g k * g l) * ibeW1 a b (P k) +
    ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
      g k * g l * (2 * ibeW2 a b (P k) (P l) + 2 * ibeW3 a b (P k) (P l) -
        ibeW4 a b (P k) (P l))

/-- The literal formula printed in Eq. `\eqref{eq:aAb_sq_2}` (`main.tex:228-234`), with
`g_k² - 2 ∑_{l < k} g_k g_l` as the coefficient of `W₁^(k)`. -/
noncomputable def ibeReconLiteralEq6 {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (a b : EuclideanSpace ℂ ι) : ℝ :=
  ∑ k : Fin m, (g k ^ 2 - 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), g k * g l) *
      ibeW1 a b (P k) +
    ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
      g k * g l * (2 * ibeW2 a b (P k) (P l) + 2 * ibeW3 a b (P k) (P l) -
        ibeW4 a b (P k) (P l))

omit [Fintype ι] [DecidableEq ι] in
/-- Expansion of `|∑_k z_k|²` into diagonal and strictly lower-triangular cross terms. -/
theorem norm_sq_sum_eq_diag_add_cross {m : ℕ} (z : Fin m → ℂ) :
    ‖∑ k : Fin m, z k‖ ^ 2 =
      ∑ k : Fin m, ‖z k‖ ^ 2 +
        ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          2 * (z k * star (z l)).re := by
  have hprod : ‖∑ k : Fin m, z k‖ ^ 2 =
      ∑ k : Fin m, ∑ l : Fin m, (z k * star (z l)).re := by
    have hmul : ((‖∑ k : Fin m, z k‖ ^ 2 : ℝ) : ℂ) =
        (∑ k : Fin m, z k) * star (∑ l : Fin m, z l) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hmul
    rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
  rw [hprod]
  have hsplit : ∀ k : Fin m,
      ∑ l : Fin m, (z k * star (z l)).re =
        ‖z k‖ ^ 2 +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), (z k * star (z l)).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l), (z k * star (z l)).re := by
    intro k
    have hdisj1 : Disjoint ({k} : Finset (Fin m)) (Finset.univ.filter (fun l : Fin m ↦ l < k)) := by
      simp
    have hdisj2 : Disjoint ({k} ∪ Finset.univ.filter (fun l : Fin m ↦ l < k))
        (Finset.univ.filter (fun l : Fin m ↦ k < l)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx1 hx2
      rcases hx1 with rfl | hlt
      · exact lt_irrefl _ hx2
      · exact lt_asymm hlt hx2
    have hunion : ({k} ∪ Finset.univ.filter (fun l : Fin m ↦ l < k)) ∪
        Finset.univ.filter (fun l : Fin m ↦ k < l) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy x k with h | rfl | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h
    have hdiag : (z k * star (z k)).re = ‖z k‖ ^ 2 := by
      simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    calc ∑ l : Fin m, (z k * star (z l)).re
        = ∑ l ∈ ({k} ∪ Finset.univ.filter (fun l : Fin m ↦ l < k)) ∪
            Finset.univ.filter (fun l : Fin m ↦ k < l), (z k * star (z l)).re := by
            rw [hunion]
      _ = ‖z k‖ ^ 2 +
            ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), (z k * star (z l)).re +
            ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l), (z k * star (z l)).re := by
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, hdiag]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l), (z k * star (z l)).re =
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), (z k * star (z l)).re := by
    rw [← sum_filter_lt_swap (fun k l ↦ (z l * star (z k)).re)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hre : (z l * star (z k)).re = (star (z l * star (z k))).re := by simp
    rw [hre, star_mul, star_star]
  rw [hswap, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Ibe et al. exact reconstruction** (Eq. `\eqref{eq:aAb_sq_1}`, `main.tex:219-224`): for
orthogonal states `⟨a | b⟩ = 0` and Hermitian operators `P_k`, `ibeRecon` equals
`|⟨a | ∑_k g_k P_k | b⟩|²`. -/
theorem ibeRecon_eq_transProb_of_orthogonal {m : ℕ} (g : Fin m → ℝ)
    {P : Fin m → Matrix ι ι ℂ} (hPH : ∀ k, (P k).IsHermitian)
    {a b : EuclideanSpace ℂ ι} (horth : inner ℂ a b = 0) :
    ibeRecon g P a b = transProb a b (pauliLinearComb g P) := by
  rw [transProb_eq_norm_sq, transAmp_pauliLinearComb, norm_sq_sum_eq_diag_add_cross]
  rw [ibeRecon]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ibeW1, transProb_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ibe_cross_term_of_orthogonal horth (hPH l)]
    have hmul : ((g k : ℂ) * transAmp a b (P k) * star ((g l : ℂ) * transAmp a b (P l))).re =
        g k * g l * (transAmp a b (P k) * transAmp b a (P l)).re := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        star_transAmp_of_isHermitian a b (hPH l)]
      have heq : (g k : ℂ) * transAmp a b (P k) * (transAmp b a (P l) * (g l : ℂ)) =
          ((g k * g l : ℝ) : ℂ) * (transAmp a b (P k) * transAmp b a (P l)) := by
        push_cast; ring
      rw [heq, Complex.re_ofReal_mul]
    rw [hmul]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The repaired `W₁^(k)` coefficient equals `g_k² - ∑_{l ≠ k} g_k g_l`. -/
theorem ibe_rearranged_coeff_eq_erase {m : ℕ} (g : Fin m → ℝ) (k : Fin m) :
    2 * g k ^ 2 - ∑ l : Fin m, g k * g l =
      g k ^ 2 - ∑ l ∈ Finset.univ.erase k, g k * g l := by
  have hsum := Finset.add_sum_erase Finset.univ (fun l : Fin m ↦ g k * g l) (Finset.mem_univ k)
  linarith

/-- Exact algebraic equivalence between Eq. `\eqref{eq:aAb_sq_1}` (`ibeRecon`) and its repaired
rearranged form (`ibeReconRearranged`). -/
theorem ibeReconRearranged_eq_ibeRecon {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (a b : EuclideanSpace ℂ ι) :
    ibeReconRearranged g P a b = ibeRecon g P a b := by
  have hsplit :
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * (2 * ibeW2 a b (P k) (P l) + 2 * ibeW3 a b (P k) (P l) -
            ibeW1 a b (P k) - ibeW1 a b (P l) - ibeW4 a b (P k) (P l)) =
      (∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * (2 * ibeW2 a b (P k) (P l) + 2 * ibeW3 a b (P k) (P l) -
            ibeW4 a b (P k) (P l))) -
      (∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * ibeW1 a b (P k)) -
      (∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * ibeW1 a b (P l)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hswap :
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * ibeW1 a b (P l) =
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l),
          g k * g l * ibeW1 a b (P k) := by
    rw [sum_filter_lt_swap (fun k l ↦ g k * g l * ibeW1 a b (P l))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hcomb : ∀ k : Fin m,
      (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k), g k * g l * ibeW1 a b (P k)) +
      (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l), g k * g l * ibeW1 a b (P k)) =
      (∑ l ∈ Finset.univ.erase k, g k * g l) * ibeW1 a b (P k) := by
    intro k
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    congr 1
    have hdisj : Disjoint (Finset.univ.filter (fun l : Fin m ↦ l < k))
        (Finset.univ.filter (fun l : Fin m ↦ k < l)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact lt_asymm hx1 hx2
    have hunion : Finset.univ.filter (fun l : Fin m ↦ l < k) ∪
        Finset.univ.filter (fun l : Fin m ↦ k < l) = Finset.univ.erase k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ne_iff_lt_or_gt.symm
    rw [← Finset.sum_union hdisj, hunion]
  rw [ibeRecon, hsplit, hswap, ibeReconRearranged]
  have hW1 :
      ∑ k : Fin m, g k ^ 2 * ibeW1 a b (P k) -
        ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * ibeW1 a b (P k) -
        ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k < l),
          g k * g l * ibeW1 a b (P k) =
      ∑ k : Fin m, (2 * g k ^ 2 - ∑ l : Fin m, g k * g l) * ibeW1 a b (P k) := by
    rw [sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomb k, ibe_rearranged_coeff_eq_erase]
    ring
  linarith

/-- Repaired Eq. `\eqref{eq:aAb_sq_2}` holds for orthogonal states and Hermitian operators. -/
theorem ibeReconRearranged_eq_transProb_of_orthogonal {m : ℕ} (g : Fin m → ℝ)
    {P : Fin m → Matrix ι ι ℂ} (hPH : ∀ k, (P k).IsHermitian)
    {a b : EuclideanSpace ℂ ι} (horth : inner ℂ a b = 0) :
    ibeReconRearranged g P a b = transProb a b (pauliLinearComb g P) := by
  rw [ibeReconRearranged_eq_ibeRecon, ibeRecon_eq_transProb_of_orthogonal g hPH horth]

/-! ### NOTraP-SD Main Theorems (Section 3.1, `main.tex:336-387`) -/

/-- **NOTraP-SD** transition probability reconstruction: applies Eq. `\eqref{eq:aAb_sq_1}` to
the ancilla-augmented orthogonalized states `|acute a⟩`, `|grave b⟩` and bit-flip-augmented
Pauli strings `dot P_k = X ⊗ P_k`. -/
noncomputable def notrapSDRecon {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (a b : EuclideanSpace ℂ ι) : ℝ :=
  ibeRecon g (fun k ↦ dotOp (P k)) (acuteState a) (graveState b)

/-- Rearranged **NOTraP-SD** reconstruction on `|acute a⟩`, `|grave b⟩`, `dot P_k`. -/
noncomputable def notrapSDReconRearranged {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (a b : EuclideanSpace ℂ ι) : ℝ :=
  ibeReconRearranged g (fun k ↦ dotOp (P k)) (acuteState a) (graveState b)

/-- **Main Theorem (NOTraP-SD exactness, Section 3.1, `main.tex:384`)**: for **arbitrary**
(possibly non-orthogonal) states `|a⟩, |b⟩` and Hermitian operators `P_k` with real coefficients
`g_k`, `notrapSDRecon g P a b = |⟨a | ∑_k g_k P_k | b⟩|²`. -/
theorem notrapSDRecon_eq_transProb {m : ℕ} (g : Fin m → ℝ)
    {P : Fin m → Matrix ι ι ℂ} (hPH : ∀ k, (P k).IsHermitian)
    (a b : EuclideanSpace ℂ ι) :
    notrapSDRecon g P a b = transProb a b (pauliLinearComb g P) := by
  rw [notrapSDRecon,
    ibeRecon_eq_transProb_of_orthogonal g (fun k ↦ dotOp_isHermitian (hPH k))
      (inner_acuteState_graveState a b),
    ← dotOp_pauliLinearComb, transProb_dotOp]

/-- Rearranged **NOTraP-SD** exactness theorem for arbitrary non-orthogonal states. -/
theorem notrapSDReconRearranged_eq_transProb {m : ℕ} (g : Fin m → ℝ)
    {P : Fin m → Matrix ι ι ℂ} (hPH : ∀ k, (P k).IsHermitian)
    (a b : EuclideanSpace ℂ ι) :
    notrapSDReconRearranged g P a b = transProb a b (pauliLinearComb g P) := by
  rw [notrapSDReconRearranged, ibeReconRearranged_eq_ibeRecon,
    ← notrapSDRecon, notrapSDRecon_eq_transProb g hPH a b]

omit [Fintype ι] [DecidableEq ι] in
/-- Distinct circuit count `N_W` for Ibe et al. and NOTraP-SD (Eq. `\eqref{eq:NW}`,
`main.tex:237,285`): `N_P` single-Pauli circuits plus `3 * C(N_P, 2)` cross-term circuits equals
`(3 N_P² - N_P) / 2`. -/
def notrapSDCircuitCount (nP : ℕ) : ℕ :=
  nP + 3 * nP.choose 2

omit [Fintype ι] [DecidableEq ι] in
/-- Closed-form natural-number identity `2 * N_W = 3 N_P² - N_P` (`main.tex:237`). -/
theorem two_mul_notrapSDCircuitCount (nP : ℕ) :
    2 * notrapSDCircuitCount nP = 3 * nP ^ 2 - nP := by
  unfold notrapSDCircuitCount
  have h2 : 2 * nP.choose 2 = nP * (nP - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self nP |>.two_dvd
  cases nP with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * k = (k + 1) ^ 2 - (k + 1) := by
      have h1 : (k + 1) * k + (k + 1) = (k + 1) ^ 2 := by ring
      omega
    have h2' : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using h2
    have h3 : 2 * ((k + 1) + 3 * (k + 1).choose 2) = 2 * (k + 1) + 3 * ((k + 1) * k) := by
      linarith
    have h4 : 2 * (k + 1) + 3 * ((k + 1) * k) + (k + 1) = 3 * (k + 1) ^ 2 := by ring
    omega

omit [Fintype ι] [DecidableEq ι] in
/-- Real-valued circuit-count formula Eq. `\eqref{eq:NW}` (`main.tex:285`):
`N_W = N_P + (3 / 2) * (N_P - 1) * N_P = (3 N_P² - N_P) / 2`. -/
theorem notrapSDCircuitCount_real (nP : ℕ) :
    (notrapSDCircuitCount nP : ℝ) = (nP : ℝ) + (3 / 2 : ℝ) * ((nP : ℝ) - 1) * (nP : ℝ) ∧
    (notrapSDCircuitCount nP : ℝ) = (3 * (nP : ℝ) ^ 2 - (nP : ℝ)) / 2 := by
  have hnat := two_mul_notrapSDCircuitCount nP
  have hle : nP ≤ 3 * nP ^ 2 := by
    cases nP with
    | zero => simp
    | succ k => nlinarith
  have hreal : (2 : ℝ) * (notrapSDCircuitCount nP : ℝ) = 3 * (nP : ℝ) ^ 2 - (nP : ℝ) := by
    have hcast : ((2 * notrapSDCircuitCount nP : ℕ) : ℝ) = ((3 * nP ^ 2 - nP : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hle] at hcast
    push_cast at hcast
    exact hcast
  constructor <;> linarith

end IbeOperators

/-! ### Counterexamples and Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

private theorem pauliXZ_isHermitian (k : Fin 2) :
    ((![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ] :
      Fin 2 → Matrix Bool Bool ℂ) k).IsHermitian := by
  fin_cases k
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

private theorem pauliXZ_mul_self (k : Fin 2) :
    (![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ] : Fin 2 → Matrix Bool Bool ℂ) k *
      (![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ] : Fin 2 → Matrix Bool Bool ℂ) k = 1 := by
  fin_cases k
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- **Counterexample to literal Eq. `\eqref{eq:aAb_sq_2}` (`main.tex:231`)**: for orthogonal unit
states `|a⟩ = |0⟩`, `|b⟩ = |1⟩` and `A = X + Z` (`g = ![1, 1]`, `P = ![X, Z]`), all standing
hypotheses hold (`‖a‖ = ‖b‖ = 1`, `⟨a | b⟩ = 0`, each `P_k` is a Hermitian unitary Pauli matrix),
yet `ibeReconLiteralEq6` evaluates to `2` while `|⟨0 | X + Z | 1⟩|² = 1`. The repaired formula
`ibeReconRearranged` evaluates to `1`. -/
theorem ibeReconLiteralEq6_counterexample :
    let a := Cslib.Quantum.ket false
    let b := Cslib.Quantum.ket true
    let g : Fin 2 → ℝ := ![1, 1]
    let P : Fin 2 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℂ a b = 0 ∧
      (∀ k, (P k).IsHermitian ∧ P k * P k = 1) ∧
      transProb a b (pauliLinearComb g P) = 1 ∧
      ibeReconLiteralEq6 g P a b = 2 ∧
      ibeReconLiteralEq6 g P a b ≠ transProb a b (pauliLinearComb g P) := by
  dsimp only
  set a := Cslib.Quantum.ket false
  set b := Cslib.Quantum.ket true
  set g : Fin 2 → ℝ := ![1, 1]
  set P : Fin 2 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]
  have ha : ‖a‖ = 1 := Cslib.Quantum.norm_ket false
  have hb : ‖b‖ = 1 := Cslib.Quantum.norm_ket true
  have horth : inner ℂ a b = 0 := by
    simp [a, b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply]
  have hP : ∀ k, (P k).IsHermitian ∧ P k * P k = 1 :=
    fun k ↦ ⟨pauliXZ_isHermitian k, pauliXZ_mul_self k⟩
  have hX : transAmp a b Cslib.Quantum.pauliX = 1 := by
    rw [transAmp_ket, Cslib.Quantum.pauliX_apply]; simp
  have hZ : transAmp a b Cslib.Quantum.pauliZ = 0 := by
    rw [transAmp_ket, Cslib.Quantum.pauliZ_apply]; simp
  have hW10 : ibeW1 a b (P 0) = 1 := by
    rw [ibeW1, transProb_eq_norm_sq]
    simp [P, hX]
  have hW11 : ibeW1 a b (P 1) = 0 := by
    rw [ibeW1, transProb_eq_norm_sq]
    simp [P, hZ]
  have hTP : transProb a b (pauliLinearComb g P) = 1 := by
    rw [transProb_eq_norm_sq, transAmp_pauliLinearComb, Fin.sum_univ_two]
    simp [g, P, hX, hZ]
  have hrearr : ibeReconRearranged g P a b = 1 := by
    rw [ibeReconRearranged_eq_transProb_of_orthogonal g pauliXZ_isHermitian horth, hTP]
  have hdiff : ibeReconLiteralEq6 g P a b - ibeReconRearranged g P a b = 1 := by
    unfold ibeReconLiteralEq6 ibeReconRearranged
    have hsub :
        (∑ k : Fin 2, (g k ^ 2 - 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin 2 ↦ l < k),
            g k * g l) * ibeW1 a b (P k)) -
        (∑ k : Fin 2, (2 * g k ^ 2 - ∑ l : Fin 2, g k * g l) * ibeW1 a b (P k)) = 1 := by
      simp [Fin.sum_univ_two, g, hW10, hW11]
      norm_num
    linarith
  have hlit : ibeReconLiteralEq6 g P a b = 2 := by linarith
  exact ⟨ha, hb, horth, hP, hTP, hlit, by linarith⟩

/-- **Failure of un-orthogonalized Ibe formula on non-orthogonal states (`main.tex:237,384`)**:
for the non-orthogonal unit states `|a⟩ = |b⟩ = |0⟩` (`⟨a | b⟩ = 1 ≠ 0`) and `A = X + Z`,
`ibeRecon` evaluates to `2` whereas `|⟨0 | X + Z | 0⟩|² = 1`, while `notrapSDRecon` gives `1`. -/
theorem ibeRecon_nonorthogonal_counterexample :
    let a := Cslib.Quantum.ket false
    let g : Fin 2 → ℝ := ![1, 1]
    let P : Fin 2 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]
    ‖a‖ = 1 ∧ inner ℂ a a ≠ 0 ∧
      transProb a a (pauliLinearComb g P) = 1 ∧
      ibeRecon g P a a = 2 ∧
      notrapSDRecon g P a a = 1 := by
  dsimp only
  set a := Cslib.Quantum.ket false
  set g : Fin 2 → ℝ := ![1, 1]
  set P : Fin 2 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]
  have ha : ‖a‖ = 1 := Cslib.Quantum.norm_ket false
  have hinner : inner ℂ a a = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ha]; norm_num
  have hne : inner ℂ a a ≠ 0 := by rw [hinner]; exact one_ne_zero
  have hX : transAmp a a Cslib.Quantum.pauliX = 0 := by
    rw [transAmp_ket, Cslib.Quantum.pauliX_apply]; simp
  have hZ : transAmp a a Cslib.Quantum.pauliZ = 1 := by
    rw [transAmp_ket, Cslib.Quantum.pauliZ_apply]; simp
  have hZX : transAmp a a (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX) = 0 := by
    rw [transAmp_ket]
    simp [Matrix.mul_apply]
  have hTP : transProb a a (pauliLinearComb g P) = 1 := by
    rw [transProb_eq_norm_sq, transAmp_pauliLinearComb, Fin.sum_univ_two]
    simp [g, P, hX, hZ]
  have hW10 : ibeW1 a a (P 0) = 0 := by
    rw [ibeW1, transProb_eq_norm_sq]
    simp [P, hX]
  have hW11 : ibeW1 a a (P 1) = 1 := by
    rw [ibeW1, transProb_eq_norm_sq]
    simp [P, hZ]
  have hcross := ibe_cross_term_general a a (pauliXZ_isHermitian 0) (P := P 1)
  have hcross_val :
      2 * ibeW2 a a (P 1) (P 0) + 2 * ibeW3 a a (P 1) (P 0) -
        ibeW1 a a (P 1) - ibeW1 a a (P 0) - ibeW4 a a (P 1) (P 0) = 1 := by
    rw [hcross, hinner]
    simp [P, hX, hZX]
  have hibe : ibeRecon g P a a = 2 := by
    unfold ibeRecon
    have hf0 : Finset.univ.filter (fun l : Fin 2 ↦ l < (0 : Fin 2)) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun l : Fin 2 ↦ l < (1 : Fin 2)) = {0} := by decide
    simp only [Fin.sum_univ_two, hf0, hf1, Finset.sum_empty, Finset.sum_singleton, zero_add]
    rw [hcross_val, hW10, hW11]
    simp [g]
    norm_num
  have hnotrap : notrapSDRecon g P a a = 1 := by
    rw [notrapSDRecon_eq_transProb g pauliXZ_isHermitian, hTP]
  exact ⟨ha, hne, hTP, hibe, hnotrap⟩

/-- **Joint non-vacuity witness for NOTraP-SD**: concrete non-orthogonal unit states `|0⟩` and
`|+⟩ = (|0⟩ + |1⟩) / √2` (`⟨0 | +⟩ = 1 / √2 ≠ 0`) with non-commuting Pauli strings `P = ![X, Z]`
and `g = ![1, 2]` (`A = X + 2 Z`), where `notrapSDRecon = notrapSDReconRearranged = 9 / 2`. -/
theorem notrapSD_nonvacuity_witness :
    let a : EuclideanSpace ℂ Bool := Cslib.Quantum.ket false
    let b : EuclideanSpace ℂ Bool := ((Real.sqrt 2 : ℂ)⁻¹) •
      (Cslib.Quantum.ket false + Cslib.Quantum.ket true)
    let g : Fin 2 → ℝ := ![1, 2]
    let P : Fin 2 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℂ a b ≠ 0 ∧
      (∀ k, (P k).IsHermitian ∧ P k * P k = 1) ∧
      notrapSDRecon g P a b = 9 / 2 ∧
      notrapSDReconRearranged g P a b = 9 / 2 := by
  dsimp only
  set a : EuclideanSpace ℂ Bool := Cslib.Quantum.ket false
  set c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  set b : EuclideanSpace ℂ Bool := c • (Cslib.Quantum.ket false + Cslib.Quantum.ket true)
  set g : Fin 2 → ℝ := ![1, 2]
  set P : Fin 2 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnc : ‖c‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq2pos.le, inv_pow, hsq2]
    norm_num
  have ha : ‖a‖ = 1 := Cslib.Quantum.norm_ket false
  have hb : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      have h0 : b.ofLp false = c := by simp [b, Cslib.Quantum.ket_apply]
      have h1 : b.ofLp true = c := by simp [b, Cslib.Quantum.ket_apply]
      rw [h0, h1, hnc]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp (by simpa using hsq)
  have hab : inner ℂ a b = c := by
    have horth : inner ℂ (Cslib.Quantum.ket false) (Cslib.Quantum.ket true) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply]
    rw [inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, ha, horth]
    norm_num
  have hne : inner ℂ a b ≠ 0 := by
    rw [hab]
    exact inv_ne_zero (by exact_mod_cast hsq2pos.ne')
  have hP : ∀ k, (P k).IsHermitian ∧ P k * P k = 1 :=
    fun k ↦ ⟨pauliXZ_isHermitian k, pauliXZ_mul_self k⟩
  have hX : transAmp a b Cslib.Quantum.pauliX = c := by
    rw [transAmp_smul_right, transAmp_add_right, transAmp_ket, transAmp_ket]
    simp [Cslib.Quantum.pauliX_apply]
  have hZ : transAmp a b Cslib.Quantum.pauliZ = c := by
    rw [transAmp_smul_right, transAmp_add_right, transAmp_ket, transAmp_ket]
    simp [Cslib.Quantum.pauliZ_apply]
  have hTP : transProb a b (pauliLinearComb g P) = 9 / 2 := by
    rw [transProb_eq_norm_sq, transAmp_pauliLinearComb, Fin.sum_univ_two]
    simp only [g, P, Matrix.cons_val_zero, Matrix.cons_val_one, hX, hZ]
    rw [show ((1 : ℝ) : ℂ) * c + ((2 : ℝ) : ℂ) * c = (3 : ℂ) * c by push_cast; ring]
    rw [norm_mul, mul_pow, hnc]
    norm_num
  exact ⟨ha, hb, hne, hP,
    by rw [notrapSDRecon_eq_transProb g pauliXZ_isHermitian, hTP],
    by rw [notrapSDReconRearranged_eq_transProb g pauliXZ_isHermitian, hTP]⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2206_14213
