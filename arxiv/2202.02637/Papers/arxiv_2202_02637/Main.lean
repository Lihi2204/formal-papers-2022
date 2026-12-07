module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.IsmailTheorem
public import Papers.arxiv_2202_02637.BochnerClassification
public import Papers.arxiv_2202_02637.EliminationIdentities
public import Papers.arxiv_2202_02637.HahnLimit
public import Papers.arxiv_2202_02637.WilsonLimit

import Papers.arxiv_2202_02637.BackwardRigidity
import Papers.arxiv_2202_02637.Elimination
import Papers.arxiv_2202_02637.StructureRelation
import Mathlib.Tactic.FieldSimp

/-!
# Main Theorems of Castillo–Mbouna (`arXiv:2202.02637v3`)

Formalization of the main results of K. Castillo and D. Mbouna,
*Proof of two conjectures on Askey-Wilson polynomials* (`arXiv:2202.02637v3`,
*Proc. Amer. Math. Soc.* 2023):

* Theorem 1.1 (Ismail's Theorem 20.1.3): `theorem_T_ismail_characterization`,
  `theorem_T_ismail_family`, `theorem_T_ismail_family_iff`,
  `theorem_T_ismail_characterization_lam_zero`, and `theorem_T_coefficients_ofRoots`.
* Full backward rigidity and resonance elimination from the Section 2 second-order equation
  (`exists_secondOrder_eq_of_threeTerm`) down to all degrees `n ≥ 0` and all derivative orders:
  `awFamily_of_threeTerm_pair`.
* Conjecture 1.2 (`conjecture_C2_castillo_mbouna`), Conjecture 1.1
  (`conjecture_C1_castillo_mbouna`), and Theorem 1.2 (`theorem_L_castillo_mbouna`,
  `theorem_L_all_shifts`) for arbitrary (not necessarily monic) orthogonal polynomial families.
* Limiting-operator extensions of Conjectures 1.1–1.2 and Theorem 1.2 (`HahnLimit`,
  `BochnerClassification`, `WilsonLimit`):
  * Hahn difference operator `hahnDeriv q ω` (`conjecture_C1_castillo_mbouna_hahn`,
    `conjecture_C2_castillo_mbouna_hahn`, `theorem_L_castillo_mbouna_hahn`,
    `theorem_L_all_shifts_hahn`),
  * Classical derivative `Polynomial.derivative` (`conjecture_C1_castillo_mbouna_deriv`,
    `conjecture_C2_castillo_mbouna_deriv`, `theorem_L_castillo_mbouna_deriv`,
    `theorem_L_all_shifts_deriv`, plus algebraic-closure Bochner classification
    `conjecture_C1_castillo_mbouna_deriv_bochner` and
    `conjecture_C2_castillo_mbouna_deriv_bochner`),
  * Wilson quadratic-lattice difference operator `wilsonDeriv c` uniformly for all `c : K`
    (`conjecture_C1_castillo_mbouna_wilson`, `conjecture_C2_castillo_mbouna_wilson`,
    `theorem_L_castillo_mbouna_wilson`, `theorem_L_all_shifts_wilson`).
* Structure-relation Eq. (3) corollaries (`isOrthogonalFamily_awDeriv_of_structureRelation`,
  `structureRelation_implies_isAskeyWilsonFamily`, `structureRelation_k2_m2_KJ19`,
  even-order converse `structureRelation_converse_even`, and iff `structureRelation_iff_even`).
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section TheoremT

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 1.1** (Ismail, Theorem 20.1.3; `main.tex:130–142`): necessary and sufficient
characterization of degree-graded polynomial eigenfunction sequences with distinct eigenvalues for
the second-order Askey–Wilson operator equation
`f * D_q^2 y + g * S_q D_q y + h * y = λ_n * y`. -/
theorem theorem_T_ismail_characterization {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {f g h : K[X]} (hfg : f ≠ 0 ∨ g ≠ 0)
    (lam : ℕ → K) :
    (∃ P : ℕ → K[X], (∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) ∧ Function.Injective lam ∧
      ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) + g * awAvg r (awDeriv r (P n)) + h * P n =
        C (lam n) * P n) ↔
      ∃ (A : AWQuintic K) (h0 : K), f = awDiffOpPolyF r A ∧ g = awDiffOpPolyG r A ∧ h = C h0 ∧
        (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧ (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧
        ∀ n : ℕ, lam n = h0 + A.eigenval r n :=
  ismail_secondOrder_characterization hr0 hr_pow hfg lam

/-- **Theorem 1.1** (Ismail, Theorem 20.1.3; `main.tex:130–142`): every degree-graded
solution sequence with distinct eigenvalues is an Askey–Wilson family (`IsAskeyWilsonFamily`). -/
theorem theorem_T_ismail_family {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {f g h : K[X]} (hfg : f ≠ 0 ∨ g ≠ 0)
    {P : ℕ → K[X]} (hdeg : ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) {lam : ℕ → K}
    (hinj : Function.Injective lam)
    (heq : ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) + g * awAvg r (awDeriv r (P n)) + h * P n =
      C (lam n) * P n) :
    IsAskeyWilsonFamily r P ∧ ∃ (A : AWQuintic K) (h0 : K), f = awDiffOpPolyF r A ∧
      g = awDiffOpPolyG r A ∧ h = C h0 ∧ (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧
      (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧ (∀ n : ℕ, lam n = h0 + A.eigenval r n) ∧
      ∀ n : ℕ, P n = C (P n).leadingCoeff * awEigenPoly r A n :=
  isAskeyWilsonFamily_of_secondOrderEq hr0 hr_pow hfg hdeg hinj heq

/-- **Theorem 1.1 (Ismail, Theorem 20.1.3; `main.tex:130–142`, iff-form)**:
a degree-graded sequence `P` is an Askey–Wilson family if and only if it solves a nondegenerate
(`f ≠ 0 ∨ g ≠ 0`) second-order Askey–Wilson equation Eq. (2) with distinct eigenvalues. -/
theorem theorem_T_ismail_family_iff {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]}
    (hdeg : ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) :
    IsAskeyWilsonFamily r P ↔
      ∃ (f g h : K[X]) (lam : ℕ → K), (f ≠ 0 ∨ g ≠ 0) ∧ Function.Injective lam ∧
        ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) + g * awAvg r (awDeriv r (P n)) + h * P n =
          C (lam n) * P n := by
  constructor
  · rintro ⟨A, hA04, hA_nonres, hP⟩
    have hfg : awDiffOpPolyF r A ≠ 0 ∨ awDiffOpPolyG r A ≠ 0 := by
      by_contra! hzero
      have hr2 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hr_pow 1 le_rfl))
      have hadd : A.a0 + A.a4 = 0 := by
        have hc := congrArg (·.coeff 2) hzero.1
        simp only [awDiffOpPolyF_def, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc
        norm_num at hc; exact hc.resolve_left hr0
      have hsub : A.a4 - A.a0 = 0 := by
        have hc := congrArg (·.coeff 1) hzero.2
        simp only [awDiffOpPolyG_def, coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero,
          ↓reduceIte, add_zero, coeff_zero] at hc
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left
          (div_ne_zero two_ne_zero hr2))).resolve_left two_ne_zero
      have ha0 : A.a0 = 0 := (mul_eq_zero.mp (by linear_combination hadd - hsub :
        (2 : K) * A.a0 = 0)).resolve_left two_ne_zero
      have ha4 : A.a4 = 0 := by linear_combination hadd - ha0
      rcases hA04 with h | h <;> [exact h ha0; exact h ha4]
    refine ⟨awDiffOpPolyF r A, awDiffOpPolyG r A, 0, A.eigenval r, hfg,
      fun _ _ h ↦ by_contra fun hne ↦ awDiffOp_eigenval_ne hr0 hr_pow hA_nonres hne h, fun n ↦ ?_⟩
    obtain ⟨c, _, hcn⟩ := hP n
    have hdiff := congrArg (C c * ·) (awDiffOp_awEigenPoly hr0 hr_pow hA_nonres n)
    rw [zero_mul, hcn, ← awDiffOp_apply, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, hdiff,
      smul_eq_C_mul]; ring
  · rintro ⟨f, g, h, lam, hfg, hinj, heq⟩
    exact (theorem_T_ismail_family hr0 hr_pow hfg hdeg hinj heq).1

/-- When `lam 0 = 0`, the zero-order term `h` in Theorem 1.1 vanishes identically. -/
theorem theorem_T_ismail_characterization_lam_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {f g h : K[X]} (hfg : f ≠ 0 ∨ g ≠ 0)
    {P : ℕ → K[X]} (hdeg : ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) {lam : ℕ → K}
    (hinj : Function.Injective lam) (hlam0 : lam 0 = 0)
    (heq : ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) + g * awAvg r (awDeriv r (P n)) + h * P n =
      C (lam n) * P n) :
    ∃ A : AWQuintic K, f = awDiffOpPolyF r A ∧ g = awDiffOpPolyG r A ∧ h = 0 ∧
      (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧ (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧
      ∀ n : ℕ, lam n = A.eigenval r n := by
  obtain ⟨_, A, h0, hf, hg, hh, hA04, hAnr, hlam, _⟩ :=
    theorem_T_ismail_family hr0 hr_pow hfg hdeg hinj heq
  have hh0 : h0 = 0 := by simpa [hlam0] using (hlam 0).symm
  exact ⟨A, hf, hg, by simp [hh, hh0], hA04, hAnr, fun n ↦ by simpa [hh0] using hlam n⟩

/-- Explicit match of the generic Askey–Wilson coefficients `f, g, λ_n` (`main.tex:137–139`) in
terms of the elementary symmetric functions `σ₁, σ₂, σ₃, σ₄` of `(a, b, c, d)` with `q = r ^ 2`. -/
theorem theorem_T_coefficients_ofRoots (r a b c d : K) (n : ℕ) :
    let q := r ^ 2
    let σ₁ := a + b + c + d
    let σ₂ := a * b + a * c + a * d + b * c + b * d + c * d
    let σ₃ := a * b * c + a * b * d + a * c * d + b * c * d
    let σ₄ := a * b * c * d
    let A := AWQuintic.ofRoots 1 a b c d
    awDiffOpPolyF r A =
      C (-r⁻¹) * (C (2 * (1 + σ₄)) * X ^ 2 - C (σ₁ + σ₃) * X + C (-1 + σ₂ - σ₄)) ∧
    awDiffOpPolyG r A =
      C (2 / (1 - q)) * (C (2 * (σ₄ - 1)) * X + C (σ₁ - σ₃)) ∧
    A.eigenval r n = 4 * q * (1 - q⁻¹ ^ n) * (1 - σ₄ * q ^ (n - 1)) / (1 - q) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [awDiffOpPolyF_def, AWQuintic.ofRoots_def]
    simp only [one_mul, map_neg, map_mul, map_add, map_sub, map_one]; ring
  · rw [awDiffOpPolyG_def, AWQuintic.ofRoots_def]
    simp only [one_mul, map_mul, map_add, map_sub, map_one]; ring
  · simp only [AWQuintic.eigenval_def, AWQuintic.ofRoots_def, one_mul]; ring

end TheoremT

section BackwardRigidity

variable {K : Type*} [Field K] [CharZero K]

/-- **Full Askey–Wilson Characterization for Monic Recurrence Pairs**:
If `(P_n)` and `(P_n^{[k]})` (`k ≥ 1`) are monic polynomial sequences satisfying three-term
recurrences with nonzero off-diagonal coefficients over any field `K` of characteristic zero with
`r ≠ 0` and `(r ^ 2) ^ m ≠ 1` (`m ≥ 1`), then there exists a nonresonant homogeneous parameter
quintic `A : AWQuintic K` (`A.a0 ≠ 0 ∨ A.a4 ≠ 0` and `∀ m, A.a0 ≠ A.a4 * (r ^ 2) ^ m`) such that
`P n = awEigenPoly r A n` for **every** `n : ℕ`. -/
theorem awFamily_of_threeTerm_pair {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∃ A : AWQuintic K, (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧ (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧
      ∀ n : ℕ, P n = awEigenPoly r A n := by
  have hr2 : r ^ 2 ≠ 1 := by simpa only [pow_one] using hr_pow 1 le_rfl
  obtain ⟨f, g, lam, hf_deg, hg_deg, _, heq⟩ :=
    exists_secondOrder_eq_of_threeTerm hr0 hr_pow hP hrec1 hk hrec2 hCk
  let A_k1 : AWQuintic K := (awDiffOpQuinticEquiv r hr0 hr2).symm ⟨(f, g), hf_deg, hg_deg⟩
  have hFG := (awDiffOpQuinticEquiv r hr0 hr2).apply_symm_apply ⟨(f, g), hf_deg, hg_deg⟩
  have hfA : f = awDiffOpPolyF r A_k1 := (congrArg (fun x ↦ x.1.1) hFG).symm
  have hgA : g = awDiffOpPolyG r A_k1 := (congrArg (fun x ↦ x.1.2) hFG).symm
  have hQ_eig : ∀ n, 3 ≤ n →
      awDiffOp r A_k1 (monicAWDerivSeq r P (k - 1) n) =
        C (A_k1.eigenval r n) * monicAWDerivSeq r P (k - 1) n ∧
      A_k1.eigenval r n ≠ 0 := by
    intro n hn
    obtain ⟨hlam, hne⟩ := heq n hn
    rw [hfA, hgA, ← awDiffOp_apply] at hne
    have heq' : awDiffOp r A_k1 (monicAWDerivSeq r P (k - 1) n) =
        C (-lam n) * monicAWDerivSeq r P (k - 1) n := by
      rw [map_neg]; linear_combination hne
    have hmon : (monicAWDerivSeq r P (k - 1) n).Monic :=
      monic_monicAWDerivSeq hr0 hr_pow hP (k - 1) n
    have hdeg : (monicAWDerivSeq r P (k - 1) n).natDegree = n :=
      natDegree_monicAWDerivSeq hr0 hr_pow hP (k - 1) n
    have htop := coeff_awDiffOp_natDegree hr0 hr_pow A_k1 (monicAWDerivSeq r P (k - 1) n)
    have hlc : (monicAWDerivSeq r P (k - 1) n).coeff n = 1 := by
      simpa [hdeg] using hmon.coeff_natDegree
    rw [heq', coeff_C_mul, hdeg, hlc, mul_one, mul_one] at htop
    rw [htop] at heq'
    exact ⟨heq', by rw [← htop]; exact neg_ne_zero.mpr hlam⟩
  have hAk1_tail : ∀ t : ℕ, 1 < t → A_k1.a0 ≠ A_k1.a4 * (r ^ 2) ^ t := fun t ht h ↦
    (hQ_eig (t + 1) (by omega)).2 (by simp [AWQuintic.eigenval_def, h])
  have hAk1_04 : A_k1.a0 ≠ 0 ∨ A_k1.a4 ≠ 0 := by
    by_contra h; push Not at h; exact hAk1_tail 2 (by omega) (by rw [h.1, h.2, zero_mul])
  let A : AWQuintic K := A_k1.shift r (-((k - 1 : ℕ) : ℤ))
  have hA_sh : A.shift r ((k - 1 : ℕ) : ℤ) = A_k1 := by
    dsimp only [A]; rw [awShift_add hr0, neg_add_cancel]; simp [AWQuintic.shift_def]
  have hA04 : A.a0 ≠ 0 ∨ A.a4 ≠ 0 :=
    hAk1_04.elim Or.inl fun h ↦ Or.inr (mul_ne_zero (zpow_ne_zero _ hr0) h)
  have hA_tail : ∀ t : ℕ, 2 * k < t → A.a0 ≠ A.a4 * (r ^ 2) ^ t := by
    intro t ht heq'
    have hsh4 : A_k1.a4 = (r ^ 2) ^ (2 * (k - 1)) * A.a4 := by
      rw [← hA_sh]; simp only [AWQuintic.shift_def]
      rw [show 4 * ((k - 1 : ℕ) : ℤ) = ((2 * (2 * (k - 1)) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_mul]
    have hsh0 : A_k1.a0 = A.a0 := by rw [← hA_sh]; rfl
    apply hAk1_tail (t - 2 * (k - 1)) (by omega)
    rw [hsh0, hsh4, mul_comm ((r ^ 2) ^ (2 * (k - 1))), mul_assoc, ← pow_add,
      show 2 * (k - 1) + (t - 2 * (k - 1)) = t by omega]
    exact heq'
  have hiter : ∀ m, k + 2 ≤ m → (awDeriv r)^[k - 1] (lpOp r A m (P m)) = 0 := by
    intro m hm
    have h1 := awDeriv_iterate_awDiffOp hr0 hr2 A (k - 1) (P m)
    rw [hA_sh] at h1
    set n := m - (k - 1)
    have hmn : m = n + (k - 1) := by omega
    have hQ : (awDeriv r)^[k - 1] (P m) =
        C (awGammaFact r m / awGammaFact r n) * monicAWDerivSeq r P (k - 1) n := by
      rw [monicAWDerivSeq_def, ← hmn, ← mul_assoc, ← map_mul]
      rw [div_mul_div_cancel₀ (awGammaFact_ne_zero_of_pow hr0 hr_pow n),
        div_self (awGammaFact_ne_zero_of_pow hr0 hr_pow m), map_one, one_mul]
    have hcomm : (awDiffOp r A_k1) (C (awGammaFact r m / awGammaFact r n) *
        monicAWDerivSeq r P (k - 1) n) =
        C (awGammaFact r m / awGammaFact r n) *
          (awDiffOp r A_k1) (monicAWDerivSeq r P (k - 1) n) := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    rw [lpOp_apply, awDeriv_sub_iter, h1, awDeriv_C_mul_iter, hQ, hcomm, (hQ_eig n (by omega)).1]
    have hev := eigenval_shift_add hr0 hr2 A (k - 1) n
    rw [hA_sh, ← hmn] at hev
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
    have hc : (r ^ 2)⁻¹ ^ (k - 1) * (awGammaFact r m / awGammaFact r n) * A_k1.eigenval r n +
        A.eigenval r (k - 1) * (awGammaFact r m / awGammaFact r n) -
        A.eigenval r m * (awGammaFact r m / awGammaFact r n) = 0 := by
      linear_combination (awGammaFact r m / awGammaFact r n) * hev
    rw [hc, map_zero, zero_mul]
  obtain ⟨N₀, hP_tail⟩ := awDiffOp_tail_of_awDeriv_iter hr0 hr_pow hP hrec1 hA_tail hiter
  have hA_nonres : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m :=
    no_resonance_of_threeTerm hr0 hr_pow hP hrec1 hC hA04 hA_tail hP_tail
  have hP_all : ∀ n : ℕ, awDiffOp r A (P n) = C (A.eigenval r n) * P n := by
    have hdown : ∀ d : ℕ, ∀ n, N₀ - d ≤ n → awDiffOp r A (P n) = C (A.eigenval r n) * P n := by
      intro d
      induction d with
      | zero => intro n hn; exact hP_tail n (by omega)
      | succ d ih =>
          intro n hn
          by_cases hge : N₀ - d ≤ n
          · exact ih n hge
          · have hneq : n = N₀ - (d + 1) := by omega
            subst hneq
            have hstep := awDiffOp_downward_step hr0 hr_pow hP hrec1 hC (n := N₀ - d) (by omega)
              (ih (N₀ - d) le_rfl) (ih (N₀ - d + 1) (by omega))
              (fun j hj ↦ awDiffOp_eigenval_ne hr0 hr_pow hA_nonres (by omega))
            simpa only [show N₀ - d - 1 = N₀ - (d + 1) by omega] using hstep.1
    intro n; exact hdown N₀ n (by omega)
  refine ⟨A, hA04, hA_nonres, fun n ↦ ?_⟩
  have hsmul := awDiffOp_eigenpoly_eq_smul hr0 hr_pow hA_nonres (hP n).2 (hP_all n)
  rwa [(hP n).1.leadingCoeff, map_one, one_mul] at hsmul

end BackwardRigidity

section MainConjectures

variable {K : Type*} [Field K] [CharZero K]

private lemma monic_awDeriv_seq_eq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {p : ℕ → K[X]} (hp : ∀ n, (p n).natDegree = n ∧ p n ≠ 0) (k n : ℕ) :
    let P : ℕ → K[X] := fun m ↦ C (p m).leadingCoeff⁻¹ * p m
    let Q : ℕ → K[X] := fun m ↦ (awDeriv r)^[k] (p (m + k))
    monicAWDerivSeq r P k n = C (Q n).leadingCoeff⁻¹ * Q n := by
  dsimp only
  have hlc := leadingCoeff_awDeriv_iterate (fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm)
    (hp (n + k)).2 (by rw [(hp (n + k)).1]; omega : k ≤ (p (n + k)).natDegree)
  rw [(hp (n + k)).1, Nat.add_sub_cancel] at hlc
  rw [monicAWDerivSeq_def, awDeriv_C_mul_iter, ← mul_assoc, ← map_mul, hlc, mul_inv, inv_div]

/-- **Conjecture 1.2** (Castillo–Mbouna, `main.tex:119–122`; Ismail Conjecture 24.7.11):
If `(p_n)` and `(D_q^k p_{n+k})` (`k ≥ 1`) are orthogonal polynomial sequences with respect to
moment functionals `L₁, L₂` over a field `K` of characteristic zero (`r ≠ 0`, `(r ^ 2) ^ m ≠ 1`
for all `m ≥ 1`), then `(p_n)` is an Askey–Wilson polynomial family (or a special or limiting case
thereof). -/
theorem conjecture_C2_castillo_mbouna {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[k] (p (n + k)))) :
    IsAskeyWilsonFamily r p := by
  obtain ⟨B, C_rec, hP, _, _, hC, hrec1⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hp
  obtain ⟨B_k, C_k, _, _, _, hCk, hrec2⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hpk
  dsimp only at hP hrec1 hrec2
  let P : ℕ → K[X] := fun n ↦ C (p n).leadingCoeff⁻¹ * p n
  have hQ_eq : ∀ n, monicAWDerivSeq r P k n =
      C ((awDeriv r)^[k] (p (n + k))).leadingCoeff⁻¹ * (awDeriv r)^[k] (p (n + k)) :=
    fun n ↦ monic_awDeriv_seq_eq hr0 hr_pow (fun m ↦ ⟨hp.natDegree_eq m, hp.ne_zero m⟩) k n
  have hrec2' : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1) := by
    intro m hm; simp only [hQ_eq]; exact hrec2 m hm
  obtain ⟨A, hA04, hA_nonres, hP_eq⟩ :=
    awFamily_of_threeTerm_pair hr0 hr_pow hP hrec1 hC hk hrec2' hCk
  refine ⟨A, hA04, hA_nonres, fun n ↦ ⟨(p n).leadingCoeff,
    leadingCoeff_ne_zero.mpr (hp.ne_zero n), ?_⟩⟩
  rw [← hP_eq n]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr (hp.ne_zero n)),
    map_one, one_mul]

/-- **Conjecture 1.1** (Castillo–Mbouna, `main.tex:114–117`; Ismail Conjecture 24.7.10):
The `k = 1` case of Conjecture 1.2: if `(p_n)` and `(D_q p_{n+1})` are orthogonal
polynomial sequences, then `(p_n)` is an Askey–Wilson family. -/
theorem conjecture_C1_castillo_mbouna {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p)
    (hp1 : IsOrthogonalFamily L₂ (fun n ↦ awDeriv r (p (n + 1)))) :
    IsAskeyWilsonFamily r p :=
  conjecture_C2_castillo_mbouna hr0 hr_pow (k := 1) le_rfl hp (by simpa using hp1)

/-- **Theorem 1.2** (Castillo–Mbouna, `main.tex:146–148`): if `(p_n)` and `(D_q^k p_{n+k})`
(`k ≥ 1`) are orthogonal polynomial sequences, then `(D_q^{k-1} p_{n+k-1})` is an Askey–Wilson
polynomial family. -/
theorem theorem_L_castillo_mbouna {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[k] (p (n + k)))) :
    IsAskeyWilsonFamily r (fun n ↦ (awDeriv r)^[k - 1] (p (n + (k - 1)))) :=
  (conjecture_C2_castillo_mbouna hr0 hr_pow hk hp hpk).shift hr0 hr_pow (k - 1)

/-- Strengthened Theorem 1.2 (`main.tex:256`): under the hypotheses of Theorem 1.2,
**every** shifted `D_q`-derivative sequence `(D_q^j p_{n+j})_{n ≥ 0}` (`j ≥ 0`) is an Askey–Wilson
polynomial family. -/
theorem theorem_L_all_shifts {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[k] (p (n + k)))) (j : ℕ) :
    IsAskeyWilsonFamily r (fun n ↦ (awDeriv r)^[j] (p (n + j))) :=
  (conjecture_C2_castillo_mbouna hr0 hr_pow hk hp hpk).shift hr0 hr_pow j

end MainConjectures

section StructureRelation

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma linearFunctional_mul_eq_zero_of_natDegree_lt {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) {n : ℕ} {q : K[X]} (hq : q = 0 ∨ q.natDegree < n) :
    L (q * p n) = 0 := by
  rw [mul_comm]
  rcases hq with rfl | hlt
  · simp
  · by_cases hq0 : q = 0
    · simp [hq0]
    · exact hp.apply_mul_eq_zero_of_natDegree_lt hq0 hlt

omit [CharZero K] in
private lemma linearFunctional_mul_self_eq_of_natDegree_eq {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) {n : ℕ} {q : K[X]} (hq_deg : q.natDegree = n) :
    L (q * p n) = (q.leadingCoeff / (p n).leadingCoeff) * L (p n ^ 2) := by
  let c : K := q.leadingCoeff / (p n).leadingCoeff
  let q' : K[X] := q - C c * p n
  have hq'_lt : q' = 0 ∨ q'.natDegree < n := by
    by_cases h0 : q' = 0
    · exact Or.inl h0
    · refine Or.inr (lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hq_deg.le
          ((natDegree_C_mul_le _ _).trans (hp.natDegree_eq n).le))) fun heq ↦ ?_)
      have hlc := leadingCoeff_ne_zero.mpr h0
      rw [leadingCoeff, heq] at hlc
      apply hlc
      have hpn : (p n).coeff n = (p n).leadingCoeff := by rw [leadingCoeff, hp.natDegree_eq n]
      have hqn : q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hq_deg]
      rw [coeff_sub, coeff_C_mul, hqn, hpn]
      simp [c, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (hp.ne_zero n))]
  have hdecomp : q * p n = q' * p n + C c * (p n ^ 2) := by dsimp only [q']; ring
  rw [hdecomp, map_add, linearFunctional_mul_eq_zero_of_natDegree_lt hp hq'_lt, zero_add,
    ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- **Structure Relation (Eq. (3), forward direction; `main.tex:150–154`)**:
If `(p_n)` is orthogonal with respect to `L` and satisfies the structure relation
`π * D_q^k p_{n+k} = ∑_{j=0}^{2k} c_{n,j} * p_{n+j}` with `c_{n,0} ≠ 0` for every `n : ℕ`
(i.e. Eq. (3) with `m = k`), then `(D_q^k p_{n+k})_{n ≥ 0}` is orthogonal with
respect to the polynomial modification `L ∘ (π * ·)`. -/
theorem isOrthogonalFamily_awDeriv_of_structureRelation {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L : K[X] →ₗ[K] K} {p : ℕ → K[X]} (hp : IsOrthogonalFamily L p)
    {k : ℕ} (hk : 1 ≤ k) {π : K[X]}
    (hstruct : ∀ n : ℕ, ∃ c : Fin (2 * k + 1) → K, c ⟨0, by omega⟩ ≠ 0 ∧
      π * (awDeriv r)^[k] (p (n + k)) = ∑ j : Fin (2 * k + 1), C (c j) * p (n + j.1)) :
    IsOrthogonalFamily (L.comp (LinearMap.mulLeft K π))
      (fun n ↦ (awDeriv r)^[k] (p (n + k))) := by
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm
  have hq_deg : ∀ n : ℕ, ((awDeriv r)^[k] (p (n + k))).natDegree = n := fun n ↦ by
    have h := natDegree_awDeriv_iterate hγ (k := k) (hp.ne_zero (n + k))
      (by rw [hp.natDegree_eq (n + k)]; omega)
    rwa [hp.natDegree_eq (n + k), Nat.add_sub_cancel] at h
  have hq_ne : ∀ n : ℕ, (awDeriv r)^[k] (p (n + k)) ≠ 0 := fun n ↦ by
    have hlc := leadingCoeff_awDeriv_iterate hγ (k := k) (hp.ne_zero (n + k))
      (by rw [hp.natDegree_eq (n + k)]; omega)
    rw [hp.natDegree_eq (n + k), Nat.add_sub_cancel] at hlc
    exact leadingCoeff_ne_zero.mp (hlc ▸ mul_ne_zero (div_ne_zero
      (awGammaFact_ne_zero_of_pow hr0 hr_pow (n + k)) (awGammaFact_ne_zero_of_pow hr0 hr_pow n))
      (leadingCoeff_ne_zero.mpr (hp.ne_zero (n + k))))
  refine ⟨fun n ↦ ⟨hq_deg n, hq_ne n⟩, ?_, ?_⟩
  · intro m n hmn
    wlog hlt : m < n generalizing m n
    · rw [mul_comm]; exact this n m hmn.symm (by omega)
    obtain ⟨c, _, hc⟩ := hstruct n
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [show π * ((awDeriv r)^[k] (p (m + k)) * (awDeriv r)^[k] (p (n + k))) =
        (awDeriv r)^[k] (p (m + k)) * (π * (awDeriv r)^[k] (p (n + k))) by ring, hc,
      Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (awDeriv r)^[k] (p (m + k)) * (C (c j) * p (n + j.1)) =
        C (c j) * ((awDeriv r)^[k] (p (m + k)) * p (n + j.1)) by ring,
      ← smul_eq_C_mul, map_smul,
      linearFunctional_mul_eq_zero_of_natDegree_lt hp (Or.inr (by rw [hq_deg m]; omega)),
      smul_zero]
  · intro n
    obtain ⟨c, hc0, hc⟩ := hstruct n
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, sq]
    rw [show π * ((awDeriv r)^[k] (p (n + k)) * (awDeriv r)^[k] (p (n + k))) =
        (awDeriv r)^[k] (p (n + k)) * (π * (awDeriv r)^[k] (p (n + k))) by ring, hc,
      Finset.mul_sum, map_sum, Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ by
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
        rw [show (awDeriv r)^[k] (p (n + k)) * (C (c j) * p (n + j.1)) =
            C (c j) * ((awDeriv r)^[k] (p (n + k)) * p (n + j.1)) by ring,
          ← smul_eq_C_mul, map_smul,
          linearFunctional_mul_eq_zero_of_natDegree_lt hp (Or.inr (by rw [hq_deg n]; omega)),
          smul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Nat.add_zero]
    rw [show (awDeriv r)^[k] (p (n + k)) * (C (c ⟨0, by omega⟩) * p n) =
        C (c ⟨0, by omega⟩) * ((awDeriv r)^[k] (p (n + k)) * p n) by ring,
      ← smul_eq_C_mul, map_smul, smul_eq_mul,
      linearFunctional_mul_self_eq_of_natDegree_eq hp (hq_deg n)]
    exact mul_ne_zero hc0 (mul_ne_zero (div_ne_zero (leadingCoeff_ne_zero.mpr (hq_ne n))
      (leadingCoeff_ne_zero.mpr (hp.ne_zero n))) (hp.apply_sq_ne_zero n))

/-- **Structure Relation (Eq. (3), forward corollary; `main.tex:150–154`)**: any orthogonal
polynomial family `(p_n)` satisfying Eq. (3) with `m = k ≥ 1` is an Askey–Wilson family, and so
is every shifted `D_q`-derivative family `(D_q^j p_{n+j})_{n ≥ 0}` (in particular `j = k - 1`). -/
theorem structureRelation_implies_isAskeyWilsonFamily {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L : K[X] →ₗ[K] K} {p : ℕ → K[X]} (hp : IsOrthogonalFamily L p)
    {k : ℕ} (hk : 1 ≤ k) {π : K[X]}
    (hstruct : ∀ n : ℕ, ∃ c : Fin (2 * k + 1) → K, c ⟨0, by omega⟩ ≠ 0 ∧
      π * (awDeriv r)^[k] (p (n + k)) = ∑ j : Fin (2 * k + 1), C (c j) * p (n + j.1)) :
    IsAskeyWilsonFamily r p ∧
    IsAskeyWilsonFamily r (fun n ↦ (awDeriv r)^[k - 1] (p (n + (k - 1)))) := by
  have hpk := isOrthogonalFamily_awDeriv_of_structureRelation hr0 hr_pow hp hk hstruct
  exact ⟨conjecture_C2_castillo_mbouna hr0 hr_pow hk hp hpk,
    theorem_L_castillo_mbouna hr0 hr_pow hk hp hpk⟩

/-- **Corollary (`k = 2, m = 2`, Kenfack Nangho–Jordaan `[KJ19]`; `main.tex:154`)**:
An orthogonal polynomial sequence `(p_n)` satisfying
`π * D_q^2 p_{n+2} = c0 p_n + c1 p_{n+1} + c2 p_{n+2} + c3 p_{n+3} + c4 p_{n+4}`
with `c0 ≠ 0` is an Askey–Wilson family. -/
theorem structureRelation_k2_m2_KJ19 {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L : K[X] →ₗ[K] K} {p : ℕ → K[X]} (hp : IsOrthogonalFamily L p) {π : K[X]}
    (hstruct : ∀ n : ℕ, ∃ c0 c1 c2 c3 c4 : K, c0 ≠ 0 ∧
      π * awDeriv r (awDeriv r (p (n + 2))) =
        C c0 * p n + C c1 * p (n + 1) + C c2 * p (n + 2) + C c3 * p (n + 3) + C c4 * p (n + 4)) :
    IsAskeyWilsonFamily r p := by
  refine (structureRelation_implies_isAskeyWilsonFamily hr0 hr_pow hp (k := 2) (by omega)
    (π := π) fun n ↦ ?_).1
  obtain ⟨c0, c1, c2, c3, c4, hc0, h⟩ := hstruct n
  refine ⟨![c0, c1, c2, c3, c4], hc0, ?_⟩
  simpa [Fin.sum_univ_five, Function.iterate_succ_apply'] using h

/-- **Structure Relation (Eq. (3), even-order converse; `main.tex:150–154`)**:
If `(p_n)` and `(D_q^{2s} p_{n+2s})` (`s ≥ 1`) are orthogonal polynomial sequences with
respect to linear functionals `L₁, L₂`, then there exists a nonzero polynomial `π : K[X]` of
degree at most `4 * s` (not depending on `n`) satisfying Eq. (3) with `m = k = 2 * s`. -/
theorem structureRelation_converse_even {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p) {s : ℕ} (hs : 1 ≤ s)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[2 * s] (p (n + 2 * s)))) :
    ∃ π : K[X], π ≠ 0 ∧ π.natDegree ≤ 4 * s ∧ ∀ n : ℕ,
      ∃ c : Fin (2 * (2 * s) + 1) → K, c ⟨0, by omega⟩ ≠ 0 ∧
        π * (awDeriv r)^[2 * s] (p (n + 2 * s)) =
          ∑ j : Fin (2 * (2 * s) + 1), C (c j) * p (n + j.1) :=
  structureRelation_converse_even_of_isAskeyWilsonFamily hr0 hr_pow hp
    (conjecture_C2_castillo_mbouna hr0 hr_pow (by omega) hp hpk) hs hpk

/-- **Structure Relation (Eq. (3), even-order iff; `main.tex:150–154`)**:
For every even order `k = 2 * s` (`s ≥ 1`), an orthogonal sequence `(p_n)` satisfies Eq. (3)
for some nonzero `π : K[X]` independent of `n` if and only if `(D_q^{2s} p_{n+2s})` is also
an orthogonal polynomial sequence. -/
theorem structureRelation_iff_even {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {L₁ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p) {s : ℕ} (hs : 1 ≤ s) :
    (∃ π : K[X], π ≠ 0 ∧ ∀ n : ℕ,
      ∃ c : Fin (2 * (2 * s) + 1) → K, c ⟨0, by omega⟩ ≠ 0 ∧
        π * (awDeriv r)^[2 * s] (p (n + 2 * s)) =
          ∑ j : Fin (2 * (2 * s) + 1), C (c j) * p (n + j.1)) ↔
      ∃ L₂ : K[X] →ₗ[K] K,
        IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[2 * s] (p (n + 2 * s))) :=
  ⟨fun ⟨π, _, hstruct⟩ ↦ ⟨L₁.comp (LinearMap.mulLeft K π),
      isOrthogonalFamily_awDeriv_of_structureRelation hr0 hr_pow hp (by omega) hstruct⟩,
   fun ⟨_, hpk⟩ ↦
      let ⟨π, hπ, _, hstruct⟩ := structureRelation_converse_even hr0 hr_pow hp hs hpk
      ⟨π, hπ, hstruct⟩⟩

end StructureRelation

section LimitingCases

variable {K : Type*} [Field K] [CharZero K]

/-- **Conjecture 1.2 (classical derivative `D` case with full Bochner classification)**
(`main.tex:119–122`): If `(p_n)` and `(D^k p_{n+k})` (`k ≥ 1`) are orthogonal polynomial sequences
over a field `K` of characteristic zero, then over `AlgebraicClosure K` the sequence `(p_n)` reduces
up to degreewise nonzero scalar multiples and affine coordinate change to `monicHermite`,
`monicLaguerre`, `genBesselPoly`, or `monicJacobi`. -/
theorem conjecture_C2_castillo_mbouna_deriv_bochner {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    {k : ℕ} (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ derivative^[k] (p (n + k)))) :
    let L := AlgebraicClosure K
    let φ : K →+* L := algebraMap K L
    (∃ u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicHermite L n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicLaguerre L α n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (genBesselPoly L α n).comp (C u * X + C c)) ∨
    (∃ α β u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicJacobi L α β n).comp (C u * X + C c)) :=
  isClassicalDerivFamily_algebraicClosure hp (conjecture_C2_castillo_mbouna_deriv hk hp hpk)

/-- **Conjecture 1.1 (classical derivative `D` case with full Bochner classification)**
(`main.tex:114–117`). -/
theorem conjecture_C1_castillo_mbouna_deriv_bochner {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p)
    (hp1 : IsOrthogonalFamily L₂ (fun n ↦ derivative (p (n + 1)))) :
    let L := AlgebraicClosure K
    let φ : K →+* L := algebraMap K L
    (∃ u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicHermite L n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicLaguerre L α n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (genBesselPoly L α n).comp (C u * X + C c)) ∨
    (∃ α β u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicJacobi L α β n).comp (C u * X + C c)) :=
  conjecture_C2_castillo_mbouna_deriv_bochner (k := 1) le_rfl hp (by simpa using hp1)

end LimitingCases

end Papers.arxiv_2202_02637
