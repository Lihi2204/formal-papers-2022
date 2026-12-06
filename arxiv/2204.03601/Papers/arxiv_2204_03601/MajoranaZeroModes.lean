module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v1),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03601.PauliAndMajorana
public import Papers.arxiv_2204_03601.SpinChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Majorana Zero Modes and Fermionic Defect Hamiltonians

This module formalizes the Jordan–Wigner Majorana fermion representation, quadratic spin–Majorana
identities, fermionic defect Hamiltonians, and localized and delocalized Majorana zero modes of the
duality-defect Ising chain from Section 2 (`sec:defects`) of Rogerson, Pollmann, and Roy,
*Entanglement entropy and negativity in the Ising model with defects* (`arXiv:2204.03601v1`).

## Main declarations

- Jordan–Wigner Majorana operators and Clifford relations:
  `Papers.arxiv_2204_03601.jwGamma`, `Papers.arxiv_2204_03601.jwGammaOdd`,
  `Papers.arxiv_2204_03601.jwGammaEven`, `isMajoranaFamily_jwGamma`, `jwGamma_isHermitian`,
  `jwGamma_mul_self`, `jwGamma_anticomm_of_ne`, `jwGamma_mem_unitaryGroup`,
  `jwGammaOdd_eq_sigmaX_mul_prod_sigmaZ`, `jwGammaEven_eq_sigmaY_mul_prod_sigmaZ`, and
  `commutator_jwGamma_mul`.
- Exact quadratic spin–Majorana identities and $\mathbb{Z}_2$ parity charge:
  `neg_I_smul_jwGammaOdd_mul_jwGammaEven`, `I_smul_jwGammaOdd_mul_jwGammaEven`,
  `I_smul_jwGammaEven_mul_jwGammaOdd`, `I_smul_jwGammaEven_mul_jwGammaEven`,
  `Papers.arxiv_2204_03601.jwParityCharge`, `jwParityCharge_eq_parityOp`, and
  `jwGamma_anticomm_jwParityCharge`.
- Fermionic defect Hamiltonians and preprint normalization/dummy-index witnesses:
  `Papers.arxiv_2204_03601.dualityDefectMajorana`,
  `dualityDefectHamiltonian_eq_dualityDefectMajorana`,
  `Papers.arxiv_2204_03601.energyDefectMajorana`,
  `energyDefectHamiltonian_eq_energyDefectMajorana`,
  `Papers.arxiv_2204_03601.dualityDefectMajoranaHalf`,
  `Papers.arxiv_2204_03601.jwParityChargeLiteral`,
  `Papers.arxiv_2204_03601.dualityDefectMajoranaLiteral`,
  `jwParityChargeLiteral_two_commutes`, `dualityDefectMajoranaLiteral_three_not_commute`, and
  `dualityDefectHamiltonian_ne_dualityDefectMajoranaHalf`.
- Localized and delocalized Majorana zero modes:
  `Papers.arxiv_2204_03601.localizedZeroMode`,
  `commute_localizedZeroMode_dualityDefectHamiltonian`,
  `localizedZeroMode_anticomm_jwParityCharge`,
  `Papers.arxiv_2204_03601.delocalizedZeroMode`, `delocalizedZeroMode_isHermitian`,
  `commute_delocalizedZeroMode_dualityDefectHamiltonian`,
  `delocalizedZeroMode_anticomm_jwParityCharge`,
  `localizedZeroMode_anticomm_delocalizedZeroMode`, and `delocalizedZeroMode_mul_self`.

## Source correspondence

- Section 2, Eq. (2.5): `jwGamma`, `jwGammaOdd`, `jwGammaEven`, `isMajoranaFamily_jwGamma`,
  `jwGammaOdd_eq_sigmaX_mul_prod_sigmaZ`, `jwGammaEven_eq_sigmaY_mul_prod_sigmaZ`.
- Section 2, Eq. (2.6): `dualityDefectMajorana`,
  `dualityDefectHamiltonian_eq_dualityDefectMajorana`, `energyDefectMajorana`,
  `energyDefectHamiltonian_eq_energyDefectMajorana`, `dualityDefectMajoranaHalf`,
  `dualityDefectMajoranaLiteral`, `dualityDefectMajoranaLiteral_three_not_commute`, and
  `dualityDefectHamiltonian_ne_dualityDefectMajoranaHalf`.
- Section 2, Eq. (2.7): `localizedZeroMode`, `commute_localizedZeroMode_dualityDefectHamiltonian`,
  `jwParityCharge`, `jwParityCharge_eq_parityOp`, `jwGamma_anticomm_jwParityCharge`,
  `localizedZeroMode_anticomm_jwParityCharge`, `jwParityChargeLiteral`, and
  `jwParityChargeLiteral_two_commutes`.
- Section 2, Eq. (2.8) and Figure 2: `delocalizedZeroMode`, `delocalizedZeroMode_isHermitian`,
  `commute_delocalizedZeroMode_dualityDefectHamiltonian`,
  `delocalizedZeroMode_anticomm_jwParityCharge`,
  `localizedZeroMode_anticomm_delocalizedZeroMode`, and `delocalizedZeroMode_mul_self`.

## Formalization Notes

- **Overall $1/2$ normalization and repeated dummy index in Eq. (2.6)**:
  The fermionic duality-defect Hamiltonian printed in Eq. (2.6) carries an overall prefactor $1/2$
  (`dualityDefectMajoranaHalf`), which equals $\frac{1}{2} H_\sigma$ rather than $H_\sigma$
  (`dualityDefectHamiltonian_ne_dualityDefectMajoranaHalf`), and writes $\gamma_{2j-1}\gamma_{2j}$
  in place of $\gamma_{2i-1}\gamma_{2i}$ in the transverse-field sum
  (`dualityDefectMajoranaLiteral`, which fails to commute with $\Lambda(b_\sigma)$ by
  `dualityDefectMajoranaLiteral_three_not_commute`).
- **Repeated dummy index in the $\mathbb{Z}_2$ charge of Eq. (2.7)**:
  Eq. (2.7) prints $Q = \prod_{i=1}^L (-i \gamma_{2j-1}\gamma_{2j})$ with the defect index $j$
  in place of the product index $i$ (`jwParityChargeLiteral`, which equals $1$ at $L = 2$ and
  fails to anticommute with $\gamma_{2j+1}$ by `jwParityChargeLiteral_two_commutes`), whereas
  $Q = \prod_{i=1}^L (-i \gamma_{2i-1}\gamma_{2i})$ equals the spin-flip parity operator $P$
  (`jwParityCharge_eq_parityOp`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_03601

private lemma pauliZ_sq_local :
    pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def, Matrix.mul_apply]

private lemma pauliX_mul_pauliY_local :
    pauliX * pauliY =
      Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_mul_pauliZ_local :
    pauliY * pauliZ =
      Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply]

/-! ### Section 1: Jordan–Wigner Majorana Operators and Clifford Algebra -/

section JordanWignerMajorana

/-- Canonical $a$-th Jordan–Wigner Majorana operator on an $L$-site spin-$1/2$ chain. -/
def jwGamma (L : ℕ) (a : Fin (2 * L)) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  majoranaMatrix L a

/-- Definitional expansion of `jwGamma`. -/
lemma jwGamma_def (L : ℕ) (a : Fin (2 * L)) :
    jwGamma L a = majoranaMatrix L a := by rfl

/-- Odd-indexed Jordan–Wigner Majorana operator $\gamma_{2k+1}$ (zero-based index $2k$) on site
`k : Fin L`. -/
def jwGammaOdd (L : ℕ) (k : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  jwGamma L ⟨2 * k.1, by omega⟩

/-- Definitional expansion of `jwGammaOdd`. -/
lemma jwGammaOdd_def (L : ℕ) (k : Fin L) :
    jwGammaOdd L k = jwGamma L ⟨2 * k.1, by omega⟩ := by rfl

/-- Even-indexed Jordan–Wigner Majorana operator $\gamma_{2k+2}$ (zero-based index $2k+1$) on site
`k : Fin L`. -/
def jwGammaEven (L : ℕ) (k : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  jwGamma L ⟨2 * k.1 + 1, by omega⟩

/-- Definitional expansion of `jwGammaEven`. -/
lemma jwGammaEven_def (L : ℕ) (k : Fin L) :
    jwGammaEven L k = jwGamma L ⟨2 * k.1 + 1, by omega⟩ := by rfl

/-- The Jordan–Wigner operators `jwGamma L` form a $2L$-element Majorana family. -/
theorem isMajoranaFamily_jwGamma (L : ℕ) : IsMajoranaFamily (jwGamma L) :=
  isMajoranaFamily_majoranaMatrix L

/-- Every Jordan–Wigner Majorana operator `jwGamma L a` is Hermitian. -/
lemma jwGamma_isHermitian (L : ℕ) (a : Fin (2 * L)) : (jwGamma L a).IsHermitian :=
  (isMajoranaFamily_jwGamma L).isHermitian a

/-- Every Jordan–Wigner Majorana operator squares to the identity: $\gamma_a^2 = I$. -/
@[simp] lemma jwGamma_mul_self (L : ℕ) (a : Fin (2 * L)) : jwGamma L a * jwGamma L a = 1 :=
  (isMajoranaFamily_jwGamma L).mul_self a

/-- Distinct Jordan–Wigner Majorana operators anticommute: $\gamma_a \gamma_b = -\gamma_b \gamma_a$.
-/
lemma jwGamma_anticomm_of_ne {L : ℕ} {a b : Fin (2 * L)} (hab : a ≠ b) :
    jwGamma L a * jwGamma L b = -(jwGamma L b * jwGamma L a) :=
  (isMajoranaFamily_jwGamma L).anticomm_of_ne hab

/-- Every Jordan–Wigner Majorana operator is unitary. -/
lemma jwGamma_mem_unitaryGroup (L : ℕ) (a : Fin (2 * L)) :
    jwGamma L a ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ :=
  (isMajoranaFamily_jwGamma L).mem_unitaryGroup a

/-- Every odd-indexed Majorana operator `jwGammaOdd L k` is Hermitian. -/
lemma jwGammaOdd_isHermitian (L : ℕ) (k : Fin L) : (jwGammaOdd L k).IsHermitian :=
  jwGamma_isHermitian L ⟨2 * k.1, by omega⟩

/-- Every even-indexed Majorana operator `jwGammaEven L k` is Hermitian. -/
lemma jwGammaEven_isHermitian (L : ℕ) (k : Fin L) : (jwGammaEven L k).IsHermitian :=
  jwGamma_isHermitian L ⟨2 * k.1 + 1, by omega⟩

/-- Every odd-indexed Majorana operator squares to the identity. -/
@[simp] lemma jwGammaOdd_mul_self (L : ℕ) (k : Fin L) : jwGammaOdd L k * jwGammaOdd L k = 1 :=
  jwGamma_mul_self L ⟨2 * k.1, by omega⟩

/-- Every even-indexed Majorana operator squares to the identity. -/
@[simp] lemma jwGammaEven_mul_self (L : ℕ) (k : Fin L) : jwGammaEven L k * jwGammaEven L k = 1 :=
  jwGamma_mul_self L ⟨2 * k.1 + 1, by omega⟩

/-- Every odd-indexed Majorana operator is unitary. -/
lemma jwGammaOdd_mem_unitaryGroup (L : ℕ) (k : Fin L) :
    jwGammaOdd L k ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ :=
  jwGamma_mem_unitaryGroup L ⟨2 * k.1, by omega⟩

/-- Every even-indexed Majorana operator is unitary. -/
lemma jwGammaEven_mem_unitaryGroup (L : ℕ) (k : Fin L) :
    jwGammaEven L k ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ :=
  jwGamma_mem_unitaryGroup L ⟨2 * k.1 + 1, by omega⟩

/-- Any odd-indexed and even-indexed Majorana operators anticommute. -/
lemma jwGammaOdd_anticomm_jwGammaEven (L : ℕ) (k m : Fin L) :
    jwGammaOdd L k * jwGammaEven L m = -(jwGammaEven L m * jwGammaOdd L k) :=
  jwGamma_anticomm_of_ne (Fin.ne_of_val_ne (by dsimp; omega))

/-- Distinct odd-indexed Majorana operators anticommute. -/
lemma jwGammaOdd_anticomm_of_ne {L : ℕ} {k m : Fin L} (hkm : k ≠ m) :
    jwGammaOdd L k * jwGammaOdd L m = -(jwGammaOdd L m * jwGammaOdd L k) :=
  jwGamma_anticomm_of_ne (Fin.ne_of_val_ne (by dsimp; omega))

/-- Distinct even-indexed Majorana operators anticommute. -/
lemma jwGammaEven_anticomm_of_ne {L : ℕ} {k m : Fin L} (hkm : k ≠ m) :
    jwGammaEven L k * jwGammaEven L m = -(jwGammaEven L m * jwGammaEven L k) :=
  jwGamma_anticomm_of_ne (Fin.ne_of_val_ne (by dsimp; omega))

private lemma list_prod_sigmaZ_eq_tensorSite (L : ℕ) :
    ∀ (l : List (Fin L)), l.Nodup →
      (l.map (sigmaZ L)).prod =
        tensorSite
          (fun r : Fin L ↦ if r ∈ l then pauliZ else 1)
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, list_prod_sigmaZ_eq_tensorSite L l hnd.2, sigmaZ_def,
      siteOp_def, tensorSite_mul]
    congr 1; funext r
    by_cases hra : r = a
    · subst hra; simp [hnd.1]
    · simp [hra]

private lemma finRange_prod_sigmaZ_eq_tensorSite (L n : ℕ) (hn : n ≤ L) :
    ((List.finRange n).map fun m ↦ sigmaZ L ⟨m.1, by omega⟩).prod =
      tensorSite
        (fun r : Fin L ↦ if r.1 < n then pauliZ else 1) := by
  let l : List (Fin L) := (List.finRange n).map fun m ↦ ⟨m.1, by omega⟩
  have hnd : l.Nodup :=
    (List.nodup_finRange n).map fun m₁ m₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
  rw [show ((List.finRange n).map fun m ↦ sigmaZ L ⟨m.1, by omega⟩).prod =
      (l.map (sigmaZ L)).prod from by rw [List.map_map]; rfl,
    list_prod_sigmaZ_eq_tensorSite L l hnd]
  congr 1; funext r
  simp_rw [show r ∈ l ↔ r.1 < n from by
    simp only [l, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.isLt, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩]

/-- Explicit Jordan–Wigner string expansion for the odd Majorana operator at site `k`:
$\gamma_{2k+1} = \sigma_k^x \prod_{m < k} \sigma_m^z$. -/
theorem jwGammaOdd_eq_sigmaX_mul_prod_sigmaZ (L : ℕ) (k : Fin L) :
    jwGammaOdd L k =
      sigmaX L k * ((List.finRange k.1).map fun m ↦ sigmaZ L ⟨m.1, by omega⟩).prod := by
  rw [jwGammaOdd_def, jwGamma_def, majoranaMatrix_def,
    finRange_prod_sigmaZ_eq_tensorSite L k.1 k.isLt.le, sigmaX_def, siteOp_def,
    tensorSite_mul]
  congr 1; funext r; rw [majoranaSiteFactor_def]
  rw [show (2 * k.1) / 2 = k.1 by omega, ite_eq_left (by omega : (2 * k.1) % 2 = 0)]
  by_cases hlt : r.1 < k.1
  · simp [hlt, Fin.ne_of_val_ne (by omega : r.1 ≠ k.1)]
  · by_cases heq : r = k
    · subst heq; simp
    · simp [hlt, Fin.val_ne_of_ne heq, heq]

/-- Explicit Jordan–Wigner string expansion for the even Majorana operator at site `k`:
$\gamma_{2k+2} = \sigma_k^y \prod_{m < k} \sigma_m^z$. -/
theorem jwGammaEven_eq_sigmaY_mul_prod_sigmaZ (L : ℕ) (k : Fin L) :
    jwGammaEven L k =
      sigmaY L k * ((List.finRange k.1).map fun m ↦ sigmaZ L ⟨m.1, by omega⟩).prod := by
  rw [jwGammaEven_def, jwGamma_def, majoranaMatrix_def,
    finRange_prod_sigmaZ_eq_tensorSite L k.1 k.isLt.le, sigmaY_def, siteOp_def,
    tensorSite_mul]
  congr 1; funext r; rw [majoranaSiteFactor_def]
  rw [show (2 * k.1 + 1) / 2 = k.1 by omega, ite_eq_right (by omega : (2 * k.1 + 1) % 2 ≠ 0)]
  by_cases hlt : r.1 < k.1
  · simp [hlt, Fin.ne_of_val_ne (by omega : r.1 ≠ k.1)]
  · by_cases heq : r = k
    · subst heq; simp
    · simp [hlt, Fin.val_ne_of_ne heq, heq]

/-- General Clifford commutator identity $[\gamma_a, \gamma_b \gamma_c] =
2 \delta_{ab} \gamma_c - 2 \delta_{ac} \gamma_b$ for distinct Majorana indices $b \neq c$. -/
theorem commutator_jwGamma_mul {L : ℕ} (a b c : Fin (2 * L)) (hbc : b ≠ c) :
    jwGamma L a * (jwGamma L b * jwGamma L c) - (jwGamma L b * jwGamma L c) * jwGamma L a =
      (if a = b then (2 : ℂ) • jwGamma L c else 0) -
        (if a = c then (2 : ℂ) • jwGamma L b else 0) := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ite_eq_right hbc, sub_zero, ← mul_assoc, jwGamma_mul_self, one_mul,
      mul_assoc (jwGamma L a) (jwGamma L c) (jwGamma L a), jwGamma_anticomm_of_ne hbc.symm,
      mul_neg, ← mul_assoc, jwGamma_mul_self, one_mul, sub_neg_eq_add, two_smul]
  · by_cases hac : a = c
    · subst hac
      rw [ite_eq_right hab, ite_eq_left rfl, zero_sub,
        show jwGamma L a * (jwGamma L b * jwGamma L a) = -jwGamma L b from by
          rw [← mul_assoc, jwGamma_anticomm_of_ne hbc.symm, neg_mul, mul_assoc, jwGamma_mul_self,
            mul_one],
        show (jwGamma L b * jwGamma L a) * jwGamma L a = jwGamma L b from by
          rw [mul_assoc, jwGamma_mul_self, mul_one], two_smul]
      abel
    · rw [ite_eq_right hab, ite_eq_right hac, sub_zero, ← mul_assoc,
        jwGamma_anticomm_of_ne hab, neg_mul, mul_assoc, jwGamma_anticomm_of_ne hac, mul_neg,
        neg_neg, ← mul_assoc, sub_self]

private lemma commute_jwGamma_mul_of_ne {L : ℕ} {a b c : Fin (2 * L)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Commute (jwGamma L a) (jwGamma L b * jwGamma L c) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, commutator_jwGamma_mul a b c hbc,
    ite_eq_right hab, ite_eq_right hac, sub_zero]

private lemma commutator_jwGamma_mul_of_ne {L : ℕ} {a b c : Fin (2 * L)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    jwGamma L a * (jwGamma L b * jwGamma L c) - (jwGamma L b * jwGamma L c) * jwGamma L a = 0 := by
  rw [commutator_jwGamma_mul a b c hbc, ite_eq_right hab, ite_eq_right hac, sub_zero]

private lemma commutator_jwGamma_mul_left {L : ℕ} (a b : Fin (2 * L)) (hab : a ≠ b) :
    jwGamma L a * (jwGamma L a * jwGamma L b) - (jwGamma L a * jwGamma L b) * jwGamma L a =
      (2 : ℂ) • jwGamma L b := by
  rw [commutator_jwGamma_mul a a b hab, ite_eq_left rfl, ite_eq_right hab, sub_zero]

private lemma commutator_jwGamma_mul_right {L : ℕ} (a b : Fin (2 * L)) (hab : a ≠ b) :
    jwGamma L b * (jwGamma L a * jwGamma L b) - (jwGamma L a * jwGamma L b) * jwGamma L b =
      -((2 : ℂ) • jwGamma L a) := by
  rw [commutator_jwGamma_mul b a b hab, ite_eq_right hab.symm, ite_eq_left rfl, zero_sub]

end JordanWignerMajorana

/-! ### Section 2: Quadratic Spin–Majorana Identities and $\mathbb{Z}_2$ Parity Charge -/

section QuadraticIdentities

/-- Same-site Majorana bilinear identity $-i \gamma_{2k+1} \gamma_{2k+2} = \sigma_k^z$. -/
theorem neg_I_smul_jwGammaOdd_mul_jwGammaEven (L : ℕ) (k : Fin L) :
    (-Complex.I) • (jwGammaOdd L k * jwGammaEven L k) = sigmaZ L k := by
  have hprod : jwGammaOdd L k * jwGammaEven L k = Complex.I • sigmaZ L k := by
    rw [sigmaZ_def, ← siteOp_smul, siteOp_def, jwGammaOdd_def, jwGammaEven_def, jwGamma_def,
      jwGamma_def, majoranaMatrix_def, majoranaMatrix_def,
      tensorSite_mul]
    congr 1; funext r
    rw [majoranaSiteFactor_def, majoranaSiteFactor_def]
    simp only [Nat.mul_div_right _ (by decide : 0 < 2),
      show (2 * k.1 + 1) / 2 = k.1 by omega,
      Nat.mul_mod_right, ↓reduceIte,
      show (2 * k.1 + 1) % 2 ≠ 0 by omega]
    by_cases hlt : r.1 < k.1
    · simp [hlt, Fin.ne_of_val_ne (by omega : r.1 ≠ k.1), pauliZ_sq_local]
    · by_cases heq : r = k
      · subst heq; simp [pauliX_mul_pauliY_local]
      · simp [hlt, heq, Fin.val_ne_of_ne heq]
  rw [hprod, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Same-site Majorana bilinear identity $i \gamma_{2k+1} \gamma_{2k+2} = -\sigma_k^z$. -/
theorem I_smul_jwGammaOdd_mul_jwGammaEven (L : ℕ) (k : Fin L) :
    Complex.I • (jwGammaOdd L k * jwGammaEven L k) = -sigmaZ L k := by
  have h := congrArg ((-1 : ℂ) • ·) (neg_I_smul_jwGammaOdd_mul_jwGammaEven L k)
  simpa [smul_smul] using h

private lemma jwGammaEven_mul_jwGamma_bondRight (L : ℕ) (i : Fin (L - 1)) (c : ℕ) (hc : c < 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M = if c = 0 then pauliX else pauliY) :
    jwGammaEven L (bondLeft i) * jwGamma L ⟨2 * (bondRight i).1 + c, by omega⟩ =
      Complex.I • (sigmaX L (bondLeft i) * siteOp L (bondRight i) M) := by
  have hsite : Complex.I • (sigmaX L (bondLeft i) * siteOp L (bondRight i) M) =
      tensorSite (Function.update
        (Function.update (fun _ : Fin L ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (bondRight i) M)
        (bondLeft i) (Complex.I • pauliX)) := by
    rw [sigmaX_def, ← Matrix.smul_mul, ← siteOp_smul, siteOp_def, siteOp_def,
      tensorSite_mul]
    congr 1; funext r
    have hLR : bondLeft i ≠ bondRight i := Fin.ne_of_val_ne (by simp)
    by_cases hL : r = bondLeft i
    · subst hL; simp [hLR]
    · by_cases hR : r = bondRight i
      · subst hR; simp [hL]
      · simp [hL, hR]
  rw [jwGammaEven_def, jwGamma_def, jwGamma_def, majoranaMatrix_def,
    majoranaMatrix_def, tensorSite_mul, hsite]
  congr 1; funext r
  rw [majoranaSiteFactor_def, majoranaSiteFactor_def]
  simp only [show (2 * (bondLeft i).1 + 1) / 2 = i.1 by simp; omega,
    show (2 * (bondRight i).1 + c) / 2 = i.1 + 1 by simp; omega,
    show (2 * (bondLeft i).1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  by_cases hlt : r.1 < i.1
  · have hlt' : r.1 < i.1 + 1 := by omega
    simp [hlt, hlt', Fin.ne_of_val_ne (by simp; omega : r.1 ≠ (bondLeft i).1),
      Fin.ne_of_val_ne (by simp; omega : r.1 ≠ (bondRight i).1), pauliZ_sq_local]
  · by_cases hL : r = bondLeft i
    · simp [hL, pauliY_mul_pauliZ_local]
    · by_cases hR : r = bondRight i
      · have hlt2 : ¬(r.1 < i.1 + 1) := by simp [hR]
        have hrval : r.1 = i.1 + 1 := by simp [hR]
        rw [ite_eq_right hlt, ite_eq_right (by omega : r.1 ≠ i.1), ite_eq_right hlt2,
          ite_eq_left hrval, Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), hR,
          Function.update_self, one_mul, hM]
        have hc01 : c = 0 ∨ c = 1 := by omega
        rcases hc01 with rfl | rfl <;> simp
      · have hne1 : r.1 ≠ i.1 := fun h ↦ hL (Fin.ext (by simpa using h))
        have hne2 : r.1 ≠ i.1 + 1 := fun h ↦ hR (Fin.ext (by simpa using h))
        have hlt2 : ¬(r.1 < i.1 + 1) := by
          have : ¬(r.1 < i.1) := hlt
          omega
        simp [hlt, hne1, hlt2, hne2, hL, hR]

/-- Nearest-neighbor bond Majorana bilinear identity
$i \gamma_{2i+2} \gamma_{2i+3} = -\sigma_i^x \sigma_{i+1}^x$. -/
theorem I_smul_jwGammaEven_mul_jwGammaOdd (L : ℕ) (i : Fin (L - 1)) :
    Complex.I • (jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) =
      -(sigmaX L (bondLeft i) * sigmaX L (bondRight i)) := by
  have h := jwGammaEven_mul_jwGamma_bondRight L i 0 (by decide) pauliX rfl
  have hidx : (⟨2 * (bondRight i).1 + 0, by omega⟩ : Fin (2 * L)) =
      ⟨2 * (bondRight i).1, by omega⟩ := Fin.ext (by simp)
  rw [hidx, ← jwGammaOdd_def, ← sigmaX_def] at h
  rw [h, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Duality-defect bond Majorana bilinear identity
$i \gamma_{2j+2} \gamma_{2j+4} = -\sigma_j^x \sigma_{j+1}^y$. -/
theorem I_smul_jwGammaEven_mul_jwGammaEven (L : ℕ) (j : Fin (L - 1)) :
    Complex.I • (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) =
      -(sigmaX L (bondLeft j) * sigmaY L (bondRight j)) := by
  have h := jwGammaEven_mul_jwGamma_bondRight L j 1 (by decide) pauliY rfl
  rw [← jwGammaEven_def, ← sigmaY_def] at h
  rw [h, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Conserved $\mathbb{Z}_2$ parity charge operator
$Q = \prod_{k=1}^L (-i \gamma_{2k-1} \gamma_{2k})$ in the Jordan–Wigner representation. -/
def jwParityCharge (L : ℕ) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  ((List.finRange L).map fun k ↦ (-Complex.I) • (jwGammaOdd L k * jwGammaEven L k)).prod

/-- Definitional expansion of `jwParityCharge`. -/
lemma jwParityCharge_def (L : ℕ) :
    jwParityCharge L =
      ((List.finRange L).map fun k ↦ (-Complex.I) • (jwGammaOdd L k * jwGammaEven L k)).prod := by
  rfl

/-- The Jordan–Wigner $\mathbb{Z}_2$ parity charge `jwParityCharge L` equals the spin-flip
parity operator `parityOp L`. -/
theorem jwParityCharge_eq_parityOp (L : ℕ) : jwParityCharge L = parityOp L := by
  rw [jwParityCharge_def]
  have hmap : ((List.finRange L).map fun k ↦ (-Complex.I) • (jwGammaOdd L k * jwGammaEven L k)) =
      (List.finRange L).map (sigmaZ L) :=
    List.map_congr_left fun k _ ↦ neg_I_smul_jwGammaOdd_mul_jwGammaEven L k
  rw [hmap, list_prod_sigmaZ_eq_tensorSite L (List.finRange L) (List.nodup_finRange L)]
  simp [parityOp_def]

private lemma parityOp_commute_list_prod_sigmaZ (L : ℕ) :
    ∀ l : List (Fin L), Commute (parityOp L) (l.map (sigmaZ L)).prod
  | [] => by simp
  | k :: l => by
    rw [List.map_cons, List.prod_cons]
    exact Commute.mul_right (parityOp_mul_sigmaZ L k) (parityOp_commute_list_prod_sigmaZ L l)

private lemma parityOp_commute_finRange_sigmaZ (L n : ℕ) (hn : n ≤ L) :
    Commute (parityOp L) ((List.finRange n).map fun m ↦ sigmaZ L ⟨m.1, by omega⟩).prod := by
  let l : List (Fin L) := (List.finRange n).map fun m ↦ ⟨m.1, by omega⟩
  rw [show ((List.finRange n).map fun m ↦ sigmaZ L ⟨m.1, by omega⟩) = l.map (sigmaZ L) from by
    rw [List.map_map]; rfl]
  exact parityOp_commute_list_prod_sigmaZ L l

private lemma parityOp_mul_jwGammaOdd (L : ℕ) (k : Fin L) :
    parityOp L * jwGammaOdd L k = -(jwGammaOdd L k * parityOp L) := by
  rw [jwGammaOdd_eq_sigmaX_mul_prod_sigmaZ, ← mul_assoc, parityOp_mul_sigmaX, neg_mul, mul_assoc,
    (parityOp_commute_finRange_sigmaZ L k.1 k.isLt.le).eq, mul_assoc]

private lemma parityOp_mul_jwGammaEven (L : ℕ) (k : Fin L) :
    parityOp L * jwGammaEven L k = -(jwGammaEven L k * parityOp L) := by
  rw [jwGammaEven_eq_sigmaY_mul_prod_sigmaZ, ← mul_assoc, parityOp_mul_sigmaY, neg_mul, mul_assoc,
    (parityOp_commute_finRange_sigmaZ L k.1 k.isLt.le).eq, mul_assoc]

/-- Every Jordan–Wigner Majorana operator anticommutes with the $\mathbb{Z}_2$ parity charge:
$\{\gamma_a, Q\} = 0$. -/
theorem jwGamma_anticomm_jwParityCharge (L : ℕ) (a : Fin (2 * L)) :
    jwGamma L a * jwParityCharge L + jwParityCharge L * jwGamma L a = 0 := by
  rw [jwParityCharge_eq_parityOp]
  let k : Fin L := ⟨a.1 / 2, by omega⟩
  rcases Nat.even_or_odd a.1 with ⟨m, hm⟩ | ⟨m, hm⟩
  · have ha : a = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ha, ← jwGammaOdd_def, parityOp_mul_jwGammaOdd, add_neg_cancel]
  · have ha : a = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ha, ← jwGammaEven_def, parityOp_mul_jwGammaEven, add_neg_cancel]

end QuadraticIdentities

/-! ### Section 3: Fermionic Defect Hamiltonians -/

section FermionicHamiltonians

/-- Fermionic Majorana representation of the duality-defect Hamiltonian on an $L$-site chain with
defect bond `j` and coupling `b`:
$H_\sigma = i \sum_{i \neq j} \gamma_{2i} \gamma_{2i+1} +
i \sum_{i \neq j+1} \gamma_{2i-1} \gamma_{2i} + i b \gamma_{2j} \gamma_{2j+2}$. -/
def dualityDefectMajorana (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  Complex.I • (∑ i ∈ Finset.univ.erase j,
      jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) +
    Complex.I • (∑ i ∈ Finset.univ.erase (bondRight j),
      jwGammaOdd L i * jwGammaEven L i) +
    (Complex.I * b) • (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j))

/-- Definitional expansion of `dualityDefectMajorana`. -/
lemma dualityDefectMajorana_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    dualityDefectMajorana L j b =
      Complex.I • (∑ i ∈ Finset.univ.erase j,
          jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) +
        Complex.I • (∑ i ∈ Finset.univ.erase (bondRight j),
          jwGammaOdd L i * jwGammaEven L i) +
        (Complex.I * b) • (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) := by rfl

/-- Exact equality between the spin-chain duality defect Hamiltonian `dualityDefectHamiltonian` and
its Majorana bilinear form `dualityDefectMajorana`. -/
theorem dualityDefectHamiltonian_eq_dualityDefectMajorana (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    dualityDefectHamiltonian L j b = dualityDefectMajorana L j b := by
  rw [dualityDefectHamiltonian_def, dualityDefectMajorana_def, Finset.smul_sum, Finset.smul_sum]
  simp_rw [I_smul_jwGammaEven_mul_jwGammaOdd, I_smul_jwGammaOdd_mul_jwGammaEven,
    Finset.sum_neg_distrib]
  rw [mul_comm Complex.I b, ← smul_smul, I_smul_jwGammaEven_mul_jwGammaEven, smul_neg]
  abel

/-- Fermionic Majorana representation of the energy-defect Hamiltonian on an $L$-site chain with
defect bond `j` and coupling `b`:
$H_\epsilon = i \sum_{i \neq j} \gamma_{2i} \gamma_{2i+1} +
i \sum_{i=1}^L \gamma_{2i-1} \gamma_{2i} + i b \gamma_{2j} \gamma_{2j+1}$. -/
def energyDefectMajorana (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  Complex.I • (∑ i ∈ Finset.univ.erase j,
      jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) +
    Complex.I • (∑ i : Fin L, jwGammaOdd L i * jwGammaEven L i) +
    (Complex.I * b) • (jwGammaEven L (bondLeft j) * jwGammaOdd L (bondRight j))

/-- Definitional expansion of `energyDefectMajorana`. -/
lemma energyDefectMajorana_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    energyDefectMajorana L j b =
      Complex.I • (∑ i ∈ Finset.univ.erase j,
          jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) +
        Complex.I • (∑ i : Fin L, jwGammaOdd L i * jwGammaEven L i) +
        (Complex.I * b) • (jwGammaEven L (bondLeft j) * jwGammaOdd L (bondRight j)) := by rfl

/-- Exact equality between the spin-chain energy defect Hamiltonian `energyDefectHamiltonian` and
its Majorana bilinear form `energyDefectMajorana`. -/
theorem energyDefectHamiltonian_eq_energyDefectMajorana (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    energyDefectHamiltonian L j b = energyDefectMajorana L j b := by
  rw [energyDefectHamiltonian_def, energyDefectMajorana_def, Finset.smul_sum, Finset.smul_sum]
  simp_rw [I_smul_jwGammaEven_mul_jwGammaOdd, I_smul_jwGammaOdd_mul_jwGammaEven,
    Finset.sum_neg_distrib]
  rw [mul_comm Complex.I b, ← smul_smul, I_smul_jwGammaEven_mul_jwGammaOdd, smul_neg]
  abel

/-- Half-normalized Majorana duality-defect Hamiltonian $\frac{1}{2} H_\sigma$. -/
def dualityDefectMajoranaHalf (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  (1 / 2 : ℂ) • dualityDefectMajorana L j b

/-- Definitional expansion of `dualityDefectMajoranaHalf`. -/
lemma dualityDefectMajoranaHalf_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    dualityDefectMajoranaHalf L j b = (1 / 2 : ℂ) • dualityDefectMajorana L j b := by rfl

/-- Literal printed product $\prod_{i=1}^L (-i \gamma_{2j-1} \gamma_{2j})$ with repeated defect
index `j`. -/
def jwParityChargeLiteral (L : ℕ) (j : Fin (L - 1)) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  ((List.finRange L).map
    fun _i ↦ (-Complex.I) • (jwGammaOdd L (bondLeft j) * jwGammaEven L (bondLeft j))).prod

/-- Definitional expansion of `jwParityChargeLiteral`. -/
lemma jwParityChargeLiteral_def (L : ℕ) (j : Fin (L - 1)) :
    jwParityChargeLiteral L j =
      ((List.finRange L).map
        fun _i ↦ (-Complex.I) • (jwGammaOdd L (bondLeft j) * jwGammaEven L (bondLeft j))).prod := by
  rfl

/-- Literal printed fermionic duality-defect Hamiltonian with $1/2$ prefactor and repeated index
`j` in the second sum. -/
def dualityDefectMajoranaLiteral (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  (Complex.I / 2) • (∑ i ∈ Finset.univ.erase j,
      jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) +
    (Complex.I / 2) • (∑ _i ∈ Finset.univ.erase (bondRight j),
      jwGammaOdd L (bondLeft j) * jwGammaEven L (bondLeft j)) +
    (Complex.I * b / 2) • (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j))

/-- Definitional expansion of `dualityDefectMajoranaLiteral`. -/
lemma dualityDefectMajoranaLiteral_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    dualityDefectMajoranaLiteral L j b =
      (Complex.I / 2) • (∑ i ∈ Finset.univ.erase j,
          jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) +
        (Complex.I / 2) • (∑ _i ∈ Finset.univ.erase (bondRight j),
          jwGammaOdd L (bondLeft j) * jwGammaEven L (bondLeft j)) +
        (Complex.I * b / 2) • (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) := by rfl

end FermionicHamiltonians

/-! ### Section 4: Localized and Delocalized Majorana Zero Modes -/

section MajoranaZeroModes

/-- Localized unpaired Majorana zero mode $\gamma_{2j+1}$ residing on site $j + 1$ of the
duality-defect chain. -/
def localizedZeroMode (L : ℕ) (j : Fin (L - 1)) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  jwGammaOdd L (bondRight j)

/-- Definitional expansion of `localizedZeroMode`. -/
lemma localizedZeroMode_def (L : ℕ) (j : Fin (L - 1)) :
    localizedZeroMode L j = jwGammaOdd L (bondRight j) := by rfl

/-- The localized Majorana zero mode is Hermitian. -/
lemma localizedZeroMode_isHermitian (L : ℕ) (j : Fin (L - 1)) :
    (localizedZeroMode L j).IsHermitian :=
  jwGammaOdd_isHermitian L (bondRight j)

/-- The localized Majorana zero mode squares to the identity. -/
@[simp] lemma localizedZeroMode_mul_self (L : ℕ) (j : Fin (L - 1)) :
    localizedZeroMode L j * localizedZeroMode L j = 1 :=
  jwGammaOdd_mul_self L (bondRight j)

/-- The localized Majorana zero mode is unitary. -/
lemma localizedZeroMode_mem_unitaryGroup (L : ℕ) (j : Fin (L - 1)) :
    localizedZeroMode L j ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ :=
  jwGammaOdd_mem_unitaryGroup L (bondRight j)

/-- The localized Majorana zero mode commutes with `dualityDefectHamiltonian L j b` for every
complex defect strength $b \in \mathbb{C}$. -/
theorem commute_localizedZeroMode_dualityDefectHamiltonian
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Commute (localizedZeroMode L j) (dualityDefectHamiltonian L j b) := by
  rw [dualityDefectHamiltonian_eq_dualityDefectMajorana, dualityDefectMajorana_def,
    localizedZeroMode_def, jwGammaOdd_def]
  refine ((Commute.smul_right (Commute.sum_right _ _ _ fun i hi ↦ ?_) Complex.I).add_right
    (Commute.smul_right (Commute.sum_right _ _ _ fun i hi ↦ ?_) Complex.I)).add_right
    (Commute.smul_right ?_ (Complex.I * b))
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
    exact commute_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
  · have hne : i.1 ≠ j.1 + 1 := by simpa [Fin.ext_iff] using (Finset.mem_erase.mp hi).1
    exact commute_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
  · exact commute_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))

/-- The localized Majorana zero mode anticommutes with the $\mathbb{Z}_2$ parity charge:
$\{\gamma_{2j+1}, Q\} = 0$. -/
theorem localizedZeroMode_anticomm_jwParityCharge (L : ℕ) (j : Fin (L - 1)) :
    localizedZeroMode L j * jwParityCharge L + jwParityCharge L * localizedZeroMode L j = 0 :=
  jwGamma_anticomm_jwParityCharge L ⟨2 * (bondRight j).1, by omega⟩

/-- Delocalized partner Majorana zero mode
$\Lambda(b) = b \sum_{k \le j} \gamma_{2k-1} + \sum_{k > j} \gamma_{2k}$
supported across the entire duality-defect chain. -/
def delocalizedZeroMode (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  b • (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) +
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k)

/-- Definitional expansion of `delocalizedZeroMode`. -/
lemma delocalizedZeroMode_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    delocalizedZeroMode L j b =
      b • (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) := by rfl

private lemma isHermitian_sum_local {ι α : Type*} (s : Finset ι) (f : ι → Matrix α α ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).eq

/-- The delocalized Majorana zero mode is Hermitian for every real defect strength
$b \in \mathbb{R}$. -/
lemma delocalizedZeroMode_isHermitian (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (delocalizedZeroMode L j b).IsHermitian := by
  rw [delocalizedZeroMode_def]
  refine Matrix.IsHermitian.add ?_
    (isHermitian_sum_local _ _ fun k _ ↦ jwGammaEven_isHermitian L k)
  simpa using (isHermitian_sum_local _ _ fun k _ ↦ jwGammaOdd_isHermitian L k).smul
    (IsSelfAdjoint.all b)

private lemma commutator_sum_left {α : Type*} [Ring α] {ι : Type*} (s : Finset ι)
    (f : ι → α) (y : α) :
    (∑ i ∈ s, f i) * y - y * (∑ i ∈ s, f i) = ∑ i ∈ s, (f i * y - y * f i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma commutator_sum_right {α : Type*} [Ring α] {ι : Type*} (s : Finset ι)
    (x : α) (f : ι → α) :
    x * (∑ i ∈ s, f i) - (∑ i ∈ s, f i) * x = ∑ i ∈ s, (x * f i - f i * x) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private lemma commutator_smul_add3 {L : ℕ} (c₁ c₂ c₃ : ℂ)
    (X A₁ A₂ A₃ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    X * (c₁ • A₁ + c₂ • A₂ + c₃ • A₃) - (c₁ • A₁ + c₂ • A₂ + c₃ • A₃) * X =
      c₁ • (X * A₁ - A₁ * X) + c₂ • (X * A₂ - A₂ * X) + c₃ • (X * A₃ - A₃ * X) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

private lemma comm_odd_bond {L : ℕ} (k : Fin L) (i : Fin (L - 1)) :
    jwGammaOdd L k * (jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) -
      (jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) * jwGammaOdd L k =
    if k = bondRight i then -((2 : ℂ) • jwGammaEven L (bondLeft i)) else 0 := by
  by_cases hk : k = bondRight i
  · subst hk
    rw [ite_eq_left rfl, jwGammaEven_def, jwGammaOdd_def]
    exact commutator_jwGamma_mul_right ⟨2 * (bondLeft i).1 + 1, by omega⟩
      ⟨2 * (bondRight i).1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
  · rw [ite_eq_right hk]
    have hk' : k.1 ≠ i.1 + 1 := fun h ↦ hk (Fin.ext (by simpa using h))
    exact commutator_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))

private lemma comm_even_bond {L : ℕ} (k : Fin L) (i : Fin (L - 1)) :
    jwGammaEven L k * (jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) -
      (jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) * jwGammaEven L k =
    if k = bondLeft i then (2 : ℂ) • jwGammaOdd L (bondRight i) else 0 := by
  by_cases hk : k = bondLeft i
  · subst hk
    rw [ite_eq_left rfl, jwGammaEven_def, jwGammaOdd_def]
    exact commutator_jwGamma_mul_left ⟨2 * (bondLeft i).1 + 1, by omega⟩
      ⟨2 * (bondRight i).1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
  · rw [ite_eq_right hk]
    have hk' : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext (by simpa using h))
    exact commutator_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))

private lemma comm_odd_field {L : ℕ} (k i : Fin L) :
    jwGammaOdd L k * (jwGammaOdd L i * jwGammaEven L i) -
      (jwGammaOdd L i * jwGammaEven L i) * jwGammaOdd L k =
    if i = k then (2 : ℂ) • jwGammaEven L k else 0 := by
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl, jwGammaOdd_def, jwGammaEven_def]
    exact commutator_jwGamma_mul_left ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega))
  · rw [ite_eq_right hik]
    have hik' : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
    exact commutator_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))

private lemma comm_even_field {L : ℕ} (k i : Fin L) :
    jwGammaEven L k * (jwGammaOdd L i * jwGammaEven L i) -
      (jwGammaOdd L i * jwGammaEven L i) * jwGammaEven L k =
    if i = k then -((2 : ℂ) • jwGammaOdd L k) else 0 := by
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl, jwGammaEven_def, jwGammaOdd_def]
    exact commutator_jwGamma_mul_right ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega))
  · rw [ite_eq_right hik]
    have hik' : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
    exact commutator_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))

private lemma commutator_leftZeroSum_bondSum (L : ℕ) (j : Fin (L - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) *
        (∑ i ∈ Finset.univ.erase j, jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) -
      (∑ i ∈ Finset.univ.erase j, jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) =
      -((2 : ℂ) • ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1), jwGammaEven L k) := by
  rw [commutator_sum_left]; simp_rw [commutator_sum_right, comm_odd_bond]; rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.univ.erase j,
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1),
        if k = bondRight i then -((2 : ℂ) • jwGammaEven L (bondLeft i)) else 0) =
      if i.1 < j.1 then -((2 : ℂ) • jwGammaEven L (bondLeft i)) else 0 := fun i _ ↦ by
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : i.1 < j.1
    · rw [ite_eq_left (by dsimp; omega), ite_eq_left hlt]
    · rw [ite_eq_right (by dsimp; omega), ite_eq_right hlt]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.univ.erase j).filter (fun i : Fin (L - 1) ↦ i.1 < j.1) =
      Finset.univ.filter (fun i : Fin (L - 1) ↦ i.1 < j.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
      true_and, and_iff_right_iff_imp]
    intro h heq; exact Nat.lt_irrefl _ (heq ▸ h)
  rw [hfilt, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ ↦ bondLeft i)
    (fun i hi ↦ by simpa using (Finset.mem_filter.mp hi).2)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨⟨k.1, by have := j.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩

private lemma commutator_leftZeroSum_fieldSum (L : ℕ) (j : Fin (L - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) *
        (∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i) -
      (∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) =
      (2 : ℂ) • ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaEven L k := by
  rw [commutator_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k.1 ≤ j.1 := (Finset.mem_filter.mp hk).2
  rw [commutator_sum_right]; simp_rw [comm_odd_field]
  simp [Fin.ne_of_val_ne (by dsimp; omega : k.1 ≠ (bondRight j).1)]

private lemma commutator_leftZeroSum_defect (L : ℕ) (j : Fin (L - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) *
        (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) -
      (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k) = 0 := by
  rw [commutator_sum_left]
  refine Finset.sum_eq_zero fun k _ ↦ commutator_jwGamma_mul_of_ne
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))

private lemma commutator_rightZeroSum_bondSum (L : ℕ) (j : Fin (L - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) *
        (∑ i ∈ Finset.univ.erase j, jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) -
      (∑ i ∈ Finset.univ.erase j, jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) =
      (2 : ℂ) • ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 + 1 < k.1), jwGammaOdd L k := by
  rw [commutator_sum_left]; simp_rw [commutator_sum_right, comm_even_bond]; rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.univ.erase j,
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1),
        if k = bondLeft i then (2 : ℂ) • jwGammaOdd L (bondRight i) else 0) =
      if j.1 < i.1 then (2 : ℂ) • jwGammaOdd L (bondRight i) else 0 := fun i _ ↦ by
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : j.1 < i.1
    · rw [ite_eq_left (by dsimp; omega), ite_eq_left hlt]
    · rw [ite_eq_right (by dsimp; omega), ite_eq_right hlt]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.univ.erase j).filter (fun i : Fin (L - 1) ↦ j.1 < i.1) =
      Finset.univ.filter (fun i : Fin (L - 1) ↦ j.1 < i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
      true_and, and_iff_right_iff_imp]
    intro h heq; exact Nat.lt_irrefl _ (heq ▸ h)
  rw [hfilt, Finset.smul_sum]
  refine Finset.sum_bij (fun i _ ↦ bondRight i)
    (fun i hi ↦ by simpa using (Finset.mem_filter.mp hi).2)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  have hkgt : j.1 + 1 < k.1 := (Finset.mem_filter.mp hk).2
  exact ⟨⟨k.1 - 1, by have := k.isLt; omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp; omega)⟩

private lemma commutator_rightZeroSum_fieldSum (L : ℕ) (j : Fin (L - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) *
        (∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i) -
      (∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) =
      -((2 : ℂ) • ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 + 1 < k.1), jwGammaOdd L k) := by
  rw [commutator_sum_left]
  have hterm : ∀ k : Fin L,
      (jwGammaEven L k *
          (∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i) -
        (∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i) *
          jwGammaEven L k) =
      if k ≠ bondRight j then -((2 : ℂ) • jwGammaOdd L k) else 0 := fun k ↦ by
    rw [commutator_sum_right]; simp_rw [comm_even_field]; simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_filter, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  dsimp; omega

private lemma commutator_rightZeroSum_defect (L : ℕ) (j : Fin (L - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) *
        (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) -
      (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k) =
      -((2 : ℂ) • jwGammaEven L (bondLeft j)) := by
  rw [commutator_sum_left]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1),
      jwGammaEven L k * (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) -
        (jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)) * jwGammaEven L k =
      if k = bondRight j then -((2 : ℂ) • jwGammaEven L (bondLeft j)) else 0 := fun k hk ↦ by
    have hkgt : j.1 < k.1 := (Finset.mem_filter.mp hk).2
    by_cases hkr : k = bondRight j
    · subst hkr
      rw [ite_eq_left rfl, jwGammaEven_def]
      exact commutator_jwGamma_mul_right ⟨2 * (bondLeft j).1 + 1, by omega⟩
        ⟨2 * (bondRight j).1 + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
    · rw [ite_eq_right hkr]
      have hkr' : k.1 ≠ j.1 + 1 := fun h ↦ hkr (Fin.ext (by simpa using h))
      exact commutator_jwGamma_mul_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
  rw [Finset.sum_congr rfl hterm]; simp

/-- The delocalized Majorana zero mode commutes with `dualityDefectHamiltonian L j b` for every
complex defect strength $b \in \mathbb{C}$. -/
theorem commute_delocalizedZeroMode_dualityDefectHamiltonian
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Commute (delocalizedZeroMode L j b) (dualityDefectHamiltonian L j b) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, dualityDefectHamiltonian_eq_dualityDefectMajorana,
    dualityDefectMajorana_def, delocalizedZeroMode_def]
  set Lsum := ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaOdd L k
  set Rsum := ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1), jwGammaEven L k
  set Bsum := ∑ i ∈ Finset.univ.erase j, jwGammaEven L (bondLeft i) * jwGammaOdd L (bondRight i)
  set Zsum := ∑ i ∈ Finset.univ.erase (bondRight j), jwGammaOdd L i * jwGammaEven L i
  set Dterm := jwGammaEven L (bondLeft j) * jwGammaEven L (bondRight j)
  have hsplit :
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1), jwGammaEven L k) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1), jwGammaEven L k) +
          jwGammaEven L (bondLeft j) := by
    have hset : Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1) =
        insert (bondLeft j) (Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; dsimp; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hL : (b • Lsum) * (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) -
        (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) * (b • Lsum) =
      (b * Complex.I) • ((2 : ℂ) • jwGammaEven L (bondLeft j)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, commutator_smul_add3,
      commutator_leftZeroSum_bondSum, commutator_leftZeroSum_fieldSum,
      commutator_leftZeroSum_defect, smul_zero, add_zero, hsplit]
    simp only [smul_add, smul_neg, neg_add_cancel_left]
    rw [← smul_smul]
  have hR : Rsum * (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) -
        (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) * Rsum =
      (b * Complex.I) • (-((2 : ℂ) • jwGammaEven L (bondLeft j))) := by
    rw [commutator_smul_add3, commutator_rightZeroSum_bondSum, commutator_rightZeroSum_fieldSum,
      commutator_rightZeroSum_defect, ← smul_add, add_neg_cancel, smul_zero, zero_add,
      mul_comm Complex.I b]
  have hL' := hL
  have hR' := hR
  calc (b • Lsum + Rsum) * (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) -
        (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) * (b • Lsum + Rsum)
      = ((b • Lsum) * (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) -
          (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) * (b • Lsum)) +
          (Rsum * (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) -
          (Complex.I • Bsum + Complex.I • Zsum + (Complex.I * b) • Dterm) * Rsum) := by
        simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = 0 := by rw [hL', hR', ← smul_add, add_neg_cancel, smul_zero]

private lemma anticomm_sum_left {α : Type*} [NonUnitalNonAssocRing α] {ι : Type*} (s : Finset ι)
    (f : ι → α) (y : α) (hf : ∀ i ∈ s, f i * y + y * f i = 0) :
    (∑ i ∈ s, f i) * y + y * (∑ i ∈ s, f i) = 0 := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero hf

private lemma anticomm_smul_add {L : ℕ} (b : ℂ)
    (x y z : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)
    (hx : x * z + z * x = 0) (hy : y * z + z * y = 0) :
    (b • x + y) * z + z * (b • x + y) = 0 := by
  calc (b • x + y) * z + z * (b • x + y)
      = b • (x * z + z * x) + (y * z + z * y) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]; abel
    _ = 0 := by rw [hx, hy, smul_zero, add_zero]

/-- The delocalized Majorana zero mode anticommutes with the $\mathbb{Z}_2$ parity charge:
$\{\Lambda(b), Q\} = 0$. -/
theorem delocalizedZeroMode_anticomm_jwParityCharge (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    delocalizedZeroMode L j b * jwParityCharge L +
      jwParityCharge L * delocalizedZeroMode L j b = 0 := by
  rw [delocalizedZeroMode_def]
  exact anticomm_smul_add b _ _ _
    (anticomm_sum_left _ (jwGammaOdd L) _ fun k _ ↦
      jwGamma_anticomm_jwParityCharge L ⟨2 * k.1, by omega⟩)
    (anticomm_sum_left _ (jwGammaEven L) _ fun k _ ↦
      jwGamma_anticomm_jwParityCharge L ⟨2 * k.1 + 1, by omega⟩)

/-- The localized and delocalized Majorana zero modes anticommute for every $b \in \mathbb{C}$:
$\{\gamma_{2j+1}, \Lambda(b)\} = 0$. -/
theorem localizedZeroMode_anticomm_delocalizedZeroMode (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    localizedZeroMode L j * delocalizedZeroMode L j b +
      delocalizedZeroMode L j b * localizedZeroMode L j = 0 := by
  rw [add_comm, localizedZeroMode_def, delocalizedZeroMode_def]
  refine anticomm_smul_add b _ _ _ ?_ ?_
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hle : k.1 ≤ j.1 := (Finset.mem_filter.mp hk).2
    rw [jwGammaOdd_anticomm_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), neg_add_cancel]
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [jwGammaOdd_anticomm_jwGammaEven, add_neg_cancel]

private lemma clifford_linear_comb_sq (L : ℕ) (v : Fin (2 * L) → ℂ) :
    (∑ a : Fin (2 * L), v a • jwGamma L a) * (∑ a : Fin (2 * L), v a • jwGamma L a) =
      (∑ a : Fin (2 * L), v a ^ 2) • (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) := by
  set S := ∑ a : Fin (2 * L), v a • jwGamma L a
  have h2 : (2 : ℂ) • (S * S) = (2 : ℂ) • ((∑ a : Fin (2 * L), v a ^ 2) •
      (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)) := by
    rw [two_smul]
    have hexp1 : S * S =
        ∑ a : Fin (2 * L), ∑ c : Fin (2 * L), (v a * v c) • (jwGamma L a * jwGamma L c) := by
      simp_rw [S, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hexp2 : S * S =
        ∑ a : Fin (2 * L), ∑ c : Fin (2 * L), (v a * v c) • (jwGamma L c * jwGamma L a) := by
      rw [hexp1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm (v c)]
    calc S * S + S * S
        = (∑ a : Fin (2 * L), ∑ c : Fin (2 * L), (v a * v c) • (jwGamma L a * jwGamma L c)) +
            (∑ a : Fin (2 * L), ∑ c : Fin (2 * L), (v a * v c) • (jwGamma L c * jwGamma L a)) := by
          conv_lhs => lhs; rw [hexp1]
          conv_lhs => rhs; rw [hexp2]
      _ = ∑ a : Fin (2 * L), ∑ c : Fin (2 * L),
            (v a * v c) • (jwGamma L a * jwGamma L c + jwGamma L c * jwGamma L a) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
      _ = ∑ a : Fin (2 * L), (2 : ℂ) • (v a ^ 2 •
            (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)) :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp [(isMajoranaFamily_jwGamma L).anticomm a, sq, smul_comm (2 : ℂ)]
      _ = (2 : ℂ) • ((∑ a : Fin (2 * L), v a ^ 2) •
            (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)) := by
          rw [← Finset.smul_sum, Finset.sum_smul]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

private def paritySplitEquiv (L : ℕ) : Fin L ⊕ Fin L ≃ Fin (2 * L) where
  toFun
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun a := if a.1 % 2 = 0 then Sum.inl ⟨a.1 / 2, by omega⟩ else Sum.inr ⟨a.1 / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp [show (2 * k.1) / 2 = k.1 by omega]
    · simp [show (2 * k.1 + 1) / 2 = k.1 by omega]
  right_inv a := by by_cases h : a.1 % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

private lemma card_fin_filter_lt (L n : ℕ) (hn : n ≤ L) :
    (Finset.univ.filter (fun k : Fin L ↦ k.1 < n)).card = n := by
  simpa using Finset.card_bij (s := Finset.univ.filter fun k : Fin L ↦ k.1 < n)
    (t := (Finset.univ : Finset (Fin n))) (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, Fin.ext rfl⟩)

/-- Exact square of the delocalized Majorana zero mode:
$\Lambda(b)^2 = \bigl((j + 1) b^2 + L - (j + 1)\bigr) I$. -/
theorem delocalizedZeroMode_mul_self (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    delocalizedZeroMode L j b * delocalizedZeroMode L j b =
      ((j.1 + 1 : ℂ) * b ^ 2 + (L - (j.1 + 1) : ℂ)) • 1 := by
  let v : Fin (2 * L) → ℂ := fun a ↦
    if a.1 % 2 = 0 then (if a.1 / 2 ≤ j.1 then b else 0)
    else (if j.1 < a.1 / 2 then 1 else 0)
  have hsum : delocalizedZeroMode L j b = ∑ a : Fin (2 * L), v a • jwGamma L a := by
    rw [← Fintype.sum_equiv (paritySplitEquiv L) _ _ fun _ ↦ rfl, Fintype.sum_sum_type,
      delocalizedZeroMode_def]
    congr 1
    · rw [Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [paritySplitEquiv, v]
      rw [ite_eq_left (by omega : (2 * k.1) % 2 = 0), show (2 * k.1) / 2 = k.1 by omega]
      split_ifs with hk <;> simp [jwGammaOdd_def]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [paritySplitEquiv, v]
      rw [ite_eq_right (by omega : (2 * k.1 + 1) % 2 ≠ 0), show (2 * k.1 + 1) / 2 = k.1 by omega]
      split_ifs with hk <;> simp [jwGammaEven_def]
  rw [hsum, clifford_linear_comb_sq]
  congr 1
  rw [← Fintype.sum_equiv (paritySplitEquiv L) _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
  have hL : (∑ k : Fin L, v (paritySplitEquiv L (Sum.inl k)) ^ 2) = (j.1 + 1 : ℂ) * b ^ 2 := by
    simp_rw [show ∀ k : Fin L, v (paritySplitEquiv L (Sum.inl k)) ^ 2 =
        if k.1 ≤ j.1 then b ^ 2 else 0 from fun k ↦ by
      dsimp [paritySplitEquiv, v]
      rw [ite_eq_left (by omega : (2 * k.1) % 2 = 0), show (2 * k.1) / 2 = k.1 by omega]
      split_ifs <;> simp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter (fun k : Fin L ↦ k.1 ≤ j.1)) =
        Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1 + 1) from by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      card_fin_filter_lt L (j.1 + 1) (by have := j.isLt; omega)]
    push_cast; rfl
  have hR : (∑ k : Fin L, v (paritySplitEquiv L (Sum.inr k)) ^ 2) = (L - (j.1 + 1) : ℂ) := by
    simp_rw [show ∀ k : Fin L, v (paritySplitEquiv L (Sum.inr k)) ^ 2 =
        if j.1 < k.1 then (1 : ℂ) else 0 from fun k ↦ by
      dsimp [paritySplitEquiv, v]
      rw [ite_eq_right (by omega : (2 * k.1 + 1) % 2 ≠ 0), show (2 * k.1 + 1) / 2 = k.1 by omega]
      split_ifs <;> simp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcomp : (Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1)).card =
        L - (Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1 + 1)).card := by
      have hcard := Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
        fun k (_ : k ∈ Finset.univ) h1 h2 ↦ by omega :
          Disjoint (Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1 + 1))
            (Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1)))
      have hunion : Finset.univ.filter (fun k : Fin L ↦ k.1 < j.1 + 1) ∪
          Finset.univ.filter (fun k : Fin L ↦ j.1 < k.1) = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [hunion, Finset.card_fin] at hcard
      omega
    have hj : j.1 < L - 1 := j.isLt
    rw [hcomp, card_fin_filter_lt L (j.1 + 1) (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hL, hR]

end MajoranaZeroModes

/-! ### Section 5: Preprint Typo and Normalization Witnesses -/

section PreprintWitnesses

/-- For $L = 2$, the literal parity product `jwParityChargeLiteral` with repeated defect index $j$
equals $1$ and fails to anticommute with $\gamma_{2j+1}$. -/
theorem jwParityChargeLiteral_two_commutes :
    let j : Fin (2 - 1) := ⟨0, by decide⟩
    jwParityChargeLiteral 2 j = 1 ∧
      localizedZeroMode 2 j * jwParityChargeLiteral 2 j +
        jwParityChargeLiteral 2 j * localizedZeroMode 2 j ≠ 0 := by
  intro j
  have hq : jwParityChargeLiteral 2 j = 1 := by
    rw [jwParityChargeLiteral_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [neg_I_smul_jwGammaOdd_mul_jwGammaEven, sigmaZ_mul_self]
  refine ⟨hq, ?_⟩
  rw [hq, mul_one, one_mul]
  intro hzero
  have hloc : localizedZeroMode 2 j = 0 :=
    smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using hzero)
  have hsq := localizedZeroMode_mul_self 2 j
  rw [hloc, zero_mul] at hsq
  have h01 := congrFun (congrFun hsq (fun _ ↦ 0)) (fun _ ↦ 0); simp at h01

private lemma jwGamma3_comm_of_ne {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    jwGamma 3 a * (jwGamma 3 b * jwGamma 3 c) - (jwGamma 3 b * jwGamma 3 c) * jwGamma 3 a = 0 :=
  commutator_jwGamma_mul_of_ne hab hac hbc

private lemma commutator_add3_left {α : Type*} [Ring α] (x y z A : α) :
    (x + (y + z)) * A - A * (x + (y + z)) =
      (x * A - A * x) + (y * A - A * y) + (z * A - A * z) := by
  simp only [add_mul, mul_add]; abel

/-- For $L = 3$, $j = 0$, $b = 1$, the literal fermionic Hamiltonian `dualityDefectMajoranaLiteral`
with repeated defect index $j$ in the second sum fails to commute with `delocalizedZeroMode 3 j 1`.
-/
theorem dualityDefectMajoranaLiteral_three_not_commute :
    let j : Fin (3 - 1) := ⟨0, by decide⟩
    ¬ Commute (dualityDefectMajoranaLiteral 3 j 1) (delocalizedZeroMode 3 j 1) := by
  intro j hcomm
  have hsub : delocalizedZeroMode 3 j 1 * dualityDefectMajoranaLiteral 3 j 1 -
      dualityDefectMajoranaLiteral 3 j 1 * delocalizedZeroMode 3 j 1 = 0 :=
    sub_eq_zero.mpr hcomm.symm.eq
  have hdeloc : delocalizedZeroMode 3 j 1 =
      jwGamma 3 ⟨0, by decide⟩ + (jwGamma 3 ⟨3, by decide⟩ + jwGamma 3 ⟨5, by decide⟩) := by
    rw [delocalizedZeroMode_def, one_smul,
      show (∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k.1 ≤ j.1), jwGammaOdd 3 k) =
        jwGamma 3 ⟨0, by decide⟩ from by
        rw [show Finset.univ.filter (fun k : Fin 3 ↦ k.1 ≤ j.1) = {⟨0, by decide⟩} from by
          ext k; fin_cases k <;> simp [j], Finset.sum_singleton, jwGammaOdd_def]; rfl,
      show (∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ j.1 < k.1), jwGammaEven 3 k) =
        jwGamma 3 ⟨3, by decide⟩ + jwGamma 3 ⟨5, by decide⟩ from by
        rw [show Finset.univ.filter (fun k : Fin 3 ↦ j.1 < k.1) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} from by ext k; fin_cases k <;> simp [j],
          Finset.sum_pair (by decide), jwGammaEven_def, jwGammaEven_def]; rfl]
  have hlit : dualityDefectMajoranaLiteral 3 j 1 =
      (Complex.I / 2) • (jwGamma 3 ⟨3, by decide⟩ * jwGamma 3 ⟨4, by decide⟩) +
        Complex.I • (jwGamma 3 ⟨0, by decide⟩ * jwGamma 3 ⟨1, by decide⟩) +
        (Complex.I / 2) • (jwGamma 3 ⟨1, by decide⟩ * jwGamma 3 ⟨3, by decide⟩) := by
    rw [dualityDefectMajoranaLiteral_def, mul_one,
      show (∑ i ∈ Finset.univ.erase j,
          jwGammaEven 3 (bondLeft i) * jwGammaOdd 3 (bondRight i)) =
        jwGamma 3 ⟨3, by decide⟩ * jwGamma 3 ⟨4, by decide⟩ from by
        rw [show Finset.univ.erase j = {⟨1, by decide⟩} from by ext i; fin_cases i <;> simp [j],
          Finset.sum_singleton, jwGammaEven_def, jwGammaOdd_def]; rfl]
    have hcard : (Finset.univ.erase (bondRight j)).card = 2 := by
      rw [show Finset.univ.erase (bondRight j) = {⟨0, by decide⟩, ⟨2, by decide⟩} from by
        ext i; fin_cases i <;> simp [j], Finset.card_pair (by decide)]
    rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat,
      smul_smul, show (Complex.I / 2) * 2 = Complex.I by norm_num]
    rfl
  set X := jwGamma 3 ⟨0, by decide⟩ + (jwGamma 3 ⟨3, by decide⟩ + jwGamma 3 ⟨5, by decide⟩)
  set A1 := jwGamma 3 ⟨3, by decide⟩ * jwGamma 3 ⟨4, by decide⟩
  set A2 := jwGamma 3 ⟨0, by decide⟩ * jwGamma 3 ⟨1, by decide⟩
  set A3 := jwGamma 3 ⟨1, by decide⟩ * jwGamma 3 ⟨3, by decide⟩
  have hc1 : X * A1 - A1 * X = (2 : ℂ) • jwGamma 3 ⟨4, by decide⟩ := by
    rw [commutator_add3_left, jwGamma3_comm_of_ne (by decide) (by decide) (by decide),
      commutator_jwGamma_mul_left (L := 3) ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
      jwGamma3_comm_of_ne (by decide) (by decide) (by decide), zero_add, add_zero]
  have hc2 : X * A2 - A2 * X = (2 : ℂ) • jwGamma 3 ⟨1, by decide⟩ := by
    rw [commutator_add3_left,
      commutator_jwGamma_mul_left (L := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
      jwGamma3_comm_of_ne (by decide) (by decide) (by decide),
      jwGamma3_comm_of_ne (by decide) (by decide) (by decide), add_zero, add_zero]
  have hc3 : X * A3 - A3 * X = -((2 : ℂ) • jwGamma 3 ⟨1, by decide⟩) := by
    rw [commutator_add3_left, jwGamma3_comm_of_ne (by decide) (by decide) (by decide),
      commutator_jwGamma_mul_right (L := 3) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
      jwGamma3_comm_of_ne (by decide) (by decide) (by decide), zero_add, add_zero]
  rw [hdeloc, hlit] at hsub
  have h2 := congrArg ((2 : ℂ) • ·) hsub
  rw [smul_zero, smul_sub, ← smul_sub, commutator_smul_add3, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul] at h2
  have hc_simp : Complex.I * (2 : ℂ) * 2 = 4 * Complex.I ∧
      2 * (Complex.I / 2 : ℂ) = Complex.I := by constructor <;> ring
  rw [hc_simp.2, hc1, hc2, hc3, smul_smul, smul_smul, smul_neg, smul_smul,
    show (Complex.I * 2) • jwGamma 3 ⟨4, by decide⟩ +
        (2 * Complex.I * 2) • jwGamma 3 ⟨1, by decide⟩ +
        -((Complex.I * 2) • jwGamma 3 ⟨1, by decide⟩) =
      (2 * Complex.I) • (jwGamma 3 ⟨1, by decide⟩ + jwGamma 3 ⟨4, by decide⟩) from by
      have h4 : (2 * Complex.I * 2 : ℂ) = 4 * Complex.I := by ring
      have h2i : (Complex.I * 2 : ℂ) = 2 * Complex.I := by ring
      rw [h4, h2i, smul_add]; module] at h2
  have hsum0 : jwGamma 3 ⟨1, by decide⟩ + jwGamma 3 ⟨4, by decide⟩ = 0 := by
    have hinv := congrArg ((2 * Complex.I)⁻¹ • ·) h2
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
  have hsq : (jwGamma 3 ⟨1, by decide⟩ + jwGamma 3 ⟨4, by decide⟩) *
      (jwGamma 3 ⟨1, by decide⟩ + jwGamma 3 ⟨4, by decide⟩) = (2 : ℂ) • 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, jwGamma_mul_self, jwGamma_mul_self,
      jwGamma_anticomm_of_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩)]
    simp [two_smul]
  rw [hsum0, zero_mul] at hsq
  have h01 := congrFun (congrFun hsq.symm (fun _ ↦ 0)) (fun _ ↦ 0); simp at h01

/-- For $L = 2$, $j = 0$, $b = 0$, `dualityDefectHamiltonian 2 j 0` does not equal the
$1/2$-normalized fermionic Hamiltonian `dualityDefectMajoranaHalf 2 j 0`. -/
theorem dualityDefectHamiltonian_ne_dualityDefectMajoranaHalf :
    let j : Fin (2 - 1) := ⟨0, by decide⟩
    dualityDefectHamiltonian 2 j 0 ≠ dualityDefectMajoranaHalf 2 j 0 := by
  intro j heq
  rw [dualityDefectMajoranaHalf_def, ← dualityDefectHamiltonian_eq_dualityDefectMajorana] at heq
  have hzero : dualityDefectHamiltonian 2 j 0 = 0 := by
    have h1 : (1 - (1 / 2 : ℂ)) • dualityDefectHamiltonian 2 j 0 = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    exact smul_right_injective _ (by norm_num : (1 - (1 / 2 : ℂ)) ≠ 0) (by simpa using h1)
  have hval : dualityDefectHamiltonian 2 j 0 = -sigmaZ 2 ⟨0, by decide⟩ := by
    rw [dualityDefectHamiltonian_def, zero_smul, sub_zero,
      show (Finset.univ.erase j : Finset (Fin 1)) = ∅ from by ext i; fin_cases i; simp [j],
      Finset.sum_empty, neg_zero, zero_sub,
      show Finset.univ.erase (bondRight j) = {⟨0, by decide⟩} from by
        ext i; fin_cases i <;> simp [j],
      Finset.sum_singleton]
  rw [hval] at hzero
  have hz : sigmaZ 2 ⟨0, by decide⟩ = 0 := neg_eq_zero.mp hzero
  have hsq := sigmaZ_mul_self 2 ⟨0, by decide⟩; rw [hz, zero_mul] at hsq
  have h01 := congrFun (congrFun hsq (fun _ ↦ 0)) (fun _ ↦ 0); simp at h01

end PreprintWitnesses

end Papers.arxiv_2204_03601

end

end
