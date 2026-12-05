module

public import Papers.arxiv_2202_02637.Elimination
public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.IsmailTheorem

import Mathlib.Tactic.FieldSimp

/-!
# Main Theorems of Castillo–Mbouna (`arXiv:2202.02637`)

Formalization of the main results of K. Castillo and D. Mbouna,
*Proof of two conjectures on Askey-Wilson polynomials* (`arXiv:2202.02637`,
*Proc. Amer. Math. Soc.* 2023):

* Theorem  (Ismail's Theorem 20.1.3): `theorem_T_ismail_characterization`,
  `theorem_T_ismail_family`, and `theorem_T_coefficients_ofRoots`.
* Full backward rigidity and resonance elimination from the Section 2 second-order equation
  (`exists_secondOrder_eq_of_threeTerm`) down to all degrees `n ≥ 0` and all derivative orders:
  `awFamily_of_threeTerm_pair`.
* Conjecture  (`conjecture_C2_castillo_mbouna`), Conjecture
  (`conjecture_C1_castillo_mbouna`), and Theorem  (`theorem_L_castillo_mbouna`,
  `theorem_L_all_shifts`) for arbitrary (not necessarily monic) orthogonal polynomial families.
* Structure-relation corollary
  (`isOrthogonalFamily_awDeriv_of_structureRelation`,
  `structureRelation_implies_isAskeyWilsonFamily`, and the `k = 2, m = 2` Kenfack Nangho–Jordaan
  corollary `structureRelation_k2_m2_KJ19`).
-/

@[expose] public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section TheoremT

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem ** (Ismail, Theorem 20.1.3; `main.tex:130–142`): necessary and sufficient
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

/-- **Theorem ** (Ismail, Theorem 20.1.3; `main.tex:130–142`): every degree-graded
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

omit [CharZero K] in
private lemma sq_ne_one_of_pow' {r : K} (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    r ^ 2 ≠ 1 := by
  simpa only [pow_one] using hr_pow 1 le_rfl

private lemma awDiffOp_C_mul' (r c : K) (A : AWQuintic K) (p : K[X]) :
    awDiffOp r A (C c * p) = C c * awDiffOp r A p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private lemma awDeriv_C_mul_iter (r c : K) (p : K[X]) (m : ℕ) :
    (awDeriv r)^[m] (C c * p) = C c * (awDeriv r)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma awDeriv_add_iter (r : K) (p q : K[X]) (m : ℕ) :
    (awDeriv r)^[m] (p + q) = (awDeriv r)^[m] p + (awDeriv r)^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma awDeriv_sub_iter (r : K) (p q : K[X]) (m : ℕ) :
    (awDeriv r)^[m] (p - q) = (awDeriv r)^[m] p - (awDeriv r)^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma awDeriv_iter_eq_zero_imp_deg_lt {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    ∀ (m : ℕ) {p : K[X]}, (awDeriv r)^[m] p = 0 → p = 0 ∨ p.natDegree < m
  | 0, p, hp => Or.inl hp
  | m + 1, p, hp => by
      by_cases hp0 : p = 0
      · exact Or.inl hp0
      · by_cases hdeg : p.natDegree = 0
        · exact Or.inr (by omega)
        · have h1 : 1 ≤ p.natDegree := by omega
          have hγ : awGamma r p.natDegree ≠ 0 := awGamma_ne_zero_of_pow hr0 hr_pow h1
          have hDp0 : awDeriv r p ≠ 0 := awDeriv_ne_zero hp0 h1 hγ
          have hDp_deg : (awDeriv r p).natDegree = p.natDegree - 1 :=
            natDegree_awDeriv hp0 h1 hγ
          rw [Function.iterate_succ_apply] at hp
          rcases awDeriv_iter_eq_zero_imp_deg_lt hr0 hr_pow m hp with h0 | hlt
          · exact absurd h0 hDp0
          · exact Or.inr (by omega)

omit [CharZero K] in
private lemma awShift_add {r : K} (hr0 : r ≠ 0) (A : AWQuintic K) (s t : ℤ) :
    (A.shift r s).shift r t = A.shift r (s + t) := by
  ext <;> simp only [AWQuintic.shift_def]
  · rw [← mul_assoc, ← zpow_add₀ hr0, add_comm t s]
  · rw [← mul_assoc, ← zpow_add₀ hr0, show 2 * t + 2 * s = 2 * (s + t) by ring]
  · rw [← mul_assoc, ← zpow_add₀ hr0, show 3 * t + 3 * s = 3 * (s + t) by ring]
  · rw [← mul_assoc, ← zpow_add₀ hr0, show 4 * t + 4 * s = 4 * (s + t) by ring]

omit [CharZero K] in
private lemma awShift_zero (r : K) (A : AWQuintic K) : A.shift r 0 = A := by
  simp [AWQuintic.shift_def]

private lemma eigenval_shift_add {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K)
    (k n : ℕ) :
    (r ^ 2)⁻¹ ^ k * (A.shift r k).eigenval r n + A.eigenval r k = A.eigenval r (n + k) := by
  have hsub := eigenval_sub hr0 hr2 A (show k ≤ n + k by omega)
  have hq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  have hsh4 : (A.shift r k).a4 = (r ^ 2) ^ (2 * k) * A.a4 := by
    simp only [AWQuintic.shift_def]
    rw [show 4 * (k : ℤ) = ((2 * (2 * k) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
  have hrhs : (r ^ 2)⁻¹ ^ k * (A.shift r k).eigenval r n =
      A.eigenval r (n + k) - A.eigenval r k := by
    rw [hsub, AWQuintic.eigenval_def, hsh4]
    dsimp only
    rw [show (A.shift r k).a0 = A.a0 from rfl, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · rw [show n + 1 - 1 = n by omega, show n + 1 + k + k - 1 = 2 * k + n by omega]
      set q : K := r ^ 2
      have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
      have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq
      rw [pow_add q (2 * k) n, pow_add q⁻¹ (n + 1) k, inv_pow, inv_pow]
      field_simp [hq, hq1, hqk, hqn]
  linear_combination hrhs

private lemma eigenval_ne_of_tail {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K} {M : ℕ}
    (hM : ∀ t : ℕ, M < t → A.a0 ≠ A.a4 * (r ^ 2) ^ t)
    {j k : ℕ} (hjk : j ≠ k) (hsum : M + 1 < j + k) :
    A.eigenval r j ≠ A.eigenval r k := by
  have hr2 := sq_ne_one_of_pow' hr_pow
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (by omega) (by omega)).symm
  intro heq
  have hsub := eigenval_sub hr0 hr2 A hlt.le
  dsimp only at hsub
  rw [heq, sub_self] at hsub
  have h1 : 4 * r ^ 2 / (1 - r ^ 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero 2 hq1)
  have h2 : (r ^ 2)⁻¹ ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hq0)
  have h3 : (r ^ 2) ^ (k - j) - 1 ≠ 0 := sub_ne_zero.mpr (hr_pow (k - j) (by omega))
  have h4 : A.a0 - A.a4 * (r ^ 2) ^ (k + j - 1) ≠ 0 :=
    sub_ne_zero.mpr (hM (k + j - 1) (by omega))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4 hsub.symm

private noncomputable def lpOp (r : K) (A : AWQuintic K) (k : ℕ) : K[X] →ₗ[K] K[X] :=
  awDiffOp r A - LinearMap.mulLeft K (C (A.eigenval r k))

private lemma lpOp_apply (r : K) (A : AWQuintic K) (k : ℕ) (p : K[X]) :
    lpOp r A k p = awDiffOp r A p - C (A.eigenval r k) * p := rfl

private lemma lpOp_C_mul (r : K) (A : AWQuintic K) (k : ℕ) (s : K) (p : K[X]) :
    lpOp r A k (C s * p) = C s * lpOp r A k p := by
  simp only [lpOp_apply, awDiffOp_C_mul']; ring

private lemma lpOp_comm (r : K) (A : AWQuintic K) (j k : ℕ) (p : K[X]) :
    lpOp r A j (lpOp r A k p) = lpOp r A k (lpOp r A j p) := by
  simp only [lpOp_apply, map_sub, awDiffOp_C_mul']; ring

private lemma lpOp_natDegree_le (r : K) (A : AWQuintic K) (k : ℕ) (p : K[X]) :
    (lpOp r A k p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_awDiffOp_le r A p) (natDegree_C_mul_le _ _))

private lemma lpOp_inj {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} {k b : ℕ} {p : K[X]} (hp : p.natDegree ≤ b)
    (hdist : ∀ j ≤ b, A.eigenval r j ≠ A.eigenval r k) (hp0 : lpOp r A k p = 0) : p = 0 := by
  by_contra hp_ne
  have htop := coeff_awDiffOp_natDegree hr0 hr_pow A p
  have hpeq : awDiffOp r A p = C (A.eigenval r k) * p := sub_eq_zero.mp hp0
  rw [hpeq, coeff_C_mul] at htop
  exact hdist p.natDegree hp (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp_ne) htop.symm)

private lemma lpOp_surj_deg_lt {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} {m d : ℕ} (hdist : ∀ j < d, A.eigenval r j ≠ A.eigenval r m) :
    ∀ {u : K[X]}, (u = 0 ∨ u.natDegree < d) →
      ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < d) ∧ lpOp r A m δ = u := by
  suffices h : ∀ (b : ℕ), b ≤ d → ∀ {u : K[X]}, (u = 0 ∨ u.natDegree < b) →
      ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < b) ∧ lpOp r A m δ = u from fun {_} hu ↦ h d le_rfl hu
  intro b
  induction b with
  | zero =>
      intro _ u hu
      rcases hu with rfl | hlt
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · omega
  | succ b ih =>
      intro hbd u hu
      rcases hu with rfl | hlt
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · by_cases hltb : u.natDegree < b
        · obtain ⟨δ, hδ, heq⟩ := ih (by omega) (Or.inr hltb)
          exact ⟨δ, hδ.imp_right (by omega), heq⟩
        · have hdeg : u.natDegree = b := by omega
          have hne : A.eigenval r b - A.eigenval r m ≠ 0 :=
            sub_ne_zero.mpr (hdist b (by omega))
          let s : K := u.coeff b / (A.eigenval r b - A.eigenval r m)
          let u' : K[X] := u - lpOp r A m (C s * X ^ b)
          have hu'_deg : u' = 0 ∨ u'.natDegree < b := by
            by_cases hu'0 : u' = 0
            · exact Or.inl hu'0
            · refine Or.inr (lt_of_le_of_ne ?_ ?_)
              · exact (natDegree_sub_le _ _).trans (max_le hdeg.le
                  ((lpOp_natDegree_le r A m _).trans
                    ((natDegree_C_mul_le _ _).trans (by simp))))
              · intro heq
                have hlc := leadingCoeff_ne_zero.mpr hu'0
                rw [leadingCoeff, heq] at hlc
                apply hlc
                have htop := coeff_awDiffOp_natDegree hr0 hr_pow A (X ^ b)
                simp only [natDegree_X_pow, coeff_X_pow_self, mul_one] at htop
                have hu'_rw : u' = u - C s * lpOp r A m (X ^ b) := by
                  dsimp only [u']; rw [lpOp_C_mul]
                rw [hu'_rw, lpOp_apply, coeff_sub, coeff_C_mul, coeff_sub, coeff_C_mul, htop,
                  coeff_X_pow_self, mul_one]
                dsimp only [s]
                rw [div_mul_cancel₀ _ hne, sub_self]
          obtain ⟨δ', hδ', hδ'_eq⟩ := ih (by omega) hu'_deg
          refine ⟨C s * X ^ b + δ', ?_, ?_⟩
          · refine Or.inr (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_))
            · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (by simp)) (Nat.lt_succ_self b)
            · rcases hδ' with rfl | h'
              · simp
              · omega
          · rw [map_add, hδ'_eq]; dsimp only [u']; ring

private lemma awDiffOp_tail_of_awDeriv_iter {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {A : AWQuintic K} {M N d : ℕ}
    (hM : ∀ t : ℕ, M < t → A.a0 ≠ A.a4 * (r ^ 2) ^ t)
    (hiter : ∀ m, N ≤ m → (awDeriv r)^[d] (lpOp r A m (P m)) = 0) :
    ∃ N₀ : ℕ, ∀ m, N₀ ≤ m → awDiffOp r A (P m) = C (A.eigenval r m) * P m := by
  classical
  have hr2 := sq_ne_one_of_pow' hr_pow
  let N₁ : ℕ := max N (max (M + 4) (d + 4))
  have hex_δ : ∀ m, N₁ ≤ m → ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < d) ∧
      lpOp r A m δ = lpOp r A m (P m) := fun m hm ↦ by
    have hlt := awDeriv_iter_eq_zero_imp_deg_lt hr0 hr_pow d (hiter m (by omega))
    exact lpOp_surj_deg_lt hr0 hr_pow
      (fun j hj ↦ eigenval_ne_of_tail hr0 hr_pow hM (by omega) (by omega)) hlt
  let δ : ℕ → K[X] := fun m ↦ if h : N₁ ≤ m then (hex_δ m h).choose else 0
  have hδ_deg : ∀ m, N₁ ≤ m → δ m = 0 ∨ (δ m).natDegree < d := fun m hm ↦ by
    have hs := (hex_δ m hm).choose_spec.1; simpa only [δ, hm, ↓reduceDIte] using hs
  have hδ_eq : ∀ m, N₁ ≤ m → lpOp r A m (δ m) = lpOp r A m (P m) := fun m hm ↦ by
    have hs := (hex_δ m hm).choose_spec.2; simpa only [δ, hm, ↓reduceDIte] using hs
  let H : ℕ → K[X] := fun m ↦ P m - δ m
  have hH_eig : ∀ m, N₁ ≤ m → awDiffOp r A (H m) = C (A.eigenval r m) * H m := fun m hm ↦ by
    apply sub_eq_zero.mp
    change lpOp r A m (P m - δ m) = 0
    rw [map_sub, hδ_eq m hm, sub_self]
  have hH_monic : ∀ m, N₁ ≤ m → (H m).Monic ∧ (H m).natDegree = m := fun m hm ↦ by
    have hPm := hP m
    rcases hδ_deg m hm with h0 | hlt
    · simp [H, h0, hPm]
    · have hlt' : (δ m).degree < (P m).degree := by
        rw [degree_eq_natDegree hPm.1.ne_zero, hPm.2]
        by_cases hδ0 : δ m = 0
        · simp [hδ0]
        · rw [degree_eq_natDegree hδ0, Nat.cast_lt]; omega
      exact ⟨hPm.1.sub_of_left hlt', by
        rw [← degree_eq_iff_natDegree_eq (hPm.1.sub_of_left hlt').ne_zero,
          degree_sub_eq_left_of_degree_lt hlt', degree_eq_natDegree hPm.1.ne_zero, hPm.2]⟩
  have hδ_rec : ∀ m, N₁ + 1 ≤ m →
      X * δ m = δ (m + 1) + C (B m) * δ m + C (C_rec m) * δ (m - 1) := by
    intro m hm
    have hm0 : N₁ ≤ m := by omega
    have hmp : N₁ ≤ m + 1 := by omega
    have hmm : N₁ ≤ m - 1 := by omega
    have hcub := awDiffOp_cubic_eigenpoly hr0 hr2 A (by omega : 1 ≤ m) (hH_eig m hm0)
    dsimp only at hcub
    set q := r ^ 2
    set c0 := 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2
    set ω := 2 * (A.a1 * q + A.a3) / q
    set η := 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2)
    have hne1 : A.eigenval r m - A.eigenval r (m - 1) ≠ 0 :=
      sub_ne_zero.mpr (eigenval_ne_of_tail hr0 hr_pow hM (by omega) (by omega))
    have hne2 : A.eigenval r m - A.eigenval r (m + 1) ≠ 0 :=
      sub_ne_zero.mpr (eigenval_ne_of_tail hr0 hr_pow hM (by omega) (by omega))
    let b : K := (ω * (A.eigenval r m - c0) + η) /
      ((A.eigenval r m - A.eigenval r (m - 1)) * (A.eigenval r m - A.eigenval r (m + 1)))
    let p : K[X] := X * H m - H (m + 1) - C b * H m
    have hLp_H : ∀ k j, N₁ ≤ j → lpOp r A k (H j) = C (A.eigenval r j - A.eigenval r k) * H j :=
      fun k j hj ↦ by rw [lpOp_apply, hH_eig j hj, map_sub]; ring
    have hLpp : lpOp r A (m + 1) (lpOp r A (m - 1) p) = 0 := by
      simp only [p, map_sub, lpOp_C_mul, lpOp_comm r A (m + 1) (m - 1) (H (m + 1))]
      have h1 : lpOp r A (m + 1) (H (m + 1)) = 0 := sub_eq_zero.mpr (hH_eig (m + 1) hmp)
      rw [h1, map_zero, sub_zero, hLp_H (m - 1) m hm0, lpOp_C_mul, hLp_H (m + 1) m hm0]
      change lpOp r A (m + 1) (lpOp r A (m - 1) (X * H m)) - _ = 0
      rw [show lpOp r A (m + 1) (lpOp r A (m - 1) (X * H m)) =
          C (ω * (A.eigenval r m - c0) + η) * H m from hcub]
      rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
      have hbc : b * (A.eigenval r m - A.eigenval r (m - 1)) *
          (A.eigenval r m - A.eigenval r (m + 1)) = ω * (A.eigenval r m - c0) + η := by
        dsimp only [b]; rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hne1 hne2)]
      rw [hbc, sub_self, map_zero, zero_mul]
    have hp_deg : p.natDegree ≤ m := by
      have hXH : (X * H m).Monic ∧ (X * H m).natDegree = m + 1 :=
        ⟨monic_X.mul (hH_monic m hm0).1, by
          rw [natDegree_mul X_ne_zero (hH_monic m hm0).1.ne_zero, natDegree_X,
            (hH_monic m hm0).2]; omega⟩
      have hsub_deg : (X * H m - H (m + 1)).natDegree ≤ m := by
        by_cases h0 : X * H m - H (m + 1) = 0
        · simp [h0]
        · have hlt := degree_sub_lt_left (p := X * H m) (q := H (m + 1)) (by
            rw [degree_eq_natDegree hXH.1.ne_zero,
              degree_eq_natDegree (hH_monic (m + 1) hmp).1.ne_zero,
              hXH.2, (hH_monic (m + 1) hmp).2]) hXH.1.ne_zero (by
                rw [hXH.1.leadingCoeff, (hH_monic (m + 1) hmp).1.leadingCoeff])
          rw [degree_eq_natDegree h0, degree_eq_natDegree hXH.1.ne_zero, hXH.2, Nat.cast_lt] at hlt
          omega
      exact (natDegree_sub_le _ _).trans (max_le hsub_deg
        ((natDegree_C_mul_le _ _).trans (hH_monic m hm0).2.le))
    have hLm1 : lpOp r A (m - 1) p = 0 :=
      lpOp_inj hr0 hr_pow ((lpOp_natDegree_le _ _ _ _).trans hp_deg)
        (fun j hj ↦ eigenval_ne_of_tail hr0 hr_pow hM (by omega) (by omega)) hLpp
    have hp_deg' : p.natDegree ≤ m - 1 := by
      by_contra hgt; push Not at hgt
      have hpd : p.natDegree = m := le_antisymm hp_deg (by omega)
      have htop := coeff_awDiffOp_natDegree hr0 hr_pow A p
      have hpeq : awDiffOp r A p = C (A.eigenval r (m - 1)) * p := sub_eq_zero.mp hLm1
      rw [hpeq, coeff_C_mul, hpd] at htop
      have hlc : p.coeff m ≠ 0 := by
        have h := (leadingCoeff_ne_zero (p := p)).mpr fun h0 ↦ by rw [h0] at hpd; simp at hpd; omega
        rwa [leadingCoeff, hpd] at h
      exact hne1 (sub_eq_zero.mpr (mul_right_cancel₀ hlc htop.symm))
    let c : K := p.coeff (m - 1)
    have hp_eq : p = C c * H (m - 1) := by
      apply sub_eq_zero.mp
      have hd_lt : (p - C c * H (m - 1)).natDegree ≤ m - 2 := by
        by_cases h0 : p - C c * H (m - 1) = 0
        · simp [h0]
        · have hle : (p - C c * H (m - 1)).natDegree ≤ m - 1 :=
            (natDegree_sub_le _ _).trans (max_le hp_deg'
              ((natDegree_C_mul_le _ _).trans (hH_monic (m - 1) hmm).2.le))
          have hne_deg : (p - C c * H (m - 1)).natDegree ≠ m - 1 := fun heq ↦ by
            have hlc := leadingCoeff_ne_zero.mpr h0
            rw [leadingCoeff, heq] at hlc
            apply hlc
            have hHc : (H (m - 1)).coeff (m - 1) = 1 := by
              simpa [(hH_monic (m - 1) hmm).2] using (hH_monic (m - 1) hmm).1.coeff_natDegree
            rw [coeff_sub, coeff_C_mul, hHc, mul_one, sub_self]
          omega
      exact lpOp_inj hr0 hr_pow hd_lt
        (fun j hj ↦ eigenval_ne_of_tail hr0 hr_pow hM (j := j) (k := m - 1)
          (by omega) (by omega)) (by
          rw [map_sub, lpOp_C_mul, hLm1, lpOp_apply, sub_eq_zero.mpr (hH_eig (m - 1) hmm),
            mul_zero, sub_zero])
    have hH_rec : X * H m = H (m + 1) + C b * H m + C c * H (m - 1) := by
      dsimp only [p] at hp_eq; linear_combination hp_eq
    have hdiff : C (b - B m) * P m + C (c - C_rec m) * P (m - 1) =
        -X * δ m + δ (m + 1) + C b * δ m + C c * δ (m - 1) := by
      have hr1 := hrec1 m (by omega)
      dsimp only [H] at hH_rec
      simp only [map_sub]
      linear_combination hr1 - hH_rec
    have hdeg_rhs : (-X * δ m + δ (m + 1) + C b * δ m + C c * δ (m - 1)).natDegree ≤ d := by
      have hle_d : ∀ j, N₁ ≤ j → (δ j).natDegree ≤ d - 1 := fun j hj ↦ by
        rcases hδ_deg j hj with h0 | hlt
        · simp [h0]
        · omega
      have h1 : (-X * δ m).natDegree ≤ d := by
        rw [neg_mul, natDegree_neg]
        by_cases h0 : δ m = 0
        · simp [h0]
        · rw [natDegree_X_mul h0]
          rcases hδ_deg m hm0 with h0' | hlt
          · exact absurd h0' h0
          · omega
      have h2 : (δ (m + 1)).natDegree ≤ d := le_trans (hle_d (m + 1) hmp) (by omega)
      have h3 : (C b * δ m).natDegree ≤ d :=
        (natDegree_C_mul_le _ _).trans (le_trans (hle_d m hm0) (by omega))
      have h4 : (C c * δ (m - 1)).natDegree ≤ d :=
        (natDegree_C_mul_le _ _).trans (le_trans (hle_d (m - 1) hmm) (by omega))
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)) h4)
    have hbB : b = B m := by
      apply sub_eq_zero.mp
      have hc := congrArg (·.coeff m) hdiff
      have hPm : (P m).coeff m = 1 := by simpa [(hP m).2] using (hP m).1.coeff_natDegree
      rw [coeff_add, coeff_C_mul, coeff_C_mul, hPm, mul_one,
        coeff_eq_zero_of_natDegree_lt (by rw [(hP (m - 1)).2]; omega), mul_zero, add_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : _ < m)] at hc
      exact hc
    rw [hbB, sub_self, map_zero, zero_mul, zero_add] at hdiff
    rw [hbB] at hdeg_rhs
    have hcC : c = C_rec m := by
      apply sub_eq_zero.mp
      have hc := congrArg (·.coeff (m - 1)) hdiff
      have hPmm : (P (m - 1)).coeff (m - 1) = 1 := by
        simpa [(hP (m - 1)).2] using (hP (m - 1)).1.coeff_natDegree
      rw [coeff_C_mul, hPmm, mul_one,
        coeff_eq_zero_of_natDegree_lt (by omega : _ < m - 1)] at hc
      exact hc
    rw [hcC, sub_self, map_zero, zero_mul] at hdiff
    linear_combination hdiff
  have hstep : ∀ (t : ℕ) (M₀ : ℕ), N₁ ≤ M₀ →
      (∀ m, M₀ ≤ m → δ m = 0 ∨ (δ m).natDegree < t) →
      ∀ m, M₀ + t ≤ m → δ m = 0 := by
    intro t
    induction t with
    | zero =>
        intro M₀ _ hlt m hm
        rcases hlt m hm with h0 | hbad
        · exact h0
        · omega
    | succ t ih =>
        intro M₀ hM₀ hlt m hm
        refine ih (M₀ + 1) (by omega) (fun n hn ↦ ?_) m (by omega)
        by_cases h0 : δ n = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hrec := hδ_rec n (by omega)
          have hle_t : ∀ j, M₀ ≤ j → (δ j).natDegree ≤ t := fun j hj ↦ by
            rcases hlt j hj with h0' | hlt'
            · simp [h0']
            · omega
          have hrhs : (δ (n + 1) + C (B n) * δ n + C (C_rec n) * δ (n - 1)).natDegree ≤ t :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
              (max_le (hle_t (n + 1) (by omega)) ((natDegree_C_mul_le _ _).trans
                (hle_t n (by omega))))) ((natDegree_C_mul_le _ _).trans
                  (hle_t (n - 1) (by omega))))
          have hlhs : (X * δ n).natDegree = (δ n).natDegree + 1 := natDegree_X_mul h0
          rw [hrec] at hlhs; omega
  refine ⟨N₁ + d, fun m hm ↦ ?_⟩
  have hδ0 : δ m = 0 := hstep d N₁ le_rfl hδ_deg m hm
  have hHm := hH_eig m (by omega)
  simpa only [H, hδ0, sub_zero] using hHm

private lemma awDiffOp_downward_step {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {A : AWQuintic K} {n : ℕ} (hn : 1 ≤ n)
    (hPn : awDiffOp r A (P n) = C (A.eigenval r n) * P n)
    (hPnp1 : awDiffOp r A (P (n + 1)) = C (A.eigenval r (n + 1)) * P (n + 1))
    (hdist : ∀ j ≤ n - 1, A.eigenval r j ≠ A.eigenval r (n + 1)) :
    awDiffOp r A (P (n - 1)) = C (A.eigenval r (n - 1)) * P (n - 1) ∧
    (B n * (A.eigenval r n - A.eigenval r (n - 1)) * (A.eigenval r n - A.eigenval r (n + 1)) =
      (2 * (A.a1 * r ^ 2 + A.a3) / r ^ 2) *
        (A.eigenval r n - 4 * (r ^ 2 * A.a0 + A.a4) / (1 - r ^ 2) ^ 2) +
        8 * (r ^ 2 + 1) * (A.a0 * A.a3 * r ^ 2 + A.a1 * A.a4) / (r ^ 2 * (1 - r ^ 2) ^ 2)) := by
  have hr2 := sq_ne_one_of_pow' hr_pow
  have hcub := awDiffOp_cubic_eigenpoly hr0 hr2 A hn hPn
  dsimp only at hcub
  set q := r ^ 2
  set c0 := 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2
  set ω := 2 * (A.a1 * q + A.a3) / q
  set η := 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2)
  have hLp_n : ∀ k, lpOp r A k (P n) = C (A.eigenval r n - A.eigenval r k) * P n := fun k ↦ by
    rw [lpOp_apply, hPn, map_sub]; ring
  have h1 : lpOp r A (n + 1) (lpOp r A (n - 1) (P (n + 1))) = 0 := by
    rw [lpOp_comm, show lpOp r A (n + 1) (P (n + 1)) = 0 from sub_eq_zero.mpr hPnp1, map_zero]
  have hrec_lp := congrArg (fun u ↦ lpOp r A (n + 1) (lpOp r A (n - 1) u)) (hrec1 n hn)
  simp only [map_add, lpOp_C_mul, h1, zero_add, hLp_n] at hrec_lp
  have heq : C (C_rec n) * lpOp r A (n + 1) (lpOp r A (n - 1) (P (n - 1))) =
      C ((ω * (A.eigenval r n - c0) + η) -
        B n * (A.eigenval r n - A.eigenval r (n - 1)) *
          (A.eigenval r n - A.eigenval r (n + 1))) * P n := by
    change lpOp r A (n + 1) (lpOp r A (n - 1) (X * P n)) = _ at hrec_lp
    rw [show lpOp r A (n + 1) (lpOp r A (n - 1) (X * P n)) =
        C (ω * (A.eigenval r n - c0) + η) * P n from hcub] at hrec_lp
    simp only [map_sub, map_mul] at hrec_lp ⊢
    linear_combination -hrec_lp
  have hdeg_lhs : (C (C_rec n) * lpOp r A (n + 1) (lpOp r A (n - 1) (P (n - 1)))).natDegree ≤
      n - 1 :=
    (natDegree_C_mul_le _ _).trans ((lpOp_natDegree_le _ _ _ _).trans
      ((lpOp_natDegree_le _ _ _ _).trans (hP (n - 1)).2.le))
  have hB_eq : B n * (A.eigenval r n - A.eigenval r (n - 1)) *
      (A.eigenval r n - A.eigenval r (n + 1)) = ω * (A.eigenval r n - c0) + η := by
    apply eq_of_sub_eq_zero; symm
    have hc := congrArg (·.coeff n) heq
    have hPn_c : (P n).coeff n = 1 := by simpa [(hP n).2] using (hP n).1.coeff_natDegree
    rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < n), coeff_C_mul, hPn_c, mul_one] at hc
    linear_combination -hc
  rw [hB_eq, sub_self, map_zero, zero_mul] at heq
  have hL2 : lpOp r A (n + 1) (lpOp r A (n - 1) (P (n - 1))) = 0 :=
    (mul_eq_zero.mp heq).resolve_left (C_ne_zero.mpr (hC n hn))
  have hL1 : lpOp r A (n - 1) (P (n - 1)) = 0 :=
    lpOp_inj hr0 hr_pow ((lpOp_natDegree_le _ _ _ _).trans (hP (n - 1)).2.le) hdist hL2
  exact ⟨sub_eq_zero.mp hL1, hB_eq⟩

private lemma awRecB_eq_of_cubic_relation {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (A : AWQuintic K) (m : ℕ)
    (h1 : A.a0 - A.a4 * ((r ^ 2) ^ m) ^ 2 ≠ 0)
    (h2 : A.a0 - A.a4 * (r ^ 2) ^ 2 * ((r ^ 2) ^ m) ^ 2 ≠ 0) {b : K}
    (hb : b * (A.eigenval r (m + 1) - A.eigenval r m) *
        (A.eigenval r (m + 1) - A.eigenval r (m + 2)) =
      (2 * (A.a1 * r ^ 2 + A.a3) / r ^ 2) *
        (A.eigenval r (m + 1) - 4 * (r ^ 2 * A.a0 + A.a4) / (1 - r ^ 2) ^ 2) +
        8 * (r ^ 2 + 1) * (A.a0 * A.a3 * r ^ 2 + A.a1 * A.a4) / (r ^ 2 * (1 - r ^ 2) ^ 2)) :
    b = awRecB r A (m + 1) := by
  have hr2 := sq_ne_one_of_pow' hr_pow
  set q := r ^ 2; set u := q ^ m
  have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hr2.symm
  have hu0 : u ≠ 0 := pow_ne_zero m hq0
  have hdiff1 : A.eigenval r (m + 1) - A.eigenval r m =
      4 * q / (1 - q) ^ 2 * u⁻¹ * (1 - q⁻¹) * (A.a0 - A.a4 * u ^ 2) := by
    have h := eigenval_sub hr0 hr2 A (Nat.le_succ m)
    dsimp only at h
    rw [show m.succ - m = 1 by omega, pow_one, show m.succ + m - 1 = 2 * m by omega,
      pow_mul', inv_pow, show m.succ = m + 1 from rfl, show r ^ 2 = q from rfl,
      pow_succ q m, show q ^ m = u from rfl] at h
    rw [h]
    field_simp [hq0, hq1, hu0]
  have hdiff2 : A.eigenval r (m + 1) - A.eigenval r (m + 2) =
      -(4 * q / (1 - q) ^ 2 * (q * u)⁻¹ * (1 - q⁻¹) * (A.a0 - A.a4 * q ^ 2 * u ^ 2)) := by
    have h := eigenval_sub hr0 hr2 A (Nat.le_succ (m + 1))
    dsimp only at h
    rw [show (m + 1).succ - (m + 1) = 1 by omega, pow_one,
      show (m + 1).succ + (m + 1) - 1 = 2 + 2 * m by omega,
      pow_add, pow_mul', inv_pow, show (m + 1).succ = m + 2 from rfl,
      show r ^ 2 = q from rfl, pow_add q m 2, show q ^ m = u from rfl] at h
    have h' : A.eigenval r (m + 1) - A.eigenval r (m + 2) = -(A.eigenval r (m + 2) -
        A.eigenval r (m + 1)) := by ring
    rw [h', h]
    field_simp [hq0, hq1, hu0]
  have heig : A.eigenval r (m + 1) - 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2 =
      -4 * (A.a0 * q * (q * u)⁻¹ + A.a4 * (q * u)) / (1 - q) ^ 2 := by
    simp only [AWQuintic.eigenval_def]
    change 4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (m + 1)) * (A.a0 - A.a4 * u) -
      4 * (q * A.a0 + A.a4) / (1 - q) ^ 2 = _
    rw [inv_pow, pow_succ' q m]
    field_simp [hq0, hq1, hu0]; ring
  have hne : (A.eigenval r (m + 1) - A.eigenval r m) *
      (A.eigenval r (m + 1) - A.eigenval r (m + 2)) ≠ 0 := by
    rw [hdiff1, hdiff2]
    have h1qinv : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hr2 (by
      have := congrArg (q * ·) h; rw [mul_one, mul_inv_cancel₀ hq0] at this; exact this)
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hq0)
        (pow_ne_zero 2 hq1)) (inv_ne_zero hu0)) h1qinv) h1)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (div_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero 2 hq1))
        (inv_ne_zero (mul_ne_zero hq0 hu0))) h1qinv) h2))
  apply mul_right_cancel₀ hne
  rw [mul_assoc] at hb
  rw [hb, awRecB_succ, hdiff1, hdiff2, heig]
  dsimp only
  have h1' : A.a0 - A.a4 * u ^ 2 ≠ 0 := h1
  have h2' : A.a0 - A.a4 * q ^ 2 * u ^ 2 ≠ 0 := h2
  rw [show (r ^ 2) ^ m = u from rfl, show r ^ 2 = q from rfl]
  symm
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1') h2')]
  field_simp [hq0, hq1, hu0]; ring

private lemma awEigenPoly_two_coeff_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {B : AWQuintic K}
    (hB : ∀ m : ℕ, B.a0 ≠ B.a4 * (r ^ 2) ^ m) :
    (awEigenPoly r B 2).coeff 0 = awRecB r B 1 * awRecB r B 0 - awRecC r B 1 := by
  have h0 := awEigenPoly_threeTerm_zero hr0 hr_pow hB
  rw [awEigenPoly_zero, mul_one] at h0
  have h1 : awEigenPoly r B 1 = X - C (awRecB r B 0) := by linear_combination -h0
  have h2 := awEigenPoly_threeTerm hr0 hr_pow hB (n := 1) le_rfl
  rw [show 1 - 1 = 0 by omega, awEigenPoly_zero, mul_one, h1] at h2
  have hc := congrArg (·.coeff 0) h2
  simp only [coeff_X_mul_zero, coeff_add, coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C,
    ↓reduceIte, zero_sub, mul_neg] at hc
  linear_combination -hc

private lemma awEigenPoly_one_eq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {B : AWQuintic K}
    (hB : ∀ m : ℕ, B.a0 ≠ B.a4 * (r ^ 2) ^ m) :
    awEigenPoly r B 1 = X - C (awRecB r B 0) := by
  have h0 := awEigenPoly_threeTerm_zero hr0 hr_pow hB
  rw [awEigenPoly_zero, mul_one] at h0
  linear_combination -h0

private lemma awDeriv_iter_eigenpoly_eq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K} {s n : ℕ}
    (hs : ∀ t : ℕ, (A.shift r s).a0 ≠ (A.shift r s).a4 * (r ^ 2) ^ t)
    {p : K[X]} (hp_monic : p.Monic) (hp_deg : p.natDegree = n + s)
    (hp_eig : awDiffOp r A p = C (A.eigenval r (n + s)) * p) :
    (awDeriv r)^[s] p =
      C (awGammaFact r (n + s) / awGammaFact r n) * awEigenPoly r (A.shift r s) n := by
  have hr2 := sq_ne_one_of_pow' hr_pow
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm
  have hiter_deg : ((awDeriv r)^[s] p).natDegree = n ∧
      ((awDeriv r)^[s] p).leadingCoeff = awGammaFact r (n + s) / awGammaFact r n := by
    have h := natDegree_awDeriv_iterate hγ hp_monic.ne_zero (by omega : s ≤ p.natDegree)
    have hlc := leadingCoeff_awDeriv_iterate hγ hp_monic.ne_zero (by omega : s ≤ p.natDegree)
    rw [hp_deg, Nat.add_sub_cancel] at h hlc
    rw [hp_monic.leadingCoeff, mul_one] at hlc
    exact ⟨h, hlc⟩
  have hsh_eig : awDiffOp r (A.shift r s) ((awDeriv r)^[s] p) =
      C ((A.shift r s).eigenval r n) * (awDeriv r)^[s] p := by
    have hint := awDeriv_iterate_awDiffOp hr0 hr2 A s p
    rw [hp_eig, awDeriv_C_mul_iter] at hint
    have hev := eigenval_shift_add hr0 hr2 A s n
    have h1 : C ((r ^ 2)⁻¹ ^ s) * (awDiffOp r (A.shift r s) ((awDeriv r)^[s] p) -
        C ((A.shift r s).eigenval r n) * (awDeriv r)^[s] p) = 0 := by
      rw [mul_sub, ← mul_assoc, ← map_mul]
      have : C ((r ^ 2)⁻¹ ^ s * (A.shift r s).eigenval r n) + C (A.eigenval r s) =
          C (A.eigenval r (n + s)) := by rw [← map_add, hev]
      linear_combination -hint - this * (awDeriv r)^[s] p
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
      (C_ne_zero.mpr (pow_ne_zero s (inv_ne_zero hq0))))
  have hsmul := awDiffOp_eigenpoly_eq_smul hr0 hr_pow hs hiter_deg.1 hsh_eig
  rwa [hiter_deg.2] at hsmul

private lemma no_resonance_of_threeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {A : AWQuintic K} (hA04 : A.a0 ≠ 0 ∨ A.a4 ≠ 0) {M N₀ : ℕ}
    (hM : ∀ t : ℕ, M < t → A.a0 ≠ A.a4 * (r ^ 2) ^ t)
    (hP_tail : ∀ m, N₀ ≤ m → awDiffOp r A (P m) = C (A.eigenval r m) * P m) :
    ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m := by
  classical
  have hr2 := sq_ne_one_of_pow' hr_pow
  by_contra hres; push Not at hres
  have hS_ne : ((Finset.range (M + 1)).filter (fun m ↦ A.a0 = A.a4 * (r ^ 2) ^ m)).Nonempty := by
    rcases hres with ⟨m, hm⟩
    have hm_le : m ≤ M := by
      by_contra hgt; push Not at hgt; exact hM m hgt hm
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
  set m0 : ℕ := ((Finset.range (M + 1)).filter
    (fun m ↦ A.a0 = A.a4 * (r ^ 2) ^ m)).max' hS_ne with hm0_def
  have hm0_eq : A.a0 = A.a4 * (r ^ 2) ^ m0 :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hm0_gt : ∀ t : ℕ, m0 < t → A.a0 ≠ A.a4 * (r ^ 2) ^ t := fun t ht heq ↦ by
    by_cases htM : t ≤ M
    · have hle : t ≤ m0 := Finset.le_max' _ t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
      omega
    · exact hM t (by omega) heq
  have ha4_ne : A.a4 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm0_eq; exact hA04.elim (· hm0_eq) (· h0)
  have hP_ge : ∀ m, m0 + 1 ≤ m → awDiffOp r A (P m) = C (A.eigenval r m) * P m := by
    intro m hm
    have hdown : ∀ d : ℕ, m0 + 1 ≤ N₀ - d →
        ∀ n, N₀ - d ≤ n → awDiffOp r A (P n) = C (A.eigenval r n) * P n := by
      intro d
      induction d with
      | zero => intro _ n hn; exact hP_tail n (by omega)
      | succ d ih =>
          intro hle n hn
          by_cases hge : N₀ - d ≤ n
          · exact ih (by omega) n hge
          · have hneq : n = N₀ - (d + 1) := by omega
            subst hneq
            have hstep := awDiffOp_downward_step hr0 hr_pow hP hrec1 hC (n := N₀ - d) (by omega)
              (ih (by omega) (N₀ - d) le_rfl) (ih (by omega) (N₀ - d + 1) (by omega))
              (fun j hj ↦ eigenval_ne_of_tail hr0 hr_pow hm0_gt (by omega) (by omega))
            simpa only [show N₀ - d - 1 = N₀ - (d + 1) by omega] using hstep.1
    by_cases hge : N₀ ≤ m
    · exact hP_tail m hge
    · exact hdown (N₀ - m) (by omega) m (by omega)
  rcases Nat.eq_zero_or_pos m0 with hm0_zero | hm0_pos
  · -- Case `m0 = 0`: `A.a0 = A.a4`, so `awDiffOp r A (P 1) = 0`, hence `awDiffOpPolyG = 0`
    -- and `P 2 ∣ P 3`, contradicting `coprime_consecutive_of_threeTerm`.
    rw [hm0_zero] at hm0_eq hm0_gt hP_ge
    have hP1 := hP_ge 1 le_rfl
    have hev1 : A.eigenval r 1 = 0 := by
      simp only [AWQuintic.eigenval_def, Nat.sub_self, pow_zero, mul_one] at hm0_eq ⊢
      rw [hm0_eq, sub_self, mul_zero]
    rw [hev1, map_zero, zero_mul, awDiffOp_apply] at hP1
    have hDP1 : awDeriv r (P 1) = 1 := by
      have h1 : (awDeriv r (P 1)).natDegree = 0 := by
        rw [natDegree_awDeriv (hP 1).1.ne_zero (by rw [(hP 1).2])
          (by rw [(hP 1).2]; exact awGamma_ne_zero_of_pow hr0 hr_pow le_rfl), (hP 1).2]
      rw [eq_C_of_natDegree_eq_zero h1, ← h1, ← leadingCoeff,
        leadingCoeff_awDeriv (hP 1).1.ne_zero (by rw [(hP 1).2])
          (by rw [(hP 1).2]; exact awGamma_ne_zero_of_pow hr0 hr_pow le_rfl),
        (hP 1).2, (hP 1).1.leadingCoeff, awGamma_one hr0 hr2, mul_one, map_one]
    rw [hDP1, awDeriv_one, awAvg_one, mul_zero, zero_add, mul_one] at hP1
    have hP2 := hP_ge 2 (by omega)
    have hP3 := hP_ge 3 (by omega)
    rw [awDiffOp_apply, hP1, zero_mul, add_zero] at hP2 hP3
    have hD2P2 : awDeriv r (awDeriv r (P 2)) = C (awGamma r 2) := by
      have hdeg1 : (awDeriv r (P 2)).natDegree = 1 := by
        rw [natDegree_awDeriv (hP 2).1.ne_zero (by rw [(hP 2).2]; omega)
          (by rw [(hP 2).2]; exact awGamma_ne_zero_of_pow hr0 hr_pow (by omega)), (hP 2).2]
      have hne1 : awDeriv r (P 2) ≠ 0 :=
        awDeriv_ne_zero (hP 2).1.ne_zero (by rw [(hP 2).2]; omega)
          (by rw [(hP 2).2]; exact awGamma_ne_zero_of_pow hr0 hr_pow (by omega))
      have hdeg2 : (awDeriv r (awDeriv r (P 2))).natDegree = 0 := by
        rw [natDegree_awDeriv hne1 (by omega)
          (by rw [hdeg1]; exact awGamma_ne_zero_of_pow hr0 hr_pow le_rfl), hdeg1]
      rw [eq_C_of_natDegree_eq_zero hdeg2, ← hdeg2, ← leadingCoeff,
        leadingCoeff_awDeriv hne1 (by omega)
          (by rw [hdeg1]; exact awGamma_ne_zero_of_pow hr0 hr_pow le_rfl), hdeg1,
        leadingCoeff_awDeriv (hP 2).1.ne_zero (by rw [(hP 2).2]; omega)
          (by rw [(hP 2).2]; exact awGamma_ne_zero_of_pow hr0 hr_pow (by omega)),
        (hP 2).2, (hP 2).1.leadingCoeff, awGamma_one hr0 hr2, one_mul, mul_one]
    rw [hD2P2] at hP2
    have hγ2 := awGamma_ne_zero_of_pow hr0 hr_pow (m := 2) (by omega)
    have hf_eq : awDiffOpPolyF r A = C (A.eigenval r 2 / awGamma r 2) * P 2 := by
      apply mul_right_cancel₀ (C_ne_zero.mpr hγ2)
      rw [hP2, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hγ2]
    have hev3 : A.eigenval r 3 ≠ 0 := by
      have h := eigenval_ne_of_tail hr0 hr_pow hm0_gt (j := 3) (k := 0) (by omega) (by omega)
      rwa [AWQuintic.eigenval_zero] at h
    have hdvd : P 2 ∣ P 3 := by
      refine ⟨C ((A.eigenval r 3)⁻¹ * (A.eigenval r 2 / awGamma r 2)) *
        awDeriv r (awDeriv r (P 3)), ?_⟩
      apply mul_left_cancel₀ (C_ne_zero.mpr hev3)
      rw [← hP3, hf_eq]
      simp only [map_mul]
      have hc : C (A.eigenval r 3) * C (A.eigenval r 3)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hev3, map_one]
      linear_combination (C (A.eigenval r 2 / awGamma r 2) * P 2 *
        awDeriv r (awDeriv r (P 3))) * (-hc)
    have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP 0).1 (hP 0).2
    have hcop := coprime_consecutive_of_threeTerm hP0 hC hrec1 2
    have hunit : IsUnit (P 2) := (hcop.isUnit_of_dvd hdvd)
    have hdeg0 := natDegree_eq_zero_of_isUnit hunit
    rw [(hP 2).2] at hdeg0; omega
  · -- Case `m0 ≥ 1`: apply `(awDeriv r)^[m0 + 1]` to `(rec1)` at `n = m0 + 2` and extract
    -- `.coeff 0`; since `A.a0 = A.a4 * (r ^ 2) ^ m0`, this forces `C_rec (m0 + 2) = 0`.
    set q := r ^ 2; set u := q ^ m0
    have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
    have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hr2.symm
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hr2
    have hqp1 : q + 1 ≠ 0 := by
      intro h; exact hr_pow 2 (by omega) (by
        have : q = -1 := eq_neg_of_add_eq_zero_left h; rw [this]; norm_num)
    have hu0 : u ≠ 0 := pow_ne_zero m0 hq0
    have hstep := awDiffOp_downward_step hr0 hr_pow hP hrec1 hC (n := m0 + 2) (by omega)
      (hP_ge (m0 + 2) (by omega)) (hP_ge (m0 + 3) (by omega))
      (fun j hj ↦ eigenval_ne_of_tail hr0 hr_pow hm0_gt (by omega) (by omega))
    have hden_all : ∀ j : ℕ, 1 ≤ j → A.a0 - A.a4 * q ^ j * u ^ 2 ≠ 0 := fun j hj h ↦
      hm0_gt (2 * m0 + j) (by omega) (by
        rw [pow_add, pow_mul', show q ^ m0 = u from rfl]; linear_combination h)
    have hB_m0 : B (m0 + 2) = awRecB r A (m0 + 2) :=
      awRecB_eq_of_cubic_relation hr0 hr_pow A (m0 + 1)
        (by
          have := hden_all 2 (by omega)
          convert this using 1; dsimp [u, q]; ring)
        (by
          have := hden_all 4 (by omega)
          convert this using 1; dsimp [u, q]; ring)
        hstep.2
    have hsh_m0 : ∀ t : ℕ, (A.shift r m0).a0 ≠ (A.shift r m0).a4 * (r ^ 2) ^ t := fun t h ↦ by
      simp only [AWQuintic.shift_def] at h
      rw [show 4 * (m0 : ℤ) = ((2 * (2 * m0) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul, mul_comm ((r ^ 2) ^ (2 * m0)), mul_assoc, ← pow_add] at h
      exact hm0_gt (2 * m0 + t) (by omega) h
    have hsh_m0p1 : ∀ t : ℕ, (A.shift r (m0 + 1 : ℕ)).a0 ≠
        (A.shift r (m0 + 1 : ℕ)).a4 * (r ^ 2) ^ t := fun t h ↦ by
      simp only [AWQuintic.shift_def] at h
      rw [show 4 * ((m0 + 1 : ℕ) : ℤ) = ((2 * (2 * (m0 + 1)) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_mul, mul_comm ((r ^ 2) ^ (2 * (m0 + 1))), mul_assoc, ← pow_add] at h
      exact hm0_gt (2 * (m0 + 1) + t) (by omega) h
    have hrec := hrec1 (m0 + 2) (by omega)
    rw [hB_m0, show m0 + 2 + 1 = m0 + 3 by omega, show m0 + 2 - 1 = m0 + 1 by omega] at hrec
    have hd := congrArg (fun p : K[X] ↦ ((awDeriv r)^[m0 + 1] p).coeff 0) hrec
    rw [awDeriv_iterate_X_mul hr0 hr2 (by omega : 1 ≤ m0 + 1), Nat.add_sub_cancel,
      awDeriv_add_iter, awDeriv_add_iter, awDeriv_C_mul_iter, awDeriv_C_mul_iter,
      awDeriv_iter_eigenpoly_eq hr0 hr_pow (n := 2) hsh_m0 (hP (m0 + 2)).1
        (by rw [(hP (m0 + 2)).2]; omega)
        (by simpa [Nat.add_comm] using hP_ge (m0 + 2) (by omega)),
      awDeriv_iter_eigenpoly_eq hr0 hr_pow (n := 1) hsh_m0p1 (hP (m0 + 2)).1
        (by rw [(hP (m0 + 2)).2]; omega)
        (by rw [show 1 + (m0 + 1) = m0 + 2 by omega]; exact hP_ge (m0 + 2) (by omega)),
      awDeriv_iter_eigenpoly_eq hr0 hr_pow (n := 2) hsh_m0p1 (hP (m0 + 3)).1
        (by rw [(hP (m0 + 3)).2]; omega)
        (by rw [show 2 + (m0 + 1) = m0 + 3 by omega]; exact hP_ge (m0 + 3) (by omega)),
      awDeriv_iter_eigenpoly_eq hr0 hr_pow (n := 0) hsh_m0p1 (hP (m0 + 1)).1
        (by rw [(hP (m0 + 1)).2]; omega)
        (by rw [show 0 + (m0 + 1) = m0 + 1 by omega]; exact hP_ge (m0 + 1) (by omega)),
      awEigenPoly_zero, mul_one, awEigenPoly_one_eq hr0 hr_pow hsh_m0p1] at hd
    have hE2_avg : ∀ {B : AWQuintic K}, (∀ t, B.a0 ≠ B.a4 * (r ^ 2) ^ t) →
        (awAvg r (awEigenPoly r B 2)).coeff 0 =
          (1 - awDelta r 2) / 2 + (awRecB r B 1 * awRecB r B 0 - awRecC r B 1) := fun {B} hB ↦ by
      have hmon := monic_awEigenPoly r B 2
      have hdeg := natDegree_awEigenPoly r B 2
      have hdecomp : awEigenPoly r B 2 =
          X ^ 2 + C ((awEigenPoly r B 2).coeff 1) * X + C ((awEigenPoly r B 2).coeff 0) := by
        ext j; rcases j with _ | _ | _ | j
        · simp
        · simp
        · have hc2 : (awEigenPoly r B 2).coeff 2 = 1 := by
            simpa [hdeg] using hmon.coeff_natDegree
          simp [hc2]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : (awEigenPoly r B 2).natDegree < j + 3)]
      rw [hdecomp, map_add, map_add, awAvg_X_sq, awAvg_C_mul, awAvg_X, awAvg_C,
        awEigenPoly_two_coeff_zero hr0 hr_pow hB]
      simp [coeff_X_pow]
    rw [awAvg_C_mul, coeff_add, coeff_add, coeff_add, mul_assoc (C (awDelta r (m0 + 1))) X,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_X_mul_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg,
      hE2_avg hsh_m0, awEigenPoly_two_coeff_zero hr0 hr_pow hsh_m0p1] at hd
    simp only [mul_zero, add_zero, coeff_C_zero] at hd
    have hfk1 := awGammaFact_ne_zero_of_pow hr0 hr_pow (m0 + 1)
    have hg2 := awGamma_ne_zero_of_pow hr0 hr_pow (m := 2) (by omega)
    have hf2 : awGammaFact r 2 = awGamma r 2 := by
      rw [awGammaFact_succ, awGammaFact_one hr0 hr2, one_mul]
    have hf1 := awGammaFact_succ r (m0 + 1)
    have hf3 : awGammaFact r (m0 + 3) =
        awGammaFact r (m0 + 1) * awGamma r (m0 + 2) * awGamma r (m0 + 3) := by
      rw [awGammaFact_succ, hf1]
    rw [show 2 + m0 = m0 + 2 by omega, show 1 + (m0 + 1) = m0 + 2 by omega,
      show 2 + (m0 + 1) = m0 + 3 by omega, show 0 + (m0 + 1) = m0 + 1 by omega,
      hf1, hf3, hf2, awGammaFact_one hr0 hr2, awGammaFact_zero, div_one, div_one] at hd
    have hc_div := mul_left_cancel₀ hfk1 (show awGammaFact r (m0 + 1) *
        (awGamma r (m0 + 1) * awGamma r (m0 + 2) / awGamma r 2 *
          ((1 - awDelta r 2) / 2 +
            (awRecB r (A.shift r m0) 1 * awRecB r (A.shift r m0) 0 -
              awRecC r (A.shift r m0) 1))) =
      awGammaFact r (m0 + 1) *
        (awGamma r (m0 + 2) * awGamma r (m0 + 3) / awGamma r 2 *
          (awRecB r (A.shift r (m0 + 1 : ℕ)) 1 * awRecB r (A.shift r (m0 + 1 : ℕ)) 0 -
            awRecC r (A.shift r (m0 + 1 : ℕ)) 1) -
          awRecB r A (m0 + 2) * awGamma r (m0 + 2) *
            awRecB r (A.shift r (m0 + 1 : ℕ)) 0 + C_rec (m0 + 2)) by
      linear_combination (norm := (field_simp [hg2]; ring)) hd)
    -- Express all shifted quantities in terms of `(q, u = q^m0, A.a1, A.a2, A.a3, A.a4)` using
    -- `A.a0 = A.a4 * u`.
    set v := r ^ m0
    have hv0 : v ≠ 0 := pow_ne_zero m0 hr0
    have hv2 : v ^ 2 = u := by dsimp [u, q, v]; rw [← pow_mul, mul_comm m0 2, pow_mul]
    have hsub_r : r - r⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hr2 (by
      have := congrArg (r * ·) h; rw [mul_inv_cancel₀ hr0, ← sq] at this; exact this)
    have hq1r : r ^ 2 - 1 ≠ 0 := hq1'
    have hgk : ∀ j : ℕ, awGamma r (m0 + j) = (q ^ j * u - 1) / (r ^ j * r⁻¹ * v * (q - 1)) :=
      fun j ↦ by
        rw [awGamma_def, inv_pow, show r ^ (m0 + j) = r ^ j * v from
            pow_add r m0 j ▸ mul_comm v (r ^ j), mul_inv,
          show q ^ j = (r ^ j) ^ 2 by dsimp [q]; rw [← pow_mul, mul_comm 2 j, pow_mul]]
        rw [← hv2, show q = r ^ 2 from rfl]
        field_simp [hr0, hv0, hsub_r, hq1r]
    have hg2_eq : awGamma r 2 = (q + 1) / r := by
      rw [awGamma_two hr0 hr2, awAlpha_def]; field_simp [hr0]; ring
    have hsh_pow : ∀ (s : ℕ) (t : K), r ^ s = t → A.shift r (s : ℤ) =
        ⟨A.a0, t * A.a1, t ^ 2 * A.a2, t ^ 3 * A.a3, t ^ 4 * A.a4⟩ := fun s t ht ↦ by
      have hz : ∀ j : ℕ, r ^ ((j : ℤ) * (s : ℤ)) = t ^ j :=
        fun j ↦ by rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast, ht]
      rw [AWQuintic.shift_def, zpow_natCast, show (2 : ℤ) * s = ((2 : ℕ) : ℤ) * s from rfl, hz 2,
        show (3 : ℤ) * s = ((3 : ℕ) : ℤ) * s from rfl, hz 3,
        show (4 : ℤ) * s = ((4 : ℕ) : ℤ) * s from rfl, hz 4, ht]
    have hne_uq : ∀ j : ℕ, 1 ≤ j → 1 - q ^ j * u ≠ 0 := fun j hj h ↦
      hden_all j hj (by rw [hm0_eq]; linear_combination A.a4 * u * h)
    have hC0 : C_rec (m0 + 2) = 0 := by
      have hu1 : 1 - u ≠ 0 := fun h ↦ hr_pow m0 (by omega) (sub_eq_zero.mp h).symm
      have huq1 : 1 - q * u ≠ 0 := by simpa using hne_uq 1 le_rfl
      have huq2 : 1 - q ^ 2 * u ≠ 0 := hne_uq 2 (by omega)
      have huq3 : 1 - q ^ 3 * u ≠ 0 := hne_uq 3 (by omega)
      have huq4 : 1 - q ^ 4 * u ≠ 0 := hne_uq 4 (by omega)
      have ha4u : A.a4 * u ≠ 0 := mul_ne_zero ha4_ne hu0
      have h4ne : (4 : K) ≠ 0 := by norm_num
      have hshift_id : ∀ (k : ℕ) (t s : K), r ^ k = t → t ^ 2 = s →
          A.a4 * u - A.a4 * s ^ 2 ≠ 0 →
          A.a4 * u - A.a4 * q * s ^ 2 ≠ 0 →
          A.a4 * u - A.a4 * q ^ 2 * s ^ 2 ≠ 0 →
          awRecB r (A.shift r (k : ℤ)) 1 * awRecB r (A.shift r (k : ℤ)) 0 -
              awRecC r (A.shift r (k : ℤ)) 1 =
            (q - 1) * (A.a4 * u - A.a2 * s + A.a4 * s ^ 2) /
                (4 * (A.a4 * u - A.a4 * q * s ^ 2)) +
              q * s * (A.a1 - A.a3 * q * s) * (A.a1 - A.a3 * s) /
                (4 * (A.a4 * u - A.a4 * q * s ^ 2) * (A.a4 * u - A.a4 * q ^ 2 * s ^ 2)) := by
        intro k t s htk hts hd0 hd1 hd2
        rw [hsh_pow k t htk, awRecB_succ, awRecB_zero, awRecC_one, AWQuintic.phiPoly_def, hm0_eq]
        dsimp only
        rw [pow_zero, show r ^ 2 = q from rfl, hts,
          show t ^ 3 = t * s by rw [← hts]; ring,
          show t ^ 4 = s ^ 2 by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, hts]]
        simp only [one_pow, mul_one, one_mul]
        set D0 := A.a4 * u - A.a4 * s ^ 2
        set D1 := A.a4 * u - A.a4 * q * s ^ 2
        set D2 := A.a4 * u - A.a4 * q ^ 2 * s ^ 2
        rw [show A.a4 * u - s ^ 2 * A.a4 = D0 by dsimp [D0]; ring,
          show A.a4 * u - s ^ 2 * A.a4 * q = D1 by dsimp [D1]; ring,
          show A.a4 * u - s ^ 2 * A.a4 * q ^ 2 = D2 by dsimp [D2]; ring]
        have hM : 4 * D0 ^ 2 * D1 * D2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne (pow_ne_zero 2 hd0)) hd1) hd2
        apply mul_left_cancel₀ hM
        have hL1 : (4 * D0 ^ 2 * D1 * D2) *
            ((A.a4 * u * (t * A.a1 * q - t * s * A.a3 * (q ^ 2 + q - 1)) +
              s ^ 2 * A.a4 * (t * A.a1 * (q ^ 2 - q - 1) + t * s * A.a3 * q)) /
              (2 * D0 * D2) * ((t * A.a1 - t * s * A.a3) / (2 * D0))) =
            D1 * ((A.a4 * u * (t * A.a1 * q - t * s * A.a3 * (q ^ 2 + q - 1)) +
              s ^ 2 * A.a4 * (t * A.a1 * (q ^ 2 - q - 1) + t * s * A.a3 * q)) *
              (t * A.a1 - t * s * A.a3)) := by
          field_simp [hd0, hd2]; ring
        have hL2 : (4 * D0 ^ 2 * D1 * D2) * ((1 - q) *
            ((A.a4 * u) ^ 3 - (A.a4 * u) ^ 2 * (s * A.a2) +
              A.a4 * u * (t * A.a1 * (t * s * A.a3) - A.a4 * u * (s ^ 2 * A.a4)) -
              ((t * A.a1) ^ 2 * (s ^ 2 * A.a4) + A.a4 * u * (t * s * A.a3) ^ 2 -
                2 * (A.a4 * u) * (s * A.a2) * (s ^ 2 * A.a4)) +
              s ^ 2 * A.a4 * (t * A.a1 * (t * s * A.a3) - A.a4 * u * (s ^ 2 * A.a4)) -
              s * A.a2 * (s ^ 2 * A.a4) ^ 2 + (s ^ 2 * A.a4) ^ 3) / (4 * D0 ^ 2 * D1)) =
            D2 * ((1 - q) * ((A.a4 * u) ^ 3 - (A.a4 * u) ^ 2 * (s * A.a2) +
              A.a4 * u * (t * A.a1 * (t * s * A.a3) - A.a4 * u * (s ^ 2 * A.a4)) -
              ((t * A.a1) ^ 2 * (s ^ 2 * A.a4) + A.a4 * u * (t * s * A.a3) ^ 2 -
                2 * (A.a4 * u) * (s * A.a2) * (s ^ 2 * A.a4)) +
              s ^ 2 * A.a4 * (t * A.a1 * (t * s * A.a3) - A.a4 * u * (s ^ 2 * A.a4)) -
              s * A.a2 * (s ^ 2 * A.a4) ^ 2 + (s ^ 2 * A.a4) ^ 3)) := by
          field_simp [hd0, hd1]
        have hR1 : (4 * D0 ^ 2 * D1 * D2) *
            ((q - 1) * (A.a4 * u - A.a2 * s + A.a4 * s ^ 2) / (4 * D1)) =
            D0 ^ 2 * D2 * ((q - 1) * (A.a4 * u - A.a2 * s + A.a4 * s ^ 2)) := by
          field_simp [hd1]
        have hR2 : (4 * D0 ^ 2 * D1 * D2) *
            (q * s * (A.a1 - A.a3 * q * s) * (A.a1 - A.a3 * s) / (4 * D1 * D2)) =
            D0 ^ 2 * (q * s * (A.a1 - A.a3 * q * s) * (A.a1 - A.a3 * s)) := by
          field_simp [hd1, hd2]
        rw [mul_sub (4 * D0 ^ 2 * D1 * D2), mul_add (4 * D0 ^ 2 * D1 * D2), hL1, hL2, hR1, hR2]
        dsimp only [D0, D1, D2]
        linear_combination (A.a1 - s * A.a3) *
            (A.a4 * u * (A.a1 * q - s * A.a3 * (q ^ 2 + q - 1)) +
              s ^ 2 * A.a4 * (A.a1 * (q ^ 2 - q - 1) + s * A.a3 * q)) *
            (A.a4 * u - A.a4 * q * s ^ 2) * hts -
          (1 - q) * (A.a4 * u - A.a4 * q ^ 2 * s ^ 2) *
            (A.a4 * u * s * A.a1 * A.a3 - A.a1 ^ 2 * s ^ 2 * A.a4 -
              A.a4 * u * s ^ 2 * A.a3 ^ 2 + s ^ 3 * A.a4 * A.a1 * A.a3) * hts
      have h1 := hshift_id m0 v u rfl hv2
        (by rw [show A.a4 * u - A.a4 * u ^ 2 = A.a4 * u * (1 - u) by ring]
            exact mul_ne_zero ha4u hu1)
        (by rw [show A.a4 * u - A.a4 * q * u ^ 2 = A.a4 * u * (1 - q * u) by ring]
            exact mul_ne_zero ha4u huq1)
        (by rw [show A.a4 * u - A.a4 * q ^ 2 * u ^ 2 = A.a4 * u * (1 - q ^ 2 * u) by ring]
            exact mul_ne_zero ha4u huq2)
      have h2 := hshift_id (m0 + 1) (r * v) (q * u) (by rw [pow_succ, mul_comm])
        (by rw [mul_pow, hv2])
        (by rw [show A.a4 * u - A.a4 * (q * u) ^ 2 = A.a4 * u * (1 - q ^ 2 * u) by ring]
            exact mul_ne_zero ha4u huq2)
        (by rw [show A.a4 * u - A.a4 * q * (q * u) ^ 2 = A.a4 * u * (1 - q ^ 3 * u) by ring]
            exact mul_ne_zero ha4u huq3)
        (by rw [show A.a4 * u - A.a4 * q ^ 2 * (q * u) ^ 2 = A.a4 * u * (1 - q ^ 4 * u) by ring]
            exact mul_ne_zero ha4u huq4)
      have h3 : awRecB r A (m0 + 2) * awGamma r (m0 + 2) *
          awRecB r (A.shift r (m0 + 1 : ℕ)) 0 =
          (u * q * (A.a4 * u * (A.a1 * q - A.a3 * (q ^ 3 * u + q ^ 2 * u - 1)) +
            A.a4 * u * q * (A.a1 * (q ^ 3 * u - q - 1) + A.a3 * q ^ 2 * u)) /
            (2 * (A.a4 * u - A.a4 * (u * q) ^ 2) *
              (A.a4 * u - A.a4 * q ^ 2 * (u * q) ^ 2))) *
          ((q ^ 2 * u - 1) * (A.a1 - q * u * A.a3) /
            (2 * (q - 1) * (A.a4 * u - A.a4 * q ^ 2 * u ^ 2))) := by
        rw [show m0 + 2 = (m0 + 1) + 1 by omega, awRecB_succ, awRecB_zero,
          hsh_pow (m0 + 1) (r * v) (by rw [pow_succ, mul_comm]), hgk 2, hm0_eq]
        dsimp only
        have hrv2 : (r * v) ^ 2 = q * u := by rw [mul_pow, hv2]
        rw [show (r ^ 2) ^ (m0 + 1) = u * q by rw [pow_succ], show r ^ 2 = q from rfl,
          show (r * v) ^ 3 = r * v * (q * u) by rw [← hrv2]; ring,
          show (r * v) ^ 4 = q ^ 2 * u ^ 2 by
            rw [show (r * v) ^ 4 = ((r * v) ^ 2) ^ 2 by ring, hrv2]; ring]
        have hd2 : A.a4 * u - q ^ 2 * u ^ 2 * A.a4 ≠ 0 := by
          have := hden_all 2 (by omega); rw [hm0_eq] at this
          intro h; exact this (by linear_combination h)
        have hd4 : A.a4 * u - A.a4 * q ^ 2 * (u * q) ^ 2 ≠ 0 := by
          have := hden_all 4 (by omega); rw [hm0_eq] at this
          intro h; exact this (by linear_combination h)
        have hd2' : A.a4 * u - A.a4 * q ^ 2 * u ^ 2 ≠ 0 := by
          intro h; exact hd2 (by linear_combination h)
        have hd2'' : A.a4 * u - A.a4 * (u * q) ^ 2 ≠ 0 := by
          intro h; exact hd2 (by linear_combination h)
        field_simp [hr0, hv0, hq0, hq1', hd2, hd4, hd2', hd2'']
        rw [show r ^ 2 = q from rfl]; ring
      rw [h1, h2, h3,
        show awGamma r (m0 + 1) * awGamma r (m0 + 2) / awGamma r 2 =
            (q * u - 1) * (q ^ 2 * u - 1) / (u * (q - 1) ^ 2 * (q + 1)) by
          rw [hgk 1, hgk 2, hg2_eq]; field_simp [hr0, hv0, hq1', hqp1]; rw [hv2]; ring,
        show awGamma r (m0 + 2) * awGamma r (m0 + 3) / awGamma r 2 =
            (q ^ 2 * u - 1) * (q ^ 3 * u - 1) / (q * u * (q - 1) ^ 2 * (q + 1)) by
          rw [hgk 2, hgk 3, hg2_eq]; field_simp [hr0, hv0, hq0, hq1', hqp1]
          rw [show r ^ 2 = q from rfl, hv2]; ring,
        show (1 - awDelta r 2) / 2 = -(1 - q) ^ 2 / (4 * q) by
          rw [awDelta_def, inv_pow, show r ^ 2 = q from rfl]; field_simp [hr0]; ring] at hc_div
      have hd1 : A.a4 * u - A.a4 * q * u ^ 2 ≠ 0 := by
        have := hden_all 1 le_rfl; rw [hm0_eq, pow_one] at this; exact this
      have hd2 : A.a4 * u - A.a4 * q ^ 2 * u ^ 2 ≠ 0 := by
        have := hden_all 2 (by omega); rw [hm0_eq] at this; exact this
      have hd3 : A.a4 * u - A.a4 * q * (q * u) ^ 2 ≠ 0 := by
        have := hden_all 3 (by omega); rw [hm0_eq] at this
        intro h; exact this (by linear_combination h)
      have hd4 : A.a4 * u - A.a4 * q ^ 2 * (q * u) ^ 2 ≠ 0 := by
        have := hden_all 4 (by omega); rw [hm0_eq] at this
        intro h; exact this (by linear_combination h)
      have hd2' : A.a4 * u - A.a4 * (u * q) ^ 2 ≠ 0 := by
        intro h; exact hd2 (by linear_combination h)
      have hd4' : A.a4 * u - A.a4 * q ^ 2 * (u * q) ^ 2 ≠ 0 := by
        intro h; exact hd4 (by linear_combination h)
      have hzero : C_rec (m0 + 2) =
          (q * u - 1) * (q ^ 2 * u - 1) / (u * (q - 1) ^ 2 * (q + 1)) *
            (-(1 - q) ^ 2 / (4 * q) + ((q - 1) * (A.a4 * u - A.a2 * u + A.a4 * u ^ 2) /
              (4 * (A.a4 * u - A.a4 * q * u ^ 2)) + q * u * (A.a1 - A.a3 * q * u) *
              (A.a1 - A.a3 * u) / (4 * (A.a4 * u - A.a4 * q * u ^ 2) *
                (A.a4 * u - A.a4 * q ^ 2 * u ^ 2)))) -
          ((q ^ 2 * u - 1) * (q ^ 3 * u - 1) / (q * u * (q - 1) ^ 2 * (q + 1)) *
            ((q - 1) * (A.a4 * u - A.a2 * (q * u) + A.a4 * (q * u) ^ 2) /
              (4 * (A.a4 * u - A.a4 * q * (q * u) ^ 2)) + q * (q * u) *
              (A.a1 - A.a3 * q * (q * u)) * (A.a1 - A.a3 * (q * u)) /
              (4 * (A.a4 * u - A.a4 * q * (q * u) ^ 2) *
                (A.a4 * u - A.a4 * q ^ 2 * (q * u) ^ 2))) -
            (u * q * (A.a4 * u * (A.a1 * q - A.a3 * (q ^ 3 * u + q ^ 2 * u - 1)) +
              A.a4 * u * q * (A.a1 * (q ^ 3 * u - q - 1) + A.a3 * q ^ 2 * u)) /
              (2 * (A.a4 * u - A.a4 * (u * q) ^ 2) *
                (A.a4 * u - A.a4 * q ^ 2 * (u * q) ^ 2))) *
            ((q ^ 2 * u - 1) * (A.a1 - q * u * A.a3) /
              (2 * (q - 1) * (A.a4 * u - A.a4 * q ^ 2 * u ^ 2)))) := by
        linear_combination -hc_div
      rw [hzero]
      have huq1 : 1 - q * u ≠ 0 := by simpa using hne_uq 1 le_rfl
      have huq2 : 1 - q ^ 2 * u ≠ 0 := hne_uq 2 (by omega)
      have huq3 : 1 - q ^ 3 * u ≠ 0 := hne_uq 3 (by omega)
      have huq4 : 1 - q ^ 4 * u ≠ 0 := hne_uq 4 (by omega)
      rw [show A.a4 * u - A.a4 * q * u ^ 2 = A.a4 * u * (1 - q * u) by ring,
        show A.a4 * u - A.a4 * q ^ 2 * u ^ 2 = A.a4 * u * (1 - q ^ 2 * u) by ring,
        show A.a4 * u - A.a4 * q * (q * u) ^ 2 = A.a4 * u * (1 - q ^ 3 * u) by ring,
        show A.a4 * u - A.a4 * q ^ 2 * (q * u) ^ 2 = A.a4 * u * (1 - q ^ 4 * u) by ring,
        show A.a4 * u - A.a4 * (u * q) ^ 2 = A.a4 * u * (1 - q ^ 2 * u) by ring,
        show A.a4 * u - A.a4 * q ^ 2 * (u * q) ^ 2 = A.a4 * u * (1 - q ^ 4 * u) by ring]
      field_simp [hq0, hu0, ha4_ne, hq1', hqp1, huq1, huq2, huq3, huq4]; ring
    exact hC (m0 + 2) (by omega) hC0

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
  have hr2 := sq_ne_one_of_pow' hr_pow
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
    have hmon := monic_monicAWDerivSeq hr0 hr_pow hP (k - 1) n
    have hdeg := natDegree_monicAWDerivSeq hr0 hr_pow hP (k - 1) n
    have htop := coeff_awDiffOp_natDegree hr0 hr_pow A_k1 (monicAWDerivSeq r P (k - 1) n)
    have hlc : (monicAWDerivSeq r P (k - 1) n).coeff n = 1 := by
      simpa [hdeg] using hmon.coeff_natDegree
    rw [heq', coeff_C_mul, hdeg, hlc, mul_one, mul_one] at htop
    rw [htop] at heq'
    exact ⟨heq', by rw [← htop]; exact neg_ne_zero.mpr hlam⟩
  have hAk1_tail : ∀ t : ℕ, 1 < t → A_k1.a0 ≠ A_k1.a4 * (r ^ 2) ^ t := by
    intro t ht heq'
    have hne := (hQ_eig (t + 1) (by omega)).2
    apply hne
    simp only [AWQuintic.eigenval_def, Nat.add_sub_cancel, heq', sub_self, mul_zero]
  have hAk1_04 : A_k1.a0 ≠ 0 ∨ A_k1.a4 ≠ 0 := by
    by_contra h; push Not at h
    exact hAk1_tail 2 (by omega) (by rw [h.1, h.2, zero_mul])
  let A : AWQuintic K := A_k1.shift r (-((k - 1 : ℕ) : ℤ))
  have hA_sh : A.shift r ((k - 1 : ℕ) : ℤ) = A_k1 := by
    dsimp only [A]; rw [awShift_add hr0, neg_add_cancel, awShift_zero]
  have hA04 : A.a0 ≠ 0 ∨ A.a4 ≠ 0 := by
    simp only [A, AWQuintic.shift_def]
    rcases hAk1_04 with h0 | h4
    · exact Or.inl h0
    · exact Or.inr (mul_ne_zero (zpow_ne_zero _ hr0) h4)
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
      have hne1 := awGammaFact_ne_zero_of_pow hr0 hr_pow m
      have hne2 := awGammaFact_ne_zero_of_pow hr0 hr_pow n
      rw [div_mul_div_cancel₀ hne2, div_self hne1, map_one, one_mul]
    rw [lpOp_apply, awDeriv_sub_iter, h1, awDeriv_C_mul_iter, hQ, awDiffOp_C_mul',
      (hQ_eig n (by omega)).1]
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
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm
  have hlc := leadingCoeff_awDeriv_iterate hγ (hp (n + k)).2
    (by rw [(hp (n + k)).1]; omega : k ≤ (p (n + k)).natDegree)
  rw [(hp (n + k)).1, Nat.add_sub_cancel] at hlc
  rw [monicAWDerivSeq_def, awDeriv_C_mul_iter, ← mul_assoc, ← map_mul, hlc, mul_inv, inv_div]

/-- **Conjecture ** (Castillo–Mbouna, `main.tex:119–122`; Ismail Conjecture 24.7.11):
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

/-- **Conjecture ** (Castillo–Mbouna, `main.tex:114–117`; Ismail Conjecture 24.7.10):
The `k = 1` case of Conjecture : if `(p_n)` and `(D_q p_{n+1})` are orthogonal
polynomial sequences, then `(p_n)` is an Askey–Wilson family. -/
theorem conjecture_C1_castillo_mbouna {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p)
    (hp1 : IsOrthogonalFamily L₂ (fun n ↦ awDeriv r (p (n + 1)))) :
    IsAskeyWilsonFamily r p :=
  conjecture_C2_castillo_mbouna hr0 hr_pow (k := 1) le_rfl hp (by simpa using hp1)

/-- **Theorem ** (Castillo–Mbouna, `main.tex:146–148`): if `(p_n)` and `(D_q^k p_{n+k})`
(`k ≥ 1`) are orthogonal polynomial sequences, then `(D_q^{k-1} p_{n+k-1})` is an Askey–Wilson
polynomial family. -/
theorem theorem_L_castillo_mbouna {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[k] (p (n + k)))) :
    IsAskeyWilsonFamily r (fun n ↦ (awDeriv r)^[k - 1] (p (n + (k - 1)))) :=
  (conjecture_C2_castillo_mbouna hr0 hr_pow hk hp hpk).shift hr0 hr_pow (k - 1)

/-- Strengthened Theorem  (`main.tex:256`): under the hypotheses of Theorem ,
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
    (hp : IsOrthogonalFamily L p) :
    ∀ {n : ℕ} {q : K[X]}, (q = 0 ∨ q.natDegree < n) → L (q * p n) = 0 := by
  suffices h : ∀ (d : ℕ) {n : ℕ} {q : K[X]}, d ≤ n → (q = 0 ∨ q.natDegree < d) → L (q * p n) = 0
    from fun {n q} hq ↦ h n le_rfl hq
  intro d
  induction d with
  | zero =>
      intro n q _ hq
      rcases hq with rfl | hlt
      · simp
      · omega
  | succ d ih =>
      intro n q hdn hq
      rcases hq with rfl | hlt
      · simp
      · by_cases hlt' : q.natDegree < d
        · exact ih (by omega) (Or.inr hlt')
        · have hdeg : q.natDegree = d := by omega
          let c : K := q.leadingCoeff / (p d).leadingCoeff
          let q' : K[X] := q - C c * p d
          have hq'_lt : q' = 0 ∨ q'.natDegree < d := by
            by_cases h0 : q' = 0
            · exact Or.inl h0
            · refine Or.inr (lt_of_le_of_ne ?_ ?_)
              · exact (natDegree_sub_le _ _).trans (max_le hdeg.le
                  ((natDegree_C_mul_le _ _).trans (hp.natDegree_eq d).le))
              · intro heq
                have hlc := leadingCoeff_ne_zero.mpr h0
                rw [leadingCoeff, heq] at hlc
                apply hlc
                have hpd : (p d).coeff d = (p d).leadingCoeff := by
                  rw [leadingCoeff, hp.natDegree_eq d]
                have hqd : q.coeff d = q.leadingCoeff := by rw [leadingCoeff, hdeg]
                rw [coeff_sub, coeff_C_mul, hqd, hpd]
                dsimp only [c]
                rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (hp.ne_zero d)), sub_self]
          have hdecomp : q * p n = q' * p n + C c * (p d * p n) := by dsimp only [q']; ring
          rw [hdecomp, map_add, ih (by omega) hq'_lt, zero_add, ← smul_eq_C_mul, map_smul,
            hp.apply_mul_eq_zero (by omega : d ≠ n), smul_zero]

omit [CharZero K] in
private lemma linearFunctional_mul_self_eq_of_natDegree_eq {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) {n : ℕ} {q : K[X]} (hq_deg : q.natDegree = n) :
    L (q * p n) = (q.leadingCoeff / (p n).leadingCoeff) * L (p n ^ 2) := by
  let c : K := q.leadingCoeff / (p n).leadingCoeff
  let q' : K[X] := q - C c * p n
  have hq'_lt : q' = 0 ∨ q'.natDegree < n := by
    by_cases h0 : q' = 0
    · exact Or.inl h0
    · refine Or.inr (lt_of_le_of_ne ?_ ?_)
      · exact (natDegree_sub_le _ _).trans (max_le hq_deg.le
          ((natDegree_C_mul_le _ _).trans (hp.natDegree_eq n).le))
      · intro heq
        have hlc := leadingCoeff_ne_zero.mpr h0
        rw [leadingCoeff, heq] at hlc
        apply hlc
        have hpn : (p n).coeff n = (p n).leadingCoeff := by
          rw [leadingCoeff, hp.natDegree_eq n]
        have hqn : q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hq_deg]
        rw [coeff_sub, coeff_C_mul, hqn, hpn]
        dsimp only [c]
        rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (hp.ne_zero n)), sub_self]
  have hdecomp : q * p n = q' * p n + C c * (p n ^ 2) := by dsimp only [q']; ring
  rw [hdecomp, map_add, linearFunctional_mul_eq_zero_of_natDegree_lt hp hq'_lt, zero_add,
    ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- **Structure Relation (, forward direction; `main.tex:150–154`)**:
If `(p_n)` is orthogonal with respect to `L` and satisfies the structure relation
`π * D_q^k p_{n+k} = ∑_{j=0}^{2k} c_{n,j} * p_{n+j}` with `c_{n,0} ≠ 0` for every `n : ℕ`
(i.e. `\eqref{estructura}` with `m = k`), then `(D_q^k p_{n+k})_{n ≥ 0}` is orthogonal with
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
    exact leadingCoeff_ne_zero.mp (by
      rw [hlc]
      exact mul_ne_zero (div_ne_zero (awGammaFact_ne_zero_of_pow hr0 hr_pow (n + k))
        (awGammaFact_ne_zero_of_pow hr0 hr_pow n))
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
      Finset.mul_sum, map_sum,
      Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ by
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
    exact mul_ne_zero hc0 (mul_ne_zero
      (div_ne_zero (leadingCoeff_ne_zero.mpr (hq_ne n))
        (leadingCoeff_ne_zero.mpr (hp.ne_zero n))) (hp.apply_sq_ne_zero n))

/-- **Corollary (, `main.tex:150–154`)**: any orthogonal polynomial family
`(p_n)` satisfying `\eqref{estructura}` with `m = k ≥ 1` is an Askey–Wilson family, and so is
every shifted `D_q`-derivative family `(D_q^j p_{n+j})_{n ≥ 0}` (in particular `j = k - 1`). -/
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

end StructureRelation

end Papers.arxiv_2202_02637
