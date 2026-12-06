module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04932.QuadraticForm

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic

/-!
# Verified Source Discrepancy Counterexamples (Quadratic & Multilinear)

Genuine-carrier counterexamples under all standing/local assumptions of `arXiv:2209.04932`:
1. Subadditivity failure `rk_S P ≤ rk_S(P + d) + 1` at $p = 3$, $S = \{0, 1\}$, $P = X_0^2 + X_1^2$;
2. Remainder rank failure `rk_S(R + R₀) ≤ 1` vs `rk_{2,S}(R + R₀) ≤ 1` at $p = 3$, $S = \{0, 1\}$;
3. Missing `d < p` hypothesis in symmetric multilinear form representation ($p = d = 3$).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_04932

/-! ### Erratum 3: Subadditivity failure for `rk_S` at $|S| = 2$ (lines 430 and 641) -/

private lemma affine_eq_C_of_coeffs_zero {n : ℕ} {R : Type*} [CommRing R]
    {A : MvPolynomial (Fin n) R} (hA : A.totalDegree ≤ 1)
    (hcoeff : ∀ i : Fin n, A.coeff (Finsupp.single i 1) = 0) :
    A = MvPolynomial.C (A.coeff 0) := by
  have hq0 : quadPart A = 0 := by
    ext m; rw [quadPart_def, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by have := Finsupp.degree_apply m; omega)
    · rfl
  have hl0 : linPart A = 0 := by rw [linPart_eq_sum]; simp [hcoeff]
  have h := eq_quadPart_add_linPart_add_constPart (hA.trans (by decide))
  rw [hq0, hl0, zero_add, zero_add, constPart_eq_C] at h
  exact h

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  have hz : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  exact hz z

private lemma totalDegree_X_le_one {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)

private lemma zmod3_factor_eval_absurd {a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 3}
    (h00 : a₀ * b₀ = 0) (h10 : (a₀ + a₁) * (b₀ + b₁) = 1)
    (h01 : (a₀ + a₂) * (b₀ + b₂) = 1) (h11 : (a₀ + a₁ + a₂) * (b₀ + b₁ + b₂) = 2)
    (ha : ¬ (a₁ = 0 ∧ a₂ = 0)) (hb : ¬ (b₁ = 0 ∧ b₂ = 0)) : False := by
  have hcore : ∀ x₀ x₁ x₂ y₀ y₁ y₂ : ZMod 3, x₀ = 0 →
      (x₀ + x₁) * (y₀ + y₁) = 1 → (x₀ + x₂) * (y₀ + y₂) = 1 →
      (x₀ + x₁ + x₂) * (y₀ + y₁ + y₂) = 2 →
      ¬ (x₁ = 0 ∧ x₂ = 0) → ¬ (y₁ = 0 ∧ y₂ = 0) → False := by
    rintro x₀ x₁ x₂ y₀ y₁ y₂ rfl h1 h2 h3 _ hy
    simp only [zero_add] at h1 h2 h3
    rcases zmod3_cases x₁ with rfl | rfl | rfl
    · simp at h1
    · rcases zmod3_cases x₂ with rfl | rfl | rfl
      · simp at h2
      · have hy1 : y₀ + y₁ = 1 := by simpa using h1
        have hy2 : y₀ + y₂ = 1 := by simpa using h2
        have hy0 : (2 : ZMod 3) * (y₀ + y₁ + y₂) = 2 := by
          simpa [show (1 + 1 : ZMod 3) = 2 from rfl] using h3
        have hy0' : y₀ = 1 := by
          have hy3 : y₀ + y₁ + y₂ = 1 := by
            have := congrArg ((2 : ZMod 3) * ·) hy0
            rw [← mul_assoc, show (2 * 2 : ZMod 3) = 1 from rfl, one_mul] at this
            exact this
          linear_combination hy1 + hy2 - hy3
        have hby1 : y₁ = 0 := by linear_combination hy1 - hy0'
        have hby2 : y₂ = 0 := by linear_combination hy2 - hy0'
        exact hy ⟨hby1, hby2⟩
      · have : (1 + 2 : ZMod 3) = 0 := by decide
        rw [this, zero_mul] at h3; exact absurd h3 (by decide)
    · rcases zmod3_cases x₂ with rfl | rfl | rfl
      · simp at h2
      · have : (2 + 1 : ZMod 3) = 0 := by decide
        rw [this, zero_mul] at h3; exact absurd h3 (by decide)
      · have hy1 : y₀ + y₁ = 2 := by
          have := congrArg ((2 : ZMod 3) * ·) h1
          rw [← mul_assoc, show (2 * 2 : ZMod 3) = 1 from rfl, one_mul] at this
          exact this
        have hy2 : y₀ + y₂ = 2 := by
          have := congrArg ((2 : ZMod 3) * ·) h2
          rw [← mul_assoc, show (2 * 2 : ZMod 3) = 1 from rfl, one_mul] at this
          exact this
        have hy3 : y₀ + y₁ + y₂ = 2 := by
          simpa [show (2 + 2 : ZMod 3) = 1 from rfl] using h3
        have hy0' : y₀ = 2 := by linear_combination hy1 + hy2 - hy3
        have hby1 : y₁ = 0 := by linear_combination hy1 - hy0'
        have hby2 : y₂ = 0 := by linear_combination hy2 - hy0'
        exact hy ⟨hby1, hby2⟩
  rcases mul_eq_zero.mp h00 with rfl | rfl
  · exact hcore 0 a₁ a₂ b₀ b₁ b₂ rfl h10 h01 h11 ha hb
  · exact hcore 0 b₁ b₂ a₀ a₁ a₂ rfl (by rw [mul_comm]; exact h10)
      (by rw [mul_comm]; exact h01) (by rw [mul_comm]; exact h11) hb ha

private lemma sumSq_totalDegree :
    (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 2) (ZMod 3)).totalDegree = 2 := by
  let P : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hXsq : ∀ i : Fin 2, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 :=
    fun i ↦ by
      rw [MvPolynomial.X_pow_eq_monomial]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
  have hle : P.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (hXsq 0) (hXsq 1))
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  have hm0 : (∑ i ∈ m0.support, m0 i) = 2 := by
    change (m0.sum fun _ e ↦ e) = 2; simp [m0, Finsupp.sum_single_index]
  have hc : P.coeff m0 = 1 := by
    dsimp only [P]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ m0 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp [m0] at this
    simp [m0, hne]
  exact le_antisymm hle ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
    (by rw [hc]; exact one_ne_zero))).trans_eq' hm0)

private lemma polyRankOn_sumSq_two :
    let S : Finset (ZMod 3) := {0, 1}
    let P : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    polyRankOn S P = 2 := by
  intro S P
  have hPdeg : P.totalDegree = 2 := sumSq_totalDegree
  have hle2 : polyRankOn S P ≤ 2 := by
    refine (polyRankOn_le_of_agreesOn le_rfl (agreesOn_refl S P)).trans ?_
    rw [polyRank_def, hPdeg, polyRankDeg_le_iff hPdeg.le, hasPolyRankDegLe_iff_of_two_le le_rfl]
    refine ⟨![MvPolynomial.X 0, MvPolynomial.X 1], ![MvPolynomial.X 0, MvPolynomial.X 1],
      fun i ↦ by fin_cases i <;> dsimp <;> exact (totalDegree_X_le_one _).trans_lt (by decide),
      fun i ↦ by fin_cases i <;> dsimp <;> exact (totalDegree_X_le_one _).trans_lt (by decide),
      fun i ↦ by
        fin_cases i <;> dsimp <;>
          exact Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _), ?_⟩
    simp [Fin.sum_univ_two, P, sq]
  have hge2 : 2 ≤ polyRankOn S P := by
    by_contra hlt; have hle1 : polyRankOn S P ≤ 1 := by omega
    obtain ⟨Q, hQdegP, hPQ, hQrk⟩ := exists_polyRankOn S P
    have hQdeg2 : Q.totalDegree ≤ 2 := hQdegP.trans hPdeg.le
    have h00 : MvPolynomial.eval ![0, 0] Q = 0 := by
      rw [← agreesOn_iff.mp hPQ _ (fun i ↦ by fin_cases i <;> simp [S])]; simp [P]
    have h10 : MvPolynomial.eval ![1, 0] Q = 1 := by
      rw [← agreesOn_iff.mp hPQ _ (fun i ↦ by fin_cases i <;> simp [S])]; simp [P]
    have h01 : MvPolynomial.eval ![0, 1] Q = 1 := by
      rw [← agreesOn_iff.mp hPQ _ (fun i ↦ by fin_cases i <;> simp [S])]; simp [P]
    have h11 : MvPolynomial.eval ![1, 1] Q = 2 := by
      rw [← agreesOn_iff.mp hPQ _ (fun i ↦ by fin_cases i <;> simp [S])]
      dsimp only [P]
      simp only [map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow]
      decide
    rcases Nat.lt_trichotomy Q.totalDegree 1 with hdeg0 | hdeg1 | hdeg1_gt
    · have hQ0 : Q.totalDegree = 0 := by omega
      have hc : Q = MvPolynomial.C (Q.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ0
      rw [hc] at h00 h10
      simp only [MvPolynomial.eval_C] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)
    · have h1rk : polyRankDeg 1 Q ≤ 1 := by rw [← hdeg1, ← polyRank_def, hQrk]; omega
      rw [polyRankDeg_one_eq_card_support hdeg1.le] at h1rk
      have hc01 : Q.coeff (Finsupp.single 0 1) = 0 ∨ Q.coeff (Finsupp.single 1 1) = 0 := by
        by_contra hne; push Not at hne
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆
            Finset.univ.filter (fun i : Fin 2 ↦ Q.coeff (Finsupp.single i 1) ≠ 0) := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [hne.1, hne.2]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (by decide)] at this; omega
      rcases hc01 with hc0 | hc1
      · have e0 : MvPolynomial.eval ![0, 0] Q = Q.coeff 0 := by
          rw [eval_eq_affine_of_totalDegree_le_one hdeg1.le]; simp [hc0]
        have e1 : MvPolynomial.eval ![1, 0] Q = Q.coeff 0 := by
          rw [eval_eq_affine_of_totalDegree_le_one hdeg1.le]; simp [hc0]
        rw [e0] at h00; rw [e1, h00] at h10; exact absurd h10 (by decide)
      · have e0 : MvPolynomial.eval ![0, 0] Q = Q.coeff 0 := by
          rw [eval_eq_affine_of_totalDegree_le_one hdeg1.le]; simp [hc1]
        have e1 : MvPolynomial.eval ![0, 1] Q = Q.coeff 0 := by
          rw [eval_eq_affine_of_totalDegree_le_one hdeg1.le]; simp [hc1]
        rw [e0] at h00; rw [e1, h00] at h01; exact absurd h01 (by decide)
    · have hQ2 : Q.totalDegree = 2 := by omega
      have hr2 : polyRankDeg 2 Q ≤ 1 := by
        have h : polyRankDeg Q.totalDegree Q ≤ 1 := by rw [← polyRank_def, hQrk]; exact hle1
        rw [hQ2] at h; exact h
      rw [polyRankDeg_le_iff hQ2.le, hasPolyRankDegLe_iff_of_two_le le_rfl] at hr2
      rcases hr2 with ⟨A, B, hA, hB, _, hQeq⟩
      let a₀ := (A 0).coeff 0; let a₁ := (A 0).coeff (Finsupp.single 0 1)
      let a₂ := (A 0).coeff (Finsupp.single 1 1)
      let b₀ := (B 0).coeff 0; let b₁ := (B 0).coeff (Finsupp.single 0 1)
      let b₂ := (B 0).coeff (Finsupp.single 1 1)
      have hA1 : (A 0).totalDegree ≤ 1 := Nat.lt_succ_iff.mp (hA 0)
      have hB1 : (B 0).totalDegree ≤ 1 := Nat.lt_succ_iff.mp (hB 0)
      have hQmul : Q = A 0 * B 0 := by simpa using hQeq
      have ha_ne : ¬ (a₁ = 0 ∧ a₂ = 0) := fun ⟨h1, h2⟩ ↦ by
        have hAC : A 0 = MvPolynomial.C a₀ := affine_eq_C_of_coeffs_zero hA1 fun i ↦ by
          fin_cases i
          · exact h1
          · exact h2
        have hQd : Q.totalDegree ≤ 1 := by
          rw [hQmul, hAC]; exact (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact hB1)
        omega
      have hb_ne : ¬ (b₁ = 0 ∧ b₂ = 0) := fun ⟨h1, h2⟩ ↦ by
        have hBC : B 0 = MvPolynomial.C b₀ := affine_eq_C_of_coeffs_zero hB1 fun i ↦ by
          fin_cases i
          · exact h1
          · exact h2
        have hQd : Q.totalDegree ≤ 1 := by
          rw [hQmul, hBC]; exact (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, add_zero]; exact hA1)
        omega
      have hAe : ∀ x : Fin 2 → ZMod 3, MvPolynomial.eval x (A 0) = a₀ + a₁ * x 0 + a₂ * x 1 :=
        fun x ↦ by rw [eval_eq_affine_of_totalDegree_le_one hA1, Fin.sum_univ_two]; ring
      have hBe : ∀ x : Fin 2 → ZMod 3, MvPolynomial.eval x (B 0) = b₀ + b₁ * x 0 + b₂ * x 1 :=
        fun x ↦ by rw [eval_eq_affine_of_totalDegree_le_one hB1, Fin.sum_univ_two]; ring
      simp only [hQmul, map_mul, hAe, hBe, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, mul_one] at h00 h10 h01 h11
      exact absurd (zmod3_factor_eval_absurd h00 h10 h01 h11 ha_ne hb_ne) id
  exact le_antisymm hle2 hge2

/-- Counterexample to `main.tex` line 430 (`rk_S P ≤ rk_S(P + d) + 1`): at $p = 3$,
$S = \{0, 1\}$, $P = X_0^2 + X_1^2$, and $d = -(X_0^2 + X_1^2)$, we have $P + d = 0$ so
$\mathrm{rk}_S(P + d) = 0$ whereas $\mathrm{rk}_S P = 2$. -/
theorem errata_diag_subadditivity_rk_S_counterexample :
    let S : Finset (ZMod 3) := {0, 1}
    let P : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let d : MvPolynomial (Fin 2) (ZMod 3) := diagQuad (fun _ ↦ 2)
    S.Nonempty ∧ S.card = 2 ∧ P.totalDegree = 2 ∧ quadPart P = P ∧
      polyRankDeg 2 (quadPart P + d) = 0 ∧ quadEssentialRank (quadPart P) = 0 ∧
      polyRankOn S (P + d) = 0 ∧ polyRankOn S P = 2 ∧
      ¬ (polyRankOn S P ≤ polyRankOn S (P + d) + 1) := by
  intro S P d
  have hd_neg : d = -P := by
    simp only [d, diagQuad_def, Fin.sum_univ_two, P]
    have h2 : MvPolynomial.C (2 : ZMod 3) = (-1 : MvPolynomial (Fin 2) (ZMod 3)) := by
      rw [show (2 : ZMod 3) = -1 from rfl, map_neg, map_one]
    rw [h2]; ring
  have hPquad : quadPart P = P := by
    ext m; rw [quadPart_def, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · simp only [P, MvPolynomial.X_pow_eq_monomial, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_monomial]
      have h0 : Finsupp.single (0 : Fin 2) 2 ≠ m := fun h ↦
        hm (by rw [← h, Finsupp.degree_single])
      have h1 : Finsupp.single (1 : Fin 2) 2 ≠ m := fun h ↦
        hm (by rw [← h, Finsupp.degree_single])
      simp [h0, h1]
  have hPd0 : P + d = 0 := by rw [hd_neg, add_neg_cancel]
  have hq0 : polyRankDeg 2 (quadPart P + d) = 0 := by
    rw [hPquad, hPd0, polyRankDeg_zero_poly]
  have herk0 : quadEssentialRank (quadPart P) = 0 := by
    rw [quadEssentialRank_def]
    exact Nat.eq_zero_of_le_zero (hq0 ▸ Nat.sInf_le ⟨fun _ ↦ 2, rfl⟩)
  have hrkPd : polyRankOn S (P + d) = 0 := by
    rw [hPd0]
    exact Nat.eq_zero_of_le_zero ((polyRankOn_le_of_agreesOn le_rfl
      (agreesOn_refl S (0 : MvPolynomial (Fin 2) (ZMod 3)))).trans (by simp [polyRank_def]))
  have hrkP : polyRankOn S P = 2 := polyRankOn_sumSq_two
  exact ⟨by simp [S], by decide, sumSq_totalDegree, hPquad, hq0, herk0, hrkPd,
    hrkP, fun h ↦ by rw [hrkPd, hrkP] at h; omega⟩

/-- Counterexample to `main.tex` lines 641–642 (`rk_S(R + R₀) ≤ 1`): at $p = 3$,
$S = \{0, 1\}$, $R = X_0^2 + X_1^2$, and $R_0 = 0$, we have $\mathrm{rk}_{2, S}(R + R_0) \le 1$
whereas $\mathrm{rk}_S(R + R_0) = 2 > 1$. -/
theorem errata_remainder_rk_S_gt_one :
    let S : Finset (ZMod 3) := {0, 1}
    let R : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let R₀ : MvPolynomial (Fin 2) (ZMod 3) := 0
    polyRankDegOn 2 S (R + R₀) ≤ 1 ∧ polyRankOn S (R + R₀) = 2 ∧
      ¬ (polyRankOn S (R + R₀) ≤ 1) := by
  intro S R R₀
  let L : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 + MvPolynomial.X 1
  have hL1 : L.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans
    (max_le (totalDegree_X_le_one 0) (totalDegree_X_le_one 1))
  have hag : AgreesOn S (R + R₀) L := agreesOn_iff.mpr fun x hx ↦ by
    have hsq : ∀ i : Fin 2, x i ^ 2 = x i := fun i ↦ by
      rcases Finset.mem_insert.mp (hx i) with h | h
      · rw [h]; decide
      · rw [Finset.mem_singleton.mp h]; decide
    simp [R, R₀, L, hsq]
  have hrk2 : polyRankDegOn 2 S (R + R₀) ≤ 1 :=
    (polyRankDegOn_le_of_agreesOn (hL1.trans (by decide)) hag).trans
      (polyRankDeg_of_totalDegree_lt le_rfl (hL1.trans_lt (by decide)))
  have hrkS : polyRankOn S (R + R₀) = 2 := by rw [add_zero]; exact polyRankOn_sumSq_two
  exact ⟨hrk2, hrkS, fun _ ↦ by omega⟩

/-! ### Erratum 4: Missing `d < p` hypothesis in symmetric multilinear form lemma (L609, L639) -/

/-- Counterexample to Lemma `\label{unique symmetric multilinear form}` (`main.tex`, line 609) and
Proposition `\label{Main theorem for alphabets of size 2}` (`main.tex`, line 639) when $d < p$
is omitted: for $p = 3$, $d = 3$, $S = \{0, 1\}$, and $Q = X_0 X_1 X_2$, there is no symmetric
$3$-linear form $m : (\mathbb{F}_3^3)^3 \to \mathbb{F}_3$ satisfying $Q(y) = m(y, y, y)$ for all
$y \in \mathbb{F}_3^3$. -/
theorem errata_unique_symmetric_multilinear_missing_deg_lt_p :
    let S : Finset (ZMod 3) := {0, 1}
    let Q : MvPolynomial (Fin 3) (ZMod 3) :=
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    S.Nonempty ∧ S.card = 2 ∧ Q.totalDegree = 3 ∧
      ∀ m : MultilinearMap (RingHom.id (ZMod 3)) (fun _ : Fin 3 ↦ Fin 3 → ZMod 3) (ZMod 3),
        (∀ (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → (Fin 3 → ZMod 3)), m (y ∘ σ) = m y) →
        ¬ (∀ y : Fin 3 → ZMod 3, MvPolynomial.eval y Q = m (fun _ ↦ y)) := by
  intro S Q
  have hQdeg : Q.totalDegree = 3 := by
    have h01 : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) (ZMod 3)).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_X_le_one 0) (totalDegree_X_le_one 1))
    have hle : Q.totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h01 (totalDegree_X_le_one 2))
    let m3 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    have hm3 : (∑ i ∈ m3.support, m3 i) = 3 := by
      change (m3.sum fun _ e ↦ e) = 3
      simp [m3, Finsupp.sum_add_index', Finsupp.sum_single_index]
    have hQmon : Q = MvPolynomial.monomial m3 1 := by
      simp only [Q, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, m3]
    have hc : Q.coeff m3 = 1 := by rw [hQmon, MvPolynomial.coeff_monomial]; simp
    exact le_antisymm hle ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
      (by rw [hc]; exact one_ne_zero))).trans_eq' hm3)
  refine ⟨by simp [S], by decide, hQdeg, fun m hsym hrep ↦ ?_⟩
  have h0 : ∀ a₁ a₂ b c, m ![a₁ + a₂, b, c] = m ![a₁, b, c] + m ![a₂, b, c] := fun a₁ a₂ b c ↦ by
    have := m.map_update_add ![a₁, b, c] 0 a₁ a₂
    simpa [Function.update_self, show (Function.update ![a₁, b, c] 0 a₁) = ![a₁, b, c] by
      ext i; fin_cases i <;> rfl, show (Function.update ![a₁, b, c] 0 a₂) = ![a₂, b, c] by
      ext i; fin_cases i <;> rfl, show (Function.update ![a₁, b, c] 0 (a₁ + a₂)) = ![a₁ + a₂, b, c]
      by ext i; fin_cases i <;> rfl] using this
  have h1 : ∀ a b₁ b₂ c, m ![a, b₁ + b₂, c] = m ![a, b₁, c] + m ![a, b₂, c] := fun a b₁ b₂ c ↦ by
    have := m.map_update_add ![a, b₁, c] 1 b₁ b₂
    simpa [Function.update_self, show (Function.update ![a, b₁, c] 1 b₁) = ![a, b₁, c] by
      ext i; fin_cases i <;> rfl, show (Function.update ![a, b₁, c] 1 b₂) = ![a, b₂, c] by
      ext i; fin_cases i <;> rfl, show (Function.update ![a, b₁, c] 1 (b₁ + b₂)) = ![a, b₁ + b₂, c]
      by ext i; fin_cases i <;> rfl] using this
  have h2 : ∀ a b c₁ c₂, m ![a, b, c₁ + c₂] = m ![a, b, c₁] + m ![a, b, c₂] := fun a b c₁ c₂ ↦ by
    have := m.map_update_add ![a, b, c₁] 2 c₁ c₂
    simpa [Function.update_self, show (Function.update ![a, b, c₁] 2 c₁) = ![a, b, c₁] by
      ext i; fin_cases i <;> rfl, show (Function.update ![a, b, c₁] 2 c₂) = ![a, b, c₂] by
      ext i; fin_cases i <;> rfl, show (Function.update ![a, b, c₁] 2 (c₁ + c₂)) = ![a, b, c₁ + c₂]
      by ext i; fin_cases i <;> rfl] using this
  have hs01 : ∀ a b c, m ![b, a, c] = m ![a, b, c] := fun a b c ↦ by
    have := hsym (Equiv.swap 0 1) ![a, b, c]
    simpa [show ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] by
      ext i; fin_cases i <;> rfl] using this
  have hs12 : ∀ a b c, m ![a, c, b] = m ![a, b, c] := fun a b c ↦ by
    have := hsym (Equiv.swap 1 2) ![a, b, c]
    simpa [show ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] by
      ext i; fin_cases i <;> rfl] using this
  have hdiag : ∀ x : Fin 3 → ZMod 3, m (fun _ ↦ x) = m ![x, x, x] := fun x ↦ by
    congr 1; ext i; fin_cases i <;> rfl
  let e₀ : Fin 3 → ZMod 3 := Pi.single 0 1
  let e₁ : Fin 3 → ZMod 3 := Pi.single 1 1
  let e₂ : Fin 3 → ZMod 3 := Pi.single 2 1
  have hpol : m ![e₀ + e₁ + e₂, e₀ + e₁ + e₂, e₀ + e₁ + e₂] - m ![e₀ + e₁, e₀ + e₁, e₀ + e₁] -
      m ![e₀ + e₂, e₀ + e₂, e₀ + e₂] - m ![e₁ + e₂, e₁ + e₂, e₁ + e₂] +
      m ![e₀, e₀, e₀] + m ![e₁, e₁, e₁] + m ![e₂, e₂, e₂] = 6 * m ![e₀, e₁, e₂] := by
    simp only [h0, h1, h2]
    have hp1 : m ![e₁, e₀, e₀] = m ![e₀, e₀, e₁] := by rw [hs01, hs12]
    have hp2 : m ![e₀, e₁, e₀] = m ![e₀, e₀, e₁] := by rw [hs12]
    have hp3 : m ![e₂, e₀, e₀] = m ![e₀, e₀, e₂] := by rw [hs01, hs12]
    have hp4 : m ![e₀, e₂, e₀] = m ![e₀, e₀, e₂] := by rw [hs12]
    have hp5 : m ![e₂, e₁, e₁] = m ![e₁, e₁, e₂] := by rw [hs01, hs12]
    have hp6 : m ![e₁, e₂, e₁] = m ![e₁, e₁, e₂] := by rw [hs12]
    have hp7 : m ![e₁, e₁, e₀] = m ![e₀, e₁, e₁] := by rw [hs01, hs12, hs01]
    have hp8 : m ![e₁, e₀, e₁] = m ![e₀, e₁, e₁] := by rw [hs01]
    have hp9 : m ![e₂, e₂, e₀] = m ![e₀, e₂, e₂] := by rw [hs01, hs12, hs01]
    have hp10 : m ![e₂, e₀, e₂] = m ![e₀, e₂, e₂] := by rw [hs01]
    have hp11 : m ![e₂, e₂, e₁] = m ![e₁, e₂, e₂] := by rw [hs01, hs12, hs01]
    have hp12 : m ![e₂, e₁, e₂] = m ![e₁, e₂, e₂] := by rw [hs01]
    have hq1 : m ![e₀, e₂, e₁] = m ![e₀, e₁, e₂] := hs12 _ _ _
    have hq2 : m ![e₁, e₀, e₂] = m ![e₀, e₁, e₂] := hs01 _ _ _
    have hq3 : m ![e₁, e₂, e₀] = m ![e₀, e₁, e₂] := by rw [hs12, hs01]
    have hq4 : m ![e₂, e₀, e₁] = m ![e₀, e₁, e₂] := by rw [hs01, hs12]
    have hq5 : m ![e₂, e₁, e₀] = m ![e₀, e₁, e₂] := by rw [hs01, hs12, hs01]
    rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hq1, hq2, hq3, hq4, hq5]
    ring
  have hQpol : MvPolynomial.eval (e₀ + e₁ + e₂) Q - MvPolynomial.eval (e₀ + e₁) Q -
      MvPolynomial.eval (e₀ + e₂) Q - MvPolynomial.eval (e₁ + e₂) Q +
      MvPolynomial.eval e₀ Q + MvPolynomial.eval e₁ Q + MvPolynomial.eval e₂ Q = 1 := by
    simp [Q, e₀, e₁, e₂]
  simp_rw [hrep, hdiag] at hQpol
  rw [hpol, show (6 : ZMod 3) = 0 from rfl, zero_mul] at hQpol
  exact absurd hQpol (by decide)

end Papers.arxiv_2209_04932
