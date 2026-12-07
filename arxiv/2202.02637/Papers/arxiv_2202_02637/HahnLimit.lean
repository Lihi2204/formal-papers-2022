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

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Papers.arxiv_2202_02637.HahnCubic
public import Papers.arxiv_2202_02637.HahnElimination

import Papers.arxiv_2202_02637.EliminationIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Hahn and Classical Differential Limit Theorems (`arXiv:2202.02637v3`)

Completes the backward rigidity, no-resonance elimination, Conjectures 1.1–1.2, Theorem 1.2,
and all-shifts Theorem 1.2 for the Hahn difference operator `hahnDeriv q ω` (`q ≠ 0`,
`∀ m ≥ 1, qInt q m ≠ 0`) and its `(q, ω) = (1, 0)` specialization `Polynomial.derivative`,
together with the algebraic-closure Bochner classification of `IsClassicalDerivFamily` orthogonal
sequences into `monicHermite`, `monicLaguerre`, `genBesselPoly`, and `monicJacobi`.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section HahnClassicalFamilies

variable {K : Type*} [Field K]

/-- A polynomial sequence `(P_n)` is a *Hahn classical polynomial family* for `(q, ω)` if it is
degree-graded (`natDegree (P n) = n`, `P n ≠ 0`) and solves a fixed nondegenerate, nonresonant
second-order Hahn difference equation `hahnDiffOp q ω f g (P n) = C (λ_n) * P n` with
`deg f ≤ 2`, `deg g ≤ 1`, and `∀ m : ℕ, f.coeff 2 * qInt q m + g.coeff 1 ≠ 0`. -/
def IsHahnClassicalFamily (q ω : K) (P : ℕ → K[X]) : Prop :=
  ∃ (f g : K[X]), f.natDegree ≤ 2 ∧ g.natDegree ≤ 1 ∧ (f ≠ 0 ∨ g ≠ 0) ∧
    (∀ m : ℕ, f.coeff 2 * qInt q m + g.coeff 1 ≠ 0) ∧
    ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 ∧
      hahnDiffOp q ω f g (P n) = C (hahnEigenval q (f.coeff 2) (g.coeff 1) n) * P n

/-- Definitional expansion of `IsHahnClassicalFamily`. -/
theorem isHahnClassicalFamily_iff (q ω : K) (P : ℕ → K[X]) :
    IsHahnClassicalFamily q ω P ↔
      ∃ (f g : K[X]), f.natDegree ≤ 2 ∧ g.natDegree ≤ 1 ∧ (f ≠ 0 ∨ g ≠ 0) ∧
        (∀ m : ℕ, f.coeff 2 * qInt q m + g.coeff 1 ≠ 0) ∧
        ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 ∧
          hahnDiffOp q ω f g (P n) = C (hahnEigenval q (f.coeff 2) (g.coeff 1) n) * P n :=
  Iff.rfl

/-- A polynomial sequence `(P_n)` is a *Bochner classical derivative family* if it is degree-graded
and solves a nonresonant second-order ordinary differential equation
`f * P_n'' + g * P_n' = C (n * (f.coeff 2 * (n - 1) + g.coeff 1)) * P_n` with `deg f ≤ 2`,
`deg g ≤ 1`. -/
def IsClassicalDerivFamily (P : ℕ → K[X]) : Prop :=
  ∃ (f g : K[X]), f.natDegree ≤ 2 ∧ g.natDegree ≤ 1 ∧ (f ≠ 0 ∨ g ≠ 0) ∧
    (∀ m : ℕ, f.coeff 2 * (m : K) + g.coeff 1 ≠ 0) ∧
    ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 ∧
      f * (P n).derivative.derivative + g * (P n).derivative =
        C ((n : K) * (f.coeff 2 * ((n : K) - 1) + g.coeff 1)) * P n

/-- Definitional expansion of `IsClassicalDerivFamily`. -/
theorem isClassicalDerivFamily_iff (P : ℕ → K[X]) :
    IsClassicalDerivFamily P ↔
      ∃ (f g : K[X]), f.natDegree ≤ 2 ∧ g.natDegree ≤ 1 ∧ (f ≠ 0 ∨ g ≠ 0) ∧
        (∀ m : ℕ, f.coeff 2 * (m : K) + g.coeff 1 ≠ 0) ∧
        ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 ∧
          f * (P n).derivative.derivative + g * (P n).derivative =
            C ((n : K) * (f.coeff 2 * ((n : K) - 1) + g.coeff 1)) * P n :=
  Iff.rfl

private lemma qInt_two (q : K) : qInt q 2 = 1 + q := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, qInt_succ, qInt_one, pow_one]

private lemma hahnEigenval_one_eq (a2 b1 : K) (n : ℕ) :
    hahnEigenval (1 : K) a2 b1 n = (n : K) * (a2 * ((n : K) - 1) + b1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [hahnEigenval_def, one_pow, inv_one, one_mul, qInt_one_left, qInt_one_left, Nat.cast_pred hn]

private lemma hahnDeriv_one_zero_iterate (k : ℕ) (p : K[X]) :
    (hahnDeriv (1 : K) 0)^[k] p = derivative^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hahnDeriv_one_zero, ih]

theorem isHahnClassicalFamily_one_zero_iff (P : ℕ → K[X]) :
    IsHahnClassicalFamily (1 : K) 0 P ↔ IsClassicalDerivFamily P := by
  constructor <;> rintro ⟨f, g, hf, hg, hfg, hnonres, hall⟩ <;> refine ⟨f, g, hf, hg, hfg,
    fun m ↦ by simpa [qInt_one_left] using hnonres m, fun n ↦ ?_⟩
  · rcases hall n with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rwa [hahnDiffOp_one_zero, hahnEigenval_one_eq] at h3⟩
  · rcases hall n with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [hahnDiffOp_one_zero, hahnEigenval_one_eq]; exact h3⟩

private lemma hahnEigenval_shift_add {q : K} (hq0 : q ≠ 0) (a2 b1 : K) (s n : ℕ) :
    (q ^ s)⁻¹ * hahnEigenval q (q ^ (2 * s) * a2) (qInt q (2 * s) * a2 + b1) n +
        hahnEigenval q a2 b1 s = hahnEigenval q a2 b1 (n + s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [qInt_zero]
    · simp only [hahnEigenval_def]
      have h2s : qInt q (2 * s) = qInt q s + q ^ s * qInt q s := by
        rw [show 2 * s = s + s by omega, qInt_add q s s]
      have hns1 : qInt q (n + s) = qInt q n + q ^ n * qInt q s := qInt_add q n s
      have hns2 : qInt q (n + s - 1) = qInt q n + q ^ n * qInt q (s - 1) := by
        rw [show n + s - 1 = n + (s - 1) by omega]; exact qInt_add q n (s - 1)
      have h_xm : q * qInt q (n - 1) = qInt q n - 1 := (qInt_sub_one q hn).symm
      have h_ym : q * qInt q (s - 1) = qInt q s - 1 := (qInt_sub_one q hs).symm
      have h_qn : q ^ n = 1 + (q - 1) * qInt q n := by
        linear_combination -(mul_sub_one_qInt q n)
      have h_qs : q ^ s = 1 + (q - 1) * qInt q s := by
        linear_combination -(mul_sub_one_qInt q s)
      have ha : q ^ s ≠ 0 := pow_ne_zero s hq0
      have hb : q ^ n ≠ 0 := pow_ne_zero n hq0
      have hc : q ^ (n + s) ≠ 0 := pow_ne_zero (n + s) hq0
      rw [← sub_eq_zero]
      rw [pow_add] at hc ⊢
      field_simp [hq0, ha, hb, hc]
      have hq2s : q ^ (2 * s) = (q ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h2s, hns1, hns2, hq2s, h_qn, h_qs]
      apply mul_left_cancel₀ hq0
      rw [mul_zero]
      set x := qInt q n; set y := qInt q s
      linear_combination
        a2 * x * (1 + (q - 1) * y) ^ 2 * h_xm +
        a2 * (1 + (q - 1) * x) * (y - x - (1 + (q - 1) * x) * y) * h_ym

private lemma natDegree_hahnDeriv_iterate {q ω : K}
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) :
    ∀ (j : ℕ) {p : K[X]}, p ≠ 0 → j ≤ p.natDegree →
      ((hahnDeriv q ω)^[j] p).natDegree = p.natDegree - j ∧
        ((hahnDeriv q ω)^[j] p).leadingCoeff =
          (qFact q p.natDegree / qFact q (p.natDegree - j)) * p.leadingCoeff
  | 0, p, _, _ => by simp [div_self (qFact_ne_zero hq _)]
  | j + 1, p, hp0, hj => by
      have ih := natDegree_hahnDeriv_iterate (ω := ω) hq j hp0 (by omega)
      have hj_pos : 1 ≤ ((hahnDeriv q ω)^[j] p).natDegree := by omega
      have hne : (hahnDeriv q ω)^[j] p ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hj_pos; omega
      have hstep := natDegree_hahnDeriv (q := q) (ω := ω) hj_pos
        (by rw [ih.1]; exact hq _ (by omega))
      rw [Function.iterate_succ_apply']
      refine ⟨by rw [hstep.1, ih.1]; omega, ?_⟩
      rw [hstep.2, ih.1, ih.2, show p.natDegree - j = (p.natDegree - (j + 1)) + 1 by omega,
        qFact_succ]
      have hqf := qFact_ne_zero hq (p.natDegree - (j + 1))
      have hqi := hq (p.natDegree - (j + 1) + 1) (by omega)
      field_simp [hqf, hqi]

theorem IsHahnClassicalFamily.shift {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) {P : ℕ → K[X]}
    (hP : IsHahnClassicalFamily q ω P) (j : ℕ) :
    IsHahnClassicalFamily q ω (fun n ↦ (hahnDeriv q ω)^[j] (P (n + j))) := by
  rcases hP with ⟨f, g, hf, hg, _, hnonres, hall⟩
  obtain ⟨hf_j, hg_j, ha2_j, hb1_j⟩ := hahnStepFG_iterate_coeffs hq0 ω j hf hg
  set f' := ((hahnStepFG q ω)^[j] (f, g)).1
  set g' := ((hahnStepFG q ω)^[j] (f, g)).2
  have hnr' : ∀ m : ℕ, f'.coeff 2 * qInt q m + g'.coeff 1 ≠ 0 := fun m ↦ by
    rw [ha2_j, hb1_j]
    have hsum : q ^ (2 * j) * f.coeff 2 * qInt q m + (qInt q (2 * j) * f.coeff 2 + g.coeff 1) =
        f.coeff 2 * qInt q (2 * j + m) + g.coeff 1 := by
      rw [qInt_add]; ring
    rw [hsum]
    exact hnonres (2 * j + m)
  have hg'_ne : g' ≠ 0 := fun h0 ↦ by
    have h := hnr' 0
    rw [qInt_zero, mul_zero, zero_add, h0, coeff_zero] at h
    exact h rfl
  refine ⟨f', g', hf_j, hg_j, Or.inr hg'_ne, hnr', fun n ↦ ?_⟩
  rcases hall (n + j) with ⟨hdeg, hne, heig⟩
  have hdeg_j := natDegree_hahnDeriv_iterate (q := q) (ω := ω) hq j hne (by omega)
  have hne_j : (hahnDeriv q ω)^[j] (P (n + j)) ≠ 0 := by
    intro h0
    have hl := hdeg_j.2
    rw [h0, leadingCoeff_zero] at hl
    have hq_nz : qFact q (P (n + j)).natDegree / qFact q ((P (n + j)).natDegree - j) ≠ 0 :=
      div_ne_zero (qFact_ne_zero hq _) (qFact_ne_zero hq _)
    exact (mul_eq_zero.mp hl.symm).elim hq_nz (leadingCoeff_ne_zero.mpr hne)
  refine ⟨by rw [hdeg_j.1, hdeg, Nat.add_sub_cancel], hne_j, ?_⟩
  have hint := hahnDeriv_iterate_hahnDiffOp hq0 ω j hf hg (P (n + j))
  rw [heig, hahnDeriv_C_mul_iterate] at hint
  have hev := hahnEigenval_shift_add hq0 (f.coeff 2) (g.coeff 1) j n
  have hqjn : q ^ j ≠ 0 := pow_ne_zero j hq0
  have h1 : C ((q ^ j)⁻¹) * (hahnDiffOp q ω f' g' ((hahnDeriv q ω)^[j] (P (n + j))) -
      C (hahnEigenval q (f'.coeff 2) (g'.coeff 1) n) * (hahnDeriv q ω)^[j] (P (n + j))) = 0 := by
    rw [mul_sub, ← mul_assoc, ← map_mul, ha2_j, hb1_j]
    have hc : C ((q ^ j)⁻¹ * hahnEigenval q (q ^ (2 * j) * f.coeff 2)
        (qInt q (2 * j) * f.coeff 2 + g.coeff 1) n) +
        C (hahnEigenval q (f.coeff 2) (g.coeff 1) j) =
        C (hahnEigenval q (f.coeff 2) (g.coeff 1) (n + j)) := by
      rw [← map_add, hev]
    change C (q ^ j)⁻¹ * hahnDiffOp q ω f' g' ((hahnDeriv q ω)^[j] (P (n + j))) - _ = 0
    linear_combination -hint - ((hahnDeriv q ω)^[j] (P (n + j))) * hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (C_ne_zero.mpr (inv_ne_zero hqjn)))

theorem IsClassicalDerivFamily.shift [CharZero K] {P : ℕ → K[X]}
    (hP : IsClassicalDerivFamily P) (j : ℕ) :
    IsClassicalDerivFamily (fun n ↦ derivative^[j] (P (n + j))) := by
  rw [← isHahnClassicalFamily_one_zero_iff] at hP ⊢
  have h := hP.shift (q := (1 : K)) one_ne_zero (fun m hm ↦ by
    rw [qInt_one_left]; exact Nat.cast_ne_zero.mpr (by omega)) 0 j
  simpa only [hahnDeriv_one_zero_iterate] using h

end HahnClassicalFamilies

section HahnBackwardRigidity

variable {K : Type*} [Field K]

private lemma hahnEigenval_ne_of_tail {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) {a2 b1 : K} {M : ℕ}
    (hM : ∀ t : ℕ, M < t → a2 * qInt q t + b1 ≠ 0)
    {j k : ℕ} (hjk : j ≠ k) (hsum : M + 1 < j + k) :
    hahnEigenval q a2 b1 j ≠ hahnEigenval q a2 b1 k := by
  have key : ∀ {a b : ℕ}, a < b → M + 1 < a + b →
      hahnEigenval q a2 b1 a ≠ hahnEigenval q a2 b1 b := fun {a b} hlt hs heq ↦ by
    have hsub := hahnEigenval_sub q a2 b1 (j := a) (k := b) hlt.le
    rw [heq, sub_self] at hsub
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero b hq0)) (hq (b - a) (by omega)))
      (hM (a + b - 1) (by omega)) hsub.symm
  rcases Nat.lt_trichotomy j k with hlt | rfl | hgt
  · exact key hlt hsum
  · exact absurd rfl hjk
  · exact (key hgt (by omega)).symm

private noncomputable def hahnLpOp (q ω : K) (f g : K[X]) (k : ℕ) : K[X] →ₗ[K] K[X] :=
  hahnDiffOp q ω f g - LinearMap.mulLeft K (C (hahnEigenval q (f.coeff 2) (g.coeff 1) k))

private lemma hahnLpOp_apply (q ω : K) (f g : K[X]) (k : ℕ) (p : K[X]) :
    hahnLpOp q ω f g k p =
      hahnDiffOp q ω f g p - C (hahnEigenval q (f.coeff 2) (g.coeff 1) k) * p := rfl

private lemma hahnLpOp_C_mul (q ω : K) (f g : K[X]) (k : ℕ) (s : K) (p : K[X]) :
    hahnLpOp q ω f g k (C s * p) = C s * hahnLpOp q ω f g k p := by
  simp only [hahnLpOp_apply, hahnDiffOp_C_mul]; ring

private lemma hahnLpOp_comm (q ω : K) (f g : K[X]) (j k : ℕ) (p : K[X]) :
    hahnLpOp q ω f g j (hahnLpOp q ω f g k p) =
      hahnLpOp q ω f g k (hahnLpOp q ω f g j p) := by
  simp only [hahnLpOp_apply, map_sub, hahnDiffOp_C_mul]; ring

private lemma hahnLpOp_natDegree_le {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) (k : ℕ) (p : K[X]) :
    (hahnLpOp q ω f g k p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans
    (max_le (natDegree_hahnDiffOp_le hq0 ω hf hg p) (natDegree_C_mul_le _ _))

private lemma hahnLpOp_inj {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {k b : ℕ} {p : K[X]} (hp : p.natDegree ≤ b)
    (hdist : ∀ j ≤ b, hahnEigenval q (f.coeff 2) (g.coeff 1) j ≠
      hahnEigenval q (f.coeff 2) (g.coeff 1) k)
    (hp0 : hahnLpOp q ω f g k p = 0) : p = 0 := by
  by_contra hp_ne
  have htop := coeff_hahnDiffOp_eq hq0 ω hf hg (n := p.natDegree) le_rfl
  have hpeq : hahnDiffOp q ω f g p =
      C (hahnEigenval q (f.coeff 2) (g.coeff 1) k) * p := sub_eq_zero.mp hp0
  rw [hpeq, coeff_C_mul] at htop
  exact hdist p.natDegree hp (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp_ne) htop.symm)

variable [CharZero K]

omit [CharZero K] in
private lemma hahnLpOp_surj_deg_lt {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {m d : ℕ}
    (hdist : ∀ j < d, hahnEigenval q (f.coeff 2) (g.coeff 1) j ≠
      hahnEigenval q (f.coeff 2) (g.coeff 1) m) :
    ∀ {u : K[X]}, (u = 0 ∨ u.natDegree < d) →
      ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < d) ∧ hahnLpOp q ω f g m δ = u := by
  suffices h : ∀ (b : ℕ), b ≤ d → ∀ {u : K[X]}, (u = 0 ∨ u.natDegree < b) →
      ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < b) ∧ hahnLpOp q ω f g m δ = u from
    fun {_} hu ↦ h d le_rfl hu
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
          have hne : hahnEigenval q (f.coeff 2) (g.coeff 1) b -
              hahnEigenval q (f.coeff 2) (g.coeff 1) m ≠ 0 :=
            sub_ne_zero.mpr (hdist b (by omega))
          let s : K := u.coeff b /
            (hahnEigenval q (f.coeff 2) (g.coeff 1) b - hahnEigenval q (f.coeff 2) (g.coeff 1) m)
          let u' : K[X] := u - hahnLpOp q ω f g m (C s * X ^ b)
          have hu'_deg : u' = 0 ∨ u'.natDegree < b := by
            by_cases hu'0 : u' = 0
            · exact Or.inl hu'0
            · refine Or.inr (lt_of_le_of_ne ?_ ?_)
              · exact (natDegree_sub_le _ _).trans (max_le hdeg.le
                  ((hahnLpOp_natDegree_le hq0 ω hf hg m _).trans
                    ((natDegree_C_mul_le _ _).trans (by simp))))
              · intro heq
                have hlc := leadingCoeff_ne_zero.mpr hu'0
                rw [leadingCoeff, heq] at hlc
                apply hlc
                have htop := coeff_hahnDiffOp_eq hq0 ω hf hg (p := (X ^ b : K[X])) (n := b)
                  (natDegree_X_pow b).le
                simp only [coeff_X_pow_self, mul_one] at htop
                have hu'_rw : u' = u - C s * hahnLpOp q ω f g m (X ^ b) := by
                  dsimp only [u']; rw [hahnLpOp_C_mul]
                rw [hu'_rw, hahnLpOp_apply, coeff_sub, coeff_C_mul, coeff_sub, coeff_C_mul,
                  htop, coeff_X_pow_self, mul_one]
                dsimp only [s]
                rw [div_mul_cancel₀ _ hne, sub_self]
          obtain ⟨δ', hδ', hδ'_eq⟩ := ih (by omega) hu'_deg
          refine ⟨C s * X ^ b + δ', ?_, ?_⟩
          · refine Or.inr (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_))
            · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (by simp))
                (Nat.lt_succ_self b)
            · rcases hδ' with rfl | h'
              · simp
              · omega
          · rw [map_add, hδ'_eq]; dsimp only [u']; ring

private lemma hahnDiffOp_tail_of_hahnDeriv_iter {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {M N d : ℕ} (hM : ∀ t : ℕ, M < t → f.coeff 2 * qInt q t + g.coeff 1 ≠ 0)
    (hiter : ∀ m, N ≤ m → (hahnDeriv q ω)^[d] (hahnLpOp q ω f g m (P m)) = 0) :
    ∃ N₀ : ℕ, ∀ m, N₀ ≤ m →
      hahnDiffOp q ω f g (P m) = C (hahnEigenval q (f.coeff 2) (g.coeff 1) m) * P m := by
  classical
  let a2 := f.coeff 2; let b1 := g.coeff 1
  let lam := hahnEigenval q a2 b1
  let N₁ : ℕ := max N (max (M + 4) (d + 4))
  have hex_δ : ∀ m, N₁ ≤ m → ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < d) ∧
      hahnLpOp q ω f g m δ = hahnLpOp q ω f g m (P m) := fun m hm ↦ by
    have hlt := hahnDeriv_iterate_eq_zero_imp_deg_lt hq ω d (hiter m (by omega))
    exact hahnLpOp_surj_deg_lt hq0 ω hf hg
      (fun j hj ↦ hahnEigenval_ne_of_tail hq0 hq hM (by omega) (by omega)) hlt
  let δ : ℕ → K[X] := fun m ↦ if h : N₁ ≤ m then (hex_δ m h).choose else 0
  have hδ_deg : ∀ m, N₁ ≤ m → δ m = 0 ∨ (δ m).natDegree < d := fun m hm ↦ by
    have hs := (hex_δ m hm).choose_spec.1; simpa only [δ, hm, ↓reduceDIte] using hs
  have hδ_eq : ∀ m, N₁ ≤ m → hahnLpOp q ω f g m (δ m) = hahnLpOp q ω f g m (P m) :=
    fun m hm ↦ by
      have hs := (hex_δ m hm).choose_spec.2; simpa only [δ, hm, ↓reduceDIte] using hs
  let H : ℕ → K[X] := fun m ↦ P m - δ m
  have hH_eig : ∀ m, N₁ ≤ m → hahnDiffOp q ω f g (H m) = C (lam m) * H m := fun m hm ↦ by
    apply sub_eq_zero.mp
    change hahnLpOp q ω f g m (P m - δ m) = 0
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
    have hcub := hahnDiffOp_cubic_eigenpoly hq0 ω hf hg (by omega : 1 ≤ m) (hH_eig m hm0)
    dsimp only at hcub
    let a1 := f.coeff 1; let b0 := g.coeff 0
    let c1 := (1 - q⁻¹) * ω
    let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let lam1 := b1 / q
    let c6 := (lam1 - κ) * (b0 - b1 * ω / q)
    let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    have hne1 : lam m - lam (m - 1) ≠ 0 :=
      sub_ne_zero.mpr (hahnEigenval_ne_of_tail hq0 hq hM (by omega) (by omega))
    have hne2 : lam m - lam (m + 1) ≠ 0 :=
      sub_ne_zero.mpr (hahnEigenval_ne_of_tail hq0 hq hM (by omega) (by omega))
    let b : K := (c1 * (lam m) ^ 2 + c4 * lam m + c6) /
      ((lam m - lam (m - 1)) * (lam m - lam (m + 1)))
    let p : K[X] := X * H m - H (m + 1) - C b * H m
    have hLp_H : ∀ k j, N₁ ≤ j → hahnLpOp q ω f g k (H j) = C (lam j - lam k) * H j :=
      fun k j hj ↦ by rw [hahnLpOp_apply, hH_eig j hj, map_sub]; ring
    have hLpp : hahnLpOp q ω f g (m + 1) (hahnLpOp q ω f g (m - 1) p) = 0 := by
      simp only [p, map_sub, hahnLpOp_C_mul, hahnLpOp_comm q ω f g (m + 1) (m - 1) (H (m + 1))]
      have h1 : hahnLpOp q ω f g (m + 1) (H (m + 1)) = 0 := sub_eq_zero.mpr (hH_eig (m + 1) hmp)
      rw [h1, map_zero, sub_zero, hLp_H (m - 1) m hm0, hahnLpOp_C_mul, hLp_H (m + 1) m hm0]
      change hahnLpOp q ω f g (m + 1) (hahnLpOp q ω f g (m - 1) (X * H m)) - _ = 0
      rw [show hahnLpOp q ω f g (m + 1) (hahnLpOp q ω f g (m - 1) (X * H m)) =
          C (c1 * (lam m) ^ 2 + c4 * lam m + c6) * H m from hcub]
      rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
      have hbc : b * (lam m - lam (m - 1)) * (lam m - lam (m + 1)) =
          c1 * (lam m) ^ 2 + c4 * lam m + c6 := by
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
    have hLm1 : hahnLpOp q ω f g (m - 1) p = 0 :=
      hahnLpOp_inj hq0 ω hf hg ((hahnLpOp_natDegree_le hq0 ω hf hg _ _).trans hp_deg)
        (fun j hj ↦ hahnEigenval_ne_of_tail hq0 hq hM (by omega) (by omega)) hLpp
    have hp_deg' : p.natDegree ≤ m - 1 := by
      by_contra hgt; push Not at hgt
      have hpd : p.natDegree = m := le_antisymm hp_deg (by omega)
      have htop := coeff_hahnDiffOp_eq hq0 ω hf hg (p := p) (n := m) hpd.le
      have hpeq : hahnDiffOp q ω f g p = C (lam (m - 1)) * p := sub_eq_zero.mp hLm1
      rw [hpeq, coeff_C_mul] at htop
      have hlc : p.coeff m ≠ 0 := by
        have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hpd; omega
        have h := leadingCoeff_ne_zero.mpr hp_ne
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
      exact hahnLpOp_inj hq0 ω hf hg hd_lt
        (fun j hj ↦ hahnEigenval_ne_of_tail hq0 hq hM (j := j) (k := m - 1)
          (by omega) (by omega)) (by
          rw [map_sub, hahnLpOp_C_mul, hLm1, hahnLpOp_apply, sub_eq_zero.mpr (hH_eig (m - 1) hmm),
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
      rw [coeff_C_mul, hPmm, mul_one, coeff_eq_zero_of_natDegree_lt (by omega : _ < m - 1)] at hc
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

lemma hahnDiffOp_downward_step {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hPn : hahnDiffOp q ω f g (P n) = C (hahnEigenval q (f.coeff 2) (g.coeff 1) n) * P n)
    (hPnp1 : hahnDiffOp q ω f g (P (n + 1)) =
      C (hahnEigenval q (f.coeff 2) (g.coeff 1) (n + 1)) * P (n + 1))
    (hdist : ∀ j ≤ n - 1, hahnEigenval q (f.coeff 2) (g.coeff 1) j ≠
      hahnEigenval q (f.coeff 2) (g.coeff 1) (n + 1)) :
    hahnDiffOp q ω f g (P (n - 1)) =
      C (hahnEigenval q (f.coeff 2) (g.coeff 1) (n - 1)) * P (n - 1) := by
  have hcub := hahnDiffOp_cubic_eigenpoly hq0 ω hf hg hn hPn
  dsimp only at hcub
  let a2 := f.coeff 2; let a1 := f.coeff 1; let b1 := g.coeff 1; let b0 := g.coeff 0
  let c1 := (1 - q⁻¹) * ω
  let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
  let lam1 := b1 / q
  let c6 := (lam1 - κ) * (b0 - b1 * ω / q)
  let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
    (q - 2) / q * ω * b1
  let lam := hahnEigenval q a2 b1
  have hLp_n : ∀ k, hahnLpOp q ω f g k (P n) = C (lam n - lam k) * P n := fun k ↦ by
    rw [hahnLpOp_apply, hPn, map_sub]; ring
  have h1 : hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) (P (n + 1))) = 0 := by
    rw [hahnLpOp_comm, show hahnLpOp q ω f g (n + 1) (P (n + 1)) = 0 from sub_eq_zero.mpr hPnp1,
      map_zero]
  have hrec_lp := congrArg (fun u ↦ hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) u))
    (hrec1 n hn)
  simp only [map_add, hahnLpOp_C_mul, h1, zero_add, hLp_n] at hrec_lp
  have heq : C (C_rec n) * hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) (P (n - 1))) =
      C ((c1 * (lam n) ^ 2 + c4 * lam n + c6) -
        B n * (lam n - lam (n - 1)) * (lam n - lam (n + 1))) * P n := by
    change hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) (X * P n)) = _ at hrec_lp
    rw [show hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) (X * P n)) =
        C (c1 * (lam n) ^ 2 + c4 * lam n + c6) * P n from hcub] at hrec_lp
    simp only [map_sub, map_mul] at hrec_lp ⊢
    linear_combination -hrec_lp
  have hdeg_lhs : (C (C_rec n) *
      hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) (P (n - 1)))).natDegree ≤ n - 1 :=
    (natDegree_C_mul_le _ _).trans ((hahnLpOp_natDegree_le hq0 ω hf hg _ _).trans
      ((hahnLpOp_natDegree_le hq0 ω hf hg _ _).trans (hP (n - 1)).2.le))
  have hB_eq : B n * (lam n - lam (n - 1)) * (lam n - lam (n + 1)) =
      c1 * (lam n) ^ 2 + c4 * lam n + c6 := by
    apply eq_of_sub_eq_zero; symm
    have hc := congrArg (·.coeff n) heq
    have hPn_c : (P n).coeff n = 1 := by simpa [(hP n).2] using (hP n).1.coeff_natDegree
    rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < n), coeff_C_mul, hPn_c, mul_one] at hc
    linear_combination -hc
  rw [hB_eq, sub_self, map_zero, zero_mul] at heq
  have hL2 : hahnLpOp q ω f g (n + 1) (hahnLpOp q ω f g (n - 1) (P (n - 1))) = 0 :=
    (mul_eq_zero.mp heq).resolve_left (C_ne_zero.mpr (hC n hn))
  exact sub_eq_zero.mp (hahnLpOp_inj hq0 ω hf hg
    ((hahnLpOp_natDegree_le hq0 ω hf hg _ _).trans (hP (n - 1)).2.le) hdist hL2)

omit [CharZero K] in
private lemma hahnStepFG_iterate_exact (q ω : K) :
    ∀ (s : ℕ) {f g : K[X]}, f.natDegree ≤ 2 → g.natDegree ≤ 1 →
      ((hahnStepFG q ω)^[s] (f, g)).1 =
        C (q ^ (2 * s) * f.coeff 2) * X ^ 2 +
          C (q ^ s * (2 * qInt q s * ω * f.coeff 2 + f.coeff 1)) * X +
          C ((qInt q s * ω) ^ 2 * f.coeff 2 + qInt q s * ω * f.coeff 1 + f.coeff 0) ∧
      ((hahnStepFG q ω)^[s] (f, g)).2 =
        C (qInt q (2 * s) * f.coeff 2 + g.coeff 1) * X +
          C ((qInt q s) ^ 2 * ω * f.coeff 2 + qInt q s * f.coeff 1 + g.coeff 0)
  | 0, f, g, hf, hg => by
      simp only [Function.iterate_zero_apply, mul_zero, pow_zero, one_mul, qInt_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, zero_add]
      constructor
      · have hs := as_sum_range_C_mul_X_pow' f (by omega : f.natDegree < 3)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
        simp only [pow_zero, pow_one, mul_one] at hs
        linear_combination hs
      · have hs := as_sum_range_C_mul_X_pow' g (by omega : g.natDegree < 2)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
        simp only [pow_zero, pow_one, mul_one] at hs
        linear_combination hs
  | s + 1, f, g, hf, hg => by
      have ih := hahnStepFG_iterate_exact q ω s hf hg
      rw [Function.iterate_succ_apply']
      set fs := ((hahnStepFG q ω)^[s] (f, g)).1
      set gs := ((hahnStepFG q ω)^[s] (f, g)).2
      rw [hahnStepFG_def]
      dsimp only
      have hsh : hahnShift q ω fs =
          C (q ^ (2 * (s + 1)) * f.coeff 2) * X ^ 2 +
            C (q ^ (s + 1) * (2 * qInt q (s + 1) * ω * f.coeff 2 + f.coeff 1)) * X +
            C ((qInt q (s + 1) * ω) ^ 2 * f.coeff 2 +
              qInt q (s + 1) * ω * f.coeff 1 + f.coeff 0) := by
        rw [ih.1, hahnShift_add, hahnShift_add, hahnShift_mul, hahnShift_mul, hahnShift_C,
          hahnShift_C, hahnShift_C, sq X, hahnShift_mul, hahnShift_X, qInt_succ, pow_succ,
          show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      have hd : hahnDeriv q ω fs + gs =
          C (qInt q (2 * (s + 1)) * f.coeff 2 + g.coeff 1) * X +
            C ((qInt q (s + 1)) ^ 2 * ω * f.coeff 2 + qInt q (s + 1) * f.coeff 1 + g.coeff 0) := by
        have hDX2 : hahnDeriv q ω (X ^ 2) = C (1 + q) * X + C ω := by
          rw [hahnDeriv_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one, map_add, map_one]
          ring
        rw [ih.1, ih.2, map_add, map_add, hahnDeriv_C_mul, hahnDeriv_C_mul, hahnDeriv_C,
          hahnDeriv_X, mul_one, add_zero, hDX2]
        rw [show 2 * (s + 1) = (2 * s) + 1 + 1 by omega, qInt_succ, qInt_succ, qInt_succ,
          show q ^ (2 * s) = (q ^ s) ^ 2 by rw [← pow_mul, mul_comm 2 s]]
        simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
        ring
      exact ⟨hsh, hd⟩

omit [CharZero K] in
private lemma hahnEigenpoly_two_coeffs {q : K} (hq0 : q ≠ 0) (hq2 : qInt q 2 ≠ 0) (ω : K)
    {F G : K[X]} (hF : F.natDegree ≤ 2) (hG : G.natDegree ≤ 1)
    (h1 : F.coeff 2 + G.coeff 1 ≠ 0) (h2 : F.coeff 2 * (1 + q) + G.coeff 1 ≠ 0)
    {Q : K[X]} (hQm : Q.Monic) (hQd : Q.natDegree = 2)
    (hQe : hahnDiffOp q ω F G Q = C (hahnEigenval q (F.coeff 2) (G.coeff 1) 2) * Q) :
    let a2 := F.coeff 2; let a1 := F.coeff 1; let a0 := F.coeff 0
    let b1 := G.coeff 1; let b0 := G.coeff 0
    let lam2 := hahnEigenval q a2 b1 2
    let c1 := (a1 * (1 + q) + b1 * ω + b0 * (1 + q) - lam2 * (2 * q * ω)) / (lam2 * q - b1)
    let c0 := (a0 * (1 + q) + b0 * (ω + c1) - lam2 * (ω ^ 2 + c1 * ω)) / lam2
    Q = X ^ 2 + C c1 * X + C c0 := by
  intro a2 a1 a0 b1 b0 lam2 c1 c0
  have hquad : ∀ p : K[X], p.natDegree ≤ 2 →
      p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := fun p hp ↦ by
    have hs := as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [pow_zero, pow_one, mul_one] at hs; linear_combination hs
  have hQ_eq : Q = X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 0) := by
    have h := hquad Q (by omega); rwa [show Q.coeff 2 = 1 by simpa [hQd] using hQm.coeff_natDegree,
      map_one, one_mul] at h
  have hF_eq : F = C a2 * X ^ 2 + C a1 * X + C a0 := hquad F hF
  have hG_eq : G = C b1 * X + C b0 := by
    have hs := as_sum_range_C_mul_X_pow' G (by omega : G.natDegree < 2)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [pow_zero, pow_one, mul_one] at hs; linear_combination hs
  have hsh := congrArg (hahnShift q ω) hQe
  rw [hahnShift_hahnDiffOp hq0, hahnShift_mul, hahnShift_C] at hsh
  change F * (hahnDeriv q ω)^[2] Q + G * hahnDeriv q ω Q = C lam2 * hahnShift q ω Q at hsh
  have hDX2 : hahnDeriv q ω (X ^ 2) = C (1 + q) * X + C ω := by
    rw [hahnDeriv_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one, map_add, map_one]; ring
  have hDQ : hahnDeriv q ω Q = C (1 + q) * X + C (ω + Q.coeff 1) := by
    conv_lhs => rw [hQ_eq]
    rw [map_add, map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one, add_zero, hDX2]
    simp only [map_add]; ring
  have hD2Q : (hahnDeriv q ω)^[2] Q = C (1 + q) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hDQ, map_add, hahnDeriv_C_mul,
      hahnDeriv_X, hahnDeriv_C, mul_one, add_zero]
  have hshQ : hahnShift q ω Q = C (q ^ 2) * X ^ 2 + C (2 * q * ω + q * Q.coeff 1) * X +
      C (ω ^ 2 + Q.coeff 1 * ω + Q.coeff 0) := by
    conv_lhs => rw [hQ_eq]
    rw [hahnShift_add, hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_C,
      sq X, hahnShift_mul, hahnShift_X]
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hD2Q, hDQ, hshQ, hF_eq, hG_eq] at hsh
  have hpoly_l : (C a2 * X ^ 2 + C a1 * X + C a0) * C (1 + q) +
        (C b1 * X + C b0) * (C (1 + q) * X + C (ω + Q.coeff 1)) =
      C ((a2 + b1) * (1 + q)) * X ^ 2 + C (a1 * (1 + q) + b1 * (ω + Q.coeff 1) + b0 * (1 + q)) * X +
        C (a0 * (1 + q) + b0 * (ω + Q.coeff 1)) := by simp only [map_add, map_mul]; ring
  have hpoly_r : C lam2 * (C (q ^ 2) * X ^ 2 + C (2 * q * ω + q * Q.coeff 1) * X +
          C (ω ^ 2 + Q.coeff 1 * ω + Q.coeff 0)) =
      C (lam2 * q ^ 2) * X ^ 2 + C (lam2 * (2 * q * ω + q * Q.coeff 1)) * X +
        C (lam2 * (ω ^ 2 + Q.coeff 1 * ω + Q.coeff 0)) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hpoly_l, hpoly_r] at hsh
  have hq2' : (1 + q : K) ≠ 0 := by rwa [← qInt_two q]
  have hlam2_ne : lam2 ≠ 0 := by
    dsimp only [lam2]; rw [hahnEigenval_def, qInt_two, qInt_one]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hq0)) hq2')
      (by simpa [mul_one] using h1)
  have hden_ne : lam2 * q - b1 ≠ 0 := by
    have heq : lam2 * q - b1 = q⁻¹ * (a2 * (1 + q) + b1) := by
      dsimp only [lam2]; rw [hahnEigenval_def, qInt_two, qInt_one]; field_simp [hq0]; ring
    rw [heq]; exact mul_ne_zero (inv_ne_zero hq0) h2
  have hc1_eq : Q.coeff 1 = c1 := by
    have hc := congrArg (·.coeff 1) hsh
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, zero_add, one_ne_zero, mul_one, add_zero] at hc
    exact eq_div_of_mul_eq hden_ne (by linear_combination -hc)
  have hc0_eq : Q.coeff 0 = c0 := by
    have hc := congrArg (·.coeff 0) hsh
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, zero_add, one_ne_zero] at hc
    rw [hc1_eq] at hc; exact eq_div_of_mul_eq hlam2_ne (by linear_combination -hc)
  rw [hQ_eq, hc1_eq, hc0_eq]

private lemma hahn_noRes_C_zero (q ω ν u a2 a1 a0 b0 : K) (hq0 : q ≠ 0) (hq2 : 1 + q ≠ 0)
    (ha2 : a2 ≠ 0) (hu_eq : u = 1 + (q - 1) * ν) (hu : u ≠ 0) (hn1 : ν + u ≠ 0)
    (hn2 : ν + u + q * u ≠ 0) (hn3 : ν + u + q * u + q ^ 2 * u ≠ 0)
    (hn4 : ν + u + q * u + q ^ 2 * u + q ^ 3 * u ≠ 0) :
    let n1 := ν + u
    let n2 := n1 + q * u
    let n3 := n2 + q ^ 2 * u
    let A2'' := u ^ 2 * a2
    let A1'' := u * (2 * ν * ω * a2 + a1)
    let A0'' := (ν * ω) ^ 2 * a2 + ν * ω * a1 + a0
    let B1'' := u * ν * a2
    let B0'' := ν ^ 2 * ω * a2 + ν * a1 + b0
    let A2' := (q * u) ^ 2 * a2
    let A1' := (q * u) * (2 * n1 * ω * a2 + a1)
    let A0' := (n1 * ω) ^ 2 * a2 + n1 * ω * a1 + a0
    let B1' := u * n2 * a2
    let B0' := n1 ^ 2 * ω * a2 + n1 * a1 + b0
    let lam2'' := (q ^ 2)⁻¹ * (1 + q) * (A2'' + B1'')
    let lam2' := (q ^ 2)⁻¹ * (1 + q) * (A2' + B1')
    let c1'' := (A1'' * (1 + q) + B1'' * ω + B0'' * (1 + q) - lam2'' * (2 * q * ω)) /
      (lam2'' * q - B1'')
    let c0'' := (A0'' * (1 + q) + B0'' * (ω + c1'') - lam2'' * (ω ^ 2 + c1'' * ω)) / lam2''
    let c1' := (A1' * (1 + q) + B1' * ω + B0' * (1 + q) - lam2' * (2 * q * ω)) /
      (lam2' * q - B1')
    let c0' := (A0' * (1 + q) + B0' * (ω + c1') - lam2' * (ω ^ 2 + c1' * ω)) / lam2'
    let c10 := (ω + c1'') / (1 + q)
    let B := n1 / (1 + q) * c1'' + q * u * c10 + n1 * ω - n3 / (1 + q) * c1'
    n1 / (1 + q) * c0'' + n1 * ω * c10 - n3 / (1 + q) * c0' - B * c10 = 0 := by
  intro n1 n2 n3 A2'' A1'' A0'' B1'' B0'' A2' A1' A0' B1' B0' lam2'' lam2'
    c1'' c0'' c1' c0' c10 B
  have hn1' : n1 ≠ 0 := hn1; have hn2' : n2 ≠ 0 := hn2
  have hn3' : n3 ≠ 0 := hn3; have hn4' : n3 + q ^ 3 * u ≠ 0 := hn4
  have hl2'' : lam2'' = (1 + q) * (u * n1 * a2) / q ^ 2 := by
    dsimp only [lam2'', A2'', B1'', n1]; field_simp [hq0]; ring
  have hl2' : lam2' = (1 + q) * (u * n3 * a2) / q ^ 2 := by
    dsimp only [lam2', A2', B1', n1, n2, n3]; field_simp [hq0]; rw [hu_eq]; ring
  have hd1 : lam2'' * q - B1'' = u * n2 * a2 / q := by
    dsimp only [lam2'', A2'', B1'', n1, n2]; field_simp [hq0]; rw [hu_eq]; ring
  have hd2 : lam2' * q - B1' = u * (n3 + q ^ 3 * u) * a2 / q := by
    dsimp only [lam2', A2', B1', n1, n2, n3]; field_simp [hq0]; rw [hu_eq]; ring
  set D1 : K := u * n2 * a2; set D2 : K := u * (n3 + q ^ 3 * u) * a2
  set N1 : K := q * (A1'' * (1 + q) + B1'' * ω + B0'' * (1 + q)) - 2 * (1 + q) * (u * n1 * a2) * ω
  set N2 : K := q * (A1' * (1 + q) + B1' * ω + B0' * (1 + q)) - 2 * (1 + q) * (u * n3 * a2) * ω
  have hD1 : D1 ≠ 0 := mul_ne_zero (mul_ne_zero hu hn2') ha2
  have hD2 : D2 ≠ 0 := mul_ne_zero (mul_ne_zero hu hn4') ha2
  have hc1''_eq : c1'' = N1 / D1 := by
    dsimp only [c1'']; rw [hd1, hl2'']; dsimp only [N1, D1]; field_simp [hq0, hu, hn2', ha2]
  have hc1'_eq : c1' = N2 / D2 := by
    dsimp only [c1']; rw [hd2, hl2']; dsimp only [N2, D2]; field_simp [hq0, hu, hn4', ha2]
  have hterm1 : n1 / (1 + q) * c0'' + n1 * ω * c10 =
      q ^ 2 * A0'' / ((1 + q) * u * a2) + q ^ 2 * B0'' / ((1 + q) ^ 2 * u * a2) * (ω + c1'') := by
    dsimp only [c0'', c10]; rw [hl2'']; field_simp [hq0, hq2, hu, hn1', ha2]; ring
  have hterm2 : n3 / (1 + q) * c0' = q ^ 2 * A0' / ((1 + q) * u * a2) +
      (q ^ 2 * B0' / ((1 + q) ^ 2 * u * a2) - n3 * ω / (1 + q)) * (ω + c1') := by
    dsimp only [c0']; rw [hl2']; field_simp [hq0, hq2, hu, hn3', ha2]; ring
  have hB_simp : B = (N1 / (u * a2) + q * u * ω + (1 + q) * n1 * ω - n3 * c1') / (1 + q) := by
    have hn2c : n2 * c1'' = N1 / (u * a2) := by
      rw [hc1''_eq]; dsimp only [D1]; field_simp [hu, hn2', ha2]
    dsimp only [B, c10]
    have hlin : n1 / (1 + q) * c1'' + q * u * ((ω + c1'') / (1 + q)) + n1 * ω - n3 / (1 + q) * c1' =
        (n2 * c1'' + q * u * ω + (1 + q) * n1 * ω - n3 * c1') / (1 + q) := by
      dsimp only [n2]; field_simp [hq2]; ring
    rw [hlin, hn2c]
  rw [show n1 / (1 + q) * c0'' + n1 * ω * c10 - n3 / (1 + q) * c0' - B * c10 =
      (n1 / (1 + q) * c0'' + n1 * ω * c10) - (n3 / (1 + q) * c0') - B * c10 by ring,
    hterm1, hterm2, hB_simp]
  dsimp only [c10]; rw [hc1''_eq, hc1'_eq]
  have hA0_diff : A0'' - A0' = ((ν * ω) ^ 2 - (n1 * ω) ^ 2) * a2 + (ν - n1) * ω * a1 := by
    dsimp only [A0'', A0']; ring
  rw [show q ^ 2 * A0'' / ((1 + q) * u * a2) +
        q ^ 2 * B0'' / ((1 + q) ^ 2 * u * a2) * (ω + N1 / D1) -
      (q ^ 2 * A0' / ((1 + q) * u * a2) +
        (q ^ 2 * B0' / ((1 + q) ^ 2 * u * a2) - n3 * ω / (1 + q)) * (ω + N2 / D2)) -
      (N1 / (u * a2) + q * u * ω + (1 + q) * n1 * ω - n3 * (N2 / D2)) / (1 + q) *
        ((ω + N1 / D1) / (1 + q)) =
      q ^ 2 * (A0'' - A0') / ((1 + q) * u * a2) +
        q ^ 2 * B0'' / ((1 + q) ^ 2 * u * a2) * (ω + N1 / D1) -
      (q ^ 2 * B0' / ((1 + q) ^ 2 * u * a2) - n3 * ω / (1 + q)) * (ω + N2 / D2) -
      (N1 / (u * a2) + q * u * ω + (1 + q) * n1 * ω - n3 * (N2 / D2)) / (1 + q) *
        ((ω + N1 / D1) / (1 + q)) by ring, hA0_diff]
  field_simp [hq2, hu, ha2, hD1, hD2]
  dsimp only [N1, N2, D1, D2, A1'', B1'', B0'', A1', B1', B0', n1, n2, n3]; rw [hu_eq]; ring

lemma no_resonance_hahn_of_threeTerm {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {f g : K[X]} (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {M N₀ : ℕ}
    (hM : ∀ t : ℕ, M < t → f.coeff 2 * qInt q t + g.coeff 1 ≠ 0)
    (hP_tail : ∀ m, N₀ ≤ m →
      hahnDiffOp q ω f g (P m) = C (hahnEigenval q (f.coeff 2) (g.coeff 1) m) * P m) :
    ∀ m : ℕ, f.coeff 2 * qInt q m + g.coeff 1 ≠ 0 := by
  classical
  let a2 := f.coeff 2; let b1 := g.coeff 1
  by_contra hres; push Not at hres
  have hS_ne : ((Finset.range (M + 1)).filter (fun m ↦ a2 * qInt q m + b1 = 0)).Nonempty := by
    rcases hres with ⟨m, hm⟩
    have hm_le : m ≤ M := by by_contra hgt; push Not at hgt; exact hM m hgt hm
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
  set m0 : ℕ := ((Finset.range (M + 1)).filter (fun m ↦ a2 * qInt q m + b1 = 0)).max' hS_ne
  have hm0_eq : a2 * qInt q m0 + b1 = 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hm0_gt : ∀ t : ℕ, m0 < t → a2 * qInt q t + b1 ≠ 0 := fun t ht heq ↦ by
    by_cases htM : t ≤ M
    · have hle : t ≤ m0 := Finset.le_max' _ t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
      omega
    · exact hM t (by omega) heq
  have hP_ge : ∀ m, m0 + 1 ≤ m →
      hahnDiffOp q ω f g (P m) = C (hahnEigenval q a2 b1 m) * P m := by
    intro m hm
    have hdown : ∀ d : ℕ, m0 + 1 ≤ N₀ - d →
        ∀ n, N₀ - d ≤ n → hahnDiffOp q ω f g (P n) = C (hahnEigenval q a2 b1 n) * P n := by
      intro d
      induction d with
      | zero => intro _ n hn; exact hP_tail n (by omega)
      | succ d ih =>
          intro hle n hn
          by_cases hge : N₀ - d ≤ n
          · exact ih (by omega) n hge
          · have hneq : n = N₀ - (d + 1) := by omega
            subst hneq
            have hstep := hahnDiffOp_downward_step hq0 ω hf hg hP hrec1 hC (n := N₀ - d)
              (by omega) (ih (by omega) (N₀ - d) le_rfl) (ih (by omega) (N₀ - d + 1) (by omega))
              (fun j hj ↦ hahnEigenval_ne_of_tail hq0 hq hm0_gt (by omega) (by omega))
            simpa only [show N₀ - d - 1 = N₀ - (d + 1) by omega] using hstep
    by_cases hge : N₀ ≤ m
    · exact hP_tail m hge
    · exact hdown (N₀ - m) (by omega) m (by omega)
  rcases Nat.eq_zero_or_pos m0 with hm0_zero | hm0_pos
  · rw [hm0_zero] at hm0_eq hm0_gt hP_ge; rw [qInt_zero, mul_zero, zero_add] at hm0_eq
    have hP1 := hP_ge 1 le_rfl
    have hev1 : hahnEigenval q a2 b1 1 = 0 := by rw [hahnEigenval_one, hm0_eq, mul_zero]
    rw [hev1, map_zero, zero_mul] at hP1
    have hP1_eq : P 1 = X + C ((P 1).coeff 0) := by
      have hs := as_sum_range_C_mul_X_pow' (P 1) (show (P 1).natDegree < 2 by rw [(hP 1).2]; omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
      have hP1c : (P 1).coeff 1 = 1 := by simpa [(hP 1).2] using (hP 1).1.coeff_natDegree
      simp only [pow_zero, pow_one, mul_one, hP1c, map_one, one_mul] at hs; linear_combination hs
    have hDP1 : hahnDeriv q ω (P 1) = 1 := by
      rw [hP1_eq, map_add, hahnDeriv_X, hahnDeriv_C, add_zero]
    have hD2P1 : (hahnDeriv q ω)^[2] (P 1) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hDP1, hahnDeriv_one]
    have hsh1 := congrArg (hahnShift q ω) hP1
    rw [hahnShift_hahnDiffOp hq0, hahnShift_zero, hD2P1, hDP1, mul_zero, mul_one, zero_add]
      at hsh1
    have hP2 := hP_ge 2 (by omega)
    have hP3 := hP_ge 3 (by omega)
    have hsh2 := congrArg (hahnShift q ω) hP2
    have hsh3 := congrArg (hahnShift q ω) hP3
    rw [hahnShift_hahnDiffOp hq0, hsh1, zero_mul, add_zero, hahnShift_mul, hahnShift_C] at hsh2
    rw [hahnShift_hahnDiffOp hq0, hsh1, zero_mul, add_zero, hahnShift_mul, hahnShift_C] at hsh3
    have hD2P2 : (hahnDeriv q ω)^[2] (P 2) = C (qInt q 2) := by
      have hdeg := natDegree_hahnDeriv_iterate (ω := ω) hq 2 (hP 2).1.ne_zero (by rw [(hP 2).2])
      have hqf2 : qFact q 2 = qInt q 2 := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, qFact_succ, qFact_succ, qFact_zero, qInt_one,
          one_mul, one_mul]
      rw [(hP 2).2, Nat.sub_self, (hP 2).1.leadingCoeff, mul_one, qFact_zero, div_one, hqf2]
        at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg.1]; congr 1
      rw [← hdeg.2, leadingCoeff, hdeg.1]
    rw [hD2P2] at hsh2
    have hq2 := hq 2 (by omega)
    have hf_eq : f = C (hahnEigenval q a2 b1 2 / qInt q 2) * hahnShift q ω (P 2) := by
      apply mul_right_cancel₀ (C_ne_zero.mpr hq2)
      rw [hsh2, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hq2]
    have hev3 : hahnEigenval q a2 b1 3 ≠ 0 := by
      have h := hahnEigenval_ne_of_tail hq0 hq hm0_gt (j := 3) (k := 0) (by omega) (by omega)
      rwa [hahnEigenval_zero] at h
    have hdvd : P 2 ∣ P 3 := by
      refine ⟨C ((hahnEigenval q a2 b1 3)⁻¹ * (hahnEigenval q a2 b1 2 / qInt q 2)) *
        hahnInvShift q ω ((hahnDeriv q ω)^[2] (P 3)), ?_⟩
      apply hahnShift_injective hq0 ω
      rw [hahnShift_mul, hahnShift_mul, hahnShift_C, hahnShift_invShift hq0]
      apply mul_left_cancel₀ (C_ne_zero.mpr hev3)
      rw [← hsh3, hf_eq]
      have hmul_c : hahnEigenval q a2 b1 3 *
          ((hahnEigenval q a2 b1 3)⁻¹ * (hahnEigenval q a2 b1 2 / qInt q 2)) =
          hahnEigenval q a2 b1 2 / qInt q 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hev3, one_mul]
      rw [mul_left_comm (C (hahnEigenval q a2 b1 3)) (hahnShift q ω (P 2)),
        ← mul_assoc (C (hahnEigenval q a2 b1 3)), ← map_mul, hmul_c]
      ring
    have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP 0).1 (hP 0).2
    have hcop := coprime_consecutive_of_threeTerm hP0 hC hrec1 2
    have hdeg0 := natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd hdvd)
    rw [(hP 2).2] at hdeg0; omega
  · have ha2_ne : a2 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hm0_eq
      exact hm0_gt (m0 + 1) (by omega) (by rw [h0, zero_mul, zero_add, hm0_eq])
    have hb1_eq : b1 = -a2 * qInt q m0 := by linear_combination hm0_eq
    set ν := qInt q m0
    set u := q ^ m0
    have hu_eq : u = 1 + (q - 1) * ν := by
      dsimp only [u, ν]; linear_combination -mul_sub_one_qInt q m0
    have hq2' : (1 + q : K) ≠ 0 := by rw [← qInt_two q]; exact hq 2 (by omega)
    have h_exact1 := hahnStepFG_iterate_exact q ω m0 hf hg
    have h_exact2 := hahnStepFG_iterate_exact q ω (m0 + 1) hf hg
    set f'' := ((hahnStepFG q ω)^[m0] (f, g)).1
    set g'' := ((hahnStepFG q ω)^[m0] (f, g)).2
    set f' := ((hahnStepFG q ω)^[m0 + 1] (f, g)).1
    set g' := ((hahnStepFG q ω)^[m0 + 1] (f, g)).2
    obtain ⟨hf'', hg'', ha2'', hb1''⟩ := hahnStepFG_iterate_coeffs hq0 ω m0 hf hg
    obtain ⟨hf', hg', ha2', hb1'⟩ := hahnStepFG_iterate_coeffs hq0 ω (m0 + 1) hf hg
    have h2m0 : qInt q (2 * m0) * a2 + b1 = u * ν * a2 := by
      rw [hb1_eq, show 2 * m0 = m0 + m0 by omega, qInt_add]; ring
    have h2m0p1 : qInt q (2 * (m0 + 1)) * a2 + b1 = u * qInt q (m0 + 2) * a2 := by
      rw [hb1_eq, show 2 * (m0 + 1) = m0 + (m0 + 2) by omega, qInt_add]; ring
    have hstep_eig : ∀ (s : ℕ) (m : ℕ), m0 + 1 ≤ m + s →
        let fs := ((hahnStepFG q ω)^[s] (f, g)).1
        let gs := ((hahnStepFG q ω)^[s] (f, g)).2
        hahnDiffOp q ω fs gs ((hahnDeriv q ω)^[s] (P (m + s))) =
          C (hahnEigenval q (fs.coeff 2) (gs.coeff 1) m) * (hahnDeriv q ω)^[s] (P (m + s)) := by
      intro s m hm fs gs
      obtain ⟨_, _, hsa2, hsb1⟩ := hahnStepFG_iterate_coeffs hq0 ω s hf hg
      have hint := hahnDeriv_iterate_hahnDiffOp hq0 ω s hf hg (P (m + s))
      rw [hP_ge (m + s) hm, hahnDeriv_C_mul_iterate] at hint
      have hev := hahnEigenval_shift_add hq0 a2 b1 s m
      have hqs : q ^ s ≠ 0 := pow_ne_zero s hq0
      have h1 : C ((q ^ s)⁻¹) * (hahnDiffOp q ω fs gs ((hahnDeriv q ω)^[s] (P (m + s))) -
          C (hahnEigenval q (fs.coeff 2) (gs.coeff 1) m) *
            (hahnDeriv q ω)^[s] (P (m + s))) = 0 := by
        rw [mul_sub, ← mul_assoc, ← map_mul, hsa2, hsb1]
        have hc : C ((q ^ s)⁻¹ * hahnEigenval q (q ^ (2 * s) * a2)
            (qInt q (2 * s) * a2 + b1) m) + C (hahnEigenval q a2 b1 s) =
            C (hahnEigenval q a2 b1 (m + s)) := by
          rw [← map_add, hev]
        change C (q ^ s)⁻¹ * hahnDiffOp q ω fs gs ((hahnDeriv q ω)^[s] (P (m + s))) - _ = 0
        linear_combination -hint - ((hahnDeriv q ω)^[s] (P (m + s))) * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (C_ne_zero.mpr (inv_ne_zero hqs)))
    have hmon_Q : ∀ (s d : ℕ), d + s = m0 + 2 ∨ d + s = m0 + 3 →
        let Q := C (qFact q d / qFact q (d + s)) * (hahnDeriv q ω)^[s] (P (d + s))
        Q.Monic ∧ Q.natDegree = d := by
      intro s d hds
      have hdeg := natDegree_hahnDeriv_iterate (q := q) (ω := ω) hq s (hP (d + s)).1.ne_zero
        (by rw [(hP (d + s)).2]; omega)
      rw [(hP (d + s)).2, Nat.add_sub_cancel, (hP (d + s)).1.leadingCoeff, mul_one] at hdeg
      refine ⟨?_, ?_⟩
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hdeg.2,
          div_mul_div_cancel₀ (qFact_ne_zero hq _), div_self (qFact_ne_zero hq _)]
      · rw [natDegree_C_mul (div_ne_zero (qFact_ne_zero hq _) (qFact_ne_zero hq _)), hdeg.1]
    set Q''2 := C (qFact q 2 / qFact q (m0 + 2)) * (hahnDeriv q ω)^[m0] (P (m0 + 2))
    set Q'2 := C (qFact q 2 / qFact q (m0 + 3)) * (hahnDeriv q ω)^[m0 + 1] (P (m0 + 3))
    have hQ''2_m : Q''2.Monic ∧ Q''2.natDegree = 2 := by
      simpa only [show 2 + m0 = m0 + 2 by omega] using hmon_Q m0 2 (Or.inl (by omega))
    have hQ'2_m : Q'2.Monic ∧ Q'2.natDegree = 2 := by
      simpa only [show 2 + (m0 + 1) = m0 + 3 by omega] using hmon_Q (m0 + 1) 2 (Or.inr (by omega))
    have hQ''2_eig : hahnDiffOp q ω f'' g'' Q''2 =
        C (hahnEigenval q (f''.coeff 2) (g''.coeff 1) 2) * Q''2 := by
      dsimp only [Q''2]
      rw [hahnDiffOp_C_mul, show m0 + 2 = 2 + m0 by omega,
        hstep_eig m0 2 (by omega)]
      ring
    have hQ'2_eig : hahnDiffOp q ω f' g' Q'2 =
        C (hahnEigenval q (f'.coeff 2) (g'.coeff 1) 2) * Q'2 := by
      dsimp only [Q'2]
      rw [hahnDiffOp_C_mul, show m0 + 3 = 2 + (m0 + 1) by omega,
        hstep_eig (m0 + 1) 2 (by omega)]
      ring
    have hu2 : q ^ (2 * m0) = u ^ 2 := by dsimp only [u]; rw [← pow_mul, mul_comm 2 m0]
    have hnz_f''1 : f''.coeff 2 + g''.coeff 1 ≠ 0 := by
      rw [ha2'', hb1'', h2m0, hu2]
      have : u ^ 2 * a2 + u * ν * a2 = u * qInt q (m0 + 1) * a2 := by
        rw [qInt_succ]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero m0 hq0) (hq (m0 + 1) (by omega))) ha2_ne
    have hnz_f''2 : f''.coeff 2 * (1 + q) + g''.coeff 1 ≠ 0 := by
      rw [ha2'', hb1'', h2m0, hu2]
      have : u ^ 2 * a2 * (1 + q) + u * ν * a2 = u * qInt q (m0 + 2) * a2 := by
        rw [qInt_succ, qInt_succ, pow_succ]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero m0 hq0) (hq (m0 + 2) (by omega))) ha2_ne
    have hnz_f'1 : f'.coeff 2 + g'.coeff 1 ≠ 0 := by
      rw [ha2', hb1', h2m0p1]
      have : q ^ (2 * (m0 + 1)) * a2 + u * qInt q (m0 + 2) * a2 =
          u * qInt q (m0 + 3) * a2 := by
        rw [show m0 + 3 = (m0 + 2) + 1 by omega]
        conv_rhs => rw [qInt_succ]
        rw [show q ^ (m0 + 2) = q ^ 2 * u by dsimp only [u]; rw [pow_add]; ring,
          show q ^ (2 * (m0 + 1)) = q ^ 2 * u ^ 2 by dsimp only [u]; rw [← pow_mul]; ring]
        ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero m0 hq0) (hq (m0 + 3) (by omega))) ha2_ne
    have hnz_f'2 : f'.coeff 2 * (1 + q) + g'.coeff 1 ≠ 0 := by
      rw [ha2', hb1', h2m0p1]
      have : q ^ (2 * (m0 + 1)) * a2 * (1 + q) + u * qInt q (m0 + 2) * a2 =
          u * qInt q (m0 + 4) * a2 := by
        rw [show m0 + 4 = (m0 + 2) + 1 + 1 by omega]
        conv_rhs => rw [qInt_succ, qInt_succ]
        rw [show q ^ (m0 + 2 + 1) = q ^ 3 * u by dsimp only [u]; rw [pow_add]; ring,
          show q ^ (m0 + 2) = q ^ 2 * u by dsimp only [u]; rw [pow_add]; ring,
          show q ^ (2 * (m0 + 1)) = q ^ 2 * u ^ 2 by dsimp only [u]; rw [← pow_mul]; ring]
        ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero m0 hq0) (hq (m0 + 4) (by omega))) ha2_ne
    have hQ''2_form := hahnEigenpoly_two_coeffs hq0 (hq 2 (by omega)) ω hf'' hg'' hnz_f''1 hnz_f''2
      hQ''2_m.1 hQ''2_m.2 hQ''2_eig
    have hQ'2_form := hahnEigenpoly_two_coeffs hq0 (hq 2 (by omega)) ω hf' hg' hnz_f'1 hnz_f'2
      hQ'2_m.1 hQ'2_m.2 hQ'2_eig
    have hq1_quad : ∀ x y z : K, (C x * X ^ 2 + C y * X + C z).coeff 1 = y := fun _ _ _ ↦ by simp
    have hq0_quad : ∀ x y z : K, (C x * X ^ 2 + C y * X + C z).coeff 0 = z := fun _ _ _ ↦ by simp
    have hq0_lin : ∀ x y : K, (C x * X + C y).coeff 0 = y := fun _ _ ↦ by simp
    have hf''_c2 : f''.coeff 2 = u ^ 2 * a2 := by
      rw [ha2'']; dsimp only [u]; rw [← pow_mul, mul_comm 2 m0]
    have hf''_c1 : f''.coeff 1 = u * (2 * ν * ω * a2 + f.coeff 1) := by rw [h_exact1.1, hq1_quad]
    have hf''_c0 : f''.coeff 0 = (ν * ω) ^ 2 * a2 + ν * ω * f.coeff 1 + f.coeff 0 := by
      rw [h_exact1.1, hq0_quad]
    have hg''_c1 : g''.coeff 1 = u * ν * a2 := by rw [hb1'', h2m0]
    have hg''_c0 : g''.coeff 0 = ν ^ 2 * ω * a2 + ν * f.coeff 1 + g.coeff 0 := by
      rw [h_exact1.2, hq0_lin]
    have hf'_c2 : f'.coeff 2 = (q * u) ^ 2 * a2 := by rw [ha2']; dsimp only [u, a2]; ring
    have hf'_c1 : f'.coeff 1 = (q * u) * (2 * (ν + u) * ω * a2 + f.coeff 1) := by
      rw [h_exact2.1, hq1_quad, pow_succ', qInt_succ]
    have hf'_c0 : f'.coeff 0 = ((ν + u) * ω) ^ 2 * a2 + (ν + u) * ω * f.coeff 1 + f.coeff 0 := by
      rw [h_exact2.1, hq0_quad, qInt_succ]
    have hg'_c1 : g'.coeff 1 = u * (ν + u + q * u) * a2 := by
      rw [hb1', h2m0p1, qInt_succ, qInt_succ, pow_succ]; ring
    have hg'_c0 : g'.coeff 0 = (ν + u) ^ 2 * ω * a2 + (ν + u) * f.coeff 1 + g.coeff 0 := by
      rw [h_exact2.2, hq0_lin, qInt_succ]
    have hlam2_eq : ∀ A2 B1 : K, hahnEigenval q A2 B1 2 = (q ^ 2)⁻¹ * (1 + q) * (A2 + B1) :=
      fun A2 B1 ↦ by rw [hahnEigenval_def, qInt_one, qInt_two, mul_one]
    dsimp only at hQ''2_form hQ'2_form
    rw [hf''_c2, hf''_c1, hf''_c0, hg''_c1, hg''_c0, hlam2_eq] at hQ''2_form
    rw [hf'_c2, hf'_c1, hf'_c0, hg'_c1, hg'_c0, hlam2_eq] at hQ'2_form
    set n1 := ν + u
    set n2 := n1 + q * u
    set n3 := n2 + q ^ 2 * u
    set lam2'' := (q ^ 2)⁻¹ * (1 + q) * (u ^ 2 * a2 + u * ν * a2)
    set lam2' := (q ^ 2)⁻¹ * (1 + q) * ((q * u) ^ 2 * a2 + u * n2 * a2)
    set c1'' := (u * (2 * ν * ω * a2 + f.coeff 1) * (1 + q) + u * ν * a2 * ω +
        (ν ^ 2 * ω * a2 + ν * f.coeff 1 + g.coeff 0) * (1 + q) - lam2'' * (2 * q * ω)) /
      (lam2'' * q - u * ν * a2)
    set c0'' := (((ν * ω) ^ 2 * a2 + ν * ω * f.coeff 1 + f.coeff 0) * (1 + q) +
        (ν ^ 2 * ω * a2 + ν * f.coeff 1 + g.coeff 0) * (ω + c1'') -
        lam2'' * (ω ^ 2 + c1'' * ω)) / lam2''
    set c1' := ((q * u) * (2 * n1 * ω * a2 + f.coeff 1) * (1 + q) + u * n2 * a2 * ω +
        (n1 ^ 2 * ω * a2 + n1 * f.coeff 1 + g.coeff 0) * (1 + q) - lam2' * (2 * q * ω)) /
      (lam2' * q - u * n2 * a2)
    set c0' := ((n1 * ω) ^ 2 * a2 + n1 * ω * f.coeff 1 + f.coeff 0) * (1 + q) +
        (n1 ^ 2 * ω * a2 + n1 * f.coeff 1 + g.coeff 0) * (ω + c1') -
        lam2' * (ω ^ 2 + c1' * ω)
    set c0''_val := c0''
    set c0'_val := c0' / lam2'
    have hQ''2_eq : Q''2 = X ^ 2 + C c1'' * X + C c0''_val := hQ''2_form
    have hQ'2_eq : Q'2 = X ^ 2 + C c1' * X + C c0'_val := hQ'2_form
    have hQ'1_eq : (hahnDeriv q ω)^[m0 + 1] (P (m0 + 2)) =
        C (qFact q (m0 + 2)) * (X + C ((ω + c1'') / (1 + q))) := by
      have h1 : (hahnDeriv q ω)^[m0 + 1] (P (m0 + 2)) =
          C (qFact q (m0 + 2) / qFact q 2) * hahnDeriv q ω Q''2 := by
        dsimp only [Q''2]
        rw [hahnDeriv_C_mul, ← Function.iterate_succ_apply' (hahnDeriv q ω) m0, ← mul_assoc,
          ← map_mul, div_mul_div_cancel₀ (qFact_ne_zero hq _), div_self (qFact_ne_zero hq _),
          map_one, one_mul]
      rw [h1]
      have hDQ2 : hahnDeriv q ω Q''2 = C (1 + q) * (X + C ((ω + c1'') / (1 + q))) := by
        rw [hQ''2_eq, map_add, map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one,
          add_zero, show hahnDeriv q ω (X ^ 2) = C (1 + q) * X + C ω by
            rw [hahnDeriv_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
            simp [pow_zero, pow_one]; ring]
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ hq2', map_add, add_assoc,
          ← map_add (C : K →+* K[X]) ω c1'']
      rw [hDQ2, ← mul_assoc, ← map_mul, show qFact q 2 = 1 + q by
        rw [show (2 : ℕ) = 1 + 1 by rfl, qFact_succ, qFact_succ, qFact_zero, qInt_one,
          qInt_two, one_mul, one_mul], div_mul_cancel₀ _ hq2']
    have hrec_m0 := congrArg (hahnDeriv q ω)^[m0 + 1] (hrec1 (m0 + 2) (by omega))
    rw [hahnDeriv_iterate_X_mul q ω (m0 + 1) (by omega), Nat.add_sub_cancel,
      hahnDeriv_add_iterate, hahnDeriv_add_iterate, hahnDeriv_C_mul_iterate,
      hahnDeriv_C_mul_iterate, show m0 + 2 + 1 = m0 + 3 by omega,
      show m0 + 2 - 1 = m0 + 1 by omega] at hrec_m0
    have hD_Pm0p1 : (hahnDeriv q ω)^[m0 + 1] (P (m0 + 1)) = C (qFact q (m0 + 1)) := by
      have hdeg := natDegree_hahnDeriv_iterate (q := q) (ω := ω) hq (m0 + 1) (hP (m0 + 1)).1.ne_zero
        (by rw [(hP (m0 + 1)).2])
      rw [(hP (m0 + 1)).2, Nat.sub_self, (hP (m0 + 1)).1.leadingCoeff, mul_one, qFact_zero,
        div_one] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg.1]; congr 1
      rw [← hdeg.2, leadingCoeff, hdeg.1]
    have hD_Pm0p2 : (hahnDeriv q ω)^[m0] (P (m0 + 2)) =
        C (qFact q (m0 + 2) / qFact q 2) * Q''2 := by
      dsimp only [Q''2]
      rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ (qFact_ne_zero hq _),
        div_self (qFact_ne_zero hq _), map_one, one_mul]
    have hD_Pm0p3 : (hahnDeriv q ω)^[m0 + 1] (P (m0 + 3)) =
        C (qFact q (m0 + 3) / qFact q 2) * Q'2 := by
      dsimp only [Q'2]
      rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ (qFact_ne_zero hq _),
        div_self (qFact_ne_zero hq _), map_one, one_mul]
    rw [hD_Pm0p1, hD_Pm0p2, hQ'1_eq, hD_Pm0p3, hQ''2_eq, hQ'2_eq] at hrec_m0
    have hqf2 := qFact_ne_zero hq (m0 + 2)
    have hq2s : qFact q 2 = 1 + q := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, qFact_succ, qFact_succ, qFact_zero, qInt_one,
        qInt_two, one_mul, one_mul]
    have hn1_eq : qInt q (m0 + 1) = n1 := by rw [qInt_succ]
    have hn2_eq : qInt q (m0 + 2) = n2 := by rw [qInt_succ, qInt_succ, pow_succ']
    have hn3_eq : qInt q (m0 + 3) = n3 := by
      rw [qInt_succ, qInt_succ, qInt_succ, pow_succ', pow_succ']; ring
    have hn4_eq : qInt q (m0 + 4) = n3 + q ^ 3 * u := by
      rw [qInt_succ, qInt_succ, qInt_succ, qInt_succ, pow_succ', pow_succ', pow_succ']; ring
    have hn2_ne : n2 ≠ 0 := by rw [← hn2_eq]; exact hq (m0 + 2) (by omega)
    have hfac3 : qFact q (m0 + 3) / qFact q 2 = qFact q (m0 + 2) * n3 / (1 + q) := by
      rw [qFact_succ, hq2s, hn3_eq]
    have hfac1 : qFact q (m0 + 1) = qFact q (m0 + 2) / n2 := by
      conv_rhs => rw [show m0 + 2 = (m0 + 1) + 1 by rfl, qFact_succ,
        show m0 + 1 + 1 = m0 + 2 by omega, hn2_eq, mul_div_cancel_right₀ _ hn2_ne]
    rw [hfac3, hq2s, hn1_eq, hfac1, show q ^ (m0 + 1) = q * u by rw [pow_succ']] at hrec_m0
    set c10 := (ω + c1'') / (1 + q)
    have hpoly_lhs :
        C n1 * (C (qFact q (m0 + 2) / (1 + q)) * (X ^ 2 + C c1'' * X + C c0''_val)) +
          (C (q * u) * X + C (n1 * ω)) * (C (qFact q (m0 + 2)) * (X + C c10)) =
        C (qFact q (m0 + 2) * (n1 / (1 + q) + q * u)) * X ^ 2 +
          C (qFact q (m0 + 2) * (n1 / (1 + q) * c1'' + q * u * c10 + n1 * ω)) * X +
          C (qFact q (m0 + 2) * (n1 / (1 + q) * c0''_val + n1 * ω * c10)) := by
      simp only [map_add, map_mul, div_eq_mul_inv]; ring
    have hpoly_rhs :
        C (qFact q (m0 + 2) * n3 / (1 + q)) * (X ^ 2 + C c1' * X + C c0'_val) +
          C (B (m0 + 2)) * (C (qFact q (m0 + 2)) * (X + C c10)) +
          C (C_rec (m0 + 2)) * C (qFact q (m0 + 2) / n2) =
        C (qFact q (m0 + 2) * (n3 / (1 + q))) * X ^ 2 +
          C (qFact q (m0 + 2) * (n3 / (1 + q) * c1' + B (m0 + 2))) * X +
          C (qFact q (m0 + 2) * (n3 / (1 + q) * c0'_val + B (m0 + 2) * c10 +
            C_rec (m0 + 2) / n2)) := by
      simp only [map_add, map_mul, div_eq_mul_inv]; ring
    rw [hpoly_lhs, hpoly_rhs] at hrec_m0
    have hc1_rel := congrArg (·.coeff 1) hrec_m0
    rw [hq1_quad, hq1_quad] at hc1_rel
    have hB_eq : B (m0 + 2) =
        n1 / (1 + q) * c1'' + q * u * c10 + n1 * ω - n3 / (1 + q) * c1' := by
      apply eq_of_sub_eq_zero; apply mul_left_cancel₀ hqf2; rw [mul_zero]
      linear_combination -hc1_rel
    have hc0_rel := congrArg (·.coeff 0) hrec_m0
    rw [hq0_quad, hq0_quad] at hc0_rel
    have hC_eq : C_rec (m0 + 2) / n2 =
        n1 / (1 + q) * c0''_val + n1 * ω * c10 - n3 / (1 + q) * c0'_val - B (m0 + 2) * c10 := by
      apply eq_of_sub_eq_zero; apply mul_left_cancel₀ hqf2; rw [mul_zero]
      linear_combination -hc0_rel
    have hu_ne : u ≠ 0 := pow_ne_zero m0 hq0
    have hu_n1 : ν + u ≠ 0 := by
      change n1 ≠ 0; rw [← hn1_eq]; exact hq (m0 + 1) (by omega)
    have hu_n2 : ν + u + q * u ≠ 0 := by
      change n2 ≠ 0; rw [← hn2_eq]; exact hq (m0 + 2) (by omega)
    have hu_n3 : ν + u + q * u + q ^ 2 * u ≠ 0 := by
      change n3 ≠ 0; rw [← hn3_eq]; exact hq (m0 + 3) (by omega)
    have hu_n4 : ν + u + q * u + q ^ 2 * u + q ^ 3 * u ≠ 0 := by
      change n3 + q ^ 3 * u ≠ 0; rw [← hn4_eq]; exact hq (m0 + 4) (by omega)
    have hnoRes := hahn_noRes_C_zero q ω ν u a2 (f.coeff 1) (f.coeff 0) (g.coeff 0) hq0 hq2' ha2_ne
      hu_eq hu_ne hu_n1 hu_n2 hu_n3 hu_n4
    rw [hB_eq] at hC_eq
    dsimp only [c0''_val, c0'_val, c0'', c0', c10, c1'', c1', lam2'', lam2', n3, n2, n1] at hC_eq
    dsimp only at hnoRes
    have hC0 : C_rec (m0 + 2) / n2 = 0 := hC_eq.trans hnoRes
    exact hC (m0 + 2) (by omega) ((div_eq_zero_iff.mp hC0).resolve_right hn2_ne)

omit [CharZero K] in
private lemma hahnStepFG_iterate_inv {q : K} (hq0 : q ≠ 0) (ω : K) (s : ℕ)
    (p : K[X] × K[X]) :
    (hahnStepFG q ω)^[s] ((hahnStepFGInv q ω)^[s] p) = p := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
        hahnStepFG_inv hq0 ω]

omit [CharZero K] in
private lemma hahnStepFGInv_iterate_deg_le {q : K} (hq0 : q ≠ 0) (ω : K) (s : ℕ) (p : K[X] × K[X])
    (hf : p.1.natDegree ≤ 2) (hg : p.2.natDegree ≤ 1) :
    ((hahnStepFGInv q ω)^[s] p).1.natDegree ≤ 2 ∧
      ((hahnStepFGInv q ω)^[s] p).2.natDegree ≤ 1 := by
  induction s generalizing p with
  | zero => exact ⟨hf, hg⟩
  | succ s ih =>
      rw [Function.iterate_succ_apply']
      have h := ih p hf hg
      exact hahnStepFGInv_natDegree hq0 ω h.1 h.2

/-- **Full Hahn Difference Characterization for Monic Recurrence Pairs**:
If `(P_n)` and `(P_n^{[k]})` (`k ≥ 1`) are monic polynomial sequences satisfying three-term
recurrences with nonzero off-diagonal coefficients over a field `K` of characteristic zero (`q ≠ 0`,
`∀ m ≥ 1, qInt q m ≠ 0`), then `(P_n)` is a Hahn classical polynomial family for `(q, ω)`. -/
theorem hahnFamily_of_threeTerm_pair {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    IsHahnClassicalFamily q ω P := by
  obtain ⟨f, g, lam, hf_deg, hg_deg, _, heq⟩ :=
    hahnElim_exists_secondOrder_eq_of_threeTerm hq0 hq ω hP hrec1 hk hrec2 hCk
  have hQ_eig : ∀ n, 3 ≤ n →
      hahnDiffOp q ω f g (monicHahnDerivSeq q ω P (k - 1) n) =
        C (hahnEigenval q (f.coeff 2) (g.coeff 1) n) *
          monicHahnDerivSeq q ω P (k - 1) n ∧
      hahnEigenval q (f.coeff 2) (g.coeff 1) n ≠ 0 := by
    intro n hn
    obtain ⟨hlam, hne⟩ := heq n hn
    have heq0 := congrArg (hahnInvShift q ω) hne
    rw [hahnInvShift_add, hahnInvShift_mul, hahnInvShift_C, hahnInvShift_shift hq0 ω,
      hahnInvShift_zero, ← hahnDiffOp_apply] at heq0
    have heq' : hahnDiffOp q ω f g (monicHahnDerivSeq q ω P (k - 1) n) =
        C (-lam n) * monicHahnDerivSeq q ω P (k - 1) n := by
      rw [map_neg]; linear_combination heq0
    have hmon := monic_monicHahnDerivSeq hq ω hP (k - 1) n
    have htop := coeff_hahnDiffOp_eq hq0 ω hf_deg hg_deg
      (p := monicHahnDerivSeq q ω P (k - 1) n) (n := n) hmon.2.le
    have hlc : (monicHahnDerivSeq q ω P (k - 1) n).coeff n = 1 := by
      simpa [hmon.2] using hmon.1.coeff_natDegree
    rw [heq', coeff_C_mul, hlc, mul_one, mul_one] at htop
    rw [htop] at heq'
    exact ⟨heq', by rw [← htop]; exact neg_ne_zero.mpr hlam⟩
  have hfg_tail : ∀ t : ℕ, 1 < t → f.coeff 2 * qInt q t + g.coeff 1 ≠ 0 := fun t ht h ↦ by
    have hne := (hQ_eig (t + 1) (by omega)).2
    have h0 := hahnEigenval_sub q (f.coeff 2) (g.coeff 1) (j := 0) (k := t + 1) (by omega)
    rw [hahnEigenval_zero, sub_zero, Nat.sub_zero, zero_add, Nat.add_sub_cancel, h,
      mul_zero] at h0
    exact hne h0
  let fg0 := (hahnStepFGInv q ω)^[k - 1] (f, g)
  let f0 := fg0.1
  let g0 := fg0.2
  have hfg0_deg := hahnStepFGInv_iterate_deg_le hq0 ω (k - 1) (f, g) hf_deg hg_deg
  have hf0_deg : f0.natDegree ≤ 2 := hfg0_deg.1
  have hg0_deg : g0.natDegree ≤ 1 := hfg0_deg.2
  have hsh_eq : (hahnStepFG q ω)^[k - 1] (f0, g0) = (f, g) :=
    hahnStepFG_iterate_inv hq0 ω (k - 1) (f, g)
  have hf0_c2 : f.coeff 2 = q ^ (2 * (k - 1)) * f0.coeff 2 := by
    have h := (hahnStepFG_iterate_coeffs hq0 ω (k - 1) hf0_deg hg0_deg).2.2.1
    rw [hsh_eq] at h; dsimp only at h
    exact h
  have hg0_c1 : g.coeff 1 = qInt q (2 * (k - 1)) * f0.coeff 2 + g0.coeff 1 := by
    have h := (hahnStepFG_iterate_coeffs hq0 ω (k - 1) hf0_deg hg0_deg).2.2.2
    rw [hsh_eq] at h; dsimp only at h
    exact h
  have hf0_tail : ∀ t : ℕ, 2 * k < t → f0.coeff 2 * qInt q t + g0.coeff 1 ≠ 0 := by
    intro t ht heq'
    have ht_split : t = 2 * (k - 1) + (t - 2 * (k - 1)) := by omega
    have hq_split : qInt q t =
        qInt q (2 * (k - 1)) + q ^ (2 * (k - 1)) * qInt q (t - 2 * (k - 1)) := by
      conv_lhs => rw [ht_split]; rw [qInt_add]
    apply hfg_tail (t - 2 * (k - 1)) (by omega)
    rw [hf0_c2, hg0_c1]
    linear_combination heq' - f0.coeff 2 * hq_split
  have hiter : ∀ m, k + 2 ≤ m → (hahnDeriv q ω)^[k - 1] (hahnLpOp q ω f0 g0 m (P m)) = 0 := by
    intro m hm
    have h1 := hahnDeriv_iterate_hahnDiffOp hq0 ω (k - 1) hf0_deg hg0_deg (P m)
    rw [hsh_eq] at h1
    set n := m - (k - 1)
    have hmn : m = n + (k - 1) := by omega
    have hQ : (hahnDeriv q ω)^[k - 1] (P m) =
        C (qFact q m / qFact q n) * monicHahnDerivSeq q ω P (k - 1) n := by
      have hQ_step : monicHahnDerivSeq q ω P (k - 1) n =
          C (qFact q n / qFact q m) * (hahnDeriv q ω)^[k - 1] (P m) := by
        have hstep : ∀ (j d : ℕ), d + j = m →
            monicHahnDerivSeq q ω P j d =
              C (qFact q d / qFact q (d + j)) * (hahnDeriv q ω)^[j] (P (d + j)) := by
          intro j
          induction j with
          | zero => intro d _; simp [monicHahnDerivSeq_zero hq, div_self (qFact_ne_zero hq d)]
          | succ j ih =>
              intro d hdj
              have hs := hahnDeriv_monicHahnDerivSeq_succ q ω P j d
              rw [ih (d + 1) (by omega), hahnDeriv_C_mul,
                show d + 1 + j = d + (j + 1) by omega, qFact_succ q d] at hs
              have hs' : C (qInt q (d + 1)) * monicHahnDerivSeq q ω P (j + 1) d =
                  C (qInt q (d + 1)) *
                    (C (qFact q d / qFact q (d + (j + 1))) *
                      (hahnDeriv q ω)^[j + 1] (P (d + (j + 1)))) := by
                rw [← hs, Function.iterate_succ_apply', ← mul_assoc, ← map_mul]
                congr 2; field_simp [hq (d + 1) (by omega), qFact_ne_zero hq d,
                  qFact_ne_zero hq (d + (j + 1))]
              exact mul_left_cancel₀ (C_ne_zero.mpr (hq (d + 1) (by omega))) hs'
        have h' := hstep (k - 1) n hmn.symm
        rwa [← hmn] at h'
      have hrec := congrArg (C (qFact q m / qFact q n) * ·) hQ_step
      rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ (qFact_ne_zero hq n),
        div_self (qFact_ne_zero hq m), map_one, one_mul] at hrec
      exact hrec.symm
    rw [hahnLpOp_apply, hahnDeriv_sub_iterate, h1, hahnDeriv_C_mul_iterate, hQ, hahnDiffOp_C_mul,
      (hQ_eig n (by omega)).1]
    have hev := hahnEigenval_shift_add hq0 (f0.coeff 2) (g0.coeff 1) (k - 1) n
    rw [← hf0_c2, ← hg0_c1, ← hmn] at hev
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
    have hc : (q ^ (k - 1))⁻¹ * (qFact q m / qFact q n) *
        hahnEigenval q (f.coeff 2) (g.coeff 1) n +
        hahnEigenval q (f0.coeff 2) (g0.coeff 1) (k - 1) * (qFact q m / qFact q n) -
        hahnEigenval q (f0.coeff 2) (g0.coeff 1) m * (qFact q m / qFact q n) = 0 := by
      linear_combination (qFact q m / qFact q n) * hev
    rw [hc, map_zero, zero_mul]
  obtain ⟨N₀, hP_tail⟩ := hahnDiffOp_tail_of_hahnDeriv_iter hq0 hq ω hf0_deg hg0_deg hP hrec1
    hf0_tail hiter
  have hnonres : ∀ m : ℕ, f0.coeff 2 * qInt q m + g0.coeff 1 ≠ 0 :=
    no_resonance_hahn_of_threeTerm hq0 hq ω hP hrec1 hC hf0_deg hg0_deg hf0_tail hP_tail
  have hg0_ne : g0 ≠ 0 := fun h0 ↦ by
    have h := hnonres 0
    rw [qInt_zero, mul_zero, zero_add, h0, coeff_zero] at h
    exact h rfl
  have hP_all : ∀ n : ℕ,
      hahnDiffOp q ω f0 g0 (P n) = C (hahnEigenval q (f0.coeff 2) (g0.coeff 1) n) * P n := by
    have hdown : ∀ d : ℕ, ∀ n, N₀ - d ≤ n →
        hahnDiffOp q ω f0 g0 (P n) = C (hahnEigenval q (f0.coeff 2) (g0.coeff 1) n) * P n := by
      intro d
      induction d with
      | zero => intro n hn; exact hP_tail n (by omega)
      | succ d ih =>
          intro n hn
          by_cases hge : N₀ - d ≤ n
          · exact ih n hge
          · have hneq : n = N₀ - (d + 1) := by omega
            subst hneq
            have hstep := hahnDiffOp_downward_step hq0 ω hf0_deg hg0_deg hP hrec1 hC
              (n := N₀ - d) (by omega) (ih (N₀ - d) le_rfl) (ih (N₀ - d + 1) (by omega))
              (fun j hj ↦ hahnEigenval_ne_of_tail hq0 hq (M := 0) (fun t _ ↦ hnonres t)
                (by omega) (by omega))
            simpa only [show N₀ - d - 1 = N₀ - (d + 1) by omega] using hstep
    intro n; exact hdown N₀ n (by omega)
  exact ⟨f0, g0, hf0_deg, hg0_deg, Or.inr hg0_ne, hnonres, fun n ↦
    ⟨(hP n).2, (hP n).1.ne_zero, hP_all n⟩⟩

end HahnBackwardRigidity

section HahnMainTheorems

variable {K : Type*} [Field K] [CharZero K]

private lemma monic_hahnDeriv_seq_eq {q ω : K}
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0)
    {p : ℕ → K[X]} (hp : ∀ n, (p n).natDegree = n ∧ p n ≠ 0) (k n : ℕ) :
    let P : ℕ → K[X] := fun m ↦ C (p m).leadingCoeff⁻¹ * p m
    let Q : ℕ → K[X] := fun m ↦ (hahnDeriv q ω)^[k] (p (m + k))
    monicHahnDerivSeq q ω P k n = C (Q n).leadingCoeff⁻¹ * Q n := by
  intro P Q
  have hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m := fun m ↦
    let hlc := leadingCoeff_ne_zero.mpr (hp m).2
    ⟨by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc],
      by rw [natDegree_C_mul (inv_ne_zero hlc), (hp m).1]⟩
  induction k generalizing n with
  | zero => simp only [monicHahnDerivSeq_zero hq]; rfl
  | succ k ih =>
      have hs := hahnDeriv_monicHahnDerivSeq_succ q ω P k n
      rw [ih (n + 1), hahnDeriv_C_mul, ← Function.iterate_succ_apply' (hahnDeriv q ω) k,
        show n + 1 + k = n + (k + 1) by omega] at hs
      have hQ1_deg := natDegree_hahnDeriv_iterate (q := q) (ω := ω) hq (k + 1)
        (hp (n + (k + 1))).2 (by rw [(hp (n + (k + 1))).1]; omega)
      have hQ1_ne : (hahnDeriv q ω)^[k + 1] (p (n + (k + 1))) ≠ 0 := fun h0 ↦ by
        have hl := hQ1_deg.2; rw [h0, leadingCoeff_zero] at hl
        exact mul_ne_zero (div_ne_zero (qFact_ne_zero hq _) (qFact_ne_zero hq _))
          (leadingCoeff_ne_zero.mpr (hp (n + (k + 1))).2) hl.symm
      have hlc_lhs : (C (qInt q (n + 1)) * monicHahnDerivSeq q ω P (k + 1) n).leadingCoeff =
          qInt q (n + 1) := by
        rw [leadingCoeff_mul, leadingCoeff_C,
          (monic_monicHahnDerivSeq hq ω hP (k + 1) n).1.leadingCoeff, mul_one]
      have hlc_rhs := congrArg leadingCoeff hs
      rw [hlc_lhs, leadingCoeff_mul, leadingCoeff_C] at hlc_rhs
      dsimp only at hlc_rhs hs
      rw [show n + 1 + k = n + (k + 1) by omega, Nat.succ_eq_add_one] at hlc_rhs hs
      have hc_eq : ((hahnDeriv q ω)^[k] (p (n + (k + 1)))).leadingCoeff⁻¹ =
          qInt q (n + 1) * ((hahnDeriv q ω)^[k + 1] (p (n + (k + 1)))).leadingCoeff⁻¹ := by
        rw [← hlc_rhs, mul_assoc, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hQ1_ne), mul_one]
      rw [hc_eq, map_mul, mul_assoc] at hs
      exact (mul_left_cancel₀ (C_ne_zero.mpr (hq (n + 1) (by omega))) hs).symm

omit [CharZero K] in
private lemma isHahnClassicalFamily_scale_equiv {q ω : K} {p P : ℕ → K[X]}
    (hc : ∀ n, ∃ c : K, c ≠ 0 ∧ P n = C c * p n) (hP : IsHahnClassicalFamily q ω P) :
    IsHahnClassicalFamily q ω p := by
  rcases hP with ⟨f, g, hf, hg, hfg, hnonres, hall⟩
  refine ⟨f, g, hf, hg, hfg, hnonres, fun n ↦ ?_⟩
  rcases hall n with ⟨hdeg, hne, heig⟩; rcases hc n with ⟨c, hc0, hPn⟩
  have hc_inv : C c⁻¹ * P n = p n := by
    rw [hPn, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  refine ⟨by rw [← hc_inv, natDegree_C_mul (inv_ne_zero hc0), hdeg],
    fun h0 ↦ hne (by rw [hPn, h0, mul_zero]), ?_⟩
  rw [← hc_inv, hahnDiffOp_C_mul, heig]; ring

/-- **Conjecture 1.2 (Hahn operator case)** (`main.tex:119–122`):
If `(p_n)` and `(D_{q,ω}^k p_{n+k})` (`k ≥ 1`) are orthogonal polynomial sequences with respect to
moment functionals `L₁, L₂` over a field `K` of characteristic zero (`q ≠ 0`, `qInt q m ≠ 0` for
`m ≥ 1`), then `(p_n)` is a Hahn classical polynomial family. -/
theorem conjecture_C2_castillo_mbouna_hahn {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (hahnDeriv q ω)^[k] (p (n + k)))) :
    IsHahnClassicalFamily q ω p := by
  obtain ⟨B, C_rec, hP, _, _, hC, hrec1⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hp
  obtain ⟨B_k, C_k, _, _, _, hCk, hrec2⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hpk
  dsimp only at hP hrec1 hrec2
  let P : ℕ → K[X] := fun n ↦ C (p n).leadingCoeff⁻¹ * p n
  have hQ_eq : ∀ n, monicHahnDerivSeq q ω P k n =
      C ((hahnDeriv q ω)^[k] (p (n + k))).leadingCoeff⁻¹ * (hahnDeriv q ω)^[k] (p (n + k)) :=
    fun n ↦ monic_hahnDeriv_seq_eq hq (fun m ↦ ⟨hp.natDegree_eq m, hp.ne_zero m⟩) k n
  have hrec2' : ∀ m, 1 ≤ m → X * monicHahnDerivSeq q ω P k m =
      monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
        C (C_k m) * monicHahnDerivSeq q ω P k (m - 1) := by
    intro m hm; simp only [hQ_eq]; exact hrec2 m hm
  exact isHahnClassicalFamily_scale_equiv
    (fun n ↦ ⟨(p n).leadingCoeff⁻¹, inv_ne_zero (leadingCoeff_ne_zero.mpr (hp.ne_zero n)), rfl⟩)
    (hahnFamily_of_threeTerm_pair hq0 hq ω hP hrec1 hC hk hrec2' hCk)

/-- **Conjecture 1.1 (Hahn operator case)** (`main.tex:114–117`). -/
theorem conjecture_C1_castillo_mbouna_hahn {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p)
    (hp1 : IsOrthogonalFamily L₂ (fun n ↦ hahnDeriv q ω (p (n + 1)))) :
    IsHahnClassicalFamily q ω p :=
  conjecture_C2_castillo_mbouna_hahn hq0 hq ω (k := 1) le_rfl hp (by simpa using hp1)

/-- **Theorem 1.2 (Hahn operator case)** (`main.tex:146–148`). -/
theorem theorem_L_castillo_mbouna_hahn {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    {k : ℕ} (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (hahnDeriv q ω)^[k] (p (n + k)))) :
    IsHahnClassicalFamily q ω (fun n ↦ (hahnDeriv q ω)^[k - 1] (p (n + (k - 1)))) :=
  (conjecture_C2_castillo_mbouna_hahn hq0 hq ω hk hp hpk).shift hq0 hq ω (k - 1)

/-- **All-shifts Theorem 1.2 (Hahn operator case)** (`main.tex:256`). -/
theorem theorem_L_all_shifts_hahn {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    {k : ℕ} (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (hahnDeriv q ω)^[k] (p (n + k)))) (j : ℕ) :
    IsHahnClassicalFamily q ω (fun n ↦ (hahnDeriv q ω)^[j] (p (n + j))) :=
  (conjecture_C2_castillo_mbouna_hahn hq0 hq ω hk hp hpk).shift hq0 hq ω j

/-- **Conjecture 1.2 (classical derivative `D` case, `(q, ω) = (1, 0)`)** (`main.tex:119–122`). -/
theorem conjecture_C2_castillo_mbouna_deriv {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ}
    (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ derivative^[k] (p (n + k)))) :
    IsClassicalDerivFamily p := by
  rw [← isHahnClassicalFamily_one_zero_iff]
  exact conjecture_C2_castillo_mbouna_hahn (q := (1 : K)) one_ne_zero
    (fun m hm ↦ by rw [qInt_one_left]; exact Nat.cast_ne_zero.mpr (by omega)) 0 hk hp
    (by simpa only [hahnDeriv_one_zero_iterate] using hpk)

/-- **Conjecture 1.1 (classical derivative `D` case)** (`main.tex:114–117`). -/
theorem conjecture_C1_castillo_mbouna_deriv {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p)
    (hp1 : IsOrthogonalFamily L₂ (fun n ↦ derivative (p (n + 1)))) :
    IsClassicalDerivFamily p :=
  conjecture_C2_castillo_mbouna_deriv (k := 1) le_rfl hp (by simpa using hp1)

/-- **Theorem 1.2 (classical derivative `D` case)** (`main.tex:146–148`). -/
theorem theorem_L_castillo_mbouna_deriv {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ}
    (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ derivative^[k] (p (n + k)))) :
    IsClassicalDerivFamily (fun n ↦ derivative^[k - 1] (p (n + (k - 1)))) :=
  (conjecture_C2_castillo_mbouna_deriv hk hp hpk).shift (k - 1)

/-- **All-shifts Theorem 1.2 (classical derivative `D` case)** (`main.tex:256`). -/
theorem theorem_L_all_shifts_deriv {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]} {k : ℕ}
    (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ derivative^[k] (p (n + k)))) (j : ℕ) :
    IsClassicalDerivFamily (fun n ↦ derivative^[j] (p (n + j))) :=
  (conjecture_C2_castillo_mbouna_deriv hk hp hpk).shift j

end HahnMainTheorems

end Papers.arxiv_2202_02637
