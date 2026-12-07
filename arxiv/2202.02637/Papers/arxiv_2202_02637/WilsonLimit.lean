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
public import Papers.arxiv_2202_02637.HahnLimit
public import Papers.arxiv_2202_02637.WilsonCubic
public import Papers.arxiv_2202_02637.WilsonElimination

import Papers.arxiv_2202_02637.EliminationIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Wilson Quadratic-Lattice Limit Theorems (`arXiv:2202.02637v3`)

Completes the backward rigidity, no-resonance elimination, Conjectures 1.1–1.2, Theorem 1.2,
and all-shifts Theorem 1.2 for the division-free Wilson quadratic-lattice difference operator
`wilsonDeriv c` uniformly for all `c : K` (including `c = 0` for the classical derivative
`Polynomial.derivative`, `c = -1` for continuous dual Hahn / Wilson, and `c = 1` for quadratic
Hahn / Racah).
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section WilsonClassicalFamilies

variable {K : Type*} [Field K]

/-- A polynomial sequence `(P_n)` is a *Wilson classical polynomial family* for parameter `c : K`
if it is degree-graded (`natDegree (P n) = n`, `P n ≠ 0`) and solves a fixed nondegenerate,
nonresonant second-order Wilson quadratic-lattice difference equation
`wilsonDiffOp c f g (P n) = C (λ_n) * P n` with `deg f ≤ 2`, `deg g ≤ 1`, and
`∀ m : ℕ, f.coeff 2 * (m : K) + g.coeff 1 ≠ 0`. -/
def IsWilsonClassicalFamily (c : K) (P : ℕ → K[X]) : Prop :=
  ∃ (f g : K[X]), f.natDegree ≤ 2 ∧ g.natDegree ≤ 1 ∧ (f ≠ 0 ∨ g ≠ 0) ∧
    (∀ m : ℕ, f.coeff 2 * (m : K) + g.coeff 1 ≠ 0) ∧
    ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 ∧
      wilsonDiffOp c f g (P n) = C (wilsonEigenval (f.coeff 2) (g.coeff 1) n) * P n

/-- Definitional expansion of `IsWilsonClassicalFamily`. -/
theorem isWilsonClassicalFamily_iff (c : K) (P : ℕ → K[X]) :
    IsWilsonClassicalFamily c P ↔
      ∃ (f g : K[X]), f.natDegree ≤ 2 ∧ g.natDegree ≤ 1 ∧ (f ≠ 0 ∨ g ≠ 0) ∧
        (∀ m : ℕ, f.coeff 2 * (m : K) + g.coeff 1 ≠ 0) ∧
        ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 ∧
          wilsonDiffOp c f g (P n) = C (wilsonEigenval (f.coeff 2) (g.coeff 1) n) * P n :=
  Iff.rfl

/-- At `c = 0`, `IsWilsonClassicalFamily (0 : K) P` coincides identically with
`IsClassicalDerivFamily P` (`Polynomial.derivative` ODE). -/
theorem isWilsonClassicalFamily_zero_iff (P : ℕ → K[X]) :
    IsWilsonClassicalFamily (0 : K) P ↔ IsClassicalDerivFamily P := by
  simp only [isWilsonClassicalFamily_iff, isClassicalDerivFamily_iff, wilsonDiffOp_zero_eq,
    wilsonEigenval_def]

private lemma wilsonEigenval_shift_add' (a2 b1 : K) (s n : ℕ) :
    wilsonEigenval a2 ((2 * s : K) * a2 + b1) n + wilsonEigenval a2 b1 s =
      wilsonEigenval a2 b1 (n + s) := by
  simp only [wilsonEigenval_def]; push_cast; ring

private lemma natDegree_wilsonDeriv_iterate_ne [CharZero K] (c : K) :
    ∀ (j : ℕ) {p : K[X]}, p ≠ 0 → j ≤ p.natDegree →
      ((wilsonDeriv c)^[j] p).natDegree = p.natDegree - j ∧ (wilsonDeriv c)^[j] p ≠ 0
  | 0, _, hp0, _ => by simp [hp0]
  | j + 1, p, hp0, hle => by
      have ih := natDegree_wilsonDeriv_iterate_ne c j hp0 (by omega)
      rw [Function.iterate_succ_apply']
      have hp1 : 1 ≤ ((wilsonDeriv c)^[j] p).natDegree := by omega
      have h1 := (natDegree_wilsonDeriv c hp1).1
      have h2 := wilsonDeriv_ne_zero c hp1
      exact ⟨by rw [h1, ih.1]; omega, h2⟩

/-- Shift invariance of `IsWilsonClassicalFamily`: if `(P_n)` is a Wilson classical family for `c`,
then `(D_c^j P_{n+j})_{n ≥ 0}` is a Wilson classical family for `c` for every `j : ℕ`. -/
theorem IsWilsonClassicalFamily.shift [CharZero K] (c : K) {P : ℕ → K[X]}
    (hP : IsWilsonClassicalFamily c P) (j : ℕ) :
    IsWilsonClassicalFamily c (fun n ↦ (wilsonDeriv c)^[j] (P (n + j))) := by
  obtain ⟨f, g, hf, hg, _, hnonres, hdeg⟩ := hP
  refine ⟨((wilsonStepFG c)^[j] (f, g)).1, ((wilsonStepFG c)^[j] (f, g)).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (wilsonStepFG_iterate_coeffs c j hf hg).1
  · exact (wilsonStepFG_iterate_coeffs c j hf hg).2.1
  · refine Or.inr ?_
    intro h0
    have hc := (wilsonStepFG_iterate_coeffs c j hf hg).2.2.2
    rw [h0, coeff_zero] at hc
    have hbad := hnonres (2 * j)
    rw [show (2 * j : K) * f.coeff 2 = f.coeff 2 * ((2 * j : ℕ) : K) by push_cast; ring] at hc
    exact hbad hc.symm
  · intro m
    obtain ⟨_, _, hc2, hc1⟩ := wilsonStepFG_iterate_coeffs c j hf hg
    rw [hc2, hc1]
    have heq : f.coeff 2 * (m : K) + ((2 * j : K) * f.coeff 2 + g.coeff 1) =
        f.coeff 2 * ((m + 2 * j : ℕ) : K) + g.coeff 1 := by push_cast; ring
    rw [heq]
    exact hnonres (m + 2 * j)
  · intro n
    obtain ⟨hn_deg, hn_ne, hn_eq⟩ := hdeg (n + j)
    have hnd := natDegree_wilsonDeriv_iterate_ne c j hn_ne (by rw [hn_deg]; omega)
    refine ⟨by rw [hnd.1, hn_deg, Nat.add_sub_cancel], hnd.2, ?_⟩
    have hint := wilsonDeriv_iterate_wilsonDiffOp c j hf hg (P (n + j))
    rw [hn_eq, wilsonDeriv_C_mul_iterate] at hint
    obtain ⟨_, _, hc2, hc1⟩ := wilsonStepFG_iterate_coeffs c j hf hg
    have hev := wilsonEigenval_shift_add' (f.coeff 2) (g.coeff 1) j n
    rw [hc2, hc1]
    have hsub : C (wilsonEigenval (f.coeff 2) ((2 * j : K) * f.coeff 2 + g.coeff 1) n) *
          (wilsonDeriv c)^[j] (P (n + j)) =
        C (wilsonEigenval (f.coeff 2) (g.coeff 1) (n + j)) * (wilsonDeriv c)^[j] (P (n + j)) -
          C (wilsonEigenval (f.coeff 2) (g.coeff 1) j) * (wilsonDeriv c)^[j] (P (n + j)) := by
      rw [← sub_mul, ← map_sub]
      congr 2; linear_combination hev
    rw [hsub]
    linear_combination -hint

end WilsonClassicalFamilies

section WilsonBackwardRigidity

variable {K : Type*} [Field K] [CharZero K]

private lemma wilsonEigenval_ne_of_tail {a2 b1 : K} {M : ℕ}
    (hM : ∀ t : ℕ, M < t → a2 * (t : K) + b1 ≠ 0)
    {j k : ℕ} (hjk : j ≠ k) (hsum : M + 1 < j + k) :
    wilsonEigenval a2 b1 j ≠ wilsonEigenval a2 b1 k := by
  rcases le_total j k with hle | hle
  · refine fun heq ↦ ?_
    have hsub := wilsonEigenval_sub a2 b1 hle
    rw [heq, sub_self] at hsub
    have hkj : (k : K) - (j : K) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
    have hlin : a2 * ((j : K) + (k : K) - 1) + b1 ≠ 0 := by
      have hcast : (j : K) + (k : K) - 1 = ((j + k - 1 : ℕ) : K) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      exact hM (j + k - 1) (by omega)
    exact mul_ne_zero hkj hlin hsub.symm
  · refine fun heq ↦ ?_
    have hsub := wilsonEigenval_sub a2 b1 hle
    rw [heq, sub_self] at hsub
    have hjk' : (j : K) - (k : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    have hlin : a2 * ((k : K) + (j : K) - 1) + b1 ≠ 0 := by
      have hcast : (k : K) + (j : K) - 1 = ((j + k - 1 : ℕ) : K) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcast]
      exact hM (j + k - 1) (by omega)
    exact mul_ne_zero hjk' hlin hsub.symm

private noncomputable def wilsonLpOp (c : K) (f g : K[X]) (k : ℕ) : K[X] →ₗ[K] K[X] :=
  wilsonDiffOp c f g - LinearMap.mulLeft K (C (wilsonEigenval (f.coeff 2) (g.coeff 1) k))

omit [CharZero K] in
private lemma wilsonLpOp_apply (c : K) (f g : K[X]) (k : ℕ) (p : K[X]) :
    wilsonLpOp c f g k p =
      wilsonDiffOp c f g p - C (wilsonEigenval (f.coeff 2) (g.coeff 1) k) * p := rfl

omit [CharZero K] in
private lemma wilsonLpOp_C_mul (c : K) (f g : K[X]) (k : ℕ) (s : K) (p : K[X]) :
    wilsonLpOp c f g k (C s * p) = C s * wilsonLpOp c f g k p := by
  simp only [wilsonLpOp_apply, wilsonDiffOp_C_mul]; ring

omit [CharZero K] in
private lemma wilsonLpOp_comm (c : K) (f g : K[X]) (j k : ℕ) (p : K[X]) :
    wilsonLpOp c f g j (wilsonLpOp c f g k p) =
      wilsonLpOp c f g k (wilsonLpOp c f g j p) := by
  simp only [wilsonLpOp_apply, map_sub, wilsonDiffOp_C_mul]; ring

omit [CharZero K] in
private lemma wilsonLpOp_natDegree_le (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) (k : ℕ) (p : K[X]) :
    (wilsonLpOp c f g k p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans
    (max_le (natDegree_wilsonDiffOp_le c hf hg p) (natDegree_C_mul_le _ _))

private lemma wilsonLpOp_inj (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1)
    {k b : ℕ} {p : K[X]} (hp : p.natDegree ≤ b)
    (hdist : ∀ j ≤ b, wilsonEigenval (f.coeff 2) (g.coeff 1) j ≠
      wilsonEigenval (f.coeff 2) (g.coeff 1) k)
    (hp0 : wilsonLpOp c f g k p = 0) : p = 0 := by
  by_contra hp_ne
  have hpeq : wilsonDiffOp c f g p = C (wilsonEigenval (f.coeff 2) (g.coeff 1) k) * p :=
    sub_eq_zero.mp hp0
  have htop := coeff_wilsonDiffOp_eq c hf hg (p := p) (n := p.natDegree) le_rfl
  rw [hpeq, coeff_C_mul] at htop
  exact hdist p.natDegree hp (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp_ne) htop.symm)

private lemma wilsonLpOp_surj_deg_lt (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) {m d : ℕ}
    (hdist : ∀ j < d, wilsonEigenval (f.coeff 2) (g.coeff 1) j ≠
      wilsonEigenval (f.coeff 2) (g.coeff 1) m) :
    ∀ {u : K[X]}, (u = 0 ∨ u.natDegree < d) →
      ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < d) ∧ wilsonLpOp c f g m δ = u := by
  suffices h : ∀ (b : ℕ), b ≤ d → ∀ {u : K[X]}, (u = 0 ∨ u.natDegree < b) →
      ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < b) ∧ wilsonLpOp c f g m δ = u from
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
          have hne : wilsonEigenval (f.coeff 2) (g.coeff 1) b -
              wilsonEigenval (f.coeff 2) (g.coeff 1) m ≠ 0 :=
            sub_ne_zero.mpr (hdist b (by omega))
          let s : K := u.coeff b /
            (wilsonEigenval (f.coeff 2) (g.coeff 1) b -
              wilsonEigenval (f.coeff 2) (g.coeff 1) m)
          let u' : K[X] := u - wilsonLpOp c f g m (C s * X ^ b)
          have hu'_deg : u' = 0 ∨ u'.natDegree < b := by
            by_cases hu'0 : u' = 0
            · exact Or.inl hu'0
            · refine Or.inr (lt_of_le_of_ne ?_ ?_)
              · exact (natDegree_sub_le _ _).trans (max_le hdeg.le
                  ((wilsonLpOp_natDegree_le c hf hg m _).trans
                    ((natDegree_C_mul_le _ _).trans (by simp))))
              · intro heq
                have hlc := leadingCoeff_ne_zero.mpr hu'0
                rw [leadingCoeff, heq] at hlc
                apply hlc
                have htop := coeff_wilsonDiffOp_eq c hf hg (p := (X ^ b : K[X])) (n := b)
                  (natDegree_X_pow b).le
                simp only [coeff_X_pow_self, mul_one] at htop
                have hu'_rw : u' = u - C s * wilsonLpOp c f g m (X ^ b) := by
                  dsimp only [u']; rw [wilsonLpOp_C_mul]
                rw [hu'_rw, wilsonLpOp_apply, coeff_sub, coeff_C_mul, coeff_sub, coeff_C_mul,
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

private lemma wilsonDiffOp_tail_of_wilsonDeriv_iter (c : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {M N d : ℕ} (hM : ∀ t : ℕ, M < t → f.coeff 2 * (t : K) + g.coeff 1 ≠ 0)
    (hiter : ∀ m, N ≤ m → (wilsonDeriv c)^[d] (wilsonLpOp c f g m (P m)) = 0) :
    ∃ N₀ : ℕ, ∀ m, N₀ ≤ m →
      wilsonDiffOp c f g (P m) = C (wilsonEigenval (f.coeff 2) (g.coeff 1) m) * P m := by
  classical
  let a2 := f.coeff 2; let b1 := g.coeff 1
  let lam := wilsonEigenval a2 b1
  let N₁ : ℕ := max N (max (M + 4) (d + 4))
  have hex_δ : ∀ m, N₁ ≤ m → ∃ δ : K[X], (δ = 0 ∨ δ.natDegree < d) ∧
      wilsonLpOp c f g m δ = wilsonLpOp c f g m (P m) := fun m hm ↦ by
    have hlt := wilsonDeriv_iterate_eq_zero_imp_deg_lt c d (hiter m (by omega))
    exact wilsonLpOp_surj_deg_lt c hf hg
      (fun j hj ↦ wilsonEigenval_ne_of_tail hM (by omega) (by omega)) hlt
  let δ : ℕ → K[X] := fun m ↦ if h : N₁ ≤ m then (hex_δ m h).choose else 0
  have hδ_deg : ∀ m, N₁ ≤ m → δ m = 0 ∨ (δ m).natDegree < d := fun m hm ↦ by
    have hs := (hex_δ m hm).choose_spec.1; simpa only [δ, hm, ↓reduceDIte] using hs
  have hδ_eq : ∀ m, N₁ ≤ m → wilsonLpOp c f g m (δ m) = wilsonLpOp c f g m (P m) :=
    fun m hm ↦ by
      have hs := (hex_δ m hm).choose_spec.2; simpa only [δ, hm, ↓reduceDIte] using hs
  let H : ℕ → K[X] := fun m ↦ P m - δ m
  have hH_eig : ∀ m, N₁ ≤ m → wilsonDiffOp c f g (H m) = C (lam m) * H m := fun m hm ↦ by
    apply sub_eq_zero.mp
    change wilsonLpOp c f g m (P m - δ m) = 0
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
    have hcub := wilsonDiffOp_cubic_eigenpoly c hf hg (by omega : 1 ≤ m) (hH_eig m hm0)
    dsimp only at hcub
    let a1 := f.coeff 1; let b0 := g.coeff 0
    let c1 := 2 * c
    let c4 := 2 * a1 - c * b1
    let c6 := (b1 - 2 * a2) * b0
    have hne1 : lam m - lam (m - 1) ≠ 0 :=
      sub_ne_zero.mpr (wilsonEigenval_ne_of_tail hM (by omega) (by omega))
    have hne2 : lam m - lam (m + 1) ≠ 0 :=
      sub_ne_zero.mpr (wilsonEigenval_ne_of_tail hM (by omega) (by omega))
    let b : K := (c1 * (lam m) ^ 2 + c4 * lam m + c6) /
      ((lam m - lam (m - 1)) * (lam m - lam (m + 1)))
    let p : K[X] := X * H m - H (m + 1) - C b * H m
    have hLp_H : ∀ k j, N₁ ≤ j → wilsonLpOp c f g k (H j) = C (lam j - lam k) * H j :=
      fun k j hj ↦ by rw [wilsonLpOp_apply, hH_eig j hj, map_sub]; ring
    have hLpp : wilsonLpOp c f g (m + 1) (wilsonLpOp c f g (m - 1) p) = 0 := by
      simp only [p, map_sub, wilsonLpOp_C_mul, wilsonLpOp_comm c f g (m + 1) (m - 1) (H (m + 1))]
      have h1 : wilsonLpOp c f g (m + 1) (H (m + 1)) = 0 := sub_eq_zero.mpr (hH_eig (m + 1) hmp)
      rw [h1, map_zero, sub_zero, hLp_H (m - 1) m hm0, wilsonLpOp_C_mul, hLp_H (m + 1) m hm0]
      change wilsonLpOp c f g (m + 1) (wilsonLpOp c f g (m - 1) (X * H m)) - _ = 0
      rw [show wilsonLpOp c f g (m + 1) (wilsonLpOp c f g (m - 1) (X * H m)) =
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
    have hLm1 : wilsonLpOp c f g (m - 1) p = 0 :=
      wilsonLpOp_inj c hf hg ((wilsonLpOp_natDegree_le c hf hg _ _).trans hp_deg)
        (fun j hj ↦ wilsonEigenval_ne_of_tail hM (by omega) (by omega)) hLpp
    have hp_deg' : p.natDegree ≤ m - 1 := by
      by_contra hgt; push Not at hgt
      have hpd : p.natDegree = m := le_antisymm hp_deg (by omega)
      have htop := coeff_wilsonDiffOp_eq c hf hg (p := p) (n := m) hpd.le
      have hpeq : wilsonDiffOp c f g p = C (lam (m - 1)) * p := sub_eq_zero.mp hLm1
      rw [hpeq, coeff_C_mul] at htop
      have hlc : p.coeff m ≠ 0 := by
        have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hpd; omega
        have h := leadingCoeff_ne_zero.mpr hp_ne
        rwa [leadingCoeff, hpd] at h
      exact hne1 (sub_eq_zero.mpr (mul_right_cancel₀ hlc htop.symm))
    let q : K := p.coeff (m - 1)
    have hp_eq : p = C q * H (m - 1) := by
      apply sub_eq_zero.mp
      have hd_lt : (p - C q * H (m - 1)).natDegree ≤ m - 2 := by
        by_cases h0 : p - C q * H (m - 1) = 0
        · simp [h0]
        · have hle : (p - C q * H (m - 1)).natDegree ≤ m - 1 :=
            (natDegree_sub_le _ _).trans (max_le hp_deg'
              ((natDegree_C_mul_le _ _).trans (hH_monic (m - 1) hmm).2.le))
          have hne_deg : (p - C q * H (m - 1)).natDegree ≠ m - 1 := fun heq ↦ by
            have hlc := leadingCoeff_ne_zero.mpr h0
            rw [leadingCoeff, heq] at hlc
            apply hlc
            have hHc : (H (m - 1)).coeff (m - 1) = 1 := by
              simpa [(hH_monic (m - 1) hmm).2] using (hH_monic (m - 1) hmm).1.coeff_natDegree
            rw [coeff_sub, coeff_C_mul, hHc, mul_one, sub_self]
          omega
      exact wilsonLpOp_inj c hf hg hd_lt
        (fun j hj ↦ wilsonEigenval_ne_of_tail hM (j := j) (k := m - 1)
          (by omega) (by omega)) (by
          rw [map_sub, wilsonLpOp_C_mul, hLm1, wilsonLpOp_apply,
            sub_eq_zero.mpr (hH_eig (m - 1) hmm), mul_zero, sub_zero])
    have hH_rec : X * H m = H (m + 1) + C b * H m + C q * H (m - 1) := by
      dsimp only [p] at hp_eq; linear_combination hp_eq
    have hdiff : C (b - B m) * P m + C (q - C_rec m) * P (m - 1) =
        -X * δ m + δ (m + 1) + C b * δ m + C q * δ (m - 1) := by
      have hr1 := hrec1 m (by omega)
      dsimp only [H] at hH_rec
      simp only [map_sub]
      linear_combination hr1 - hH_rec
    have hdeg_rhs : (-X * δ m + δ (m + 1) + C b * δ m + C q * δ (m - 1)).natDegree ≤ d := by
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
      have h4 : (C q * δ (m - 1)).natDegree ≤ d :=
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
    have hcC : q = C_rec m := by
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

private lemma wilsonDiffOp_downward_step (c : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hPn : wilsonDiffOp c f g (P n) = C (wilsonEigenval (f.coeff 2) (g.coeff 1) n) * P n)
    (hPnp1 : wilsonDiffOp c f g (P (n + 1)) =
      C (wilsonEigenval (f.coeff 2) (g.coeff 1) (n + 1)) * P (n + 1))
    (hdist : ∀ j ≤ n - 1, wilsonEigenval (f.coeff 2) (g.coeff 1) j ≠
      wilsonEigenval (f.coeff 2) (g.coeff 1) (n + 1)) :
    wilsonDiffOp c f g (P (n - 1)) =
      C (wilsonEigenval (f.coeff 2) (g.coeff 1) (n - 1)) * P (n - 1) := by
  have hcub := wilsonDiffOp_cubic_eigenpoly c hf hg hn hPn
  dsimp only at hcub
  let a2 := f.coeff 2; let a1 := f.coeff 1; let b1 := g.coeff 1; let b0 := g.coeff 0
  let c1 := 2 * c
  let c4 := 2 * a1 - c * b1
  let c6 := (b1 - 2 * a2) * b0
  let lam := wilsonEigenval a2 b1
  have hLp_n : ∀ k, wilsonLpOp c f g k (P n) = C (lam n - lam k) * P n := fun k ↦ by
    rw [wilsonLpOp_apply, hPn, map_sub]; ring
  have h1 : wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) (P (n + 1))) = 0 := by
    rw [wilsonLpOp_comm,
      show wilsonLpOp c f g (n + 1) (P (n + 1)) = 0 from sub_eq_zero.mpr hPnp1, map_zero]
  have hrec_lp := congrArg (fun u ↦ wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) u))
    (hrec1 n hn)
  simp only [map_add, wilsonLpOp_C_mul, h1, zero_add, hLp_n] at hrec_lp
  have heq : C (C_rec n) * wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) (P (n - 1))) =
      C ((c1 * (lam n) ^ 2 + c4 * lam n + c6) -
        B n * (lam n - lam (n - 1)) * (lam n - lam (n + 1))) * P n := by
    change wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) (X * P n)) = _ at hrec_lp
    rw [show wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) (X * P n)) =
        C (c1 * (lam n) ^ 2 + c4 * lam n + c6) * P n from hcub] at hrec_lp
    simp only [map_sub, map_mul] at hrec_lp ⊢
    linear_combination -hrec_lp
  have hdeg_lhs : (C (C_rec n) *
      wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) (P (n - 1)))).natDegree ≤ n - 1 :=
    (natDegree_C_mul_le _ _).trans ((wilsonLpOp_natDegree_le c hf hg _ _).trans
      ((wilsonLpOp_natDegree_le c hf hg _ _).trans (hP (n - 1)).2.le))
  have hB_eq : B n * (lam n - lam (n - 1)) * (lam n - lam (n + 1)) =
      c1 * (lam n) ^ 2 + c4 * lam n + c6 := by
    apply eq_of_sub_eq_zero; symm
    have hc := congrArg (·.coeff n) heq
    have hPn_c : (P n).coeff n = 1 := by simpa [(hP n).2] using (hP n).1.coeff_natDegree
    rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < n), coeff_C_mul, hPn_c, mul_one] at hc
    linear_combination -hc
  rw [hB_eq, sub_self, map_zero, zero_mul] at heq
  have hL2 : wilsonLpOp c f g (n + 1) (wilsonLpOp c f g (n - 1) (P (n - 1))) = 0 :=
    (mul_eq_zero.mp heq).resolve_left (C_ne_zero.mpr (hC n hn))
  exact sub_eq_zero.mp (wilsonLpOp_inj c hf hg
    ((wilsonLpOp_natDegree_le c hf hg _ _).trans (hP (n - 1)).2.le) hdist hL2)

private lemma wilsonEigenpoly_two_coeffs (c : K) {F G : K[X]} (hF : F.natDegree ≤ 2)
    (hG : G.natDegree ≤ 1) (h1 : F.coeff 2 + G.coeff 1 ≠ 0)
    (h2 : 2 * F.coeff 2 + G.coeff 1 ≠ 0) {Q : K[X]} (hQm : Q.Monic) (hQd : Q.natDegree = 2)
    (hQe : wilsonDiffOp c F G Q = C (wilsonEigenval (F.coeff 2) (G.coeff 1) 2) * Q) :
    let a2 := F.coeff 2; let a1 := F.coeff 1; let a0 := F.coeff 0
    let b1 := G.coeff 1; let b0 := G.coeff 0
    let lam2 := wilsonEigenval a2 b1 2
    let c1 := (2 * a1 + c * b1 + 2 * b0) / (lam2 - b1)
    let c0 := (2 * a0 + b0 * (c + c1)) / lam2
    Q = X ^ 2 + C c1 * X + C c0 := by
  intro a2 a1 a0 b1 b0 lam2 c1 c0
  have hquad : ∀ p : K[X], p.natDegree ≤ 2 →
      p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := fun p hp ↦ by
    have hs := as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [pow_zero, pow_one, mul_one] at hs; linear_combination hs
  have hQ_eq : Q = X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 0) := by
    have h := hquad Q (by omega)
    rwa [show Q.coeff 2 = 1 by simpa [hQd] using hQm.coeff_natDegree, map_one, one_mul] at h
  have hF_eq : F = C a2 * X ^ 2 + C a1 * X + C a0 := hquad F hF
  have hG_eq : G = C b1 * X + C b0 := by
    have hs := as_sum_range_C_mul_X_pow' G (by omega : G.natDegree < 2)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [pow_zero, pow_one, mul_one] at hs; linear_combination hs
  have hDX2 : wilsonDeriv c (X ^ 2) = C 2 * X + C (c / 2) := by
    rw [wilsonDeriv_X_pow, Finset.sum_range_one]
    simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one]
    rw [show Nat.choose 2 1 = 2 by decide]
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    apply Polynomial.funext; intro x
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    push_cast; ring
  have hDQ : wilsonDeriv c Q = C 2 * X + C (c / 2 + Q.coeff 1) := by
    conv_lhs => rw [hQ_eq]
    rw [map_add, map_add, wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero, hDX2]
    simp only [map_add]; ring
  have hD2Q : (wilsonDeriv c)^[2] Q = C 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hDQ, map_add, wilsonDeriv_C_mul,
      wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero]
  have hSDQ : wilsonAvg c (wilsonDeriv c Q) = C 2 * X + C (c + Q.coeff 1) := by
    rw [hDQ, map_add, wilsonAvg_C_mul, wilsonAvg_X, wilsonAvg_C]
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    apply Polynomial.funext; intro x
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  conv_lhs at hQe => rw [wilsonDiffOp_apply, hD2Q, hSDQ, hF_eq, hG_eq]
  conv_rhs at hQe => rw [hQ_eq]
  have hpoly_l :
      (C a2 * X ^ 2 + C a1 * X + C a0) * C 2 +
        (C b1 * X + C b0) * (C 2 * X + C (c + Q.coeff 1)) =
      C (2 * (a2 + b1)) * X ^ 2 + C (2 * a1 + b1 * (c + Q.coeff 1) + 2 * b0) * X +
        C (2 * a0 + b0 * (c + Q.coeff 1)) := by
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    apply Polynomial.funext; intro x
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hpoly_r :
      C lam2 * (X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 0)) =
      C lam2 * X ^ 2 + C (lam2 * Q.coeff 1) * X + C (lam2 * Q.coeff 0) := by
    simp only [map_mul]; ring
  rw [hpoly_l, hpoly_r] at hQe
  have hlam2_eq : lam2 = 2 * (a2 + b1) := by
    dsimp only [lam2]; rw [wilsonEigenval_def]; push_cast; ring
  have hlam2_ne : lam2 ≠ 0 := by rw [hlam2_eq]; exact mul_ne_zero two_ne_zero h1
  have hden_ne : lam2 - b1 ≠ 0 := by
    have heq : lam2 - b1 = 2 * a2 + b1 := by rw [hlam2_eq]; ring
    rw [heq]; exact h2
  have hc1_eq : Q.coeff 1 = c1 := by
    have hc := congrArg (·.coeff 1) hQe
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, zero_add, one_ne_zero, mul_one, add_zero] at hc
    exact eq_div_of_mul_eq hden_ne (by linear_combination -hc)
  have hc0_eq : Q.coeff 0 = c0 := by
    have hc := congrArg (·.coeff 0) hQe
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, zero_add, one_ne_zero] at hc
    rw [hc1_eq] at hc; exact eq_div_of_mul_eq hlam2_ne (by linear_combination -hc)
  rw [hQ_eq, hc1_eq, hc0_eq]

private lemma wilson_noRes_C_zero (c m a2 a1 a0 b0 : K) (ha2 : a2 ≠ 0) (hm1 : m + 1 ≠ 0)
    (hm2 : m + 2 ≠ 0) (hm3 : m + 3 ≠ 0) (hm4 : m + 4 ≠ 0) :
    let A1'' := a1
    let A0'' := a0 + c * m / 2 * b0 + c * m ^ 2 / 4 * a1 - c ^ 2 * m ^ 4 / 16 * a2
    let B1'' := m * a2
    let B0'' := b0 + m * a1 - c * m ^ 3 / 4 * a2
    let A1' := a1 + 3 / 2 * c * (m + 1) * a2
    let A0' := a0 + c * (m + 1) / 2 * b0 + c * (m + 1) ^ 2 / 4 * a1 -
      c ^ 2 * (m + 1) ^ 3 * m / 8 * a2 + c ^ 2 * (m + 1) ^ 4 / 16 * a2
    let B1' := (m + 2) * a2
    let B0' := b0 + (m + 1) * a1 + c * (m + 1) ^ 2 / 4 * (2 - m) * a2
    let lam2'' := 2 * (m + 1) * a2
    let lam2' := 2 * (m + 3) * a2
    let c1'' := (2 * A1'' + c * B1'' + 2 * B0'') / (lam2'' - B1'')
    let c0'' := (2 * A0'' + B0'' * (c + c1'')) / lam2''
    let c1' := (2 * A1' + c * B1' + 2 * B0') / (lam2' - B1')
    let c0' := (2 * A0' + B0' * (c + c1')) / lam2'
    let c10 := c / 4 + c1'' / 2
    let B := (m + 1) / 2 * (3 / 2 * c + c1'') + c10 + (m + 1) ^ 2 * c / 4 - (m + 3) / 2 * c1'
    (m + 1) / 2 * (c ^ 2 / 16 + c / 4 * c1'' + c0'') + (m + 1) ^ 2 * c / 4 * c10 -
      (m + 3) / 2 * c0' - B * c10 = 0 := by
  intro A1'' A0'' B1'' B0'' A1' A0' B1' B0' lam2'' lam2' c1'' c0'' c1' c0' c10 B
  have hd1 : lam2'' - B1'' = (m + 2) * a2 := by dsimp only [lam2'', B1'']; ring
  have hd2 : lam2' - B1' = (m + 4) * a2 := by dsimp only [lam2', B1']; ring
  dsimp only [B, c10, c0'', c0', c1'', c1']
  rw [hd1, hd2]
  dsimp only [lam2'', lam2', A1'', A0'', B1'', B0'', A1', A0', B1', B0']
  field_simp [ha2, hm1, hm2, hm3, hm4]
  ring

private lemma no_resonance_wilson_of_threeTerm (c : K) {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {f g : K[X]} (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {M N₀ : ℕ}
    (hM : ∀ t : ℕ, M < t → f.coeff 2 * (t : K) + g.coeff 1 ≠ 0)
    (hP_tail : ∀ m, N₀ ≤ m →
      wilsonDiffOp c f g (P m) = C (wilsonEigenval (f.coeff 2) (g.coeff 1) m) * P m) :
    ∀ m : ℕ, f.coeff 2 * (m : K) + g.coeff 1 ≠ 0 := by
  classical
  let a2 := f.coeff 2; let b1 := g.coeff 1
  by_contra hres; push Not at hres
  have hS_ne : ((Finset.range (M + 1)).filter (fun m : ℕ ↦ a2 * (m : K) + b1 = 0)).Nonempty := by
    rcases hres with ⟨m, hm⟩
    have hm_le : m ≤ M := by by_contra hgt; push Not at hgt; exact hM m hgt hm
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
  set m0 : ℕ :=
    ((Finset.range (M + 1)).filter (fun m : ℕ ↦ a2 * (m : K) + b1 = 0)).max' hS_ne
  have hm0_eq : a2 * (m0 : K) + b1 = 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hm0_gt : ∀ t : ℕ, m0 < t → a2 * (t : K) + b1 ≠ 0 := fun t ht heq ↦ by
    by_cases htM : t ≤ M
    · have hle : t ≤ m0 := Finset.le_max' _ t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
      omega
    · exact hM t (by omega) heq
  have hP_ge : ∀ m, m0 + 1 ≤ m →
      wilsonDiffOp c f g (P m) = C (wilsonEigenval a2 b1 m) * P m := by
    intro m hm
    have hdown : ∀ d : ℕ, m0 + 1 ≤ N₀ - d →
        ∀ n, N₀ - d ≤ n → wilsonDiffOp c f g (P n) = C (wilsonEigenval a2 b1 n) * P n := by
      intro d
      induction d with
      | zero => intro _ n hn; exact hP_tail n (by omega)
      | succ d ih =>
          intro hle n hn
          by_cases hge : N₀ - d ≤ n
          · exact ih (by omega) n hge
          · have hneq : n = N₀ - (d + 1) := by omega
            subst hneq
            have hstep := wilsonDiffOp_downward_step c hf hg hP hrec1 hC (n := N₀ - d)
              (by omega) (ih (by omega) (N₀ - d) le_rfl) (ih (by omega) (N₀ - d + 1) (by omega))
              (fun j hj ↦ wilsonEigenval_ne_of_tail hm0_gt (by omega) (by omega))
            simpa only [show N₀ - d - 1 = N₀ - (d + 1) by omega] using hstep
    by_cases hge : N₀ ≤ m
    · exact hP_tail m hge
    · exact hdown (N₀ - m) (by omega) m (by omega)
  rcases Nat.eq_zero_or_pos m0 with hm0_zero | hm0_pos
  · rw [hm0_zero] at hm0_eq hm0_gt hP_ge; rw [Nat.cast_zero, mul_zero, zero_add] at hm0_eq
    have hP1 := hP_ge 1 le_rfl
    have hev1 : wilsonEigenval a2 b1 1 = 0 := by rw [wilsonEigenval_one, hm0_eq]
    rw [hev1, map_zero, zero_mul] at hP1
    have hP1_eq : P 1 = X + C ((P 1).coeff 0) := by
      have hs := as_sum_range_C_mul_X_pow' (P 1) (show (P 1).natDegree < 2 by rw [(hP 1).2]; omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
      have hP1c : (P 1).coeff 1 = 1 := by simpa [(hP 1).2] using (hP 1).1.coeff_natDegree
      simp only [pow_zero, pow_one, mul_one, hP1c, map_one, one_mul] at hs; linear_combination hs
    have hDP1 : wilsonDeriv c (P 1) = 1 := by
      rw [hP1_eq, map_add, wilsonDeriv_X, wilsonDeriv_C, add_zero]
    have hD2P1 : (wilsonDeriv c)^[2] (P 1) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hDP1, wilsonDeriv_one]
    have hg0 : g = 0 := by
      simpa [wilsonDiffOp_apply, hD2P1, hDP1] using hP1
    have hP2 := hP_ge 2 (by omega)
    have hP3 := hP_ge 3 (by omega)
    rw [wilsonDiffOp_apply, hg0, zero_mul, add_zero] at hP2 hP3
    have hD2P2 : (wilsonDeriv c)^[2] (P 2) = C 2 := by
      have hdeg := natDegree_wilsonDeriv c (by rw [(hP 2).2]; decide : 1 ≤ (P 2).natDegree)
      rw [(hP 2).2, (hP 2).1.leadingCoeff, mul_one] at hdeg
      have hdeg1 : (wilsonDeriv c (P 2)).natDegree = 1 := by omega
      have hDP2_eq : wilsonDeriv c (P 2) = C 2 * X + C ((wilsonDeriv c (P 2)).coeff 0) := by
        have hs := as_sum_range_C_mul_X_pow' (wilsonDeriv c (P 2)) (n := 2) (by rw [hdeg1]; omega)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
        have hlc : (wilsonDeriv c (P 2)).coeff 1 = 2 := by
          have := hdeg.2; rw [leadingCoeff, hdeg1] at this; simpa using this
        simp only [pow_zero, pow_one, mul_one, hlc] at hs; linear_combination hs
      rw [Function.iterate_succ_apply', Function.iterate_one, hDP2_eq, map_add,
        wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero]
    rw [hD2P2] at hP2
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have hf_eq : f = C (wilsonEigenval a2 b1 2 / 2) * P 2 := by
      apply mul_right_cancel₀ (C_ne_zero.mpr h2ne)
      rw [hP2, mul_right_comm, ← map_mul, div_mul_cancel₀ _ h2ne]
    have hev3 : wilsonEigenval a2 b1 3 ≠ 0 := by
      have h := wilsonEigenval_ne_of_tail hm0_gt (j := 3) (k := 0) (by omega) (by omega)
      rwa [wilsonEigenval_zero] at h
    have hdvd : P 2 ∣ P 3 := by
      refine ⟨C ((wilsonEigenval a2 b1 3)⁻¹ * (wilsonEigenval a2 b1 2 / 2)) *
        (wilsonDeriv c)^[2] (P 3), ?_⟩
      apply mul_left_cancel₀ (C_ne_zero.mpr hev3)
      rw [← hP3, hf_eq]
      have hmul_c : wilsonEigenval a2 b1 3 *
          ((wilsonEigenval a2 b1 3)⁻¹ * (wilsonEigenval a2 b1 2 / 2)) =
          wilsonEigenval a2 b1 2 / 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hev3, one_mul]
      rw [mul_left_comm (C (wilsonEigenval a2 b1 3)) (P 2),
        ← mul_assoc (C (wilsonEigenval a2 b1 3)), ← map_mul, hmul_c]
      ring
    have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP 0).1 (hP 0).2
    have hcop := coprime_consecutive_of_threeTerm hP0 hC hrec1 2
    have hdeg0 := natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd hdvd)
    rw [(hP 2).2] at hdeg0; omega
  · have ha2_ne : a2 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hm0_eq
      exact hm0_gt (m0 + 1) (by omega) (by rw [h0, zero_mul, zero_add, hm0_eq])
    have hb1_eq : b1 = -(m0 : K) * a2 := by linear_combination hm0_eq
    have h_exact1 := wilsonStepFG_iterate_exact c m0 hf hg
    have h_exact2 := wilsonStepFG_iterate_exact c (m0 + 1) hf hg
    set f'' := ((wilsonStepFG c)^[m0] (f, g)).1
    set g'' := ((wilsonStepFG c)^[m0] (f, g)).2
    set f' := ((wilsonStepFG c)^[m0 + 1] (f, g)).1
    set g' := ((wilsonStepFG c)^[m0 + 1] (f, g)).2
    obtain ⟨hf'', hg'', ha2'', hb1''⟩ := wilsonStepFG_iterate_coeffs c m0 hf hg
    obtain ⟨hf', hg', ha2', hb1'⟩ := wilsonStepFG_iterate_coeffs c (m0 + 1) hf hg
    have hstep_eig : ∀ (s : ℕ) (m : ℕ), m0 + 1 ≤ m + s →
        let fs := ((wilsonStepFG c)^[s] (f, g)).1
        let gs := ((wilsonStepFG c)^[s] (f, g)).2
        wilsonDiffOp c fs gs ((wilsonDeriv c)^[s] (P (m + s))) =
          C (wilsonEigenval (fs.coeff 2) (gs.coeff 1) m) * (wilsonDeriv c)^[s] (P (m + s)) := by
      intro s m hm fs gs
      obtain ⟨_, _, hsa2, hsb1⟩ := wilsonStepFG_iterate_coeffs c s hf hg
      have hint := wilsonDeriv_iterate_wilsonDiffOp c s hf hg (P (m + s))
      rw [hP_ge (m + s) hm, wilsonDeriv_C_mul_iterate] at hint
      have hev := wilsonEigenval_shift_add' a2 b1 s m
      rw [hsa2, hsb1]
      have hsub : C (wilsonEigenval a2 ((2 * s : K) * a2 + b1) m) *
            (wilsonDeriv c)^[s] (P (m + s)) =
          C (wilsonEigenval a2 b1 (m + s)) * (wilsonDeriv c)^[s] (P (m + s)) -
            C (wilsonEigenval a2 b1 s) * (wilsonDeriv c)^[s] (P (m + s)) := by
        rw [← sub_mul, ← map_sub]
        congr 2; linear_combination hev
      rw [hsub]
      linear_combination -hint
    have hmon_Q : ∀ (s d : ℕ), d + s = m0 + 2 ∨ d + s = m0 + 3 →
        monicWilsonDerivSeq c P s d =
          C ((Nat.factorial d : K) / (Nat.factorial (d + s) : K)) *
            (wilsonDeriv c)^[s] (P (d + s)) :=
      fun s d _ ↦ monicWilsonDerivSeq_def c P s d
    set Q''2 := monicWilsonDerivSeq c P m0 2
    set Q'2 := monicWilsonDerivSeq c P (m0 + 1) 2
    have hQ''2_m : Q''2.Monic ∧ Q''2.natDegree = 2 := monic_monicWilsonDerivSeq c hP m0 2
    have hQ'2_m : Q'2.Monic ∧ Q'2.natDegree = 2 := monic_monicWilsonDerivSeq c hP (m0 + 1) 2
    have hQ''2_eig : wilsonDiffOp c f'' g'' Q''2 =
        C (wilsonEigenval (f''.coeff 2) (g''.coeff 1) 2) * Q''2 := by
      dsimp only [Q''2]
      rw [hmon_Q m0 2 (Or.inl (by omega)), wilsonDiffOp_C_mul]
      have hst := hstep_eig m0 2 (by omega)
      dsimp only at hst
      rw [hst]; ring
    have hQ'2_eig : wilsonDiffOp c f' g' Q'2 =
        C (wilsonEigenval (f'.coeff 2) (g'.coeff 1) 2) * Q'2 := by
      dsimp only [Q'2]
      rw [hmon_Q (m0 + 1) 2 (Or.inr (by omega)), wilsonDiffOp_C_mul]
      have hst := hstep_eig (m0 + 1) 2 (by omega)
      dsimp only at hst
      rw [hst]; ring
    have hm1_ne : (m0 : K) + 1 ≠ 0 := by exact_mod_cast (by omega : m0 + 1 ≠ 0)
    have hm2_ne : (m0 : K) + 2 ≠ 0 := by exact_mod_cast (by omega : m0 + 2 ≠ 0)
    have hm3_ne : (m0 : K) + 3 ≠ 0 := by exact_mod_cast (by omega : m0 + 3 ≠ 0)
    have hm4_ne : (m0 : K) + 4 ≠ 0 := by exact_mod_cast (by omega : m0 + 4 ≠ 0)
    have hb1_eq' : g.coeff 1 = -(m0 : K) * a2 := hb1_eq
    have ha2_eq' : f.coeff 2 = a2 := rfl
    have hnz_f''1 : f''.coeff 2 + g''.coeff 1 ≠ 0 := by
      rw [ha2'', hb1'']
      simp only [ha2_eq', hb1_eq']
      have : a2 + ((2 * m0 : K) * a2 + -(m0 : K) * a2) = ((m0 : K) + 1) * a2 := by ring
      rw [this]; exact mul_ne_zero hm1_ne ha2_ne
    have hnz_f''2 : 2 * f''.coeff 2 + g''.coeff 1 ≠ 0 := by
      rw [ha2'', hb1'']
      simp only [ha2_eq', hb1_eq']
      have : 2 * a2 + ((2 * m0 : K) * a2 + -(m0 : K) * a2) = ((m0 : K) + 2) * a2 := by ring
      rw [this]; exact mul_ne_zero hm2_ne ha2_ne
    have hnz_f'1 : f'.coeff 2 + g'.coeff 1 ≠ 0 := by
      rw [ha2', hb1']
      simp only [ha2_eq', hb1_eq']
      have : a2 + ((2 * (m0 + 1 : ℕ) : K) * a2 + -(m0 : K) * a2) = ((m0 : K) + 3) * a2 := by
        push_cast; ring
      rw [this]; exact mul_ne_zero hm3_ne ha2_ne
    have hnz_f'2 : 2 * f'.coeff 2 + g'.coeff 1 ≠ 0 := by
      rw [ha2', hb1']
      simp only [ha2_eq', hb1_eq']
      have : 2 * a2 + ((2 * (m0 + 1 : ℕ) : K) * a2 + -(m0 : K) * a2) = ((m0 : K) + 4) * a2 := by
        push_cast; ring
      rw [this]; exact mul_ne_zero hm4_ne ha2_ne
    have hQ''2_form := wilsonEigenpoly_two_coeffs c hf'' hg'' hnz_f''1 hnz_f''2
      hQ''2_m.1 hQ''2_m.2 hQ''2_eig
    have hQ'2_form := wilsonEigenpoly_two_coeffs c hf' hg' hnz_f'1 hnz_f'2
      hQ'2_m.1 hQ'2_m.2 hQ'2_eig
    have hq1_quad : ∀ x y z : K, (C x * X ^ 2 + C y * X + C z).coeff 1 = y := fun _ _ _ ↦ by simp
    have hq0_quad : ∀ x y z : K, (C x * X ^ 2 + C y * X + C z).coeff 0 = z := fun _ _ _ ↦ by simp
    have hq0_lin : ∀ x y : K, (C x * X + C y).coeff 0 = y := fun _ _ ↦ by simp
    have hf''_c1 : f''.coeff 1 = f.coeff 1 := by
      rw [h_exact1.1, hq1_quad, hb1_eq']
      change _ + _ * (-(m0 : K) * a2 + m0 * a2) = _; ring
    have hf''_c0 : f''.coeff 0 = f.coeff 0 + c * m0 / 2 * g.coeff 0 +
        c * m0 ^ 2 / 4 * f.coeff 1 - c ^ 2 * m0 ^ 4 / 16 * a2 := by
      rw [h_exact1.1, hq0_quad, hb1_eq']; ring
    have hg''_c1 : g''.coeff 1 = m0 * a2 := by
      rw [hb1'']; simp only [ha2_eq', hb1_eq']; ring
    have hg''_c0 : g''.coeff 0 = g.coeff 0 + m0 * f.coeff 1 - c * m0 ^ 3 / 4 * a2 := by
      rw [h_exact1.2, hq0_lin, hb1_eq']; ring
    have hf'_c1 : f'.coeff 1 = f.coeff 1 + 3 / 2 * c * ((m0 : K) + 1) * a2 := by
      rw [h_exact2.1, hq1_quad, hb1_eq']
      push_cast; ring
    have hf'_c0 : f'.coeff 0 = f.coeff 0 + c * ((m0 : K) + 1) / 2 * g.coeff 0 +
        c * ((m0 : K) + 1) ^ 2 / 4 * f.coeff 1 -
        c ^ 2 * ((m0 : K) + 1) ^ 3 * m0 / 8 * a2 +
        c ^ 2 * ((m0 : K) + 1) ^ 4 / 16 * a2 := by
      rw [h_exact2.1, hq0_quad, hb1_eq']
      push_cast; ring
    have hg'_c1 : g'.coeff 1 = ((m0 : K) + 2) * a2 := by
      rw [hb1']; simp only [ha2_eq', hb1_eq']; push_cast; ring
    have hg'_c0 : g'.coeff 0 = g.coeff 0 + ((m0 : K) + 1) * f.coeff 1 +
        c * ((m0 : K) + 1) ^ 2 / 4 * (2 - m0) * a2 := by
      rw [h_exact2.2, hq0_lin, hb1_eq']
      push_cast; ring
    have hlam2'' : wilsonEigenval (f.coeff 2) (m0 * a2) 2 = 2 * ((m0 : K) + 1) * a2 := by
      rw [wilsonEigenval_def]; push_cast; ring
    have hlam2' : wilsonEigenval (f.coeff 2) (((m0 : K) + 2) * a2) 2 =
        2 * ((m0 : K) + 3) * a2 := by
      rw [wilsonEigenval_def]; push_cast; ring
    dsimp only at hQ''2_form hQ'2_form
    rw [ha2'', hf''_c1, hf''_c0, hg''_c1, hg''_c0, hlam2''] at hQ''2_form
    rw [ha2', hf'_c1, hf'_c0, hg'_c1, hg'_c0, hlam2'] at hQ'2_form
    set c1'' := (2 * f.coeff 1 + c * (m0 * a2) +
        2 * (g.coeff 0 + m0 * f.coeff 1 - c * m0 ^ 3 / 4 * a2)) /
      (2 * ((m0 : K) + 1) * a2 - m0 * a2)
    set c0'' := (2 * (f.coeff 0 + c * m0 / 2 * g.coeff 0 + c * m0 ^ 2 / 4 * f.coeff 1 -
          c ^ 2 * m0 ^ 4 / 16 * a2) +
        (g.coeff 0 + m0 * f.coeff 1 - c * m0 ^ 3 / 4 * a2) * (c + c1'')) /
      (2 * ((m0 : K) + 1) * a2)
    set c1' := (2 * (f.coeff 1 + 3 / 2 * c * ((m0 : K) + 1) * a2) +
        c * (((m0 : K) + 2) * a2) +
        2 * (g.coeff 0 + ((m0 : K) + 1) * f.coeff 1 +
          c * ((m0 : K) + 1) ^ 2 / 4 * (2 - m0) * a2)) /
      (2 * ((m0 : K) + 3) * a2 - ((m0 : K) + 2) * a2)
    set c0' := (2 * (f.coeff 0 + c * ((m0 : K) + 1) / 2 * g.coeff 0 +
          c * ((m0 : K) + 1) ^ 2 / 4 * f.coeff 1 -
          c ^ 2 * ((m0 : K) + 1) ^ 3 * m0 / 8 * a2 +
          c ^ 2 * ((m0 : K) + 1) ^ 4 / 16 * a2) +
        (g.coeff 0 + ((m0 : K) + 1) * f.coeff 1 +
          c * ((m0 : K) + 1) ^ 2 / 4 * (2 - m0) * a2) * (c + c1')) /
      (2 * ((m0 : K) + 3) * a2)
    have hQ''2_eq : Q''2 = X ^ 2 + C c1'' * X + C c0'' := hQ''2_form
    have hQ'2_eq : Q'2 = X ^ 2 + C c1' * X + C c0' := hQ'2_form
    have hfac_ne : ∀ d : ℕ, (Nat.factorial d : K) ≠ 0 :=
      fun d ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hQ'1_eq : (wilsonDeriv c)^[m0 + 1] (P (m0 + 2)) =
        C (Nat.factorial (m0 + 2) : K) * (X + C (c / 4 + c1'' / 2)) := by
      have h1 : (wilsonDeriv c)^[m0 + 1] (P (m0 + 2)) =
          C ((Nat.factorial (m0 + 2) : K) / 2) * wilsonDeriv c Q''2 := by
        dsimp only [Q''2]; rw [monicWilsonDerivSeq_def, wilsonDeriv_C_mul,
          ← Function.iterate_succ_apply' (wilsonDeriv c) m0, ← mul_assoc, ← map_mul,
          show 2 + m0 = m0 + 2 by omega, (by norm_cast : (Nat.factorial 2 : K) = 2),
          div_mul_div_cancel₀ (two_ne_zero : (2 : K) ≠ 0), div_self (hfac_ne (m0 + 2)),
          map_one, one_mul]
      have hDQ2 : wilsonDeriv c Q''2 = C 2 * (X + C (c / 4 + c1'' / 2)) := by
        rw [hQ''2_eq, map_add, map_add, wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C,
          mul_one, add_zero, show wilsonDeriv c (X ^ 2) = C 2 * X + C (c / 2) by
            rw [wilsonDeriv_X_pow, Finset.sum_range_one]
            simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one]
            rw [show Nat.choose 2 1 = 2 by decide]
            have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
            apply Polynomial.funext; intro x
            simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
            push_cast; ring]
        have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_mul, eval_C, eval_X]
        ring
      rw [h1, hDQ2, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ two_ne_zero]
    have hrec_m0 := congrArg (wilsonDeriv c)^[m0 + 1] (hrec1 (m0 + 2) (by omega))
    rw [wilsonDeriv_iterate_X_mul c (P (m0 + 2)) (m0 + 1) (by omega), Nat.add_sub_cancel,
      wilsonDeriv_add_iterate, wilsonDeriv_add_iterate, wilsonDeriv_C_mul_iterate,
      wilsonDeriv_C_mul_iterate, show m0 + 2 + 1 = m0 + 3 by omega,
      show m0 + 2 - 1 = m0 + 1 by omega] at hrec_m0
    have hD_Pm0p1 : (wilsonDeriv c)^[m0 + 1] (P (m0 + 1)) = C (Nat.factorial (m0 + 1) : K) := by
      have h1 := monic_monicWilsonDerivSeq c hP (m0 + 1) 0
      have h2 := eq_one_of_monic_natDegree_zero h1.1 h1.2
      rw [monicWilsonDerivSeq_def, zero_add, Nat.factorial_zero, Nat.cast_one, one_div] at h2
      have h3 := congrArg (C (Nat.factorial (m0 + 1) : K) * ·) h2
      rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hfac_ne (m0 + 1)), map_one, one_mul,
        mul_one] at h3
    have hD_Pm0p2 : (wilsonDeriv c)^[m0] (P (m0 + 2)) =
        C ((Nat.factorial (m0 + 2) : K) / 2) * Q''2 := by
      dsimp only [Q''2]; rw [monicWilsonDerivSeq_def, show 2 + m0 = m0 + 2 by omega,
        (by norm_cast : (Nat.factorial 2 : K) = 2), ← mul_assoc, ← map_mul,
        div_mul_div_cancel₀ (two_ne_zero : (2 : K) ≠ 0), div_self (hfac_ne (m0 + 2)),
        map_one, one_mul]
    have hD_Pm0p3 : (wilsonDeriv c)^[m0 + 1] (P (m0 + 3)) =
        C ((Nat.factorial (m0 + 3) : K) / 2) * Q'2 := by
      dsimp only [Q'2]; rw [monicWilsonDerivSeq_def, show 2 + (m0 + 1) = m0 + 3 by omega,
        (by norm_cast : (Nat.factorial 2 : K) = 2), ← mul_assoc, ← map_mul,
        div_mul_div_cancel₀ (two_ne_zero : (2 : K) ≠ 0), div_self (hfac_ne (m0 + 3)),
        map_one, one_mul]
    rw [hD_Pm0p1, hD_Pm0p2, hQ'1_eq, hD_Pm0p3, hQ''2_eq, hQ'2_eq] at hrec_m0
    have hfac2 : (Nat.factorial (m0 + 2) : K) ≠ 0 := hfac_ne (m0 + 2)
    have hfac3 : (Nat.factorial (m0 + 3) : K) / 2 =
        (Nat.factorial (m0 + 2) : K) * (((m0 : K) + 3) / 2) := by
      rw [show m0 + 3 = (m0 + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hfac1 : (Nat.factorial (m0 + 1) : K) = (Nat.factorial (m0 + 2) : K) / ((m0 : K) + 2) := by
      have hm2_cast : (Nat.factorial (m0 + 2) : K) =
          ((m0 : K) + 2) * (Nat.factorial (m0 + 1) : K) := by
        rw [show m0 + 2 = (m0 + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        push_cast; ring
      rw [hm2_cast, mul_div_cancel_left₀ _ hm2_ne]
    rw [hfac3, hfac1] at hrec_m0
    set c10 := c / 4 + c1'' / 2
    have hpoly_lhs :
        C ((m0 + 1 : ℕ) : K) *
            wilsonAvg c (C ((Nat.factorial (m0 + 2) : K) / 2) * (X ^ 2 + C c1'' * X + C c0'')) +
          (X + C (((m0 + 1 : ℕ) : K) ^ 2 * c / 4)) *
            (C (Nat.factorial (m0 + 2) : K) * (X + C c10)) =
        C ((Nat.factorial (m0 + 2) : K) * (((m0 : K) + 1) / 2 + 1)) * X ^ 2 +
          C ((Nat.factorial (m0 + 2) : K) *
            (((m0 : K) + 1) / 2 * (3 / 2 * c + c1'') + c10 + ((m0 : K) + 1) ^ 2 * c / 4)) * X +
          C ((Nat.factorial (m0 + 2) : K) *
            (((m0 : K) + 1) / 2 * (c ^ 2 / 16 + c / 4 * c1'' + c0'') +
              ((m0 : K) + 1) ^ 2 * c / 4 * c10)) := by
      have hSx2 : wilsonAvg c (X ^ 2) = X ^ 2 + C (3 / 2 * c) * X + C (c ^ 2 / 16) := by
        rw [wilsonAvg_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, map_one, one_mul,
          mul_zero, Nat.sub_zero, pow_zero, pow_one, mul_one, Nat.sub_self,
          Nat.div_self zero_lt_two]
        have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
      rw [wilsonAvg_C_mul, map_add, map_add, wilsonAvg_C_mul, wilsonAvg_X, wilsonAvg_C, hSx2]
      have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      push_cast; ring
    have hpoly_rhs :
        C ((Nat.factorial (m0 + 2) : K) * (((m0 : K) + 3) / 2)) *
            (X ^ 2 + C c1' * X + C c0') +
          C (B (m0 + 2)) * (C (Nat.factorial (m0 + 2) : K) * (X + C c10)) +
          C (C_rec (m0 + 2)) * C ((Nat.factorial (m0 + 2) : K) / ((m0 : K) + 2)) =
        C ((Nat.factorial (m0 + 2) : K) * (((m0 : K) + 3) / 2)) * X ^ 2 +
          C ((Nat.factorial (m0 + 2) : K) * (((m0 : K) + 3) / 2 * c1' + B (m0 + 2))) * X +
          C ((Nat.factorial (m0 + 2) : K) *
            (((m0 : K) + 3) / 2 * c0' + B (m0 + 2) * c10 +
              C_rec (m0 + 2) / ((m0 : K) + 2))) := by
      have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    rw [hpoly_lhs, hpoly_rhs] at hrec_m0
    have hc1_rel := congrArg (·.coeff 1) hrec_m0
    rw [hq1_quad, hq1_quad] at hc1_rel
    have hB_eq : B (m0 + 2) = ((m0 : K) + 1) / 2 * (3 / 2 * c + c1'') + c10 +
        ((m0 : K) + 1) ^ 2 * c / 4 - ((m0 : K) + 3) / 2 * c1' := by
      apply eq_of_sub_eq_zero; apply mul_left_cancel₀ hfac2; rw [mul_zero]
      linear_combination -hc1_rel
    have hc0_rel := congrArg (·.coeff 0) hrec_m0
    rw [hq0_quad, hq0_quad] at hc0_rel
    have hC_eq : C_rec (m0 + 2) / ((m0 : K) + 2) =
        ((m0 : K) + 1) / 2 * (c ^ 2 / 16 + c / 4 * c1'' + c0'') +
          ((m0 : K) + 1) ^ 2 * c / 4 * c10 - ((m0 : K) + 3) / 2 * c0' - B (m0 + 2) * c10 := by
      apply eq_of_sub_eq_zero; apply mul_left_cancel₀ hfac2; rw [mul_zero]
      linear_combination -hc0_rel
    have hnoRes := wilson_noRes_C_zero c (m0 : K) a2 (f.coeff 1) (f.coeff 0) (g.coeff 0)
      ha2_ne hm1_ne hm2_ne hm3_ne hm4_ne
    rw [hB_eq] at hC_eq
    dsimp only [c10, c0'', c0', c1'', c1'] at hC_eq
    dsimp only at hnoRes
    have hC0 : C_rec (m0 + 2) / ((m0 : K) + 2) = 0 := hC_eq.trans hnoRes
    exact hC (m0 + 2) (by omega) ((div_eq_zero_iff.mp hC0).resolve_right hm2_ne)

private lemma wilsonStepFG_iterate_inv (c : K) (s : ℕ) (p : K[X] × K[X]) :
    (wilsonStepFG c)^[s] ((wilsonStepFGInv c)^[s] p) = p := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, wilsonStepFG_inv c]

omit [CharZero K] in
private lemma wilsonStepFGInv_iterate_deg_le (c : K) (s : ℕ) (p : K[X] × K[X])
    (hf : p.1.natDegree ≤ 2) (hg : p.2.natDegree ≤ 1) :
    ((wilsonStepFGInv c)^[s] p).1.natDegree ≤ 2 ∧
      ((wilsonStepFGInv c)^[s] p).2.natDegree ≤ 1 := by
  induction s generalizing p with
  | zero => exact ⟨hf, hg⟩
  | succ s ih =>
      rw [Function.iterate_succ_apply']
      have h := ih p hf hg
      exact wilsonStepFGInv_natDegree c h.1 h.2

/-- **Full Wilson Quadratic-Lattice Characterization for Monic Recurrence Pairs**:
If `(P_n)` and `(P_n^{[k]})` (`k ≥ 1`) are monic polynomial sequences satisfying three-term
recurrences with nonzero off-diagonal coefficients over a field `K` of characteristic zero, then
`(P_n)` is a Wilson classical polynomial family for `c : K`. -/
theorem wilsonFamily_of_threeTerm_pair (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    IsWilsonClassicalFamily c P := by
  obtain ⟨f, g, lam, hf_deg, hg_deg, _, heq⟩ :=
    wilsonElim_exists_secondOrder_eq_of_threeTerm c hP hrec1 hk hrec2 hCk
  have hQ_eig : ∀ n, 3 ≤ n →
      wilsonDiffOp c f g (monicWilsonDerivSeq c P (k - 1) n) =
        C (wilsonEigenval (f.coeff 2) (g.coeff 1) n) *
          monicWilsonDerivSeq c P (k - 1) n ∧
      wilsonEigenval (f.coeff 2) (g.coeff 1) n ≠ 0 := by
    intro n hn
    obtain ⟨hlam, hne⟩ := heq n hn
    have heq' : wilsonDiffOp c f g (monicWilsonDerivSeq c P (k - 1) n) =
        C (-lam n) * monicWilsonDerivSeq c P (k - 1) n := by
      rw [wilsonDiffOp_apply, map_neg]; linear_combination hne
    have hmon := monic_monicWilsonDerivSeq c hP (k - 1) n
    have htop := coeff_wilsonDiffOp_eq c hf_deg hg_deg
      (p := monicWilsonDerivSeq c P (k - 1) n) (n := n) hmon.2.le
    have hlc : (monicWilsonDerivSeq c P (k - 1) n).coeff n = 1 := by
      simpa [hmon.2] using hmon.1.coeff_natDegree
    rw [heq', coeff_C_mul, hlc, mul_one, mul_one] at htop
    rw [htop] at heq'
    exact ⟨heq', by rw [← htop]; exact neg_ne_zero.mpr hlam⟩
  have hfg_tail : ∀ t : ℕ, 1 < t → f.coeff 2 * (t : K) + g.coeff 1 ≠ 0 := fun t ht h ↦ by
    have hne := (hQ_eig (t + 1) (by omega)).2
    have h0 := wilsonEigenval_sub (f.coeff 2) (g.coeff 1) (j := 0) (k := t + 1) (by omega)
    rw [wilsonEigenval_zero, sub_zero, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, h, mul_zero] at h0
    exact hne h0
  let fg0 := (wilsonStepFGInv c)^[k - 1] (f, g)
  let f0 := fg0.1
  let g0 := fg0.2
  have hfg0_deg := wilsonStepFGInv_iterate_deg_le c (k - 1) (f, g) hf_deg hg_deg
  have hf0_deg : f0.natDegree ≤ 2 := hfg0_deg.1
  have hg0_deg : g0.natDegree ≤ 1 := hfg0_deg.2
  have hsh_eq : (wilsonStepFG c)^[k - 1] (f0, g0) = (f, g) :=
    wilsonStepFG_iterate_inv c (k - 1) (f, g)
  have hf0_c2 : f.coeff 2 = f0.coeff 2 := by
    have h := (wilsonStepFG_iterate_coeffs c (k - 1) hf0_deg hg0_deg).2.2.1
    rw [hsh_eq] at h; exact h
  have hg0_c1 : g.coeff 1 = (2 * ((k - 1 : ℕ) : K)) * f0.coeff 2 + g0.coeff 1 := by
    have h := (wilsonStepFG_iterate_coeffs c (k - 1) hf0_deg hg0_deg).2.2.2
    rw [hsh_eq] at h; exact h
  have hf0_tail : ∀ t : ℕ, 2 * k < t → f0.coeff 2 * (t : K) + g0.coeff 1 ≠ 0 := by
    intro t ht heq'
    apply hfg_tail (t - 2 * (k - 1)) (by omega)
    rw [hf0_c2, hg0_c1]
    have hcast : ((t - 2 * (k - 1) : ℕ) : K) = (t : K) - (2 * ((k - 1 : ℕ) : K)) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    linear_combination heq'
  have hfac_ne : ∀ d : ℕ, (Nat.factorial d : K) ≠ 0 :=
    fun d ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hiter : ∀ m, k + 2 ≤ m → (wilsonDeriv c)^[k - 1] (wilsonLpOp c f0 g0 m (P m)) = 0 := by
    intro m hm
    have h1 := wilsonDeriv_iterate_wilsonDiffOp c (k - 1) hf0_deg hg0_deg (P m)
    rw [hsh_eq] at h1
    set n := m - (k - 1)
    have hmn : m = n + (k - 1) := by omega
    have hQ : (wilsonDeriv c)^[k - 1] (P m) =
        C ((Nat.factorial m : K) / (Nat.factorial n : K)) *
          monicWilsonDerivSeq c P (k - 1) n := by
      rw [monicWilsonDerivSeq_def, ← hmn, ← mul_assoc, ← map_mul,
        div_mul_div_cancel₀ (hfac_ne n), div_self (hfac_ne m), map_one, one_mul]
    rw [wilsonLpOp_apply, wilsonDeriv_sub_iterate, h1, wilsonDeriv_C_mul_iterate, hQ,
      wilsonDiffOp_C_mul, (hQ_eig n (by omega)).1]
    have hev := wilsonEigenval_shift_add' (f0.coeff 2) (g0.coeff 1) (k - 1) n
    rw [← hg0_c1, ← hf0_c2, ← hmn] at hev
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← add_mul,
      ← sub_mul, ← map_add, ← map_sub]
    have hc : (Nat.factorial m : K) / (Nat.factorial n : K) *
        wilsonEigenval (f.coeff 2) (g.coeff 1) n +
        wilsonEigenval (f0.coeff 2) (g0.coeff 1) (k - 1) *
          ((Nat.factorial m : K) / (Nat.factorial n : K)) -
        wilsonEigenval (f0.coeff 2) (g0.coeff 1) m *
          ((Nat.factorial m : K) / (Nat.factorial n : K)) = 0 := by
      rw [← hf0_c2]; linear_combination ((Nat.factorial m : K) / (Nat.factorial n : K)) * hev
    rw [hc, map_zero, zero_mul]
  obtain ⟨N₀, hP_tail⟩ := wilsonDiffOp_tail_of_wilsonDeriv_iter c hf0_deg hg0_deg hP hrec1
    hf0_tail hiter
  have hnonres : ∀ m : ℕ, f0.coeff 2 * (m : K) + g0.coeff 1 ≠ 0 :=
    no_resonance_wilson_of_threeTerm c hP hrec1 hC hf0_deg hg0_deg hf0_tail hP_tail
  have hg0_ne : g0 ≠ 0 := fun h0 ↦ by
    have h := hnonres 0
    rw [Nat.cast_zero, mul_zero, zero_add, h0, coeff_zero] at h
    exact h rfl
  have hP_all : ∀ n : ℕ,
      wilsonDiffOp c f0 g0 (P n) = C (wilsonEigenval (f0.coeff 2) (g0.coeff 1) n) * P n := by
    have hdown : ∀ d : ℕ, ∀ n, N₀ - d ≤ n →
        wilsonDiffOp c f0 g0 (P n) = C (wilsonEigenval (f0.coeff 2) (g0.coeff 1) n) * P n := by
      intro d
      induction d with
      | zero => intro n hn; exact hP_tail n (by omega)
      | succ d ih =>
          intro n hn
          by_cases hge : N₀ - d ≤ n
          · exact ih n hge
          · have hneq : n = N₀ - (d + 1) := by omega
            subst hneq
            have hstep := wilsonDiffOp_downward_step c hf0_deg hg0_deg hP hrec1 hC
              (n := N₀ - d) (by omega) (ih (N₀ - d) le_rfl) (ih (N₀ - d + 1) (by omega))
              (fun j hj ↦ wilsonEigenval_ne_of_tail (M := 0) (fun t _ ↦ hnonres t)
                (by omega) (by omega))
            simpa only [show N₀ - d - 1 = N₀ - (d + 1) by omega] using hstep
    intro n; exact hdown N₀ n (by omega)
  exact ⟨f0, g0, hf0_deg, hg0_deg, Or.inr hg0_ne, hnonres, fun n ↦
    ⟨(hP n).2, (hP n).1.ne_zero, hP_all n⟩⟩

end WilsonBackwardRigidity

section WilsonMainTheorems

variable {K : Type*} [Field K] [CharZero K]

private lemma monic_wilsonDeriv_seq_eq (c : K) {p : ℕ → K[X]}
    (hp : ∀ n, (p n).natDegree = n ∧ p n ≠ 0) (k n : ℕ) :
    let P : ℕ → K[X] := fun m ↦ C (p m).leadingCoeff⁻¹ * p m
    let Q : ℕ → K[X] := fun m ↦ (wilsonDeriv c)^[k] (p (m + k))
    monicWilsonDerivSeq c P k n = C (Q n).leadingCoeff⁻¹ * Q n := by
  intro P Q
  have hp_monic : ∀ m, (P m).Monic ∧ (P m).natDegree = m := fun m ↦ by
    have hlc : (p m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hp m).2
    refine ⟨?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    · rw [natDegree_C_mul (inv_ne_zero hlc), (hp m).1]
  have hmon_k := monic_monicWilsonDerivSeq c hp_monic k n
  have hQ_eq : (wilsonDeriv c)^[k] (P (n + k)) = C (p (n + k)).leadingCoeff⁻¹ * Q n := by
    dsimp only [P, Q]; rw [wilsonDeriv_C_mul_iterate]
  have hQ_ne : Q n ≠ 0 := by
    intro h0
    have hz : monicWilsonDerivSeq c P k n = 0 := by
      rw [monicWilsonDerivSeq_def, hQ_eq, h0, mul_zero, mul_zero]
    exact hmon_k.1.ne_zero hz
  have hQ_lc : (Q n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  have hscale : (monicWilsonDerivSeq c P k n) =
      C (((Nat.factorial n : K) / (Nat.factorial (n + k) : K)) *
        (p (n + k)).leadingCoeff⁻¹) * Q n := by
    rw [monicWilsonDerivSeq_def, hQ_eq, ← mul_assoc, ← map_mul]
  have hlc_one : (monicWilsonDerivSeq c P k n).leadingCoeff = 1 := hmon_k.1.leadingCoeff
  rw [hscale, leadingCoeff_mul, leadingCoeff_C] at hlc_one
  have hc_eq : ((Nat.factorial n : K) / (Nat.factorial (n + k) : K)) *
      (p (n + k)).leadingCoeff⁻¹ = (Q n).leadingCoeff⁻¹ :=
    eq_inv_of_mul_eq_one_left hlc_one
  rwa [hc_eq] at hscale

omit [CharZero K] in
private lemma isWilsonClassicalFamily_scale_equiv (c : K) {p P : ℕ → K[X]}
    (hc : ∀ n, ∃ a : K, a ≠ 0 ∧ P n = C a * p n) (hP : IsWilsonClassicalFamily c P) :
    IsWilsonClassicalFamily c p := by
  obtain ⟨f, g, hf, hg, hfg, hnonres, hdeg⟩ := hP
  refine ⟨f, g, hf, hg, hfg, hnonres, fun n ↦ ?_⟩
  obtain ⟨a, ha0, hPn⟩ := hc n
  obtain ⟨hPn_deg, hPn_ne, hPn_eq⟩ := hdeg n
  have hpn_ne : p n ≠ 0 := fun h0 ↦ hPn_ne (by rw [hPn, h0, mul_zero])
  have hpn_deg : (p n).natDegree = n := by rwa [hPn, natDegree_C_mul ha0] at hPn_deg
  refine ⟨hpn_deg, hpn_ne, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr ha0)
  rw [← wilsonDiffOp_C_mul, ← hPn, hPn_eq, mul_left_comm, ← hPn]

/-- **Conjecture 1.2 (Wilson quadratic-lattice operator case)** (`main.tex:119–122`):
If `(p_n)` and `(D_c^k p_{n+k})` (`k ≥ 1`) are orthogonal polynomial sequences with respect to
moment functionals `L₁, L₂` over a field `K` of characteristic zero (`c : K`), then `(p_n)` is a
Wilson classical polynomial family for `c`. -/
theorem conjecture_C2_castillo_mbouna_wilson (c : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    {k : ℕ} (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (wilsonDeriv c)^[k] (p (n + k)))) :
    IsWilsonClassicalFamily c p := by
  obtain ⟨B, C_rec, hP, _, _, hC, hrec1⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hp
  obtain ⟨B_k, C_k, _, _, _, hCk, hrec2⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hpk
  dsimp only at hP hrec1 hrec2
  let P : ℕ → K[X] := fun n ↦ C (p n).leadingCoeff⁻¹ * p n
  have hQ_eq : ∀ n, monicWilsonDerivSeq c P k n =
      C ((wilsonDeriv c)^[k] (p (n + k))).leadingCoeff⁻¹ * (wilsonDeriv c)^[k] (p (n + k)) :=
    fun n ↦ monic_wilsonDeriv_seq_eq c (fun m ↦ ⟨hp.natDegree_eq m, hp.ne_zero m⟩) k n
  have hrec2' : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1) := by
    intro m hm; simp only [hQ_eq]; exact hrec2 m hm
  have hP_cls := wilsonFamily_of_threeTerm_pair c hP hrec1 hC hk hrec2' hCk
  exact isWilsonClassicalFamily_scale_equiv c (fun n ↦
    ⟨(p n).leadingCoeff⁻¹, inv_ne_zero (leadingCoeff_ne_zero.mpr (hp.ne_zero n)), rfl⟩) hP_cls

/-- **Conjecture 1.1 (Wilson quadratic-lattice operator case)** (`main.tex:114–117`). -/
theorem conjecture_C1_castillo_mbouna_wilson (c : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p)
    (hp1 : IsOrthogonalFamily L₂ (fun n ↦ wilsonDeriv c (p (n + 1)))) :
    IsWilsonClassicalFamily c p :=
  conjecture_C2_castillo_mbouna_wilson c (k := 1) le_rfl hp (by simpa using hp1)

/-- **Theorem 1.2 (Wilson quadratic-lattice operator case)** (`main.tex:146–148`). -/
theorem theorem_L_castillo_mbouna_wilson (c : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    {k : ℕ} (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (wilsonDeriv c)^[k] (p (n + k)))) :
    IsWilsonClassicalFamily c (fun n ↦ (wilsonDeriv c)^[k - 1] (p (n + (k - 1)))) :=
  (conjecture_C2_castillo_mbouna_wilson c hk hp hpk).shift c (k - 1)

/-- **All-shifts Theorem 1.2 (Wilson quadratic-lattice operator case)** (`main.tex:256`). -/
theorem theorem_L_all_shifts_wilson (c : K) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    {k : ℕ} (hk : 1 ≤ k) (hp : IsOrthogonalFamily L₁ p)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (wilsonDeriv c)^[k] (p (n + k)))) (j : ℕ) :
    IsWilsonClassicalFamily c (fun n ↦ (wilsonDeriv c)^[j] (p (n + j))) :=
  (conjecture_C2_castillo_mbouna_wilson c hk hp hpk).shift c j

end WilsonMainTheorems

end Papers.arxiv_2202_02637
